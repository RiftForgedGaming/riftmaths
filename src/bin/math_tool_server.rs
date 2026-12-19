//! Exact maths as a tool: one question in a command line, or JSON lines on stdin.
//! It keeps nothing: no files, no logs, no network.

use riftmaths::tool::{answer, read_args, read_line, refused, Ask, Reply, MAX_NUMERIC_LINE};
use riftmaths::stop::stop;
use std::io::{BufRead, ErrorKind, Write};
use std::sync::mpsc::{channel, RecvTimeoutError};
use std::thread::{Builder, JoinHandle};
use std::time::{Duration, Instant};

const TIME_LIMIT: Duration = Duration::from_secs(20);

/// How often `settle` looks at the old worker.
const POLL: Duration = Duration::from_millis(10);

/// Waits up to `limit` for the previous question's worker to end. True when no worker is left: the handle is then joined, which takes no
/// time, since the thread has finished. False when it is still running at the end of the wait: the handle stays in `old`, and the next
/// question must not start a second worker.
fn settle(old: &mut Option<JoinHandle<()>>, limit: Duration) -> bool {
    let Some(handle) = old.as_ref() else { return true };
    let started = Instant::now();
    while !handle.is_finished() {
        if started.elapsed() >= limit {
            return false;
        }
        std::thread::sleep(POLL);
    }
    if let Some(t) = old.take() {
        let _ = t.join();
    }
    true
}

/// Answers in a thread of its own, so a slow question or a panic is an error reply. The previous question's worker is waited for first, for
/// at most 20 seconds; if it has not ended by then, this question is refused and the worker stays in `old`. There is never more than one worker.
fn ask(old: &mut Option<JoinHandle<()>>, ask: Ask) -> Reply {
    if !settle(old, TIME_LIMIT) {
        return refused("the previous question is still running and has not stopped after 20 seconds; try again in a moment");
    }
    // the stop signal is lowered only now that the old worker has ended
    stop(false);
    let (tx, rx) = channel();
    let run = move || {
        let _ = tx.send(answer(&ask));
    };
    match Builder::new().stack_size(64 << 20).spawn(run) {
        Ok(t) => *old = Some(t),
        Err(e) => return refused(&format!("could not start: {e}")),
    }
    match rx.recv_timeout(TIME_LIMIT) {
        Ok(r) => r,
        Err(RecvTimeoutError::Timeout) => {
            stop(true);
            refused("it takes more than 20 seconds")
        }
        Err(RecvTimeoutError::Disconnected) => refused("internal error; please report this question"),
    }
}

/// The next line without its end. `Err` for a line over the limit, whose rest is thrown away. None at the end of the input.
fn next_line(input: &mut impl BufRead) -> Option<Result<Vec<u8>, ()>> {
    let (mut line, mut any, mut long) = (Vec::new(), false, false);
    loop {
        let buf = match input.fill_buf() {
            Ok(b) => b,
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(_) => return None,
        };
        let end = buf.iter().position(|&b| b == b'\n');
        let n = end.unwrap_or(buf.len());
        let done = end.is_some() || buf.is_empty();
        any |= !buf.is_empty();
        long |= line.len() + n > MAX_NUMERIC_LINE;
        if !long {
            line.extend_from_slice(&buf[..n]);
        }
        input.consume(n + end.is_some() as usize);
        if done {
            return any.then_some(if long { Err(()) } else { Ok(line) });
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args_os().skip(1).map(|a| a.to_string_lossy().into_owned()).collect();
    let mut old = None;
    if !args.is_empty() {
        let code = match read_args(&args) {
            Err(why) => {
                eprintln!("{why}");
                2
            }
            Ok(q) => {
                let r = ask(&mut old, q);
                let _ = write!(std::io::stdout(), "{}", r.lines());
                // Exit code 0 only for a proved answer, so a script that tests the exit code cannot take an unproved one for proved.
                // Exit code 4 for a statement proved false (`disproved`), 3 for an answer that is neither, and 1 when `ok` is not true.
                match (r.get("ok").as_deref(), r.get("proved").as_deref(), r.get("disproved").as_deref()) {
                    (Some("true"), Some("true"), _) => 0,
                    (Some("true"), _, Some("true")) => 4,
                    (Some("true"), _, _) => 3,
                    _ => 1,
                }
            }
        };
        std::process::exit(code);
    }
    let (mut input, mut out) = (std::io::stdin().lock(), std::io::stdout().lock());
    while let Some(line) = next_line(&mut input) {
        let (id, r) = match line.as_deref().map(read_line) {
            Err(_) => ("null".to_string(), refused("a line has at most 5 MB")),
            Ok((id, Err(why))) => (id, refused(&why)),
            Ok((id, Ok(q))) => (id, ask(&mut old, q)),
        };
        // a write error means the caller has gone
        if writeln!(out, "{}", r.json(&id)).and_then(|()| out.flush()).is_err() {
            break;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{settle, POLL};
    use std::sync::mpsc::channel;
    use std::thread::{Builder, JoinHandle};
    use std::time::{Duration, Instant};

    #[test]
    fn no_old_worker_is_settled_at_once() {
        let mut old: Option<JoinHandle<()>> = None;
        assert!(settle(&mut old, Duration::from_secs(5)));
        assert!(old.is_none());
    }

    #[test]
    fn a_finished_worker_is_joined_and_removed() {
        let mut old = Some(Builder::new().spawn(|| {}).expect("thread"));
        assert!(settle(&mut old, Duration::from_secs(5)));
        assert!(old.is_none());
    }

    /// A fake slow job that waits for a signal: the wait is refused after its limit and the handle is kept; after the signal it is settled.
    #[test]
    fn a_slow_worker_is_waited_for_then_refused_and_kept_until_it_ends() {
        let (release, wait) = channel::<()>();
        let mut old = Some(Builder::new().spawn(move || drop(wait.recv())).expect("thread"));
        let limit = Duration::from_millis(60);
        let started = Instant::now();
        assert!(!settle(&mut old, limit));
        assert!(started.elapsed() >= limit, "it gave up before the limit");
        assert!(started.elapsed() < Duration::from_secs(5), "it waited far past the limit");
        assert!(old.is_some(), "the handle must stay while the worker runs");
        // still running: a second wait refuses again, and still keeps it
        assert!(!settle(&mut old, POLL));
        assert!(old.is_some());
        release.send(()).expect("the fake job is waiting");
        assert!(settle(&mut old, Duration::from_secs(5)));
        assert!(old.is_none());
    }
}

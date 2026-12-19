//! Ends a question that has run past its time. The work looks in here often and unwinds quietly once told to stop.

use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

static STOP: AtomicBool = AtomicBool::new(false);

/// Tells every question in this process to stop, or lets the next one run.
pub fn stop(now: bool) {
    STOP.store(now, Relaxed);
}

pub(crate) fn go_on() {
    if STOP.load(Relaxed) {
        std::panic::resume_unwind(Box::new("stopped"));
    }
}

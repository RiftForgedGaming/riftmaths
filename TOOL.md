# math_tool_server

A tool for exact arithmetic, matrices, length units, comparisons, identities and guaranteed numbers. It has two modes:
JSON lines on standard input, and one question in the command line.

Rely on an answer only when the question you meant is the one you sent, and `proved` is true. A shell can change a
question on the way, so pass requests as JSON lines, not as a shell string.

The tools are `math_eval`, `math_matrix`, `math_units`, `math_compare`, `math_identity` and `math_numeric`.

## JSON lines

Start the program with no arguments, then write one request per line to standard input. There is one reply per line,
and it carries the request's `id` (`null` if the request had none). A request is one flat JSON object of text, number
and list-of-text fields, with at most 20 fields.

```
{"id":1,"tool":"math_eval","expr":"1/3 + 1/6"}
{"id":2,"tool":"math_matrix","op":"det","matrices":["[[1,2],[3,1/2]]"]}
{"id":3,"tool":"math_units","value":"5","from":"ft","to":"mm"}
{"id":4,"tool":"math_compare","left":"131328/30752","op":"le","right":"43/10"}
{"id":5,"tool":"math_identity","left":"(a+b)^2","right":"a^2+2*a*b+b^2"}
{"id":6,"tool":"math_identity","left":"c","right":"1 - a - b","given":["c = 1 - a - b"]}
{"id":7,"tool":"math_numeric","fn":"exp","x":"1","inputs":"exact"}
```

What each tool takes:

- `math_eval`: `expr`. Numbers, `+ - * / ^` and round brackets. A decimal such as `0.25` is read as a fraction.
- `math_matrix`: `op` and `matrices`, a list of matrices written as text such as `[[1,2],[3,4]]`. The operations are `add`,
  `mul`, `transpose`, `rref`, `rank`, `det`, `inv` and `solve`. `add`, `mul` and `solve` take two matrices, the others one.
  A matrix has at most 32 rows and 32 columns.
- `math_units`: `value`, `from` and `to`. The units are `mm`, `cm`, `m`, `in` and `ft`.
- `math_compare`: `left`, `op` and `right`. `op` is one of `lt`, `le`, `eq`, `ge`, `gt` and `ne`. A side may call `exp`, `log`,
  `log2` or `sqrt`.
- `math_identity`: `left` and `right`, two expressions in lower-case variables, and an optional `given`, a list of
  `variable = expression` entries that are substituted in order. A variable is a lower-case letter followed by lower-case
  letters, digits or `_`. There is no unary minus: write `0 - a`.
- `math_numeric`: `fn`, one of `exp`, `log`, `log2`, `sqrt`, `expr`, `softmax`, `log_softmax`, `cross_entropy`, `gradient` and
  `bits_per_word`, and the fields that function takes (`x`, `logits`, `class`, `target`, `inputs`, `got` and others). It gives
  `lower` and `upper` bounds for numbers whose exact value is not a fraction, with the true answer between them. Given a
  program's own number in `got`, it reports whether that number agrees with the bounds.

## Replies

Every reply has `ok`. An answer to a question the engine worked on carries `read` (the question as the tool read it, with
every bracket written out) and the answer. The fields depend on the tool:

- `math_eval`, `math_units`, and `rank` and `det` of `math_matrix`: `answer`, `decimal` and `decimal_exact` (30
  significant digits, and whether nothing was cut off), `proved`, `verdict` and `steps`.
- `math_matrix`: `answer`, `proved`, `verdict` and `steps`; `rref` adds `rank`, and `solve` adds `outcome` (`unique`,
  `infinite` or `none`) and, for `infinite`, `null_space`.
- `math_compare`: `holds`, `proved`, `disproved`, `verdict` (`proved true` or `proved false`), `difference`, `decimal`,
  `decimal_exact` and `steps`. Where a side calls `exp`, `log` or `sqrt`, the difference is given as `difference_lower` and
  `difference_upper`.
- `math_identity`: `equal`, `proved`, `disproved`, `verdict` (`proved true` or `proved false`), `checked_by` (`grid` for a
  proof of equality, `point` for a point where the sides differ), `substituted_left`, `substituted_right` and
  `denominators`. A disproof adds `differs_at`: the values of the free variables, the values the `given` variables take
  there, and the two sides' values.
- `math_numeric`: `read`, `quantity`, `lower`, `upper`, `decimal`, `exact`, `proved` and `verdict`; with `got` it adds
  `match` (`agrees`, `disagrees` or `cannot tell`) and the counts `agrees`, `disagrees` and `cannot_tell`.

`verdict` is `proved` where the answer is proved. Other values are `checked by residues only`, `not checked` and
`error confirmed`. Only `proved: true` is a proof. An answer that the checker cannot confirm (for example an expression
nested deeper than the checker reads) is given with `proved` false and `verdict` `not checked`. A `math_identity` or
`math_compare` question over a limit has `ok` false and `not checked`, never a guess.

An engine error, such as a division by zero or numbers that grow too large, has `ok` false, an `error`, `proved` false
and a verdict (`error confirmed` when the checker agrees that the error is right).

A refusal has no verdict. It is a reply with `ok` false, an `error` that says what to change, and `proved` false. A
question is refused when it cannot be read (an unknown tool, a missing or unknown field, a line that is not JSON) and when
it asks for something outside the rules (a number written with a comma, a variable named `exp`).

## Command line

With arguments, the program answers one question and exits. The reply is printed as one `field: value` line each, with
`read` first.

```
math_tool_server eval "1/3 + 1/6"
math_tool_server matrix det "[[1,2],[3,4]]"
math_tool_server matrix add "[[1,2],[3,4]]" "[[1,0],[0,1]]"
math_tool_server units 5 ft mm
math_tool_server compare "131328/30752" le "43/10"
math_tool_server compare "exp(1)" lt "3"
```

`math_identity` and `math_numeric` take JSON lines only. The exit code is:

| code | meaning |
|---|---|
| 0 | `ok` and `proved` are true |
| 4 | `ok` is true and the statement is `disproved` (a comparison that does not hold) |
| 3 | `ok` is true, and the answer is neither proved nor disproved |
| 1 | `ok` is not true: a refusal, or an error such as `1/0` |
| 2 | the command line is not one the program knows; the reason is written to standard error |

A script that tests the exit code for 0 cannot take an unproved answer for a proved one.

## Limits

- Time: a question has 20 seconds. After that it is stopped and the reply says `it takes more than 20 seconds`. The next
  question waits up to 20 seconds for the stopped one to end, and is refused with a message if it has not ended; if that refusal keeps coming back, restart the program. One
  question runs at a time.
- Line length: a JSON line has at most 64 KB, except for `math_numeric`, which takes up to 5,000,000 bytes. A longer line
  is answered with an error, and the rest of that line is thrown away.
- `math_eval` and `math_compare`: at most 250 operators in one expression, brackets nested at most 64 deep, and numbers of
  at most 200 digits.
- `math_matrix` and `math_units`: a fraction has at most 38 digits above and below.
- `math_identity`: at most 16 variables, 16 `given` entries, 5,000 nodes in one side after substitution, and powers up to
  64. The proof of an equality is a grid of at most 100,000 points; a question whose grid is larger is `not checked`, though
  a difference is still found by a point.

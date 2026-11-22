# `#[answers]` and `#[waits]`

The attributes rules and computations are written with. Each makes a
function written with `.await` a coroutine:

- `#[answers]` (`answers.rs`): the function that answers a question, as
  the coroutine the machine resumes. Each awaited request is run inline,
  its verbs yielded on and its replies handed back. A rule that names no
  parameter `world` is given one, of any shared state. `#[rule]` is its
  former name, kept while rules use it.
- `#[waits]` (`call.rs`, `waits.rs`): any other function that may
  wait, as a call that runs where it is awaited, on the frame stack of
  its run (`luminus_rules`, `runs.rs`). `call.rs` writes the call: a
  wrapper that keeps the arguments, and the plain function the call runs,
  with the lifetimes that keep a frame from holding what does not
  outlive it. `waits.rs` puts the body in start form: plain code until a
  call that may wait, and from there a coroutine, so a call that ends at
  once pushes no frame.

Both read and write the function's syntax tree with `syn` and `quote`,
and point a mistake at the writer's code. What the types refuse of a
waiting function, and the errors that name it, are tested by
`luminus_rules/tests/refused/`.

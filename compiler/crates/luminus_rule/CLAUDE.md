# `#[answers]`

The attribute rules are written with. It makes a function written with
`.await` the coroutine the machine resumes (`answers.rs`): each awaited
request is run inline, its verbs yielded on and its replies handed back.
A rule that names no parameter `world` is given one, of any shared
state. `#[rule]` is its former name, kept while rules use it.

It reads and writes the function's syntax tree with `syn` and `quote`,
and points a mistake at the writer's code.

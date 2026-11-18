# `#[rule]`

The attribute that makes a function written with `.await` the coroutine
the machine resumes: each awaited request is run inline, its verbs
yielded on and its replies handed back. A rule that names no parameter
`world` is given one, of any shared state. It reads the tokens of the
function itself and needs no library.

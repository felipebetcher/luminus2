# The machine

The engine that runs rules: any listing of `luminus_rules`, with no
feature known to it. It is `scratchpad/proof/Engine.v` in Rust, one
definition for one function; `scratchpad/kernel-on-machine/engine.md` is
its design, `RUST.md` the order it is built in, and `boundary.md` the line
between it and the rules.

- `lib.rs` is its face: `Machine`, `Ending`, `Fault`, `Counts`, what the
  crates over the engine call. Its bodies are the engine's inside, which
  `RUST.md`'s steps 2 to 7 write; until they do, each is
  `unimplemented!`, so the crates over the engine are checked against the
  face alone.
- It reads a language only through `luminus_rules::engine`: the listing's
  erased reads (`Rules`), the protocol (`Verb`, `Reply`), and what only
  the engine makes (holes, its refusal, data handed back with their
  kind). A datum is a `ValueId`, with equality and no order: every order
  it needs is the listing's order by structure, or a place.
- It is checked against the extraction of `Engine.v`, program by
  program (`RUST.md`, the reference).

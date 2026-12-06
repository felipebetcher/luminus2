# The structure tool

This folder measures the structure of the compiler's code: what each
crate names of another, what is public and who uses it, the cycles
inside a crate, the dependencies declared. `structure.py` says how to run
it and what it needs. The tables it writes are `scratchpad/structure/`.

- It stays outside the compiler. No crate of `compiler/` depends on it and
  `compiler/Cargo.toml` does not name it. The driver is a crate of its
  own workspace.
- The driver is written against the compiler's own crates, on the nightly
  `driver/rust-toolchain.toml` pins. When the compiler uses something
  that nightly does not compile, move the pin to a newer nightly and fix
  the driver where it no longer builds.
- The tables are what the tool writes. Change the tool and run it again;
  do not edit a table by hand.
- The pins (`pins.py`) are the one table kept by hand: run it when a
  phase closes, on a fact base just built. A pin that went down is
  lowered; one goes up only in the commit that raised it, with why.
- Each table says on its first line how exact its numbers are. A measure
  added says it too. Read a number by the source it comes from: the
  compiler's names are exact, and rust-analyzer's index is the check on
  them.
- An item a `macro_rules!` body writes is made again by each call: its
  key carries the call site after `@`. Without it, the items of every
  crate that calls one macro share a key, and the crates merge.
- A limit of a search only refuses: a cut the lazy covers did not finish
  is reported `heuristic` with its bound, never as exact.
- Indexing takes about 1.8 GB for some 15 s, and the run uses four jobs.

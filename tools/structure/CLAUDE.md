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
- Each table says on its first line how exact its numbers are. A measure
  added says it too. Read a number by the source it comes from: the
  compiler's names are exact, and rust-analyzer's index is the check on
  them.
- Indexing takes about 1.8 GB for some 15 s, and the run uses four jobs.

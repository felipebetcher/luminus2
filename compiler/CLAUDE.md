# The compiler

- A rule of the language has one implementation, in `luminus_rules`,
  over one type of value. The checker runs it over the block it
  writes, whose unknowns are open entries of the check, and the check
  that writes a block is the one check of it: what the rules typed
  (`Typed`) and the blocks that stood (`Admitted`) only the rules make.
  The rules run code of whoever drives them only inside a bracket, one
  function that closes it on every path and takes back only what a rule
  made. The checker searches and proposes; a rule decides.
- A type that holds an invariant has no public field and no public
  constructor. Only the functions that keep the invariant make a value of
  it.
- Use the structures of `luminus_structures`. A hash map or set is its
  `Map` or `Set`, which iterate in the order of their insertions, so no
  answer follows an order that changes between runs.
- The dependencies between crates are those of `architecture.md`.
- What keeps these is a type where a type can, then a lint
  (`clippy.toml`), then a rule of the tidy (`tidy/`, `cargo run -p
  luminus_tidy`), which reads the sources with no build. Where one of
  them refuses your change, read the reason it gives before you add an
  exception: most often the change belongs somewhere else. An exception
  is a mark beside the code, `// tidy(<rule>): <why>`, and a count raised
  in `tidy/src/counts.rs`.

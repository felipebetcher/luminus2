# The compiler

- A rule of the language has one implementation, in `luminus_kernel`. The
  rules are generic over the unknowns: the kernel uses them with none, the
  elaborator with its own. The elaborator searches and proposes; a rule
  decides.
- A type that holds an invariant has no public field and no public
  constructor. Only the functions that keep the invariant make a value of
  it.
- Use the structures of `luminus_structures`. A hash map or set is its
  `Map` or `Set`, which iterate in the order of their insertions, so no
  answer follows an order that changes between runs.
- The dependencies between crates are those of `architecture.md`.

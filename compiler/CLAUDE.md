# The compiler

- A rule of the language has one implementation, in `luminus_kernel`,
  over one type of value. The kernel runs it over a frozen block, which
  holds no unknown; the elaborator over the block it writes, whose
  unknowns are open entries of the check. The kernel runs no code of
  whoever drives it. The elaborator searches and proposes; a rule
  decides.
- A type that holds an invariant has no public field and no public
  constructor. Only the functions that keep the invariant make a value of
  it.
- Use the structures of `luminus_structures`. A hash map or set is its
  `Map` or `Set`, which iterate in the order of their insertions, so no
  answer follows an order that changes between runs.
- The dependencies between crates are those of `architecture.md`.

## What refuses a principle broken

Each principle of the project's `CLAUDE.md`, How a design is judged, and
what fails in the commit that breaks it: a type, a lint (`clippy.toml`)
or a line of the structure test (`luminus_cli/tests/structure.rs`), or
why nothing can.

- **The right structure, not tuning; the least that is the most
  capable.** Nothing can: whether a structure is the right one is a
  judgement of the design, which a review makes.
- **The general case.** A declaration of the library is named in one
  table, `roles!` (`luminus_elaborator`, `roles.rs`), and a role's
  expected type is checked at its attribute. A constructor of the library
  the kernel reads by its place is read through one table of names
  (`luminus_kernel`, `enumerations.rs`), which the role of its type checks
  the library against, and the structure test that each table is
  checked; a rule written later that reads one by a bare number, past
  that table, is refused by nothing but a review. Nothing more can be
  written: a name compared by hand is a string, which a scan cannot tell
  from a word of the language (`self`, `decide`) or an entry of a call a
  role states.
- **One place for each piece of information.** A table the elaborator
  keeps across steps is listed with what keeps it (`TABLES`), and an
  answer the kernel keeps takes what it read, which only the region
  makes (`answers.rs`, `Reads`).
- **One implementation of each thing.** Each question with one answerer
  is a line of `DECIDERS`; the elaborator names no builder of terms, and
  the oracle and the rules name nothing of the writer.
- **Equal by its shape.** Terms are interned by their builder, so equal
  shapes are one term; a `type` nothing binds is one block for each
  shape (`Kernel::admit_shape`); no map orders anything by an address,
  since every map iterates in the order of insertion (`clippy.toml`).
- **The cost follows what is read.** Every module states its cost at its
  top, or is listed with why it holds no algorithm (`COSTLESS`). Whether
  a count stays within what the module states is read in counts, by a
  program at a size and at twice it where one is written; nothing
  general refuses it.
- **Only what was asked for exists.** Nothing can: whether a thing is
  made before it is read is a property of when code runs, which no type
  or scan reads.
- **Whoever searches leaves evidence.** A frozen block's forms read
  `Never` where an unknown would stand, the oracle and the rules name
  nothing of the writer but the arm of the block in work, and no public
  function of the kernel takes code of its driver but those listed with
  their reason (`HANDED_CODE`).
- **Wait in place of doing again.** That two values differ has one maker
  (`No`, private), and so has a decider's refusal (`Failure::refuted`);
  an attempt is a closure and the stages are one driver (`DECIDERS`).
- **An answer keeps what it depended on.** As above, `Reads` and the
  tables of the elaborator; a checkpoint names every field it restores,
  so a field added does not compile until it says how it comes back.
- **A sequence is a loop over an array.** Every recursion passes a guard
  or is listed with what bounds it (`RECURSIONS`).
- **What is finished does not change.** A frozen `Block` has no method
  that changes it once shared by `Arc`, and a `Telescope` cannot be
  copied.
- **The types carry what a test would guard.** It is how each other
  principle is refused; nothing checks it in itself.
- **A defect that recurs is a defect of the structure.** A process: a
  unit's report names what refuses each defect it fixed
  (`scratchpad/foundation/units.md`).
- **A limit only refuses.** Every integer constant is said a bound or
  not (`CONSTANTS`), and the nets of tunings and shortcuts compare each
  report with the check as written.

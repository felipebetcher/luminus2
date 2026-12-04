# The search for tokens

The layer of the search for tokens and of the stages that fill what a
statement left open (`Tokens`), over the search for proofs
(`luminus_checker_search`), and the drivers of the rules of a part, a
call and a tuple that the search writes its moves through and the walk
its forms. It shows the walk its drivers, the stages, what it writes in
front of the statement in work and the methods of `Tokens` that change
its parts in work, its logs and the steps it keeps; its fields are
private to this crate.

What is written about a module is in the `//!` header of its file.

## Modules

- `called`: a call the checker writes over operands (`call_written`),
  the one driver of the rule of a call whose entries are filled
  (`fill_and_call`) and of a tuple so (`fill_and_tuple`), which a tuple
  of the source and the value of a tuple type alike are, an operand of
  the source walked by whoever writes the call (`WalkEntry`); what a call passes for a binder it leaves out
  (`left_out`, `answered_last`); and the value of a type with every
  entry left out (`built`, `constructed`).
- `checked`: the drivers of a part found where a type is asked: the
  rule `checked` (`checked`, `by_rule`), the one place where a part
  meets its type (`met`), by the rule, a list of cells as an array, an
  address viewed or a cast, where a part stands, and the
  one driver of the rule of a call and of a tuple (`driven`), which
  answers each step, where the place of a call meets its result before
  its entries (`meeting`).
- `fuel`: the fuel of a part whose bodies are in work (`Fuel`), and
  what a call passes for a binder that is a fuel (`at_call`).
- `in_front`: writing in front of the statement in work: a statement
  bound or reserved in front, a local opened in front into names for its
  fields (`opened_local`), the front a body is, and the names of a
  lambda's environment reserved in front.
- `layer`: this layer (`Tokens`): the statements reserved in front and
  the sequences that ended, the accesses thawed, the fuels of the join
  points, what a statement reserved in front gave, the uses of a
  lambda's environment, and the steps of this layer that wait
  (`waiting.rs`, `TokensStep`), which the walk takes up in turn with its
  own.
- `motives`: the one reading of the motive of a `match` off the type
  expected, its scrutinee abstracted where it is no variable
  (`motive_read_off`), which the rows and the search for tokens write
  their `match` with, and the exclusions of a default branch.
- `pieces`: the cut and the mend of an access to a record by field, and
  of a token of another former through its instance of `Shelled`, each
  of a family: the access's, read off the default of `Shell`, or the
  instance's; the mend derives its pieces in the rules' order and asks
  for each by the piece, which names its field (`Piece::field`).
- `proof_casts`: a value cast along the proofs in scope, once the
  unknowns the two types fix beside where they differ are solved, and
  along the proofs a search found (`cast_along`).
- `relation`: how two addresses stand to each other (`relation`,
  `is_at`), a range or a cell by a goal the search proves where it
  stands.
- `stages`: the one driver of the stages that fill what a statement
  left open, each in its order (`Stage`): the search for tokens, the
  value of a type of one value, the table of instances, a hypothesis,
  the decisions of proofs and the default, and again for an unknown a
  stage kept waiting once what it waited on woke (`woken`), taken up by
  the drain of this layer, which leaves a walk to the walk (`drain`); the
  one end of the hypotheses of a part whose binders close before its
  statement ends (`settled_in_scope`); and the one driver of a step that must answer where it stands, which presses
  what it waits on (`pressed`), given a `Boundary` only the places the
  text names make.
- `mod.rs`: the search for tokens: the requests of a call and
  the order they are answered in, what a request is and which
  candidates answer it (`request.rs`), the answer by an address
  and the one reader of the tokens at an address, through the class of
  its root (`address.rs`, `at_address`), a request whose address waits on a `match` answered
  under each constructor of its scrutinee, one that is no variable read
  over a variable that stands for it, the tokens each case finds
  taken apart in front by the `match` the program would write on the
  scrutinee (`cases.rs`), the
  mend (`mend.rs`), the cut and the mend of a token
  of another former than `Access` through its instance of `Divisible`,
  and its cut with a shell through its instance of `Shelled`
  (`divided.rs`), the cut of an array by range and by cell through its
  instance of `Sliceable`, the mend of its pieces in order of address
  and a cell forgotten at an index (`sliced.rs`), a cell seen as its
  bytes and back, and a narrower cell, through its instance of
  `Reinterpretable` (`reinterpreted.rs`), the moves of a view
  (`viewed.rs`), a fact thawed (`frozen.rs`), the place kept in front of
  its statement for a step that waits, where it is written once taken
  up, a request whose part the deciders cannot compare yet, its moves
  kept in a place and its token claimed until they are written, a request whose type waits claiming
  what it may come to, and the press of a claim where a later request or
  a meeting reads what it takes (`waiting.rs`),
  the moves written, each a call through the instance of a trait of
  `memory.lus` at the token's former (`moves.rs`: `split`, `joined`,
  `forgotten`, `moved_through`), and the errors (`errors.rs`).

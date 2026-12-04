# The terms

Core terms for the theory of `language/theory.md`: how a term is held, the
only way to make one, and the block a finished one is frozen into.

- A `TermBuilder` holds the terms of the block being written. Each
  constructor interns, so equal structure with equal names and sites is
  one `Term`. A variable is made from the `Variable` that `bind` gave and
  never from a number.
- A variable is held by the binders between it and its binder, and only
  this crate reads that count (`scope.rs`). Whoever reads a term asks
  what a variable names: among some binders innermost (`Index::among`),
  from a place of some depth (`Depth::binder_of`), or outside the term a
  walk began at (`Inside`, which follows the binders of the term and
  the solutions of unknowns read on the way). A place stands under a
  `Depth`, and a binder is a `BinderLevel`, the binders outside it. A
  reader that opens binders as it reads keeps them in an `Opened`. A
  term written at one depth is moved to stand at another
  (`TermBuilder::standing_here`, `standing_at`).
- An unknown belongs to the binders open when it was made. A mention of it
  says how many were opened since, its solution is a term under its own
  binders, held by the builder, and `freeze` writes the solution where the
  unknown stood. An unknown solved to a function that runs nowhere and
  applied is frozen as the body under the arguments (`block.rs`,
  `redex`), so no frozen term holds a function a solution was written
  as. `detach` sets the open binders aside, to write a term at another
  depth, and `detach_into` to stand in the scope of an unknown; each
  binder keeps the one it was opened inside, so the binders set aside
  are still known by their serials (`binder_serial`).
- A term is of one of two classes (`inferable.rs`): every term checks
  against a type, and an `Inferable` is one whose type the rules find
  from it, which only this crate makes. Where the rules infer a value,
  the function of a call, the value a field is read of, the scrutinee of
  a `match`, the value a statement opens or takes apart, the family and
  the proof of an `ap`, the proof of a `cast` and the parts of a
  primitive but those of an array and a list's proof, the builder takes
  an `Inferable`, and the
  form read back gives one. A constructor of a form that infers gives one; a
  function, a tuple and a sequence give a `Term`, and `Read::inferable`
  reads the class of a term by its form. The one way from a term that
  only checks to one that infers is the sequence that binds it with its
  type and gives its name (`TermBuilder::bound_with_type`). An unknown
  is solved to an `Inferable` (`solve`), and one that stands for a term
  under fewer binders (`standing_here`) is of that term's class, solved
  to it as it is made. A type stays a `Term`. The class is held nowhere:
  no word of a node, no table, and no byte of a block.
- A sequence is one term: statements that each bind names for those
  after them, then a result. A statement binds one name to a value of a
  type, or one name for each field of a value, or takes a value apart by
  its constructor (a case), or binds one name to a join point: a
  function that stands under that name too, with the positions of the
  binders its calls go down by or none for `unbounded`. The kind of a
  statement is `StatementKind`, and each walk matches all four.
- A constructor is numbered from zero in the order its `type` declares
  it, and its number is a `ConstructorNumber`, a type with no public
  field: no literal matches it and none makes it. Whoever reads a term
  takes it from a declaration, a `match` or a statement, enumerates a
  type's (`each`), reads an item of a list of them by it (`item`), or
  names the one constructor of a type of one (`ONLY`); the `kept` of a
  shell names one by a closed `Natural` (`of_natural`, `natural`). Its
  number is read and made only here and in the tables of the library's
  types (`luminus_cli/tests/structure.rs`, `RAW_CONSTRUCTOR_NUMBERS`).
- A case is the one eliminator of a value of a `type`: a motive, the
  type of the case under one name; and what takes each constructor. A
  case with no rest is a `match`, a form of its own (`Form::Match`,
  `Case`): its arms are the branch of each constructor that has one, by
  its number, and one branch for all the others; or, on a class of a
  quotient, the branch of its one constructor and the proof that it
  gives one value for related values, a branch under three names
  (`Arms`). So a proof beside other branches or a default cannot be
  written; whether the type is a quotient, and which constructors a
  default stands for or need no branch since no value of them reaches
  the case, the declaration says, and the rule of the case reads it
  (`luminus_typing`, `matching.rs`). A case that is a statement of a
  sequence (`SequenceStatement::Case`, `Take`) has its branches and its
  default, and a rest: the branch of one more constructor is the rest of
  its sequence, whose names are names of the sequence. The rest is one
  of the pairs of its arms, a pair of no branch, so its constructor has
  one place and no branch of it beside the rest can be written
  (`TakeBound::new` refuses one). A sequence ends in its result: so a
  case with no rest among the statements, and a sequence with no end,
  cannot be written. The last names of a branch, and of a rest, are its
  hypotheses, and the branch states the type of each, under the names
  before it. A binding by a pattern with `else` is a case with a rest,
  whose motive is the type of its sequence under a name nothing reads.
  So the two are one eliminator. A reader that needs only the case
  takes both alike at a cursor (`Form::case_at`, `CaseAt`), and asks
  what takes a constructor in one place (`CaseAt::taker`: its own
  branch, the default, the rest, or nothing). A reader that also needs
  what stands around the case has one entry for each form and shares
  one function after them: evaluation (`luminus_values`, `evaluate.rs`
  and `reads.rs`), the shape of a value (`luminus_typing`, `shape.rs`),
  the rule of the case (`matching.rs`, `eliminate` and
  `take_statement`) and the copy of an instance (`luminus_rules`,
  `copies.rs`). A map holds the branches a writer gives, one for each
  constructor (`ArmsBound`, `TakeBound`), and a
  sequence of many bindings is one node.
  A former states how many of its binders are parameters, and the
  width of the tag `tag(W)` fixes, one of four (`TagWidth`). A tuple type holds its
  fields as binders, a tuple is its fields, and a projection is a value
  and the number of a field.
- A binder of a function or of a function type, and a statement that
  binds one name, hold whether their type is written `constant T`
  (`Binder::constant`, `Bound::Bind`): a key, or a constant of a
  sequence. A binder holds too whether it takes a value in hand at each
  call (`Binder::in_hand`), which the checker alone writes, on the
  binder of a decided goal for a local in hand at its site. The bits are
  packed beside the mark, and `store.rs` reads the default of a packed
  binder in one place (`default_word`).
- A declared member holds the mark its name holds its value at, how
  many binders of its function type stand before `...` where it writes
  one, which only the C boundary reads, and the polarity of each binder
  where it is a former (`Polarities`, three bits a binder, a binder not
  stated mixed), which the walk of a type reads, and the binder whose
  value is the level it reaches, which `depth` reads
  (`Declaration::External`).
- A member is declared ahead of its body (`declare_ahead`): it has a type,
  and gets its body with `define`, or is a cell of static memory with
  `define_static_cell` (`Declaration::StaticCell`): a value of its type,
  an address, that does not unfold, beside the call of the static cell
  it was written as, which names what it holds when the program starts. A definition whose body its checker
  rewrote before its cycle closed is given the new one, defined anew on
  the clock (`rewrite_body`).
- A definition states whether it is an action, with a rank (`Acts`):
  whoever writes the block says so (`set_acts`), and the rules check it.
  A builder answers none for a definition not stated yet (`Read::acts`).
- A definition states how it ends (`Termination`): the position at which
  its cycle of calls was whole and the list its calls go down by.
  Whoever writes the block says so (`close_cycle`), with where each
  definition holds what may not end (`Holds`, a place of fields, alone
  or through another definition), and the rules check it. A
  builder has a clock, which advances at each declaration, each body
  and each cycle closed; a member holds where its type and its
  body were written (`Written`). A definition nobody closed is closed
  alone when the block is frozen.
- A member may be stated to be a name the rules know (`Known`): `Unit`,
  `Empty`, `Equal` with its `Unit` and its `Empty`, `Equivalent`,
  `Quotient` with its `Equivalent`, `Objective`, `Splits`, `Capturable`,
  `OneValue`,
  `Fractional`, whose instance at a former is the instance of `Splits`
  there (`Judgment::instanced_by`), the instance of a judgment at a former
  (`Instance`), a declared former
  the backend's table lays out or the rules of a cell read (`Former`),
  `Computes` with its
  `Equal`, the types of numbers (`Natural`, `Integer`, `List`, `Sign`,
  `Width`, `FixedInteger`), `Content` and `array_length`
  (`ArrayLength`), `replicate` (`Replicate`), `whole` and `size_of`
  (`Whole`, `SizeOf`), `layout` (`Layout`), `rep`
  and the words of the library it gives (`Rep`, `RepWord`), an
  allocator (`Allocates`), a static address (`StaticAddress`), an address at a constant
  range of an array and one at another type (`AtOffset`, `Retype`), an
  address moved to another number (`WithAddress`), the
  trait of a cut by field with no shell (`Divisible`) and the one with a
  shell (`Shelled`), `outer` (`Outer`), `pack` and
  `unpack` (`Packing`), `from_bits` (`FromBits`), `lane` (`Lane`),
  `splat` and `insert` (`VectorLiteral`), `Part`, a fraction type
  with its laws (`Fraction`, `FractionLaw`), an operation of a number
  system, whichever the system (`Operation`), and a view of a type into
  one (`View`, `bits_of` among them). A member states whether
  it gives a proof at any arguments (`gives_proof`), and whether a
  definition unfolds only on closed arguments (`only_when_closed`,
  `#[unfolds_only_when_closed]`). Whoever writes the
  block says both, and the rules check the shape of the one and the
  type of the other.
- What a block states of a member beside its terms is one `Stated`:
  whether it acts, how it ends, the name it is and whether it gives a
  proof, and of a former the indices it declares logs, each with the
  member its monoid is (`Log`), which no rule reads. It names members
  by the imports of its block, so it leaves the block only through `Stated::renamed`, which takes each table apart
  whole: freezing goes through it, and a table
  added, or a member named in one, does not compile until it is
  renamed there.
- A number is one node that states its type, its sign and its
  magnitude, words of 32 bits in the node; `Offset` is a closed number
  more than a term, `.Successor` that many times in one node; a list is
  one node of its type and its items. Whatever their size, each is one
  structure and nests nothing.
- A block states what its check reads that no term of it need mention
  (`state_rule`, `Block::rules`): the lemma of each rule of computation,
  and each member of a role a rule asks for by the member the role
  names (`Known::stating`, `Stating`): what reads the number of an
  integer of a fixed type, `from_bits`, the words of `rep`, a fraction
  type and its laws; and `layout` and `replicate`, which name no member. Each is a mention, copied by `freeze` as any term,
  so the member is an import and has a site where its block has
  levels. No term of a member writes that site, so it is no level a
  mention of the block reads (`levels.rs`).
- `arithmetic.rs` is the problem a decided hole is read into (unknowns
  of two sorts, facts strict or not, differences, guarded facts, which
  unknowns stand for products)
  and the certificate that refutes it, its steps in preorder, held as
  words in its node. `Products` multiplies two forms out over that table
  and numbers a product it has none for: the rules' check and the
  search that writes a `Multiply` both go through it. `Decided` is the
  term of a hole the checker decided, closed: a function type over the
  locals it reads and its hypotheses to what it proves, how many of its
  binders are locals, and those words.
- A primitive is an operation only the checker writes, one form over a
  fixed set (`Form::Primitive`, `Primitive`): the type it states, and a
  variant for each operation that holds its parts by name, a part the
  rules infer as an `Inferable`, so no count of parts and no flag says
  what a part is. A walk of the children takes the parts of any
  primitive in the order a node holds them (`Primitive::parts`), and a
  rule matches the variant. `FieldAddress` is the address of a field of
  the record of a constructor in the cell at an address, of the type
  `Pointer` of the cell of the field; `Cut` the cut of an access to a
  record, of the tuple type of its pieces; `Mend` the mend, of the type
  of the access it gives, from its shell and its pieces; `CutThrough`
  and `MendThrough`, through an instance of `Divisible`, which stands in
  the place of the shell, are the cut and the mend of a token of another
  former; a cut through an instance of `Shelled` is that of an access,
  its pieces and its shell of the instance's family, and its mend takes
  the shell alone; `View` the address of a cell of a some-type at values
  of the binders it leaves out, of `Pointer` of the value's type at
  them; `Viewed` a move of a view, into it or back, of the type of the
  access it gives; `Array` the values of an array where code runs, with
  the type of its cells, and `RepeatedArray` one item repeated; `Sized`
  a list of cells seen as an array, with the proof of its length and
  the mention of `array_length` that states it; `Tag` the value in a
  cell read for its tag through a token at the cell, of the cell's
  type, the scrutinee of a `match` on an address. The builder is given
  the variant (`WrittenPrimitive`), and a block read from bytes whose
  record of a primitive is none is refused (`read_primitive`).
- `Cast` and `Ap` are terms only the checker writes: a value seen at
  another type along a proof that the two types are equal, and the proof
  that a family gives equal types at two equal values.
- `freeze_apart` sets groups of members apart, each that mentions no
  other member of the builder in a block of its own, which the block
  then imports, and renumbers the members that stay; `freeze_group`
  writes the block one group would be set apart in, with none of the
  rules the check read. Each names the sites a group it reaches wrote as
  paths under the mention of the group's block, and gives the paths
  that reach one group twice (`Reached`). A
  block numbers the positions of its clock from one, with no gap. `Block::shape` is what a
  block is written of, whole and owned, the key of a block that is its
  shape.
- `freeze` gives a `Block`: the members of one block of the program
  (definitions, declared members, formers and their constructors) and the
  terms they reach. It is immutable and shared by `Arc`. A node holds a
  field of 24 bits, so a block of more members or imports, or a term
  under more binders, is refused at freeze (`FreezeError::TooLarge`):
  the builder writes on and records it, and no node is made past it.
- A block holds no number of the run. A mention names a member of its own
  block, or a slot of the block's imports, which holds the other block. So
  there is no signature here: a block reaches all it mentions, and which
  blocks stand is the rules' to say (`Admitted`).
- `bytes.rs` writes a frozen block as bytes and reads it back
  (`Block::to_bytes`, `from_bytes`): its tables word for word, each
  import as the number its writer gives it, and no levels, nor the
  paths named for them past every site the terms write
  (`Block::forget_levels`). The bytes begin with `FORMAT`. Bytes whose
  record of a primitive, a sequence or a `match` its form cannot read
  whole are refused there, once (`read_primitive`, `sequence_stands`).
  No crate of the compiler reads them yet.
- `Read` is how a builder and a block are read alike, one form at a time.
  A reader of a block sees no unknown, by type. `Read::tag` is the form
  of a term without its parts (`Tag`), for a rule that asks no more.
- The place in the source is not in a term. A name is in a binder and in
  the table of names of its block. A site is a number of its block on a
  mention and on a sort, but a sort at the lowest level (`lowest`), which
  names no level; one read under a mention of another block is a
  path, a pair in a table of the block. A site also notes the import a
  mention there names, and so does a site of a value a proposer offers
  with no term written (`mention_read_at`). What a block states of a
  site is read whole (`Read::of_site`), so whoever writes a site again
  takes both. A mention of a block with no
  level writes no site, so two such mentions are one term.
- A frozen block holds each structure once, and its sites beside the
  structures (`share.rs`): a `Term` is a structure and where its sites
  start, and a node says where the sites of each child start. So two
  terms that differ only by their sites are one node, and a builder,
  which writes a site in its node, is read the same way with every
  start at zero. `Term::structure` is the key of an answer that reads
  no level.
- A block states its universe levels in a table (`levels.rs`): the facts
  `lower + steps <= upper` between its sites, a rank for each level it
  raised, the pairs of mentions that are one, the sort of each `type`
  defined as a `max`, and where each site a term of a member writes
  stands. The table is written when the block is admitted, before it is
  shared: what the check that wrote the block kept as its rules asked,
  and the ranks a proposer found, which the admission then checks
  (`luminus_rules`, `admitted.rs`). A mention of a member
  reads a level only where a term of a member writes a site that is no
  constant (`Block::has_levels`): a site only the check writes beside
  the terms is the block's own.

- A function type and a function hold their kind (`Kinded`): where the
  body runs, in the program, nowhere, as a token, or in the checker
  (`Kind::Checked`, a result `constant U`), packed in the three bits of
  the head word. In a
  builder the kind may be an unknown that stands for one not found yet
  (`TermBuilder::kind_unknown`, `find_kind`); freezing writes the kind
  found in its place and refuses one with none, so a block states
  every kind.

A form whose rule the rules do not have yet is added as a new tag when
its rule is; `store.rs` lists the layout. A tag is a `Tag`, and every
walk of the store (`Form`, freeze, sharing) matches each with no arm for
the others, as every `match` of the crate names each variant (the lints
at `lib.rs`), so a new tag does not compile until each says what its
children are. The first word of a statement and of a node that binds
names packs a count over two bits, written and read by `head_word`,
`head_count` and `head_kind` alone; the word that holds the default of a
packed binder refuses past its 28 bits (`with_default_word`), and so
does the word of a primitive, past a constructor of 28 bits
(`pack_primitive`): the builder records it and `freeze` refuses the
block (`FreezeError::TooLarge`).

It depends on `luminus_structures`.

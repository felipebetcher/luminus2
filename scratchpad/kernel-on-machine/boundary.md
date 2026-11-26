# The engine's boundary

Where the interface of `engine.md` (sections 1 to 6) ends and the
engine's inside begins: what the sessions that write the inside fill,
and what the crates over the engine are migrated against before it
exists. The inside follows `../proof/Engine.v`; this says how it meets
the Rust around it.

## Three crates, two lines

| Crate | What it is | Who reads it |
|---|---|---|
| `luminus_rules` | the interface: the traits a language implements, the requests a rule awaits, the listing, and one module, `engine`, the crossing | every language; the engine through `engine` alone |
| `luminus_machine` | the inside: groups, layers, the tell, tasks, barriers, faults, the explanation | its public face, by the crates over the engine |
| the crates over the engine (`luminus_checker`, `luminus_elaboration`, `luminus_kernel`'s `oracle/conductor.rs`) | languages | nothing of the inside |

The first line is `luminus_rules::engine`. A language never names it;
the engine reads a language only through it. The second line is the face
of `luminus_machine` (below): the crates over the engine call it to run a
language, and see nothing else of the machine.

## The face of `luminus_machine`

Written in `compiler/crates/luminus_machine/src/lib.rs`, with every body
`unimplemented!` naming the step of `RUST.md` that fills it. The engine
sessions keep the signatures and fill the bodies; a change of signature
is a change of this document and of `MIGRATION.md`.

| Item | What it is | Engine.v |
|---|---|---|
| `Machine::conduct(rules, world, blocks: &[Posed])` | each block's question asked once, in a group of its own | `start` |
| `Machine::run(&mut self, limit: u64) -> Ending` | steps until none is left, or `limit` steps; a limit only refuses | `run` |
| `Machine::draw_order(&mut self, seed: u64)` | the steps taken in an order drawn from `seed` | the orders of the search |
| `Machine::verdict::<Q>(&self, block: Q) -> Option<Result<Q::Answer, Refusal>>` | the block's verdict, where it has left; a refusal the explanation found is the world's `Runs::fault` | `verdict` |
| `Machine::fault(&self) -> Option<Fault>` | the fault of the rules the run ended at | `fault_now` |
| `Machine::facts(&self) -> Vec<(Owned, Erased)>` | each fact Root holds, with its value read as its `Holds` | `facts` of Root |
| `Machine::counts(&self) -> Counts`, `steps_taken` | what the run did, counted; no step reads it | the search's counts |
| `Machine::every_order(&mut self, cap) -> Reached` | every order from the run's state, each step enabled taken from a copy, alike states one: the states, meetings, equations, part holes and barriers the model counts; the run left as it was | the search |
| `Ending` | `Done`, `Stopped` (the limit), `Faulted` | |
| `Fault` | `FedBack`, `OneHoleTwoUnknowns`, `Unmeasured`, `Alike` | `fault` |
| `Counts` | rules run, rounds, rounds again, answered at once, meetings, equation tasks, part holes made, barriers taken | `RUST.md`, what is counted |

## What the inside reads of a language

The engine is generic over `R: Rules<'w, W>` and `W: Runs`. Of
`Rules`, it calls the erased reads below and no listing method; each is
one field of `Engine.v`'s `language`. Every datum crosses as a
`ValueId`: equality and a hash, no order, no number. The kind of a datum
crosses as its `TypeId`.

| `Rules` method | `Engine.v` | What it gives |
|---|---|---|
| `declared(posed) -> Option<Declared>` | `stage`, `holds_to_end`, `assumption`, `block_question` | a question (`Posing::Question`, whether it is a block's, what it assumes), an action, or a choice with its stage and whether it holds to the end; its subject |
| `answer_join(question, one, other)` | `answer_join` | two answers in no order; `None` refuses |
| `candidates`, `start`, `start_guard`, `resume`, `copy`, `remove` | `rule`, `perform` | a rule's run, its frames in the listing's tables; a choice's run is started as an action's |
| `start_equation(frames, one, other) -> Option<FrameRef>` | `equation` | the language's equation of two values, a run that acts; `None` where the language declares no `Solution` |
| `place(posed, world, descriptions) -> Option<Place>` | `place_of_action`, `place_of_question` | where a run of a question, an action or a choice stands, read with what the makers of its holes said; none for a question about no node, so a run stands at the innermost question or action it runs that is placed |
| `compare(one, other, contents) -> Ordering` | `action_before` | two choices at one stage and place: of two kinds, by where the language first lists a rule of each; of one kind, by structure |
| `fact_join(fact, one, other, world)` | `join` | a `Lattice` join or a `Total` union, in no order; `None` refuses |
| `is_final(fact, value, world)` | `is_final` | |
| `least(fact) -> Option<ValueId>` | `whole` | the least value of a fact read whole; none for one read as told |
| `fact_holds(fact) -> TypeId` | | the kind of what a fact holds, to hand its value back |
| `compare_facts(one, other, contents) -> Ordering` | `fact_before` | two facts of one block: of two kinds, by where the language lists them; of one kind, by their forms (`Fact: ContentOrder`). The engine puts the block first, in the order the blocks were asked, so a fault names the least fact |
| `fact_values(fact, value, world, each) -> ValueId` | `settled_value` of a fact's value, as a block leaves | the value with each value of the solution it holds handed to `each` and replaced by what it gives (`Lattice::with_values`, `Total::with_values`), so a block that leaves gives its facts read through its store, whatever their kind |
| `solution() -> Option<TypeId>` | | the kind of the language's values, to hand them back (`engine::erased`) |
| `hole_value(hole, world)` | `of_hole` | the value that is the hole |
| `shape(value, world, parts) -> Shape<ValueId>` | `shape_of` | a hole, a head (its word) over parts, `Other`, `Waits` |
| `with_parts(head, parts, world)` | `rebuild` | the imitation |
| `depth(value, world)` | `depth` | the measure every walk down a value ends on |
| `part(of, head, index, before, world, descriptions) -> Erased` | the parts of `make_parts` | the description of a part hole, read with what `of`'s maker said; `before` the part holes of the same imitation made before it, in order, so the engine makes a head's parts from the first |
| `compare_values(one, other, contents)`, `compare_heads` | `value_before` | two values, two heads, by structure |
| `description_rank(kind) -> u32` | the order of holes | where a kind of description stands among those the language lists, the solution's own where `equation` lists it, each other where `description` does: what orders two holes of two kinds |
| `describes(description, world) -> Option<Place>` | the place of a hole | where a hole stands, read as the description's kind: the solution's own, or one listed with `description` |
| `described()` | the order of holes | the order by structure of the solution's descriptions, which a part of an imitation is described by; a hole a rule makes carries its description's order in `MakeHole` |

The world gives the rest: `Runs::stores`, the stores the order by
structure follows a handle into; `Runs::fault`, the error of a refused
block; and the runs' state and fuel, as today.

## The protocol

A rule's run yields a `Verb` and is resumed with a `Reply`. Each verb is
one constructor of `Engine.v`'s `prog`:

| `Verb` | `prog` | `Reply` |
|---|---|---|
| `Ask(posed)` | `Ask` | `Answer` |
| `Require(posed, answer)` | `Require` | `Done` |
| `Post(posed)` | `Post` | `Done` |
| `AtLeast(fact, value)` | `AtLeast` | `Done` |
| `FinalValue(fact)` | `FinalValue` | `Value` |
| `WholeValue(acting, fact)` | `WholeValue` | `Value` |
| `Head(hole)` | `HeadOf` | `Datum`, of the `solution()` kind |
| `Bound(decided)` | `Bound` | `Datum`, of the `solution()` kind |
| `SettledValue(acting, hole)` | `SettledValue` | `Datum`, of the `solution()` kind |
| `KnownBy(acting, until)` | `KnownBy` | `Run` to the body; `Ended` or `NotKnown` to the run as the frame kept it |
| `MakeHole { description, making, order, .. }` | `MakeHole`, `MakeDecided`; a name is a `MakeHole` no rule tells; `order` is the description's kind's order by structure (`engine::compare_described`, `described_kind`) | `Made` |
| `Tell(acting, hole, value)` | `Tell` | `Done` |
| `TellFact(fact, value)` | `TellFact` | `Done` |
| `Decide(acting, decided, value)` | `Decide` | `Done` |
| `Open(acting)`, `Close(answer)` | `Attempt` | `Run` to the body, then `Ended` to the run copied at `Open` |

A description and a set read in order are no verbs: they read content,
which never changes, and step nothing. The inside lends its reader of them
(`engine::Content`, by `engine::reading`) around each run it takes up, and
a run reads them where it awaits them, as calls (`runs/content.rs`).

A rule cannot write a verb that acts: `Acting` has no constructor outside
`luminus_rules`, and the listing makes one only for an action, a choice,
the language's equation and a block's try. A question's run that yields
`Tell` cannot be written.

## What the inside makes

Only through `luminus_rules::engine`, which `clippy.toml` refuses
everywhere and the machine allows where it mints:
- `hole(number, making)`: a hole, numbered by the engine, made as the
  description's type says (`Making`: told, decided, or a name, which the
  inside keeps as any hole and no rule tells); `number` and
  `decided_number` read it back. The number is the engine's; its order is
  `earlier` of names, never a rule's.
- `erased(kind, word)` and `parts_of`: a datum handed back with its kind,
  which a rule reads only as that kind.
- `taken_back()`: the engine's refusal, which no rule can make.
- `descriptions(&|hole| ..)`: what the makers of holes said, read off
  the engine's names, handed to `place` and `part` (`Descriptions`).
- `Conflict` and `Met`, handed to `Runs::fault`, a choice named there
  read by `Posed::action`; `Waited`, what a stuck
  task waited on. `Met::Unmet` carries the required answer and what the
  question gave, `Met::Unequal` the equation's refusal: what the world
  needs to say the error, and nothing a root's order reads but what
  `Engine.v`'s `met` holds.

## Rules the inside keeps

- **No order of a name.** No order the inside takes reads a type's
  name: where two kinds tie, of choices, of descriptions or of facts, the
  order is where the language lists them, stated once and on purpose, so a rename
  or a moved file changes nothing (`a_moved_language_counts_alike`).
- **No order of a `ValueId`.** It has none. Where the engine needs an
  order of data (the least choice, a class of `Other` values, the sides
  of an equation, a fault, a root), it calls `compare`,
  `compare_values`, `compare_heads` or the order a description's kind
  carries, with a `Contents` of `Runs::stores` and its own order of holes
  (`Contents::with_holes`): by block, then by how a hole is made, a
  decided hole first, then by the name of its description's kind, then
  by its description. A rule that reads in order a
  set that may hold a hole hands it over (`in_order`): the inside's
  reader answers it in the run with `engine::in_order` and those same
  contents, the array kept in `Runs::kept`.
- **Every question and action has a rule.** `Engine.v`'s `rule` and
  `perform` are total, and `rules/DRules.v`'s `rule_of` refuses where no
  rule of the listing is left. So what no rule applies to, every guard
  having said no or none naming it, is refused with the listing's
  refusal `NoRule`, a refusal of data its asker reads as any other, and
  never with the engine's, which an attempt failed or stuck gives.
- **A place is the language's.** The inside reads a run's place from
  `place` and a hole's from `describes`, and orders places as the text.
- **One solution, one equation.** A listing declares at most one
  `Solution` (`EquationKey`); `start_equation` gives the run of its
  equation, which the inside runs as a task under the mark 3 and keeps
  what it writes until it accepts (`engine.md`, section 8).
- **The net.** With `--permute`, the inside joins every pair of a fact
  both ways through `fact_join` and compares, runs `start_equation` both
  ways where a pair has no imitation and compares what each told, and
  faults `Alike` where `compare` finds two distinct choices equal.

## How the crates over the engine build before the inside

They name `luminus_rules` and the face above. The face compiles with its
bodies unimplemented, so `cargo check -p luminus_checker` reads every
signature it is migrated against; nothing of the old machine is kept. A
test that runs a program waits for the inside.

## What the reference needs of the face

The tests of the reference (`luminus_machine/tests/reference.rs`, its
language in `tests/reference/language.rs`) run each program of
`../proof/search/` on the face above, in the engine's order and in
three drawn ones, and compare each block's verdict, the fault and the
facts Root holds, and each refused block's error, with what the model
says (`tests/reference/README.md`).
The model says more, and the face lacks what reads it:

- **Every order, for the counts.** The model's counts (states, meetings,
  equation tasks, part holes, barriers) are taken over every order at
  once, alike states merged (`RUST.md`, The reference). `Counts` counts
  one run, so it is no match for them. `Machine::every_order` takes them
  as the search does: the state copied whole, every step enabled in it
  taken on a copy, and a state's fingerprint by what `alike` reads
  (`luminus_machine`, `orders.rs`).
- **The value a hole is settled at.** The model gives, for each hole
  Root made and for each hole a block's group made when the block left,
  the value it is settled at, or none. The face reads no hole once the
  run has ended. It needs that read, with the hole named as the model
  names it: its block and what its maker said, or a part of a hole's
  imitation by head and index.
- **Each block's roots.** The model gives, for each block, the roots of
  its own explanation and its error's candidates, the roots at the least
  place (`tests/reference/README.md`). The face gives each refused
  block's error to the world (`Runs::fault`), which the tests keep and
  read back from the block's verdict, and compare with the candidates.
  `Machine::errors` gives what the world said of every root of a refused
  block, which the core reads for each member's error; its body is the
  inside's.
- **Which root a verdict carries.** The engine tells the world each root
  of each refused block (`Runs::fault`, engine.md section 10), and
  `Machine::verdict` gives a refused block "what the world says of its
  error": which of its roots' refusals that is, the face does not say.
  The tests take any of the block's own roots.
- **A block whose rule opens no try.** In `Engine.v` a block's rule runs
  in the block's group, and opens the block's try only where its first
  step is an attempt; most programs of the reference open none. The
  listing's `block` always runs the rule in the try. The reference poses
  such a block as a question that is not `Question::BLOCK`, its rule
  listed by `answer`, and names the block's facts by a `BLOCK` question
  of the same number. `Machine::conduct` must take any question as a
  block, run its rule in the block's group, and take the facts named by
  the block's number as that block's.

Until the face has them, the tests compare what it reads, and the
counts, the settled values and each block's roots but its error go
unchecked.

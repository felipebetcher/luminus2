# Architecture

The compiler is eleven crates. A dependency points down this table, and no
crate depends on one below it.

| Crate | Holds | Depends on |
|---|---|---|
| `luminus_structures` | the structures every crate uses | nothing |
| `luminus_terms` | core terms, their constructors, the frozen block | structures |
| `luminus_kernel` | the rules of the language, once, and the check of a finished block | terms, structures |
| `luminus_diagnostics` | errors as data, and how one is written | structures |
| `luminus_syntax` | tokens and the tree of the source | diagnostics, structures |
| `luminus_decide` | the search that decides a hole | terms, kernel, structures |
| `luminus_elaborator` | the source into terms | syntax, terms, kernel, decide, diagnostics, structures |
| `luminus_cache` | what a run keeps for the next: bytes under the hash of a question | nothing |
| `luminus_records` | the record of a block: the block with what it read, as bytes, and its key | elaborator, kernel, syntax, terms, cache, structures |
| `luminus_backend` | erasure and code | nothing |
| `luminus_cli` | the program `luminus` | records, cache, elaborator, decide, kernel, syntax, diagnostics, terms, structures |

The elaborator elaborates: it turns the source into terms, searches and
proposes. The kernel verifies: it holds the rules, and a block stands only
through it. Whoever needs a rule calls the kernel. The kernel calls nothing
above it.

## A block

The unit that passes between crates is the block of `language/theory.md`:
the top-level statements that mention one another through a forward
declaration, or one other top-level statement. A file's blocks are the
strongly connected parts of its mentions, each after those it mentions,
in the order of the statement where each and all it mentions are written. It is
written in a `TermBuilder` and frozen into a `Block`, immutable and shared
by `Arc`. A block names a member of another block through its own table
of imports, which holds that block, so the terms need no table of every
definition: a block reaches all it mentions, from any thread, with no lock.

Two types say how far a block has come. A `Block` is proposed: anyone
freezes one. An `Admitted` is a block the kernel checked, and only
`Kernel::admit` makes one, in one walk of the terms: it is shown the
block before the block is shared, and gives it back shared, stating what
the walk derived of its levels. What must read only checked definitions, as the
backend and a verdict kept for another run, takes an `Admitted`. What a
block gives the file (`luminus_elaborator`, `Elaborated`) holds the
`Admitted` of a block that stood and reads its block from it; one that
did not stand holds its block bare, and no record is made of it.

A `type` that nothing binds is its shape (`language/syntax.md`, A `type`
inside another value), and a block is the one object of a shape: each
member is one member of one block, compared by its address. So such a
`type` that mentions no other member of its block is a block of its own,
one in the run for each shape, as Unison names a structural type by the
hash of what it is written of. The elaborator writes it in the block in
work and freezes it alone once it has its last constructor
(`luminus_terms`, `freeze_group`); the kernel keeps the first block of
each shape admitted, by its words and the names of its constructors,
beside the blocks admitted (`Kernel::admit_shape`); the block that wrote
it imports that block when it freezes (`freeze_apart`). No module owns
it: a file reads its constructors through an earlier block of the file
or a module below it that writes it (`Below`), never through a module
it does not reach, which may have written the shape first, and no rank
or message reads which module that is.

## Who runs the rules

The rules are the methods of `Check` in `luminus_kernel`, which is not
generic over who runs it. A check holds its block in work (`Work`): the
kernel's is a frozen block, whose terms hold no unknown, since its forms
read `Never` where one would stand; an elaborator's is the writer of the
block it is writing, whose unknowns are open entries of the check. Both
go through the same evaluation, conversion and telescope, over one type
of value, and every rule reaches the writer through the one door of the
work, whose arm for a frozen block writes nothing and holds no open
entry.

The kernel runs no code of whoever drives it. What the check does around
code of the driver is a bracket (`luminus_kernel`, `count.rs`,
`Bracket`): a part walked in a record of its own, a question aside, a
statement in front, a walk taken up where it stood. The kernel gives a
mark where the bracket opens, the driver runs its code, and the function
the mark is given back to closes it, taking what the code answered, so
the path that failed is closed as the one that did not. This is how
Lean's `MetaM` holds a bracket over `CoreM` (`withNewMCtxDepth`, a
`try` and `finally` in the elaborator's monad) and Idris 2's `Core` a
`Ref` (`wrapRef`), with the difference that a Rust error is an answer:
the close takes it. Brackets nest, and one left open where the member is
settled, or closed out of turn, is refused in every build
(`Wrong::LeftOpen`). A question the kernel asks in the middle of a rule
is a step the driver advances (the reading of a goal's head,
`Check::goal_read`) or data the driver gives (the defaults no rule finds,
the members a verdict leans on, the facts of the walk of a judgment,
whose premises the walk hands back where it reads them, owed). The one
call of the kernel is whoever finds the ranks of levels, asked as each
fact comes, since its answer steers the walk where a rule asks whether
two mentions are one: it is handed the facts by a shared reference and
trusted for nothing. It and the proposer's own search whether a lemma
states a rule, which the kernel never runs, are listed with their reason
(`luminus_cli/tests/structure.rs`, `HANDED_CODE`).

The elaborator holds the check and its own state side by side
(`Elaborator`, `luminus_elaborator`, `elaboration.rs`), which
`elaborate` makes, walks the block with, and takes apart once the walk
is done to freeze the check. A function of the elaborator is given both; a function
of the kernel is given the check alone, and reaches nothing of the
elaborator by its type. Each bracket the elaborator runs its code inside
is a method of `Elaborator`, which opens it, runs the code and closes it on
every path; so does a level of its walk that nests, run on the stack
the check grows (`Check::stack`), so one bound holds over the kernel's
walks and the elaborator's.

Conversion calls no one. It answers equal, apart, or blocked
(`luminus_kernel`, `undecided.rs`): blocked holds the pairs it could not
decide, each a value headed by an unsolved unknown against the other
value, or a pair whose difference read one, with the unknown it waits
on. The two values convert exactly where every pair does, and apart is
given only where nothing read waits on an unknown, so a later solution
never turns a no into a yes. Conversion goes on past a pair it cannot
decide, so a pair apart decides whatever the order of the pairs. Apart
says only that the two differ: it holds no pair, and a comparison that
answers it has caused nothing to be solved. A rule answers a blocked
comparison to its driver as a step (below). A question the elaborator
asks the kernel, a fit or a value applied by the proposer, answers what
it left blocked beside its answer (`Fitted`), whose answer comes only
once the asker says what came of the pairs; a conversion the elaborator
asks is conversion alone. The kernel calls no one: the elaborator
solves from the pairs in one place (`unify.rs`, `undecided`) and asks
the rest again, never the two values whole. A
check a rule makes of what it derives itself, or a lookup, solves
nothing and is conversion alone. Whoever
needs more than the answer asks for it: where two types differ is the
same comparison, going on past every pair apart, which gives the pairs
blocked beside them (`Check::blocked_beside`). What an answer that two
values differ holds is a type parameter of the answer, so the two are
one text and a caller that asks only the answer pays nothing for it.

Typing is shared in full. A rule of typing owns its steps and its checks
and is given each part by its driver. The kernel's driver walks a
finished term; the elaborator's walks the source. A rule whose premises
depend on the premises before it is a value its driver advances, as a
rule is in Andromeda's nucleus (`luminus_kernel`, `call.rs`, whose top
says the pattern: the rule of a call and of a tuple; `parts.rs`: a rule
whose every premise is a part, as `cast`, `ap`, `decided` and the rules
of a cell; `matching.rs`: a `match` and a statement that takes a value
apart). Its first step says what it asks next; the
driver walks that part its own way and answers the step with it; the
rule checks the part and answers its next step, and the last answers
the whole typed. Every rule of typing is such a value (`binders.rs`: a
function type, a tuple type and a function; `typing.rs`, `join.rs`:
the statements of a sequence, the join point and the label;
`admit.rs`: a declared type and the body of a definition; `typed.rs`:
a part found where a type is asked). Each value is taken by the method that advances it,
so a driver gives a part only where a step asks it, and once, and has
the result only from the last step. A step whose comparison conversion
leaves blocked answers that it waits, with the pairs and the two types,
having done nothing it must undo: the driver solves from the pairs or
keeps them to ask again, answers what came of it, and the rule goes on
from that step, with nothing walked again. The rule calls nothing of
its driver, which holds it between two steps. What the rule puts in
force for a part, as the refinement of a branch, the step that asks the
part holds while the driver walks it, and the answer ends; so does a
binder the writer opened, which stays open in the rule across the
driver's walk of what stands under it and closes in its last step, and
each step that asks a part carries what was bound since the step
before. A driver that stops between two steps drops the rule: an
attempt given up takes back the check, the unknowns, the logs and where
the writer stood, and a statement that failed leaves nothing past
itself. A rule writes its own
node, through the work of its check: the elaborator's `Writer`, which
holds the builder of the block and gives no one else a term of it, or
the kernel's `Frozen`, which reads the node that is there. The node is
one type for both (`Fresh`): a node to write, or the term read. So the
elaborator writes no term and types none, and a rule has one text.

What crosses between a rule and a driver is made by a rule
(`luminus_kernel`, `typed.rs`). A part is a `Typed`: its term, its type,
and what the count holds of its walk, which no driver can write. Each
driver walks every part between `Check::part_begins` and `part_ends`, so a part carries the
record of the events of its walk, and the rule that takes it places the
record where it stands, once, wherever the part was walked: where
nothing is counted, for what its walk owes alone. A part no rule takes
is given up, and its record is read nowhere; one neither taken nor
given up is refused at the replay in every build (`PartDropped`), a
fault of the driver, never a silence. A rule enters the position of a part
before the step that asks it, and a part a rule made with no walk of
its own is taken only in the position it was made in (`Misplaced`); a
part stands twice only where nothing is counted (`Check::again`). The
type a rule asks a part at is an `Expected`, which only a rule makes. A
value written back as a term is quote, which is in the kernel and is
reached only by a check that writes; its answer is
typed by the kernel's driver before a rule takes it, and a comparison
that driver leaves blocked is handed back to the elaborator, which asks
it again (`Check::take_handed_back`). What the elaborator
searches, the solution of an unknown, it writes through quote too, and
the kernel checks it against the unknown's type as it gives it (Unknowns).

## A call

The kernel is shown every argument of a call and searches for none. What
a call of the source leaves out, the elaborator finds and writes. The
rule of a call asks its driver each binder, with its type under the
arguments before it and its default as a value there; the elaborator's
driver (`luminus_elaborator`, `call.rs`, `driven`) answers the entry
the source writes, or an unknown for a binder left out. The entries of a call, a constructor, a tuple, a lambda and a
pattern are read against the binders in one place: by name, a bare name
as the binder of its name where the callee is counted, and the rest by
position over the binders that write no default.

A token left out is given last, with the binders left out its type
reads: a variable stands for each while the other arguments are walked,
the rule answers a step there before it asks them again, and the
elaborator searches for the token at that step, among the tokens no use on the
path spent (`luminus_elaborator`, `tokens/`), so what a later argument
bound in front gave back is in scope, and so is each move it writes. A
token no candidate answers is built where the module may write its
constructor. Each thing the search does to a token is a move, a call
through an instance of a trait of `memory.lus` at the token's former,
bound in front of the statement (`luminus_elaborator`, `tokens/moves.rs`):
`split` and `joined` through `Fractional`, `forgotten` through
`Forgettable`, `thawed` and the freeze after it through `Freezable`. The
instance is the one the table holds at the former, or, at a spine head
`r.f`, the field of `r` whose type is the trait at a family headed by
`r.f` (`instance_of`); its binders are the token's arguments but those
its family abstracts, and its premises are decided where the move's
statement ends. A request whose part the deciders cannot compare yet,
because a hypothesis they read waits on an unknown, waits: a statement is
reserved in front for its moves, its binder is the token that statement
will hold, and its moves are written there once the unknown is solved, a
step of the walk taken up at its mark (`tokens/waiting.rs`). It claims its
token, a row of the unknowns taken back with them; a request left to the
end of its statement whose type is not known yet claims what that type
may come to. A later request on the path that a claim could answer
presses it where it stands, the comparisons it waits on asked at last and
then the defaults, and waits on it only if it still holds; so requests at
one token are answered in the order of the source. A reading of what a
path leaves where it meets another (an end of a `match`, a call of a
loop) presses the claims of moves reserved on it the same way, since
their names have no type until the moves are written, and one that still
holds there is LUS2002 for what it waits on. A unit that adds a move adds a trait and its instances,
and calls `moved_through` with a `Held`; the search names no token former
but the kernel's cut of an access (`luminus_cli/tests/structure.rs`,
`TOKEN_ROLES`). An address is a root and its steps, each read by the
kernel's one reader (`luminus_kernel`, `cells.rs`, `address_step`):
a field of the record of a constructor (`FieldAt`: a record is the case
of its one constructor, a variant in a cell that of the one its token
states), a range, a cell, a view of a cell of a some-type, and a cell
seen at another type, `retype` (its bytes, a cell over bytes, a narrower
cell). Each kind of step gives its relation to
another (`luminus_elaborator`, `addresses.rs`), its cut and its mend. A
field step is cut and mended by a rule of the kernel, since its pieces
are the record's fields, a tuple no declaration states for every record:
an access with its shell, a token of another former that holds its
content through its instance of `Shelled`, with a shell that names its
family, and one that holds none through its instance of `Divisible`,
which takes the shell's place (`divided.rs` of each crate). A range and a
cell are cut and mended by moves, calls through an instance of
`Sliceable` (`moved_through`), whose types a declaration states: the
pieces that tile an address are mended in order of address, each cast
to its cut of the content along decided equality (`tokens/sliced.rs`).
Ranges under a range are read as one step, so a piece has one window
below its array (`addresses.rs`, `read`). So is a cell seen at another
type, through `Reinterpretable` of `bytes.lus`
(`tokens/reinterpreted.rs`): to the bytes, a range of them cut, and from
them to the cell asked, the value `Valid` reads off the bytes proved
where the move is written.
A view is cut and mended by the two moves of a view, one rule of the
kernel (`cell_views.rs`), since no declaration states them for every
some-type: a request at a view takes the access to the cell there, and
one at the cell takes the access at a view of it back
(`luminus_elaborator`, `tokens/viewed.rs`). A unit that adds a kind of step adds its variant of `AddressStep`, its
relation in `step_relation`, and its cut and its mend in `cut_down` and
the mend. An unknown made for a binder left out
carries what fills it. When its
statement ends, each unknown the statement made that unification left
open is given to the first stage that answers for it, from one list run
by one driver (`unify.rs`, `stages`): the search for a token, the value
of its type where the type has one, the instances and the hypotheses in
scope, the decisions of proofs, then its default. Every unknown of the
statement takes a stage before any takes the next, so every default
comes last; a stage that reads an unknown not solved yet waits on it,
and the driver offers it the list again once it is solved.
A default is the equation of the binder with it, a comparison as any:
where its value reads an unknown the binder's scope cannot write yet,
as a binder of an earlier field that the end of the definition fixes,
it waits on that unknown and is taken up once it is solved.
A stage that a later phase builds has its place there. What no stage
fills stays open until the definition ends, and is then named in the
error.

## A sequence

A block of statements is one term, a sequence: statements that each bind
names for those after them, then a result. Its names are one frame of the
environment, which evaluation, the rule of typing, the elaborator, quote
and freeze each fill or copy in a loop, so a body costs its statements
and nests no deeper for their number. The rule gives each name a binding:
a local that has a value. It is the local wherever it is mentioned, so a
type that names it holds the name, and it opens to its value where a rule
needs it, as a definition does. A record, which is a tuple type or a
`type` of one constructor, is read by its fields alone: a pattern on one
is a statement that binds a name for each field, a field is a projection,
and conversion has eta for it.

A loop, a function written in a body that calls itself, and the code a
jump goes to are one statement: a join point, a function bound by a
statement of its sequence, typed in the scope around it under its own
name, whose name is never a value (`luminus_kernel`, `join.rs`). The
code after a part that jumps out of itself is a label: a join point
whose body is the rest of the same sequence, so a body with a jump in
every statement is one frame, as it is with none. It is
code of the function around it: it reads the locals around it, refined
or bound to values, with nothing closed over, and a value used once it
is given as an argument. Its statement states the binders its calls go
down by, or that it is `unbounded`. An evaluated sequence gives its name
a head that opens behind the guard of a list, so nothing holds a cycle.
A write to a local is a new binding of the name; a part that writes a
local bound outside it gives what is read of its writes beside its
value, opened in front of its statement, so a sequence stays flat. A
statement bound in front of another is counted where that one began,
as the kernel walks it among the statements of its sequence.

Where a statement ends, each index of a token it made that is built over
the index before, as `.Prepend(e, done)` of a trace or
`with_last(items, item)` of an `ArrayList`, is bound to an erased local
with no name, which every later term writes in its place, and every
reader reads the local as the index it stands for. So a chain of N
steps is N names and N nodes. Written out in the type of each later
token it would be N nodes copied into each of up to N types, N² in all.

## Depth

No walk is refused for the depth of the stack of a thread. Evaluation is
a machine whose stack is in the heap (`luminus_kernel`, `evaluate.rs`):
a chain of definitions or of bindings that each wait on the one before,
and a function that calls itself and reads the answer, cost an entry of
a few bytes a link, and the steps of the check are their bound. Two
values that both wait are compared in their depth: a side that waits
through a spine of eliminations is opened to its weak head once, each
elimination run once on what its head comes to, and a level found to
wait is not walked to its head again while nothing it read changed. A
spine of calls and projections whose head is a variable or an unknown
waits on that head, which each level holds, so no level walks to it. The
parser, the scan of a file into blocks, freeze and the cycles of
termination loop over stacks of their own, and so does conversion, a
machine whose stack of rests is in the heap and bounded by the bytes of
the check (`convert.rs`): a value nested a hundred thousand deep through
any of its fields is compared in one loop. Every other walk nests as
what it reads nests, a term, a value or a type, and is a recursion: the
typing rules under both drivers, quote, and a question conversion asks
of another rule that compares again (the class of a type, the type of a
value that waits, a cast opened by its rules, the row of an equality).
Each level of those goes through `Check::nested`,
or the elaborator's `Elaborator::nested` on the same stack (`Check::stack`),
which goes on to a new stack where the one in use is near its end
(`luminus_structures`, `GrowingStack`), up to the bytes `Limits::stack`
allows. So a check starts on any thread, and reserves nothing it does
not reach. A recursion that passes no guard is bounded by construction,
and `luminus_cli/tests/structure.rs` lists each with its bound; the
programs are checked again on threads of the smallest stacks, where one
that nests with what it reads overflows.

A structure that holds others of its kind by `Arc`, in a chain as long as
a program, drops them in a loop (`Block`, `Module`, the tree of the
rules), so dropping a chain does not nest.

## Space

The values of a check are indices into the tables of its region, and
the rules hold them in frames nobody can walk. So what is freed inside
a check is what one run of the machine of evaluation made: there the
control and the stack of the machine, the cells the run wrote into
older values and the answers it kept are every root. A collection
marks from them and slides the kept values down in their order
(`luminus_kernel`, `collect.rs`), while the run goes on and when it
ends. What is older than the run never moves.

A collection alone would free nothing, since the cell of each neutral
holds the next step of its reduction. Two rules make the steps
unreachable. A forced suspension is its value. A neutral whose steps
end at a value that is no neutral, with nothing read that a refinement
gave, has that value for its cell; the steps were a shortcut for
conversion, which makes a step again where it wants one, and what a
rule of computation reads of a value that still waits. A member
mentioned under one reading is one value, so the body of a definition is
held once, and a term in an environment is one value, its suspension,
which a part holds, a rule that asks the term again reads, and the
machine reads where it meets the term at a subject (`luminus_kernel`,
`evaluate.rs`, One value of a term). So a value found once is the value
an answer kept of it is keyed by, wherever it is asked again.

A check keeps answers to read again: the pairs conversion found one,
the types it found, what an elimination gives through a spine, that a
neutral waits, what the walk of a type found (`luminus_kernel`,
`answers.rs`). Each is kept with what it read that may change, a
refinement, an unknown not solved or the position in the block, and
lives as long as that holds; one that read nothing lasts the check.

So a check holds what its rules made outside the machine, what each
run gave back, and the stack of the run in work: a recursion that is
not a tail call holds its depth while it runs, and nothing follows the
steps taken. `Limits::space` bounds the bytes, asked after a
collection.

## A match

The kernel's `match` refines, and nothing is compiled to a recursor. A
`type` states which of its binders are parameters; the rest are indices,
which the result of each constructor fixes. For each constructor the rule
unifies the indices of the type of the scrutinee with those of the
constructor, then the scrutinee with the constructor over its fields, by
rules tried in one order over one list: no search, and each step an
equivalence. A constructor that does not fit needs no branch. The branch
of one that fits is checked with each variable the unification defined
as a binding, in place, for the extent of the branch: nothing is
substituted in the context, and what the check found under a definition
is forgotten when it ends. The rule is a value (`luminus_kernel`,
`matching.rs`): the step that asks a branch holds its refinement in
force while the driver walks the branch, and the answer ends it, so a
branch is given only under its own refinement and no refinement outlives
its step; a driver that leaves work under a branch keeps the refinement
and stands under it again to take the work up (`Check::refinement`,
`refine_to`). A constructor that fits and has no branch is the step's
refusal, which names it. Both runs of the rules take the same
unification, so the elaborator writes no proof of it and the kernel
trusts none. What the unification could not decide is a hypothesis: a
branch binds, after its fields, an erased variable for each equation
left, and the term states the type of each, which the rule checks
against its own equation. So the proofs of block 4 and a binder left out
read what a branch knows as they read any local.

A `match` holds a branch for each constructor that has one and may hold
one for all the others, so it costs its branches whatever the type has.
The branch for the others does not take the value apart: the one use a
`match` makes of a scrutinee used once is that branch's to make, and
where rule 5 asks how many constructors fit, those it stands for are
each asked when the count is replayed.
Where paths meet, at the end of a block, of the branches of a `match` or
at the exits of a loop, the tokens that cross are known once every end
is walked: the first end that falls through fixes them, every other
answers each by the search, and the parts of their types that differ
open, erased fields of the result, or, over a variable, the `match` of
the variable over what each end leaves. So the result is an unknown each
end waits on as a step of the walk, solved when the part is walked, and
each end then gives its value or its tuple where it stood
(`luminus_elaborator`, `meetings.rs`): no branch is walked twice. Which
part a block ends is read from the walk by the block's node, never from
the type it is checked against (`writes.rs`, `hand_on`). A rule that
reads the result before its ends are walked, a `cast` or a join point
that takes no value used once, decides the meeting first, with nothing
crossing.

The head of a loop, where its entry and its calls meet, is the same
rule over paths the body has not reached yet (`luminus_elaborator`,
`heads.rs`). Each argument of the type of a value carried with parts,
a type among them, is a part: an unknown made outside the join point, a
function of its written variables and of the erased binders of the parts
up to its own, one for each part, each of the type of the part's place
read over the parts before it, so the binders are a telescope by
construction. The body is walked once; each call records the token that
answers each value carried and waits on the head as a step of the walk
(`Step::Turn`). Once the body is walked each part is decided over the
paths by simultaneous rounds, kept, following a written variable, or
opened to its binder, a part whose type names an opened part with it, and
each call is made where it stood with what its path recorded, which the
kernel checks against the join point's telescope as any call. A step
that takes a value apart where it stands, as a read of a cell does, cannot
wait for that: a part its reading rests on is kept there, and a call
that changes it does not fit. Such a step reads through one door,
`heads::where_it_stands`, which takes what the reading rested on from
the kernel's record of what a reading met (`Check::rested_on`), or from
the unknown a reading refused for. A rule of the kernel whose premises
are parts, the cut, the mend and the address of a field among them,
reads each part before it takes it, writing nothing, and where that
reading meets an unknown the step rests (`PartStep::Rests`): its one
driver keeps through the door what the reading met and asks again
(`luminus_elaborator`, `parts.rs`). A token whose address starts from a
part not decided is kept by the search under no root
(`addresses::Root::Waiting`) and read only where a search at an address
compares with it, so an address no step reads stays open to the
decision. A
comparison as it stands is the door itself: the kernel answers equal,
apart, or the unknowns it waits on (`AsItStands`), and the elaborator's
`converts_as_it_stands` keeps a part those reach and compares again, so
no step takes a part not decided for one apart; a meeting, a head's
decision and the reading of a goal, where a part that differs opens or
proves less, ask `converts_with_parts_open`. A part
is solved by no solution that makes an unknown beside it
(`Restricts::Nothing`). The exits of the loop are a meeting of their own,
decided after the head.

A `match` on an address takes apart the value in the cell where it
lies: its scrutinee is that value read for its tag through the access or
the shell at the cell, which it looks at and does not take
(`luminus_kernel`, `tags.rs`, `Primitive::Tag`; `luminus_elaborator`,
`tags.rs`), so each branch refines the value and the access with it, and
the count reads the `match` as one that looks at a tag in the cell.

A binding by a pattern is a statement of its sequence that takes the
value apart, the other constructors going to branches of their own, so a
block of such statements is one frame.

The elaborator writes the rows of the source as that one level of
constructors: a tree that splits the first place in reading order where
the first row has a constructor, the rows that test nothing there going
to the default branch. The motive is the type expected, since a variable
is refined where it stands; for a scrutinee that is no variable, each
value of that type that converts with the scrutinee is written as the
motive's binder. An unknown made before a branch is not solved inside it
with what only the branch knows, and work left under a branch is taken
up under it. A binding whose pattern has sides is the `match` of its
sides, each giving the tuple of the names it bound, and a statement that
opens the tuple, so the rest of the block is read once.

Some value of a type is a tuple type, and positivity is one read of the
value of each field of the types of a block.

## Propositions and equality

Conversion is untyped, and three of its rules ask what a value is of:
two proofs of one proposition are one, two tokens of one type are one,
and a type of one value has eta. The first two are answered with no
type found. The class of a type says whether it is a proposition or a
token; a variable has the class of its type, a member states whether it
gives a proof, and a neutral holds one bit that says each of its
eliminations is a call or a projection. So two proofs are told in O(1),
before either is opened, and no proof term is walked or unfolded. The
type of a value that waits is found only where the answer would
otherwise be that two values differ, and kept.

The names the rules know, `Equal` among them, are members of ordinary
blocks. A block states which of its members they are, and the kernel
checks the shape each rule reads, so no table of the run holds them.

`Equal(T, a, b)` stays that former as a value, and a `match` on a proof
of it refines as on any `type` with an index. What it stands for by the
head of `T` is found where a rule needs it: conversion at two types that
would differ, and the rules of a call, a function, a tuple and a field
on a proof, which get a telescope that gives the types of the row. A
`cast` is a term the checker writes and a neutral as a value. It
computes by the heads of its two types and on its value, never on its
proof, and it is its value between two types that convert. Those rules
compare, so they stand with conversion and not with evaluation: reading
the head of a value opens a cast, and evaluating a term does not. The
elaborator writes one where a `match` on a proof of `Equal` gives data,
and wherever a part meets a type expected that it does not fit
(`expression::checked`, the one place they meet): where the two types
are one function, any function, at arguments that a proof in scope or a
decider shows equal, the part is cast along each pair, with the family
the type with a variable at the place of the pair. Where the two hold
unknowns, the cast first asks where they differ and solves the pairs
blocked beside the pairs apart, all of them or none, so what it casts
along does not follow the order of the pairs.

## Modules

A file is a module, and a module is never a term. The language lets one
stand only on the right of a definition or of a pattern and at the head
of a path, so every path through a module is resolved where it is
written, to the member it ends in, and the kernel is shown a mention of
that member: it sees finished blocks and nothing to resolve. A
definition whose value is nothing but such a path binds its name to the
module or to the member itself, at the top level and in a block, so a
type exported again is the same member and nothing unfolds.

A file that is checked is a `Module` (`luminus_elaborator`, `names.rs`):
its names, each with whether it is `public` and what it stands for, the
constructors of its types, and its rules of computation. It is frozen
and shared by `Arc`. A file that reaches it copies nothing: a field is
one lookup, and the names of the prelude are looked up in the prelude's
module, last, wherever a file binds none. `Program` is the scope outside
every file: the roots, what each path written reaches, each module, and
the module of each block by the address of the block, which is how a
type that reached a file by computation is told to be another module's.

The modules a file reaches are known from its syntax alone: a path whose
head is a root that no local, and no statement of the top level before
it, hides. So the graph is read before anything is elaborated
(`luminus_cli`, `sources.rs`), a wave of files at a time, and a module
is loaded when first reached. The order of a run is by height, the
longest chain of modules below a module, then by path (`order.rs`): the
modules of one height reach none of each other and are elaborated at
the same time, each reading the frozen modules below it with no lock.

Names, paths and visibility are the elaborator's, and the kernel checks
nothing of them. Visibility says what a source may name, and the kernel
never sees the source: a type found by unfolding a `public` function of
another module is written back with the private members it computes to,
so a rule of the kernel on mentions would refuse valid blocks. What
`language/tokens.md` promises of a private constructor, that every
value of the type comes out of a function of its module, therefore
rests on the elaborator: on one lookup that every way of writing a
constructor goes through (`Elaboration::may_write`), on the one that
reads a name of another module (`Module::field`), and on the search for
tokens asking the first before it builds or opens a value.

What a block read outside itself is three lists (`Elaborated`): each
name it looked up in a module with whether it was found, absent or not
`public`; each part of a member the rules read, the rules on a member
among them, which a rule notes where it asks whether the member has
one; and what it asked of the file and the run beside those
(`luminus_elaborator`, `outside.rs`): a name of the file, a path, a
root, a role, a row of the library a rule asked, an instance at a slot
the elaborator asked the table, the constructors of a `type` and the
symbol of an external. Each question has one function that answers
it, which the elaboration asks. The parts the rules read are noted only
where whoever elaborates asks (`Reads`): a run that keeps records, so a
run that keeps none notes no read, and a record is written only of an
elaboration that kept them. A record of a block kept across runs
holds for as long as those answer the same (What a run keeps).

## Rules of computation

A rule of computation is the type of its lemma and is stored nowhere
else. The rules in force somewhere are a persistent map from the head of
a left side to a tree of the left sides on it, keyed by the address of a
block and a member, so a version of it is a value: the names of a file
hold the rules of the lemmas of the blocks before, in the order the
blocks of the file stand in, and a block is elaborated under that version
whatever order a run takes. A rule is stated in the file of the head of
its left side, so the rules on a head of another module are those of
that module, whole: the program keeps them by the address of each block
of the module, and a check is given the rules of its file and that map
before a rule runs (`InForce`), and finds the rules on a head by its
block. Nothing is merged for a file that reaches many modules.

A call that is stuck is read by a rule where the head of a value is read
and where conversion opens it; evaluation fires none. The tree proposes a
rule and the values of its parameters. The call is then compared with the
left side at those values, and is the right side there: a reading rests
on conversion and on the lemma. The two sides are read under a mention of
the lemma, which the block in work states, so the lemma is an import as
any member, its levels are those of one mention, and the kernel reads the
rules a block states and no other. A block mentions only blocks admitted
before it, so no rule is read inside the block of its lemma.

The kernel checks nothing of what keeps conversion a decision: that a
rule ends, that its critical pairs with the other rules join and that it
joins the definitions are asked by the elaborator where the lemma is
declared (`luminus_kernel`, `rule_stands.rs`), with the rules in scope
and the order of the definitions, which no block holds. The rules of a
file keep, beside the trees, the statuses under which each of its rules
ends, so a member has one status in every rule. A set of rules that does
not end reaches the bound of a check, which refuses.

A rule with a condition is in a tree of its own on its head, which
conversion never reads, and no block states one. The two decided
procedures read it (`luminus_elaborator`, `conditional.rs`) over the
nodes of a congruence closure: the tree proposes the values of the
parameters its left side names, reading at each position it names a
call every member of the class there (`Check::conditional_matches`
with `Classes`, E-matching), each condition is a part of the goal
asked of the driver, and the instance is the lemma at those values and
at the proofs, a hypothesis the kernel types as any call, given to the
closure as an equation. Each instance is tried once for its rule and
the classes it binds, in rounds until none is new. A condition neither
proved nor refuted is split on its decision (`cases.rs`).

## Numbers

A number, a closed number more than a value, and a list are each one
node of the term that states its type (`luminus_terms`: `Number`,
`Offset`, `List`), and one kind of value of the kernel: a closed
`Natural` in binary, a closed number more than a value that is no
number, an integer of a fixed type as a sign and a magnitude, a list as
a run of values. So a numeral costs its bits to read, to hold, to
compare and to add, a list of a million items is one node walked by a
loop, and nothing costs the value of a number.

`Natural`, `Integer`, `List`, `Sign`, `Width` and `FixedInteger` are
types of the library, and the functions the kernel computes in binary
are definitions of the library by recursion. A block states which
member is which, as it does for `Equal`, and the kernel checks each
statement: the shape of a type, and for a function the equations that
define it on `.Zero` and `.Successor`, by conversion on variables with
nothing computed in binary. What is trusted is that the routines of
`luminus_structures::natural` compute the functions of arithmetic
(`luminus_kernel`, `numbers.rs`, gives the argument). One function
reads a number or a list as the constructor it stands for, for a
`match`, the unification of indices, a row of `Equal`, a `cast` and a
rule of computation; a number written in the left side of a rule is one
position of it.

Conversion reads two values with an arithmetic head as linear forms
(`arithmetic.rs`). Two integers of a fixed type are equal where their
numbers are. The type is declared before the members that read its
numbers, so no statement of its block can name them: the block in work
states the member it read, as it states a rule of computation.

The elaborator types a literal by the type expected of it. Where that
type is an unknown the literal waits, and when its definition ends it
is of the `Natural`, or of the `Integer` below zero, where nothing
runs, and LUS2002 where code runs. An operator is a role, by one
table (`luminus_elaborator`, `operators.rs`), and the call is written
as any call.

## Decided holes

A `_` whose type is a goal is decided at the end of its statement by
one driver (`luminus_elaborator`, `deciders.rs`): a decider is chosen by
the role of the goal's head, read a step at a time, and answers with a
proof, a failure, not its goal, or the unknown it waits on. The driver
stands where the hole was made, opens a function type into hypotheses,
writes the proof through one writer of the kernel (`proof.rs`, whose
`ProofPart` holds a `decided` term too), keeps a wait, asks a
contradiction in scope where the goal was not proved, then splits it by
cases on what it waits on (`cases.rs`), and reports. A proof is found as
parts and written once, at the hole: a branch of a proof by cases, and a
part of a goal, are goals with the hypotheses they hold, never holes. A
goal is an `Expected` (`Check::as_type`), and every value a decider
builds a goal or a proof from is made by the rule of a call over values
(`luminus_kernel`, `writer/applied.rs`): each value fitted to its binder,
so a goal of the wrong type is refused where it is made, with both
types, and no rule-less builder of values is the elaborator's. The
deciders are each in the module of what they decide: the arithmetic
(`decided.rs`), decided equality (`equality.rs`), the judgments
(`judgment.rs`), `Full` and `Filled` (`contents.rs`), `Valid` and
`Kept` (`valid.rs`), a disjunction (`disjunction.rs`).

A goal of arithmetic is decided so (`decided.rs`). Three crates share the work, each
once. The kernel reads the goal and the types of the hypotheses into a
problem (`luminus_kernel`, `reading.rs`): unknowns, facts, differences and
guarded facts (`luminus_terms`, `arithmetic.rs`). `luminus_decide`
searches it with a simplex and gives a certificate. The kernel checks
the certificate by adding and multiplying integers (`certificate.rs`),
and every step must be read: an end reaches it through the facts each
step reads. The searcher cuts its certificate to the steps the kernel's
check reads (`luminus_kernel`, `reach`; `luminus_decide`, `cut`), so the
rule that checks a certificate is the one that trims it.
The elaborator runs the reading to search and the kernel runs it again
to check, so nothing of a reading is stored and the two cannot read two
problems. A closed number is read as what it computes to, whatever was
computed before, for the same reason.

The hole is a `decided` term, closed, applied at its site: its goal is
a function type of a binder for each local it reads and one for each
hypothesis the certificate names, at the type the reading read it at,
to what it proves; the term says how many binders are locals, and holds
its certificate. The hole is that term applied to the locals and to the
hypotheses, which the rule of a call checks at the binders, as any
arguments. The kernel types the goal where no local is visible, so a
decided term that reads its scope cannot stand, and reads the problem
over the goal's own variables: a value given at the site to a local the
proof was read over, as a call of a signature that holds one gives its
binders, reaches only what it is applied to, never the problem the
certificate refutes. A hypothesis no step read names, a fact of a
judgment no part of its walk is first answered by, and a `respects` a
`match` owes none of are refused (`luminus_kernel`, `asked.rs`), so a
term says no more than was checked. A local with a value (a binding, or
a variable a branch defined) that is no proof is no binder: it is
written where it is mentioned as its value, so the closed term reads
what the site reads. A proof is read by its type alone and stays a
binder. As a value it is a proof nothing opens, so two decided holes
with one goal are one value. What a reading reads beside the terms, the
rules of computation and the instances of the table, is stated by the
block the term stands in, so a writer that writes a decided term into
another block reads it there (`writer/quote.rs`, `decided_reads`). A function of
numbers the reading reads by its rule is stated by the block, one role
whatever its number system (`Known::Operation`), and the kernel checks
the statement: by the equations of the `Natural`, by the reading at each
run of constructors of its operands, or by the body of a fraction type
(`known.rs`, `stated_operation`).

A hole of `Equal` at any type, or one the arithmetic does not refute,
is decided by the congruence closure of the equations in scope
(`luminus_elaborator`, `equality.rs`). The elaborator reads the goal and
the hypotheses into nodes, `luminus_decide` closes them and explains
what it found (`closure.rs`), and the explanation is written as a term
of the lemmas of the prelude, one statement for each step, which the
kernel writes and types where the hole stands (`luminus_kernel`,
`proof.rs`). Nothing of the closure is trusted: the kernel types the
proof in the frozen block as any term, and taking constructors apart,
two constructors that meet and a value that is its own part are each a
rule it has already, the rows of `Equal` and the unification of a
`match`.

## Traits and instances

A trait is a `type`, and an instance a value of it, given as a key.
Two instances at one type are two values, and a call that names one runs
that one. A binder of a trait left out takes the instance of the table
(`language/tokens.md`, The table of instances): the declaration written
`#[instance]` at the slot of the trait and the former at the head of the
type, or of the body of a family of types, as `Fractional` of a token as a
function of its part (`Check::family_head`). The table is the elaborator's (`luminus_elaborator`,
`operators.rs`). Each module holds the instances it declares by slot, and
only the module of the trait or of the former may declare one, so a slot
is read in at most two modules and coherence needs no check across the
run. An operator is the member the field of the instance of its trait
holds at the former of its operands, read from the instance admitted and
kept for the run, and the field of the instance itself where it calls no
member of its own, as a default the trait writes; so is a call of the function of an operation on its
operands alone, `Less(a, b)` being `a < b`. An instance counts from its
statement on, as a name does, so the blocks of a file are found from its
syntax before any type. An instance is given at the
end of the statement of the binder, after unification and before a
default, and at the end of the definition where the head was open then;
the block states it as the argument of the key, and the kernel checks it
as it checks any key: of its type, closed, computed. So the kernel holds
no table and searches nothing, and two fillings at one type are one
term, which phase 27 compiles once. What a key's argument is asked, that it holds no action
where the callee's type calls through it, is asked at the replay of the
count where the argument was filled later (`count.rs`, `CalledThrough`).

Every member of the library the compiler reads plays a role, which its
declaration states (`#[role(name)]`, `language/library.md`, Roles). A
role is a variant of one enum, `Role`, looked up in one place
(`luminus_elaborator`, `roles.rs`), which `structure.rs` guards: no name
of a scope is searched, so a file that binds the role's name to
something else changes no role. The run knows the one declaration of
each role from the syntax before it checks anything, and loads every
module of roles; each module keeps the roles its blocks play. A
declaration is checked where it plays its role, by each reader it has: a
kernel `Known` by its rule when the block states it, and a role the
elaborator writes into terms against the type it writes it at, written
once beside its variant as source text whose names are roles
(`roles.rs`, `fits_expected`).

## Classes and the count of uses

The class of a type is found on its value, after substitution: whether a
value of it is in the program and whether it is used once, each yes, no
or not known (`luminus_kernel`, `class.rs`). A binder holds its value as
its mark and that class say. The backend erases by the same answer.

A `type` of the block in work has its class with its last constructor.
A class found before that is not final: it is not kept, and what a rule
owes of it is asked when the block ends.

The kind of a function type that states none is found from the classes
of its binders and of its result where the type is written, and the
term holds it: it does not follow what an instance makes of the result,
since a field of that type holds a code address or none whatever the
value. Where a class it reads waits on an unknown, or is of a `type`
that lacks constructors, an unknown of whoever writes the block stands
for the kind in the term. The first is found when the unknown it waits
on is solved, and what read the kind meanwhile waited as on any
unknown; a function written against such a type is walked as one that
runs, and the replay of the count reads the kind. The second kinds are
found together when the `type` has its last constructor, from the least
up, so they are the least that agree with the classes; a rule that
branches on one before then waits on its unknown, as on any, and
finding the kinds wakes it. A block is written once. Freezing writes each kind found in its
term, so a frozen block states every kind and the kernel reads it as
stated.

The count of uses is a log (`count.rs`) and its replay (`replay.rs`): one
engine over the paths, and analyses that each keep their own state, the
count among them. A rule of typing
says where each part it asks for stands, erased, given to a binder, the
result of a function, and logs each local bound and each use; neither
driver counts. One engine replays the log, each event once, in the
order of the source: a use fills the slot of its local, a second use is
refused where it stands, and the branches of a `match` are joined on a
trail of the slots they filled. The kernel writes and replays the log of
a frozen block as the elaborator does of the block it writes, so a count
that is wrong is refused by the kernel whatever the elaborator said. The
kernel replays a member once it is whole. The elaborator replays each
statement of a sequence of the definition's own once it is finished,
where no attempt is open and every unknown so far is solved, so that no
class it reads waits, and what is left when the definition is whole: a
statement is read where it ends, whatever order its unknowns were solved
in, and the cost of each is its own events. It writes each fault at the
places the walk gave: the use, and the first use or the end of the path
that lacks one.

## Actions

Each definition of a frozen block states whether it is an action, with a
rank (`luminus_terms`, `Acts`). The elaborator writes it and the kernel
checks it with no search. While a body is typed, the rule of a mention and
the rule of a call log each reason the definition has to be an action, and
the replay of the count keeps those that stand where code runs. A
definition stated no action has no reason that holds; one stated an action
has a reason of its own, or mentions a member of its block stated at a
lower rank, so the set is the least one and no member is an action through
itself (`luminus_kernel`, `action.rs`).

The rule of a call answers whether the call is a term. One that is not
gives a new value that only its type speaks of, and that value always has
a name: a rule refuses such a call inside a part it looks at or gives to a
binder. So the elaborator writes that part as a statement in front of the
statement in work, in the sequence of the block, of the function body or
of the branch around it, and gives the name. A definition that is an
action never unfolds, and nothing else of such a call is ever evaluated.

An elaborator does not know, while it writes a cycle, which members their
bodies make actions. It reads a member not decided as none, and the rules
say where they leaned on that: the call is bound as a binding whose value
is an unknown until the block ends, so a rule that needs the value waits
on it as on any unknown, and a comparison that still waits when its
statement ends is kept to the end of the block. When the block ends, one
walk over the reasons gives every action and its rank; each such binding
is then a new value or its call, and the comparisons kept are asked
again. Only comparisons wait for the answer, so nothing that runs after
it finds a reason, and the block is written once.

A function written whole as a field of a record, in the value of a
top-level definition, is written as a member of its own, and the field
holds its name: the record is no action whatever the function runs.

A function with no `->` gives the `Unit` the rules know and states that
it runs, so with a binder used once it is the type written `-> Unit`,
and a block with no value is the value of the type expected with every
entry left out.

## Constants and keys

`constant` is a bit of a binder and of a statement of a sequence, not a
term: a binder written `name: constant T` of a function is a key, and a
statement so written binds a constant. `constant e` elsewhere where
code runs is such a statement bound in front of its statement. The value
of a key at a call that is compiled, of a constant, and of a definition
of class `free` at the top level is what the checker computes, and the
kernel is shown it as written and computes it again, so the two count
the same steps (`luminus_kernel`, `constant.rs`). Two questions are
asked of it. That it is closed is read off the log of the count, as
Davies and Pfenning type the term of a box with the ordinary context
emptied: a use there of a local that is a variable of the program is
refused, by a closed bit each slot carries, and a binding is closed
where its value is. That it computes is asked at the replay, where the
unknowns it waited on are solved: its normal form is a value form, or
waits only on a key or a constant of the definition in work, which each
copy of the definition is given. A key is a binder its function's type
calls through, so a call through one is a term. A binder whose type is
a sort or a family of types of a function that runs is a key without
the word. A function a block binds by name that has one is a member of
its own over the locals it closes over (lambda lifting,
`luminus_elaborator`, `local.rs`): its signature is read once where it
is written, the kernel's rule says whether it chooses at compile time,
and the member's declared type is that reading written back with a
binder before its own for each local (`Check::written_over_locals`).

A copy of a definition is keyed by the member and the value forms of
its keys and of its `Type` binders, each read as a structure, equal by
its shape; a function value by the term it was made from and what it
captured, never by its body (phase 27, as Zig keys an instance by its
generic owner and its interned comptime arguments, and rustc by the
value trees of its generic arguments). An instance of a trait is a key
and is compared the same way (phase 15). Within a check a constant
mentioned by name is one neutral, so it is computed once in each check
that reads it; across checks, the record of a computed constant is
keyed by the structure of its closed term (phases 31 and 32).

The copies a program makes are found from every definition that runs
(`luminus_kernel`, `copies.rs`): the replay of each definition keeps
each call compiled at value forms of its callee's instance binders, and
when the block ends each such copy is walked with every copy it demands,
each once, at its values, for what it owes: a constant that computes, a
layout for each binder that runs, what crosses to C, and no binder
erased that runs. What stops one is said at the call that chose the
values. No walk meets a cycle that grows: an instance argument that
grows around a cycle of calls is refused first (LUS6004), by the graph
of ECMA-335 II.9.2 over instance binders.

A declared function computes where its result names its value: an
integer of a fixed type and an equation of its number at a closed
number (`equation.rs`). It is read by the shape of its type alone, and
where a rule that compares opens a neutral, through one list of those
steps that `Check::weak_head` and conversion both ask.

## Termination

Each definition of a frozen block states how it ends (`luminus_terms`,
`Termination`): a list of its parameters and of ranks, and the position at
which its cycle of calls was whole. The elaborator writes it and the
kernel checks it with no search. While a body is typed, the rule of a
mention logs each mention of a definition of the block whose cycle is not
whole, and the rule of a call adds what each argument is of the
parameters of the definition in work: the parameter itself, a piece of
it, or neither, read off the value of the argument. A call inside a cycle
stands where the two lists, compared place by place, come to a place
where the argument is a piece or the rank is lower
(`luminus_kernel`, `termination.rs`). The parameters are the binders of
the function that is the body: the step that begins the body of a
definition or of a join point makes a value, `AwaitedBody`, which its
driver gives the rule of that one function. No other function, written
back or inside a type, can be given it, so none claims the body. The
binders of a declared type that is a function type as written stand at
the same positions: `AwaitedSignature` is given so to the rule of that
one function type.

A block has a clock, which advances at each declaration, each body and
each cycle closed, and it states where each member was written. A
definition unfolds inside its block only at a position after the one its
cycle was closed at. The rules read it off what the block in work states,
at the position whoever drives them says they stand at (`Check::stand_at`):
the kernel at the type or the body of each member in turn, the elaborator
after all it wrote, where a cycle it closed is stated. So nothing unfolds before it is known to end, the typing of a
body does not lean on whether its own cycle ends, and the kernel and the
elaborator compare the same. The kernel takes the types of a block and
then its bodies, so it keeps no answer from one position to another.

A definition states too where its value, or its function's result,
holds what may not end (`language/syntax.md`, In a record): places of
fields, each everything below it or what another definition holds
below a path, a grammar of paths with no bound on their depth
(`luminus_kernel`, `holds.rs`). A definition whose whole value holds
some may not end: it never unfolds, and stands nowhere nothing runs
(LUS5003). A part carries what it holds through calls, fields,
constructors, branches and bindings to whoever takes it. The kernel
checks that each place the body logs is stated: stating more only
refuses more. The elaborator states what each body logged, and what a
body held of a member of its own cycle when the cycle closes, as a
least fixed point.

The elaborator closes a cycle when the statement that gives its last body
stands: the strongly connected parts of the definitions still open, each
after those it mentions. It finds the lists of a part one column at a
time: a parameter of one definition, followed back along the calls, which
fixes that of every other; the calls that pass a piece are done, and what
is left is split again, with a rank to tell its parts apart
(`luminus_elaborator`, `termination.rs`).

A part with no lists gets an inferred measure, one order for all of it
(`luminus_elaborator`, `measure.rs`). The functions of its definitions are
walked again from their source, in a statement made for the part, each
as the body of a definition with a fuel, a last binder `fuel:
Accessible(T, less, m)`; each call leaves the fuel out and is kept where
it stands, and once the bodies are walked the measure is decided at each
call, which passes `fuel.below(m', p)` with `p` a decided term. The
definitions with a fuel close as a cycle that goes down by the fuel, and
each definition becomes its function calling its definition with a fuel
at the fuel of its measure. The kernel is shown those two ordinary
members and checks them as any: the list by pieces, and the measure at
each call by the certificate of its decided term. A loop and a function
in a body are the same part of one, a join point with its fuel from the
start. A part with no measure is LUS5005, a name of its own cycle used
other than as a call LUS5001, and its definitions are left assumed at
their types.

## Universe levels

A level is never written. A sort writes a site, a number of its block,
and a mention of a member of another block writes one too where that
block has a level. Reading a block under a mention reads each of its
sorts at a path: the sites of the mentions on the way, then the site of
the sort. A path is the level a full instance would write at the mention,
named by where it is and made only where a rule reads it.

A mention reads of a block what the terms of its members write: their
sorts and mentions, and the paths under those. A site only the check of
a block writes beside its terms, a member it states it read
(`Block::rules`) or a value offered and not written, is the block's
own, as the universes only an opaque proof names are in Rocq: no mention
reads it but through a fact that ties it to a site a term writes. So a
block has a level for its mentions only where a term of a member writes
a site that is no constant (`luminus_terms`, `Levels::has_levels`), and
a mention of a block with none writes no site: two mentions of one
member are then one term.

A site is no part of a structure. A builder writes it in the node of its
mention or of its sort, so that the elaborator reads a site where it
wrote one. A frozen block holds each structure once and the sites in a
vector beside them: a term of a block is a structure and where its sites
start, and a node holds where those of each child start
(`luminus_terms`, `share.rs`). A body that writes one mention many times
is then one structure and as many sites.

A rule that needs `lower + steps <= upper` asks the check, and so does
the comparison that finds two mentions of one member to be one. Nobody
writes a level, so these facts are no statement that could be wrong:
they are what the rules ask of the terms, and the kernel derives them.
What a check does with them is given when it is made: the check of the
kernel's walk keeps each fact it asks (`luminus_kernel`, `facts.rs`,
`Check::keeping`), a comparison given up takes back what it kept with
the rest of the check, and when the block is typed they are what the block states
(`luminus_terms`, `Levels`): the facts, the pairs made one, the sort of
each `type` as the `max` of the levels of its fields, and where each
site stands. A block that mentions it reads them by path at a site.

What can fail is of the whole: the facts together, with those of the
blocks read, must go up a level around no cycle. The evidence is a rank
for each level the block raised, and a path it did not raise has the
rank the block it reads gave it. Finding the ranks is a search, and is
not the kernel's: whoever proposes the block hands in who finds them
(`ranks.rs`), which the check is given with the facts and asks as each
fact comes whether it can stand, since a rule needs the answer where it
asks: two calls of one definition whose
arguments are one are one mention only where their levels can be equal,
and unfold otherwise. The answer steers the walk and is trusted for
nothing. Who finds the ranks reads the facts and writes none, and names
in its own state the levels its search reaches, so the facts a block
states are its rules' whoever found the ranks. Two mentions made one are
one link, kept once and read wherever a level under one is read as the
same path under the other; no fact is kept for it a level at a time.
When the walk ends the kernel checks the ranks against every fact it
kept, and each path the block raised against each edge and link that
leaves it; each is a lookup (`level.rs`, `check_table`, whose top says
why that misses no cycle). So the kernel keeps no graph and makes no
search, and no step of it passes by construction.

The elaborator's walk keeps no level and asks none: its check is made
keeping no fact, and each it is asked holds. It writes a site on
each sort and on each mention of a block that has a level, and a block
that stands is then shown to the kernel where it was elaborated: a block
is typed twice, by the walk that writes it and by the kernel. A fact
that closes a cycle is LUS2006 at the place its site was written.

## Unknowns

An unknown belongs to the scope it was made in and is applied to nothing.
Its term says how many binders were opened since, its value holds the
environment it is read in, and its solution is a term of its scope,
written by quoting the other side of a comparison at that depth: the
side as conversion found it, a call as the call, and its weak head only
where the call does not stand in that scope. An unknown
is an open entry of the kernel's table (`luminus_kernel`, `entries.rs`):
its type and its scope, and the value it is given once, by one function,
which reads what showed the value's type where a rule typed it and
checks the value against the type in the scope where nothing did; a
check that waits on another entry gives nothing until that one is. Freezing
writes each solution in place of its unknown, so a block holds none.
Read in another environment than that of its scope, an unknown is solved
where each binder whose value differs holds a variable met once: the
other side is written with each such variable named as its binder.

What waits on an unknown hangs on a list of that unknown, and solving it
wakes that list and nothing else. An answer a check keeps that more
knowledge may change, that a value waits or the class of a type, hangs
on the unknowns it met in the same way, and solving one drops those
answers and no others (`luminus_kernel`, `answers.rs`). A comparison that waits is asked
again. Conversion solves none: an unknown is solved from a pair a
blocked answer holds, or the question of where two types differ gives
(`unify.rs`, `undecided`), alone, applied to variables, or inverted,
only where one value fits, and a pair is asked again once what it
waits on is solved. A pair waits only on an unknown not solved, so the
solving ends with the unknowns it can solve and no budget stops it. A step of the walk that reads a type not known yet, a lambda
against the type expected of it, a field of a value, is kept with the
parts it has walked and with where it stood, and an unknown stands for
its term; when it wakes it goes on from that step, in its own scope,
which is entered again in the binders between the two scopes. The log of
the count holds an event where such a part stands and replays the events
of its walk there, so the uses are counted in the order of the source.
A comparison that is tried and given up is rolled back, the region of
values and the solutions together, and no walk is taken up inside one.

A lambda whose binder is of a type of class `tracked` not known yet
waits for the rest of its statement, the search among it, and is walked
where the statement ends; the stages are then asked again. A binder still
of such a type there is the lambda's **environment** (`luminus_elaborator`,
`environment.rs`; `language/syntax.md`, A lambda's environment): the body
reads each token of the scope around through it, a name reserved in front
of the statement where the token is first used whose part is the field
of the binder, a step that waits on the type. Where the body ends the type
is solved to the tuple of those tokens, and the callee's `kept` is built
field by field where it stood. No name is read: a callee declares
`Kept: tracked Type = _`, `kept: Kept = _` and a function binder that
takes a `Kept`, as `make`, `create` and `spawn` do. Inside a lambda no
token of the scope around is a candidate of the search but through its
environment: the search asks the count which locals the innermost lambda
would capture (`Check::made_outside_lambda`), the rule the count holds.
There is no scheduler: the elaborator walks the source in order, keeps a
step that waits where it stopped, and runs its stages where a statement
ends. No rule is a task, and no hole is a cell of a store others share.

The elaborator reads a member of another block as it was proposed, and
every such read goes through one function of the rules, which keeps the
part read on the check, each once in the order it was first read, where
the driver asks for it (`Check::keep_reads`): the kind of the member,
its type, its body or its constructors.

## Limits

A limit only refuses: where one is passed, the answer is that the
compiler stopped (LUS9002, or LUS9005 for a `constant`), and no answer
changes with the number. The kernel's are the fields of `Limits`
(`luminus_kernel`, `run.rs`): the steps of evaluation and of
conversion, the bytes of stack its walks may grow to, the bytes of
values it holds, and the definitions a quote may open one inside
another. A search has its own: the merges of one closure
(`equality.rs`), and for one goal the driver of deciders asks and every
goal asked while it is, the questions of proof by cases (`cases.rs`)
and the operations of every search of the arithmetic (`decided.rs`),
each operation a term of a pivot weighed by the words of its numbers
(`luminus_decide`, `simplex.rs`). So what one goal spends is no part of
what another may, and a goal that splits spends one budget for all its
cases.
The attribute `budget(n)` that raises them is read by no stage yet.

No answer depends on how a check runs either. The order in which
conversion unfolds is no rule of the language, so what a search finds,
a certificate or the hypotheses a decided term holds, may differ between
two runs, and an answer may not: the tests check every program again
under each tuning (`Tuning`) and compare what it says.

## The source

`luminus_syntax` turns the text of a file into a `SyntaxTree`: its tokens,
its top-level statements and its syntax errors. The elaborator reads a
top-level statement through a `Statement`, and groups statements into the
blocks of `language/theory.md` itself, since a cycle of forward
declarations is told by the names its members mention.

A place in the source is a `Token` or a `Node` of a statement: the n-th
token, or the n-th node, counted from the start of the statement. It does
not move when text before the statement changes, and the nodes of a
statement whose tokens did not change are the same bytes. A statement
gives the bytes of any token or node in its file, and
`luminus_structures::Lines` turns an offset into a line and a column. So an
error holds a place for as long as it may be kept, and bytes when it is
printed; an edit replaces a range of bytes of the text, and loses nothing
it does not touch, since comments and white space are the bytes between
tokens and never in the tree.

## An error

An error or a warning is a `Diagnostic<Place>` of `luminus_diagnostics`:
a `Code`, a place, a message, notes and the edits of its fix. The codes
are an enum of that crate and are written nowhere else; a code says
whether it is an error or a warning, what it names and the sections of
`language/` that state its rule. A message is a template and the values
it names, so making a diagnostic formats nothing and a program reads
every value by its name.

The place is what the holder of the diagnostic can keep. The parser makes
a `SyntaxError`, a kind and its bytes, and `SyntaxError::diagnostic` gives
the diagnostic over bytes. The elaborator keeps a token or a node of a
statement. `Diagnostic::map_places` turns either into a `Location`, a file
of the run and bytes in it, and that form is the one sorted into a report,
written as text or as JSON, and fixed: a `FixRound` chooses the fixes
that go together and gives each new text, and `--fix` applies rounds of
them to the files the paths name, each round checked again over a base
of the first check and held against it (`luminus_cli`, `fix.rs`). A term in a message is written
by the elaborator, which knows what each name resolves to where the error
stands; a diagnostic holds its text.

## A run

`luminus_cli` is a library and the program over it. `Sources` holds the
files of a run, each with its tree and its lines, read and parsed on
every thread: the files the paths name and every file they reach through
the roots, with the graph of what each reaches. `check` takes the
sources and gives a `Report`, the diagnostics in the order a run reports
them, and is where the work of a run is ordered: the modules by height,
those of one height at the same time. A file on a cycle, or that reaches
a file that is not checked, is listed and not elaborated. A file is
grouped into its blocks; each block is
elaborated after those it mentions, frozen, and shown to the kernel on
the thread that elaborated it, since the blocks after it read what the
kernel's walk kept of its levels. The kernels of the threads of a run
admit into one set of blocks. Where the caller gives a run records
(What a run keeps), a block whose record holds is taken in place of its
elaboration, at the same point of the same thread, and shown to the
kernel as an elaborated block is. A
frozen block is final in every part and a cycle of forward declarations is
one block, so nothing that may still change is shown. A refusal of
the kernel is LUS7001 at the member refused. A run reports what the files
of its paths say, and of a file it reaches only through a root, the errors
a definition of those files rests on, found by a walk through the blocks
that did not stand. No thread of a run is sized: a walk that nests
grows its own stack (Depth). The stages to come enter
inside `check`, and what builds a program takes a report with no error.
The command line is one function, `run`, from the arguments to what is
written and the exit status.

The runner of the tests (`luminus_cli/tests/programs.rs`) calls `check`
in its own process for every program of `tests/`, and `check_syntax` for
those of `tests/syntax/`, on every thread, and
compares the report with the marks of the program. No process is started
and no output is read back, so what is checked once, as the library
is, can be shared by every program. Every program is given the root
`std` at `library/`, and a program of several files is a folder
(`tests/CLAUDE.md`). Every check of the run keeps its records in one
store made for the run, so a program checked again, under a fix or a
rewrite, elaborates what changed.

## What a run keeps

`luminus_cache` is a store of bytes under a key on the disk, in a folder
its caller gives. A key is the BLAKE3 hash of a question. A key may hold
several values, and the store does not decide whether one still holds:
whoever reads checks each value's reads, and the first that holds is
used. A read gives back exactly what was written, or a miss. The threads
of a run and several runs at once share one store, a SQLite database in
WAL mode, and no lock is held while a check runs. The store keeps under a
limit in bytes. When it is full it drops the value whose saved steps per
byte held, aged by a clock, are least (`worth.rs`). The caller of a run
gives the folder (`luminus check --records DIRECTORY`), and with none a
run keeps no record.

What a run keeps of a block is its record (`luminus_records`): the
block proposed and what the module needs of it, as `Elaborated` holds
them, written as bytes that depend on no address and no order of a map.
A member of another block is written as the name another run finds it
by: its module, the first name of a member its block exports and how
many blocks of the module before it have that name, as rustc names an
item by its path and a disambiguator; a block of a shape by the hash of
what it is. A statement, where a member or a name is written, is its
place among the statements of the block, so a block moved in its file
or to another is read back where it stands now. Taking a record gives
back an `Elaborated` whose block the kernel was shown as it is shown
any block, so nothing of a record is trusted, and only a record that
verified is taken (`Holding`). The record holds the block's terms and
no levels: the kernel states those, and the paths it names for them,
when it admits the block, from the ranks of the blocks it reads as
they stand then, so they are what elaborating would state. A block that did not stand, that said anything, or that states
a rule of computation has no record. Its reads are each question with
the hash of its answer, a member an answer names written as its name,
and a part of a member hashed over its shared structure with each
mention as the name of what it names; whether rules are in force, and
whether each block it imports has levels, are read off the scope.
Verifying a record asks each question again, in the order made, and
stops at the first that answers otherwise: it costs the reads, never
the block. A record is kept under the key of its block, made before
the block is elaborated: its statements with each name of another block
written as its number in the order of mention, and the interface of
each member mentioned, its kind, its type and its constructors, without
its own name and its body; the texts of the mentions are kept in the
record and compared when it is verified. The key holds the identity of
the compiler, the hash of the executable that runs, so no build takes
the record of another; and the limits and the tuning, so a check under
another tuning elaborates, but the switch of records itself.

A run takes records in `luminus_cli` (`records.rs`): before a block is
elaborated its key is made, in the scope it would be elaborated in, and
the values under it verified in order; the first that holds is taken,
and a block elaborated gets a record with the steps its elaboration
took. A miss of any kind elaborates, and a write dropped is a miss
later. The store, the identity and the counts are shared by the threads
of a run; the names of the shapes and the hashes of the parts
(`Naming`, `Hashes`), which are not `Sync`, are a memo each file takes
from the run's pool and gives back, so a run holds one for each thread
at work. Two threads that write the record of one block each write it
whole, and the store keeps one row of one value. With the switch of
records off (`Shortcuts::records`) each record of the key that holds is
held against the record of the block elaborated again, which must be
the same bytes,
and where they part the run says LUS9003 at the block with the first
read where they do.

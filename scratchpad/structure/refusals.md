# The refusals at run time: which guard an input, and which guard an agreement

A reading, at `5720a014a`, of the refusals the compiler makes at run time
that a program sees as a fault of the compiler (LUS9003): the 917 calls
of `malformed()`, the refusals of the part protocol (`Misplaced`,
`PartDropped`, `LeftOpen`, `Unread`, `Identity`, `outlived`), and the
panics beside them. It takes up rules 24 to 30 of `conventions.md`,
which kept these as they are without reading them one by one. It
decides nothing.

## Bottom line

- The refusals a program reaches are not the ones there are most of.
  In 67 fixes that name a fault (LUS9003, a part dropped, a panic) since
  11-12, no program reached a missing argument at a position or a
  position past a table. Those are about 300 of the 917 calls. What programs
  reach is a wait that no step kept (16 fixes), a term the checker
  proposed that a rule refused (13), the part protocol (7), and a
  variant of the compiler's own enum, or a field read before it was
  filled, that the reader thought could not come (4).
- The wait that reaches the end of a statement is the live defect. It
  is not a `malformed()` call at all. It is one door,
  `blame_ended` (`luminus_checker_report`, `blame.rs`), that says
  LUS9003 for any `Stop::Waits` that comes up to a statement's end. 8
  of the 23 fixes that named a fault on 12-03 and 12-04 were of this
  kind. It is rule 1 of `conventions.md` seen from the other end. A type that refuses it would
  put the wait out of the default error type of the checker: 1,447
  signatures in 93 files return `Stopping<T>`. That is too wide. The
  opaque `Value` of rule 1 is the narrower way in.
- One family is an input refused for the wrong reason. 49 readers ask
  for a member of the library by its role and say LUS9003 where the run
  has none. `language/library.md`, Roles, says a role the run needs and
  no declaration plays is LUS1004, naming the form. A root `std` that
  lacks a role is an input a user can give. Nothing tests it.
- The cheapest real changes are three. Read a run of fixed arity as an
  array, `[Value; N]`, and finish a reserved run before a node holds it
  (about 170 refusals go, 290 reads touched, nothing spread). Narrow the
  compiler's own enums to what each caller can get (73 refusals; four
  refactors of this kind are in git already, and two such refusals
  were reached). Pass the fields a `match` already took apart, in
  place of reading the form again (15 refusals that cannot be reached).
- The part protocol stays at run time. Rust has no type a value must be
  consumed of, and a brand per attempt spreads to 586 signatures. Its
  refusals did their work: each of the 7 fixes found a real defect of
  the driver at the first program that reached it.
- 13 fixes were terms the search proposed and a rule refused. That is
  the design ("the checker searches and proposes; a rule decides"). The
  refusal is right and the defect was the proposer's. No type carries
  it; the net of programs and their rewrites is what found each one.
- What others do agrees with this split. Cranelift puts a fixed arity
  in the type (`args: [Value; N]`), made from one table; rustc holds the
  same agreement by an internal error (`type_at`). King, Kiselyov and
  Shan, and Noonan each say: check once at the door and hand on a type
  that keeps the fact, and keep the `Option` only where the caller truly
  does not know.

## How this was made, and how it can be wrong

What I read: `CLAUDE.md` at the root, of `compiler/` and of the crates
I read in; `compiler/architecture.md`, Who runs the rules, Limits and An
error; `conventions.md`, its bottom line, method, inventory and rules 24
to 34; the three `Wrong` enums and `malformed()` in `luminus_universe_levels`,
`luminus_values` and `luminus_rules_block_in_work`; `blame.rs` of
`luminus_checker_report`, where each refusal becomes a code; the role
table's header (`luminus_names`, `role_table.rs`) and
`language/library.md`, Roles; `Region::argument`, `reserve`, `give` and
`Arguments` in `luminus_values`; `parts.rs` of `luminus_checker_unification`;
`scratchpad/specification/failing.md`, its section on faults and the
open cases; the bodies of 62 of the 67 fix commits named below, and of
8 refactors that turned a refusal into a type; the header of
`luminus_terms/src/bytes.rs`; and the sources of the section "What
others do" below, each fetched and read as it says there.

What I read of the refusals themselves: about 110 of the 917 calls,
each with the ten lines above it, chosen as every n-th line of each
family's list (the counts read are in the table). The rest of each
family is counted, not read.

What I only counted, by `refusals.py` beside this file (one line at its
top says how to run it). It blanks comments, strings and
`#[cfg(test)]` modules, finds each `malformed(` that is a call, and
classes it by the text of the statement around it, then, where only a
generic `Option` matched, by the 600 bytes before it in its function.
The first family whose pattern matches wins. So:

- a scan sees text, not types. A call whose `Option` was made three
  statements up is classed by what the scan sees nearer, or falls in
  "present";
- the order of the families decides a statement that matches two. A
  head read inside an argument read counts as an argument;
- the 3 calls that define `malformed` are left out (917 of 920).

The record is from commit bodies. A fix whose body does not name what it
reached is missed, and I classed each by its body, not its diff. The
census of 3 December (429 `.ok_or(…malformed…)`, 93 on
`Region::argument`) is a cut by another pattern; mine counts calls of
`malformed` by what they guard.

## The families

Counts by `refusals.py`. "Read" is how many of the family I read in
their source. "Reached" is the fixes of the record where a program
reached one.

| Family | Calls | By crate | Read | Kind | Reached |
|---|---|---|---|---|---|
| A wait where the reader says none can be | 16, and the door `blame_ended` | conversion 5, values 3, asking 2, typing 2, 4 more | 5 | agreement, broken | 16 |
| A member of the library by its role | 49 | tokens 28, checker 9, asking 7, search 5 | 10 | input, wrong code | 0 (untested) |
| A value at a position of a run | 170, and 101 `argument_at(…)?` | conversion 87, typing 36, values 21, count 9, rules 9, 3 more | 22 | agreement | 0 |
| A variant of the compiler's own enum | 73 | checker 34, typing 12, tokens 11, conversion 4, 7 more | 12 | agreement | 2 |
| A term read for the form its writer gave it | 91 | typing 40, values 22, conversion 19, rules 5, 3 more | 12 | agreement; 15 cannot be reached | 0 |
| A declaration of the kind a mention was made for | 96 | checker 27, conversion 22, search 11, values 11, 6 more | 7 | agreement | 4 (all before 11-16) |
| A value read for its head | 60 | checker 18, conversion 15, tokens 8, typing 7, values 7, 3 more | 9 | agreement up to conversion | 3 |
| A field an earlier call fills | 81 | checker 17, typing 16, values 12, conversion 10, tokens 9, 6 more | 8 | agreement of order | 1, and one open |
| An open entry of the check | 31 | checker 11, asking 6, tokens 4, typing 4, writer 4, 2 more | 4 | agreement only a brand carries | 0 |
| A position inside a table, a top of a stack | 134 | count 27, tokens 26, checker 20, typing 15, search 13, 6 more | 9 | agreement | 1 (13919b868) |
| Two counts agree | 16 | typing 6, conversion 4, 5 more | 3 | agreement | 0 |
| An arithmetic that fits its word | 10 | values 4, typing 3, writer 2, conversion 1 | 2 | agreement | 0 |
| Any other `Option` | 71 | tokens 27, checker 22, typing 8, 8 more | 8 | not decided | — |
| None of these | 19 | typing 6, checker 5, values 3, 3 more | 6 | not decided | — |
| The part protocol | `Misplaced` 31, `Given` 16, `Unfitted` 17, `Identity` 11, `LeftOpen` 7, `NotRefuted` 6, `outlived` 4, `PartDropped` 3, `Unread` 3, `ConstantNotClosed` 3 (mentions) | typing, writer, checker, count, work | the variants and `blame.rs` | no type in stable Rust | 7 |

Beside them, outside tests: 247 `.expect(`, 91 `assert!`, 22
`debug_assert!`, 18 `unreachable!`, 13 `.unwrap()`, 5 `panic!`. 59 of
the `expect`s and 56 of the asserts are in `luminus_cache`, where they
guard the store and the files, which is an input; I did not read them.

### A wait where the reader says none can be (agreement, broken most)

A rule that meets an unknown not solved answers `Refusal::Stuck`, which
the checker carries as `Stop::Waits` inside `Stopping<T>`. A step that
can wait keeps its work. One that cannot passes the wait up with `?`,
and at the end of the statement `blame_ended` says LUS9003: "this
reads what is not known yet, and the compiler did not wait for it". The
16 `malformed()` calls of the family are the same thing written at a
reader: `unify.rs:2262` turns `Stop::Waits` into `malformed`, and
`where_nothing_waits` does so for a rule asked of closed values.

The agreement is that a reader whose result the rest of the block is
read under goes through a door that cannot wait
(`heads::where_it_stands`, 155 uses; `stages::decided_for_the_block`,
7). Nothing makes a reader take the door. `Stopping<T>` is one type for
both, so a `?` passes a wait through any function.

Reached: 16 fixes, and 2 tests that wrote the failure down
(`78c8433c0`, `93ff25626`): `5865608b7`, `f855f02ea`, `b80a45595`,
`bce0799ba`, `7a4db8465`, `04ba6503c`, `bbdea1e1f`, `c2d34010b`,
`45ed64e2a`, `669fbe453`, `a5fae532d`, `ee6e53489`, `c259db591`,
`926d8be28` (with `09436161d`), `e07b81ed8`, `d32109c08`. Each fix added a keeper
for one reader (`Step::Type`, `Step::Jump`, `Step::Match`,
`fits_wait`, `verdict_waits`, `sort_waits`, `split_waits`). That is
"a defect that recurs is a defect of the structure".

The type that would say so: the wait out of the default error.

```rust
/// What a step that can wait answers.
pub type Waiting<T> = Result<T, Stop>;          // Reported | Refusal | Waits
/// What a step whose rest is read under it answers: no wait.
pub type Settling<T> = Result<T, Settled>;      // Reported | Refusal
impl From<Settled> for Stop { /* … */ }         // a settled stop may pass up
// no From<Stop> for Settled: a wait passes into a settling step only
// through the door, which keeps it or says LUS2002.
pub fn where_it_stands<T>(check: &mut Asking<'_>, read: impl FnOnce(&mut Asking<'_>) -> Waiting<T>) -> Settling<T>;
```

It touches every signature that returns `Stopping<T>`: 1,447 in 93
files, with each to be sorted into one of the two. It backfires where a
function is called both where it may wait and where it may not; those
need two names or a generic error, and a generic error spreads further.
Too wide for what it buys over rule 1 of `conventions.md`, whose opaque
`Value` stops the same readers at the head they read (415 mentions in 9
crates). I would weigh this only after that.

### A member of the library by its role (input, refused with the wrong code)

`library_value`, `memory_value` and `run.role(…)` answer none where no
declaration of the run plays the role; 49 readers turn that none into
`malformed()`. The roles are declared by the files under the root
`std`, which a run takes from its command (`--root std=library`), so a
role played by nothing is an input that can be wrong. The text says what
to do: "A role the run needs that no declaration plays is LUS1004,
naming the form that needs it" (`language/library.md`, Roles), and
`library::library` and `missing` already say it for the forms that ask
a role with a node.

Some of these readers ask a role that the type of another role names,
and that one would have been LUS1004 at its own attribute (`library.md`:
"That type names other roles, and one of them that no declaration plays
before it is LUS1004 there"). So some are agreements and some inputs; I
did not sort the 49. No test runs a root `std` that lacks a role.

What follows is no new type: `library_value` takes the node of the form
and says LUS1004 by `missing`, as `library` does. It touches the 49
readers and the callers that would pass a node. It is a fix of a
refusal the text gives a code to, so it is owed whatever is chosen
here. A test is a root `std` with one role left out and a program that
reaches a reader of it.

### A value at a position of a run (agreement, never reached)

`Region::argument(run, position)` answers none past the end of the run
or where the value at the position was not given yet. 170 calls refuse
that none, and `argument_at` (conversion's, 101 calls) refuses it
inside and is read with `?`. Of 290 reads by a position, 177 stand in a
function that compared the count of the run first (by a scan of the 25
lines above), 83 read a literal position.

Read: in each I read, the arity comes from a role or a declaration the
door checked. A role's shape is checked at its attribute (LUS1015, and
the constructors of a type that the checker reads by place,
`library.md`). A constructor applied has the arity its declaration
gives, which the rules typed. The reader then checks the count again,
and after the count each position again. Where the count was compared,
the none can only be a slot not given, and the slot of a finished node
is always given: the region gives each value of a run before it makes
a node over it. So these refusals cannot be reached unless a maker
builds a node over a run it did not fill, which nothing forbids:
`Values::reserve` is public, and `tuple(fields)` takes any run.

`5c0495582` and `1a52de0ad` made these refusals from silent reads past
the end of a run (about thirty) and from runs not filled read as
shorter ones. The next step is the type.

```rust
impl Region {
    /// The values of a run that holds exactly `N`; none at another count.
    pub fn exactly<const N: usize>(&self, run: Arguments) -> Option<[Value; N]>;
}
/// A run reserved and not yet whole: no node takes one.
pub struct Reserved { run: Arguments, left: u32 }
impl Values<'_> {
    pub fn reserve(&mut self, count: usize) -> Reserved;
    pub fn give(&mut self, run: &mut Reserved, position: u32, value: impl Into<Value>);
    /// The run, refused once here where a slot was not given.
    pub fn whole(&self, run: Reserved) -> Result<Arguments, Wrong>;
}
```

A reader of a former at its arity then writes
`let Some([sign, width]) = region.exactly(node.given()) else { return Ok(Numeric::Other) };`,
and the count and the positions are one test. It touches the 290 reads
and the 52 calls of `reserve` in 22 files. Nothing spreads: no type
gains a parameter. It backfires on frames, which are given one binder at
a time while the binder is open: they stay `Option` (`frame_value`, 10
calls). A reader that reads a prefix keeps `first` and `skipping`, which
answer none at a shorter run, as now.

### A variant of the compiler's own enum (agreement, reached)

A function answers an enum of the checker or the rules, and its caller
knows that some variants cannot come where it calls: `EndValue::Part`
where the meeting asks a tuple (`meetings.rs:1766`),
`Answer::AtItsStatementEnd | Answer::Built` where a request is taken up
(`waiting.rs:398`), `Item::Closed` of a closure's items
(`local.rs:767`), `At::Again` in the step of a call (`call.rs:649`),
`At::Node` where the fuel names a node (`fuel.rs:295`).

Reached: `9a1bbae1a` (a request taken up after it waited read its
answer for a token alone; `Answer::Fact` came, LUS9003) and `3fa309250`
(the type of a constant read off `EnterConstant` alone; an
`EnterSubject` came). The open case of `failing.md` is of the next
family.

The type that would say so is the one each of these refactors wrote:
`408920fd1` (the cut and the mend through an instance as their own
parts, `CutPart` and `CutThroughPart`, so no driver is asked for a part
its term lacks), `74644abb9` (a list of each item or one repeated, two
rules), `5d07e33c6` (the arms of a case by constructor) and `0e4297d8e`
(a sequence always ends in its result). On today's code:

```rust
// meetings.rs: the value of an end, as the meeting decided it.
pub(crate) enum EndValue { Named(Local), Part(Typed) }
// becomes two answers the decision chooses between, so `give` of a
// tuple is handed only a name:
pub(crate) enum Given { Alone { end: End, value: EndValue }, Tuple { end: End, value: Local } }
```

It touches one enum and its makers at a time; I count the refusals it
removes by enum when one is chosen, not here. It backfires where the
variant that cannot come today can come after a later change: the type
then refuses the change at compile time, which is the point, but the
refactor has to be redone. Where the narrowing needs the caller's state
(the meeting decided or not), it is the next family.

### A term read for the form its writer gave it (agreement; 15 cannot be reached)

The rules read a term of the block in work or of a frozen block for its
form: `self.work().form(term).function_type()`, `.sequence()`,
`.list()`, a `Form::Primitive { primitive: Primitive::View { … } }`.

15 of them, in `luminus_rules_typing/src/forms.rs`, read a form the caller
has just matched: the driver of a finished term matches
`Primitive::View { .. } => self.infer_view(term, environment)`, and
`infer_view` matches `Form::Primitive { primitive: Primitive::View {
address, values }, .. }` again or refuses. That refusal cannot be
reached. The change is to pass what the first match took apart:

```rust
Form::Primitive { type_, primitive: Primitive::View { address, values } } =>
    self.infer_view(View { type_, address, values }, environment),
```

It touches 15 functions and their 15 arms, and spreads nowhere. The
rest of the family reads a term another function wrote, a closure's
term at a cursor (`case_at`), a declared type a role's shape fixed.
Those are agreements between the writer and the reader of a term; a
typed term (`Term<FunctionType>`) would spread into every term handle,
which I would not do.

No block from the disk reaches these readers today. `Block::from_bytes`
(`luminus_terms`, `bytes.rs`) has no caller outside its tests, and no
crate depends on `luminus_cache`. Its header says it checks the framing
of the bytes and "not each record of a node against its form … What the
terms say is the rules' to check". So once the cache is wired in, this
family guards an input for the blocks it reads, and those refusals are
then right. That is a reason to keep the reading of a form fallible,
and to make only the 15 re-matches total.

### A declaration of the kind a mention was made for (agreement)

`constructor_mention(former, number)`, `declaration(member)` of the
kind expected, `former_of(constructor)`: a number or a mention is a
typed index (`ConstructorNumber`, `Member`), but not of a table its type
names. Reached: four fixes of 11-13 to 11-15 where a site was written
with no mention and a reader followed it to none (`d4c3bbd45`,
`71869c718`, `b323d7a4a`, `c6a0833f4`); none since. A pair made once by
the lookup, `Constructor { former, number }`, that the readers take in
place of a number, would end the second lookup; I did not count its
readers.

### A value read for its head (agreement up to conversion)

A rule checked a value's type up to conversion; a reader later reads the
weak head of that type (`check.pointed(address.type_())`,
`field_signs`, `member_applied`) and refuses what it does not find.
Where the head is an unknown still open, this is the wait above. Where
the head is another form conversion would take to the same type, the
reader and the rule disagree: reached in `5aee05e6b` (positivity read a
stuck `match` by every arm where conversion computes one), `c16c50af5`
(an `Array` read as the list of its cells), and `5028d1df0` (the
machine ran a label's elimination twice, and its result was read as
malformed).

The structure that says so: the rule that read the head hands what it
read in its answer, so a reader takes it from there and reads no head
again ("whoever searches leaves evidence that is cheap to check"). For
an address, the rule of the address answers its pointee beside the
`Typed`. It touches each rule that reads a head and its readers; I did
not count them.

### A field an earlier call fills (agreement of order, reached and open)

An `Option` field that one call fills and another reads:
`meeting.decided`, `record.telescope`, `chain.inner`, a value moved
into a closure that asks each part once (`cells.take().ok_or(…)`, 14).

Reached: `ad26abc23` (a flag left set), and one open in
`failing.md`, "Refused where the text accepts": a loop that carries an
access to an array and writes a cell, beside another token, says LUS9003
at `luminus_checker/src/meetings.rs:1719` (today 1733): `give` reads
`meeting.decided` before the meeting is decided, since something solves
the type the step waits on first.

```rust
/// A meeting that `decide` has decided: only `decide` makes one.
pub(crate) struct DecidedMeeting(MeetingIndex);
pub(crate) fn decide(check: &mut Walking<'_>, meeting: MeetingIndex) -> Stopping<DecidedMeeting>;
pub(crate) fn give(check: &mut Walking<'_>, node: Node, meeting: DecidedMeeting, end: EndIndex, value: EndValue, expected: Expected) -> Stopping<Typed>;
```

`Step::Meet` then holds a `MeetingIndex` and can be given only after
`decide`, so the code that takes the step up must decide first or wait
again: the type does not fix the open program, it shows where the fix
goes. The parts asked once (`take().ok_or`) are the same shape: the
driver `parts::driven` turns a rule that asks each part once into a
closure called any number of times, and loses the once.

### An open entry of the check (agreement only a brand carries)

`entry_type(unknown)`, `entry_environment(unknown)` answer none where
the entry is gone: an attempt given up takes back the entries it made,
and an `Unknown` held past it names nothing. That is `outlived` for
entries. A brand per attempt is what would carry it, and it spreads to
586 signatures (`conventions.md`, 24 to 30). Keep at run time.

### A position inside a table, the top of a stack (agreement)

Positions of the checker's own tables (`check.closed[index]`,
`sources[member]`, `events[index]`) and the tops of stacks that a push
and a pop keep in pairs: 31 calls of `.last()`, `.last_mut()`, `.pop()`
or `.first()` refused. Not reached since 11-15, but for `13919b868`,
where the names of a second walk were read by the binders the source
writes and not by the signature's, a place apart. A stack whose frame
is held by a guard that pops it, as `setting::with` already does for a
value set and put back, would make the top total; I did not count the
stacks.

### The rest of the `malformed` calls

Two counts (16) and an arithmetic (10) are agreements of the same kind
as the arguments; the few I read follow a count the caller made. 71 are
an `Option` the scan could not tie to a maker, and 19 nothing. I read 14
of these 90; they fall in the families above in the same proportions,
but that is a small sample.

### The part protocol (no type in stable Rust)

`PartDropped`, `Misplaced`, `LeftOpen`, `Identity`, `outlived`,
`Unread`, `ConstantNotClosed`, `Given`, `Unfitted`, `NotRefuted`: each
is said as LUS9003 by `blame.rs`, with a message that names it.
Reached: `cdee004c1`, `b8b7c645d`, `7e65b40a6` (a part dropped),
`a841a92c0` (a scrutinee taken twice, `Misplaced`), `46c25aa6d` (a
`Began` not taken), `8c98a8908`, `25875a3ea` (a second value given an
unknown), and `26afa44a9` (a change tried and not kept, refused as
`Misplaced`). The record says these work as meant: each defect was a
driver's, and the refusal named it at the first program. Keep, as
`conventions.md` says. The one narrowing I see is the parts asked once,
above.

### The terms the search proposes (input to the rules)

`Given`, `Unfitted`, `NotRefuted`, and every refusal of a term the
checker wrote: from the rules' side, an input that can be wrong, and
refused at the door, once. Reached: `17bfdaa43`, `228e864d2`,
`804c48175`, `0087b1c50`, `e555d232b`, `bcf5d4b8f`, `6c4707962`,
`e15a02be2`, `6a401fabb`, `7e421a55f`, `9dfb9454e`, `e7ce7421d`, and
`334cb0321` (a panic in the writer of an explanation). These are right
refusals of wrong proposals. No type in the rules prevents them; what
finds them is the net of programs and its rewrites.

### A program's error said as a fault (input, wrong code)

Five fixes were a program the text refuses, said as LUS9003 because the
rule chose a fault variant: `8ea3ae1be` (`ConstructorResult`),
`71c36cf4f` (a mend whose fields do not fit), `a832989c7` (an instance
that does not fit, then no declaration), `d10e3c4af` (a budget passed,
said as `Malformed`), `ee06c9e79` (an index equation the mend owes).
The role family above is the same mistake not yet reached. No type
tells a fault from an error the program can reach; the test that does
is that every LUS9003 in the net fails the run, which it does.

### The panics

Of the 247 `expect`s, the most frequent outside the cache are agreements
held by a panic where the rules hold the same by a refusal:
`closure.applied(node).expect("a call")` (24, in `luminus_decision_procedures` and
`luminus_checker_search`'s copy of its closure), `innermost().expect("a
binder is open")` (4), `expect("a frame of its kind")` (3),
`expect("a path has a site")` (3). Five are bounds of 2^32 in the
builder (`"too many members"`, `"imports"`, `"constructors"`,
`"binders"`, `"unknowns"`), which `c00064367` made refusals for the
bound of 2^24; at 2^32 the memory gives out first, so I would leave
them. The panics a program reached were all before 11-28 but one
(`3f5d447d8`, 12-02, an assertion of the builder): `9ac92cba1`,
`8718baabb`, `3f5d447d8`, `c00064367`, `04fac17cd`, `75bbc1fa6`,
`334cb0321`, and the overflows of the stack `27857d712`, `88bb0a8e5`.

For the closure of `luminus_decision_procedures`, a typed index of the nodes that
are calls would make `applied` total:

```rust
/// A node of the closure that is a call: only `push` of an `Apply` makes one.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Call(Node);
impl Closure { pub fn applied(&self, call: Call) -> (Head, &[Node]); }
```

It touches the 24 `expect`s and the steps of an explanation that hold
two calls (`By::Congruence` and its kin). It backfires where a node is
known to be a call only by a merge that found two calls of one head; the
merge then hands the `Call`s it found.

## What others do, and what I read of it

- **King, "Parse, don't validate"** (the blog post of 2019-11-05, read
  whole). A validator answers `()` and throws the fact away; a parser
  answers a type that keeps it, at the boundary, once. "Push the burden
  of proof upward as far as possible, but no further." Checks spread
  through the code that uses an input are "shotgun parsing". The family
  of arguments is that: a role's shape is checked at its attribute
  (LUS1015), and 290 readers check the arity again. Where a fact cannot
  be a shape, King's fallback is "an abstract newtype with a smart
  constructor", which is `Reserved` and `whole` above.
- **Kiselyov and Shan, "Lightweight static capabilities"** (PLPV 2006,
  sections 1 to 4 read). A small kernel of trust checks once and issues
  a value of an abstract type (`'a fullList`, made by `indeed`), and the
  functions on it (`head`, `tail`) are total: their list was checked
  three times, and after, once. An index valid in one array whose size
  is known only at run time needs a brand, a fresh type variable made by
  a function of higher rank; in Rust that is a closure over an
  invariant lifetime, which spreads as `conventions.md` counted (586
  signatures for attempts). So: an abstract type for a fact about one
  value (`Call`, `exactly`, `DecidedMeeting`), and no brand for a fact
  about a table made at run time (the entries, the attempts).
- **Noonan, "Ghosts of departed proofs"** (Haskell 2018, sections 1, 4
  and 7 read). A function that answers `Maybe` where the caller knows
  the answer is there pushes an impossible case onto every caller, who
  answers it with `fromJust`: "over 2000 instances where the partial
  function `fromJust` is applied to the result of `Data.Map`'s
  `lookup`". Our 917 `malformed()` are that case, answered by a refusal
  in place of a panic. His remedy for a key known to be in a map is a
  key that carries the fact (`Key ks k`, made by `member`), so `lookup`
  is total. He keeps the `Maybe` where the caller truly does not know
  ("designing for the user's state of knowledge"). That splits our
  families: a head read where conversion decides is a real "maybe"; an
  argument at the arity a role fixed is not.
- **Cranelift** (`cranelift/codegen/meta/src/shared/formats.rs` and
  `gen_inst.rs`, fetched from `bytecodealliance/wasmtime` at `main`,
  read). The arity of an instruction is in its type: the meta crate's
  table of formats generates `InstructionData`, whose variant holds
  `arg: Value` for one operand and `args: [Value; N]` for a fixed count;
  only a format of variable count holds a `ValueList`. Our `roles!` is
  the same kind of single table, and could write a view of each former
  it reads at a fixed arity the same way.
- **rustc** (`compiler/rustc_middle/src/ty/generic_args.rs` at `master`,
  read). The arguments of a known definition are read by `type_at(i)`,
  `region_at(i)` and `const_at(i)`, which call `bug!`, an internal
  compiler error, where the kind is wrong. rustc holds our agreement of
  arity by a panic and has not typed it.
- **Rocq's `EConstr`** (from `others.md`, which another session read): a
  term's head is read only through `EConstr.kind sigma c`, which
  substitutes the solved unknowns first, and the change "fixed a lot of
  eisenbugs". That is the remedy for the family of the wait, and the one
  `conventions.md` proposes as an opaque `Value`.

## The record

67 fix commits name a fault since 11-12 (LUS9003, "fault of the
compiler", `PartDropped`, `Misplaced`, a panic), by day: 11-12 4, 11-13
3, 11-15 4, 11-27 15, 11-28 7, 11-29 2, 11-30 3, 12-01 2, 12-02 3, 12-03
13, 12-04 10, 12-05 1. I read the bodies of 62 and classed 61; one
(`a530db3ce`) refuses where nothing reached yet. A few that the search
found name the fault in a word it did not catch, and are counted from my
first, wider search.

| What the program reached | Fixes | Since 12-01 |
|---|---|---|
| A wait that no step kept | 16 | 11 |
| A term the search proposed, refused by a rule | 13 | 7 |
| The part protocol | 7 | 3 |
| A program's error said as a fault | 5 | 2 |
| A variant the reader thought could not come, or a field read before it was filled (`9a1bbae1a`, `3fa309250`, `13919b868`, `ad26abc23`) | 4 | 3, and one open |
| A head read where conversion knows another | 3 | 1 |
| A mention or a site the reader did not find | 4 | 0 |
| A panic, an overflow, a bound (`9ac92cba1`, `8718baabb`, `3f5d447d8`, `c00064367`, `04fac17cd`, `75bbc1fa6`, `2ecdd94e9`, `27857d712`, `88bb0a8e5`, `727dd0d65`) | 10 | 1 (`3f5d447d8`) |
| A value at a position of a run, a position past a table | 0 | 0 |

`failing.md` lists thirteen programs that faulted, of which nine pass
and the others fail for another cause, and one fault open with a small
program (the meeting at `meetings.rs:1719`, above).

## What follows

Options, ordered by the mistakes they prevent for what they touch.

1. **Say LUS1004 where a role the run needs is played by nothing.** 49
   readers and the callers that pass a node. The text gives the code;
   today it is LUS9003. Add a test with a root `std` that lacks a role.
   This is owed as a fix whatever else is chosen.
2. **Narrow the compiler's own enums to what each caller can get.** 73
   refusals, one enum at a time. Two were reached. Four refactors in
   git did this and removed their refusals with them.
3. **Name the decided meeting, and the other fields an earlier call
   fills, by a handle only that call makes.** 81 refusals, one field at
   a time; one is open today and shows where its fix goes.
4. **A run of fixed arity read as an array, and a run finished before a
   node holds it.** About 170 refusals and 101 `argument_at` go; 290
   reads and 52 calls of `reserve` change; nothing spreads. Never
   reached, so it prevents little and costs little. It makes the
   arguments family of the census vanish. A stronger form, as Cranelift
   does, has `roles!` write a view of each former a role reads at a
   fixed arity, so the arity is said once, in the row; it touches the
   macro and the same readers.
5. **Pass the fields a match took apart.** 15 refusals that cannot be
   reached; nothing spreads.
6. **A call of the closure as its own index.** 24 panics; nothing
   spreads outside `luminus_decision_procedures` and the search's equality.
7. **The rule that read a head hands what it read.** Prevents the
   disagreements of conversion and a reader (3 reached); touches each
   rule that reads a head. Count before choosing.
8. **The wait out of the default error of the checker.** The most
   reached (16), and 1,447 signatures. Take rule 1 of `conventions.md`
   first; weigh this only if waits still reach the end of statements
   after it.

The part protocol, the open entries and the refusals of what the search
proposes stay at run time.

## What I did not get to

- The 49 readers by role, sorted into those another role's type already
  ensures and those a root `std` can leave out.
- The 247 `expect`s and the 91 asserts one by one; I read the most
  frequent messages and the bounds of the builder. The cache's 115 are
  not read.
- The counts each option of 2, 3, 6 and 7 would touch, enum by enum and
  field by field.
- A probe of a root `std` that lacks a role. It needs a debug build of
  the compiler and a copy of `library/` with one role left out; I did
  not build it, so whether a program reaches one of the 49 readers is
  not shown, only that nothing in the code prevents it.
- The 5 fix commits of the 67 whose bodies I did not read (the oldest).

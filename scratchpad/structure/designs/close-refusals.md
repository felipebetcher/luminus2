# Closing the internal refusals: the 917 calls of `malformed()`

## 1. Bottom line

Closed, family by family. About 340 of the 917 calls go. About 300 go because a type makes the state unwritable: whole runs (`Slots` becomes `Arguments`, about 140), narrower own enums (about 45), matched fields passed on (15), a constructor handle (about 20), stacks held as a top and the part below (about 20), and the same share of the unclassed calls. Another 41 stay refusals but leave LUS9003: 37 role reads become LUS1004, the code the text gives, and 4 counter overflows become bounds. The 580 or so left are the right tool. Each guards data made by another party: the rules, the writer of a term, the order in which unknowns are solved, a rolled-back attempt, the event log the count replays. rustc, Rocq and Lean keep the same agreements the same way. Today's density is 5.7 `malformed` per thousand lines, 7.1 for all internal checks. That is already inside the band those systems hold (3 to 10). After the design it is 3.6 and 5.0.

## 2. The question

`refusals.md` sorted the 917 calls by what they check. The first round ranked four types. The second round (`surroundings.md` §4) tried three, and its verifier refuted two of them:

- `Reserved` failed because `numbers.rs:707-737` gives a slot twice and reads a run that is only half given.
- `exactly` would have turned "a slot not given" into "no".
- Passing the matched fields does not compile (E0502).

So no family had a verdict. Below, each family gets one: a type, a stay with the other party named, or a refusal that changes code.

## 3. What the code does today

- `Wrong::malformed()` is defined three times: `luminus_levels/src/lib.rs:82`, `luminus_values/src/limits.rs:28` and `luminus_work/src/run.rs:367`. Each is `#[track_caller]` and records where it was called (`Malformed::here()`). It is rustc's `bug!` returned as an error rather than raised as a panic.
- The region keeps its values as `Vec<Option<Value>>` (`value.rs:2167`). `reserve` fills a run with `None` (`:3517`). `give` writes one slot (`:3536`). `argument` answers none "past the run's end, or where it was not given yet" (`:3571`). Those two meanings of none are why every reader refuses.
- `numbers.rs:707-737` reads the operand run while it is half given, and gives `held` twice. `cast.rs:273-293` fills one run in two loops, and makes other runs in between.
- `paths::Given` has three variants (`paths.rs:204`). `named_value` only ever answers `Given::Named` (`meetings.rs:786`). Even so, `meetings.rs:597` refuses the other two.
- `infer_view` matches `Form::Primitive { View }` again after the driver has already matched it (`forms.rs:2048`, `:2437`). The same re-match appears 15 times in that file.
- `meeting.decided` is taken back when an attempt is undone (`meetings.rs:240`, `Change::Decided(before) => meeting.decided = before`).
- `stages.rs:649`, `:656` and `:689` borrow `choices.last_mut()` again and refuse a none that cannot come. They do so only because `top` would otherwise borrow `choices` across `choices[..below]`.

I ran `refusals.py --dump` for every family into `close-refusals/*.txt` and read 150 of the lines. Other counts in this file come from greps of those files, and the commands are under Claims.

## 4. What others do

All read in `reference/repos` unless marked.

- **rustc.**
  - `GenericArgs::type_at` calls `bug!` on a wrong kind (`rustc_middle/src/ty/generic_args.rs:650`).
  - `split_closure_args` (`:83-95`) checks the arity once, with one `bug!("closure args missing synthetics")`. It answers `ClosureArgsParts` with named fields, and every reader after that is total.
  - `delayed_bug` (`rustc_errors/src/lib.rs:1016`) is an internal error that is excused if a user error was already reported.
  - `newtype_index!` has 79 uses: a typed index into an `IndexVec`, which panics on a bad index.
  - What I took: check the arity once per shape and hand on a view. That is `exactly` and the views below.
  - What I left: `delayed_bug`. Here a fault is never excused by another error; `blame.rs` already says LUS9003 for each one.
- **rustc_type_ir and the new trait solver.** Neither has typed arities. `Ty::fn_sig` panics on a non-function (`ty_kind.rs:389`). The new solver, written recently with care, holds 62 `panic!` and 37 `unreachable!` in 9.6k lines.
- **Lean 4 kernel.** `type_checker.cpp` uses `lean_unreachable()` 33 times and `lean_assert` 99 times. Terms from the elaborator count as input: about 70 `throw *_exception`, among them `throw_ill_formed` (`inductive.cpp:1018`). What I took: a term written by another party is read at a refusal. That is the "form" and "member" families.
- **Rocq kernel.**
  - It holds 105 `anomaly` and 157 `assert false` in 30.8k lines.
  - The arity of a universe instance is held by `assert false` (`typeops.ml:786`). An instantiation whose lengths differ is held the same way (`:431`).
  - A constant missing from the environment is an `anomaly` (`environ.ml:309`).
  - `typeops.ml:493` turns a lookup's `Not_found` into the user error `error_case_not_inductive` at the boundary.
  - The same split as here: anomalies for agreements, user errors where input enters.
- **rust-analyzer.** `never!` (`stdx/src/assert.rs:77`) panics under debug and logs in release. An IDE must go on. I did not take it: here no state may be answered past.
- **King, Kiselyov and Shan, Noonan.** `refusals.md` read all three. I only recall typestate (Strom and Yemini 1986; Aldrich 2009). What I took: check at the door once and hand on a type that keeps the fact. Keep the `Option` only where the caller truly does not know. Brand a table that shrinks, or keep it at run time.

## 5. The design, family by family

Counts are by `refusals.py`. "After" is read where the family is uniform, and estimated from the sample where it is marked "est.".

1. **A wait (16): stays.** The other party is the order in which the scheduler solves unknowns, which the program decides. These are the 16 fixes that a program reached. Their cause is a step that keeps no wait. The fix belongs to the waits (rule 1 of `conventions.md`, the opaque `Value`), not to a type at the reader.
2. **A role (49): 37 become LUS1004.** The other party is whoever wrote the root `std` the command names. `library_value(check, node, form, role, arguments) -> Stopping<Value>` says `missing` (`library.rs:56`) itself, as `library` already does. The call sites lose their `.ok_or(malformed)`. Twelve rows are scan noise and stay with their kind.
3. **A value at a position (170): about 30 left.** Whole runs, sketched after this list. About 126 calls go: 101 `region.argument(…)` reads and 25 `ok_or`s on values taken from the iterator. These stay:
   - `frame_value` (7): a binder is given one at a time.
   - "this value is not a call" (8): that is a head question.
   - Slice patterns that check a declaration's arity (5).
   - About 10 others.
4. **A variant of an own enum (73): about 30 left (est.).** Narrow each producer's answer to what it can give. Examples: `named_value -> Local`, `EndValue`, `At`, `Given` and `Rest`. About 58 lines name own enums, and about 45 of them narrow. These stay:
   - Answers of the rules (`MatchEnds`, `SplitStep`, `Computed`, `Tried`), whose other party is the rule.
   - The `Stop::Waits` conversions, which belong to the wait family.
5. **A form (91): 15 go, 76 stay.** The driver passes the fields it took apart. Copy fields are passed as they are; a list is collected in the driver, where `infer_view` collected it before. The model `forms.rs` compiles this, and fails with E0502 where it passes `Inferables<'_>` itself. The other 76 read a term that another rule or block wrote, and later the disk. Lean's `throw_ill_formed` and Rocq's anomalies hold the same agreement.
6. **A head (60): about 45 left (est.).** About 15 go where the same statement's rule read the head first. There, the rule's answer carries what it read: the pointee with the address, the field signs with the record (`pointed`, `field_signs`, `*_parts`, 17 lines). The rest read a head that conversion decided. That is a real "maybe" (3 were reached), and the other party is conversion.
7. **A member (96): about 76 left.** A `Constructor { former, number }` made by the lookup takes the place of the second lookup (`former_of`, `constructor_mention`, 23 lines). The rest read a member of the block in work, which may be reserved and not yet declared (`Wrong::Undeclared` exists), or of a frozen block from another module. Rocq says `anomaly` there.
8. **An entry (31): stays.** The other party is the attempt that is given up. A brand spreads to 586 signatures (`conventions.md`).
9. **A field an earlier call fills (81): about 75 left.**
   - `DecidedMeeting`, which the first round proposed, fails. `decided` is undone when an attempt is given up (`meetings.rs:240`), so a handle can outlive the state it names. That is the entries' case, so it stays.
   - The 13 parts asked once (`take().ok_or`) stay. The other party is the rule's part protocol, the same agreement `Misplaced` guards.
   - About 6 go with whole runs.
10. **Two counts (16): 14 left.** A term's binders against the values given is an agreement with the term's writer. Two calls go with whole runs.
11. **Arithmetic (10): 6 left.** `checked_add(1).ok_or(malformed)` (`evaluate.rs:364`) and `u32::try_from(len)` (`writes.rs:109`, and 2 more) are a count past a word. That makes them bounds, `Wrong::Bound`, under "a limit only refuses". Differences of naturals the caller compared stay.
12. **A position in a table (134): about 110 left (est.).**
    - 27 read the event log in `luminus_count/src/replay*`. The other party is the recorder, so they stay.
    - Stacks outside the replay that keep a base, or are borrowed again: about 12 go when held as `top` plus `below` (model `stack.rs`).
    - Parallel vectors read by `.get(position)`: about 10 go by `zip`.
13. **Unclassed (71 present, 19 other): about 57 left (est.).** This assumes the share of the classed families, which `refusals.md`'s sample of 14 supports.

**Whole runs.** These are the types and signatures (model `runs.rs` compiles and runs):

```rust
pub struct Slots { start: u32, count: u32, given: u32 }   // not Copy: a run being given
#[derive(Clone, Copy)] pub struct Arguments { start: u32, count: u32 } // every slot given
impl Values<'_> {
    pub fn reserve(&mut self, count: usize) -> Slots;
    pub fn give(&mut self, run: &mut Slots, position: u32, value: impl Into<Value>); // counts a slot on its first value
    pub fn finish(&self, run: Slots) -> Result<Arguments, Wrong>;   // the one refusal, O(1)
    pub fn run(&mut self, values: impl ExactSizeIterator<Item = Value>) -> Arguments; // whole by making
}
impl Region {
    pub fn slot(&self, run: &Slots, position: u32) -> Option<Value>;        // half given: a real maybe
    pub fn argument(&self, run: Arguments, position: u32) -> Option<Value>; // none only past the end
    pub fn arguments(&self, run: Arguments) -> impl ExactSizeIterator<Item = Value> + '_;
    pub fn exactly<const N: usize>(&self, run: Arguments) -> Option<[Value; N]>; // none only at another count
}
```

- `give` counts a slot only when it goes from none to a value. So giving twice is sound, which answers the verifier's `numbers.rs` case.
- A node takes `Arguments` only. `tuple(slots)` is E0308 (model `refused.rs`).
- `exactly` answers none only for a count. That does not turn a refusal into "no", because "not given" can no longer be written.
- Inside the region, one `expect` stands beside the type that proves it, as `IndexVec` does in rustc.
- The operand run of `numbers.rs` is read half given by design. It stays `Slots`, and its 2 reads keep their refusals.

## 6. Before and after

**a. `addresses.rs:385-404`, the arity checked and then each slot checked again.**

```rust
// before
let Some(arguments) = node.arguments().filter(|given| given.count() == 2) else { return Ok(None) };
let region = self.state().region();
let (Some(held), Some(content)) = (region.argument(arguments, 0), region.argument(arguments, 1))
else { return Err(Wrong::malformed()) };
Ok(Some((held, content)))
// after
let Some([held, content]) = node.arguments().and_then(|run| self.state().region().exactly(run))
else { return Ok(None) };
Ok(Some((held, content)))
```

**b. `meetings.rs:774-786` and `:592-600`, an answer wider than its maker.**

```rust
// before
fn named_value(…) -> Stopping<crate::paths::Given> { … Ok(crate::paths::Given::Named(named)) }
true => match named_value(check, node, None, asked)? {
    crate::paths::Given::Named(local) => EndValue::Named(local),
    crate::paths::Given::Part(_) | crate::paths::Given::Nothing => {
        return Err(luminus_rules::Wrong::malformed().into());
    }
},
// after
fn named_value(…) -> Stopping<luminus_rules::Local> { … Ok(named) }
true => EndValue::Named(named_value(check, node, None, asked)?),
// and at :473, `named_value(…).map(Given::Named)`
```

**c. `forms.rs:2048` and `:2437`, the form matched twice.**

```rust
// before
Primitive::View { .. } => self.infer_view(term, environment),
fn infer_view(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
    let Form::Primitive { type_, primitive: Primitive::View { address, values } } = self.work().form(term)
    else { return Err(Wrong::malformed().into()) };
    let values: Vec<Term> = values.iter().map(Inferable::term).collect();
// after: the driver matches `Form::Primitive { type_, primitive }` and then
Primitive::View { address, values } => {
    let values: Vec<Term> = values.iter().map(Inferable::term).collect();
    self.infer_view(term, View { type_, address, values }, environment)
}
fn infer_view(&mut self, term: Term, view: View, environment: Environment) -> Rule<Typed> { … }
```

## 7. What the compiler refuses after that it accepts today

Nothing new. These are types, and every refusal they remove could not be reached. Two verdicts change code, and each is kept apart as a fix:

- A root `std` that lacks a role a form needs said LUS9003. It now says LUS1004, naming the form. `language/library.md:82-84`: "A role the run needs that no declaration plays is LUS1004, naming the form that needs it." A test is owed: a root `std` with one role left out.
- A counter past 2^32 said LUS9003. It now says LUS9002, which is what `errors.md`, Limits, gives a bound.

Of the fixes in `history.md`, narrower enums would have refused two at compile time: `9a1bbae1a` (`Answer::Fact` came where a token was taken) and `3fa309250` (`EnterSubject` read as `EnterConstant`). No fix touched the argument family. Its gain is what the next phase can no longer write.

## 8. Cost

- **Whole runs.** `give` reads the slot it overwrites, which is on the same cache line, and adds one. `finish` is one compare. `Slots` is 12 bytes, against 8 for `Arguments` (model output). The runs made from values in hand become `run(iter)`, which writes no `None` first: that is the shape of `evaluate.rs:1171`, `:1255`, `:1776`, `:1807`, `:1930`, `:1998` and `:2776`, the hot ones. So the hot path loses a write. Readers trade an `ok_or` and a `?` for an `expect` on the same `Option`.
- **Passed fields.** The same allocation, made in the driver's arm.
- **Narrower enums.** Smaller or equal.
- **LUS1004.** Error path only.
- No `dyn`, no allocation and no `RefCell` is added. I know this from the signatures and the models, and measured nothing.

## 9. The moves in order

Each move is whole by itself.

1. LUS1004 for roles: `library_value` takes the node and the form, and a test is added.
2. Counters to `Wrong::Bound` (4 sites).
3. Whole runs in `luminus_values`, then their readers crate by crate: conversion 87, typing 36, values 21, count 9, rules 9, the rest 8. The compiler lists every site that makes a node over a run before it is whole.
4. Pass the matched fields in `forms.rs` (15).
5. Narrow own enums, one enum per commit: `Given`, `EndValue`, `At`, `Escape`, `Item`, `Rest`, `Answer`, `Stands`.
6. A `Constructor` handle made by the lookup.
7. Stacks held as `top` and `below` where they are borrowed again.
8. The rule hands the head it read (`pointed`, `field_signs`), after the experiment below.

## 10. What stays open

The "est." counts in families 4, 6, 12 and 13 come from samples. Each is settled in a day by doing the move and counting what is left:

- Move 5 on `Given`, `EndValue` and `Escape`. If `Escape::OutOfScope` can come at `writes.rs:137`, it stays; if narrowing is refused there, it is a rule's answer.
- Move 3 on `luminus_conversion` alone. If more than 10 sites build a node before the run is whole, the "about 30 left" grows by that many.
- For family 6: list the callers of `pointed` and `field_signs` that sit under the rule that read the head. If fewer than 10, it stays whole.

## 11. Claims

1. 917 calls today, family counts as in §5: `python3 -I scratchpad/structure/refusals.py` at `606f5ee8e`.
2. `argument` gives two meanings to none: `luminus_values/src/value.rs:3568-3576`.
3. `reserve` fills with `None`, and `give` overwrites: `value.rs:3517-3539`.
4. A slot is given twice and read half given: `numbers.rs:707-737`.
5. `named_value` answers `Named` only: `luminus_checker/src/meetings.rs:774-786`. Refused anyway at `:597`.
6. `decided` is undone on rollback: `meetings.rs:240`, `:1555`.
7. E0502 for the borrowed list, and it compiles when collected: `rustc --cfg fails close-refusals/model/forms.rs`.
8. Whole runs compile and pass a twice-given and an interleaved run: `close-refusals/model/runs.rs`. A node over `Slots` is E0308: `refused.rs`.
9. Density: luminus 161,096 lines with 917 `malformed()`, and 1,139 internal checks with `expect`, `unreachable!`, `panic!` and `unwrap`. rustc 668,112 lines: 3.0 per thousand for `bug!`-like checks, 6.5 with `unreachable!`, `panic!` and `expect`, and 10.5 with `unwrap`. Rocq kernel: 8.5 per thousand (`anomaly` and `assert false`, 30.8k). Lean kernel: 4.6 per thousand (`lean_unreachable`, 7.2k). rust-analyzer: 2.4. The counts are by grep, non-blank non-comment lines, tests left out.
10. rustc checks an arity once and hands on a view: `rustc_middle/src/ty/generic_args.rs:83-95`.

**What a professional count would be.** The systems read hold 3 to 10 internal checks per thousand lines. Type checkers sit at the top of that band: `rustc_hir_typeck` 4.3, the new trait solver 10.5, the Rocq kernel 8.5. For 161k lines that is 500 to 1,600. Today's total of 1,139 is inside the band. After this design it is about 800, of which about 580 are `malformed()`. What a professional codebase does not have is refusals of a state its own types could exclude. That is the 340 this design removes, not the 580 that guard another party.

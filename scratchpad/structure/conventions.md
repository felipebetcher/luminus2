# The rules of the compiler's structure that a convention keeps

An inventory, at `eacc77d56`, of each rule of the compiler's own
structure that holds because someone remembers it: a list in
`compiler/crates/luminus_cli/tests/structure.rs`, a lint, a sentence, a
refusal at run time, or nothing. For each, how it went in git, the
strongest mechanism of stable Rust 1.100 that would make a breach not
compile, and a verdict. It decides nothing; a later step chooses what
to build.

## Bottom line

- 34 rules. 16 are kept by `structure.rs` (22 tests, 24 lists, 940
  entries), 3 by lints, 7 by refusals at run time, and 8 by nothing but
  a sentence, a comment or a habit.
- The live defect is the wait read as "no". 26 fixes up to 11-29 and 25
  more since `WAITS` was made on 11-30 (by their subjects) answered
  where they should have waited. The lists that guard it name readers
  after the fact. In 4 of the 8 I read, the reader opened a value with
  `weak_head` and read its head off the public enum `Value`. A `Value`
  whose variants no crate above `luminus_rules_conversion` can name would have
  refused those 4 at compile time. It is the largest change here (415
  mentions in 9 crates) and the one with the most mistakes behind it.
- Four cheap changes close a rule each, and need no list: the codes of
  several sections as a type of their own, a newtype for each mark
  handed out as a bare integer, a macro for the destructurings that
  must stay whole, and the 31 hand-kept set-and-put-back pairs as
  `Setting`s. Two of those pairs skip the put back on a `?`.
- No type can force a recursion through its guard: a token passed by
  value goes straight through the recursive call. The scan stays, with
  the runs on the smallest stacks. Two of the three overflows after the
  scan came in were cycles across files, which the scan says it does not
  see. The structure that removes the rule is the machine on the heap,
  as conversion became on 11-27.
- The lists cost more in renames than in rules. 1,251 entries were
  rewritten by a move or a rename with no change of meaning, in 75
  commits. 14 refactors rewrote 1,123 of them. Keying a reason to a
  marker beside the code it excuses, in place of a path in a list, makes
  a move free. That is a second choice, and it serves every list no type
  can replace.
- Drop two scans for a type and a test that already holds: the scan for
  `Value::sort(` in the checker, and `READ_THE_REDUCED_FORM`, which one
  test of the whole table of `compiler/architecture.md` against the
  manifests covers.

## How this was made, and how it can be wrong

What I read: `structure.rs` whole (the lists by their first lines and
the tests in full); `CLAUDE.md` at the root, of `compiler/`, of every
crate; `compiler/architecture.md`, the sections A block to The checker,
Depth, Space and Limits; `clippy.toml`, the workspace `Cargo.toml`,
`check.sh`; `stack.rs`, `setting.rs`, `layer.rs` of `luminus_rules_block_in_work`, the
top of `weak_head.rs` and `run.rs`; the bodies of about 20 fix commits
named below; and the classification of every fix commit up to 11-29 in
`scratchpad/health/faults.md`, deleted in `f8a0c2820` (read at
`70859c843`).

What I only counted by a scan:

- The entries of each list, by a tokenizer of `structure.rs` that
  counts tuples of strings at each depth. A row of `CONSTANTS` holds
  several names; I count the names (111) and the rows (36).
- The history of each list: `structure.rs` at each of the 409 commits
  that changed it (71 of them merges, left out), compared with its first
  parent. An entry gone and one come in the same commit, of the same
  list, with the same reason, is a move. Then the same last word of the
  key (the function), or a reason over 80 percent alike, is a move with
  a rewording. The rest is added or removed. A function renamed and
  reworded at once counts as one removed and one added, so the moves are
  a lower bound. An entry carried from one list to another
  (`ASKED_BY_METHOD` into `QUESTIONS`) counts as removed and added.
- Patterns in the sources, by a scan that blanks comments, strings and
  `#[cfg(test)]` modules and counts regular expressions. It sees text,
  not types: `Value::Sort(` written through a `use` of the variant is
  missed, and a name of another type that matches is counted.
- The fixes after 11-29 (184 commits whose subject starts with `fix`)
  by their subjects alone, but where I say I read the body.

The faults file's classes are its author's. I used its rows as they
are, and checked three of them against the diffs (the overflows).

## The inventory

Ordered by the mistakes a change would prevent for what it costs. "Kept
today" says what refuses a breach now. "Record" is from git. The
mechanism is shown on the compiler's types; what it touches is counted.

| # | Rule | Kept today | Record | Strongest mechanism | Touches | Verdict |
|---|---|---|---|---|---|---|
| 1 | A wait is not read as "no" | `WAITS` 82, `BOUNDARIES` 15, `WAITING_ENUMS` 13, `AS_IT_STANDS` 79 + 16 modules | 26 fixes to 11-29; 25 by subject since `WAITS` | `Value` opaque above `luminus_rules_conversion`; heads read only by `Settled` or `as_it_stands` | 415 mentions in 9 crates; a lint for conversion's 637 | Build |
| 2 | A code of several sections names its section | a scan of literal `Code::` first arguments; a `debug_assert`; the net of programs | born with a fix (`3d8d51610`); the scan misses a code passed by a variable | two enums from `codes!` | 86 makers | Build |
| 3 | A mark is an index of one table | nothing | `06d886f12` (a drain past its mark, an overflow) | a newtype per table | 20 methods | Build |
| 4 | A destructuring relied on to name every field names every field | a scan of one file (`forms.rs`); 6 comments | 8 rows of state closed by `579145a6e` | a macro with no `..` in its grammar | 7 places | Build |
| 5 | What a walk sets it puts back on every path | `Setting` and `Bracket` (54 uses); 31 pairs by hand | 8 rows of state; 2 pairs skip the put back on `?` today | `setting::with` | 31 pairs, 15 files | Build |
| 6 | The crates depend as `architecture.md` says | nothing but `READ_THE_REDUCED_FORM` (7) | the table matches the manifests today | a test of the table against `cargo metadata` | one test | Build, drop the list |
| 7 | The checker makes up no sort | a scan for `Value::sort(` | no breach | `Value::sort` behind the trait of the layer | 34 calls | Build, drop the scan |
| 8 | Every walk that nests passes a guard | `RECURSIONS` 26; runs on 320 KiB stacks; `depth.rs` | 3 overflows after the scan; 2 crossed files | none at compile time; a machine on the heap | 122 functions call a guard | Keep; replace recursions by machines |
| 9 | One question is answered in one place | `DECIDERS` 76 patterns, 336 places | 69 fixes of class a2, 65 on days after the list; 7 of them touched it | private answers in the lower crate | per question | Keep; markers in place of paths |
| 10 | A variant is tested beside its enum | `QUESTIONS` 37, `WHOLE_ENUMS` 8; clippy's wildcard lints | no breach since 12-02 | private variants (as 1) | as 1 | Keep, folds into 1 |
| 11 | An error of the checker is not dropped whole | clippy `disallowed_methods` (14); `DROPPED_ERRORS` 25 | born 11-30; nothing named it since | none: `Stop` is `Copy` | — | Keep |
| 12 | A limit only refuses; each constant says what it is | `CONSTANTS` 36 rows, 111 names | 2 constants that answered, before the list; 0 since | a `Bound` type for 6 rows | 6 rows | Keep; shrink to bounds |
| 13 | A table of the checker says what keeps its answers | `TABLES` 26 | 93 moves, 33 added | `Keyed` and `Stamp` exist; no type tells an answer | — | Keep; markers |
| 14 | The rules run driver code only in a bracket | `HANDED_CODE` 5; `Driver` | `ddeae399c` before | brackets (built) | — | Keep |
| 15 | A name is one method along the chain of layers | `CHAIN` 11, `MIRRORS` 1 | one breach (`start`), fixed at birth | no `Deref` chain | every call through a layer | Keep |
| 16 | No constructor is named by a bare number | `ConstructorNumber`; `RAW_CONSTRUCTOR_NUMBERS` 4 | 2 rows of (b) before | built | 7 calls | Keep |
| 17 | A table read by place is checked at a role | a scan of the macros | — | built (`enumeration!`, `roles!`) | — | Keep |
| 18 | Every module states its cost | `COSTLESS` 29 | no fix ever named it | none | — | Keep |
| 19 | An origin is read by what reports | `ORIGIN_READERS` 3 | none | a crate of origins | 28 reads | Keep |
| 20 | The search names no library thing by its role | `TOKEN_ROLES` 47, `VALID_ROLES` 23, `ROLE_MENTIONS` 5 | 78 added, 3 removed, 1 fix names one | none | — | Keep; the weakest |
| 21 | A map iterates in a fixed order | clippy `disallowed-types` | 1 fix before (`1484d1e6a`), 0 after | built | — | Keep |
| 22 | A `match` names every variant | clippy `wildcard_enum_match_arm` | 5 rows of catch-all arms in the faults file | built | — | Keep |
| 23 | `unsafe` is in one module | `unsafe_code = "deny"` | — | built | — | Keep |
| 24–30 | A part is taken, in its place, in a live attempt, on its check; no member settles in an open bracket; evidence holds no unread part; a malformed term is refused | refusals at run time (`PartDropped`, `Misplaced`, `outlived`, `Identity`, `LeftOpen`, `Unread`, 920 `malformed()`) | below | a brand would spread to 586 signatures | — | Keep |
| 31–34 | Nothing keeps them (with 3 to 6) | — | below | below | below | below |

## 1. A wait is not read as "no"

**The rule.** A reader of the head of a value whose head is an unknown
not solved yet waits; it does not answer yes, no or a default. A "no"
that lasts past the solution accepts or refuses what the text decides
the other way (`compiler/architecture.md`, Unknowns;
`luminus_checker_state`, `checker.rs`, `Stop`).

**Kept today.** Four lists and two scans: `WAITS` (who matches
`Stop::Waits`, `Refusal::Stuck` and one more pattern: 82 places),
`BOUNDARIES` (who forces one: 15), `WAITING_ENUMS` (enums of the checker
with a variant named for a wait: 13), `AS_IT_STANDS` (who calls
`.as_it_stands()`: 79 functions, and 16 modules whole). The type
`Settled` (`luminus_rules_conversion`, `weak_head.rs`) has a head with no
variant for an unknown, and only `settled_head` and `settled_forced`
make one; 260 calls use them.

**Record.** The faults file has 26 fixes of the class "answered where
it should wait", all before 11-30, when `WAITS` was made. Since then 25
fix subjects name a wait or a type not known yet; 18 came after
`AS_IT_STANDS` (12-02). I read 8 of them:

- 4 opened a value with `weak_head`, which gives a raw `Value`, and read
  its head as no function type, no sort or no action:
  `f9e870a42` (11 rules of typing, the writer and admission),
  `56b16f537` (`acts_of`, `type_chooses_at_compile_time`), `044cbccc6`
  (`fitted_waiting`), `c55114841` (`gives_a_sort`). Each fix moved the
  reader to `Settled`.
- 2 were inside the machine or conversion (`8a2211fb4`, `94190b484`),
  where values are read raw by design.
- `45ed64e2a` refused with a wait no one kept; `2b0ba4257` is the other
  way, a wait passed up where the value as it stands was the answer.

The lists did not refuse these, because each reader was new or read
the head another way than the patterns the lists scan. The lists grew
after each fix: `WAITS` 90 added and 8 removed in 17 commits,
`AS_IT_STANDS` 123 added and 44 removed in 25.

**The strongest mechanism.** `Value` is a public enum, and 1,052
mentions of its variants stand outside `luminus_values`, 637 of them in
`luminus_rules_conversion`. Any crate can open a value and `match` it. Make
the variants unreachable above the machine:

```rust
// luminus_values/src/value.rs
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Value(Form);              // was: pub enum Value { Sort(..), FunctionType(Closure), .., Unknown(..) }

#[doc(hidden)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Form { Sort(Sort), FunctionType(Closure), /* … */ Unknown(UnknownRead) }

impl Value {
    pub fn function_type(closure: Closure) -> Self { Self(Form::FunctionType(closure)) }
    /// The two-valued door, listed where it is called (`AS_IT_STANDS`).
    pub fn as_it_stands(self) -> AsItStands { /* … */ }
    /// The machine's door: refused by clippy outside `luminus_values` and
    /// `luminus_rules_conversion` (`disallowed_methods`).
    #[doc(hidden)]
    pub fn form(self) -> Form { self.0 }
}
```

A rule above conversion then reads a head through `Settled`, whose
`Err` side is the wait `?` passes up, or through `as_it_stands`, which
the list names. Rust has no "visible to these two crates", so the door
for conversion is a lint, not a type: `clippy.toml` refuses
`Value::form` and the two crates allow it at their root, as the
checker's crates do for `disallowed_methods` today.

**What it touches.** 415 mentions of a variant in 9 crates above
conversion (`luminus_rules_typing` 130, `luminus_rules_use_count` 86,
`luminus_checker_search` 61, `luminus_checker_tokens` 43,
`luminus_rules_writer` 33, `luminus_rules` 32, `luminus_checker` 19,
`luminus_checker_unification` 9, two more 1 each). Many are makers
(`Value::Unknown(x)`), which become functions. 127 calls of
`weak_head` stand outside conversion; they keep working, since a raw
`Value` can no longer be matched. `AS_IT_STANDS_MODULES` shrinks to the
modules of conversion.

**When it backfires.** Conversion and the machine are where most reads
are (637), and they stay on the door. A full `match` inside conversion
that answers "no" for an unknown is still possible there; two of the
eight fixes I read were of that kind. The views a crate above needs
become methods of `Settled`, one per question, which is the cost
rustc's `TyKind` avoids by staying public and policing by lints.

**Verdict.** Build. It is the largest live class of defects, and the
four readers I read would not have compiled. Keep `WAITS`,
`BOUNDARIES`, `AS_IT_STANDS` and `WAITING_ENUMS` for the checker's own
`Stop`, which a type does not cover (see 11).

## 2. A code of several sections names its section

**The rule.** A diagnostic names the one section of `language/` whose
rule the program broke (`language/errors.md`). 32 of the 101 codes have
several sections, and their makers must say which.

**Kept today.** Three ways, none at compile time: the structure test
reads the first argument of `Diagnostic::new(` and `.error(` and
refuses a literal `Code::` of several sections without `.found_by(`;
`found_by` takes the section as a `&str` and checks it with a
`debug_assert!`; the net of programs refuses a diagnostic of several
sections where it runs.

**Record.** Born with `3d8d51610` (11-27). The scan reads only a
literal: 9 makers pass a code by a variable or a call
(`crossing.rs:67`, `copies.rs:79` and `:111`, `usage.rs:553`,
`blame.rs:402`, `reinterpreted.rs:489`, `checker.rs:1528` and `:1542`,
`error.rs:306`), and `Checker::error(code, ..)` takes any code. Today each names its section
or takes a code of one; nothing but the run checks that.

**The strongest mechanism.** `codes!` already makes the enum from one
table. Let it make two:

```rust
// luminus_diagnostics/src/code.rs, made by codes! from the length of each list
pub enum Code { CharacterStartsNoToken = 2, StringNotClosed = 3, /* one section */ }
pub enum CodeOfSections { SyntaxError = 1, StatementNotAllowedHere = 5, ModuleCycle = 1003, /* several */ }

impl<Place> Diagnostic<Place> {
    pub fn new(code: Code, place: Place, message: Message) -> Self { /* … */ }
    pub fn found_by(code: CodeOfSections, section: Section, place: Place, message: Message) -> Self { /* … */ }
}
```

`Section` is one enum of the anchors, written once in the table in
place of the strings, so a section of no code does not compile
either; that its section belongs to its code stays a check where it is
made. A `macro_rules!` cannot split on the length of a list by itself;
the table says it in the row (`one` or `several`), which the macro
checks against the count with a `const` assertion.

**What it touches.** 47 calls of `Diagnostic::new` and 39 of `.error(`,
25 of `found_by`; `Checker::error` and `error_found_by` take the two
types. The 101 rows of `codes!` gain the anchor names.

**When it backfires.** A reader that maps a fault to a code
(`usage.rs`, `code(fault.kind)`) now gives one of two types, so it
returns an enum of the two. That is the shape the rule asks.

**Verdict.** Build. Small, and it turns the scan, the assertion and a
part of the net into one type. Drop the test
`a_maker_of_a_code_of_several_sections_names_one` once it compiles.

## 3. A mark is an index of one table

**The rule.** A mark, a serial or a position handed out by one table is
read back only by that table (`CLAUDE.md`, Equal by its shape is the
same object; the faults file, class (b): a binder by its level, a step
by its place in a list).

**Kept today.** The handles of the region are typed (`Id<Node>` by the
macro `handle!`), and so are `Unknown`, `Member`, `Index`, `Depth`,
`ConstructorNumber` and more. The marks are not: 20
methods hand out a mark as a bare `usize` or `u32`
(`Unknowns::woken_so_far`, `Logs::mark`, `levels_mark`,
`positions_entered`, `Here::serial`, `attempt_now`, `innermost_serial`,
…), and 175 fields and parameters of an integer type are named as an
index, a position, a start, a cursor or a serial.

**Record.** `06d886f12` (11-15): a drain took up a step woken before
its mark, and nested five hundred deep. The fix added a mark,
`woken_so_far() -> usize`, which `drain_since` reads; a mark of another
counter would compile there. The faults file counts 40 rows of class
(b); 13 of them were an identity read by its place, and five were
closed by newtypes.

**The strongest mechanism.**

```rust
// luminus_checker_state/src/unknowns.rs
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct WokenMark(usize);        // made only here
pub fn woken_so_far(&self) -> WokenMark { WokenMark(self.ready.len()) }
pub(crate) fn next_ready(&mut self, mark: WokenMark) -> Option<u32> { /* … */ }
```

**What it touches.** 20 methods and their callers; the 175 fields are
to be read one at a time, and most are local cursors that need nothing.

**When it backfires.** Never at run time: a newtype is free. A brand
(`generativity`) would also tell two tables of one kind apart, a mark
of one check from another's; that is a lifetime in every signature, and
the checks of a run are told apart at run time today (24–30).

**Verdict.** Build, for the marks that cross a module.

## 4. A destructuring relied on to name every field names every field

**The rule.** Where a struct is taken apart so that a field added does
not compile until it says how it comes back, the pattern names every
field and holds no `..`.

**Kept today.** For the forms of terms, by a scan of
`luminus_rules_typing/src/forms.rs` (`the_driver_names_every_part_of_a_form`).
Elsewhere by a comment: 6 places say "does not compile until"
(`luminus_rules_block_in_work/src/layer.rs:470`, `luminus_rules_typing/src/layer.rs:115`,
`luminus_checker_state/src/layer.rs:23`, `checker.rs:54`, `logs.rs:7`,
`luminus_terms/src/form.rs:365`). A `..` written there later compiles
and the comment lies.

**Record.** The faults file: 8 rows of state an attempt did not take
back, which `579145a6e` closed "by making every field name how it comes
back". The scan of forms came with `517fb33b4` (11-15).

**The strongest mechanism.** A pattern is a type-level fact only by its
grammar, and a macro can own the grammar:

```rust
// luminus_structures/src/whole.rs
#[macro_export]
macro_rules! whole {
    ($type:path { $($field:ident),+ $(,)? } = $value:expr) => {
        let $type { $($field),+ } = $value;     // no arm takes `..`
    };
}
// luminus_rules_block_in_work/src/layer.rs, in CheckpointPart::checkpoint_mark
whole!(Work { writer, state, entries, attempts, limits, /* … */ } = self);
```

Writing `..` inside `whole!` matches no arm and does not compile.

**What it touches.** 7 places, and the scan of `forms.rs` becomes a
`whole!` at each pattern there.

**When it backfires.** Errors point into a macro. A field that is
truly not read must be bound to `_name`, which is the point.

**Verdict.** Build. Drop the scan of forms once its patterns use it.

## 5. What a walk sets it puts back on every path

**The rule.** A field set for the extent of a walk is put back after
it, on every path out, `?` among them (`luminus_structures`,
`setting.rs`).

**Kept today.** By a type for 54 uses: `put` and `put_back` take a
`Bracket` only `with` makes. By hand for the rest: a scan for
`let x = mem::replace(&mut place, ..)` followed by `place = x` finds 31
pairs in 15 files (`reading.rs` 13, `positive.rs` 4, `checker.rs` 2,
`path_index.rs` 2, `entries.rs` 2, and one in each of 8 more), and 5
saves by copy.

**Record.** The faults file: 24 rows of state that outlived what it
rests on. `7de8f1586` (12-03) moved "the last hand-kept brackets of the
checker" to settings; 9 pairs in the checker's crates remain by the
scan. Two pairs have a way out between the set and the put back:
`luminus_rules_conversion/src/reading.rs:1498` and `:3102` set
`reader.source` (and the first sets `reader.goal`), then call
`self.proposition(reader, ..)?`. On an error the reader keeps
`Source::Goal`. I did not trace whether a reader is read after an
error.

**The strongest mechanism.** The one that exists:

```rust
luminus_structures::setting::with(reader, Source::Goal, |reader| {
    for binder in &goal.binders { /* … */ self.proposition(reader, *binder)?; }
    Ok(read)
})
```

with a `Setting` for the field (`field_setting!`).

**What it touches.** 31 pairs. A lint on `mem::replace` would not do:
167 uses, most of them moves of a value out to work on it.

**When it backfires.** A closure fights `&mut self` where the walk
needs the layer and the field at once; `field_setting!` already
answers that by taking the layer.

**Verdict.** Build: convert the two with a `?` first.

## 6. The crates depend as `architecture.md` says

**The rule.** "The dependencies between crates are those of
`architecture.md`" (`compiler/CLAUDE.md`).

**Kept today.** Cargo refuses a cycle, so a lower layer of one chain
cannot name an upper one. Nothing refuses a new edge between crates of
no one chain, or a table that drifts from the manifests. The one check
is `READ_THE_REDUCED_FORM`: 7 crates whose manifest may not name
`luminus_syntax`.

**Record.** I compared the table with the 24 manifests: they agree
today.

**The strongest mechanism.** No type; a test that reads the table and
`cargo metadata` and refuses any difference. That is a second choice,
but it reads the one place the rule is written, and it is the
dependency graph the other session measures.

**Verdict.** Build the test; drop `READ_THE_REDUCED_FORM`, which it
covers.

## 7. The checker makes up no sort

**The rule.** The checker names no sort it made as the type of a part:
a sort is what a rule answered.

**Kept today.** A scan for `Value::sort(` in the crates of the checker.

**Record.** None. All 34 calls are in `luminus_rules_typing` (17),
`luminus_rules_writer` (10), `luminus_rules` (4) and `luminus_rules_conversion`
(3).

**The strongest mechanism.** What a lower layer offers only the layers
above is a trait of its crate that `luminus_rules` does not re-export
(`WorkForRules` and the like). Put the maker there:

```rust
// luminus_rules_block_in_work/src/for_rules.rs
pub trait WorkForRules<'s> {
    fn sort_value(&mut self, class: Option<Class>, level: Found) -> Value;
    // …
}
```

The checker, which depends on `luminus_rules` alone, cannot name it.

**What it touches.** 34 calls.

**Verdict.** Build if `Value` is made opaque (1); the maker moves then
anyway. Drop the scan.

## 8. Every walk that nests passes a guard

**The rule.** A walk that nests as what it reads nests goes through
`Nesting::nested` or `deeper` on a `GrowingStack`, so its depth is
bounded by `Limits::stack` and refused there (LUS9002), never by the
stack of a thread (`compiler/architecture.md`, Depth).

**Kept today.** `RECURSIONS`: 26 functions on a cycle of calls with no
guard, each with what bounds it. The scan sees a cycle within one file,
by name, not through a closure kept and called later. The tuned checks
and the deep programs of `depth.rs` run on threads of exactly
`Stacks::SMALLEST` (320 KiB), where a walk with no guard overflows
(`0f544097c`).

**Record.** The list came with `c6a35d7ff` (11-12 01:37), which
guarded seven recursions. The faults file names three overflows after
it. I read the three:

- `e8382ee00` (11-12): the decided stage nested its cases across
  `decided.rs` and `reading.rs`, two crates then. Across files.
- `5f76db5ac` (11-14): `across` in `crossing.rs` called itself on
  `CType::Unaligned`. Same file, which the scan sees. It was written in
  `d035259fc` eight minutes before; the fix has no body, so I cannot
  tell whether the scan or a run found it.
- `06d886f12` (11-15): a drain in `unify.rs` took up a step whose walk
  drained again. Across files.

No overflow after 11-15 is named in a commit message. Five later fixes
ran a walk to the bound of the stack (`5f1883e7f`, `bc7d078df`,
`9a29187f1`, `cceacc1e7`, `945f8764c`): the guard held, and the defect
was a walk with no end. One more (`58eaac624`) made the bound read the
stacks in use, not those kept. The list: 32 added, 6 removed,
66 moved, 21 commits.

**The strongest mechanism.** None at compile time. A `Depth` token that
only `nested` makes, taken by value by every walk, does not stop this:

```rust
fn quote(check: &mut Check<'_>, value: Value, depth: Depth) -> Rule<Term> {
    quote(check, inner, depth)   // compiles: the token passes straight through
}
```

A token forces a caller from outside to hold one, not a recursion to
spend one. A lifetime cannot count. The 122 functions that call a guard
today would each gain a parameter, and nothing would be refused that is
not refused now. Recursive `Drop` escapes any token.

The structure that removes the rule is the one `CLAUDE.md` names: a
sequence is a loop over an array. Conversion became a machine whose
stack is in the heap (`8eee178bb`, 11-27) and 14 of the 26 entries of
`RECURSIONS` are its two bounded re-entries. Each recursion turned into
a machine leaves the list.

**What rustc's choice would mean here.** The brief reports that rustc
accepted a plan in July 2026 (MCP #1011) to remove
`ensure_sufficient_stack` and let the operating system grow the stack.
I could not read it: it is past what I know. Taken as described:

- With our guard (now): every level asks one comparison; past the room
  it crosses to a new stack, by the one `unsafe` module of the
  workspace (`stack.rs`); at `Limits::stack` it refuses. `RECURSIONS`
  lists what passes no guard, and the 320 KiB runs find what the scan
  misses but a test reaches. A limit only refuses.
- With the stack the system grows: each thread of a check is spawned
  with a large reservation that the system commits as it is touched.
  The crossing and its `unsafe` go. The 156 calls of `nested` and 17 of
  `deeper` could go too, but then the depth is bounded by the
  reservation, and past it the process aborts: a limit that crashes in
  place of refusing, against `CLAUDE.md`. `RECURSIONS` would guard
  nothing, since every walk would be unguarded, and `depth.rs` would
  hold only for the depths it writes.
- A middle way keeps the rule: a large reservation, no crossing, and
  the guard kept as the comparison alone, which refuses at
  `Limits::stack`. `RECURSIONS` keeps its meaning, but a walk that
  misses the guard no longer overflows at 320 KiB: it runs on until the
  reservation. So the small-stack runs must be kept by spawning the test
  threads with a small reservation. It removes the one `unsafe` module
  and keeps every answer.

rustc's case is not ours: its inputs are rarely deep, and its
recursion is everywhere. Here a body of a hundred thousand statements
is a valid program by principle, and the depth it costs is a refusal
to give or a crash.

**Verdict.** Keep the list and the small-stack runs. Make recursions
machines as each is touched. Weigh the middle way as a change to
`stack.rs`, not to the rule.

## 9. One question is answered in one place

**The rule.** A question has one function that answers it; every
reader asks it (`CLAUDE.md`, One implementation of each thing).

**Kept today.** `DECIDERS`: 76 patterns, each a text that decides a
question (`positions.here(`, `FaultKind::LeftOutWhereItRuns`,
`Quietly::Stopped`, …), and the 336 functions that may contain it, with
why.

**Record.** The faults file's largest class: 69 fixes of "several
readers of one question on one side" (a2), 65 of them dated after the
day the list was made (11-12). 7 of the 69 changed `DECIDERS`, each by adding a
pattern after the fact. The file says what ended a kind: "the answer
being private to the lower crate (`6011e7456`)", not the list. The
list is the most kept of all: 211 commits, 493 entries added, 159
removed, 973 moved by renames.

**The strongest mechanism.** The answer private to the crate that
owns it, with one public function that asks it; rustc does the opposite
for `TyKind` and polices by internal lints. It is a change for each
question, not one change. Where the question is the head of a value, 1
is the change.

**When the list backfires.** A key is a path and a function name, so
every move rewrites it. 14 refactors rewrote 1,123 entries of all lists
with no change of meaning (below); `DECIDERS` holds most of them.

**Verdict.** Keep. Make a question private where two crates ask it.
Key each entry by a marker beside the match it excuses, not by its
path (see The lists).

## 10. A variant is tested beside its enum

**The rule.** A question of a value, a shape or a form is written once
beside its enum, by a `match` that names every variant. A test for one
variant (`matches!`, `if let`, `let … else`) says "no" in silence for
a variant added later and for a value not known yet.

**Kept today.** `QUESTIONS` (37 patterns) and `WHOLE_ENUMS` (8 enums
whose variants are read from their declarations, with 3 more places).
The scan reads `matches!` and `let` patterns, not a `match`. clippy's
`wildcard_enum_match_arm` refuses a `_` arm over an enum.

**Record.** Born 12-02 (`8797121e7`). 145 added and 84 removed in 8
commits, as `ASKED_BY_METHOD` folded in and the variants came to be
read from the declarations. No fix since names it.

**The strongest mechanism.** Private variants, as in 1, for the enums
whose variants should not be named outside (`Value`, `Form`, `Head`).
For `Value` it is 1.

**Verdict.** Keep; for `Value` it folds into 1.

## 11. An error of the checker is not dropped whole

**The rule.** An error of the checker may be a wait (`Stop::Waits`,
`Refusal::Stuck`, `Escape::Waits`); a reader that drops it whole turns
a wait into an answer.

**Kept today.** clippy refuses 14 methods of `Result` that drop the
error (`ok`, `is_err`, `unwrap_or`, …) and `let _ =` of a result, in
the 6 crates of the checker (`#![warn(..)]` at each root, `-D warnings`
in `check.sh`). The scan refuses `Err(_)`, `Err(..)`, a `let Ok(` that
drops the rest, a `match` with an `Ok(` arm and a `_`, `map_err(|_|`,
and `let _name`; `DROPPED_ERRORS` lists 25 places that may.

**Record.** Born 11-30 (`b57b92170`), 25 added, 0 removed, 2 commits.
No fix names it since.

**The strongest mechanism.** None better. `#[must_use]` is on `Result`
and on `Stop` already, and it does not see `Err(_)`. A drop bomb needs a
type that is not `Copy`, and `Stop` and `Refusal` are `Copy`. A bomb is
a panic at run time, where the scan refuses before any program runs.

**Verdict.** Keep as it is.

## 12. A limit only refuses; each constant says what it is

**The rule.** At a bound the compiler says it stopped; nothing is
accepted or refused because something ran out (`CLAUDE.md`).

**Kept today.** `CONSTANTS`: every integer constant of the sources,
36 rows, 111 names. Of the rows, 6 are bounds ("a bound:", "a bound of
the run", "a limit of the store"), 4 are tunings that change no
answer, and 26 are marks, formats, widths and tags.

**Record.** The faults file: 19 rows of a limit that answers or a
recursion with no bound. Two were a constant that answered
(`727dd0d65`, depth 64; `b4e1624d8`, depth 4096), both before the list.
None since. The rest were budgets read as "no answer" (`df1ff914d`,
`d10e3c4af`, `8f817bc3d`), a saturating sum (`cf350328e`), an
assertion as a bound (`c00064367`): none of them a constant, and
`d10e3c4af` moved that kind into `DECIDERS` (`Quietly::Stopped`). The
list: 140 added, 29 removed, 79 moved, 49 commits.

**The strongest mechanism.** For the 6 bounds, a type a literal cannot
be read through:

```rust
pub struct Bound(u32);               // made by one const fn
impl Bound {
    pub const fn of(limit: u32) -> Self { Self(limit) }
    pub fn within(self, used: u32) -> Result<(), Budget> { /* refuses at the bound */ }
}
```

It does not stop a bare `const MAX: u32 = 64` from being written and
compared, so the scan stays as the gate.

**Verdict.** Keep. The 105 names that are no bound are the list's
churn and none of its catches: let the scan ask only of a constant
compared with a count, and list only those.

## 13. A table of the checker says what keeps its answers

**The rule.** An answer kept across steps carries a `Stamp` of what its
reading read, so a change drops it (`luminus_checker_state`,
`kept.rs`; `CLAUDE.md`, An answer keeps what it depended on).

**Kept today.** `TABLES`: each `Map`, `Set` or `Keyed` field of 11
structs of the checker, 26, each said an answer with its keeper or no
answer.

**Record.** Born 11-15 with `Stamp` (`a61ad658f`). 33 added, 7
removed, 93 moved, 26 commits. The faults file has 8 rows of a memo
that outlived what it read.

**The strongest mechanism.** The type exists: `Keyed` holds what a
`Stamp` keeps. No type tells whether a `Map` holds answers; that is
what the list says.

**Verdict.** Keep; markers in place of paths.

## 14 to 23, in short

- **14. The rules run driver code only in a bracket.** Brackets are
  built: one function given the driver and its code (`Driver`). The
  scan refuses a public function of the rules that takes a closure
  outside a bracket; `HANDED_CODE` lists 5. A probe and its end as two
  calls was a fix (`ddeae399c`) before. 26 added, 21 removed in 15
  commits. Keep.
- **15. A name is one method along the chain of layers.** The layers
  reach each other by `Deref` (11 layers, `CHAIN`), and a call takes the
  first method of its name it can see. One breach (`start` on
  `Searching` and `Tokens`), fixed when the test came (`611fedb73`).
  The list is the chain, not exceptions: 1 commit. The type-level
  answer is no `Deref` chain, every call to a layer below written
  through it: every call through a layer, too many to count by text.
  Keep.
- **16. No constructor is named by a bare number.** Built:
  `ConstructorNumber` has no public field and no literal pattern. The
  scan keeps `raw()` and `of_raw(` (7 calls) in 4 files. Keep.
- **17. A table read by place is checked at a role.** The tables are
  made by `enumeration!` and `constructors!`, and the role table names
  each. The scan reads the macros. Keep.
- **18. Every module states its cost.** No type can. `COSTLESS` lists
  29 modules with none. 37 added, 8 removed, 15 commits; no fix names
  it. The scan takes any `O(` or `Time` in a `//!` line as a cost.
  Keep: it costs little, and it keeps a sentence of `CLAUDE.md` true.
- **19. An origin is read by what reports.** `ORIGIN_READERS` lists 3
  files of the checker that read `.origin()`. A crate of origins that
  only the report and the command depend on would make it a crate
  edge. The other 19 of the 28 calls are in `luminus_rules_use_count`,
  conversion and typing, which do not depend on `luminus_abstract_syntax`, so
  they read another `origin`. Keep.
- **20. The search names no library thing by its role.**
  `TOKEN_ROLES` 47, `VALID_ROLES` 23, `ROLE_MENTIONS` 5. 78 entries
  added and 3 removed in all; one fix names one of them (`VALID_ROLES`,
  `8f817bc3d`). The keys are role names, which do not move with the
  code, so the lists are cheap. Keep; it is the weakest evidence of a
  list that refuses anything.
- **21. A map iterates in a fixed order.** clippy refuses `HashMap`
  and `HashSet` (`clippy.toml`). One fix of hash order before it
  (`1484d1e6a`, which added it), none after. Keep.
- **22. A `match` names every variant.** clippy's
  `wildcard_enum_match_arm` and `match_wildcard_for_single_variants`,
  every crate and target. The faults file has 5 rows of a catch-all arm
  over forms. Keep.
- **23. `unsafe` is in one module.** `unsafe_code = "deny"` in the
  workspace, allowed in `stack.rs` alone. Keep.

## 24 to 30. Refusals at run time

These are rules a type cannot carry in stable Rust, each refused where
it is broken, as an error and not a panic:

- **A part is taken or given up** (`PartDropped`). Rust has no type a
  value must be consumed of; `run.rs` says so. A drop bomb would be a
  panic. Keep.
- **A part is taken in the place it was made for** (`Misplaced`).
- **What an attempt given up handed out is refused** (`Work::outlived`,
  by the serial of the attempt). A brand per attempt, a lifetime made by
  a closure, would refuse it at compile time; it would spread into
  every signature that names `Typed`, `Expected` or `InAttempt`: 586
  signatures in 79 files (`luminus_rules_typing` 242, `luminus_checker` 225,
  `luminus_checker_tokens` 78, 6 more crates), and a value kept past
  its attempt would need a re-branding at each commit. rustc cut
  `TyCtxt` from three lifetimes to two for less. Keep.
- **A bracket closes on the check it opened on** (`Identity`). A brand
  per check, with the same cost. Keep.
- **No member settles in an open bracket** (`LeftOpen`). Keep.
- **A form of evidence holds no part its rule did not read** (`Unread`).
  Keep.
- **A term no typed term reduces to is refused** (`malformed()`, 920
  calls). These are the readings of a value of the wrong shape that an
  evaluator of untyped values meets; Lean and Agda read them the same
  way. Beside them stand 31 `assert!`, 13 `assert_eq!`, 23
  `debug_assert!`, 17 `unreachable!`, 3 `panic!` and 187 `.expect(`,
  which I did not read one by one. One fix was a bound held by an
  assertion (`c00064367`). Keep; read the `expect`s for bounds.

## 31 to 34. What nothing keeps

Beside 3 (a mark as a bare integer: 20 methods), 4 (a pattern that must
stay whole: 6 places kept by a comment), 5 (31 hand-kept pairs) and 6
(the table of crates), which have their sections above:

- **31. A type that holds an invariant has no public field and no
  public constructor** (`compiler/CLAUDE.md`). 220 of 582 public
  structs have a public field, 802 fields in all
  (`luminus_rules_conversion` 107, `luminus_rules_typing` 81, `luminus_terms` 78,
  `luminus_rules_block_in_work` 77, `luminus_checker_unification` 66, …). Which hold an
  invariant only a reading can say. `KindQuestion` (`luminus_rules_block_in_work`,
  `run.rs`) has a public `unknown` and a method `unknown()` beside it:
  two ways to one fact, against One place for each piece of
  information. The mechanism is privacy itself; no lint tells an
  invariant. Verdict: read the 220 by crate, the rules first, and close
  each that holds one.
- **32. A structure that holds others of its kind by `Arc` drops them
  in a loop** (`compiler/architecture.md`, Depth). Six types write
  `Drop`. A new chain type with the derived drop recurses; the scan of
  recursions does not see a drop, and `depth.rs` covers only the chains
  it builds. The fix of this kind was `27857d712` (11-11). No type
  carries it. Second choice: a test that drops a long chain of each type
  that holds an `Arc` of its own kind. Verdict: build the test with
  the next such type; today the three the sentence names (`Block`,
  `Module`, the tree of the rules) are covered.
- **33. Nothing held across `deeper` depends on its thread** (`stack.rs`:
  no guard of a lock, no value of a thread-local, since the level may
  run on another thread). No check. Two process-wide locks stand in the
  rules (`luminus_rules_conversion/src/equality.rs:161`,
  `luminus_rules/src/admitted.rs`); the one I read takes and drops its
  guard in a few lines, with no walk inside. No type can say it, since
  the work handed over is not `Send` by design. Verdict: keep it as the
  sentence; a lint refusing a lock in the crates of the rules would
  refuse those two.
- **34. A name is whole words** (`CLAUDE.md`). Nothing. clippy's
  `min_ident_chars` (restriction) refuses names of one character; an
  abbreviation of five passes it. Verdict: not worth a lint.

## The lists: what they cost

| List | Born | Entries now | Commits | Added | Removed | Moved |
|---|---|---|---|---|---|---|
| `DECIDERS` | 11-12 | 336 in 76 | 211 | 493 | 159 | 973 |
| `CONSTANTS` | 11-12 | 111 in 36 | 49 | 140 | 29 | 79 |
| `TABLES` | 11-15 | 26 | 26 | 33 | 7 | 93 |
| `AS_IT_STANDS` | 12-02 | 79 | 25 | 123 | 44 | 1 |
| `RECURSIONS` | 11-12 | 26 | 21 | 32 | 6 | 66 |
| `WAITS` | 11-30 | 82 in 3 | 17 | 90 | 8 | 2 |
| `COSTLESS` | 11-27 | 29 | 15 | 37 | 8 | 13 |
| `HANDED_CODE` | 11-27 | 5 | 15 | 26 | 21 | 6 |
| `TOKEN_ROLES` | 11-27 | 47 | 14 | 47 | 0 | 0 |
| `ROLE_MENTIONS` | 11-27 | 5 | 9 | 8 | 3 | 18 |
| `QUESTIONS` | 12-02 | 37 | 8 | 145 | 84 | 0 |
| `BOUNDARIES` | 11-30 | 15 in 5 | 5 | 17 | 2 | 0 |
| others (12 lists) | | 107 | | | | |

1,251 entries were moved or renamed with no change of meaning, in 75
commits. 14 commits moved ten or more and moved more than they added
or removed; all 14 are refactors, and they moved 1,123: the rename of
the crates of the rules and the checker (`6c87d3bbf`, 361), a crate for
each layer of the checker (`fad88187a`, 233), the modules filed by
layer (`ce75c0045`, 207), the rules in six trees (`c92e08f99`, 104),
conversion as a crate (`a328afb84`, 68), and nine more of 10 to 24.
(The brief's "eleven commits, about 1,400 entries" is another cut of the
same; this is mine, with its rule above.)

A list keyed by a path pays for every move of the code it names. A
reason written beside the code it excuses moves with it:

```rust
// decides: positions.here — the one answer to where the walk stands
fn position_here(&self) -> Here { /* … */ }
```

The scan then refuses a pattern with no such marker in the function
around it, and a marker with no pattern under it. No list is kept, a
rename costs nothing, and the reason is read where the code is. It is a
second choice for every rule above that no type carries (8, 9, 11, 12,
13, 14, 19, 20), and it is still a scan.

## Where the survey's table is wrong for this code

- **Depth.** "Each recursive function takes a `Depth` token": it is not
  closer than what exists. Our guard is already a closure only the layer
  gives (`Nesting::nested`), and the breach is not calling it, which a
  token does not catch (8).
- **A blocked value.** `Result<Settled<T>, Blocked>` with `?` is built:
  `Rule<Settled<WeakHead>>`, the wait `Refusal::Stuck` on the side
  without an answer. What leaks is the raw `Value`, a public enum, and
  `weak_head` giving one (1). The raw type is not private to one crate,
  and cannot be: conversion and the machine read it in two crates.
- **An error never dropped.** `#[must_use]` and a drop bomb: `Result`
  and `Stop` are `#[must_use]` already, and the breach is a pattern
  (`Err(_)`), which `must_use` does not see; `Stop` is `Copy`, so it
  cannot be a bomb (11).
- **Set and put back.** A closure-scoped call: built (`setting::with`,
  `Bracket`), 54 uses. What is left is 31 pairs written before it (5).
- **A lower layer never names an upper one.** The crate graph: built
  for the rules and the checker, which are chains, so Cargo's refusal of
  a cycle is the check. What is not kept is the table beside it (6).
- **An index of one table in another.** A newtype per table: built for
  the region (`Id<Node>`) and the terms. Left: the marks (3). The tables
  made at run time, a check and an attempt, are told apart by a serial
  at run time, and a brand would spread into 586 signatures (24–30).
- **A constant is a bound or not.** A `Bound` type serves 6 rows of 36;
  most of the list is marks (12).
- **A list read by position.** One macro table: built (`enumeration!`,
  `constructors!`, `roles!`, `codes!`). It is also where 2 goes.

## What I did not get to

- The 184 fixes after 11-29 by their subjects, with 8 bodies read;
  their classes are not counted as the faults file counted the ones
  before.
- The 220 structs with public fields, to say which hold an invariant
  (31).
- The callers of the two `reading.rs` pairs, to say whether the `?`
  skipping the put back is a defect today (5).
- The 187 `.expect(` and the asserts, to find bounds held by an
  assertion (24–30).
- The functions on guarded cycles, to say how many a machine would
  replace: I counted the 122 that call a guard, not the cycles (8).
- The calls through the `Deref` chain, which a scan of text cannot
  tell from calls of a layer's own methods (15).
- MCP #1011 itself (8).

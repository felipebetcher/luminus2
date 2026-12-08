# What runs: one rule of whether a part is code

Row B.2.1 of `scratchpad/plan.md`. A design: nothing here is built. Read
at `8338829a9`. The probes below were not landed.

## Bottom line

- **Two rules today.** The count decides whether a part is code by its
  position: what the part is given to, and how that is held (`Given`,
  `held_standing`, in `luminus_rules_use_count`). The walk of copies
  decides by the class of the binder alone: it walks a bound value or an
  argument only where the binder is held `linear` or `free`. They part in
  four places (section 2). Three of them make the compiler accept a
  program the text refuses (A3 of `failing.md`).
- **The one rule is the count's, asked at the copy.** `Given` and
  `held_standing` are already "decided here and nowhere else, for the
  walk that logs and the replay alike" (`log.rs`). The walk of copies asks
  the same rule at each part it would push, at the values of the copy.
  The class of a binder then says only whether the binder has a layout.
- **What it costs a check.** With the walk under the count's rule (a
  probe, over the quick run): 502 bound values and 287 arguments walked
  that are not walked today, 11 copies walked that are not walked today,
  none stopped. 892 programs, 0 failed: no program that passes today is
  refused.
- **Three points the text leaves to the owner** (section 1, the end).
  None of them blocks the first row.

## 1. The text

Every sentence that decides whether a part is code:

- **T1**, `compilation.md`, first paragraph: "What runs is what is of
  class `free` or `linear` at the instance. Every binder held at `ghost`
  or `tracked` is erased, and so is every erased definition, every
  tracked function and every token: none is code, and none is in a frame,
  a prototype or a symbol."
- **T2**, the same paragraph: "A call of a total definition whose result
  has no byte and whose body reaches no `external` is no code, and
  neither is building or taking apart a value of no byte."
- **T3**, `syntax.md`, Bindings: "Without `ghost` the value is code
  whatever the class of its type: a call there runs, and a `match` there
  on a value in the program takes it apart ... Written `ghost`, the value
  is an erased position, where nothing is counted."
- **T4**, `theory.md`, Counting: a position "runs: an argument for a
  binder held `free` or `linear`, or a field or a scrutinee in the
  program of a value in the program"; "is tracked: an argument for a
  binder held `tracked`, or a field or a scrutinee held so"; "is erased:
  inside a type, an argument for a binder held `ghost`, the value of a
  binding written `ghost`, the body of an erased function, or a lambda
  where an erased value is expected."
- **T5**, `theory.md`, Rules, 6: "**Erased or tracked code** is an
  erased position and the body of a tracked function or of a function
  inside one: no instruction is emitted there." A tracked position is
  not in that list: code is emitted there.
- **T6**, `compilation.md`, Instances: "a binder whose type is of class
  `ghost` or `tracked` at the instance is erased there."
- **T7**, `theory.md`, Three kinds of function: an erased function
  counts nothing; a tracked one "emits no code and counts its tokens";
  every other function runs. "A declared function ... that runs is code."
- **T8**, `theory.md`, Rules, 5: a `match` whose value is not in the
  program "runs where one of its branches runs".
- **T9**, `values.md`, What runs: "A binder runs, and has a layout,
  exactly where the value it binds is in the program: in the body of a
  function that is code, where code runs." "A function is code where its
  value reaches the program: a definition that runs, a function written
  where code runs, and a function the value of a `constant`, or of a
  definition of the top level, holds."

Read together, T3, T4 and T5 decide by position: a part is code where
it stands outside erased or tracked code. T6 makes the position depend
on the instance, since whether a binder is held `ghost` can change with
it. T1's second sentence speaks of binders: a binder held at `ghost` or
`tracked` has no frame slot. T2 takes some calls out of code.

**Points the text leaves open, for the owner.** I do not choose them.

- **O1. T1's first sentence against T3.** Read alone, "What runs is what
  is of class `free` or `linear` at the instance" makes the value
  `puts(text = "hi")`, of class `tracked`, no code. T3 makes it code
  whatever its class, and T2 says that a call whose body reaches an
  `external` is code even where its result has no byte. Every effect of
  the library gives back only tokens, so under the first reading no
  effect runs and `hello.lus` prints nothing. This design reads T1's
  first sentence as of binders and values held, and T3 for calls. The
  count reads it so today (`log.rs`, `Given::name`: "a call there still
  runs").
- **O2. What T2's "reaches no `external`" counts.** Whether an
  instruction of the backend's table, which is declared by an `external`
  (`compilation.md`, Declared functions), and one written
  `#[operation_on_values]` that reads and writes no memory, is an
  `external` for T2; and whether "reaches" is read at the instance,
  where a call through a key may reach an `external` at one instance and
  none at another. The text says neither.
- **O3. A field of a tuple held `ghost`.** T4 lists "an argument for a
  binder held `ghost`" as erased, and says nothing of a field of a tuple
  held `ghost`. `compilation.md`, Layout, gives such a field no byte, and
  T2 says that "building ... a value of no byte" is no code, but a call
  in that field that reaches an `external` is not covered by T2. The
  count erases such a field (`Given::field` with `erases_ghost`); the walk
  walks it. Program 4 below is refused today with LUS6008, and the text
  decides whether it should be.

## 2. Who decides today

Read, not found by names: every place that walks, or asks of, a part
and says whether it is code.

- **D1, the count's position** (`luminus_rules_use_count`: `log.rs`,
  `Given`; `log/counting.rs`, `held_standing`; `here.rs`, `Here`). Each
  rule of typing enters the position of each part it asks for, with the
  `Given` of its form: a binder of a function, of a tracked function, of
  a constructor, a field of a tuple, a name. A part is erased where it is
  held `ghost` and is not a name, or is a name written `ghost`. A
  position is code (`compiled_code`) where something is counted, outside
  a tracked function and a function the checker runs, and outside a part
  the checker computes. It is decided for the generic body: a class not
  known counts as `linear`.
- **D2, the replay** (`replay/compiled.rs`): a layout for each binder
  held `linear` or `free` where `compiled_code`; a copy demanded at each
  logged call where `compiled_code`. It reads D1.
- **D3, typing at a call** (`forms/call.rs`): logs a call as one that
  may demand a copy only where the callee runs, the position is
  `compiled_here`, and the callee has an instance binder
  (`chooses_at_compile_time`). This decides which calls are copies, not
  what runs.
- **D4, the walk of copies** (`luminus_rules`, `copies/`), at each copy:
  a bound value and an argument are walked where the binder is held
  `linear` or `free` (`copy_sequence`, `copy_call`); the value an `Open`
  takes apart, a join point's value, a scrutinee, every field of a
  tuple, a projection, a cast and the parts of the primitives that run
  are always walked; of a case, the arm a known value takes, or every
  arm; a call of an erased or a tracked function is not walked; a
  constant is computed and not walked; a mention is not walked.
- **D5, the replay's runs** (`replay/runs.rs`): where a reason to be an
  action is kept (`compiled`), what may not end where nothing runs, and
  T8. It reads D1.
- **Nobody implements T2.** No code decides that a call of a total
  definition with no byte that reaches no `external` is no code.

Where they part, form by form:

| Form | Text | D1, the count | D4, the walk | Parting |
|---|---|---|---|---|
| a value bound to a name held `linear` or `free` | code | code | walked | none |
| a value bound to a name held `tracked`, not written `ghost` | code (T3) | code | not walked | 1 |
| a value bound to a name held `ghost` by its type alone | code (T3), unless T2 | code | not walked | 2 |
| a value bound to a name written `ghost` | erased (T3) | erased | not walked | none |
| an argument for a binder held `linear` or `free` | code | code | walked | none |
| an argument, or a constructor's field, for a binder held `tracked` | code (T4, T5) | code | not walked | 3 |
| an argument for a binder held `ghost` at the instance alone | erased there (T6) | code, for the generic body | not walked | none: D1 decides for the generic body, D4 for the instance |
| an argument of a call of a tracked function, not held `ghost` | code: a tracked position (T4, T5) | code | not walked: the walk left the whole call | 7, found in B.2.2 |
| a field of a tuple held `ghost` | open (O3) | erased | walked | 4 |
| a scrutinee; the arms of a case | T4, T8 | by position | scrutinee walked; one arm or every arm | none |
| a loop, a join point, an `Open` | code | code | walked | none |
| a definition that runs, named as a value | code where it reaches the program (T9) | no copy logged (D3) | nothing | 5, for a build alone |
| a function written in a constant whose type holds a code address | code (T9) | owed where the type holds code (`beside`) | a constant is not walked | 6 |
| a call of a total definition whose result has no byte and reaches no `external` | no code (T2) | code | walked where its binder is `linear` or `free` | nobody implements T2 |

The program for each parting (1 to 4 run at `8338829a9` with `luminus
check --root std=library`; 5 and 6 read, not run):

1. A3 of `failing.md`, `show(x = x);` binding the tokens `show` gives
   back. Accepted; with a `u64` beside the tokens, LUS6008.
2. A value of class `ghost` by its type, bound to a name not written
   `ghost`. Accepted; with the call as the body's result, LUS6008 at the
   call in `erases`.

   ```
   Owned = linear type { (value: u64) };

   external close: function (T: Type = _, x: T, owned: Owned) -> Unit;

   hand = function (T: Type = _, x: T, owned: Owned) -> Unit {
       done: Unit = close(x = x, owned = owned);
       done
   };

   kept = function (n: u64, owned: Owned) -> Unit {
       hand(x = n, owned = owned)
   };

   erases = function (n: Natural, owned: Owned) -> Unit {
       hand(x = n, owned = owned)                            // accepted; LUS6008
   };
   ```
3. A call given to a binder held `tracked`. Accepted; with `Kept` a
   `linear type { (value: u64) }`, LUS6008 at line 16.

   ```
   Owned = linear type { (value: u64) };
   Kept = tracked type { Made };

   external make: function (T: Type = _, x: T, owned: Owned) -> Kept;
   external consume: function (kept: Kept) -> Unit;

   hand = function (T: Type = _, x: T, owned: Owned) -> Unit {
       consume(kept = make(x = x, owned = owned))
   };

   kept = function (n: u64, owned: Owned) -> Unit {
       hand(x = n, owned = owned)
   };

   erases = function (n: Natural, owned: Owned) -> Unit {
       hand(x = n, owned = owned)                            // accepted; LUS6008
   };
   ```
4. A call in a field of a tuple held `ghost`. Refused, LUS6008 at line
   14: the walk walks the field, and the copy `hand(T = Natural)` erases
   `x`. Whether it should be refused is O3.

   ```
   external show: function (T: Type, x: T) -> u64;
   hand = function (T: Type, x: T) -> u64 { show(T, x) };

   paired = function (T: Type = _, x: ghost T) -> (count: u64, witness: ghost u64) {
       (count = 1, witness = hand(T, x))
   };

   kept = function (n: u64) -> u64 {
       (count = c) = paired(x = n);
       c
   };

   erased = function (n: Natural) -> u64 {
       (count = c) = paired(x = n);                          // LUS6008
       c
   };
   ```
5. `twice(f = add_one, x = 1)`, with `add_one` a function of no instance
   binder. Nothing changes for a check: `add_one` is checked by its own
   block. A build that starts at `main` must walk `add_one`, and neither
   D3 nor D4 demands it (`walk_part`, `Form::Mention`).
6. A generic function that holds, in a `constant` of a type that holds
   a code address, a lambda that calls a generic function at its own
   `T`. D2 owes the lambda's layouts and copies where the type holds
   code; D4 computes the constant and never walks the lambda, so the copy
   it demands at each instance is walked by nobody.

## 3. A wrong program accepted today

Yes: programs 1, 2 and 3 above, entry A3 of
`scratchpad/specification/failing.md`. The text refuses each with
LUS6008 (`compilation.md`, Instances): the copy `hand(T = Natural)`
erases `x`, and its body hands `x` to an `external` in a call that is
code (T3 for 1 and 2, T4 and T5 for 3). The compiler accepts each,
since the walk of that copy never reaches the call. Built, the copy
would call `show` with `x` left out of a C prototype that has it. The
same miss would let a layout (LUS6002) or a prototype (LUS6006, LUS6010,
LUS6013) go unasked.

## 4. The one rule

**Where it is written.** Once, where it is today:
`luminus_rules_use_count`, `Given` (`log.rs`) and `held_standing`
(`log/counting.rs`). Given the form of a part (`Given`), the mark and the
type of what it is given to, how the value around holds it, and whether
the walk stands in a tracked function, it answers: erased, or held at a
class. It becomes a function of the layer's `rules_only` traits, which
`luminus_rules` may call and which `luminus_rules` does not re-export.

**What reads it.** Typing's rules, as they enter each position (today);
the replay, from the log (today); and the walk of copies, at each part it
would push (new). The walk asks it with the `Given` of the form it
stands at, the same `Given` that form's rule of typing enters:
`Given::binder()` or `tracked_binder()` for an argument, by the kind of
the callee; `Given::built()` for a field of a constructor;
`Given::field()` for a field of a tuple; `Given::name()` for a value a
sequence binds. A part the rule erases is not walked. Any other part is
walked. Of a binder, the walk still asks whether it is held `linear` or
`free` at the copy, and only that decides whether the binder has a
layout (T9).

**What it reads.** The text's terms and nothing else: the class of a
type at the copy (`held`, `held_given`, the class of `theory.md`, The
class), the mark written, the form of the part, and whether a tracked
function stands around. No search, no unknown: a copy is closed.

**Once, or at each copy: at each copy.** Whether a binder is held
`ghost` depends on the instance (T6).
`tests/externals/instance_erases.lus` shows it: `x: T` is in the
program in `hand(T = u64)` and erased in `hand(T = Natural)`. D1 decides
for the generic body, where `T` counts as `linear`. The walk must decide
at the values of the copy. Where the class does not wait on an instance
binder the answer is the same at every copy. It costs one call of the
rule, and the walk makes that call today in `held`.

**What it leaves.** Nothing new for a check. For a build, the erased
copies (B.3.4) write each part's answer where the walk makes it:
absent where erased, code with no byte where held `tracked`, code with a
layout where held `linear` or `free`. The lowering reads it and decides
nothing. No table is keyed by node: one node of a frozen block may stand
at two positions (`luminus_terms`, `share.rs`), so the answer belongs to
the position. The walk holds the position as it pushes the part.

**Its cost.** Time: one call of the rule for each part a copy pushes,
beside the class of the type at the copy, which the walk asks today.
Over the quick run, 789 parts more are walked (502 bound values, 287
arguments), and 11 copies more. Space: nothing beyond the parts on the
walk's stack.

**What the class of a binder still says.** Whether the binder has a
slot and a layout (`free` or `linear` at the copy), and how the uses of
what flows into it are counted. It no longer says whether the value
bound is code.

**T2 is not in the first row.** No program of the quick run needs it:
under the count's rule no new copy stops (section 6). T2 removes code
and would excuse a stop. Writing it waits on O2. Its place is the walk
at a call: a call that is code by position is no code where its callee
is total, its result has no byte at the copy, and its copy reaches no
`external`. That last fact is a summary of the callee's copy, kept with
the copy in the set the walk keeps (`Copies`).

## 5. How others do it

- **Verus** (read: `source/vir/src/modes.rs`, `source/rust_verify/src/erase.rs`).
  The mode of each variable use, binder, call and constructor is decided
  once, by the check of modes, and recorded per function in
  `ErasureModes` (`local_modes`, `binder_modes`, `ctor_modes`, by
  span). The eraser reads that record by span and decides nothing of its
  own. Modes are written in the types (`Ghost<T>`, `Tracked<T>`), so no
  mode changes with an instance.
- **Idris 2** (read: `src/TTImp/ProcessType.idr`, `findErased` stored as
  `eraseArgs` in the definition; `src/Compiler/CompileExpr.idr`, which
  reads `eraseArgs`). The erased positions of a definition are found
  once, from its type, and kept with it. One case shows the danger of
  erasing by type alone: `CompileExpr` keeps evaluating a scrutinee whose
  data holds an erased `%World`, "if the data structure contains a
  %World, that we've erased, it means it has interacted with the outside
  world, so we need to evaluate to keep the side effect". That is our
  call that gives back only tokens.
- **Lean 4** (read: `src/Lean/Compiler/LCNF/ToLCNF.lean`, `visit` and
  `visitAppArg`; `ToMono.lean`, `argToMono` and `argsToMonoWithFnType`).
  Erasure is decided twice, both times by the type of the term: in
  `toLCNF` a proof or a type former becomes `.erased`, and `toMono`
  erases again type parameters and arguments whose parameter type is
  erased. Deciding by type is sound there, since a term whose type is a
  proposition has no effect. It is the walk's rule, and here it is not
  sound, since our tokens are given back by calls that have effects.
- **Agda** (read: `src/full/Agda/Compiler/Treeless/Erase.hs`). The eraser
  decides again, at compilation, from the modality of each argument,
  whether it is forced, whether it is used, and the type, memoized per
  function (`funMap`) and per type (`typeMap`). The memo of types rests on
  an assumption the code itself notes: "#2916: Only update the memo table
  for d. Results for other types are under the assumption that d is
  erasable!"

The hypothesis these support: decide once, by position, where the modes
are checked, and have erasure read that decision (Verus, Idris 2).
Deciding again at erasure by the type of the term is sound only where a
term of an erased type has no effect (Lean 4). Ours is the case Idris 2
guards by hand. What differs here is T6: a class can change with the
instance, so "once" means one rule, asked at the copy, and not one
answer for the generic body.

## 6. What changes for a check

A probe, not landed. In the walk of copies, a value bound to a name not
written `ghost` and an argument whose binder `held_given` does not hold
at `ghost` were walked too, each marked as new, and so were the copies
they demanded. Over the quick run (`tunings=none`):

- 502 bound values and 287 arguments walked that are not walked today;
- 11 copies walked that are not walked today, and none stopped;
- `programs: 892 programs, 0 failed, 0 owed`.

So no program that passes today is refused, and programs 1, 2 and 3 are
refused with LUS6008, as the text says. The probe did not change the walk
of the fields of a tuple (O3).

## 7. The rows

| Row | Size, from our code | Ends at |
|---|---|---|
| B.2.2: the walk of copies asks the count's rule of a position. `held_standing` and `Given` become a rules-only function of `luminus_rules_use_count`; the walk calls it at the copy for a bound value, an argument, a field of a constructor and a field of a tuple, and the binder's class decides only its layout. Programs 1, 2 and 3 in `tests/externals/`, marked LUS6008 | 120 to 250 lines in 4 or 5 files (`log.rs`, `log/counting.rs`, `copies/walk.rs`, `copies/cases.rs`), and three programs | the three programs are refused; A3 leaves `failing.md`; the quick run says what it says today otherwise |
| B.2.3: a field of a tuple held `ghost`, once the owner reads O3 | 20 to 60 lines in `copies/walk.rs`, and program 4 | program 4 says what the text says |
| B.2.4: T2, once the owner reads O2: a call of a total definition whose result has no byte at the copy and whose copy reaches no `external` is no code; the copy keeps whether it reaches one | 150 to 300 lines in `copies/` and the set of copies | a program whose only stop is in such a copy is accepted, and the erased copies leave the call out |

B.3.2 to B.3.5 keep their sizes. B.3.3 starts the walk at `main`, and
under B.2.2 that walk visits every call that runs, so it adds only the
three ways of demand of "The erased copies, read". B.3.4 writes, at each
part, the answer B.2.2 asked. B.3.2 to B.3.5 wait on B.2.2 alone. B.2.3
and B.2.4 change what is written, not how.

# What is left before the switch

The switch: the compiler runs the new elaborator, checker and engine
alone, and `luminus_kernel` and `luminus_elaborator` are deleted. The new
compiler is done where it accepts the programs `language/` says are right
and refuses the others with the error it says (`RUST.md`, What a change is
checked against). Done means: the net `core` passes every test program, or
each that fails has its test fixed by the language; every library block
stands; and `check.sh` passes with the old crates gone.

## Where it stands

The net `core` (`python3 -I compiler/core.py run [folder/]`) runs the new
pipeline alone against the tests' marks, and prints how many of the
library's blocks stand. It is the one measure of what is left; a wave
starts and ends with it, by `core.py count` and `core.py compare`. The
library is checked once for a build and kept, and the count of a commit
is kept for every worktree.

At fd1258c4, the end of wave 2 (`core.py count`, kept too as 07d4e2a8,
its plan): 67 of 389 programs pass, and 529 of the library's 1,175
blocks stand. Wave 2 began at 44 and 345, wave 1 at 18 and 241. Checking
the library takes 762×10⁹ instructions, 123×10⁹ at f842e02b. The
programs that fail, each counted once for each way (a program may fail
several ways):

| Programs | Way | Area |
|---|---|---|
| 94, and 14 by the library | an instance whose type failed | E, C |
| 52 | LUS2001 marked and not reported | F |
| 44 | LUS2001 reported where no mark asks | F, C, E |
| 29 | LUS3001 marked and not reported | E (deciders) |
| 29 by the library | a form whose role is not played | E |
| 27 | a binder left out that unification leaves open | C |
| 26 | `Malformed` | F |
| 21 | a token no candidate answers | E |
| 21 | LUS2002 marked and not reported | F |
| 18 | a goal not decided where the other decisions are not written | E |
| 18 | a `_` that unification leaves open | C |
| 16 | LUS2002 reported where no mark asks | C |
| 15 | LUS4001 marked and not reported | F |
| 11 by the library | LUS2001 | C, E |
| 10 | the address of a place | E |
| 8 | past the cap, none since 5f0510cf | G |

Failing one way alone: an instance whose type failed 17, a token 8, past
the cap 8, a binder left out 7, a form by the library 7.

## The plan by concept

From 9fd5bb05 the tasks are drawn from `concepts.md` §5: each a concept
of `language/` written once, at its place, for every form, with the
per-form versions removed, and checked against that section's programs.
The count measures; it no longer chooses the task. The lanes there run
side by side where they share no file. Running: names (N), a read with a
default (D), and task 4, the read-back whole (R).

## How the plan works

**Areas.** The work is split by area, below, each with its backlog. An
area owns its files, so sessions in different areas do not meet.

**Waves.** A wave is a fixed set of at most three tasks, chosen when it
starts and shown to the user. It ends when those tasks end; nothing is
added to it while it runs. At its end the net `core` is counted again,
each backlog is ranked by how many programs and library blocks its items
hold, and the next wave is chosen from the top.

**A task** is a closed brief: what to do, its check stated at the start,
and a new session for it. A session that ends takes on only the
continuation of its own task.

**What a session finds** goes, by its area, into that area's backlog
here. It does not become work at once, but where:
- it blocks the session's own task: the session handles it inside the
  task;
- it is grave, breaking the machine or the engine's guarantee for every
  program: it is fixed at once.

**A task is not rebased while it is worked on.** What lands beside it
meanwhile is no part of its work: it keeps its base until it is done,
counts its tip against that base, and only then rebases once, runs the
checks that take seconds (unit tests, the structure test, `fmt`,
`clippy`) and the library once on the rebased build (`core.py run
library=failing`, about half a minute), and lands, with no count again.
The library's line is what shows two changes that build together and
break together: fe873575 and e3f122d2 each put a choice at stage 10,
every block panicked, and no check that takes seconds saw it. Whoever starts next counts the
tip as its base, which shows what two changes do together.

**Every task is checked the same way:**
- the net `core` and the library's blocks that stand, before and after:
  the kept count of the base and the count of the commit (`core.py
  compare`), once, when the task is done. While it is worked on, only
  the programs and the library's blocks it concerns are run (`core.py
  run PROGRAM`, `core.py run definition=NAME`); a fix is not followed by
  a count of the whole net;
- every moved verdict, either way, read against `language/`;
- the engine's two order checks on, and the programs and the library's
  blocks concerned in seeds 1 to 8 (`core.py run PROGRAM
  definition=NAME seeds=1,2,3,4,5,6,7,8`): every order says what the
  engine's says;
- the structure test, the unit tests, `fmt` and `clippy`;
- the limits of `RUST.md`, Checks.

## Wave 3, running

Chosen from the count at fd1258c4; each a new session.
1. **E and C, the library's instances stand.** 94 programs and 14
   library ways rest on an instance whose type failed. What stops
   `decide_order_of_natural`, and so `order_of_natural` and every `<` at
   a `Natural`: the decisions of a hole by its type, one value and one
   constructor (E), and a recursive call under a branch's refinement
   (C). Then the other instances E lists.
2. **F, each error at the place and under the code the language says.**
   52 programs miss a marked LUS2001 and 44 report one unasked; 19 of 23
   read are one error said at the signature where `errors.md` names the
   body (`met_at`). 26 end `Malformed` where the language gives a code
   (two values of two keys, two numbers in one class). The other places
   F lists.
3. **G and H, what a check holds and costs follows what is written.** A
   literal a leaf to the engine, the successor view in the unifier alone
   (`costs.md`): 8 programs pass 4 GB or their limit, and a run of a
   folder that holds one dies at the cap with every program in it. Then
   the library's check, 123×10⁹ instructions at f842e02b and 762×10⁹ at
   fd1258c4 while its blocks that stand went from 345 to 529: where it
   goes.

Wave 3 task 3 landed (5f0510cf, 8e36317f, and the measure's lines): a
number literal is a leaf to the engine, and the eight programs past the
cap are checked within it, in 1 to 3×10⁹ instructions and 0.02 GB but
`literals/lists` (35×10⁹, 0.75 GB, computing a list of 100,000): 69
programs pass, 529 blocks stand, the library takes 721×10⁹ instructions
where it took 762×10⁹. Where the rest goes is in H.

4. **A, the engine's trials and barriers** (wave 4's task 0, started in
   the slot task 3 freed): one structure, model and Rust together, so a
   rule's writer cannot write what the defaults and `FromTable` met
   (area A). Its design is shown to the user before it is built. The
   hypotheses it weighs: each choice kind a stage of its own, the listing
   refusing two at one stage, and two choices the language orders not
   an ambiguity said, not a pick; a trial ended as a block ends; reads
   pending at a barrier answered first in a trial, kept where the reader
   goes on and given back where it fails, then the choices, then the
   reads answered for good (Lean's order); the first run keeping each
   given-up trial's cause, so a refused block is not run again to be
   explained (H); the engine giving a conflict the place of the action
   that met it; the guard of the head key run to rest. Later, not in it:
   at a barrier, every choice that touches no hole of a lesser one taken
   at once, each in its trial.

5. **E, tokens** (in a slot freed while the engine is built): what
   `tokens.md` says of tokens, written; 22 programs end at a token no
   candidate answers.
6. **B, heads** (likewise): a call the checker computes shown to the
   engine as a head (four programs panic the head key's check), and
   names and given defaults kept beside the type, not in its head.

7. **E, the deciders**: what `proofs.md` says the deciders decide,
   with its codes (the goals not decided, LUS3001, the judgments).
8. **F, usage and termination at their place**: landed at 2df732f2, 86
   programs.
9. **G, layouts and externals**: the LUS6xxx checks in the new pipeline.

**Next, in this order:**
- I: a rebuild then checked the whole library in 1.7×10¹² instructions;
  since bda5029f it is 260×10⁹, about 26 s, and a rebuild after a change
  takes seconds, so a run that checks only what a program reaches is not
  needed now. The readable trace landed at 7afb45d8 (`LUMINUS_TRACE`).
- After the engine lands, the root causes it blocks, each a task:
  - F and the language: every root error of a definition, in the order
    of the source, where `errors.md` says one (approved by the user). A
    root is a conflict that rests on no other, so a cascade is not said;
    the five LUS4001 marks 2df732f2 removed come back where they are
    roots. Lean (`sorry` and its suppressed messages) and Rust (the
    error type) are the references to read;
  - C: a value true only under a branch's refinement leaks to a hole
    made outside it, which stops `order_of_natural` and through it
    about 96 programs;
  - E: the role `Access` reads, 29 programs.
- A task is chosen by its root cause, not by the way the count says a
  program fails: of wave 3's ways, "a token no candidate answers" was
  mostly facts, and "an instance whose type failed" a refinement that
  leaks. Each wave starts by tracing the largest ways to the causes in
  the code, read-only, before its tasks are written.

A settled read whose meaning follows its reader landed, with cause 3 of
`causes.md` (`fix/stage-settled-read`): a settled read of an open hole
by a choice's run is "not proved" once every choice before that choice
is taken, and by any other run once every choice is (model, proofs,
search and engine; `trials.md`, last section). `Taught` reads at its
stage and decides before the defaults; the table's "rests on" asks
whether a way before the table found the binder; "not proved" is
`NotProved`, an action of `Stage::LAST`; the term defaults compare
plainly. An instance that failed is filed at the slot its declaration
names, so a slot none is at is `Absent`, and what reads a slot one is at
rests on it, the failure named. 107 programs pass (105 at c64fdde6), 745
blocks stand (743). The lines that read `order_of_integer`'s slot now say
its root, `decide_order_of_integer`'s panic (cause 1); what cause 3 hid
is in its section. Literal types first of all do not hold yet: the pair
that gives a branch's literal its type is posted only in the branch,
against a hole of the `match`'s scope (C).

Names beside the type simplified landed (the review of
7b95c5bb..e3f122d2; B, "Names beside the type"): a node says the names
of the type it stands at, with no scope and no levels, on the side of it
a reader stands, or where a binder writes `= e` the term of this member
the type is written at; a function and a tuple say the term their form
writes. The write-back, `SayValue`, the stage `SAID`, `Within` and the
checker's `in_place` refusal are gone. A default `= e` of a type written
in another member or under values not in place, which only names reach,
is refused as unwritten (two shapes, neither in the net). 109 programs
pass, 805 blocks stand, as at 0807aba5 (the base with the stage of
`SayValue` moved off the default's, where every block had panicked):
`elaboration/checked_only_parts` no longer says LUS2009, and
`loops/errors`, `meetings`, `names`, `runs` and `written_at_depth` no
longer say LUS2001 (`ValuesApart`) at a loop's head, where they are
right.

**Tasks from `causes.md`** (ranked by what each cause holds). As slots
free: cause 4, casts along an `Equal`; causes 7, 9 and 12.

Cause 11 of `causes.md` landed (9f2f8613): a block's node hole after a
statement is decided as a sequence whose weak head is its value's hole,
a value that waits, and the engine met the node hole with that decision
by the language's equation, whose `Unify` solved the value's hole as the
node hole, a value that holds itself. The equation now reads a hole its
rule decides as what the rule decided (`unify.rs`, `equate`). 110
programs pass (109 at 7afb45d8), 765 blocks stand (752);
`termination/decided_over_calls` passes, and 14 blocks that rested on
the ones refused are checked: they end at the deciders (E) or at a binder
left out (C).

Cause 1 of `causes.md` landed (556f038c): the guard of a pair of two
keys ran the language's equation and read an empty list of tasks as
accepted, where the `Unify` the equation posts asked its questions in
groups of their own, whose askers wait outside that list. The replay now
takes the own steps of the groups it opens and ends each step as the
engine does; the key was right. `decide_order_of_integer` and
`decide_integer_equal` stand: 109 programs pass (109 at 969c6b10), 752
blocks stand (750). The 41 programs that stopped at their panic now stop
at `order_of_integer`, which unification cannot write back (C). The same
guard was B's `operators/not_not_word` line 3 and `eta.lus` `Chain`.

A `match` a solution holds, written on a value that is no name, landed
(9c390bfc, counted as 0fc4cc69 on 20a7b531; `causes.md`, What stops
`order_of_integer`): where the rule refined the name the `match` was
checked on, and the value written in its place is none, each branch
states the scrutinee's equation the rule now leaves, `Equal(T, e, .C(fields))`, and the motive reads the scrutinee's
variable as its own; a branch that reads the refinement is refused under
its own name. 109 programs pass (109), 760 blocks stand (752). The 43
programs that read `order_of_integer` or `atomic.lus` now stop at the
next form, "a proof the checker is not shown" (C, below).

A proof written back landed (23a83a57, eccc9014; `causes.md`, What stops
`order_of_integer` next): the walk reads a told hole through folded, as
it reads every closure, so `decide_order_of_integer(b, a)` stays the call
where it was unfolded into `decide_integer_less_or_equal`'s decided
proof; and read folded, a `decided` term is a head that waits
(`Head::Decided`), which the walk writes as the term itself, goal and
certificate, applied to its locals and hypotheses. The opened reading
makes the same values, so conversion and the engine see no change, and
no node grows. Before it, 49f260e9: two stages numbered 10 (below, A)
made every program panic. 114 programs pass (110 at 49f260e9), 870
blocks stand (826). `order_of_integer` and `time_in` stand, in seeds 1
to 8. Of the 47 programs that met a proof, 4 pass
(`arithmetic/quotients`, `constants/checked_convert_literal`,
`literals/computed`, `operators/propositions`), 3 still meet one (C,
below), and the rest end at what the blocks first checked now say:
LUS2001 at `fixed_integers.lus` 910 to 986 (`integer(a) < integer(a)`
against `a < a`, a word by its view, E or B) and `atomic.lus` 747 and
757, LUS3001 at `prelude.lus` 1894 and `atomic.lus` 235 to 266 (E, a
`match` on a value that is no variable), LUS3008 at `rationals.lus` 875,
a binder left out at `fixed_integers.lus` 156.

B, names and defaults beside the head, landed (d347a8f5, 6211e9c0,
042a3e78): the head of a function type or a tuple type names no binder
and gives none a default, and a default `= e` is no part of it, so the
key compares structure alone and an imitation has no names. Every reader
of names, defaults or implicit binders reads the type where it is
written (`luminus_elaboration`, `holes.rs`, `written_type`): a hole its
rule decides as the term written, and a node's type hole as what the
node's question says (`Stands::Said`): the type asked of a lambda, a
tuple, a block with no value, a block and a `match` (whose rest and
motive stand inside them), the type found of a binding's value. A node
is asked by more than one question; each writes the type back at the
type hole's scope, its levels at that hole's own sites, and one that
writes none says its value in the last stage, where none wrote one
(`SayValue`). 109 programs pass (107 at 063585b6), 750 blocks stand
(745), the library in 274×10⁹ instructions (260×10⁹ at c64fdde6),
138×10³ of the rise in steps in `leading_zeros_are_below_width` and
`trailing_zeros_are_below_width`, which now pass the names they were
refused at and end at a decider (LUS3001, E). `equality/marks` `names`
passes; `equality/casts_open` and `matching/refined_then_lifted` pass;
`tokens/fixed_part`, whose library blocks now stand, reaches the fixed
part its search takes (LUS2001, E).

Every root error of a definition landed, with cause 5: each definition
says every root of its explanation, in the order of the source, where
`errors.md` said one (`member_errors`); the count of uses goes past each
fault it meets, said as a required question of its own (`FaultMet`), so
`usage/path_errors` `twice` has both its marks again; a trial of a choice
held to the end leaves no cause (`Engine.v`, `cause_hole`, the statement
`held_trial_leaves_no_cause`, `trials/held_candidate_leaves_no_cause`), so
a hypothesis that does not fit is no longer said as LUS2001 where a
decider's code or a hole left open is due. 105 programs pass (104 at
75806ed6), 743 blocks stand (743). The other four marks 2df732f2 removed
stay out: each rests on the error before it (`erased_errors` `f` and
`actions/errors` `i`: the count reads a typing that failed;
`class_errors` `h` and `l`: the count reads past a barrier taken after
the mark's error, A).

Slots freed while a wave runs take the next tasks that touch no file of
the tasks still running.

A read with a default landed (`reads.md`): a frame around a body of
reads (`known_by`) that a barrier answers "not known" at the stage it
names, the one way a rule reads what is not known by a stage; the settled
read by stage is a frame around one read, and `AsWritten`, `SayValue` and
the barrier's "not proved" go (model, proofs, search, engine and rules).
Cause 9 of `causes.md` landed with it: a `Content` argument read by its
type is its `.Initialized` where nothing gives that type a head once every
choice is taken. 111 programs pass (110 at 4df256c7), 856 blocks stand
(826); the library's barrier decisions 42,817 (61,565), and on the blocks
that stand in both the engine's instructions down 2.5%. Reading the type
expected of every node, which a `T` where a `Content(T)` is expected
wherever a value is expected needs, costs 32% more instructions, so it is
not written (C).

Cause 6 of `causes.md` landed (fe873575): a value meets the type expected
of it where every form ends (`forms/mod.rs`, `met`). A node with a type
of its own reads that type off its head, none of its parts checked
(`luminus_checker::type_written`), and only where it is a word the type
expected; a word where the `Natural` or the `Integer` is expected is
written read by `natural` or `integer`. Where neither is told but through
the node, a choice of the first stage writes it as it is (`AsWritten`),
outer nodes first, as unification would have; every other stage moved up
by one. An operator of arithmetic in a proposition over numbers is at the
meeting of its leaves (`Reading::OverNumbers`), and a block that only
groups is read as its value is. 105 programs pass (105: `memory/aligned`
passes, `equality/integers_errors` says its two LUS2001 at the signature,
B), 796 blocks stand (743), the library in 255×10⁹ instructions (260×10⁹),
its barrier decisions 50,105 (29,753, A). The `Equal` row of a view opens
and converts; what refuses it is B's.

Cause 2 of `causes.md` landed (4cd92e7b): a name a binding defines is its
value to unification and to the opening of a value
(`Reader::weak_head_through_names`), so a hole's scope, which keeps the
name beside its definition, reads as the checker's sequence, which holds
the value; the elaborator and the checker count one set of hypotheses
for a branch. 104 programs pass (102 at c6352617), 743 blocks stand
(651), the library in 260×10⁹ instructions (244×10⁹). `part_fraction`,
`above_of` and `length_below` stand, so `PartFraction` is played and
`Access` stands; the blocks over it are checked for the first time, and
what they reach is in C (cause 9 of `causes.md`, a constant written in a
branch, `congruence` over a `match` on a call), E (parts) and H
(`arithmetic/parts` past the cap).

A, trials open where a choice's run first writes, landed (bda5029f):
a choice's run reads and waits in its frame and its trial opens at its
first write; a trial held to the end holds only where it wrote (model,
proofs, search and engine; `trials.md`). The library's check takes
244×10⁹ instructions where it took 1,674×10⁹ at c2d599b5, 3,181 trials
where 97,245 opened; one block reaches the bound where 23 did. 102
programs pass, 651 blocks stand, as at c2d599b5; `tokens/meetings` has a
block whose explanation now ends. The literal's type and the settled
reads were traced, not changed (`trials.md`, A's backlog).

The task of deciders landed (e7658697): a goal no decider proves ends
under the code of its procedure (`Wrong::NotDecided`, LUS3001, LUS3008,
LUS3002, a judgment's code, LUS2015 for a literal's fit) where it was
counted apart; a goal is read at the type its question asked, so
`NoSize(T)` is a judgment before it unfolds; a judgment is asked again
with each fact of function type applied at the parts its result matches,
and decided by a contradiction in scope; the closure and the arithmetic
give each other the equations of numbers both see; a goal of arithmetic
that reads a `depth` fails as LUS3006. 96 programs pass (91 at
cf0085ac), 651 blocks stand (646). What the closure leaves to a
procedure not written stays counted apart by name; the other gaps that
now end under a code on right lines are in E.

Task 5 landed (bf392293, 66cf69e4): a fact no fact in scope answers is
left to the later ways, so the judgments a decided hole reads off a type
are decided again; a request's argument is open only where the source
leaves it out; a token none answers is built, or is LUS4018 where nothing
in scope might answer it. 83 programs pass (81), 582 blocks stand (580),
the library in 668×10⁹ instructions. Of the 22 that ended at a token no
candidate answers, 4 still do (`tokens/candidates_indexed`,
`opening_depth`, `fixed_arguments`, `meetings`); the rest end at the
deciders (E), at what unification cannot write back (C), or pass. What
is left of tokens is in E.

Task 3 landed at 0c9b2b23: a number literal a leaf to the engine, and a
read of a class filed under its root. The eight programs past the cap
end within it; 69 programs pass, the library 529 blocks, in 721×10⁹
instructions. 82% of the rise since f842e02b is 30 blocks that run to
the bound; 18 of them were refused early and spend the rest explaining
(H).

Task 1 landed at 2f4a37c5: a hole left out is its type's one value, a
step of a decided hole's item (`one_value.rs`, the checker's property
`OneValueBuilt`); the trial of what a branch taught reads its hole
before it refuses, and a mention in place of a hole a branch taught other
refinements is held as written. On aa43e422: 81 programs pass (77), 580
blocks stand (529), the library in 660×10⁹ instructions (721×10⁹).
`decide_order_of_natural` still fails, now at `.Greater { .Greater }`
(C), so `order_of_natural` does and 28 of the library's 40 instances do
not stand; the 12 that do are the additions, subtractions,
multiplications, divisions and remainders of `Natural` and `Integer`,
`decidable_equality_of_fixed_integer` and `no_size_of_array`.

Task 4 landed (`trials.md`): the barrier answers every read of a value
before it takes a choice, a trial is kept once no such read is left in
it, two actions are ordered by stage, place, kind and content, with one
stage for each kind of choice, a given-up trial's cause is a root of the
stuck read of its hole, and every conflict has a place; the head key's
guard runs to rest. Model, proofs, search and engine together; the
seven programs and `;~ ROOT` marks in the reference. On c2791b09: 91
programs pass (86), 646 blocks stand (582); the library in 1,668×10⁹
instructions, against 660×10⁹ at b4800aad, the rise all in 33 blocks
that reach the bound (A, H); the 1,127 that end in both cost what they
did (201.7 to 206.9×10⁹, trials at a mean depth of 8.2 where it was
10.6). 39 programs and 9
library ways lose "an instance whose type failed", and 19 programs and 9
library ways then report LUS2001 where no mark asks, nearly all at a
decided hole's `_` whose goal is an order of `Natural` (E).

Wave 2 landed: the traits on the head key, `Order` and every operator
trait (fd1258c4); every refusal said at a member (2ba8494f); the rules of
computation in force and a default decided in its trial (d71b76ca).

## The areas and their backlogs

### A. The engine and its model

- a decision at a barrier rests on every conflict met before it
  (`after_conflicts`), so a fault met past it is no root even where it
  reads nothing a conflict touched: `usage/class_errors` `h`, whose
  LUS4001 of `n` rests on the LUS2018 of its mark. Finer needs what the
  decision read;
- a stuck group refused before a later conflict is met rests on none, so
  a hole left open is said beside the error it follows from
  (`memory/contents` `held`: LUS2002 beside two LUS2001 at one node).
  Lean reports no unassigned metavariable where the definition has other
  errors (`logUnassignedUsingErrorInfos`, `hasOtherErrors`), GHC nixes the
  less serious errors where a serious one was reported
  (`cec_error_reported`). The design that holds: a stuck root is no root
  where its block has a root of another kind, in `roots` of the model and
  the engine together, with its statement;

- a trial of what a branch taught that is refused is taken again, 1,799
  times in C's `two_levels`, until the step bound: the block ends
  `stopped: bounded` in place of the refusal;
- two runs of one `Decide` read a hole's settled value at one barrier
  (`concurrency/orders` `released`);
- `tokens/meetings` `read_back` ends by the order, at the base too;
- the search's well-formedness broken where a hole is read settled beside
  a choice whose trial takes the block's tasks
  (`one_action_open_in_two_trials.program`);
- the index of readers files a task that reads a class under another
  class too, where a member names a hole whose value lies there; one key
  for each class moved a block of the library from 16,826 to 16,654
  steps. Whether the model means those keys is open;
- `actions/function_values.lus` panicked in seeds 6 and 8 at f842e02b;
  at de5c2979 seed 6 says what the engine's order says (seed 8 not run);
- a wait added to the reference of a variable (a read of its binder's
  decided type) makes `congruence_with`, `part_of_valid_is_valid` and
  `update` refuse (`TakenBack`) in the engine's order alone; the run that
  explains and eight drawn orders stand. The early default and the tie of
  two kinds of choice were the likely causes; both are gone (task 4), and
  the wait is not tried again yet;
- the order guarantee rests on the search over the reference programs:
  every statement of layers 3 and 4 of `EngineStatements.v` is stated and
  not proved, and three of layer 1 are proved (`EngineLayer1.v`);
- a number literal is a leaf (`Shape::Leaf`, 5f0510cf): a head whose
  part the language makes and holds once, which no walk enters and two
  of which are one exactly where their parts are. `Engine.v`'s `shape`
  has no leaf: the Rust reads one as the model's head over its parts,
  with the walks that would find nothing below it left out, and two
  leaves met as the model's meeting ends them;
- proofs stated and checked by the search, not proved:
  `closed_at_barrier`, `rises_at_barrier`, the case of `alike_steps_alike`
  for reads of a freeze; removed to be re-proved: `rises_head_of_holds`;
- a failure gives back the latest choice that wrote, whatever the failure
  read (`trials.md`, "A trial opens where a choice's run first writes").
  Finer needs a conflict set per write, what each tell rests on, which
  only the explanation keeps: `same_children_give_same_subtree` tries
  every candidate of the hypothesis of hole 312 again for each of hole
  309's (89, 98 and 212 trials), the run refused at 119,357 steps in
  22.7×10⁹ instructions, the explanation at the bound. The explanation
  shares the run's bound of steps (`Machine::run`): at 150429e8 the run
  takes 118,877 of the 131,072 and the explanation the 12,195 left, in
  which it meets no conflict (its trace, `explaining`), so the block ends
  `Unexplained` in every order;
- `value_laws` (`Engine.v`) says the equation of two values of two keys
  returns `Refused` at once, reading nothing. The checker's equation
  refuses them one action later: a comparison that meets a hole posts a
  `Unify`, which refuses (`convert.rs`, `same`). The engine refuses such
  a pair at once and runs no equation, so its verdict holds; the guard
  (`checks.rs`, `check_refused_at_once`) runs what the equation starts
  to rest. Whether the law should say so, or the checker's equation
  refuse at once, is open;
- the stages of the kinds of choice are numbers written in nine files
  of `luminus_elaboration` (`DEFAULT`, `SAID`, `TAUGHT`, …). fe873575
  moved every stage up by one, rebased over e3f122d2, which took stage 10 for
  `SAID`; both landed, the listing refused two kinds at one stage, and
  every program panicked from fe873575 to 49f260e9, the counts of
  f5a97a8a and b3a6eb6a among them. One list of the stages, in order, in
  one place, would make two such changes meet in its text;
- the explanation of a refused block where a frame's fallback meets a
  conflict goes on past it, where a given-up trial left the block stuck:
  the refused blocks' instructions rose 12.3% with frames
  (`read_cells_make_valid_array` 4.7×10⁹ to 19.3×10⁹, `reads.md`), H's;
- `trial_failure_is_its_own` and `stuck_rests_on_given_up` are not stated
  (`trials.md`); the `ROOT` marks of `trials/` check the second program by
  program.

### B. Heads and equality (`luminus_checker/src/holes.rs`)

**Names beside the type** (the review of 7b95c5bb..e3f122d2, built as
the next slot):

- *What stands beside the structure.* Of each binder of a function type
  or a tuple type: its name, and whether it is written, `= _` or `= e`.
  This is Coq's split (`Impargs` beside the reference, not in the term)
  and Agda's (`ArgInfo` and the name in `Dom`, which conversion
  ignores), fitted to an engine whose order cannot choose a name: Lean
  keeps names, binder info and `optParam` inside the type and lets the
  term unification keeps carry them, which is right only where one
  order is fixed.
- *The datum.* A node's hole `Said { of, side }` holds the list of
  (name, written or `= _` or `= e`) of the type it stands at, as text:
  no scope, no levels, no value (`Said::Names`); or the term a default
  needs (below). Every question of the node says the same, so a second
  decision is the same word (`tell.rs`, `decide`: two decisions
  conflict only where they differ), and no class meets what it holds.
  Nothing is written back, and no choice of a stage decides it.
- *Two sides of a node.* Within it, its form and a hole of its type
  standing within it (a `match`'s motive, the rest of a block from a
  binding by a pattern on, which `Within` copied) read the **asked**
  side: the names of the type its question asks, or none where it asks
  none (then the class is read, as a type written nowhere is). Outside,
  the **found** side: the type asked, or where none is asked (or the
  node is read with no type expected), the type found. Within never
  waits on the found side, which waits on the node's answer, which
  waits on what is within. One rule says the side (`holes.rs`,
  `written_of`): the place the hole stands at (for a node's own type
  hole, its reader's) within the node's, or not.
- *A function and a tuple*, checked and never inferred, decide their
  found side with the term their form writes, the signature or the type
  made of the fields (`found_written`), which a reader reads as any term
  a rule decided, names and defaults as written. So `g = function (x:
  Natural = k) -> Natural { x }; g()` takes `k`.
- *What a reader takes from where.* The structure (the binders' types,
  marks, keys, their count) from the type as its class holds it; the
  names and which binders are implicit from the names said, where a
  node says them, else from where the type is written.
- *A default `= e`* is a term under its closure: the scope it is written
  in and that scope's levels, then the binders before it (`evaluate.rs`,
  `binder_default`; `syntax.md`, Defaults), and a class writes none (a
  head gives none). So where a binder of the type said writes `= e`, the
  question says, in place of names, the term of this member the type is
  written at and how deep (`Said::Written`): a hole a rule decided,
  followed down to its term, or a function type or a tuple type of the
  store that grows read under its scope in place. Both depend on the
  declaration alone, not on what a question has read by then (a question
  inside a trial reads the same type opened where another reads its
  hole: saying the form it was read in decided the hole twice apart, in
  `matching/refined_then_lifted`), and a reader reads the term under the
  outermost variables of its own mention, at the member's levels. So a
  body with no value takes its function's result's `= zero`
  (`elaboration/signatures` line 46). Where the type said is written in
  another member or under values that are not variables in place, only
  names stand, and a call that leaves such a binder out is refused
  "unwritten: a default of a type only a question names", the same in
  every order: `take(zero, (a = zero))` with `take: function (n:
  Natural, p: (a: Natural, b: Natural = n))` (the type asked of the tuple
  is `take`'s, under the call's `n`), and `g = make(k); g()` with `make:
  function (k: Natural) -> Maker(k)` and `Maker(k)` a function type whose
  binder is `x: Natural = k`. Both pass at the base, through the whole
  type written back; no program and no block of the library reads one
  (traced over the whole net at 0807aba5). What would hold them: a found
  type read again where it is used, at the reader's own levels (Lean's
  type of a `let`), and the type asked of an entry told by its parent's
  form as a term.
- *Invariant it rests on.* The questions of one node agree on whether
  they ask a type and on the declaration of what they ask (they differ
  in levels and clock only); else the datum is decided twice apart and
  the block is refused.

- two marks one where they hold a value alike (`equality/marks`
  `no_change`, `free u64` and `u64`; `usage/marks_inside` `token`,
  `Option(tracked Token)` against `Option(Token)`): a mark is in the key,
  as written, and a head reads no class of a type, so the equation's
  two values are two keys (LUS2001, `Wrong::ValuesApart`). The language:
  `theory.md` (Where marks are written) says a mark that changes nothing
  changes no class, wherever it stands, and lists `free u64`; read
  literally, `syntax.md` (Tuple types, "with the same marks") and
  `theory.md` (The class, "mark for mark") say otherwise; the test is
  right where the language says it once. A mark can leave neither the
  key (an imitation needs it) nor a head (a head reads no class); what
  would settle it is a mark that changes nothing written as none where
  its binder is written, once its type's class is known
  (`Fit::Unchanged`), which makes the binder's form wait on that class:
  a design to make;
- a type written nowhere holds no name: a hole no rule decides and no
  node's question says is read through its class. A tuple whose type
  expected is so names its fields as it writes them, by its own type
  (`forms/tuples.rs`), so `(right = b, left = a)` where the class holds
  `(left: A, right: B)` places by position; `syntax.md` does not say
  which names a type found by unification alone has (`Equal(e, (left =
  a, right = b))`, `equality/decided` line 124). A call by name through
  a lambda's parameter that writes no type reads no names either (not
  seen in a test);
- `equality/casts` (`on_functions`, `on_tuples`, `on_constructors`,
  `on_sorts`) and `arithmetic/lexicographic` (`first_down`,
  `second_down`) are no longer refused for names: the casts end at a
  mismatch (E, the casts), the lexicographic goals at a `_` unification
  leaves open (C, E);
- `usage/class_errors` `k` (`Option(ghost Word)`, LUS2018 marked) is
  LUS2001, two keys by the mark: the mark inside a type is LUS2018 at its
  form first (F);
- two `Equal`s met in one class are taken apart by their parts, where the
  language compares them by their rows (`theory.md`, the row of `Equal`):
  `same: Equal(T = u8, a, b)` given where `Equal(T = Natural,
  natural(width = .Bits8, x = a), natural(width = .Bits8, x = b))` is
  expected, both written whole, is LUS2001 `Mismatch` at `same`. Traced:
  both rows open (`of_numbers` and `of_view` each read their member) and
  conversion takes the pair as one (`equalities` holds, and the `Fits` of
  the two); then unification compares their parts `Same`, `u8` against
  `Natural` and `a` against `natural(a)`, and refuses. So
  `equality/integers` and `arithmetic/view_of_a_type` 29, 30 fail. Since
  the view (fe873575), `equality/integers_errors` 5 and 8 are said at the
  signature where they are marked at `same`: the check of `same` reaches
  conversion while the signature's `integer(a)` still holds its binders
  left out, and conversion hands a pair that mentions a hole to
  unification. An `Equal` is no injective head: its parts meet only where
  its row is as written;
- eta, two values of a type of one value that are no constructor's
  (`a`, `b: Unit`, `eta.lus` lines 41, 42 and 44): two heads of two keys,
  which the language takes as one, so the guard panics. Only the
  variable's type says so, and in a scope it is a decided hole. A
  reference that reads its binder's written type through the decided
  holes tells the variable whole and passes them, but its waits move the
  engine's order: `congruence_with`, `part_of_valid_is_valid` and
  `update` then refuse in that order alone (A). A tuple, a constructor of
  a record with eta, a call of a member of such a type and an argument at
  a binder of one are compared whole already (d86543c0);
- `eta.lus` `of_pattern` (line 36): `.(x, y) = p` then `IsPoint(.(x, y))`
  against `IsPoint(p)` is refused (LUS2001), at the base too;

### C. The elaborator's mechanics: holes that stay open

- `every_natural_below_is_accessible` (`prelude.lus` line 2024) is
  `Malformed`: the `Decide` of the `_` in `self(n1, _)`, inside a lambda,
  infers its goal and the `Infer` of an application refuses `Malformed`.
  Not traced further;
- `plain_of_bits8` to `plain_of_bits64` (`bytes.lus` lines 2226 to 2238,
  `match sign { .Unsigned { function (values, long) { _ } } … }`) are
  `Malformed`: the language's equation refuses two values of the class
  of `FixedInteger(?85, ?86)` as apart (`same_solutions`), two values it
  does not read at one scope. Not traced further;
- the roots of `logical.lus` that end "a binder left out"
  (`left_of_join_is_join_of_lefts`, line 1287, and those beside it) are
  stuck on the binders `K` and `F` left out of the lemma each calls, whose
  arguments' types name them; not cause 11, not traced further;
- a `match` checked on a name, written in a solution on a value that is
  none, whose branch reads the refinement it was checked with, ends
  "unwritten: a `match` whose branch reads a refinement its scrutinee,
  written, leaves to a hypothesis" (`rename.rs`, `MATCH_REFINED`):
  `loops/measure` (not traced). `atomic.lus` 233 to 245 ended so while
  the walk read a told hole through opened; read folded, they write the
  call and reach their deciders (E). Writing it needs a cast along the
  branch's hypothesis, or the scrutinee abstracted, as Lean's matchers and
  Agda's `with` functions do: a function over the scrutinee applied to it,
  whose kind is that of where the solution stands, with the locals whose
  types read the scrutinee generalized with it (`causes.md`, What stops
  `order_of_integer`);
- a proof the opened reading made, in a value the walk writes, still
  ends "a proof the checker is not shown": `prefix_is_retype` (`bytes.lus`
  1893), `arithmetic/in_a_loop` 7, 12, 18, `equality/quotients_errors`
  11, `propositions/classical` 54, 73, 94, 102. Traced in the first two:
  the proof is a `_` of the block itself, told a `decided` term, but the
  value given to the walk was read before it, opened, so the hole's
  mention is gone: a pair's side the checker computed (the `fits` of
  `retype_retype(…, whole, _, _)` in its result type), and a binding's
  definition read in place of its name (`m` in `in_a_loop`). The walk
  writes a told hole as its mention, and a `decided` term it reads folded
  as the term (eccc9014); here it gets neither. What would hold: the
  reader that reads a told hole through keeps what it read where the
  value is to be written, or the walk writes such a proof as a `_` of its
  proposition where it stands, which searches again (no prover does the
  second: Lean, Rocq and Agda keep the proof term, `causes.md`);
- any local function in a body fails to settle (`TooDeep`: a hole's
  solution leads back to itself); it blocks local join points;
- a `ghost Type` function with a `match` ends stuck on two node holes in
  a branch (`prelude.lus` `AllFull`);
- a `match` on a decision (`match k < n {…}`) is `Malformed` with two
  typed operands, and `c = 0 < n; match c {…}` ends at `order_of_natural`;
- a constant written in a branch of a `match` is not closed after it:
  `n: constant Flag = .Yes; match Flag.No { .Yes { mutable n = .No; } .No
  { } }; choose(flag = n, …)` is LUS2030 at `n`, and so with `n` written
  in both branches or the scrutinee a constant local (`constants/writes`
  `decided`, line 29, reached since a `match` on a defined local stands);
- `congruence(f, none)` where `f`'s body is a `match` on its binder and
  the goal is the `match` of a function over a call is LUS2001
  `ValuesApart` at `none`, with the call written inline or bound to a
  local alike: `memory.lus` lines 315, 328, 341 and 354
  (`above_of_exact_division_is_last` and those beside it), reached since
  `above_of` stands. Smallest: `step` taking `fuel`, `top`, `bottom`, a
  `match fuel` whose `.Successor(less)` branch is `match
  natural_total_remainder(top, bottom) { .Zero { .Last(top) }
  .Successor(r) { .More(top, self(less, bottom, …)) } }`, and `exact`
  proving `step(.Successor(less), top, bottom) == Above.Last(top)` from
  `none: natural_total_remainder(top, bottom) == 0` by `congruence`
  (B or C, the head key, not traced);
- a block after a statement (`y = t; { y.b }`) is stuck;
- a lambda given as a default with a binder of no type
  (`function (f: function (a: Natural) -> Natural = function (a) { a })`):
  the binder's type is never told from the type expected, and the block
  ends stuck on it;
- the expected type of a `match` reaches its own type hole only through
  each branch: in `constants/pattern_of_key` `name_of_key`, the pairs
  `u64 ⊒ ?m` that give the literal `0` its type are posted in each branch,
  under its refinement, against a hole made at the `match`'s scope
  (statement 5, node 12), and none outside the branches tells it, where
  `syntax.md` says "the result type is the expected type" (The motive). So
  `Taught` decides it, at its stage, and a literal's default of an earlier
  stage would tell `Natural` first: literal types first of all, which the
  user approved, wait on this (`trials.md`, last section). Solving such a
  pair where its value reads nothing the branch refined is wrong, tried:
  `.Zero = ?p` in `inductive/indices` `replicate`, `?p` the length part of
  the motive's imitation, and the library falls to 609 blocks
  (`forms/patterns.rs`, the motive; not traced further);
- a value a branch's refinement makes true still reaches the class of a
  hole made outside the branch, where it is read without the
  refinement. Smallest case, with `Le` the `match` of
  `NaturalLessOrEqual` and `Cmp` of two constructors `Less(proof: S =
  _)`, `Greater(proof: L = _)`: `two_levels(a, b) -> Cmp(Unit, Le(b, a))
  { match a { .Zero { .Less(proof = Unit.()) } .Successor(a1) { match b
  { .Zero { .Greater } .Successor(b1) { .Less(proof = Unit.()) } } } }
  }`. The `L` of `.Greater` is solved `Unit` where `b := 0` (`fits`'s
  most general solution writes the weak head read under the pair's
  refinement, `widened_at`), and the `L` part of the inner `match`'s
  motive ends holding `Unit`: the trial of what the `.Successor(b1)`
  branch taught reads it against `Le(b, a)` and is refused, then taken
  again until the step bound (A). Two routes are closed (a mention in
  place across refinements, the taught trial's conflict); reading the
  language's equation at the scope a branch taught more in closes a third
  but breaks the head key's guard (`matching/refinement` line 75), so it
  is not the fix. It stops `decide_order_of_natural` at `.Greater {
  .Greater }` (line 940), so `order_of_natural`, and the library's
  `update` (line 2874), which ended LUS2001 before;
- a `match` with a default branch whose branches are propositions, in a
  function of `ghost Type`, is LUS2001 `ValuesApart` at the default
  branch's value: `function (operation: Arithmetic, a: Natural, b:
  Natural) -> ghost Type { match operation { .Difference { Equal(a, b) }
  _ { Equal(b, a) } } }`; with two `Natural` values it passes. It stops
  fixed_integers `Fits` (274), and through it `arithmetic/literals`,
  `arithmetic/midpoint`, `constants/meetings` and `operators/machine`;
- a left-out binder stuck in unification (`loops/carried` `read_after`);
- a written variable read at a loop's end after a write in its body;
- a mismatch with a hole a `match` on an index refines, in the branch
  (`found=.Successor(…)`, `expected=` the hole): `inductive/indices`,
  `inductive/index_problems`, `termination/self_left_out`,
  `loops/may_not_end` line 83, `equality/default_branch`,
  `matching/refinement_errors` line 13; LUS2001 no mark asks for;
- a block that answers and freezes nothing (`levels/lowest.lus` line 23,
  a binder `k: Keep(T)` of a `lowest` sort over a `T: tracked Type` of
  the block), and a `linear` record read by its fields in a branch, stuck
  (`memory/records_branch.lus` line 5): each reached since a literal's
  default no longer fails first;
- `repeats_a_goal` compares a goal with those up its path, and waits on
  any hole they hold: a hole only the goal's own application tells would
  wait for ever. Believed to arise only in chains that never end, not
  shown;
- the families the net shows after the fixes above: `Mismatch`, past the
  step bound, `NewValueInside`. Traced from the net's count, not the
  census's;
- two heads of two keys met in one class where the language accepts,
  `Malformed` before and LUS2001 since the task of places (F), cause not
  read: `arithmetic/lexicographic` `neither`, `arithmetic/view_of_a_type`,
  `levels/structures` `climb`, `matching/refinement` `inside`,
  `matching/written_under_refinement`, `memory/contents` `held` (`x`
  where `Content(u64)` is asked, as `.Initialized(x)`),
  `constants/keys_errors` line 35, `equality/casts_of_one_type` line 40,
  `equality/casts_open` (E, the casts);
- what the programs once refused at no member show, each said at its
  place since 2ba8494f (112 lines of the count):
  - LUS2002 where no mark asks, 43 programs: a block as a value after
    statements (`elaboration/bindings` 46, `checked_only_parts`: the
    type hole of a block read as a subject, `{ y = …; (left = y, …) }`,
    is never told by its result); a
    `function (C) { … }` with a binder of no type, as a field or an
    argument (`elaboration/function_fields` 25, `propositions/irrelevance`
    39); the result of a constructor of an indexed type (`Self(.On)` in
    `tokens/build_indexed` 7, `equality/casts_of_constructors` 5); a part of
    a tuple after `.Reflexivity` (`matching/pattern_after_woken` 8,
    `meetings/recursion_through_unknowns` 23);
  - LUS2002 in the library, 24 programs: the `match` of `contents`,
    `content_at` and `replicate`, and the `.Nil` branch of `AllFull`, each
    a recursive function with `T: Type = _`
    (`core.py run definition=contents`);
  - a binder left out that unification leaves open, 37 programs and 2 by
    the library: among them a function defined by `match` that
    unification does not invert (`elaboration/unify_inverts` 7), a cast's
    `Family` (`equality/casts_between_sorts` 12), a lambda's binders
    (`tokens/open_arguments` 25);
  - a `_` that unification leaves open, 15: a goal decided by cases on an
    array's cells (`memory/array_cases` 8) and the other deciders (E);
  - a block with no value at a type of no one value, 4.

### D. Termination and join points

- local join points (`self_of_a_local_function`, `nodes`, `order`), once
  C's `TooDeep` is fixed;
- measures inferred (`values.md`, How it ends, rule 2), after `Less` as
  a value and applied (E, row 16), `Order` (wave 2) and the machine
  numbers stand: every fuel is `Accessible(Less, n)`, which the core
  cannot write yet. The design the termination session proposes: a
  single recursion is a join point with a fuel binder whose type the
  roles write, each call passing `fuel.below(m', _)` with its proof a
  decided hole; a cycle gets members each the definition with a fuel;
  the measure is chosen among rule 2's candidates as a choice of the
  last stage, and LUS5005 comes once none goes down. A member calling
  one of its cycle that holds what may not end is said apart.

### E. Constructions not written

- `part_top_is_positive` and `part_bottom_is_positive` (`memory.lus`
  lines 288 and 299, LUS3001), reached since cause 11 landed: `0 <
  above_fraction(rest).top` from `inner =
  above_fraction_is_above_one(rest)`, whose two fields say `0 < b` and `b
  < t` of the fields of that call. `proofs.md` (Hypotheses) makes the
  erased fields of a tuple in scope hypotheses; whether the fields are
  read, or the field of a stuck call is not one atom, is not traced. They
  stop `arithmetic/waits_before_cases`, `operators/parts` and
  `tokens/fixed_part` through the library;
- a decider's trial whose proof fails the check keeps its cause, said
  LUS2001 at the proof's part: `equality/decided` `same_index` (line 116,
  congruence over `(i, p)` and `(j, q)` needs `p` cast along `same`),
  `equality/default_branch` lines 89 and 113 (the exclusion's proof fails
  a required check). These were counted under cause 5; they are the
  deciders' proofs;

The census (`unwritten.md` on `origin/research/unwritten-forms`) gives
each row's files and a small case:
- tokens, what is left after 59dd90b6 (which wrote building, LUS4018
  and a fact left to the later ways):
  - opening a `tracked` value whose indices leave one constructor
    (`tokens/candidates_indexed`, `tokens/opening_depth`), and a path's
    other result fields (`tokens/meetings` `head_of_path`): each is a
    `match` or a binding written in front of the statement, its other
    fields brought into scope, which nothing in the core writes from a
    search. Binding by a pattern writes the rest of a block under its
    tree (`forms/patterns.rs`): one mechanism for both needs a design;
  - a fixed argument proved the same by decided equality, and the token
    cast along the proof (`tokens/fixed_arguments` `by_equal`,
    `by_bounds`, `tokens/facts` `proved`); LUS3002 for a content the
    address chose;
  - a token one path leaves and another does not, LUS4023 (`syntax.md`,
    Where paths meet): the count of uses says a token two branches
    disagree on as LUS4001 at the meeting (`usage/count_errors` line 36,
    `usage/path_errors` line 51), since nothing matches the tokens each
    path leaves by their former;
  - one call's ordering (`tokens/order`), and a candidate whose open
    argument cannot be one with the request's (`tokens/open_pattern`
    `one_unifies`, `.Nil` against `.Prepend(item, _)`);
  - a token spent earlier in its own statement (`tokens/search` `twice`
    line 18) or through a field a branch's pattern names
    (`tokens/branch_field`): the search takes it, the block refuses it in
    the trial, and the hole is left open where LUS4018 is marked;
  - a request answered after a built one is left open: in `built =
    function (key: Key, x: u64) -> u64 { take(); drop(); x }`, `take`'s
    `Maybe(.On)` is built `.Has(key)` and `drop`'s request is told
    `take`'s result field, then ends open (`tokens/build_indexed` line
    11). Telling the built value before its check does not change it;
    cause not found;
  - the moves: addresses, parts, cuts, mends, `Frozen`, bytes;
- the deciders, what is left after the task of deciders (each a goal
  that now ends under its procedure's code where a right program is not
  proved, or is counted apart under its name):
  - a value that is no variable a `match` waits on, taken over by a new
    variable (`proofs.md`, Cases; `equality/cases` lines 32, 34, 37):
    written on `wip/deciders-split-value` (b12c6029) and not landed. The
    split takes the value over in the motive (`Unifying::taking_over`)
    and writes the branch equations `Branching` now keeps; it is
    checked, but each branch's closure reads two equations and finds no
    contradiction where `Equal(flip(.Red), .Red)` should compute apart;
    a field of a call (`two(n).first`) has no type there yet;
  - the closure's cases not written, each counted apart by name: a value
    its own part (`decided` lines 49, 54; the language's proof is the
    `match` with no branch on the equation once the value is a
    variable), an argument cast along an equation (`luminus_decide`
    holds `Position::Cast` and `cast_congruence`, the elaboration marks
    no position so; `decided_dependent` lines 11, 14);
  - the closure's gaps that end LUS3002 on right programs: a call stuck
    on a variable read at its weak head where the language compares its
    arguments (`decided` `joins` line 77), a field of a value as a call
    (`call_field` 131, `record_fields` 141), inversion (`inversion`
    lines 6, 7);
  - a default branch's exclusion not read where its scrutinee is no
    variable: the goal reaches the decider as `Not(…)` over a hole
    (`default_branch` lines 18, 29, 53, 63, 100, LUS3001 on right lines);
  - views: `Not(Not(Q))` read as `Q` (`views` lines 6, 7,
    `view_of_a_type` 24), an equation of a word with a literal
    (`built_in` 19), `integer(x)` of an unsigned word (`built_in` 10),
    an equation of two values from the equation of their numbers
    (`view_of_a_type` 23);
  - a call on arguments equal to closed values is the number it
    computes to (`of_the_closure` `lengths`, line 23);
  - a contradiction by a value of a type no constructor of which can be
    built, through a field (`matching/path_ended` `by_hole` line 8);
    cases on a `type` with indices (`propositions/cases` line 25); cases
    on an array's cells (`memory/array_cases` line 8, LUS3002);
    `Not(a != b)` at a word (`operators/not_not_word` line 9, LUS3002);
    `matching/shared` lines 53 and 85, LUS3001, cause not read;
  - a fact of function type over depths, `function (n) -> depth(F(n)) <
    3`, applied at the parts its result matches (`facts_applied.rs` reads
    judgments alone; `judgments/depth` lines 37, 38, LUS3006);
  - `Plain` of a word, a tuple of words, an array of them, `Byte`
    (`judgments/plain` lines 5 to 8, `layout_judgments` 17, 19, 20,
    LUS3005 on right lines): the library's `plain_of_*` instances do not
    stand;
  - a hypothesis that reads a variable a branch refined
    (`arithmetic/hypotheses` `cancels`, line 52, LUS3001); a rule of
    computation with a condition (`computation/conditional` line 25,
    `computation/lists` line 8, LUS3001); a top-level hole of function
    type whose definition is stuck under `constant`, where LUS2029 is
    marked (`propositions/under_parameters` line 13, LUS3001);
  - `NoMask` of a `type`'s fields (`concurrency.md`, Masks, LUS4025,
    `concurrency/masks` line 5, `judgments/no_mask` line 14): a check of
    the declaration in the checker (`positivity.rs`, `constructed`),
    where a type variable mentions no mask, unlike the goal `NoMask(S)`,
    where one fails: the walk needs that reading of a value that waits;
- the arithmetic over parts, reached since `part_fraction` stands:
  `equality/shared_parts_in_constructor` `halves`
  (`part_half(q) + part_half(q) == q` inside a constructor) is LUS3002,
  and its lines 6 and 8 end `stopped: bounded`; `tokens/fixed_part` and
  `operators/parts` end at the rationals' instances (`rationals.lus`
  lines 150, 155), and `tokens/fixed_part` line 29 misses its LUS4019;
  `commutes` of `arithmetic/parts` passes 4 GB (H);
- the decision of a goal by its **one constructor** (`proofs.md`,
  Decided holes), each field a goal, with the equations of its indices
  decided: a record of goals decided field by field. One value is
  written (`one_value.rs`), for a type that is no goal; one of a goal is
  any proof its decider finds. What stops `decide_order_of_natural`, so
  `order_of_natural` and every `<` and `<=` at a `Natural`, is in C. The
  instances of the library that fail at fd1258c4: the orders, additions,
  subtractions, multiplications and divisions of fixed integers, floats,
  parts and rationals; `order_of_natural`, `order_of_integer`;
  `plain_of_*`, `no_mask_of_*`, `splits_of_*`, `view_of_fixed_integer`,
  `objective_of_allocation`, `array_of_plain_is_plain`;
- what reads memory (row 3), after tokens;
- the machine operators (row 8), once the word types stand: in place
  where nothing runs; bound in front of their statement where code runs
  needs a design first;
- the casts the checker writes along an `Equal` in scope
  (`proofs.md`, Equal types): `Vector(T, n)` where `Vector(T, m)` is
  asked with `same: Equal(n, m)` is LUS2001 (`equality/casts_*`,
  `equality/equal_types`, `equality/decided_at_its_type`);
- arguments that meet in one binder whose type is open, where nothing
  runs, meet by the rule of numbers, whichever comes first (`values.md`,
  Propositions over numbers): `operators/nothing_runs` 12, 14, 15
  (`pick(c, n)` of a `u8` and a `Natural`), LUS2001. The first argument
  in the source with a type of its own decides the binder, by the choice
  of the first stage (`forms/mod.rs`, `AsWritten`). The rule solves the
  binder from all its arguments at once, which no rule reads together,
  and only where nothing runs, which a form does not read; the `Equal`
  of two words by their numbers is in B;
- a rule of computation with a condition, read by the decided procedures
  alone: the names give the core only the rules conversion reads;
- a comparison at a type the table gives no decision, where code runs,
  is LUS2001 at the operator where LUS2016 is due (`traits/operators` 14,
  `match a == b` at a `Colour`): reached since the table answers `Absent`
  there, and the form goes on to the fallback of `Order`, which stands only
  where nothing runs (`forms/operators.rs`, `comparison`);
- `decide(P)` (row 4, `operators/decide`, `forms/calls.rs`): not
  written. It reads `P` where a sort is expected and the table's
  decision at its head: an order's `less` or `less_or_equal` or an
  equality's `decide` at the type of the operands, `Not(Q)` the negation
  of `Q`'s, `differ` where the table gives one. Its program rests on
  `order_of_natural` on six of its lines too;
- arrays (7) with `constant` values (9);
- a sort at a level no site writes (11) with what unification cannot
  write back (13);
- a `type` inside a term (12), a constructor read against its type (14),
  a function of an operation (16);
- a some-type (1), the or-pattern in a binding, a mark on `_` (18);
- loops: a jump to an outer loop, a call of a loop that comes back where
  nothing runs, a value a statement drops at an end that takes none;
- the forms no sample met, as the net shows them.
- 29 programs rest on the library's `Access` (`memory.lus` line 861,
  `part: Part = 1`), whose block ends at "a form whose role is not
  played": a form there reads a role no declaration of the run plays for
  the file (`missing_role`, read in `forms/roles.rs` and
  `forms/entries.rs`). Which role and why it is not played is not read
  yet; after the engine lands, as those are its files.

### F. Diagnostics and the tests

- a rule's fault ends the question it is met in: the typing of a body
  stops at the first fault a rule refuses with, so two such faults of two
  statements are one root. The count of uses goes past each
  (`FaultMet`); typing would go past a part whose fault leaves its type
  known, as Lean's `exceptionToSorry` gives the part its expected type,
  and rustc's error type raises nothing new;
- two roots of one mismatch: `usage/kinds` `erased` (line 106) says a
  second LUS2001 at its result type in the whole file, one alone (B, kinds
  in the head key); `usage/class_errors` `k` says LUS2001 at `Word` and at
  its result beside its marked LUS2018 (B, marks in the head key);

- a block that rests on a library block that ended past the step bound
  is not said as resting on it, so its own errors show: `memory/arrays`
  and `memory/filled` report LUS2001 at the signatures of `given` and
  `listed` since `update` ends there in place of LUS2001;
- a code for each fault the language gives one; the faults with none yet
  are listed by the net (`said.rs`, `code_of`). Among them `MarksDiffer`,
  a function whose binder's mark holds its value otherwise than the type
  asked (`equality/marks` `as_ghost` line 11, LUS2001 marked);
- data fields in diagnostics, which marks name (`expected="…"`;
  `call="input()"` of LUS2029 at the call that made a copy,
  `constants/key_per_copy.lus`, said there since the copies say what
  stopped a copy);
- LUS5001 of a mention in a type (`termination/errors` lines 66 to 85,
  `seeing`, `shows`, `alias`, `grows`) and LUS5003 through a record
  nested in itself or a member of a cycle (`loops/may_not_end` lines 92
  and 122) are not reported at all; cause not read;
- LUS2006 at the definition where the mark names the `T = Type;` inside
  it (`levels/cycles` line 7): the level that goes up is a site the
  elaborator told through a hole (`SiteMade::Told`), whose place only
  the hole's description holds, and the checker reads none
  (`World::levels_refused` places a cycle at a site written at a place
  only);
- a value used twice in a branch no value reaches is not refused
  (`matching/unreached` `twice` line 39): the join of two counts takes
  the other branch whole where one diverges (`Counting::join`);
- a `linear` value given to a binder held `free` is not refused
  (`usage/path_errors` `copy` line 65), nor a `ghost` value given where a
  value must exist to a declaration that failed (`usage/ghost_bytes`
  line 5); cause not read;
- a leaf of a row reached on two paths is checked inside the row's join
  point, by questions that stand for no node of the body: its conflict is
  said at the signature's result type (`matching/rows_errors` `learned`,
  69:52, marked at line 71); and a type naming a field one path lacks is
  LUS2001 at the `match` where the language says LUS2056 (`paths`, line
  55);
- what unification leaves open of a binder left out or a `_` is counted
  apart, not LUS2002, while the stages after unification (E: one value,
  one constructor) are not all written: 20 programs that miss a marked
  LUS2002 end so;
- a choice's refusal inside a nested trial is lost: the block ends stuck
  on the hole the outer choice was for, said as that hole left open
  (`traits/instance_errors.lus` `asks`, LUS2001 marked: the inner
  `FromTable` refuses `GoalRepeated`). The engine's part is in A;
- a binder resting on an instance whose type failed, said as unwritten
  where it rests on the library;
- annotations against `language/`: `memory.md`'s "the class of `T`"
  should say `free` or `linear`.
- `equality/quotients` `classes` (line 12) runs to the step bound once
  the quotient's `Same` (`prelude.lus` line 560) stands, which the task
  of deciders made it do; it rested on that block's LUS2001 before
  (H, or C: not traced);
- the data of the errors of the deciders: a judgment's type and the part
  where it fails (`judgments/splits_errors` line 6, `objective_errors`
  line 12), an equation's two sides (`matching/hypotheses` line 39), a
  counterexample's values and hypotheses (`arithmetic/integers` line
  17). The walk of a judgment answers a word, holds and the facts read,
  and keeps no part;
- a negative literal at `Natural` is LUS2001 (`values.md`, Literals),
  and is said LUS2015 since its fit is a decided hole the literal owes
  (`literals/numbers_errors` line 14): the form should refuse it first.

### G. The switch

- the C type of a declared function at each copy a call reaches
  (`externals/copy_prototypes.lus`, LUS6006 at the second): the copies
  walk reads the callee's function type at the call's instance values
  (`copies.rs`, the `External` branch), finds its C type as `Crossed`
  does, refuses LUS6010 and LUS6013 at the call, and tells each C type
  with the call as a set fact the try reads whole, for the names; a
  symbol of an external of another module is read off
  `Names::external_symbols` by the address of its block;
- `main` has one of three types (LUS6005, `elaboration/main_wrong.lus`
  line 4), read off the roles `Effects`, `Event`, `Exited`, `List` and
  `Result`; with LUS2041 for a call of `main` or its name as a value in
  code that runs (lines 5 and 7), the program's other marks;
- the blocks of the `type`s nothing binds (`Elaborated::shapes`), once
  the core writes a `type` inside a term (E, row 12);
- an instance binder that grows around a cycle (LUS6004,
  `termination/instances.rs`, `grows`) is said at its member, with no
  term to place it at: `constants/key_cycle.lus` line 18 is a local
  function's call inside `local`, whose start is line 16. It rests on an
  instance whose type failed first (`<` at `u64`, E);
- the CLI runs the new pipeline, blocks as the unit of its pool;
- `luminus_names` stops depending on `luminus_kernel`, and the old
  elaborator's table of operation roles goes;
- the rules of computation in force are read from the old kernel's
  table (`Rules::lemmas_on`, through `Names::rules_on`, c9a874b4): the
  table of rules moves out of `luminus_kernel` before it goes;
- the six calls across the checker's features the structure test lists;
- `luminus_kernel` and `luminus_elaborator` deleted, `check.sh` whole on
  the new pipeline alone.

### H. Cost, after the switch

- `equality/default_branch` `indexed`, eleven lines over a `match` with
  default branches, took 93,045 steps and 11.6×10⁹ instructions; with a
  type's one value asked in each frame its proofs by cases open it
  passes the bound of 131,072;
- the explanation runs a refused block again in its one order. Since
  trials open where a choice first writes, one block's explanation
  reaches the bound (`same_children_give_same_subtree`, A), and an
  explaining step costs about twice a running one (78,000 against 39,000
  instructions); over the library, 520 blocks of 1,160 are explained. A
  cause kept in the first run does not remove the explaining run: which
  conflict the run meets first follows the order, and the error is the
  least root of what only the explaining run meets (`trials.md`,
  section 4);
- the library's check takes 244×10⁹ instructions, its engine's runs
  200×10⁹ in 3.48M steps; the costliest blocks are
  `same_children_give_same_subtree` (22.7×10⁹, A) and
  `read_cells_make_valid_array` (20.4×10⁹ in 32,746 steps, explained
  after 11,063);
- the checker's conversion over parts passes 4 GB: `commutes = function
  (p: Part, q: Part) -> p + q == q + p { _ }` alone does, so
  `arithmetic/parts` is counted `past the cap` and a run of
  `arithmetic/` dies with every program in it. A sample of the stack is
  all conversion (`Comparing::branches_same`, `number_values.rs`'s
  computing) under `part_sum`, `part_fraction` and `above_of`, whose
  recursion is under a `match` on a stuck value: comparing the branches
  of two such matches opens the recursive call again, its arguments
  different on each side (E, the arithmetic over parts, which should read
  the laws, not compute). Reached since `addition_of_part` stands;
- the census reads the whole block at each step where no task can go
  on, about one in twenty on `Order` (63 tasks, 25 groups and 725
  equations each); kept up to date it would read the groups a step
  changed, which needs a hook at every write it reads and a check
  against the whole census;
- `waits_on` builds a class's members anew at each class it reads
  (`Store::class_members`), which the head key makes larger: still so in
  the census (`task_steady`) and for a group stuck (`waited`); a task's
  wait files a read of a class under its root in one find (8e36317f);
- `literals/lists.lus` computes `length([0; 100000])` in the checker's
  conversion, one successor peeled a step (`successors_peeled`):
  35×10⁹ instructions and 0.75 GB, so its eight drawn orders in one
  process pass 4 GB;
- the language's rules run in a step (`take_up`): 27% of the library;
- `matching/refined_call` (11 lines, two `_` under a `match a == b`)
  takes 96,710 steps and 55.6×10⁹ instructions, 0.46 GB, to end at two
  LUS3001; its explanation starts at step 48,352. Its eight drawn orders
  in one process took 510×10⁹ and 3.55 GB. It ended at a proof before
  eccc9014;
- the checker's conversion in `equality/deep_rows.lus`: 4,715 steps of
  2.9×10^7 instructions each (`Comparing::plain_*`);

- refusing a stuck group while explaining walks what each task kept
  (`refuse_stuck`, `ended`, `cleared`, `find_kept`), so a stuck block
  with more tasks waiting in it costs more than in proportion: while a
  node waited on the type expected of it before reading its own type,
  `cells_read_from_their_window` took 46×10⁹ instructions where it took
  3.8×10⁹, with 450 more runs and 15% more steps, all in that walk (a
  sample of the run). Reading the node's own type first removed the waits;
  the walk is as it was;
- a question that needs no wait as a call in its asker: about 11% of
  instructions; needs `Engine.v`'s `step_task` first;
- values interned as they are made.

### I. Tools

- a member's write-through that meets a hole whose value leads back to
  it says `Malformed` with no place and no hole (`block.rs`,
  `written_settled`): cause 11 was read off the trace's `froze it` lines,
  where a fault that named the hole would have said it;
- the trace (`LUMINUS_TRACE`, `tests/CLAUDE.md`, A trace of a run) writes
  a question or an action by `Debug`, so what it holds in the world is a
  handle (`Handle<Asked>`, `Decide(Handle<Request>)`): a writer of the
  language's own for each kind, as `Solution::write` is for values, would
  write the goal a choice decides; a value the checker describes in a
  fault names an imported member by its block's way (`i?.0`) and no name;
  a variable bound outside a term is `#i`, where the hole's scope has the
  names; the checker's runs that admit a block are labelled `-`;
- sessions count the whole net several times in a task (the deciders
  four times), to see whether the library fell: every run already says
  how many of the library's blocks stand, and `core.py run
  library=failing` says which fail and why, from the kept record, as a
  count keeps them and `compare` shows where they moved;
- a filter of the net is a prefix of names, so `traits/` also takes
  `zz_traits/`;
- `core.py run library=fresh` with no filter runs every program after
  the library, in one process: under `LUMINUS_MEASURE` it passed 4 GB.
  And a run takes only its last `definition=`;
- a push that carries a `.v` change builds the proofs in the hook, heavy
  beside other sessions.
- a program near its limit is counted `past the cap` or `past its
  limit` by the machine's load (`computation/numbers`,
  `literals/contradiction`, `literals/float_keyed_precision` moved so
  between f842e02b and 2ba8494f, with no change of theirs).

## The waves after the first

Each wave is confirmed at the end of the one before by the count: a task
moves up or down with how much its backlog holds. The expected waves:

**Wave 4, the engine's trials, holes that stay open, deciders.**
0. A: the engine's trials and barriers, as one structure: a total order
   of actions across kinds; the barrier freezes what waits before it
   chooses; a trial kept only where nothing in it waits, so no rule reads
   a hole frozen by hand (the defaults, `FromTable`); a trial given up
   leaves its cause, while explaining, where a stuck group can rest on
   it (`asks`); a conflict that cannot be made without its place; the
   head key's guard run to rest. Model and Rust together.
1. C: what unification leaves open, a binder left out (27) and a `_`
   (18): a function defined by `match` inverted, a goal decided by
   cases; then the smallest case of each other: local functions
   (`TooDeep`), `AllFull`, a `match` on a decision, a block after a
   statement.
2. E: `decide` (4) with the goal not decided (17): 18 programs, and the
   29 that miss a marked LUS3001.
3. E: what is left of tokens and a type's one value (21 with no
   candidate), then what reads memory (row 3), where 0 does not take
   its place.

**Then: numbers and the engine.**
1. E: arrays (7), `constant` values (9) and the machine operators (8).
2. E: the casts along an `Equal` and a word read by its view.
3. A: the engine's order and the proofs left open.

**Then: the rows left and names.**
1. E: a sort at a level no site writes (11) with what unification cannot
   write back (13); a `type` inside a term (12), a constructor read
   against its type (14), a function of an operation (16).
2. E: a some-type (1), the or-pattern, a mark on `_` (18), the loops
   left, a rule of another module, the forms no sample met.
3. B: two marks one where they hold a value alike; D: the local join
   points.

**Wave 5, the switch.**
1. G: the library within the cap, and what the core does not state yet.
2. G: the CLI on the new pipeline with blocks as the unit of its pool,
   `luminus_names` without the kernel, the six calls across features.
3. G, after 1 and 2: the old crates deleted and `check.sh` whole.

**After the switch:** H, I, the review, and the round closed.

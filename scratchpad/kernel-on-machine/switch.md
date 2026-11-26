# What is left before the switch

The switch: the compiler runs the new elaborator, checker and engine
alone, and `luminus_kernel` and `luminus_elaborator` are deleted. The new
compiler is done where it accepts the programs `language/` says are right
and refuses the others with the error it says (`RUST.md`, What a change is
checked against). This note is the inventory the plan is made from; the
plan follows once the first count of the net `core` is in.

## What is measured, and how

- **The net `core`** (205f4103) runs the new pipeline alone and holds it
  against the tests' marks. Its count per folder is the measure of what
  is left. Not in yet.
- **The census** (`unwritten.md` on `origin/research/unwritten-forms`)
  sampled 1,404 test definitions and part of the library against today's
  elaborator, before most fixes below. Its families are a guide, not the
  measure: it counts agreement with today's compiler, and a definition
  under its first wall only.

## Causes fixed

The engine (with `Engine.v`, the search and the proofs):
- a value read at a barrier stays what that read saw (d2c0a693);
- a decided hole's head is read by its decision, and a second part hole
  does not compile (a638f538);
- a name orders its action and values by content, so an explaining run
  cannot read the first run's order (e026d950, d035ec4c);
- a read of what a barrier froze reads the freeze, whenever it comes
  (df3b994f, e524edda), with two checks: an explaining verdict matches
  its run, and a barrier's decision on its reversed list leaves a state
  alike.

The checker and the elaborator:
- a head rebuilt over holes is that head (08ff4f06); a mention that opens
  is read as its call (700226c8); a term that mentions a hole in place is
  that hole, so no cycle escapes the store (a9d80ad6);
- a wait is a `Blocked` the reading built (5e7d4d83); a postponed side
  waits on any of its holes (057b96e1);
- the core proposes its block and asks the rules, LUS2051 included
  (d4095d14, 9bb041fc, 2d3cfcc4);
- the forms are isolated and the structure test holds them (55ec8743);
  the new elaborator names nothing of the old (51d517ea);
- the try reads what members tell of actions once each body is told
  (96abc70c); a name a binding gives a new value stands for itself
  (41f46c79); unification reads through told holes (78824a78).

Cost: debug checks paid by the steps since the last (21cb3f75); a pause
copies nothing and a read of content is a call (8d31f1c0, e37e067f).

## Causes found, not yet landed

- **Heads hold data the engine's law forbids** (`Malformed`, about 85% of
  it in the census). The head key is built in the model, search, proofs,
  engine and checker on `fix/heads-hold-structure`; it does not land
  until the checker's key covers a function type's kind and a tuple
  type's binders (the guard panics on them) and four falls are read
  against `language/`.
- **A choice taken before the reads a barrier would let go** (an early
  default). Needs its barrier order in `Engine.v` and the search first.
  Small in the census.
- **Two runs of one `Decide` read a hole's settled value at one barrier**
  (`concurrency/orders` `released`): the engine does not order two runs
  of one action, and its order check trips.
- **`tokens/meetings` `read_back`** ends by the order (Usage in the
  engine's order, the step bound in seeds 1 to 3), at the base too.

## Families not yet traced

From the census, before the fixes above: `Mismatch` (~305), refused at
no member (~258, many of them stuck holes), `FedBack` (~230, partly
fixed), past the step bound (~50), `NewValueInside` (~25). The
machine-number comparison (`0 < n`, `FixedInteger(?sign, ?width)`
against a type former) is one of them, and stands in front of nearly
every measure example in `tests/loops/`.

## Constructions not written

The census's rows, with what is done:
- done: a tuple pattern (2); a row reached on two paths and its
  hypothesis (15, the or-pattern in a binding left); variables carried
  out of a nested form (10, a jump to an outer loop and a call of a loop
  that comes back left); a token left out (6, in part);
- left: a some-type (1), what reads memory (3, waits on tokens), `decide`
  (4), how a join point goes down (5), arrays (7), machine operators (8),
  `constant` values (9), a sort at a level no site writes (11), a `type`
  inside a term (12), what unification cannot write back (13), a
  constructor read against its expected type (14), a function of an
  operation (16), a goal not decided (17), a mark on `_` (18);
- tokens left: one call's ordering, a path's other result fields,
  building, opening and moving a token, a token spent earlier in its own
  statement;
- found since: a type's one value (stage 2), which `loaded` waits on;
- 42 forms no sampled definition met (`unwritten.md`, at its end).

## What the switch itself needs

- the new pipeline runs alone, with its own exports of what a program
  imports; the net `core` is its first form;
- every refusal a diagnostic with its code and place, from the language's
  list of codes;
- the CLI runs the new pipeline, blocks as the unit of the pool;
- `luminus_names` stops depending on `luminus_kernel`; the old
  elaborator's table of operation roles goes with it;
- the six calls across the checker's features the structure test lists;
- `luminus_kernel` and `luminus_elaborator` deleted, and with them the
  4 GB of `rounding.lus` in today's elaborator.

## Proofs left open

Stated and checked by the search, not proved: `closed_at_barrier`,
`rises_at_barrier`, the case of `alike_steps_alike` for reads of a
freeze; removed to be re-proved: `rises_head_of_holds`
(`scratchpad/proof/README.md`).

## Cost left

- a question that needs no wait as a call in its asker: about 11% of
  instructions; needs `Engine.v`'s `step_task` changed first;
- an explanation kept in the first run: 31 to 45% of steps, re-running
  refused blocks;
- values interned as they are made: large work;
- the float programs' 4 GB: a number shown to the engine as one plus
  the number less one (`costs.md`); the head key may move it.

## Tests and the language

- annotations that disagree with `language/`: the net `core` lists them;
- where the new compiler says another code or place than a test marks:
  `not_above`, `flag_plain`, `sort`, `wide`, and LUS2034 at the branch
  where the tests mark the `match`.

## Tools

- the sample scripts live in `/tmp` of each session; one runner in the
  repository would stop each session writing its own;
- a push that carries a `.v` change builds the proofs in the hook, which
  is heavy beside other sessions.

## The first count of the net `core`

15 of 389 test programs pass (21997b33 and before). Of the 374 that fail,
226 rest on a library definition the core did not accept, and 148 fail on
their own statements. Of the library's 1,216 blocks, 193 stand when the
core reads its own blocks. Seen in the run: `Malformed` 311, an operator
whose trait is not played 69, refused at no member 60, `Recursion` 59
(every recursive definition: the core has no search of the lists that go
down), bounded 13, about 40 forms with no rule yet. A small case for the
library: `Local = type { public One, public Two }; g = Local.One;` is
`Malformed` at `g`, and `k: Local = Local.One;` stands.

Missing from what the core states of its own blocks: the table of
instances, `type`s nothing binds, the C symbols of externals, the lists
of termination and join points. Faults with no code yet, and marks that
name data fields, fail the net though the verdict may be right.

## The plan

The library first: 226 of the failures rest on it, and every program
reads it. Then each program's own statements, then the switch. Three
sessions at a time, each given one closed task with its check stated at
the start, and each landing on `explore/engine-rust`. A session reports
what it finds outside its task and does not act on it; the next session
of that area takes it, or it is fixed at once if it blocks others. A
session that ends takes on only the continuation of its own task; any
other task goes to a new session, with its own brief.

Every task is checked the same way: the net `core` per folder before and
after, the library's blocks that stand before and after, every moved
verdict read against `language/`, the engine's two order checks on, and
the limits of this note's Checks (`RUST.md`).

**Wave 1, the library under the core.**
1. *Heads* (running): land the head key, with a function type's kind and
   a tuple type's binders under it. Then, in the same session, the
   library's remaining `Malformed`, from `g = Local.One`.
2. *Termination*: the core's search of the lists a recursion goes down
   (`Recursion`, LUS5001 and LUS5005), and how a join point goes down
   (row 5): one search.
3. *Instances and operators*: the table of instances in what the core
   states, an operator whose trait is not played, the machine operators
   (row 8), and the comparison of two machine numbers (`0 < n`,
   `FixedInteger(?sign, ?width)`).

Found by wave 1, for the library, in no task yet: a `ghost Type`
function with a `match` ends stuck on two node holes in a branch
(`prelude.lus` `AllFull`, refused at no member); a rule of computation
of another module is not applied (`modules/rules`); a lambda given as
a binder's default inside a signature leaves its node holes undecided,
and `Order` reaches the step bound (the trait blocks: a session of
their own). Any local function in a body fails to settle (`TooDeep`, a
hole's solution leads back to itself): next, a session of its own. For
termination (its session's continuation): measures are not inferred (`values.md`, How it ends,
rule 2); where a definition holds what may not end is still handed in
from today's elaborator.

**Wave 2, each program's own statements**, as sessions of wave 1 end:
4. *Diagnostics*: a code for each fault the language gives one, data
   fields in diagnostics, places the marks name, and the annotations the
   net found that disagree with `language/`. Found since: stuck holes
   said at no member, where they have a node (LUS2002, `faults.rs`
   `refusal_of`); a binder resting on an instance whose type failed,
   said as unwritten where it rests on the library; the two tests that
   write `Array(Token(.Zero), 2)`, which `theory.md` makes LUS2019, to
   take a tuple of tokens, and `memory.md`'s "the class of `T`" to say
   `free` or `linear`.
5. *Tokens and memory*: what is left of tokens, a type's one value
   (stage 2), then row 3.
6. *The engine's order*: two runs of one `Decide` at one barrier
   (`released`), `read_back`, the early default with its barrier order in
   `Engine.v`; the search's well-formedness broken where a hole is read
   settled beside a choice whose trial takes the block's tasks
   (`one_action_open_in_two_trials.program`); the engine comparing two
   actions within one kind only, where the model's order is total; then
   the proofs left open.
7. *Names beside the type*: `syntax.md` compares types up to the names
   of their fields, and the root `CLAUDE.md` keeps a name beside the
   structure. The head key keeps binder names for now, so types that
   differ only in names are still refused (`pairs`, `first_down`,
   `on_functions`), as before it; a given default is still a part of a
   head.
8. *The rows left*, grouped by the files they own: `decide` (4) with the
   goal not decided (17); arrays (7) with `constant` values (9); a sort
   at a level no site writes (11) with what unification cannot write
   back (13); a `type` inside a term (12) with a constructor read against
   its type (14) and a function of an operation (16); a some-type (1),
   the or-pattern, a mark on `_` (18) and the loops left. Then the forms
   no sample met, as the net shows them.

**Wave 3, the switch.** The CLI runs the new pipeline with blocks as the
unit of its pool; `luminus_names` stops depending on `luminus_kernel`;
the six calls across the checker's features; `luminus_kernel` and
`luminus_elaborator` deleted; `check.sh` whole on the new pipeline alone.

**Memory, before the switch.** The net `core` over the whole suite
passes 4 GB in one process, and `literals/computed.lus` alone does:
the library under the core holds about 1.5 GB on one thread, and a
number whose operation's role is not known is computed in unary. The
switch needs the library checked within the cap.

A `match` on a decision (`match k < n {…}`) is `Malformed` with two
typed operands, and `c = 0 < n; match c {…}` is `Hypothesis`: for
the rows left, on the `match` side.

**After the switch**, the cost left (a question as a call, the
explanation in the first run, interning) and the review.

Done means: the net `core` passes every test program, or each that fails
has its test fixed by the language; every library block stands; and
`check.sh` passes with the old crates gone.

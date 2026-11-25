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

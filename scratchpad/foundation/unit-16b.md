# Unit 16b: requests by any head, and open arguments

What a request is searched by, whatever its head, and how its open
arguments choose and are found. Branch `unit/16b-baeeie`.

## What stands on `main` that this builds on

- The search, `luminus_elaborator/src/tokens/` (unit 16): a request read
  (`request.rs`, `read`, `Asked`), the candidates by head and by the root
  of their address (`unify.rs`, `Hypotheses`: `tokens_here`, `tokens_at`,
  `facts_here`; `addresses.rs`, `Root`, `key`), a fixed argument compared
  by conversion then decided equality (`same_argument`, `answering`), the
  requests of a call planned before any move (`mod.rs`, `search_call`),
  facts (`facts.rs`).
- The binders a call gives last and their placeholders (kernel
  `rules/typing.rs`: `Check::given_last`, `fill`, `stands_for_last`).
- The unifier of the elaborator (`unify.rs`): an unknown standing alone in
  its scope solved by Miller's pattern rule, the rest waiting on the
  unknown and woken when it is solved.

## Rows and what each needs

| Program | Today | The cause, and what changes |
|---|---|---|
| `token_head_not_former.lus`, `by_variable` (`inner: P`) | LUS9004 | `read` takes only `Shape::Rigid`, and the scope keeps tokens only by a declared former (`unify.rs`, `head_of`). The head becomes what the type reduces to (below). |
| same, `by_field` (`A.Owned(1)`) | LUS9004 | Same. |
| same, `built` (`P = (a: …, b: …)`) | to see once the two above pass | A request whose type reduces to a tuple type is built (`buildable`). |
| `token_of_a_key_former.lus` (`A.Owned(instance, at, 1)`, with address and part) | LUS9004 | The head as above; the roles (address, part, content) read off the type of the head, `A.Owned`, as off a former's declaration. |
| `token_typed_by_binder.lus` (`inside: P`, `P` fixed by `handle`) | LUS9004 | The head as above: `P` is an unknown the unifier solves to `Pair(at)`, a tuple type, so the request is built. |
| `token_open_type.lus` | accepted | Passes on `main` (unit 16). Goes into `tests/tokens/`. |
| `open_request.lus` | accepted | Same. |
| `open_request_update.lus` (`update` with `own` left out) | LUS2002 | A defect of the kernel: `fill` asks again the type of a binder given in its turn (`framed`) once the binders given last are given, and refuses where that comparison meets an unknown (`algebra`), where every other rule keeps it (`Run::comparison_stuck`, as `part_at` does). Kept. |
| `token_open_inside_argument.lus`, `type_in_type` | LUS9003 (`Malformed`) | A defect of the kernel: `given_last` gives last `P: tracked Type` of a function that runs, a key the call computes, and `fill` refuses a computed binder given last. `given_last` gives last no binder its call computes; `P` is then an unknown, which the token found fixes. |
| `one_answers_no_mend.lus` | LUS2001 | The address gathers every piece at it and joins them, then splits the part asked. Where the part is fixed and exactly one piece holds it, that piece answers alone (`tokens.md`, The search: exactly one candidate answers, or pieces that together cover). The join of an `Allocation` by `join_part`, the move of `Access`, is unit 26's (moves by the former's `Fractional`); this row no longer reaches it. |

The programs stand in `tests/tokens/`. Those that read `Allocator`,
`join_allocation`, `Algebra`, `Own` and `update` get them in `tests/std`
as `library/` writes them.

## The mechanisms

**The head of a request** (`request.rs`, `read`; `unify.rs`). The head is
what the type reduces to at its weak head (`tokens.md`, The search):

- a declared former or the former of a `type`, as today: the member;
- a variable, `P`, or a spine of projections and calls that does not
  reduce, `A.Owned(…)`, `A.State(instance)`: the arguments are those of
  the last call, and the head is the value under it, `A.Owned`;
- an unknown: the request waits, as it does today;
- a `match` or a statement that waits: no head, and no candidate answers.

The scope keeps tokens by a key of their head (`Head`): the member of a
former, or the root of a spine (a local or a member with no body) with the
projections down to the last call. Two heads of one key are one where
they convert, which `answering` asks of a neutral head (a spine with a
call inside it, `F(x).Owned`, shares the key of `F(y).Owned`). The roles
of the arguments are read off the type of the head: a former's declared
type, or the type of the value `A.Owned` (`Check::type_of_waiting`), a
function type whose binders say which is the address, the part, the
content. So `A.Owned(instance, at, 1)` is chosen by its address as an
`Allocation` is. `addresses::Root::Former` takes a `Head` in place of a
member.

Research: Lean 4 keeps instances and simp lemmas in a discrimination
tree whose keys are the head symbol, with `.fvar` for a local and
`.proj` for a projection, and a stuck term read as `.other`; candidates
of a key are then checked by `isDefEq`. Iris Proof Mode frames a
hypothesis `P` for a variable `P` by unification, any head. VeriFast
matches a predicate instance by its predicate, which may be a predicate
constructor applied to arguments or a predicate value (`p(…)` with `p` a
variable). The key here is Lean's, with conversion where Lean asks
`isDefEq`. Cost: reading a head is O(the spine); a lookup O(1); a
candidate of a neutral head one conversion of two heads more.

**Open arguments as one pattern** (`request.rs`, `matching`). An argument
a request leaves open, wholly or in part, is a pattern: a placeholder of a
binder its call gives last, or an unknown standing alone, is a variable of
the pattern; a constructor, a former, a tuple and a literal are matched
argument by argument; a part that holds nothing open is compared by
conversion; a variable met again is compared by conversion with what it
matched first. A candidate answers when each fixed argument is proved the
same (`same_argument`, unchanged) and each open argument matches, in
order. Matching says yes, no (two constructors, two formers, two
literals, or conversion that fails between closed values), or in doubt:
a part outside the pattern (an unknown applied to arguments, a call that
does not reduce with an open argument) or conversion that waits. A
candidate in doubt counts among those that answer, so a second one makes
LUS4020, and one alone is taken: every other candidate is refused by a
conflict, so it is the only answer there can be, and its equation waits
for the unknown as any comparison does. The answer is written as today:
the token at its binder, where the unifier solves the unknowns, so the
matching only chooses, and the one implementation of unification fixes
the values. Facts answer by the same matching (`facts_answering`), in
place of their attempt given up.

Research, and what each accepts and costs per candidate:

- Miller's patterns (Miller 1991): an unknown applied to distinct bound
  variables; decidable, with one most general unifier. The open
  arguments here are unknowns applied to nothing (contextual, Abel and
  Pientka 2011) and placeholders met against a candidate with no unknown
  of its own, so it is first-order matching modulo conversion: one walk
  of the request, O(its size), and the answer is unique.
- Agda postpones an equation outside the fragment and wakes it when a
  meta is solved; Lean 4 and Rocq add first-order approximation, `?f a
  =?= g b` to `?f := g, a =?= b`, which may pick a solution that is not
  the most general: a guess, which `tokens.md` refuses. The search takes
  Agda's postponement and not the approximation: an equation in doubt
  waits, and a candidate in doubt is counted, never chosen over another.
- VeriFast matches a pattern `?x` in a predicate assertion by binding it
  to the chunk's argument, and compares the other arguments by the
  solver; the first chunk that matches is taken. This is the matching
  here, with LUS4020 in place of the first.
- Steel's frame inference (Fromherz et al., ICFP 2021) unifies uvars in
  the resources syntactically, takes the atoms with one candidate first,
  delays atoms that hold uvars, and never backtracks; an equation is left
  to the solver. `search_call` already plans so (unit 16); the matching
  is what lets an atom with a uvar inside an argument count its
  candidates.
- Diaframe (Mulder, Krebbers and Geuvers, PLDI 2022) instantiates
  existentials by Coq's unification through its hints, and may try the
  next hypothesis on failure: a search, which this one is not.

Cost per candidate: O(the size of the open arguments) for the match,
plus the comparisons of the fixed arguments as before.

**A key binder is not given last** (kernel `Check::given_last`). A binder
the call computes (a key, written or chosen at compile time, of a call
that is compiled) is answered in its turn: an unknown, which the token
found fixes through the binder given last that reads it. The rule that
decides which binder is computed is one function the two read
(`argument_begins` and `given_last`).

**A binder given in its turn asked again keeps what waits** (kernel
`fill`): its comparison under what is given last is kept where it meets an
unknown, as `part_at` keeps one.

**One piece answers** (`address.rs`, `by_address`). Where the request
fixes its part and exactly one piece at the address holds it, that piece
answers, and nothing is joined.

## Shared with the units after

`tokens/`: `Head` (the key of a head, `unify.rs`), `Asked` with the head
value of a neutral head, and `matching`, which 26, 33, 34, 35 and 47 call
through `answering`. `architecture.md` and the elaborator's `CLAUDE.md`
get their lines when they land.

## Order

1. The two kernel fixes, with `open_request_update` and
   `token_open_inside_argument` in `tests/tokens/`. Lands alone.
2. One piece answers, with `one_answers_no_mend`. Lands alone.
3. The head, with the three programs of a head that is no former.
4. The matching, with a program where two candidates differ only inside
   an open argument (`Holds(.Nil)` and `Holds(.Prepend(x, r))` asked as
   `Holds(.Prepend(item, rest))`), one answers; and one in doubt.

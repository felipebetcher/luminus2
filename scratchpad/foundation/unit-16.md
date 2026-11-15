# Unit 16: the search for tokens

The core of the search: what a request takes and which candidate answers
it. Branch `unit/16-9iwosp`.

## What stands on `main` that this builds on

- The search, `luminus_elaborator/src/tokens/` (was `tokens.rs`, split by
  subject with no line changed): the call (`mod.rs`), the request and its
  candidates (`request.rs`), the address (`address.rs`), the mend
  (`mend.rs`), `Frozen` (`frozen.rs`), the moves (`moves.rs`), the errors
  (`report.rs`).
- The candidates by head and by root: `unify.rs`, `Hypotheses`
  (`tokens_here`, `tokens_at`, `facts_here`).
- The driver of deciders, `deciders::quietly` and `hole_quietly`, which a
  comparison asks (unit 18; unit 24's `cases.rs` joins that driver).
- A cast along proofs, `casts::cast_where_equal`.
- What the path spent: `Check::spent` and its kin, now
  `luminus_kernel/src/writer/search.rs` (moved from `rules/count.rs`).

## Rows and what each needs

| Row | Program | Today | The cause, and what changes |
|---|---|---|---|
| a5.6 | `search_equal.lus` | LUS4018 | Done: one comparison (below). `tests/tokens/fixed_arguments.lus`. |
| a5.7 | `content_equal.lus` | LUS2001 | Done: proved and cast, else LUS3002. Same file. |
| a5.4 | `facts_open.lus` | passed by backtracking | Done: facts by the search. `tests/tokens/facts.lus`. |
| a5.5 | `facts_two.lus` | accepted | Done: LUS4020. Same file. `tests/concurrency/sequential_region.lus` named the `In` it leaned on. |
| a5.8 | `order_unique.lus` | LUS4020 | Done: propagation. `tests/tokens/order.lus`. |
| a5.9 | `part_inequality.lus` | LUS4019 | Done: `part_rest`. `tests/tokens/fixed_part.lus`. |
| a5.10 | `record_and_field.lus` | LUS4001 | Done: shares planned before any move, and the pieces mended at an address joined with those there. `tests/tokens/record_and_field.lus`. |
| a4.29 | `mend_named.lus` | accepted | Not a defect under the text: at part 1 the second mend takes any token of the field, and two `Answer(3)` convert (`theory.md`, Tokens). `tests/memory/mend_named.lus` says so, and shows the mend takes the token the shell names where another of its type, not of one value, is in scope. LUS4019 below part 1 cannot be reached until a former other than `Access` has `Fractional` (unit 26). |
| s3 | `made4.lus`, `bump_plain.lus` | LUS4018, LUS2002 | Not a defect of the search: `function () -> ()` is erased (`syntax.md`, A function with no value), so its locals are held at `ghost` and are no candidates. LUS4018 now names a binder of the former held at `ghost`. `tests/tokens/given_back.lus`. |
| unit 4 | | | Done: `opened_alone` walks the fields at any depth (`reaches`). `tests/tokens/opening_depth.lus`. |
| unit 37 | | | Done: `spent` sees a use of `b.one` as a use of the field `one` a branch bound out of `b` (kernel `Count::fields_out_of`). `tests/tokens/branch_field.lus`. |
| s1 | | | Done: the search support of `rules/count.rs` is `writer/search.rs`. |

## The mechanisms

**One comparison of a fixed argument** (`request.rs`, `same_argument`).
Every argument a request fixes, of any type, is compared with the
candidate's by conversion, then by decided equality at the type the
former's binder gives it (`Asked::types`). Two closed values that
compute to a form are told apart by conversion alone, so a
contradiction of the scope never makes `1/2` and `1` one. The address
asks also whether the two are apart (LUS4008 where neither); any other
argument is the same or not. Where some candidate converts, those
answer: one only proved the same, as by a contradiction, names no other.
A candidate proved the same is cast in front to the arguments asked
(`address.rs`, `cast_in_front`), its value walked as the value of the
name it is bound to (`Check::given_to_name`). `casts.rs` decides the
proof of a cast once, inside `apart`, and writes it back where the cast
reads it, which is erased: on `main` the `Equal` it asked was mentioned
where the statement stood, and a cast along a decided proof in a
function that runs was LUS4002. Unit 27 has the same fix; one lands.

**A scope that contradicts.** Where no token answers and the hypotheses
in scope prove `Empty`, the request is a hole the contradiction decides
(`Found::Refuted`), as a block of such a branch has a value of every type
(`syntax.md`, A branch that contradicts). The rewrites of the test of
meetings nest matches on one value and so make such branches.

Research: VeriFast compares arguments by pointer equality, then an SMT
query (`assertions.ml`, `definitely_equal`); Silicon by literal equality,
then the solver (`ChunkSupporter.findChunk`). Both are this comparison.
Cost: O(candidates × fixed arguments) comparisons, a decided goal only
where conversion does not answer. For a former with an address only the
candidates the address chose compare the rest.

**Facts by the search** (`facts.rs`). A binder left out whose type is a
fact (a declared `external` former of class `ghost` that takes a value,
`Check::is_fact`, whose head no decider answers, so not `Objective`) is
given last as a token is (`Check::given_last` takes the driver's
`searched`), and answered where the call ends by the facts of its head in
scope, compared as above; open arguments are fixed when the binders given
last are asked again. One that answers is taken, or one of several that
convert; several that do not are LUS4020. A `_` of a fact no call gives
last is answered the same at the end of its statement. `syntax.md`, A
proposition left out, says a fact is the search's.

**The requests of one call, planned before any move** (`mod.rs`,
`search_call`). Three steps, where today each request is found with its
moves in binder order:

1. Locate each request with no move: the tokens at its address, one above
   it with the steps down, a shell below it, a `Frozen`; or, with no
   address, the candidates that answer.
2. Propagate: a request one candidate answers is taken, and a token taken
   whole leaves the candidates of the others; this repeats until no
   request is left that one answers; the rest are answered in binder
   order (LUS4020 where several, LUS4018 where none). This is Steel's
   frame inference: atoms with one unifiable candidate first, the others
   delayed, no backtracking, no progress an error (Fromherz et al., ICFP
   2021, 4; `Steel.Effect.Common.fsti`). VeriFast and Iris take the first
   match; the text refuses a guess, so the order of the scope never
   matters.
3. The shares of one token: the requests whose source is one token (at
   its address or below it) take, first, each fixed part; then the open
   ones a half of what is left each in binder order, the last the rest;
   then each share is cut down to its request's address. So a request at
   a field and one at its record take a half each. VeriFast's auto-open of
   a struct to its fields carries the struct's fraction to every field
   and splits the request's fraction off after (`assertions.ml`,
   `get_auto_open_generic_points_to_chunk_rule`, `match_coef`); this is
   the same order, split then cut.

Cost: step 1 is the comparisons above; step 2 is O(requests² ) over the
candidate sets, which are small; step 3 one move per share.

**A fixed part `q` of a held `p`** (`moves.rs`, `part_taken`). Where `q`
does not convert with `p`: decided `q < p` gives the rest
`part_rest(p, q, below)`, and `split_part(p = q, q = part_rest(...))`
takes the access as it is, since `q + part_rest(p, q, _)` reads as `p`
in conversion; decided `q == p` casts the access and leaves nothing;
otherwise LUS4019. `part_rest` is a function of `memory.lus` with a body
over tops and bottoms, stated `Known::Operation { Difference }` of `Part`
with a third binder, `below: q < p`, as a signed quotient takes one
(`reading.rs`, `stated_fraction_function`). The kernel reads it as
`p - q`. This replaces the three cases of `rest_of`. VeriFast leaves the
SMT term `g - t` (`mk_real_sub`), Silicon `PermMinus`, Diaframe a new atom
at `q2 - q1` with `q1 < q2` a side condition: each names the rest as a
term guarded by `q < p`; `part_rest` is that term, and the text keeps
"a `Part` has no `-`": no operator, and no rest without its proof.

## Shapes others call

- `tokens::request::{read, Asked { head, arguments, roles, types }}`,
  `same_argument(check, node, of, theirs, asked, apart) -> Same`,
  `answering(check, node, asked, live) -> Vec<Fit>`: 16b reads a head
  after reduction and unifies open arguments through these.
- `casts::Proof { Value, Decided(goal, at) }` in `cast_over`.
- The plan of a call's requests (locate, propagate, shares): 16b, 26
  (moves through `Fractional` replace `split_part` in step 3), 33 and 34
  (a step of an array is one more kind of source below an address).
- `Check::is_fact` in the kernel; `part_rest` in `memory.lus`.

## Library and text

- `memory.lus` (and `tests/std/memory.lus` until 51a lands): `part_rest`,
  a function with a body, no `external`.
- `tokens.md`, What a request takes: the rest is `part_rest(p, q)`.
- `syntax.md`, A proposition left out: a fact is the search's.
- The audit programs move to `tests/tokens/` and `tests/memory/`.

## Order of landing

1. The search support to `writer/search.rs` (asked).
2. The folder `tokens/`, one comparison, the decided cast (a5.6, a5.7).
3. Facts (a5.4, a5.5).
4. The plan of a call (a5.8, a5.10).
5. `part_rest` (a5.9).
6. The mend and s3 programs, the note of LUS4018, units 4 and 37.

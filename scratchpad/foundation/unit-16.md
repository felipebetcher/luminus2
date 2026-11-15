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
| a5.6 | `search_equal.lus` | LUS4018 | A fixed argument other than the address was compared by conversion alone. Done on the branch: one comparison (below). |
| a5.7 | `content_equal.lus` | LUS2001 | The content was compared by conversion. Done on the branch: proved and cast, else LUS3002. |
| a5.4 | `facts_open.lus` | passes, by the wrong mechanism | A fact is answered as a proposition (`unify.rs`, `hypothesis` and `propositions_with_unknowns`), innermost first with backtracking. It becomes a request of the search. |
| a5.5 | `facts_two.lus` | accepted | Same cause: the innermost is taken. Through the search, two that answer and do not convert are LUS4020. |
| a5.8 | `order_unique.lus` | LUS4020 | Requests are answered in binder order. Propagation (below). |
| a5.9 | `part_inequality.lus` | LUS4019 | `rest_of` knows a `part_sum`, a half and two closed parts. `q <= p` decided, the rest `part_rest(p, q)` (below). |
| a5.10 | `record_and_field.lus` | LUS4001 | Each request is found with its moves, so the record's request takes the whole access and the field's cuts it again. The shares of one token are planned before any move (below). |
| a4.29 | `mend_named.lus` | accepted | Not a defect under the text: at part 1 the second mend takes any token of the field, and two `Answer(3)` convert (`theory.md`, Tokens). The program changes to say so; a second program shows the mend takes the named token where another of its type, not of one value, is in scope. LUS4019 below part 1 cannot be reached until a former other than `Access` has `Fractional` (unit 26). |
| s3 | `made4.lus`, `bump_plain.lus` | LUS4018, LUS2002 | Not a defect of the search: `function () -> ()` is erased (`syntax.md`, A function with no value), so its locals are held at `ghost` and are no candidates. LUS4018 gains a note naming a token of the former held at `ghost`. The program of a call that takes no token, in a function that runs, passes and goes to `tests/tokens`. |
| unit 4 | | | `opened_alone` reads one level of fields. One walk down the fields finds the path to a token at any depth, then opens each level on it. |
| unit 37 | | | `spent` misses a use through `b.one` as a use of the field the branch's pattern names. A program that searches after such a use, and the fix in `writer/search.rs`. |
| s1 | | | Done on the branch: the search support of `rules/count.rs` is `writer/search.rs`. |

## The mechanisms

**One comparison of a fixed argument** (`request.rs`, `same_argument`).
Every argument a request fixes, of any type, is compared with the
candidate's by conversion, then by decided equality at the type the
former's binder gives it (`Asked::types`). The address asks also whether
the two are apart (LUS4008 where neither); any other argument is the
same or not. A candidate proved the same is cast to the arguments asked:
the proof is decided again where the cast reads it, which is erased
(`casts::Proof::Decided`), so what deciding writes stands where the
proof does. This fixed a defect on `main`: `decided_equation` wrote the
`Equal` it asks at the position of the statement, a runtime one, and a
cast along a decided proof in a function that runs was LUS4002.

Research: VeriFast compares arguments by pointer equality, then an SMT
query (`assertions.ml`, `definitely_equal`); Silicon by literal equality,
then the solver (`ChunkSupporter.findChunk`). Both are this comparison.
Cost: O(candidates × fixed arguments) comparisons, a decided goal only
where conversion does not answer. For a former with an address only the
candidates the address chose compare the rest.

**Facts by the search.** A binder left out whose type is a fact (a
declared `external` former of sort `ghost Type`; `Check::is_fact`, beside
`found_in_scope`) is a request of the search at the end of its
statement, after the tokens: its candidates are the facts of its head in
scope (`facts_here`), compared as above, each open argument unified under
an attempt given up. One answers, or all that answer convert with each
other: it is taken (a fact is copied). Several that do not: LUS4020. None:
the stage leaves it open, as today. The hypothesis stage and
`propositions_with_unknowns` no longer take a fact. `syntax.md`, A
proposition left out, says a fact is the search's (`tokens.md`, Facts),
since decision 1.4 makes `tokens.md` its owner and the two texts read
two ways today.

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

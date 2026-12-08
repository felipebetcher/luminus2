# Where the cost of `examples/tagged.lus` goes

Row K.1 of `scratchpad/plan.md`. Counted on `box-node-815f9e98ec73ba53`,
8 December, with `perf stat -e instructions:u` on the test binary alone
and `perf record --call-graph dwarf`, and probes that print a line at
each event, not landed. Base `611022288`, then `cd082a7c8` after the
rebase.

## What was measured

| | Base | `94396fdea` |
|---|---|---|
| `tagged.lus` alone (`tunings=none examples/tagged`) | 332.2 G | 189.3 G |
| The quick run, the binary alone | 1,147.2 G | 936.3 G |
| The smallest program, below | 113.5 G | 76.4 G |

The library costs about 27 G of each run of one program: the smallest
program without its last two statements costs 29.0 G.

## What repeats

**1. A decided term read again where it is written back.** A quote
(`luminus_rules_typing`, `quote.rs`, `of_neutral`, `HeadShape::Decided`)
that writes a `decided` term read its goal again (`decided_reads`): the
goal closed, read as arithmetic and the certificate checked. In
`tagged.lus`:

- 106,701 reads, of 77 distinct terms (67 distinct structures);
- one term read 81,754 times, in 29,618 environments;
- 106,645 of them of the block in work (instance `root`), 56 of
  another block.

A decided term of the block in work was made in that block by its rule
(`Decided::taken`, `decided.rs`), which read it there, and its goal is
closed: written back into the same block it reads nothing new. The
read stays for a term of another block, where the block that writes it
must state what its reading reads. Landed: `94396fdea`, 7 lines in, 2
out.

Who asks. A quote writes a local by its value where a term is closed
over its locals (`quote_closed`, `defines`; `Quote::defined`,
`by_value`), and the values of `tagged`, `seen` and `back` hold the
decided proofs `with_address` was given. So every closed goal the
search writes (`Writing::closed_goal`, from
`checker_theories::decided::arithmetic`) and every proof it solves
(`Writing::solve_proof`, from the closure's `rounds::solved_hole` and
`driver::written`) writes those proofs again. The questions come from
the search for tokens by address (`checker_tokens::search::address`,
`by_address`, `same_argument`, `contradicts`): an access compares its
address with that of each token of its former in scope, each a decided
goal. In the profile: 42% of the samples under `Quote::value`, 35% under
`decided_reads` from a quote.

**2. A closed decided term typed again by the finished walk.** After
the fix, 67% of the samples are the rule of `decided` typing its goal
(`finished/walk.rs`, `infer_decided`, then the goal's function type
binder by binder). The memo of types (`walk_inferred`, `type_kept`)
holds the type of a closed term in an erased position, but keeps one
only from a walk that logged nothing (`LoggedSoFar`: events, lambdas
begun, captures). In `tagged.lus`:

- the rule of `decided` ran 1,834 times, on 415 distinct goal terms;
  one goal term ran 972 times;
- of the walks of a decided term, 32,355 found the type kept, 1,834 did
  not;
- of those 1,834, 1,289 were refused the memo because a lambda was
  begun inside the goal (`lambdas` grew), 24 because an event was
  logged, and none for a capture.

The goal holds lambdas because locals with a function in their value
are written there by value. A lambda begun inside a closed term and
closed before the walk ends, having captured nothing, leaves only its
record in `lambdas`, which the walk around it never names again.
`fde874d3e` put `lambdas` in the comparison on purpose: a hole solved
inside a lambda later logs its capture then. Tried, not landed: keep
the type of a closed term whose walk grew only `lambdas`.

| | `94396fdea` | Kept where only `lambdas` grew |
|---|---|---|
| `tagged.lus` | 189.3 G | 56.6 G (probes printing) |
| The rule of `decided` in `tagged.lus` | 1,834 runs | 577 runs |
| The smallest program | 76.4 G | 36.0 G |
| The quick run | 936.3 G | 780.8 G (probes printing); 897 programs, 0 failed |
| `library/stream.lus` | 189.7 G | 189.7 G |
| `constants/key_copy_of_a_library_call.lus` | 126.8 G | 126.7 G |

**3. The arithmetic asked again.** After the fix, `tagged.lus` asks
1,638 problems of arithmetic (`held.rs`, `ask`), 823 distinct by their
matrix; the decided reading of a closed goal (`decided.rs`, the loop of
`from_hypotheses`) 491 times, 236 distinct; and 506 closed goals write
a local by its value 9,483 times, of 130 distinct locals, one 2,370
times. Each is a factor of 2 to 70 by shape, but the search is a small
part of the profile: not the next move.

## The statement it comes from

Cut down from `tagged.lus`, each counted after the fix:

| Program | Instructions | Decided terms re-read before the fix | Refused the memo for a lambda |
|---|---|---|---|
| through `with_address(at, a = tagged_number)` | 26.7 G | 343 | 24 |
| and `seen`, `tag`, `set` | 27.0 G | 507 | 25 |
| and `plain_number`, the move back, `is_at` | 50.1 G | 22,372 | 189 |
| and `value = back.dereference` | 149.1 G | 82,548 | 991 |

The access through `back` makes most of it: the search for its token
compares `back` with each address in scope, and every goal of that
writes `back`, `tagged` and `seen` by value. Reading the number back
(`seen`) is needed: written as `tagged_number - 1`, the program costs
32.6 G.

The smallest program that shows it, 113.5 G on base, 76.4 G after
`94396fdea`:

```
memory = std.memory;

main = function () {
    cell: u64 = 42;
    at = cell.pointer;
    number = memory.address(at);
    untagged: natural_total_remainder(number, 2) == 0 = _;
    tagged_number = number + 1;
    (to = tagged) = memory.with_address(at, a = tagged_number);
    seen = memory.address(at = tagged);
    plain_number = seen - 1;
    (to = back) = memory.with_address(at = tagged, a = plain_number);
    is_at = memory.moving_back_to_own_number_restores_address(at, tagged_number, plain_number, _, _, _, _, _);
    value = back.dereference;
};
```

## The structure that is right

A closed proof term is one object, checked once where it is made, and
mentioned after that. The block holds only what its rules checked, so
what is written back into the same block is not checked again; and a
term equal by its shape is typed once.

- Lean's kernel keeps the type of each closed expression it checked,
  keyed by the expression (`src/kernel/type_checker.cpp`,
  `infer_type_core`, `m_infer_type`; read). The finished walk keeps
  the same memo (Rocq's `kernel/hConstr.ml`, cited in `walk.rs`; not
  read here); what defeats it here is the condition it is kept under.
- Lean's elaborator makes a closed proof an auxiliary theorem, added
  once and mentioned by name, kept by its type so the same lemma is
  not made twice (`src/Lean/Meta/Tactic/AuxLemma.lean`, `mkAuxLemma`;
  read). Here a decided term is copied into every term that writes a
  local by its value: a goal mentions it where it could name it.

## The rows that follow

| Row | Size | Ends at |
|---|---|---|
| K.2: a closed term whose walk began lambdas and captured nothing keeps its type. In `luminus_rules_use_count`, a walk says whether it logged what a reader reads: an event, a capture, or a lambda still open to a later walk (`Later`, a hole inside it that waits); a lambda closed by the walk's end with no capture is not one. With a program in `tests/judgments/` beside `hole_in_a_lambda`, of a hole solved late inside a lambda of a closed term met twice | 30 to 60 lines, and the program | `tagged.lus` from 189.3 G to about 57 G; the quick run from 936.3 G to about 780 G; the whole run and the closing run say what they say now |
| K.3: a decided term of the block is one object. The quote writes a decided closure of the block in work as the term its rule made, not its goal quoted again; where a closed term cannot stand at another depth of the builder (a variable is written by its level), the block holds each closed goal once, as a member mentioned by name, as Lean's `mkAuxLemma` does | A design first, then 100 to 250 lines in `quote.rs` and `luminus_terms` | the runs of the rule of `decided` in `tagged.lus` equal its distinct goals (1,834 runs, 415 terms, now), and the quick run measured |
| K.4: `library/stream.lus` and `constants/key_copy_of_a_library_call.lus` read to what repeats | A reading, with a probe of the conditions asked by shape | a document as this one, with counts asked and distinct |

## The other two programs

Not the same cause. `library/stream.lus` costs 189.7 G alone and
`constants/key_copy_of_a_library_call.lus` 126.8 G, the same before and
after `94396fdea` and with the lambda experiment. Their decided terms
are few: 5,830 and 3,373 re-reads at quotes, 1,151 and 1,152 runs of the
rule of `decided`, 26 of each refused the memo for a lambda. In their
profiles decided arithmetic is 66% and 62% of the samples, and inside it
the rules with a condition (`checker_theories`, `conditional.rs`,
`instances`, `applied`) 54% and 56%: each condition is asked as a part
of the goal (`Goal::part_asked`, `driver::part`), a search of its own
with case splits (`cases::split`, 43% and 37%). Whether the same
condition is asked again under each branch is K.4.

## What the measuring met

- The shared target directory (`compiler/target` is a link to
  `~/.cache/luminus2-target`) is built by other sessions: a binary
  measured there may not be the one just built. Measure in a target
  directory of your own (`CARGO_TARGET_DIR`).
- The hook `post-checkout` dates each file at its last commit, so a
  file put back by `git checkout` is older than the build and cargo
  does not rebuild it. `touch` the file after.
- `perf stat` on `cargo test` counts the build too: measure the test
  binary.
- On base, `memory/an_address_moved_back_to_its_own_number.lus` with no
  shortcut ran past the bound of 200 s of the whole run (1,872 G and
  still running); after `94396fdea` the whole run passes, and that piece
  takes 139 s.

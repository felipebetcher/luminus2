# An answer that follows the order the work was done in

## 1. Bottom line

Closed by a design that holds, in three parts, one per kind of defect. The 17 fixes are three kinds: a read made before the work it rests on (11), a press answered as at another boundary (3), and an ordered output whose order was the order of work (3). For the first kind the structure is the one the text already states, a read of an unknown that waits and is monotone, made loud where it is not by one new tuning, `Order::WaitingEntriesLast`, which uses the one freedom the text leaves in the walk. For the second kind, `press` becomes the end of a statement run over a set of unknowns: one driver and one call, not a second recipe. The third kind needs no new mechanism: the count and the path index already refuse these defects at run time, and the order of the log is fixed by the source, so there is nothing a tuning could permute.

## 2. The question

History counts 17 fixes in the class `order` (`scratchpad/structure/history.md`, rows at lines 546-721). The class names no rule that would have refused them. Round one proposed a `Boundary` that presses only the requests waiting for it. `language/tokens.md:186-189` refutes it: a request that waits for the end of its statement is pressed where paths meet "as that end answers it". So two things were open: what the 17 have in common, and whether a structure or a test can catch the next one.

## 3. What the code does today (read)

- **The waking net.** `Tuning::woken` (`luminus_work/src/run.rs:512-526`) varies the order in which woken steps are taken up. `Replayed` (`run.rs:498-507`) varies when the count is replayed. The runner compares each tuning's full diagnostics with the plain check (`luminus_cli/tests/runner/mod.rs:628`). No tuning varies the order of the walk.
- **The one driver.** `stages` (`luminus_checker_tokens/src/stages.rs:101-180`) offers each unknown of an `Over` each stage of `STAGES` (`:1089`). The loop is stage-major: every unknown takes a stage before any takes the next. A stage that waits is kept on the unknown it waits on (`Waits::Stages`).
- **The end of a statement.** `settled_statement` (`luminus_checker/src/ends.rs:256-283`) runs `stages(Over::unsettled, Ending::Statement)`. `stages_and_woken` (`:300-311`) then repeats until nothing wakes.
- **Press is a second recipe.** `press` (`stages.rs:931-937`) does not call that driver over its set. It orders the unknowns by hand (`after_their_types`, `:941`), asks comparisons at last, puts first the requests left to a default (`requests_left_to`), then calls `defaults_for` (`:1001-1010`). `defaults_for` runs the whole stage list for one unknown at a time (`Over::one`). That makes it unknown-major, the opposite of the end of a statement. Its `Boundary` argument is ignored.
- **The bracket of a statement.** `Unsettled` (must-use, not `Clone`) and `Settled<T>` (`ends.rs:113-200`) already make "the scrutinee is a statement of its own" a type. They came in with `4309497cf` and `befd8479c`.
- **Giving an entry last.** `InAttempt<GivenLast>` (`luminus_typing/src/call.rs:1113-1125`) puts last a written entry that waits for its type, but only where a later entry reads the binder its type is. The same mechanism gives binders left out last.

## 4. What others do

- **Lean 4, `Elab/SyntheticMVars.lean`** (read). `synthesizeSyntheticMVarsStep` (`:601-623`) resumes the pending problems in creation order, and the comment says "It would not be incorrect to use `filterM`": the step is meant to be order-free. `synthesizeSyntheticMVars` (`:639-668`) is a ladder. It loops the order-free step while that makes progress. Only when nothing moves does it take one lossy step: no postponing, then default instances, then tactics. After each lossy step it goes back to the order-free loop. Defaults are given **one at a time** (`synthesizeSomeUsingDefaultPrio`, `:216-231`), in creation order. The comment admits the order matters (`toString 0`). Taken: lossy steps are layered, and the free loop runs again after each. Left: one default per round. Our text gives every default of a statement at its end, and a later default of a statement whose others are given would change verdicts.
- **rustc** (read). `type_inference_fallback` (`rustc_hir_typeck/src/fallback.rs:25-45`) runs selection to a fixed point, then gives every fallback at once, then selects again. `ObligationForest::process_obligations` (`rustc_data_structures/src/obligation_forest/mod.rs:431-455`) is the fixed point. A read that needs a type now, `structurally_resolve_type` (`fn_ctxt/_impl.rs:1605-1627`), does not wait: it says E0282. Rust accepts that its answers follow the walk order there. Taken: a read that must answer now refuses and gives no default (our `ForTheBlock` and LUS2002). Left: waiting nowhere else.
- **GHC, OutsideIn(X)** (Vytiniotis, Peyton Jones, Schrijvers, Sulzmann, JFP 2011; downloaded, read §5.5 and §7.4). The authors intend the simplifier's rewriting to be confluent but give no proof (p. 63: "we discuss several design decisions motivated by keeping the algorithm independent of the order"). Two of those decisions matter here. First, a given never takes evidence from a wanted, because that "can easily make the algorithm sensitive to the order in which the rewrite rules fire". Second, where two irreversible choices could both apply (a local given against a top-level instance), they reject the program "in favor of simplicity and determinism" (p. 65). Touchability fixes the outside-in order: an outer variable is never unified from inside an implication. Taken: where the order would choose, refuse. Taken also: information flows one way, which our text already has ("not by what a `match` branch taught", `syntax.md:570-571`).
- **CHR confluence** (Abdennadher, Frühwirth, Meuss, *Constraints* 4(2), 1999: only the abstract, which is behind a paywall. Christiansen and Kirkeby, arXiv 1805.10438: read §1-2). Newman's lemma: a terminating system is confluent if every critical pair is joinable. Under an invariant, only the reachable states need be (observable confluence, Duck et al., which I only recall). Taken: steps that only add (solving an unknown once, a wait taken up) commute. The critical pairs are the steps that do not only add: a default, a press, a close, an error said because something is still open. Those must be layered, or their pairs proved joinable.
- **Agda, `TypeChecking/Constraints.hs`** (read `:120-280`). Woken constraints are solved in the order they were appended, one at a time. The comment "solveSizeConstraints attacks size constrs too early" records a known order-sensitivity of its own, and it was fixed by moving the step later. Taken: Agda does not test order either. It moves a step when a sensitivity shows up.

## 5. The design

**The three kinds.**

| Kind | Fixes | What went wrong |
|---|---|---|
| A. read before the work it rests on | `005ad2a72`, `b669fbba9`, `a5fae532d`, `18fe70873`, `436770761`, `1e4de4959` (2nd defect), `b040044db`, `2a90e07c9`, `7fbaf7e1c`, `bd871d228`, `41fde6750` | A partial state was read as an answer: a press where the text has the request wait, a sentinel `Beside::Found` read as "code", an entry walked before the entry that fixes its type, one round where a fixed point was due. Or the walk did something in an order the text forbids (`bd871`: the result before the entries; `41fde`: unfolded only at the top-level end). |
| B. pressed at one boundary, answered as at another | `364cd50be`, `1e4de4959` (1st defect), `4309497cf`, `befd8479c` | `press` did not do what the end it stands for does; the scrutinee's end ran only on one path, or inside the meeting's paths. |
| C. an output ordered by the work | `cb028415d`, `f128cd92f`, `b94fb364b` | An event was logged before its subject, or after its branch ended; a telescope was listed in first-write order. |

(`1e4de4959` holds two defects, so the kinds sum to 18.)

**What the text fixes and what it leaves free.** Fixed: entries *run* in the order written (`syntax.md:371`). A call meets its result before its entries (`proofs.md:491`). The requests at one token are answered in the order written (`tokens.md:191-192`). Equations owed to the last step are taken in source order (`syntax.md:574`). Each unknown takes its stages in their order, with the default last (`syntax.md:463-466`). What a statement decides for its block is read at its end (`syntax.md:583-593`). The log follows the source. Free: the order in which wakes are taken up (`Woken`), when the count is replayed (`Replayed`), and, because "what reads an unknown not fixed yet waits for it, and is read once it is fixed, as where it stands" (`syntax.md:581-582`), **the order in which entries that run nothing are checked**. The text does not order the unknowns inside one stage. I probed this below and saw no dependence.

**Kind A: the structure is confluence by monotone reads; the alarm is a tuning.** Solving an unknown, waking a step and taking it up only add. They commute, and `Woken` already tests that. Every defect of kind A is a read of a state that is not final which yields something other than "waits": a default, a sentinel, a `false`. Rule 1 of `conventions.md` (opaque `Value`) and the `BOUNDARIES` list already guard the two places where a read may refuse to wait. This design adds no type for that. It adds the tuning that varies the one walk order the text leaves free:

```rust
// luminus_work/src/run.rs, beside `woken` and `replayed`
pub struct Tuning { /* … */ pub order: Order }

/// The order the checker walks what the text leaves unordered: the
/// written entries of a call in which nothing runs. No answer depends on it
/// (`language/syntax.md`, Unification: what reads an unknown is read once
/// it is fixed, as where it stands).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Order {
    /// Each in its turn, given last only where a later entry fixes its type.
    #[default]
    Written,
    /// Every written entry that waits for its type and whose type holds a
    /// binder left out is given last.
    WaitingEntriesLast,
}
```

The rule decides. The tuning only drops one condition in `InAttempt<GivenLast>`, a rule of `luminus_typing`, which already reads `limits().tuning` (`verdict.rs:129`, `forms.rs:1938`). The runner adds one row to `tunings` (`runner/mod.rs:789`), and the destructuring there refuses to compile until it does. Where a checker step reads a partial state, the two orders give different reports, and the run says "the report differs where entries that wait are given last".

**Kind B: one implementation of the end.** The text says a pressed request is answered "as that end answers it". So `press` is the end of a statement over a set. It runs the same stage-major driver, with the same `Ending::Taken` a wake taken after the end uses, and the same "one that answers nothing stays open":

```rust
pub fn press(check: &mut Tokens<'_>, _: Boundary, unknowns: &[Unknown]) -> Stopping<()> {
    // What the press is over: the unknowns, those their types hold, and the
    // requests left to their defaults. A set: the driver orders it.
    let over = Over::listed(crate::waiting::pressed_over(check, unknowns)?);
    asked_for(check, over.listed())?;          // tokens.md: unified as a last step
    at_an_end(check, |check| {
        stages(check, &over, Ending::Taken)?;  // the one driver, stage-major
        drain(check)
    })
}
```

`after_their_types` keeps only its closure (a set, with no order). The order it built by hand is what `Waits::Stages` gives: a stage that reads an unknown of its type waits on it, and is taken up once that unknown takes its own stage. `requests_left_to` stops putting its requests first. Their `Token` stage comes before every `Default` because the driver is stage-major. `defaults_for` goes. The end of a statement and a press then differ only in their `Over` and their `Ending`. Those are the two things `Ending` says may differ (`stages.rs:1099-1101`).

**Kind C: nothing new, and why.** The order of the log is the order of the source (`Replayed`, `run.rs:494-497`), so no tuning may permute it. The count already refuses all three defects at run time (LUS4001, LUS4018 named in their messages), and that is how they were found. The structure that makes them unwritable is already in the code for two of them: `call_written_under` and `field_written_under` take the `Subject` announced (`cb028415d`), and `b94fb364b` sorts the telescope by binding depth, a key derived from the structure. For `f128cd92f`, a branch handle that is consumed when the branch ends would make a late log fail to compile. That is the linear "keeper" that `history.md` (lines 252-259) already says Rust cannot enforce. I leave it there.

## 6. Before and after

1. `press`, `stages.rs:931-937`. Before: by hand, `after_their_types` → `asked_for` → `requests_left_to` put first → `defaults_for`, which is a loop of `stages(Over::one(u), Ending::Taken)`. After: as shown in §5, one `stages` over the set. About 60 lines go (`defaults_for`, the order of `after_their_types`, and the ordering half of `requests_left_to`).
2. `InAttempt<GivenLast>`, `luminus_typing/src/call.rs:1116-1124`. Before: `if (position + 1..types.len()).any(|later| … reads[later].contains(&head))`. After: `if self.limits().tuning.order == Order::WaitingEntriesLast || (position + 1..).any(…)`, and the head test widened to "the type holds a binder left out" under the tuning. One branch on a `Copy` field, read once per call that has a binder left out.
3. `runner/mod.rs:789-890`: the destructuring gains `order: _`, and the list gains `(tuned(Tuning { order: Order::WaitingEntriesLast, ..default }), "where entries that wait for their type are given last")`.

## 7. What the compiler refuses after that it accepts today

- **Press.** The intended verdict change is none: the text already says "as that end answers it". A program could differ only where a press at a meeting gave one unknown's default before another's token stage. That is the case `364cd50be` patched with an ordering, and the stage-major driver covers it by construction. I know of no program in the suite where the two orders differ. The suite settles it (§10). If any program differs, the new verdict is the text's, and it is kept apart as a fix.
- **The tuning** changes no verdict of the plain check.
- **What the tuning would have made loud**, by my reading of the diffs and their test programs: `2a90e07c9` for certain (the tuning forces exactly the condition the fix added); `7fbaf7e1c` likely (its `room` reads `after`, a binder left out); `bd871d228` possibly. The press redesign would have prevented `364cd50be` and the first defect of `1e4de4959`. `4309497cf` and `befd8479c` are the `Settled` bracket, which is already in the code. The other eight of kind A have no order the text leaves free; their alarm is a program for the rule, as each fix added.

## 8. Cost

- **Press.** `n` calls of `stages(Over::one)` become one call over `n`. That is the same stages offered, minus the per-call setup, plus one `Vec` for the `Over` that `defaults_for` built `n` times. Press is not a hot loop: by `grep`, eleven call sites reach `press` or `pressed`, all at a boundary. `Over::listed` is new, a constructor beside `Over::one`. The cost stays "the stages of each unknown, each once" (`stages.rs:98`).
- **The tuning.** In the plain check: one load and one compare per call that leaves a binder out, inside a function that already walks the telescope. No allocation, no `dyn`. In the tests: the commit run checks every program again under each tuning. Today that is 6, and 7 for programs about computing (`runner/mod.rs:836-888`). One more is about +1/7 of the tuning part of a run. I counted that from the list and did not time it.

## 9. The moves in order

1. `press` over one `Over` with `stages(.., Ending::Taken)`. Remove `defaults_for` and the ordering halves of `after_their_types` and `requests_left_to`. Run `tokens/`, `matching/`, `meetings/`, and `examples/halves.lus`. Whole by itself.
2. `Order` in `Tuning`, read in `InAttempt<GivenLast>`, and one row in `tunings`. Run `elaboration/`, `tokens/` with the tunings. Whole by itself. Any difference it finds is a defect of kind A, fixed at its cause as a separate commit.
3. Document what the text fixes and what it leaves free at the top of `stages.rs`, beside `Woken`, so the next freedom found gets its tuning.

## 10. What stays open, and the experiments

- **Does the press change move a verdict?** Make move 1 on a branch, then run `cargo test -p luminus_cli --test programs` once. If nothing differs, the claim holds. If a program differs, read it against `tokens.md:186-194`: where the new verdict is the text's, it is a fix; where it is not, the stage-major order is wrong for a press, and the design falls back to keeping the order by hand. Half a day.
- **Is `WaitingEntriesLast` too noisy on refused programs?** It may move which of two errors is said first, a difference in the report that is no defect. Run the tuning once over the suite. If differences appear only in programs with marks, compare those by the set of (code, line) for that tuning. If accepted programs differ, each is a defect of kind A. Half a day.
- **The order of unknowns inside one stage.** The text names none. I probed two mirror programs (`/tmp/luminus-design/close-order/probe/a.lus` and `b.lus`): two defaults tied by an equation between an invertible and a non-invertible function, outer and inner swapped. The built compiler refuses both, symmetrically (LUS2001 at line 9 in each). So I saw no dependence, and I propose no tuning for it. A tuning that reverses `begin..end` in `stages` would settle it across the suite in the same half day.

## 11. Claims

1. The text leaves free the order of checking entries in which nothing runs: `language/syntax.md:581-582` ("is read once it is fixed, as where it stands"), against `:371` ("Entries run in the order written").
2. A pressed request is answered as its statement's end answers it: `language/tokens.md:186-189`.
3. The end of a statement runs one stage-major driver: `luminus_checker/src/ends.rs:256-261`, `luminus_checker_tokens/src/stages.rs:101-119`.
4. `press` runs a second recipe, unknown-major, and ignores its `Boundary`: `stages.rs:931-937` and `:1001-1010`.
5. Two of the 17 were `press` drifting from the end of a statement: `git show 1e4de4959 364cd50be -- compiler/crates/luminus_checker_tokens/src/stages.rs`.
6. Tunings already find order defects: `41fde6750` says "the two tunings of the replay disagreed"; `Woken` is at `luminus_work/src/run.rs:512-526`.
7. The runner compares a tuning's whole report: `luminus_cli/tests/runner/mod.rs:628`.
8. Entries are given last only where a later entry reads their type: `luminus_typing/src/call.rs:1113-1125`. The rules read the tuning: `luminus_typing/src/verdict.rs:129`.
9. Lean layers its lossy steps and admits that the order of defaults matters: `reference/repos/lean4/src/Lean/Elab/SyntheticMVars.lean:611-612`, `:639-668`, `:229-231`.
10. OutsideIn(X) rejects where the order would choose, and keeps information flowing from givens to wanteds: `/tmp/luminus-design/close-order/papers/o.txt:3173-3176`, `:3595-3599`, `:3682-3689`.

What I read: the 17 diffs (code parts in full for 13; message, stat and changed lines for the rest), the files cited, the Lean, rustc and Agda sources named, and the OutsideIn paper. I recall but did not read the CHR paper of 1999 (behind a paywall: I tried the author's page and found only its abstract) and Duck et al. on observable confluence. Counted and not timed: the tuning cost.

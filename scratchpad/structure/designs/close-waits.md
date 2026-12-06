# The waits: where a wait is kept, by type

## 1. Bottom line

This is closed as a design. The steps are the unit that keeps a wait, at two grains, and a type marks the line between them. A step that asks first is kept where it stopped, as today, and nothing is done twice. A statement's part that meets a wait no step asked for is taken back whole and kept as `Step::Check` on that unknown. This is Lean's catch at `elabTerm`, done once per statement part and not at every node. `Stopping` stays below that line and `Ending` (no wait) holds at and above it, so a wait cannot reach a statement's door: a `?` there does not compile. That refuses 8 of the 26 fixes. The 6 "read as no" fixes are a reading of the text, which a type cannot make. The rest are timing, conversion or the heads half.

## 2. The question, and why it stayed open

Keeping a wait is a choice made at 31 functions. Today nothing makes a wait reach one of them; the only check is LUS9003 at the end of a statement (`copies.md`, "Every wait has a keeper"). The first design split `Ended` from `Stop` and pushed a named door `waits_on_nobody` down from the tops. The verifier refuted it on four counts:

- `statements_and_value` runs for every block and carries the block value's wait up.
- `failing` and `where_it_stands` pass waits up; they are not keepers.
- Lowering a door changes what is said, through `a_part_failed`.
- `Reported` and `NeverWaits` were not accounted for.

Two questions stayed open: how a woken step enters the walk again, and whether a general keeper is sound.

## 3. What the code does today (read)

- `Stop { Reported, Refusal(Refused), Waits(Unknown) }`, and `Stopping<T> = Result<T, Stop>` (`luminus_checker_state/src/checker.rs:450`, `:672`). `From<Refusal>` turns `Stuck` into `Waits` (`:626`), so `?` carries a rule's wait up through any function.
- **A step asks first.** The walk keeps a step only before its rule begins (`luminus_checker/src/steps.rs:12-17`, "a step waits before its rule begins, never inside it"). Each of the 14 step kinds probes the head its rule will read (`check.waits_on`, `rows::fits_wait`, `split_waits`, `verdict_waits`), then calls `postpone` (`steps.rs:181`). The probe is a second reader of what the rule reads. Where the rule reads past the probe, it returns `Stuck` after it has written, and no one above keeps that wait.
- **Nobody between a part and its statement keeps a wait.** `check_against` and `infer` (`expression.rs:178-192`, `:150-157`) only blame, and `blame` passes a wait up unless the run is finishing. There it becomes LUS2002 (`luminus_checker_report/src/blame.rs`, `blame`). In `luminus_checker` the only catch of `Stop::Waits` that keeps is `decide.rs:54`; the rest answer for the wait, as listed in `WAITS`.
- **`failing`** opens an attempt around every binding's value (`statements.rs:983`). On an error it gives up and says `Failed`. On a wait it keeps what the walk did and passes the wait up (`checker.rs:2221-2224`, fix `3caccb6ff`). `attempt`, by `stopped`, gives up on a wait (`checker.rs:2344-2358`).
- **The doors.** `blame_ended` is called at 5 sites: `statements.rs:178` and `:193`, `definition.rs:161` and `:193`, `root_module.rs:68`. It says LUS9003 for a wait, or nothing where `a_part_failed` holds. After any stop the statement loop breaks (`statements.rs:181`, `:194`), so the rest of the block is not walked.
- **The cost of an attempt.** `checkpoint` is "O(the depth of the walk), and what the region's checkpoint costs" (`luminus_typing/src/layer.rs:113-117`). `commit` and `rollback` collect the marks into a `Vec` (`layer.rs:158`).

**How a woken step enters the walk today.** An unknown is solved. Then:

1. `wake` moves its list to `ready[Walk]` (`unknowns.rs`, `wake`).
2. `drain_since` runs where a part ends (`part_ends`, called by every `check_against` and `infer`, `expression.rs:153`, `:188`) and where a statement, a block or a definition ends.
3. `take_up_alone` (`steps.rs:330`) takes the walk out of its table (`take_walk`; an attempt given up does not give it back, `layer.rs:400-404`).
4. It enters the step's scope (`where_entry_stands`) and its refinement (`Typing::resumed`), and walks it in its place (`in_its_place`: `in_front::body`, `waiting::place_written` or `front::closed`) by `go_on`.
5. A wait that `go_on` does not keep at an inner step leaves through `outcome.map_err(blame)?` (`steps.rs:390`) and out of `drain_since` (`:307`). It reaches whoever drained: an unrelated part, an unrelated `failing` (which keeps that other attempt), or an unrelated statement's door, which says LUS9003 at the wrong place.

## 4. What others do (read in `reference/repos` unless marked)

- **Lean 4.** `elabUsingElabFnsAux` (`Elab/Term/TermElabM.lean:1687-1733`) catches `Exception.postpone` at every term node. It restores the saved state (`s.restore`, `:1722`) and makes a synthetic mvar (`postponeElabTermCore`, `:1478`). `resumePostponed` (`Elab/SyntheticMVars.lean:33`) later elaborates the syntax again from scratch. `tryPostpone` throws only under `mayPostpone`, and `withoutPostponing` (`:1055`) turns it off.
  - Taken: a wait no one asked for is caught structurally at a syntactic unit, with the state taken back.
  - Left: catching at every node, which would cost an attempt per part here.
- **Agda.** `MonadBlock`, `BlockT` and `catchPatternErr`, whose comment says it "doesn't roll back the state" (`TypeChecking/Monad/Base.hs:6841-6870`). `catchConstraint` (`Monad/Constraints.hs:283`). `postponeTypeCheckingProblem` (`MetaVars.hs:665`). An uncaught `PatternErr` is `panic "uncaught pattern violation"` (`Errors.hs:177`).
  - Taken: the walk's ask-first steps are this.
  - Left: Agda has no static guarantee either, and its panic is our LUS9003.
- **Idris 2.** `delayOnFailure` and `delayElab` (`TTImp/Elab/Delayed.idr:55-133`) catch an error that a predicate selects and keep the whole elaborator, which is run again from its start in `retryDelayed'` (`:229-261`). This is the same shape as Lean's, at the elaborator's grain.
- **Mazzoli and Abel**, "Type checking through unification" (arXiv 1609.09709, read pp. 1-6 and 9-16). The elaborator never blocks: each rule returns a fresh meta and a heterogeneous constraint (§5, Fig. 9). Their own §6.1.1 falls back to "a new kind of constraint … which waits on the type to have a rigid head" for implicit arguments, and §4 notes that heterogeneous unification was too slow.
  - Left: our walk counts uses, writes in front and takes tokens, and none of that is a constraint. Readers such as `is_the_unit` have no meta to return.
- **Gundry, McBride and McKinna:** not read and not used.

## 5. The design

**Which of the three options.**

- **Not "every function keeps its own wait".** A reader of a head answers a `bool` or an enum and has no placeholder to give. Mazzoli and Abel need a waiting constraint for heads themselves. The 1,447 signatures stay `Stopping`.
- **The steps are the unit, at two grains, with the type the second option names at the line between.** Below a statement's part a wait passes freely. At the line only a keeper turns `Stopping` into `Ending`.

**Types** (`luminus_checker_state/src/checker.rs`):

```rust
/// A stop that is no wait: what a statement's door may receive.
#[derive(Clone, Copy, Debug)] #[must_use]
pub enum Ended { Reported(Reported), Refusal(Refused) }
pub type Ending<T> = Result<T, Ended>;
impl From<Ended> for Stop { .. }      // and no From<Stop> for Ended
impl From<Reported> for Ended { .. }
```

`Stop` keeps its three variants, so the 57 matches are untouched. `Ended` does not implement `NeverWaits`: it is a stop, and `Answered::answer` must not drop it. `Reported` already is this type's first variant.

**Keepers:** the only functions that take a `Stopping` and give an `Ending`, all in `luminus_checker`:

1. **`steps::postpone`** (grain 1, unchanged). A step that asked first is kept where it stopped.
2. **`steps::kept_part(check, node, expected: Option<Expected>, walk) -> Ending<Result<Typed, Failed>>`** (grain 2). It replaces `failing` and runs `walk` in one attempt:
   - `Ok`: the attempt is kept.
   - `Reported` with an error said: the same as `failing` today.
   - `Waits(on)` while the run is not finishing: the attempt is given up and `postpone(Step::Check { node, expected }, on)` keeps the part. Where nothing is expected, the expected type is a type hole, as `failed` makes one (`statements.rs:1027`). A count `rewalked` goes up by one.
   - `Waits` while finishing: `blame`, as today (LUS2002).

   After giving up, the state is the one `check_form` would have had if it had asked first at `node`, and `Step::Check` is a step it already keeps. So grain 2 is grain 1 applied late, paid by walking the part again. A wait on a `Purpose::Failed` unknown is kept on that unknown, which nothing solves, and says nothing at the end ("what still waits … says nothing of its own", `language/syntax.md:581-583`). That replaces the `a_part_failed` arm.
3. **`take_up_alone`** keeps its own wait. `go_on` runs in an attempt over the walk still in its table; the walk is taken out only once the take-up has answered, which needs `go_on(&Step)`. On `Waits(on)`, the attempt is given up and the same kept index is linked to `on`. `drain_since` and `part_ends` then carry no walk's wait.
4. **`stages::decided_for_the_block`** gives `Ending`. What a statement decides for the rest of its block is pressed, LUS2002 where nothing fixes it (`syntax.md:583-592`).

**The doors.** `statement`, `name_bound`, `writes::write`, the root and the definition tops return `Ending`. `blame_ended` becomes `said_ended(Ended)` with no wait arm. A statement-level call that returns `Stopping` must then go through one of the keepers, or it does not compile.

**Where this answers the verifier.**

- Nothing is pushed down. `statements_and_value` and `check_against` stay `Stopping`. A block's value passes its wait up into the part that holds the block, and that part's statement keeps it.
- No door moves, so `a_part_failed` is read nowhere.
- `failing` becomes the keeper. `where_it_stands` stays a reader below the line.
- `Says` is not needed in `checker_state`: the keepers live in the walk.

**The second half: a wait read as an answer.** Whether a wait may be answered is a reading of the text. 142148927 and 61a41f511 were deliberate, listed readings that a later reading of the text undid, so no type decides it. The per-site list `WAITS` is the right check. It has one gap: 12 enums of the checker carry a wait of their own (`WAITING_ENUMS`, `structure.rs:3078-3130`), and an arm that maps such a variant to "doubt" or "undecided" is not listed site by site. Move each one's wait to the error side as `Stop::Waits`; a payload such as `Found::Deferred`'s token goes in a field beside it. Then every answer for a wait is a named `Err(Stop::Waits(..))` arm under `WAITS`.

## 6. Before and after

**The binding's value** (`statements.rs:983`):

```rust
// before
let walked = failing(check, |check| { .. check_against(check, value, expected) .. })?;
// failing: Err(stop @ Stop::Waits(_)) => { keep(check, trial); Err(stop) }   → the door → LUS9003
// after
let walked = crate::steps::kept_part(check, value, expected, |check| { .. })?;   // Ending
```

**The woken step** (`steps.rs:330-390`):

```rust
// before: let walk = check.take_walk(index) ...; let typed = outcome.map_err(|stop| blame(check, stop, at))?;
// after
let walked = attempt_walk(check, |check| in_its_place(check, check.walk_kept(index)?, chosen, place));
match walked {
    Err(Stop::Waits(on)) => { unknowns(check).wait(on, kept); return Ok(()) } // given up, linked again
    other => { check.take_walk(index); /* settle and fill as today */ }
}
```

**The door** (`statements.rs:187-193`):

```rust
// before: ended(..statement(check, item)).map_err(|stop| blame_ended(check, stop, at_node(item)))
// after:  ended(..statement(check, item)).map_err(|ended| said_ended(check, ended, at_node(item)))
//         statement() -> Ending<()>; `rows::split_waits(..)?` there no longer compiles bare (fix 7a4db8465)
```

`/tmp/luminus-design/close-waits/model/model.rs` compiles this shape with `rustc` alone. With the bare `?` put back, it fails with E0277: "`?` couldn't convert the error to `Ended`". `Ended` is 1 byte and `Stop` stays 8.

## 7. What the compiler refuses after, and the 26 fixes

**Verdicts (a fix, kept apart).** A program that faults today with LUS9003 because a rule read past its step's ask now waits, as `syntax.md:581` says: "What reads an unknown not fixed yet waits for it". It is accepted, or LUS2002 at the oldest unknown. A statement after a part that waited is walked; today the loop breaks. So more errors can be said after a failed part, as `errors.md` ("What a run reports") has the walk go on. Accepted programs are not changed: on them no wait reaches a door today.

**The 26, by class:**

- **Unkept (8).**
  - Five of them are LUS9003 raised inside a part. `kept_part` keeps the part, so none could have faulted:
    - `45ed64e2a`
    - `bbdea1e1f`
    - `5865608b7`
    - `3caccb6ff` (the pass-up it fixed no longer exists)
    - `f855f02ea`: refused, but whether waiting there gives the fix's verdict is in §10.
  - `7a4db8465` and `04ba6503c` are statement-level reads. `statement() -> Ending` makes the bare `?` a compile error.
  - `78b570d28` is a walk woken by a stage at an end and taken up by no one. That is the order of the drain, not a type matter, so it is not refused.
- **Wrong unknown or time (5).**
  - `c2d34010b`, the loop result read before its exit (LUS9003): refused, as above.
  - `25e95fc68`, `207b952e2`, `56ba7294a` and `9e8f389db` choose which unknown a request waits on. Not refused.
- **Turned into the checker's own answer (6).** None is refused. `aef584d45` (`GoalHead::Waits` → `Undecided`) and `1c6d69858` and `ba537df42` (`Doubt`) come under the per-site list once the enums lose their waits. `142148927`, `61a41f511` and `3d83c708b` were readings of the text.
- **Rule 1 (4):** `56b16f537`, `f9e870a42`, `c55114841`, `044cbccc6`. These are a raw `weak_head` read as "no", the heads half's job (`Settled` and the hidden `Form`), not this one.
- **Below the line (2):** `8a2211fb4` and `94190b484`, in the machine and conversion. Not refused.
- **Reverse (1):** `2b0ba4257`. Not refused.

**Refused: 8 of 26.** These are 7 of the 8 unkept and `c2d34010b`. Every one that was found as LUS9003 is among them.

## 8. Cost

Reasoned from the code, not measured.

- **Bindings:** none new. `kept_part` uses the attempt `failing` already opens for every binding's value.
- **New attempts:** one for each statement part not under `failing` today (a pattern binding's scrutinee, a write's value, a function bound by name, a definition's root) and one for each walk taken up. Each costs what `checkpoint` costs, O(walk depth + the refinements in force), plus one `Vec` in `commit` (`layer.rs:158`). That is a cost on the take-up path, stated here. It grows with the statements and the walks taken up, never with the scope.
- **Walking a part again:** only where a rule read past its step's ask. On the suite today that is 0, since each such case would be LUS9003. The counter `rewalked` makes it a count: a rise means an ask-first probe is missing, and the probes (`fits_wait`, `split_waits`, `verdict_waits`, `sort_waits`) become savings, not guards.
- **No `dyn` call, no `RefCell`, and `Stop` stays the same size.**

## 9. The moves in order (each whole by itself)

1. Add `Ended` and `Ending`, and `From<Ended> for Stop`. No behaviour change.
2. `take_up_alone` keeps its own wait (an attempt; `go_on(&Step)`; the walk is taken out after it answers). `drain_since` and `part_ends` carry no walk wait. Output is unchanged on the suite.
3. `failing` becomes `kept_part`, with the `rewalked` counter. A fix: tests from the programs of `45ed64e2a`, `bbdea1e1f`, `5865608b7` and `c2d34010b`, with their probes kept.
4. The doors take `Ending`. Put `kept_part` at each statement-level part call that rustc then flags, and `decided_for_the_block` gives `Ending`. Delete the wait arm and `a_part_failed` from `blame_ended`. The number of flags is this move's measure.
5. Move the wait out of the 12 `WAITING_ENUMS` enums, one per commit. `WAITS` gains the arms, each with its reason.

Moves 1-2 and 5 are independent. Move 4 needs move 3.

## 10. What stays open

- **Whether waiting gives the right verdict in a loop whose head waits (`f855f02ea`).** Experiment: in a scratch worktree, revert `f855f02ea`'s `where_it_stands` read and land moves 1-3. Then run `tests/loops/a_loop_inside_a_loop.lus` and the three files that commit names under `pairs=all`.
  - Same verdicts: grain 2 is sound there.
  - A verdict changes: a statement part inside a loop body whose head waits must not be kept, and `kept_part` there must say LUS9003 at the part (a fault, named where it is).
- **Whether `stages::taken_up` can pass a wait.** If it can, `drain` stays `Stopping`. Move 2 shows it at compile time.
- **The attempts' count.** Count the statements of each kind and the walks taken up over `library/`, and the instruction count before and after move 3, in the cost counts.

## 11. Claims

1. `Stop` has three variants, including `Waits(Unknown)`: `checker.rs:450`.
2. `From<Refusal>` makes `Stuck` a `Waits`: `checker.rs:626-633`.
3. A step waits only before its rule: `steps.rs:12-17`. The keeper is `postpone`, `steps.rs:181`.
4. `check_against` and `infer` keep no wait and drain at their end: `expression.rs:178-192`, `:150-157` (`part_ends` at `:153`, `:188`).
5. `failing` keeps the attempt and passes a wait up: `checker.rs:2221-2224`. `attempt` gives up on a wait: `:2354-2356`.
6. A woken walk's wait leaves `take_up_alone` and `drain_since`: `steps.rs:390`, `:307`. `take_walk` is not given back: `layer.rs:400-404`.
7. The doors are 5 calls of `blame_ended` (`grep -n blame_ended luminus_checker/src/*.rs`), and the loop breaks after a stop: `statements.rs:181`, `:194`.
8. A checkpoint costs O(walk depth) and `commit` allocates: `luminus_typing/src/layer.rs:113-117`, `:158`.
9. Lean catches postpone at each term node and restores state: `TermElabM.lean:1707-1723`. Agda panics on an uncaught one: `Errors.hs:177`.
10. The text has a reader of an unknown wait for it, and what a statement decides for the rest of its block read at the statement's end: `language/syntax.md:581-592`.

I read: the files above, the 9 commit messages of the unkept fixes and `c2d34010b`, and 6 diffs of the own-answer class. I only counted: the 1,447 signatures, the 1,987 ways up, and the 26 and their classes, which are from `history.md` and `copies.md`. Of `WAITING_ENUMS` I read the list, not its 12 enums' readers.

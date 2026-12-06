# Verifying `close-waits.md`

## 7. Verdict: not closed

Grain 2, `kept_part`, is not sound as written. It gives the part up and then waits on the unknown. In five of the eight fixes it counts as refused, that unknown was made inside the part, so giving up takes it back and nothing can ever solve it. A program the fix accepts would then get LUS2002, a plausible user error, where today it gets LUS9003, an honest fault. `kept_part` also cannot tell an ordinary reader from a reader of what a statement "decides for the rest of its block" (`syntax.md:583-595`). Where that door is missing, it keeps the wait and accepts what the text refuses. The `Ending` type covers `statement()`'s body but not the door, since the statement's end (`ends::ended`) stays `Stopping`. On my reading, the design refuses one fix of the 26, plus one in part, not 8.

A closing would need:
- a rule that keeps only a wait on an unknown made before the part began, and names the fault at the part otherwise;
- a type for the "decided for the block" readers;
- walks taken up inside an attempt given back when it is given up;
- a keeper, or a proof that nothing waits, at the statement's end;
- no attempt at a definition's root.

## 1. The claims

1. `Stop` has three variants (`checker.rs:450`). **Holds.**
2. `From<Refusal>` turns `Stuck` into `Waits` (`checker.rs:626-633`). **Holds.**
3. A step waits only before its rule, and `postpone` is at `steps.rs:181`. **Holds.**
4. `check_against` and `infer` keep no wait and drain where they end. **Holds.** The lines at `:150-157` are `infer_meeting`, not `infer`.
5. `failing` keeps on a wait (`:2221-2224`) and `attempt` gives up (`stopped`, `:2344-2358`). **Holds.**
6. A woken walk's wait leaves at `steps.rs:390` and `:307`. **Holds.** The walk that is "not given back" is at `luminus_checker/src/layer.rs:400-404`, not in typing.
7. There are 5 `blame_ended` sites, and the loop breaks after a stop. **Holds.**
8. A checkpoint costs O(depth), and `commit` collects a `Vec` (`luminus_typing/src/layer.rs:113-117`, `:151-158`). **Holds.**
9. Lean catches postpone at every node and restores state (`TermElabM.lean:1707-1723`), and Agda panics (`Errors.hs:177`). **Holds.** The closing leaves out what makes Lean's catch sound. Lean catches at each node, so the blocking mvar is almost always made outside what it restores. Its postponed mvar also waits on no particular mvar: the synthesis loop retries everything, and ends with postponement turned off. The design catches at a whole statement part and links the step to one unknown, so neither safeguard carries over.
10. `syntax.md:581-592`. **Partly.** Lines 581-583 say a reader waits. Lines 583-595 make the exception that decides against `kept_part`: what a statement decides for the rest of its block is read where it ends, and an unknown still open there is LUS2002, not a wait.

## 2. Models and runs

`model.rs` compiles and prints `kept [(7, Unknown(3))] rewalks 1`, `Stop 8 Ended 1`. `refused.rs` gives E0277 as claimed. The model is a simpler thing that is not in doubt:
- Its `Unknown` is a constant handed in from outside the part.
- It has no unknown made inside the attempt, no woken walks and no statement end.
- Its `Refused` is zero-sized. The real `Refused(Refusal)` is not, so "Ended is 1 byte" is false.

My model, `close-verify-waits/model/inside.rs`, follows the real store. Unknowns are never reused (`Unknowns::push` asserts index == len). Giving up takes solutions back. A walk taken stays taken (`take_walk`, `mark_answered`). It prints:
- Case 1: a loop result made in the part is kept "on U(0); made inside the part: true". Nothing left can solve it.
- Case 2: a walk from before, taken up inside, is gone after the give-up: "walk 0 in its table = None, steps waiting on t = 0".

On the built compiler today:
- `loops/called_before_its_exit.lus` and `loops/a_loop_inside_a_loop.lus` are accepted.
- `memory/path_fixed_later.lus` gives LUS2002 at `y = [1, 2, 3, 4]` (line 11).
- `matching/index_not_known_yet.lus` gives LUS2002 at `pick()`.

These are the verdicts the design must keep.

## 3. The design against the code (three places)

**a. A definition's root, or any part whose unknown it made itself.**
- In `steps_to_zero` (c2d34010b) the loop's result unknown is made by the loop. That loop is the binding's value, and later in the same part its exit solves the unknown.
- With no probe, `kept_part` gives the part up, which takes that unknown back (`give_up`, `checker.rs:2336`: "an unknown it made is gone with it"). It then postpones `Step::Check` on that unknown. The step is never woken, and the end says LUS2002 for a program the text accepts.
- The same holds for `fixed_sort` (45ed64e2a: the `_` of `S` is fixed by its default, in the same root), `named_by_a_row` (5865608b7) and `a_loop_inside_a_loop` (f855f02ea: the outer head is made in the same body).
- At a root, `kept_part` cannot keep anything: nothing outside a definition solves its unknowns.
- An attempt there also keeps `attempts > 0` for the whole definition. That switches off `Woken::AtStatementEnd` (`unknowns.rs:321`), which changes take-up order under `tunings=all`, and it keeps every trail until the definition ends.

**b. Giving up after a take-up.**
- Inside an attempt, a walk kept before it and woken inside it is taken up. That is allowed: the floor counts wakes, not when the walk was made.
- The walk is then consumed: `take_walk` sets it to `None`, and `mark_answered` records no undo for `Walk`.
- If the part then waits, `kept_part` gives up. The solution is taken back, but the walk is lost. The earlier part has no term, and the program goes on.
- This is the defect 3caccb6ff fixed, by keeping on a wait. `kept_part` reverses that fix. It also breaks `steps.rs:51-52`: "never inside one that may be given up, so nothing undoes a walk."
- Taking the walk back and walking it again later would also do work twice. That is against "wait in place of doing again" and against `steps.rs`'s own reason for rejecting Lean's restart (`steps.rs:39-41`).

**c. The door itself.**
- `statements.rs:192` calls `ended(check, |c| statement(c, item))`. `ends::ended` runs `settle_statement` (`ends.rs:251-283`): drain, stages, `chooses`, `take_up_chosen` and stages again, each `Stopping`.
- `paths::close` and `members_end` sit in the same chain, so the door still receives `Stop`, and the LUS9003 arm cannot be deleted.
- Making those return `Ending` needs keepers at the statement's end. There is no part to keep there, so the only choices are pressing (LUS2002) or the fault. 78b570d28 lives there.

Moreover, the "decided for the block" readers `taken` (`places.rs:417`) and `used_once` (`loops.rs:2355`, `writes.rs:301`) run inside parts, not at statement level. Take `index_read` with 04ba6503c's door removed. `kept_part` keeps `c = y[1]`, and `z: Array(u8, 4) = y` wakes it, so the program is accepted. The text says LUS2002. So a missing door no longer faults. The answer changes silently, and only the `rewalked` count would show it.

The design would also not compile as described. `binding.answer`, `unify::next`, `rows::in_block` and `decided_late` follow the value in `name_bound` (`statements.rs:1006-1018`), and each is `Stopping`. The number of sites rustc flags in move 4 was not counted. The part's own walk is also not always `check_against(node)`: `labels::label`, the `walk` closure of `bind_walked_value`, and `infer_function` with its signature are not what `Step::Check` walks again.

## 4. What it claims to refuse

- **c2d34010b: not refused.** The unknown is made inside the part (3a), and the wrong verdict is LUS2002.
- **04ba6503c: not refused.** The readers are inside parts, so the type does not reach them, and `kept_part` accepts against `syntax.md:583-595`.
- **3caccb6ff: not refused.** The design undoes it (3b).
- **bbdea1e1f: holds.** `n` is made by an earlier statement, so keeping the `match` is sound.
- **7a4db8465: partly.** `case_on`'s `?` in `statement()` would need a keeper, but the type does not choose the right one.
- **45ed64e2a, 5865608b7, f855f02ea:** same as c2d34010b.

That is 1 refused and 1 partly, not 8.

## 5. Cost

I agree with the closing on bindings: `failing` already opens their attempt. I disagree on the rest:
- `take_up_alone` gets an attempt for every walk taken up, with a `told`, a floor and a `Vec` in `commit`. That cost is stated.
- The cost of the root attempt is not stated. Trails are cleared only when `attempts == 0` (`unknowns.rs:633`), so the bytes held grow with the definition.
- More attempts mean fewer holds under `AtStatementEnd`, which narrows what that tuning tests.

## 6. What it calls open

- **f855f02ea:** closed by reading, against the design (3a).
- **`stages::taken_up`:** not small. The whole of `settle_statement` decides whether the door can be `Ending`.
- **The count of attempts:** small, and fine.
- **Missing from the open list:**
  - the dead unknown;
  - the consumed walk;
  - the "decided for the block" exception;
  - the attempt at the root and the tuning it switches off;
  - the custom walks.

  The first of these is settled by one check: compare `on.index()` with `made()` at the mark.

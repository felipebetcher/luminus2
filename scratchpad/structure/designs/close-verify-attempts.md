# Verification of `close-attempts.md`

## 7. Verdict: closed with changes

The design holds among the parts of the rules. Each `back` of work, conversion, count and typing reads only its own fields, apart from the two pairs the closing names. Every real attempt already fits a bracket, except `Judged`, which owns its check. But the order between the rules and their driver does matter, and the design as written gets it wrong. The driver's `told` must drain the rules' queues before the rules are marked. The closing marks the rules first, so an entry given inside a given-up attempt is told to the checker afterwards. Four changes close it:

- **A hook before the mark.** `attempt` calls `Driver::before_mark` (today's `told`) before `Check::mark`, as `begin_attempt` does today (`checker.rs:2303-2304`).
- **`taken_back` does both things `give_up` does after the rules come back.** It truncates `places` and calls `keep_met_made_before` (`checker.rs:2333-2338`). The closing's `Tokens` impl shows only the first.
- **Use the existing bracket counter.** The attempt counts as a bracket through `bracket_opens`/`bracket_closes`, whose `Opened` carries the check's `Identity` (`count/log.rs:2278-2298`). The increment comes before the count's mark.
- **Open point 2 is closed: no.** The `unknowns` sync must stay before the driver's `back` (see part 6).

## 1. The claims

1. **Holds.** `typing/layer.rs:75, 117-145, 152-161`.
2. **Holds.** `conversion/layer.rs:471-475`, `value.rs:2857`.
3. **Holds.** `value.rs:2918` (`noting`) and `3450` (`lift` walks `trail[in_force.trail..]`).
4. **Holds.** `entries.rs:228-246`, `work/layer.rs:521`. `note_given` also reads the global attempt count when it writes (`entries.rs:205`). That is harmless, because every rules attempt marks the entries.
5. **Partly.** The order is right, but `give_up` also syncs `unknowns` first, and calls `keep_met_made_before` last. That last call writes the region's `met` from the checker's `unknowns` (`convert.rs:3554`), so it is a step across parts that runs after the take-back.
6. **Holds.** `ends.rs:391-393`, `287`, `708`, `759`.
7. **Holds.** No `luminus_checker*` `Cargo.toml` names `luminus_typing`.
8. **Partly.** `with_log` and the brackets are as stated (`infer/mod.rs:211-241`, `snapshot/mod.rs:81`, `101`). But only a bool, `any_unifications`, and the universe stay outside the log (`region_constraints/mod.rs:488-490`, `619-627`). The region constraints themselves are a variant of the log (`undo_log.rs:27`). So rustc is barely a hybrid.
9. **Holds.** I reproduced the run: 29,499 / 16,075 / 5,089 / 13,424. I also settled the 8,335 the closing left vague: `rollback_keeping_levels` is hit exactly 8,335 times, and `ended` exactly 29,499 times. So in this run every checkpoint was ended once and in order, and no token was dropped (`close-verify-attempts/run/lldb.out`).
10. **Holds.** The model and all six refusals compile again with the same errors.

## 2. The model

It models the parts and the brackets faithfully. It leaves out three things where the real code is in doubt:

- the queues the rules fill and the driver drains (`made`, `told`, `kinds_waiting`, `owing.told`);
- the check's `Identity`;
- the count's bracket counter.

My model, `close-verify-attempts/queue/queue.rs`, marks the queue by its length and drains it in both orders. Today's order wakes `[1, 2]`. The closing's order wakes `[1, 2, 7]`, where 7 was given in the attempt that was given up. For `owing.told`, the same leftover is an `Owed` handle to a row that `Owing::back` dropped (`owed.rs:108-116`). That is a wrong row asked, or LUS9003. No program was named as showing a defect, so no language text was at stake.

## 3. The design against the code

**`begin_attempt` (`checker.rs:2301`).** Today the steps run in this order: `told`, then the rules' checkpoint, then the driver's mark. `told` takes `kinds_waiting`, `owing.told` and `told` whole (`typing/entries.rs:221-229`, `owed.rs:302`). Each of those is marked by its length and truncated by `back` (`entries.rs:210-219`, `owed.rs:97-116`). Such a mark is right only if the queue is empty when the mark is taken. The closing puts `told` "at the top of `mark`" of the driver, after the rules are marked (§5, §6). That breaks it, as part 2 shows. Fix: a hook before the mark.

**`give_up` (`checker.rs:2325`).** Today it runs, in order:

1. sync `unknowns`;
2. take back the checker's parts;
3. take back the rules;
4. truncate `places`;
5. `keep_met_made_before`.

The brackets reproduce steps 2 and 3 in that order. Steps 1, 4 and 5 are driver hooks. With `before_mark` and a full `taken_back`, every wait, refusal and answer stays as it is.

**`Judged` and the bracket counter.** `Judged` holds the only checkpoint that is not a bracket. No checker attempt runs on a `Checker<Judged>`, which only reports (`definition.rs:2473`). So holding a `CheckMark` there is sound. "An attempt counts as a bracket" must reuse `count.brackets`, which the count's own mark restores (`log.rs:2283-2287`). It must also carry `Identity`, as `Opened` does today. Otherwise a body that puts another check in place has lengths from one check applied to the other.

With these, the design compiles with views. The model shows the shape.

## 4. What it claims to refuse

I read `38a7891ca`, `3caccb6ff` and `798482141`:

- `38a7891ca` adds what a reading aside keeps (`entries_stood`).
- `3caccb6ff` keeps a waiting part rather than giving it up.
- `798482141` changes when a member ends inside an attempt.

Each is a choice of `End` or of what to keep. The design refuses none, as the closing says. It missed evidence in its own favour: `6480607eb` and `7b94770c2` (11-29), just before the window of `history.md`. The first fixed a checkpoint left open by `?` in `answer_all`. The second refused one left open where a statement stands. Brackets refuse both at compile time.

## 5. The cost

The hot path is the checkpoint itself, 29,499 per run here. I agree with the account:

- the push of `Marks` goes;
- the brackets are monomorphized;
- the one `&mut dyn Follows` already exists today;
- the clones of `Comparisons` and `Walking` stay.

The hook before the mark costs nothing.

## 6. What it calls open

- **Copies.** Small, a day, well posed.
- **Moving the sync after the take-back.** Closed by reading: it cannot move. `made` is not in `EntriesMark` (`work/entries.rs:210-219`), so the sync must hand the entries an attempt made to the checker before the checker's `back` gives them up (`checker.rs:2326`).
- **The prototype session.** Stated too loosely to judge. I did not check it.

Two things the closing does not list:

- **The order at the boundary between the rules and the driver.** Settled above by two hooks, not by structure. Structural fix to weigh: the rules' mark asserts that their driver-facing queues are empty, a `debug_assert` that the closing run exercises.
- **Whether any program drops a token today.** One program showed none. If one did, brackets would end it at a different place. Experiment, a day: in `Typing::ended`, assert that exactly one mark is drained, and run `programs`. If it never fires, brackets change no verdict. If it fires, it names the driver.

Read: the files and lines above, rustc's `snapshot/` and `region_constraints/mod.rs`, and Lean's `Meta/Basic.lean:815-833`. Counted: the lldb run.

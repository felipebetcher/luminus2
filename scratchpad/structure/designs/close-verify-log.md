# Verification of `close-log.md`

Working files: `/tmp/luminus-design/close-verify-log/` (variants of the rule 5 programs, `skeleton.rs` recompiled, `logorder.rs` the model extended to log order).

## 7. Verdict: closed with changes

The live divergence is real and is a defect of the compiler. The text says the path ended, the count agrees, and only the search refuses. Two readers must stay, but the reason that holds is order, not the other two reasons given. The one fold does not yet model the real events. Its model reads every record where it is placed. The real index reads in log order, where a record walked later is placed before its events exist. With that one change, the drivers differ on 26% of logs. The certificate works, but "one slot read" and "refuses no right program" are both overstated.

Changes, one line each:
1. The index must re-read from a `Placed` once the placed record's end changes, by the same cut-back as `unsure`. The alternative is to make "no part walked later ends a path" a guard the types or the replay enforce. The model must read in log order.
2. `binding_ends` must read the type under the refinement in force at the binding, as the replay does through `Event::Refine`, not under the one in force when the question is asked.
3. `spends` prevents nothing while `consume` stays a second statement of the relation. Either the replay calls it, or 06307e358 moves to "caught at run time".
4. The certificate should check only the answers the search's choice rested on, or the closing should say plainly that LUS9xxx refuses a program that is right.
5. Correct the cost: a check reads the slots above and below the asked one (`earliest_use`), plus 4 bytes per `Node`. It is not one read.

## 1. The claims

1. `replay.rs:697`, replay only with all unknowns found and no attempt open: **holds**.
2. `:788-796`, a wait ends the replay for good: **holds** (`Refusal::Stuck` sets `engine.ended`).
3. `:730`, the replay stops at the first open record: **holds**.
4. `:924-930`, rule 5 is read at `Bind`, and the index does not read it (`path_index.rs:34-38`): **holds**. Note that the replay reads the type under the refinement it re-entered.
5. `rule5.lus` gets LUS4018 and `explicit.lus` is accepted: **holds**. I ran both again.
6. `:1055-1063`, the body inherits `never`, while the index resets it (`path_index.rs:363-366`): **holds**.
7. `never_ending` is kept per record (`path_index.rs:139,164`): **holds**.
8. `spent_after` restates `consume`: **holds**. The comment at `path_index.rs:633-640` says so itself.
9. The two drivers agree on 20,000 logs: **holds for the model, which is not the real reading** (§2).
10. The rustc comment "Mirrors the gen/kill structure": **holds**, at `initialized.rs:607-608`.

## 2. The models and the runs

**Runs.** I ran `luminus check --root std=library` on each program.

| Program | Result |
|---|---|
| `rule5` | LUS4018 at `puts` |
| `explicit` | accepted |
| `empty` | accepted |
| `sanity` | LUS4018 |
| `explicit_sanity` | LUS4001 |

My variants isolate the cause:

| Variant | Result |
|---|---|
| `exitsearched` (exit searched, puts named) | accepted |
| `putssearched` | LUS4018 |
| `nobind`: `.No { keep(e = exit(status = 1)); }` | LUS4018 |
| `nobind_named` | accepted |

So the cause is the search at `puts`. It is not confined to a named binder: a call bound in front of its statement hits it too.

**The text.**
- `syntax.md:1133-1141`: "a path that holds one has ended. The end of a path whose value is such a value … is an end control never reaches". The closing did not quote this passage, and it is the most direct one.
- `tokens.md:165-168`: such an end "leaves no token and is asked none".
- `theory.md:239-241` and `proofs.md:64-65` say the same.

So after the `match`, the token of `.Yes` is in hand, and `rule5.lus` must be accepted. It is a defect of the compiler. No test covers it (`grep "Exited = exit(" tests`: none).

`nokeep_named` is refused with LUS4001 (`e` unused). That is right by `syntax.md:1141-1145`: elsewhere such a value "is held at its class". The fix must keep that.

**The model.** `skeleton.rs` compiles and runs again: 0 differences, `Undone` is 12 bytes. But the model processes each record in full where it is placed. The real index reads in log order. `path_index.rs:446-448` says so: "A record of a part walked later, placed before its events are logged, has no end yet where it is placed". The header admits the gap (`:36-38`).

Parts walked later are not only token moves. `steps.rs:88-140` lists whole `Check`, `Call` and `Match` steps, and loop calls (`Turn`, `Jump`). Any of these can hold an `exit`, an empty `match` or a binding of an `Exited`. I changed the model to defer half the placed records to after their enclosing record, as the log does. The results:
- recursive join calls inside the body only: 0 differences;
- records walked later: 5,190 of 20,000 logs differ;
- both: 5,222.

**The question asked: join points.**
- "Called inside their scope" is true of the real compiler. A loop's `continue` inside its own body is read before `JoinEnds` in both drivers and does nothing; the model agrees.
- That condition is not enough. The drivers agree only where the log order equals the place order.
- A shared `NeverEnding` makes things slightly worse for a `Jump` walked later. It is logged after the loop's `JoinEnds`, so the index would end that record, where the replay, reading it in place, would not. This is benign only because a loop call ends its path anyway.

## 3. The design against the code

1. **`Placed` of a record walked later** (`path_index.rs:339-347`, `:446-454`). After the change, the index still reads `false` there. The `never` of the outer record stays wrong until something re-reads it. The design does not say what does. LUS4018 of the same kind as `rule5.lus` stays possible. The `unsure` cut-back can carry the fix: keep the first `Placed` of an unended record and cut back to it when that record ends.
2. **`binding_ends` at read time.** The replay re-enters the walk's refinements, `Event::Refine` (`replay.rs:1117`), before `built`. The index would call `built` under the refinement in force where the search stands. A binding whose type head is a variable refined in its branch reads differently there. Also, `take` gets `&Checker` today (`:468`), and `built` needs `&mut`, so `take` becomes mutable and fallible.
3. **The certificate check.** The answer's point is an event, and the replay reaches it in place order, so the check is feasible. The stamp filter works because an accepted program has at most one use per slot that is used once. But each answer the index gave is checked, including answers for candidates the search then dropped. A wrong but unused answer becomes LUS9xxx on a program accepted today. Idris checks the chosen candidate (`firstLinearOK`), not every probe, so the source the closing cites argues for checking less.

The verdicts otherwise stay as they are. The view would compile. One nit: write `PathsView<'a, 'b>`, because `&'a mut ConvertingView<'a>` pins the borrow.

## 4. What it claims to refuse

- **ee1884c27** (the index read no reach): the shared fold does remove the second reach. **Agree.**
- **06307e358** (spending by prefix only): `spends` is shared only among the index's own callers, and `consume` stays a separate statement. The same defect would be caught at run time by the certificate, on a program that shows it, not prevented. **Partly.**
- **fb86556bc** and **a721aece3**: the certificate would give LUS9xxx at the question in place of LUS4020 or LUS4001 later. That is a better place, but it is not refused at compile time. **Partly**, as the closing itself words it.

## 5. The cost

I agree with the closing's account of a question and of the bit tested per event.

Not counted, and possibly large: the index re-reads the log after each cut (`read_log`, `:224-245`), and it would now call `built` on every `Bound` it reads again. The memo makes each call cheap, not free. The `unsure` cut-backs and my change 1 add re-reads of O(events since). The closing's own measure (instructions before and after move 3, cuts counted) is the right one. Until that is run, the cost is unproven.

## 6. What it calls open

- The suite run under a reporting `Tuning`: fine, a day.
- Counting the `unsure` cuts: fine.
- The `debug_assert` on join calls: settled by reading and by my model. A call inside its own scope is harmless.

Missing from the list:
1. Records walked later that end a path. The experiment: a `Step::Match` that waits on its scrutinee's type, at the tail of a `.No` branch, holding `match e { }`, with the token searched after the `match`. If it gives LUS4018, change 1 is required now.
2. The refinement read by `binding_ends`.
3. Whether "spent" answers of dropped candidates differ on the suite. The same reporting run settles it, if it records which answers the search used.

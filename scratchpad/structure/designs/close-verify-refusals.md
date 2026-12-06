# Verifying `close-refusals.md`

## 7. Verdict: closed with changes

The direction holds: whole runs, narrower answers, passed fields and LUS1004 for roles each compile in a model and match the code. The counts do not. Counted line by line, the argument family loses about 85 refusals, not 126. The variant family loses 15 to 24, not about 43. So about 280 go and about 640 stay, not 340 and 580. The cost section is wrong on the hottest path. It also claims two fixes of `history.md` that the design would not have refused. Not every one of the refusals that stay guards data made by another party.

Changes, one line each:

1. Counts: about 280 go and 640 stay. After the design the density is about 4.0 per thousand lines, not 3.6.
2. The operand run lives in `Pending::Operand`, which is `Copy` and held to 40 bytes (`evaluate.rs:345`). With a 12-byte `Slots` it is 48 bytes and no longer `Copy` (my model `pending.rs`). Derive wholeness from `OperandPlace`, or check the run in `operate`, which costs O(2 × operands).
3. The five hot sites of `evaluate.rs` (`:1776`, `:1807`, `:1930`, `:1998`, `:2776`) cannot use `run(iter)`: E0500/E0501 in my model `hot.rs`, and collecting first allocates. They keep reserve, give and finish. Their slots are given in order, so a `push` that counts by position needs no read before the write.
4. `Region::frame_values` (`value.rs:3680`) is a maker of `Arguments` the closing does not list. It trusts `Telescope.given`, which is a `pub` field (`telescope.rs:512`). Close that field, or the one `expect` in the region can fire.
5. `argument` still answers none past the end. Reads at a position taken from elsewhere keep their refusal (46 + 7 in that family). Put `#[track_caller]` on the readers, so that a failed `expect` blames the reader as `Malformed::here()` does today.
6. Withdraw "would have refused `9a1bbae1a` and `3fa309250`".
7. Withdraw "each of the 580 guards another party". At least 30 of the stays I read guard the code's own invariants (examples in part 1).

## 1. The claims

1. 917 calls, by family: **holds**. I ran `refusals.py` at `606f5ee8e` and got the same table.
2. `argument` gives two meanings to none: **holds** (`value.rs:3568-3576`).
3. `reserve` fills with `None` and `give` overwrites: **holds** (`value.rs:3517-3557`).
4. A slot is given twice and read half given: **holds** (`numbers.rs:707`, `:733`, `:736`). The model leaves out where the run lives (see part 3).
5. `named_value` answers `Named` only, and `:597` refuses anyway: **holds**. It is called at `:439`, `:471` and `:594`, so the `.map(Given::Named)` is needed at two places, not one.
6. `decided` is undone on rollback: **holds** (`meetings.rs:240`, `:1555`).
7. E0502 for the borrowed list: **holds**.
8. Whole runs compile, and a node over `Slots` is E0308: **holds for the model**. The model is simpler than the code: the run is held in a local by `&mut`, with no machine stack and no collector.
9. Densities: **partly**. My recount gives luminus 160,780 lines, 5.7 and 7.1 per thousand. It gives rustc 663k lines: `bug!` 3.1; with `unreachable!`, `panic!` and `expect`, 6.5; with `unwrap`, 10.4. Rocq kernel `anomaly` plus `assert false` is 9.1 per thousand over 28.3k lines; the closing's 8.5 used 30.8k. The Lean kernel figure counts only `lean_unreachable` and leaves out 99 `lean_assert`. The two sides are not counted alike. In luminus each reader writes its own `ok_or`, so every call site counts. rustc puts the check inside a helper (`type_at`, `IndexVec`) and counts it once. A band of "3 to 10" built from such different counts is context, not evidence.
10. rustc checks the arity once, in `split_closure_args`: **holds** (`generic_args.rs:83-95`). Its view still checks the kind of each element with `expect_ty`.

**Sampled family counted: variant, 73 lines.** I read every line and the code around most of them. 15 lines go: they narrow (`Given` at `:479`, `:597` and `writes.rs:646`; `in_front.rs:57`), re-match what a let-chain just matched (`places.rs:379`, `:403`; `expression.rs:293`), or are the `Rest` stack (`convert.rs:1037`, `:1084`, `:1215`). 9 more are unsure: `Item::Closed`, `Choice::Fixed`, `SpineAt::Below(None)`, `Answer` in `waiting.rs:398`, `Escape`. 49 stay. Of those, about 25 are `Option`s or syntax kinds, 9 are answers of the rules or conversions of `Stop`, and the rest are state set earlier (`call.rs:649-763` `At`, `End` stored on the meeting). So 49 to 58 are left, against "about 30". The closing is off by 20 to 28.

**The argument family, said to be read "where uniform", 170 lines.** I classed each line by the code around it (`argcount.py`, output in `argument-classed.txt`). 56 read in a loop over the run's own count, 25 read at a constant position after the count was checked, and 4 read off the run's iterator: 85 go. 53 stay because the position comes from elsewhere: a declaration's parameters, a field number in a term, `count() - 1`. Another 25 are `node.arguments()`, slice patterns and count checks, and 7 are frame reads. The closing's "126 go, about 30 left" does not add up to 170 by itself.

## 2. Models and runs

`runs.rs`, `stack.rs` and `forms.rs` compile and run. `forms.rs --cfg fails` gives E0502, and `refused.rs` gives E0308, as the closing says. The closing ran no program on the compiler. My probe with no root `std` says LUS1004 on the first role, as `library.md:82-84` says. That text reads as the closing quotes it. Whether any of the 37 role sites can be reached today with LUS9003 was not shown, and I did not reach one. `errors.md` (Limits) does make a count past a word LUS9002.

## 3. The design against the code

- **The operand run (`numbers.rs`, `evaluate.rs:337`, `:2216`).** It is held across machine steps in `Pending`, which is `Copy` and asserted to be at most 40 bytes. `Slots` makes it 48 bytes (model output: today 40, after 48). Every entry of the machine stack grows by 20%. The collector also moves runs (`collect.rs:679`, `Visitor::arguments`) and would need a method for `Slots`. Wholeness can be derived instead: by `operate`, each opened operand has given its slot and its `held`. So the 8-byte run can stay as it is, and `operate` can check it.
- **The hot application site (`evaluate.rs:1998`) and four others.** Each value comes from `self.argument(...)?`, which takes `&mut self` and can fail. `region.run(iter)` does not compile there (`hot.rs`). These sites keep reserve, give and finish, and gain a read and an add on each give, plus a compare per run. Only `:1171` and `:1255` have their values in hand, and `run_of` (`numbers.rs:324`) already serves that case.
- **Frames (`frame_values`, `Telescope`).** `given(telescope)` makes `Arguments` over a frame prefix, counted by a `pub` field. The type does not prove the run whole there.

Every refusal and answer stays the same. The exception is a defect in the trust in `frame_values`, which would turn an LUS9003 into a panic.

## 4. What it claims to refuse

- `9a1bbae1a`: the reader refused `Answer::Fact`, which can come. Narrowing keeps `Fact` in the type, and the arm that refused it named it explicitly. **Not refused.**
- `3fa309250`: `compiled.rs` read an `EnterConstant` where the recorder also writes `EnterSubject`. The closing keeps event-log reads as stays (family 12). **Not refused** by the design as written. A handle that carries the standing's type would refuse it.
- `8ea3ae1be`: a user error was reported as LUS9003. No type of the design touches it. **Not refused.**

## 5. Cost

I disagree with "the hot path loses a write". On applications, tuples, lists and views, the path gains a read before each write, an add, and a compare per run. `Pending` gains 8 bytes, unless change 2 is taken. Each cost is small, but it should be counted, and change 3 removes the read.

## 6. What it calls open

The three open experiments are small and good. Missing from the list: changes 2 to 5 above, and the count of the head and index families. Both are "est." and are likely as optimistic as the variant family was. Count them by reading, in about two hours, before moves 7 and 8.

Working files: `/tmp/luminus-design/close-verify-refusals/` (`model/pending.rs`, `model/hot.rs`, `argcount.py`, `argument-classed.txt`, `density.py`, `probe/`).

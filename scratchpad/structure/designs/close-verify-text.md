# Verification of `close-text.md`

## 7. Verdict: closed with changes

Two of the three verdicts hold as written. `former_of` changes no verdict. The roles defect is real: I ran it again, and the text says LUS1004 where the compiler says LUS9003. The unknowns verdict is right where it looks, but it looked at too little. `unknown_held` is no "LUS2002 only" question. It has 13 callers, most of them waits, and LUS2002 does not call it. The role table has two misclassified rows and one mixed row. It also covers only the sites that turn `None` into `malformed`, about 39 of some 200 role reads.

Changes:
- Classify the 13 `unknown_held` callers by the same question. Most are waits on a read unknown. `fuel.rs:277` and `measure.rs:161` ask "which unknown is this" and are not readers. Drop the claim that `unknown_left` is for LUS2002.
- Rows 19 and 21 (`valid.rs:890` `layout`, `:903` `size_of`) are P, not N. Every caller is in `reinterpreted.rs` after `instance_of(Reinterpretable)`, and that role's type names `size_of(layout(T))` (`role_table.rs:322`).
- Row 9 (`starts.rs:295`) is mixed. On the contradiction path (`:281`, `whole_part`) no access is in hand.
- Classify the role reads whose `None` is silent (`return Ok(None)`: `valid.rs:868,1794`, `root_module.rs:301,304`, `moves.rs:408` via `starts.rs`, and others). A missing role there gives another answer or another code, not LUS9003.
- Write `needed` and `offered` with a named lifetime, `fn needed<'s>(check: &mut Asking<'s>, …) -> Stopping<Played<'s>>`. As written they do not compile (E0106, model below).

## 1. The claims

1. `syntax.md` "What reads an unknown not fixed yet waits": holds (line 581).
2. `syntax.md:992-995`, an equation at a type of one value is dropped: holds.
3. `theory.md` Eta, Propositions and Tokens: holds (659-684).
4. `proofs.md:33-40`: holds.
5. `token_requests.rs:294-310` leaves out propositions only, and `mentions.rs:231-238` leaves out propositions and one-value types: holds. Both treat a missing `entry_type` as read.
6. `layout.rs:644-680`: holds. The stuck heads are also `Local`, `Neutral` and a function type, not `Unknown` alone. All of them are erased types and go to `laid_empty`, so the argument still holds.
7. `prelude.lus:34` and `rep_ghost.lus` accepted: holds (exit 0 with `--root std=library`). Note that the probe only illustrates the claim. `Unit` has one value, so `.Reflexivity` would be accepted even if `rep` were stuck.
8. `library.md:82-84`: holds.
9. The LUS9003 run: holds (below).
10. `role_table.rs:322`: partly. The type names `Array`, `Byte` and `Valid`, and not `retype`, `bytes_of` or `at_offset`. It also names `size_of`, `layout`, `Filled`, `Kept`, `whole` and `Content`, which is what moves rows 19 and 21.

Sites in §3: the 10 checker callers of conversion's `holds_unknown` and the 2 of `compared_unknown` are exact (grep). The listing leaves out every `unknown_held` caller: `decided.rs:133,142`, `equality.rs:359`, `unify.rs:1432`, `stages.rs:222,227`, `convert.rs:3888`, `equation.rs:642`, `measure.rs:161` and `fuel.rs:277`. LUS2002 at the end is said in `ends.rs` and `unify.rs:2288`, and neither calls `unknown_held`.

## 2. The models and the runs

I ran these on the built compiler. It is current: the last commit to `compiler/` is 02:46 and the binary is 02:48.
- `std-nohalf` + `halves.lus`: `LUS9003 … lib.rs:1050` at 18:5. With `library/`: exit 0. The diff to `library/` is the one attribute at `memory.lus:227`. `library.md` lists the `Part` operations among the roles and says "A role the run needs that no declaration plays is LUS1004, naming the form". LUS9003 is a fault of the compiler, so the closing reads the text right.
- `std-noempty`: LUS1004 at `#[role(Equal)]`, "reads the role `Empty` beside it". This is what `library.md` says ("one of them that no declaration plays before it is LUS1004 there").
- The closing wrote no `rustc` model. I wrote `close-verify-text/played.rs`. With `'s` named it compiles. As written in §5 it gives E0106: the output `'_` has two candidate lifetimes in `&mut Asking<'_>`.

## 3. The design against the code

- **`unknown_held` callers.** These are the place where "one reader" breaks. `equality.rs:359` and `decided.rs:133` make a goal wait on the first unknown its type holds, proofs included. `convert.rs:3888` makes a held call wait on a proof argument, which conversion itself skips. Moved to `unknown_read`, they wait on fewer unknowns. Left alone, they are the third copy that the closing says it removed.
- **`is_closed` → `unknown_read`.** It feeds `computed` (`token_requests.rs:548`) and `convert.rs:3971`, the call kept "only when closed". A value with a proof unknown would count as closed and be unfolded. That is safe only if no definition opens a proof into data, which `theory.md` allows only into propositions. This is plausible, but it is a verdict-bearing change the closing does not list.
- **`dependents.rs`** reads `names_local` (`AsItStands`) on written proofs, so proofs already count as naming there. With `unknown_read`, a proof unknown would no longer "may come to name". That is consistent with irrelevance, but it is the opposite of the written case on the same index.

## 4. What it claims to refuse

The closing claims one fix, `bb8eec506`. I add its family, `382dd5759` and its twin `5e1a41f72` ("a proof left open does not make an address open", LUS2002 where the text accepts). All three were sites that walked `unknowns_held` or `holds_unknown` raw, where the text skips proofs. With one `unknown_read`, and `unknowns_held` private to `mentions.rs`, each would have been right by construction. So the design refuses them, but only if the raw walks stop being `pub`. The closing does not say that. For roles it claims none, and I found none in `history.md`.

## 5. The cost

`is_open` runs for every argument of every request. With `unknown_read`, each held unknown that is not a proposition adds a `OneValue` walk. The answer is kept by the type (`judgment.rs:398`), and `Vec::new()` does not allocate until it is used. So the cost is one lookup per type after the first walk. I agree there is no new hot cost, but the closing counted nothing. `Played` costs the same as the tuple it replaces.

## 6. What it calls open

- **Move 5 changes a verdict.** I tried. `close-verify-text/proof_in_type.lus` and `proof_in_goal.lus` put `retype`'s `fits` inside a left-out proposition. Both give what the text says today (accepted, and LUS2002 with no hypothesis). Neither keeps `?fits` open at `called.rs:440`, because `fits`'s own type is closed once `T` is fixed. Holding a proof unknown alone needs the proof's proposition to wait on a data unknown that the dependent type does not name. A former's parameter type always names that index (`R(?n, ?p)`), so the two readers agree there. The one gap is a proposition whose type holds only a proof of a fact, searched at the token stage. There the text ("Any proof says the same, so the innermost is taken") makes the answer the same, and only the order against the tokens changes. I could not build a program that differs, and I expect none. The closing's own experiment does not separate the readers either: `fits` in it is mentioned by `b`, so it is not a proposition of its call.
- **The P rows that rest on callers' files.** I sampled 14 rows: 1, 4, 6, 9, 10, 11, 16, 18, 21, 22, 24, 27, 43 and 47, plus 19. Eleven are right, 19 and 21 are wrong, and 9 is mixed. The suggested `debug_assert` settles the rest.
- **Not listed: the role reads outside the 49.** There are about 72 calls of `library_value`, 18 of `memory_value` and 58 of `state.role(`. Many turn `None` into another answer. For example, `whole_part` (`moves.rs:408`) gives `None` with no `PartFraction`, and `starts.rs:288` then says "no access to this cell is in scope", where the text says LUS1004. This is the same defect as `lib.rs:1050`, silent. It is open and important. A grep of `Ok(None)` after a role read, with one `std` copy per role, settles it in a day.

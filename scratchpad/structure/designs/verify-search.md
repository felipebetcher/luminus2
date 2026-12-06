# Verifying `search.md`

## Verdict

The door holds. Cutting the four edges takes the search's knot from 82 items to 11, and `propose.py final.txt` gives back the design's numbers exactly: one crate cycle cut at 57 pairs, of which 46 are the `Searching` type in signatures and 11 are the door. The cost of the door is one indirect call per part asked, against a `nested` attempt and an `at_head` lookup on every part, so I agree it changes no hot path. Three things must change. "Tokens must stay one crate" is wrong: nine more assignment lines take the 25 upward pairs to 6, and five of those 6 are door edges of the kind the design already uses. `Played` cannot do all the design says without more methods and a variant for a role played in the block in work. And its LUS1004 example (`only_constructor`) can never be reached, so the fix there is a type, not a code. The design also contradicts `conversion.md` on where `certificate.rs` lives, and that contradiction undoes the gain it claims for `luminus_decide`.

## 1. The claims

1. **Holds.** `Decider` at `deciders.rs:580`, `TABLE` at 583-598.
2. **Holds**, with the lines off: `part_asked` starts at 750 and the calls are at 792-796.
3. **Holds.** `cutset.py` with the four edges removed gives 11, 7, 4, 2. Note that the 11 (equality's interning) was already a knot of its own. The brief's 93 is 82 + 11.
4. **Holds**: 17, 6, 5, 5. But the 17 is `find`/`chosen` → `address::by_address` → `mend`/`sliced`/`reinterpreted`/`pieces`/`viewed` → back to `find`. It is the token search calling itself again through mend, not a "mend/pieces core". The tree in section 3 puts it across `search/` and `moves/mend/`, so those two folders stay in one cycle.
5. **Holds.** My rerun matches `final.md` byte for byte. The 46 pairs are only `layer::Searching` and its `Deref`/`DerefMut`, in `decisions` (43), `lemma` and `reflexive`.
6. **Holds.** `search.rs:609, 833`, `tests/search.rs:8`, `luminus_rules/src/lib.rs:150`. The closure after the change is work, values, levels, terms and structures: 34,171 lines, as the design says.
7. **Holds.** `moves.rs:452` repeats `library.rs:26` token for token. `equality.rs:343` is the same with `&[]`.
8. **Partly.** `valid.rs:246-251` does say `malformed()`. But both callers (`asked`, line 215, through `library_call(.., &[Role::Valid])`; `asked_rigid`, 220) reach it only after `Role::Valid` was found played. The branch is dead, and LUS1004 would be a message no program can produce.
9. **Holds.** `decided.rs → equality::of_atoms`; `equality.rs → decided::arithmetic, from_given`.
10. **Holds**: 25 pairs. But see part 7.

## 2. The numbers

I reran `final.txt` and `tokens_v4.txt` into `/tmp/luminus-design/verify-search/`. They are identical, and no tool was patched. Two notes:
- `final.txt` leaves `deciders::Quietly` in the top crate. Three of the 5 `decided_theories → search` pairs name it. It must move to `luminus_proof_goals`, as the door's signature already assumes.
- `tokens_v4` also has one impl the language refuses (`moves.rs:44`, `impl Instance`), and the design does not mention it.

## 3. The code after

**The door.** The "before" is real. The "after" compiles: `Driver` is `Copy`, so `(check.driver.part)(check, …)` copies the pointer before it reborrows `check`. `quietly` is generic over `R` and cannot be a function pointer. The door's `from_hypotheses` is `from_given` (with `R = ()`), so that works too. The driver also names `conditional::by_rules`, `decided::arithmetic`, `equality::closure`, `empty_type`, `refuted_by_scope` and `disjunction::disjunction` directly (`fileedges.py`), so a door made of data, the table alone, would not be enough. Putting the driver at the top is right. One problem: `Driver` already names a trait (`luminus_typing/src/brackets.rs:688`), and `contexts.md` keeps it. Call this one `SearchDriver`, or `PartAsker`.

**`Played`.** The direction is right, but the "after" is incomplete:
- `role_in_work` (`roles.rs:259`) gives a `Member` with no block. `Played { block: &Arc<Block>, .. }` cannot hold it. `instances.rs:418-421` encodes it as `(0, member)`, `role_mention` reads it, and `library_value` ignores it. So the two readers can answer differently for a role declared earlier in the block in work. Make it `enum Played<'s> { Below(&'s Arc<Block>, Member), InWork(Member) }`, with one `role()` that answers both.
- The callers need more than `is` and `imported`. `instances.rs:85, 397, 418` use the block's pointer as a hash key, which is a fourth spelling of identity: `Played` needs `Hash + Eq`. `only_constructor` reads `state.constructors(Some(block), former)`, so it needs a `constructors()` method. "Gives nothing they can use" is wrong for at least five of the 48.
- `is(self, &Arc<Block>, Member)` does not fit the callers, which hold `Option<&Arc<Block>>`.
- Privacy across crates cannot make "only `library.rs` opens it" true. What holds is that no accessor hands out the block. That is enough.
- `copies.md` §5 says the hand comparisons read the weak head as it stands, while `played_call` reads through. `Played::is` keeps that difference. The real fix routes them through `library_call(stands, …)`.

A better `valid.rs`, with no dead branch:
```rust
fn asked_rigid(check, weak) -> Stopping<Option<Asked>> {
    let Some(valid) = check.state.role(Role::Valid) else { return Ok(None) };
    let Some((asked, Some(arguments))) = shapes::called(check, AsItStands, weak)? else { return Ok(None) };
    if !valid.is(asked) || arguments.count() != 2 { return Ok(None) }
    …
    Ok(only_constructor(check, valid)?.map(|c| (c, held, bytes)))
}
fn only_constructor(check: &mut Searching<'_>, played: Played<'_>) -> Stopping<Option<Target>> {
    let Some([only]) = played.constructors(&check.state) else { return Ok(None) };
    Ok(Some(played.import(check, only.member)))
}
```
Here `library_call` gives back the `Played` it matched, with the arguments.

## 4. The cost

The hot path is `Goal::part*`. Each call already runs `hypotheses()` (a clone of a `Vec`), `nested` (a mark of every layer), `shapes::kind`, `asked_further_out` and `at_head`. One indirect call at `opt-level = 1` is noise beside that. `from_hypotheses` runs a whole `attempt`. `Searching` grows by 16 bytes, made once per definition (`definition.rs:299`). Switching `decisions` to `&mut Asking` adds one deref coercion, which costs nothing. I agree there is no hot-path change. Still, count instructions, as the design says.

## 5. What it leaves out

- `copies.md` §4: `holds_unknown` in asking's `token_requests.rs:288` against conversion's. That is in this area, and the design does not answer it.
- `copies.md` §5: the difference in how the head is read (above).
- The 49 readers: the design assumes they are input. The two I traced are agreement. Many are probably the same, and should become dead by type, not LUS1004.
- The 17-item token recursion (`find ↔ mend`) has no door and no name.
- The waits' 26 fixes are left to "the waits design", which does not exist in this round.

## 6. Against the others

- **`conversion.md`** moves `certificate.rs` into `luminus_conversion`'s `arithmetic/` and renames `luminus_work`. This design points `luminus_decide` at `luminus_work::certificate::reach`. Together, `luminus_decide` would depend on conversion, and its 34k-line closure is lost. Take the option this design rejected, a certificate crate of its own: it is now the only way both designs hold.
- **`surroundings.md`**: no crate outside the rules names `luminus_work`, and new checker crates are `luminus_checker_<concept>`. `luminus_decide → luminus_work` breaks the first rule. `luminus_proof_goals`, `luminus_decided_theories` and `luminus_library_propositions` break the second.
- **`contexts.md`** removes `Searching` as a layer of the chain. The door can be written there: the pointers take the search's view, `fn(&mut SearchView<'_>, …)`, and live in the search's own state. But `Searching` as the home of the door and the 46 `Deref` pairs is an artefact that `contexts.md` dissolves anyway. The name `Driver` clashes (above).
- **`checker.md`** moves `roles.rs` to an `Outside` part and leaves `role(&mut)` (which logs `roles_read`) open. `Played` must keep that log: every lookup still goes through `role()`.

## 7. Where it is too timid

**Tokens as two crates.** `tokens_v6.txt` moves `moves::InstanceOf`, `field_instance`, `instance_mentioned` and `same_token` down: 25 pairs become 12. `tokens_v7.txt` also moves `checked::viewed`, `facts::fact_found`, `frozen::thawed`, `opened_content` and `request::by_arguments` up: **6 pairs**. These are `steps → search_call` and `stages::token → answer_at_end` (the design's own two door edges), `met → viewed`, and the three writes of the waits (`moves_answered → answered`, `taken_from → part_taken/content_taken`). A door of about four pointers makes tokens two crates, by the same mechanism the design uses for the search. 96 items would have to become `pub`, and there is the one refused impl (move `impl Instance` with its type). Outputs are in `verify-search/tokens_v{5,6,7}.md`.

Also too timid: a `Played` that covers the role in work, and a certificate crate.

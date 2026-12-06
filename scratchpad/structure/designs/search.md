# What the checker searches: the target

## 1. Bottom line

The search for proofs is a hierarchy with one recursion at the top: a decider asks parts of its goal back of the driver. Today that recursion is four direct calls (`Goal::part_asked` to `proved`/`asked`/`at_head`, `from_given` to `quietly`). Routed through one door of two function pointers, the 82-item knot falls to 11. The crate can then become four: goals, decided theories, library propositions, driver. That split has no crate cycle beyond the door's 11 pairs, and adding a decider touches one table line. The search for tokens has two such recursion edges (`checked::steps -> search_call`, `stages::staged -> token`). Cut, they shrink its 102-item knot to 17, but a crate split still costs 25 upward pairs, so tokens stays one crate with its module tree rebuilt. `luminus_checker_asking` stays a crate with its modules cut by concept. Its `library.rs` becomes the one home of a member by role, enforced by an opaque `Played` and saying LUS1004.

## 2. What is there today

Read: the headers of every module in the four crates, `deciders.rs` 1-830 and the table, `library.rs`, `roles.rs` 330-430, `checked.rs` 195-300, the search layer, the copies named in `duplicates.md`. Counted, not read: the bodies of `equality.rs`, `valid.rs`, `sliced.rs`, `waiting.rs` and `stages.rs`.

| Concept | Where (lines) | Knot? |
|---|---|---|
| Driver of deciders: run, proved, asked, at_head, contradiction, one constructor | search `deciders.rs` 1030-2303 | knot: calls every decider through `TABLE` (583) |
| Goal interface: `Goal`, `Answer`, `Proof`, `Failure`, `Refutation`, `Within` | `deciders.rs` 115-1030 | knot only through `Goal::part_asked` (750) |
| Proof by cases | `cases.rs` 1199 | knot (driver step) |
| Arithmetic: reading held open, the decider | `decided.rs` 893, `held.rs` 484 | knot with equality (Nelson-Oppen) |
| Congruence closure: reading, rounds, exchange, proof, refutation | `equality.rs` 4778 | 21 in knot, plus its own interning knot of 11 |
| Rules with a condition (E-matching) | `conditional.rs` 660 | knot with equality |
| Facts of tokens | `token_facts.rs` 566 | below, cycle with equality's `Reader` |
| Full/Filled, Valid/Kept/Bounded, judgments, disjunction | `contents.rs` 785, `valid.rs` 1884, `judgment.rs` 250, `disjunction.rs` 473 | knot only through `Goal::part` |
| Operations as fields of instances | `decisions.rs` 793 | below; uses `Searching` only through deref |
| Simplex, closure, certificate cut | `luminus_decide` 3752 | no knot; depends on `luminus_rules` for one function, `reach` |
| Unification and waking | asking `unify.rs` 1-1097, `woken.rs`, `heads.rs` 445-697 | asking's knot (22): solving wakes steps that unify |
| Index of the scope: hypotheses, tokens in scope, facts of a head | `unify.rs` 1098-2463 | above |
| Loop heads | `heads.rs` rest | above |
| Member by role | asking `library.rs` 257, state `roles.rs` 337-433 | beside; 12 copies and about 10 hand comparisons outside |
| Request readers, addresses, logs | asking `token_requests.rs`, `addresses.rs`, `log_entries.rs` | above |
| Drivers of telescopes and parts | `function_drivers.rs`, `parts.rs`, `operands.rs` | beside |
| Checker-only readers | `crossing.rs`, `actions.rs` | one user each, in `luminus_checker` |
| Calls written: given last, the call driver, fuel, casts | tokens `lib.rs` 269-650, `called.rs`, `checked.rs`, `fuel.rs`, `proof_casts.rs` | knot via `checked::steps -> search_call` |
| Search for a token | tokens `lib.rs` 652-1435, `request.rs`, `address.rs`, `relation.rs`, `facts.rs` | knot |
| Moves, cut and mend | `moves.rs`, `sliced.rs`, `reinterpreted.rs`, `mend.rs`, `pieces.rs`, `viewed.rs`, `frozen.rs`, `divided.rs`, `cases.rs` | knot; mend/pieces is its own 17-item core |
| Stages and waiting requests | `stages.rs` 1493, `waiting.rs` 1190 | knot via `stages::staged -> token` |

What the counts show, by `knotlist.py`, `fileedges.py` and `cutedge.py` (all in `/tmp/luminus-design/search/`):
- The search's knot is one recursion, not a tangle. Every decider reaches the driver only through `Goal::part*` or `quietly`; I printed every such edge and there are four. Cutting them leaves knots of 11 (equality's interning), 7 (driver with cases) and 4 (`valid` on itself).
- Tokens is the same shape with two edges. Removing `checked::steps -> search_call` and `stages::staged -> token` leaves 17 (cut and mend: address, sliced, reinterpreted, mend, pieces, viewed, lib), 6, 5 and 5.
- The architecture's sentence that the deciders are "each in the module of what it decides" is true by file. They are in one cycle only because the driver names them and they name the driver back.

## 3. The target

Crates, lowest first. Lines are file sums, minus or plus the ranges moved.

- **`luminus_decide`** (kept, 3,750). The untrusted solvers: simplex, closure, the certificate cut. It depends on `luminus_terms`, `luminus_structures` and `luminus_work` (for `certificate::reach`), no longer on `luminus_rules`.
- **`luminus_checker_asking`** (kept, about 8,200). What the checker asks where the walk stands: unification and what woke, the index of the scope, loop heads, the table of instances, and the members the library plays. It depends on what it does today.
  ```
  src/ layer.rs  unify.rs  woken.rs  where_it_stands.rs  scope.rs  loop_heads.rs  shapes.rs
       library.rs            (the one home of a member by role; + lemma, reflexive from search)
       instances/ table.rs (instances.rs)  operations.rs (search decisions.rs)  views.rs
       requests/  token_requests.rs  addresses.rs  log_entries.rs
       drivers/   function_drivers.rs  parts.rs  operands.rs
  ```
  `crossing.rs` and `actions.rs` go up to `luminus_checker`, their one user.
- **`luminus_proof_goals`** (new, about 1,600). What a decider is given and answers: the layer `Searching`, `Goal`, `Answer`, `Proof`, `Failure` with the three messages it makes late (`Counterexample`, `NotEqual`, `Judged`), `Within`, `Split`, `Kept`, `Failing`, the readers of cases (`case_bound`, `inverse`, `waited_variable`), and the door `Driver`. It depends on asking and below.
- **`luminus_decided_theories`** (new, about 7,200). Arithmetic and decided equality combined, with the rules with a condition and the facts of tokens. It depends on goals and decide.
  ```
  src/ arithmetic/ held.rs  decider.rs (decided.rs)
       equality/   mod.rs (goal, Reader, equal, closure)  reading.rs (intern..arguments_cast, 2197-3338)
                   rounds.rs (reduced, stepped, lemmas, read_scope, constructed, 660-1273)
                   exchange.rs (search, Exchange, numbers_equal/apart)  given.rs (1950-2196)
                   proof.rs (3439-4177)  refutation.rs (4178-4753)
       conditional.rs  token_facts.rs
  ```
- **`luminus_library_propositions`** (new, about 3,250). The deciders of the library's propositions about values and memory: `contents.rs`, `valid.rs`, `judgment.rs`, `disjunction.rs`. It depends on goals and on the theories (9 pairs: `constructed`, `closed_goal`).
- **`luminus_checker_search`** (kept name, about 2,350). The one driver: `driver.rs` (run, proved, asked, at_head, quietly, decide, contradiction, one constructor), `table.rs` (`TABLE`, `DECIDED`, `DRIVER`), `cases.rs` (split). It is the only crate that names every decider.
- **`luminus_checker_tokens`** (kept, 17,100). The module tree changes; the crate does not:
  ```
  src/ lib.rs (doc and modules only)  layer.rs
       call/   mod.rs (CallInWork, given_last..found_for_last)  called.rs  checked.rs  fuel.rs  proof_casts.rs
       front/  in_front.rs
       search/ mod.rs (search_call..chosen)  request.rs  address.rs  relation.rs  facts.rs
               contradiction.rs (lib 1435-1554)  opened.rs (lib 1555-1755)  errors.rs  motives.rs
       moves/  moves.rs  sliced.rs  reinterpreted.rs  divided.rs  frozen.rs  cases.rs
               mend/ mend.rs  pieces.rs  viewed.rs
       waits/  waiting.rs  stages.rs
  ```
  `mend/` is the 17-item core. `mend.rs` and `pieces.rs` changed together in 7 fixes, and the two took 19 fixes in 1,689 lines (`history.md`:385, 396, 407, 450).

## 4. Before and after

**The door of the search.** Today, `luminus_checker_search/src/deciders.rs:780-794`, inside `Goal::part_asked`:

```rust
let (at_head, decider) = at_head(check, type_)?;
let part = self.branch(at_head, within);
Ok::<_, luminus_checker_state::checker::Stop>(match whole {
    Whole::Driver => proved(check, &part, decider, When::Quietly)?.answer,
    Whole::Procedures => asked(check, &part, decider)?,
})
```

After. In `luminus_proof_goals/src/driver.rs`:

```rust
/// What a decider asks of the one driver above it: the only way back up.
/// Set once where the layer is made (`luminus_checker`, `definition.rs`).
#[derive(Clone, Copy)]
pub struct Driver {
    /// A part of a goal, its binders already opened: by the driver or the procedures alone.
    pub part: fn(&mut Searching<'_>, &Goal<'_>, Value, Within, Whole) -> Stopping<Answer>,
    /// A goal of arithmetic decided quietly from hypotheses alone (`equality`, `numbers_equal`).
    pub from_hypotheses: fn(&mut Searching<'_>, Value, &[(Value, Value)]) -> Stopping<Quietly>,
}
```

In `goal.rs`, the same place: `(check.driver().part)(check, self, type_, within, whole)`. In `luminus_checker_search/src/table.rs`:

```rust
const TABLE: &[(Role, Decider)] = &[
    (Role::Equal, luminus_decided_theories::equality::equal),
    (Role::Valid, luminus_library_propositions::valid::valid),
    // … one line per decider, as today
];
pub const DRIVER: Driver = Driver { part: driver::part, from_hypotheses: driver::from_hypotheses };
```

`driver::part` is the five lines above, moved. `definition.rs:299` becomes `Searching::new(asking, luminus_checker_search::table::DRIVER)`. A new decider is a module that names only `luminus_proof_goals`, plus one line in `TABLE`. If it makes its message late, it also adds a variant to `Said`.

**A member by role.** Today there are three spellings of one rule:

```rust
// luminus_checker_search/src/equality.rs:343
let Some((block, member)) = check.state.role(Role::Empty) else { return Ok(None); };
let import = check.rules.import(block, member);
Ok(Some(luminus_checker_asking::unify::applied(check, Callee::Member(import), &[])?.0))
// luminus_checker_tokens/src/moves.rs:452, memory_value: the same, token for token
// luminus_checker_search/src/valid.rs:239-243, a hand comparison
if asked.member != valid || !asked.block.is_some_and(|asked| Arc::ptr_eq(asked, block)) || …
```

A role that is not played comes out as `Wrong::malformed()`, which is LUS9003 (`valid.rs:255`, `only_constructor`).

After. In `luminus_checker_state/src/roles.rs`:

```rust
/// The declaration that plays a role in this run. Only the readers of the
/// library open it (`luminus_checker_asking`, `library.rs`).
#[derive(Clone, Copy)]
pub struct Played<'s> { block: &'s Arc<Block>, member: Member }
impl<'s> CheckerState<'s> { pub fn role(&mut self, role: Role) -> Option<Played<'s>> { … } }
impl Played<'_> {
    pub fn is(self, block: &Arc<Block>, member: Member) -> bool { … }   // `plays`, once
    pub fn imported(self, check: &mut Checker<'_>) -> Target { … }
}
```

In `luminus_checker_asking/src/library.rs`:

```rust
/// A role a form of the language needs: LUS1004 naming the form where none plays it.
pub fn applied(check: &mut Asking<'_>, role: Role, arguments: &[Value],
               form: &'static str, at: impl Where) -> Stopping<Applied>;
/// A role a search offers where it is played: none is an answer, not an error.
pub fn applied_if_played(check: &mut Asking<'_>, role: Role, arguments: &[Value])
               -> Stopping<Option<Applied>>;
pub struct Applied { pub value: Value, pub type_: Value }
```

`empty_type` becomes `library::applied_if_played(check, Role::Empty, &[])`. `only_constructor` becomes `library::applied(check, Role::Valid, &[], "a goal of `Valid`", goal.at())`. `Played` has no public field, so the `member == … && Arc::ptr_eq` copies can no longer be written. `state.role(..)` is called directly at 48 places outside `library.rs` today; it gives nothing those places can use except to pass it on.

**The search's dependency on the rules.** `luminus_decide/src/search.rs:609` calls `luminus_rules::reach`, which is a re-export of `luminus_work::certificate::reach` (`luminus_rules/src/lib.rs:150`). After, it calls `luminus_work::certificate::reach`, and `Cargo.toml` names `luminus_work` in place of `luminus_rules`. The test `tests/search.rs:8` does the same for `refutes`.

## 5. What gets better, in counts

| Measure | Today | After | How |
|---|---|---|---|
| Search: largest item knot | 82 | 11 (equality's interning) | `cutset.py` with the 4 door edges removed |
| Search: crates | 1, 13 modules in one cycle | 4, crate cycle only through the door (6 + 5 pairs) | `propose.py final.txt` → `final.md` |
| Items that must become `pub` | — | 143 (cost) | `final.md` |
| What names every decider | `deciders.rs`, inside the cycle | `table.rs`, at the top, nothing names it back | read |
| Largest file of the search | `equality.rs` 4,778 | about 1,140 (`equality/reading.rs`) | line ranges |
| `luminus_decide`'s dependency closure | 10 crates, 114,758 lines | 5 crates, 34,171 lines | Cargo.toml walk |
| Tokens: largest item knot | 102 | 102 (17 two edges away) | `cutset.py` |
| Tokens `lib.rs` | 1,755 lines, 52 items | doc and modules only | read |
| Copies of a member applied | 12 | 0 | `duplicates.md`:219-233 |
| Hand comparisons with a role's former | about 10 | 0 (cannot be written) | `duplicates.md`:235-245 |
| Readers that say LUS9003 for a missing role | 49 | 0 (LUS1004 or an answer) | `refusals.md`:108, 175 |
| `drain_since` | 2 copies | 1, in state | `woken.rs:66`, `stages.rs:59` |

Before you rely on these: an edge through a function pointer or a trait is not in the item graph. So "82 to 11" is the size of the knot *as written*. The recursion still exists at run time; it now passes through one named field. `propose.py` keeps the `From` impls of `Failure` and `Answer` with the module, because I could not name them in an assignment. Its two "refused" impls are those two, and they move with their types.

## 6. What it costs to run

- **The door.** One indirect call per part asked (`Goal::part*`) and per quiet question the closure asks the arithmetic, where today the call is direct. Each decider is already reached through a function pointer from `TABLE`, so a part goes from one indirect call to two. A part runs `nested` (a mark of every layer), a `kind`, and a reading of the goal's head, so the added call is a few instructions against thousands. It adds no allocation, no `dyn` and no `RefCell`. `Searching` grows by 16 bytes, two `fn` pointers. I have not measured this; it is the one cost to watch.
- **The library.** `applied` does what the copies do: one lookup, one import, one `applied`. The LUS1004 branch runs only where today's code would say LUS9003.
- **`Played`** is two words and `Copy`, which is what `(&Arc<Block>, Member)` is today.
- **Moves of files and crates** change no code on any path. `decisions.rs`, `lemma` and `reflexive` change their parameter from `&mut Searching` to `&mut Asking`; the 46 pairs this touches are all the type and its `Deref` (`pairs.py final.txt luminus_checker_asking luminus_proof_goals`). Deref coercion keeps every caller as it is.

## 7. The moves in order

1. **Mechanical.** `luminus_decide` names `luminus_work` in place of `luminus_rules`. `crossing.rs` and `actions.rs` move to `luminus_checker`.
2. **Mechanical, within crates.** Split `unify.rs` into `unify.rs` and `scope.rs` at line 1098, and `heads.rs` into `where_it_stands.rs` (445-697) and `loop_heads.rs`. Split `equality.rs` into `equality/` along the ranges in section 3. Empty tokens' `lib.rs` into `call/`, `search/`, `moves/`, `waits/`, `front/`.
3. **Mechanical.** `decisions.rs` goes to `asking/instances/operations.rs`, and `lemma` and `reflexive` go to `asking/library.rs`, with the parameter changed to `Asking`.
4. **One crate still.** Split `deciders.rs` into `goal.rs`, `driver.rs` and `table.rs`, and add `Driver` to `Searching`. Behaviour is the same; the suites check it.
5. **The split** into `luminus_proof_goals`, `luminus_decided_theories`, `luminus_library_propositions` and `luminus_checker_search`, as in `final.txt` (0 cycles but the door; 143 items made `pub`).
6. **`Played` and `library::applied`/`applied_if_played`.** Replace the 12 copies and the hand comparisons. Each caller keeps its present reading, with `applied_if_played` where it answers `None` today.
7. **A fix by the text, not a move.** Sort the 49 readers into "needed" (LUS1004) and "offered". Test it with a root `std` that lacks one role (`language/library.md`:82-84).
8. One `drain_since` in `luminus_checker_state`, generic over the layer and its `TakenUpBy`.

## 8. What I rejected

- **A crate per decider.** Equality and arithmetic call each other (`equality.rs -> decided::arithmetic`, `decided.rs -> equality::of_atoms`): Nelson-Oppen is one procedure.
- **A generic `D: Driver`.** It costs nothing to run, but every decider would then be instantiated in the top crate, so an edit to a decider rebuilds the top.
- **`Box<dyn>` in place of the closed `Said`.** It allocates on every refutation, and quiet questions refute often (`deciders.rs:265-274`).
- **Registering deciders by `inventory` or `linkme`.** That is an outside library, and one line per decider is enough.
- **Splitting tokens into two crates now.** At my best attempt, 25 pairs still go up (`tokens_v4.txt`), because the waits write the moves found: `waiting::moves_answered -> answered`, `taken_from -> content_taken`.
- **Request readers and addresses as their own crate.** That makes 54 upward pairs, because the scope index (`unify::Hypotheses`) and the loop heads are built of them and are fields of the `Asking` layer.
- **A crate of its own for the library.** `library_value` calls `unify::applied`, and the loop heads read `library_value` and `views`, so the library would sit in a cycle with asking (6 pairs).
- **Moving the certificate check out of `luminus_work`** into a crate of its own. It measures clean (`certificate.md`) but buys little over step 1.

## 9. What I could not settle

- **Tokens as two crates.** It is settled by reading `waiting.rs`. If a wait's writing of the moves it found can be a function the search hands it, the way `Driver` works, the 25 pairs fall to the two door edges.
- **"Needed" or "offered" for each of the 49 readers.** For example, are `lemmas` (`equality.rs:1069`) needed by a hole of `Equal`? `library.md` decides it reader by reader, with a program for each class.
- **The cost of the door, and the build gain of four crates.** Settle them by counting instructions on a suite that decides many holes, and by rustc's instruction count to rebuild after an edit to `equality/`.
- **Whether `Said` should stay closed.** A decider that makes its message late adds a variant in `luminus_proof_goals`.
- **The waits.** The 26 wait fixes lie mostly in `waits/` and `call/`. This design names them and leaves them where they are; the waits design is a separate one.

## 10. Claims

1. `TABLE` of `(Role, Decider)` with `Decider = fn(&mut Searching, &Goal) -> Stopping<Answer>` is at `luminus_checker_search/src/deciders.rs:580-599`.
2. `Goal::part_asked` calls `at_head`, `proved` and `asked` directly (`deciders.rs:780-794`).
3. Deciders reach driver items only through `Goal::part_asked` and `decided::from_given -> quietly`. Run `python3 /tmp/luminus-design/search/cutset.py luminus_checker_search "deciders::Goal::<'_>::part_asked => deciders::proved" "deciders::Goal::<'_>::part_asked => deciders::asked" "deciders::Goal::<'_>::part_asked => deciders::at_head" "decided::from_given => deciders::quietly"`, which gives 11, 7, 4, 2.
4. Tokens' knot falls from 102 to 17 without `checked::steps -> search_call` and `stages::staged -> stages::token`: `cutset.py luminus_checker_tokens 'checked::steps => search_call' 'stages::staged => stages::token'`.
5. `python3 tools/structure/propose.py /tmp/luminus-design/search/final.txt` reports a single cycle, cut at 57 pairs: 46 are `Searching` in the signatures of `decisions`/`lemma`/`reflexive` (step 3), and 6 + 5 are the door.
6. `luminus_decide` uses `luminus_rules` only for `reach` (`luminus_decide/src/search.rs:609, 833`) and `refutes` in tests (`tests/search.rs:8`). Both are re-exports (`luminus_rules/src/lib.rs:150`).
7. `memory_value` (`luminus_checker_tokens/src/moves.rs:452`) and `empty_type` (`luminus_checker_search/src/equality.rs:343`) repeat `library_value` (`luminus_checker_asking/src/library.rs:26`).
8. `only_constructor` turns a role that is not played into `Wrong::malformed()` (`luminus_checker_search/src/valid.rs:252-255`). `library.md`:82-84 says LUS1004.
9. Equality and arithmetic are mutually recursive: `fileedges.py luminus_checker_search` shows `decided.rs -> equality.rs` (of_atoms) and `equality.rs -> decided.rs` (arithmetic, from_given).
10. A move of tokens into two crates leaves 25 upward pairs: `python3 /tmp/luminus-design/search/pairs.py /tmp/luminus-design/search/tokens_v4.txt luminus_checker_tokens luminus_token_search`.

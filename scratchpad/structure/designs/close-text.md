# What only the text decides: which unknowns count, `former_of`, a member by role

## 1. Bottom line

All three are closed by reading the text. One of them changes verdicts, and a run of the built compiler shows it.
(1) Which unknowns count is one question for every reader that compares: does the answer depend on how the unknown is solved. By the text it does not for an unknown whose type has one value, propositions included. So the one reader is conversion's `compared_unknown`. Asking's `holds_unknown` is a narrower copy of it and conversion's `holds_unknown` a wider one. A second, named question, "is anything left unfixed", is kept for LUS2002 alone.
(2) `former_of` and `known_member_of` cannot give different verdicts. The one head where they read differently is an unknown of erased class, and there `Rep(layout(T))` is `Unit`, a proposition, so no comparison can tell the two answers apart. This is shown by a program.
(3) Of the 49 readers, 19 are forms the text makes need the role (LUS1004 owed, today LUS9003, shown on `part_half`). 19 are already proved played by what the caller holds (a type carries it). 10 are not role readers. 1 is mixed. No reader among the 49 has a role that is merely offered.

## 2. The question, and why it was left open

`copies.md` §4, `history.md` lines 53 and 496-519, `duplicates.md` point 4 and `refusals.md` (the role family) each stopped at "the text has to be read". The studies counted code and did not quote `language/`. No test runs a root `std` without a role, and none tells the walkers apart.

## 3. What the code does today (read)

**Unknowns.** All of these walk `unknowns_held` (`luminus_conversion/src/mentions.rs:252`):
- `Converting::holds_unknown` (`mentions.rs:197`) counts every unknown with no solution. It is called from `is_closed` (`:172`) and from 10 checker sites: `called.rs:440,481`, `proof_casts.rs:752`, `luminus_checker_tokens/src/lib.rs:1544`, `pieces.rs:881`, `dependents.rs:130,178`, `decided.rs:545`, `equality.rs:457,2040`.
- `compared_unknown` (`mentions.rs:231`) leaves out an unknown whose type is a proposition or `one_value_type`. Its callers are `keys.rs:28` and, through `holds_compared_unknown`, `proof_casts.rs:642`.
- Asking's `holds_unknown` / `holds_unknown_besides` (`token_requests.rs:288,294`) leave out a proposition only. They are called from `is_open` (`:277`), the matching at `:387,:410`, `given_last_in` (`:639`) and `waits_for_its_statement` (`:682`).

**`former_of`** (`rep.rs:131`) reads `weak_head(..).as_it_stands()`. `known_member_of` (`known.rs:584`) is given a `Settled` head by `known_member`. In `rep_of` (`rep.rs:155`), `layout_node(laid)` is read before `former_of`. `laid_here` (`layout.rs:633`) is stuck at `Value::Unknown` and wherever `in_program` is not known (`:644-647`, `:672-680`). The exception is an erased type, which gets `laid_empty` (`:597`): `Record { fields: Erased{End} }`.

**Roles.** `library_value` (`library.rs:25`) answers `None` where `state.role` has nothing played below the statement in work. 49 sites (`/tmp/luminus-design/close-refusals/role.txt`) turn a `None` into `Wrong::malformed()`. `library`/`missing` (`library.rs:41,56`) already say LUS1004 for the forms that pass a node.

## 4. What others do

I read no outside source this round. The three questions are questions of what `language/` says, and the verdicts rest on its text alone. The following is recalled, not read:
- Lean 4 keeps "does it hold a metavariable" (`hasMVar`) apart from proof irrelevance, which it applies in `isDefEq` (`isDefEqProofIrrel`). **Taken:** the split into "left unfixed" and "read by a comparison".
- rustc's `require_lang_item` reports a missing lang item at the span that needs it. That is the text's "naming the form", and `role_table.rs:1-20` already cites rustc's lang items.

Checking either one means reading `reference/repos/lean4/src/Lean/Meta/ExprDefEq.lean` and rustc's `lang_items.rs`. Neither can change a verdict here.

## 5. The design

### Verdict 1: which unknowns count

The text gives three things:
- `syntax.md` Unification: "What reads an unknown not fixed yet waits for it, and is read once it is fixed."
- `theory.md` Eta/Propositions: "Having one value is one property of a type … read the same wherever it is asked", and "Two proofs of one proposition convert". Also `syntax.md` Unification rule: "An equation at a type of one value (a claim, a token whose former states `OneValue`, a constructor of a type with no other and no field, or a tuple of those) is dropped".
- `proofs.md` One value: "A proposition, a token and a function type into a type of one value have one value too … two of their values are one".

So an unknown of a one-value type is never *read* by a comparison. No answer of a token can fix it either. `tokens.md`, Where the search runs, says a request that mentions an unknown "waits for the end of its statement. There it is answered where exactly one token … answers it, and that answer fixes the unknown … Where … nothing fixes the unknown, it is LUS2002". Read literally for a proof unknown, that sentence would make every such wait end in LUS2002, because unification drops the equation that would fix it. The text is consistent only if "an unknown" there is an unknown that is read.

The question of each caller, by the text:

| Caller | Question asked | Reader by the text |
|---|---|---|
| `is_open`, `:387/:410`, `given_last_in`, `waits_for_its_statement` | can the token found fix it / does the match depend on it | read |
| `called.rs:440`, `pieces.rs:881`, `lib.rs:1544`, `called.rs:481` | is the proposition answered where it stands (`syntax.md`, A proposition left out: "where its type holds an unknown … the one taken fixes the unknown") | read |
| `equality.rs:457,2040`, `decided.rs:545` | may a decider use this hypothesis or value | read |
| `proof_casts.rs:642,752`, `keys.rs:28` | does a comparison or a lasting choice depend on it | read |
| `dependents.rs:130,178` | may this value come to name a local that a cast rewrites | read (conversion skips proofs, so a proof that names it changes no comparison) |
| `is_closed` | "a closed value, which conversion alone compares" | read |
| end of definition (LUS2002), `unknown_held` | is anything left unfixed | **left**, a second question |

So there is one reader, `unknowns_read` / `unknown_read`, which is today's `compared_unknown`. There is a second, named one, `unknown_left`, which is today's `unknown_held`, for LUS2002 only.

Asking's copy treats only propositions as one-value. It differs from `compared_unknown` on an unknown of a token type, or of a function type into one value, inside a request argument. `proofs.md` says a hole of a constructor-built one-value type "is that value", which is why that hole kind never reaches the walk. Conversion's `holds_unknown` differs on every proof unknown whose proposition still waits.

```rust
// luminus_conversion/src/mentions.rs: the one reader
/// The unknowns a value holds that a comparison reads: none of a type of
/// one value (theory.md, Eta and Propositions). O(the value), and the
/// class and the walk of `OneValue` for each unknown held.
pub fn unknown_read(&mut self, value: Value, besides: &[Unknown]) -> Result<Option<Unknown>, Wrong>;
/// An unknown left unfixed at all, proofs included: what the end of a
/// definition says LUS2002 of. O(the value).
pub fn unknown_left(&mut self, value: Value) -> Result<Option<Unknown>, Wrong>;
```

`holds_unknown` (both copies), `holds_unknown_besides` and `holds_compared_unknown` go away.

### Verdict 2: `former_of` against `known_member_of`

`rep_of` reads the layout first. The layout is stuck at any unknown head (`layout.rs:644-680`) except one whose class is known to be erased. There `laid_empty` gives a record of no field with bytes. Then `former_of(?u)` reads "tuple" and `record_rep` gives the empty chain. If `?u` is later solved to a ghost `type` of several constructors and the value is no constructor, the code gets stuck. This also matches `memory.md`, Layout: "computes `rep` where `layout` computes and the value is a constructor".

The two readings therefore differ only at a type whose `Rep(layout(T))` is `Unit`, and `Unit` is `proposition type` (`prelude.lus:34`). Any two values of it convert before either is opened (`theory.md`, Propositions; `mentions.rs:205-212`). So no comparison can tell them apart.

Shown on the built compiler (`close-text/probe/rep_ghost.lus`, accepted, exit 0):

```
at_variable = function (G: ghost Type, v: G) -> Equal(rep(value = v), Unit.()) { .Reflexivity };
at_two = function (v: Two) -> Equal(rep(value = v), Unit.()) { .Reflexivity };   // Two: ghost, two constructors
```

There is no verdict to fix. The change is structural only. `former_of` becomes `known_member_of`'s reading of a settled head, the one argument-collecting loop of `duplicates.md` move 7. `rep_of` then waits on `?u` (`Refusal::Stuck`) and no longer computes an answer that its later solution would contradict. That is the rule "what reads an unknown waits", kept in one place.

### Verdict 3: the 49, one line each

The kinds: **N**, the text makes the role needed by a form, so LUS1004 naming the form. **P**, the caller already holds a value of the role, or of a role whose checked type names it ("one of them that no declaration plays before it is LUS1004 there", `library.md`), so a type carries it. **X**, not a role reader (`role.txt` matched `malformed` near a role). **O**, offered: none occurs in the 49. Offered roles exist elsewhere (`frozen.rs:77`, `role_value`).

| # | Site | Role | Kind | Form named, or what proves it |
|---|---|---|---|---|
| 1 | checker/cells.rs:659 | Pointer | P | the cell's address type, read as `Known` Address |
| 2 | checker/expected_types.rs:297 | – | X | a name in a role's text that is no role: agreement of `roles!` |
| 3 | checker/expected_types.rs:307 | any | X | already LUS1004 via `reading.missing` (`roles.rs:179`) |
| 4 | checker/measure.rs:580 | Accessible | N | "a measure of termination" |
| 5 | checker/measure.rs:1252 | – | X | measured binder |
| 6 | checker/meetings.rs:1647 | Empty | N | "a meeting no value reaches" (tokens.md, Where the hypotheses contradict) |
| 7 | checker/refreezing.rs:36 | Freezable | P | the `Thawed` came from that instance (`frozen.rs`) |
| 8 | checker/refreezing.rs:42 | Freezable.freeze | P | shape checked at the attribute (LUS1015) |
| 9 | checker/starts.rs:295 | Access | P | part read off an access in scope |
| 10 | asking/addresses.rs:206 | natural_sum | N | "a cut or mend of an array" (callers `sliced.rs:450…1149`) |
| 11 | asking/heads.rs:737 | Full | N | "a content read as a value" |
| 12 | asking/library.rs:83 | any | P | `role_in_scope` just checked |
| 13 | asking/library.rs:240 | Byte | P | `Reinterpretable` / bytes callers; its type names `Byte` |
| 14 | asking/library.rs:242 | Array | P | as 13 |
| 15 | asking/library.rs:248 | Content | P | `Sliceable`/`Reinterpretable` types name `Content` |
| 16 | asking/library.rs:256 | replicate | N | "an empty array's cells" (`moves.rs:705`, `reinterpreted.rs:435`) |
| 17 | search/contents.rs:665 | FilledCells | N | "the decider of `Filled`" |
| 18 | search/valid.rs:250 | Valid | P | both callers matched `Valid` (verifier) |
| 19 | search/valid.rs:890 | layout | N | "a reinterpretation" |
| 20 | search/valid.rs:897 | Valid | P | `Reinterpretable`'s type names `Valid` (`role_table.rs:322`) |
| 21 | search/valid.rs:903 | size_of | N | "a reinterpretation" |
| 22 | tokens/address.rs:767 | Content | P | the access's content type; `:306` already built `.Initialized` |
| 23 | tokens/checked.rs:642 | Pointer | P | `check.pointed` just read it |
| 24 | tokens/frozen.rs:79 | – | X | type of a fact |
| 25 | tokens/fuel.rs:246 | EveryNaturalIsAccessible, pairs | N | "a measure of termination" |
| 26 | tokens/lib.rs:1050 | part_half | N | "several open requests at one token" (tokens.md, What a request takes): **run** |
| 27 | tokens/pieces.rs:125 | Pointer | P | address of a record in hand |
| 28 | tokens/pieces.rs:146 | Pointer | P | as 27 |
| 29 | tokens/pieces.rs:165 | Shell | N | "a cut of a token" (tokens.md, Cutting and mending) |
| 30 | tokens/pieces.rs:170 | Natural | N | as 29 |
| 31 | tokens/pieces.rs:212 | Shelled | N | "a cut or a mend" |
| 32 | tokens/pieces.rs:260 | part_product | N | "a cut of a `tracked` field" |
| 33 | tokens/pieces.rs:291 | Natural | N | as 29 |
| 34 | tokens/reinterpreted.rs:125 | NaturalLessOrEqual | N | "a reinterpretation" |
| 35 | tokens/reinterpreted.rs:145 | retype | N | as 34 |
| 36 | tokens/reinterpreted.rs:255 | bytes_of | N | as 34 |
| 37 | tokens/reinterpreted.rs:257 | Byte | P | `Reinterpretable` names it |
| 38 | tokens/reinterpreted.rs:264 | at_offset | N | as 34 |
| 39 | tokens/reinterpreted.rs:269 | – | X | the request has address and part |
| 40 | tokens/reinterpreted.rs:272 | – | X | `read` of a piece |
| 41 | tokens/reinterpreted.rs:282 | Access | P | the bytes held are an access |
| 42 | tokens/reinterpreted.rs:284 | – | X | `read` of a type built |
| 43 | tokens/relation.rs:568 | truncated_difference | P | `Sliceable`'s type names it |
| 44 | tokens/sliced.rs:1038 | 9 roles | mixed | take, drop, content_at, Content, List, truncated_difference, replicate: P by `Sliceable`; append, update: N, "a write or mend of an array" |
| 45 | tokens/stages.rs:202 | – | X | a `Purpose` match |
| 46 | tokens/stages.rs:1466 | – | X | as 45 |
| 47 | tokens/viewed.rs:62 | Access | P | held is an access |
| 48 | tokens/viewed.rs:142 | Access | P | as 47 |
| 49 | tokens/waiting.rs:1015 | – | X | reserved local |

How each line was read: I read every site with its enclosing function (`close-text/contexts.txt`). P rests on what the caller holds or on the role table's type text (`role_table.rs` rows 295-607). For 13-15, 19-21 and 34-38 I read the callers' file, not each call path.

**The one home** follows the three kinds:

```rust
// luminus_checker_state/src/roles.rs: made only here, by the one lookup that logs `roles_read`
#[derive(Clone, Copy)]
pub struct Played<'s> { at: PlayedAt<'s>, member: Member }
#[derive(Clone, Copy)]
enum PlayedAt<'s> { Below(&'s Arc<Block>), InWork }
impl PartialEq/Eq/Hash for Played  // by (Arc::as_ptr or InWork, member): the one spelling of identity (instances.rs:85,397,418)
impl CheckerState<'s> { fn played(&mut self, role: Role) -> Option<Played<'s>> } // role() and role_in_work() as one
impl<'s> Played<'s> {
    pub fn member(self) -> Member;
    pub fn constructors(self, state: &CheckerState<'s>) -> Option<&[Member]>;      // only_constructor
    pub fn named(self, state: &mut CheckerState<'s>, other: Role) -> Played<'s>;    // total: debug_assert the row names `other`
}
// luminus_checker_asking/src/library.rs
pub fn needed(check: &mut Asking<'_>, role: Role, at: Node, form: &'static str) -> Stopping<Played<'_>>; // N: LUS1004 by `missing`
pub fn offered(check: &mut Asking<'_>, role: Role) -> Option<Played<'_>>;                             // O
pub fn applied(check: &mut Asking<'_>, played: Played<'_>, arguments: &[Value]) -> Stopping<Value>;     // total
```

`named` needs `Role::names(self) -> &'static [Role]`. `roles!` writes it from the `known(…)` bindings and the names in the type text, which `expected_types.rs` already resolves (line 297's agreement moves there).

## 6. Before and after

`luminus_checker_tokens/src/lib.rs:1050`, an N site:
```rust
// before
let Some(half) = memory_value(check, Role::PartHalf, &[has])? else { return Err(Wrong::malformed().into()); };
// after
let half_of = library::needed(check, Role::PartHalf, node, "several open requests at one token")?;
let half = library::applied(check, half_of, &[has])?;
```
`luminus_checker_search/src/valid.rs:250`, a P site (as the verifier gave it): `only_constructor(check, valid: Played)` reads `valid.constructors(&check.state)`, and the `?` on `malformed` goes away.
`token_requests.rs:288-310`: `holds_unknown_besides(check, v, b)` becomes `check.unknown_read(v, b)?.is_some()`. The loop over `entry_type`/`is_proposition` is deleted.

## 7. What is refused after that is accepted today

- **Fix, kept apart (roles).** For the 19 N sites, a run whose root `std` lacks the role says LUS1004 at the form, not LUS9003. Shown on the built compiler: `close-text/std-nohalf` (library with `#[role(part_half)]` removed, `memory.lus:227`) and `close-text/probe/halves.lus` (two lines of `tests/tokens/three_open_requests.lus`) give `error[LUS9003] … luminus_checker_tokens/src/lib.rs:1050` at line 18. The real `library/` gives exit 0. The pinning test is a `luminus_cli/tests/command.rs` test that copies `library/` as `a_run_is_for_its_target_and_std_target_names_it` does, removes that attribute, and asserts LUS1004 on the probe. Where a role is named by another role's type, the run is already LUS1004 at the library: removing `Empty` gives LUS1004 at `Equal`'s attribute and "`inner` rests on this definition, which did not stand" (`close-text/std-noempty`). No fix of `history.md` is of this family. It is the untested row of `refusals.md`, "0 (untested)".
- **Unknowns.** Switching asking to `unknown_read` changes no verdict I can construct: the only new case is an unknown of a token or function-into-one-value type standing inside a request argument. Switching the 10 checker sites may change verdicts where a proof unknown whose proposition waits stands in a proposition or a hypothesis. Today such a proposition waits for the end of its statement (`called.rs:440`), and decided equality skips such a hypothesis (`equality.rs:457`). This is the family of `bb8eec506`, which by `history.md` is one of the copies that disagreed. I did not build a program that tells them apart (§10).
- **`former_of`.** Nothing.

## 8. Cost

- Roles: one `Option` check moves from the caller into `needed`, and nothing is added on a hot path. `Played` is two words plus a tag, `Copy`, the same as `(&Arc<Block>, Member)` today.
- `unknown_read` against conversion's `holds_unknown`: equal for a value with no unknown, which is one walk either way. For each unknown held it adds `entry_type`, the class read and, for a non-proposition, the `OneValue` walk (`mentions.rs:231-238`). Against asking's copy it adds only the `OneValue` walk for non-propositions. I counted no calls: no cargo run was allowed.

## 9. The moves in order

1. Add `Role::names` to `roles!` and move the agreement at `expected_types.rs:297` there. No verdict changes.
2. Add `Played` with `played()` covering both below and in work, and hash by it in `instances.rs`. Route the 19 P sites through it, so their `malformed` branches go away. No verdict changes.
3. Add `needed`/`applied` and route the 19 N sites and the N half of `sliced.rs:1038`. This is the fix: with the `command.rs` test, LUS9003 becomes LUS1004.
4. Rename `compared_unknown` to `unknown_read` with `besides`, and make asking call it. Delete asking's two functions. Run the `tokens/` folder.
5. Switch the 10 checker sites one commit each, each with the folder it touches. Any change of mark is a fix, kept apart.
6. `former_of` reads a settled head through `known_member_of`'s argument loop. No verdict changes.

## 10. What stays open

- **Whether move 5 changes a verdict.** Experiment, under a day: write a callee `f(n: u64, m: u64 = _, fits: n < m = _, b: B(n, m, fits) = _)` with `B` an external `-> proposition Type` and a hypothesis `B(1, 2, h)` in scope. Call it as `f(n = 1)` so that `?m` and with it `?fits` stay open past `b`. Run it before and after switching `called.rs:440`. Same marks: move 5 is reorganisation. Different marks: the text (`syntax.md`, "the one taken fixes the unknown"; unification drops the proof equation) decides for `unknown_read`, and the program becomes the test.
- The P lines resting on callers' files (13-15, 19-21, 34-38): a `debug_assert` in `Played::named` run over the suite settles them.

## 11. Claims

1. `syntax.md:580-582`: "What reads an unknown not fixed yet waits for it".
2. `syntax.md:992-995`: an equation at a type of one value is dropped.
3. `theory.md:659-666, 682-684`: one value is one property; proofs convert; tokens convert.
4. `proofs.md:33-40`: propositions, tokens and functions into one value have one value.
5. `token_requests.rs:294-310` leaves out propositions only, and `mentions.rs:231-238` leaves out propositions and one-value types.
6. `layout.rs:644-680`: the layout is stuck at `Value::Unknown` and at an unknown class, with `laid_empty` for erased types.
7. `prelude.lus:34`: `Unit = proposition type`. `close-text/probe/rep_ghost.lus` is accepted.
8. `library.md:82-84`: "A role the run needs that no declaration plays is LUS1004, naming the form that needs it."
9. `luminus check --root std=close-text/std-nohalf close-text/probe/halves.lus` reports LUS9003 at `lib.rs:1050`, and with `library/` exit 0.
10. `role_table.rs:322`: `Reinterpretable`'s checked type names `Array`, `Byte` and `Valid`, and not `retype`, `bytes_of` or `at_offset`.

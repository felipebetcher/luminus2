# Verifying `close-memos.md`

## 7. Verdict: closed with changes

The main verdict holds, and a program now shows it. `walk_from` keeps an answer found while `comparing` (the comparing walk) took a premise to hold, and the built compiler accepts a program the text refuses (`turn.lus`, below). The same leak also reaches `skipped`, a plain `Map` memo outside `Answers`. The design's fix, an `assumed` note refused in `Answers::keep`, does not cover that memo; a second program shows it (`skipped_other.lus`). `Pure`, as placed, does not compile across the crate boundary. The rest stands: `unfinished`, `Heads`, salsa-style hits, and "`types` over a least kind is not a defect".

Changes:
- Fix `owed` at its cause. "Comparing" is a mode of the one `Judging` that `final_answer` walks (a field of the property, or reset by every conversion and judgment begun inside it). It is not a flag of `Walking` that every nested `premise` reads. This covers `walked`, `pairs` and `skipped` at once, as Lean puts the mode in the key. Drop the `assumed` note.
- List every memo, not only the `Answers` ones: `skipped`/`skipped_positions` (convert.rs:3743-3774), `tags` (constructors.rs:213-261), `shapes`. Each goes through a keep that takes `Reads`, or says why it reads nothing that changes.
- Move the `types` memo and `keep_type` into typing, its only writer (forms.rs:1966), so that `Pure`, made in count, can be asked for.
- `Standing<T>` must name its `T` at `shape_of`'s `Ahead` arm and at class.rs:978, which notes for any own node on eight shapes, not through one accessor.
- Add `turn.lus` and `skipped_other.lus` as tests, each with LUS2001.
- The `twin2` panic: `spent_whole` must stop at a record type met again. Region growth outside a run must count against `space`.

## 1. The claims

1. walk.rs:681-689 keeps on `leaned >= depth && !unwhole` with no test of `owed`: **holds** (read).
2. judgment.rs:1341-1343: **holds**.
3. Only `one_value_walk` keeps (425); `keeps: false` at 384, 453, 910: **holds**.
4. `Comparing(true)` is set only at walk.rs:1145: **holds** (grep). It is never reset inside, and that is the leak.
5. A hit notes again what it rested on (value.rs:3029-3041): **holds**.
6. Readings survive rollback (value.rs:2887): **holds**.
7. kinds.rs:40-45 and log.rs:4126-4139: **holds**.
8. forms.rs:1964 and log.rs:1300-1310, 2632: **holds**.
9. `Region::rigid` pushes a new node (value.rs:3909-3911): **holds**.
10. The Lean, rustc and salsa lines exist as quoted: **holds** (ExprDefEq.lean:2511, search_graph/mod.rs:659, zalsa_local.rs:315).

"`Keyed` no longer exists" holds (it appears only in structure.rs). "`tunings=all` finds no difference": **could not check** (no cargo).

## 2. The models and the runs

The closing relies on no `rustc` model. I wrote one (`close-verify-memos/pure/`). `luminus_count` cannot construct a `Pure` defined in `luminus_conversion` (E0603). That is where `keep_type` lives today (layer.rs:219, for_rules.rs:401).

I ran `direct.lus` again: LUS2001 on both lines, as the closer said. The closer's tries reached the comparing premise. They failed for two reasons I found with lldb on the debug binary:
- A local definition (`u = ...`, `f = function ...`) puts a refinement in force. A `Waiting` answer kept before it is not read under it (answers.rs:228).
- A failing first comparison ends the call's check.

**The program that shows it** (`close-verify-memos/turn.lus`, with `lib/head.lus`):

```
Twin = tracked type (T: tracked Type) { (rest: Self(Small(1)), left: T, right: T) };
Turn = type (U: Type, a: U, b: U) { Stop, More(rest: Self(U, b, a)) };
main = function (c: ghost Twin(Small(5)), d: ghost Twin(Small(5)),
    r: ghost Turn(Twin(Small(5)), c, d), y: Any(Small(5), c.left)) -> Any(Small(5), c.right) { y };
```

It is accepted. `Small(5)` has no one value: its instance asks `5 < 3`, and "conversion and the mend read none" of the facts (proofs.md, `OneValue`). Here is the path:
1. Walking `Turn` meets itself again, and `walked_again` compares `c` with `d`.
2. Conversion asks `waits_at_one_value(c)`, a walk of `Twin(Small(5))`.
3. `Twin(Small(1))` meets `Twin` again, so `final_answer(Small(5))` runs under `comparing`.
4. `premise` answers "holds", and walk.rs:685 keeps `(OneValue, Small(5))` as true. That handle is the type of `c.left`.

Controls:
- `turn_same` (`c, c`), `turn_d` (compare `d.left`, `d.right`) and `turn_pair` (no recursive field) all say LUS2001.
- Breakpoint at judgment.rs:1342: 9 hits in `turn`, 0 in `turn_same` and 0 in `turn_pair`.

**Through `skipped`** (`skipped_other.lus`, `lib2/`): `g(s = e)` is accepted as `g(s = f)`, though `e` and `f` never appear in the comparing walk. The comparing walk computed `skipped_positions(g)` (`single_type(P(5))` gave "holds"). That memo is a `Map` by member, kept for the check. Without the trigger (`skipped_bare`) the compiler says LUS2001.

## 3. The design against the code

- **`skipped` (convert.rs:3743-3774).** It is not an `Answers`, so `assumed` never reaches it, and the design keeps the wrong position. With the mode scoped to the property, `single_type` inside a comparison asks the plain question. Every wait and refusal then stays as it is.
- **`keep_type` with `Pure`.** As written it does not compile (model above). It compiles once `types` lives in typing.
- **`Least<T>` at `shape_of`.** `Shape::Ahead` is read by every property (built.rs:83, class.rs:978, walk.rs:713). `Standing<Shape>` touches every walker. class.rs:978 notes on `own` alone, for eight shapes, where the class answer differs by `self.least`. That is doable, but it is not "four accessors".

`Heads` replacing `leaned` (walk.rs:681-682, 738, 749-750) keeps every answer: it holds the same two resets.

## 4. What it claims to refuse

- `fde874d3e`: **partly.** `Pure` refuses the keep after a logged walk. The fix's other half, reading again only where nothing would be captured (`may_capture_here`), is a guard on the hit that `Pure` does not touch.
- `3d83c708b`: **no.** The defect was an obligation read as owing nothing where the kind *waited* (`Kinded::Waits`). It was not a least value read without a note.
- `56b16f537`: **partly.** `by_type` as a `Final` `Answers` hangs on the unknown and refuses the lasting "no". The second defect of the same fix, `type_chooses_at_compile_time` reading a wait as `false`, is not a memo.

## 5. The cost

The hot paths are `walk_from` (walk.rs:656-690), `Answers::get` and `keep`, and `Region::answer`. Two bools and two comparisons is a fair count. Scoping the mode to the property costs nothing: it removes `Owed` and the flag.

## 6. What it calls open

- Open 1 (a program for `owed`): **closed** by `turn.lus`.
- Open 2 (`pairs`, `types`, `neutral_types` and `unfinished`): small, and the experiment is right. A `pairs` hit hides `unwhole` from `answered` (layer.rs:361-371): that is real today, only unshown.
- Open 3 (`Stamp`): small.
- **Not listed, and important:** the plain-`Map` memos (`skipped`, `tags`, `by_type`) and the crate placement of `types`.
- **`types` over a least kind:** partly checked. Typing reads `class_of` at cells.rs:563, 2776 and call.rs:1576. Whether those classes can shape a kept type I did not settle. Count sits below typing (Cargo.toml), so no `answered` is open around a `types` hit: the closer's last bullet holds.

**The panic of `twin2.lus`.** I did not let it run. At 2 seconds it held 5.7 GB, so I stopped it. With `--budget steps=200000` and with `--budget space=10000000` it still grew to 7.7 and 4.8 GB in 3 seconds, so no budget sees it. A sample puts the growth in `luminus_checker_asking::unify::spent_whole` (unify.rs:1952-1997):
- It recurses through `nested` into each tracked field, so into `rest: Twin(Small(1))` forever.
- At each level it projects again from the root (`for &field in path { field_of }`). That is O(depth²) new neutral nodes.
- The table index passes 2^32 before the stack budget refuses.

A limit should have refused first. "A limit only refuses" asks that a bound say the check stopped. `Region::neutral` outside a machine run counts toward no budget: `space` is read only in evaluate.rs:1676-1683 and numbers.rs. The cause is the walk itself, though. Its stated cost ("the fields of a record") is false for a record that contains itself. It must stop at a type met again, as `walk_former` does. I did not see which table's `from_index` panicked.

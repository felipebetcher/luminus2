# Closing the inside of the walk: modules, dispatch, state, tokens

## 1. Bottom line

All four points are closed as designs. (1) With the walk's entries at the bottom (`walk/`) and the dispatch on the form at the top (`dispatch/`), 25 concept modules of `luminus_checker` form a DAG. It takes 70 item moves and one new function, `walk_part`, and only `walk/` calls up, by 7 edges. The fact base checks this at the grain of items (`v9.txt`). (2) The dispatch stays a direct call. A door costs +0.95 instructions per part in the test profile, and inside one crate it buys nothing the module check does not already give. (3) Read from the bodies, `CheckerState` splits into six parts (`StatementInWork`, `Scope`, `Said`, `Library`, `Declared`, `Cycles`). 95 of its 108 methods use one part, 7 need two, and 6 are the root's brackets. Views help only the leaves of the walk: 144 of 679 functions (at best 214) take one or two parts, and 307 must hold the root because they reach the recursion. (4) Tokens stays one crate, `luminus_token_search`. A two-crate cut needs a door of 4 pointers and makes 104 items `pub`, and it yields a chain of crates, not siblings.

## 2. The question

The checker design claimed a module DAG with two named interfaces, but put `walk` at the bottom. The verifier found 144 edges in one cycle (`verify-checker.md` §2). The design mapped methods to parts by their names, and 28 were wrong. Nobody had measured the door for the walk. The search verifier showed tokens at 6 upward pairs with nine more lines, but left the choice open.

## 3. What the code does today (read)

- `expression.rs:178-193`: `check_against` brackets a part (`stand_at`, `Typing::part`, `nested`, `part_ends`) and calls `check_form` (`:611`), which matches on the form and calls every form. `infer_meeting` (`:143`) does the same through `infer_form` (`:275`).
- `steps.rs:330,448,557`: `take_up_alone` takes a step up through `in_its_place`, which calls `Step::go_on` and `Step::chosen`. Those form a second dispatch over the forms.
- `refreezing.rs:22-47`: a fact thawed on a path is frozen again by a call written (`call_written`), whose argument is bound in front (`front::named`). This is a recursion that does not pass through `check_form`.
- `statements.rs:935-1027` (`bind_with`) and `writes::writing_part` each decide "a part that jumps out is the entry of a label" (`labels::label`) or else `check_against`. That is two copies of one rule.
- `layer.rs:35-68`: `Walking` names the state of each concept (`Meetings`, `Step`, `InWork`, `Cell`). So every concept's data lies below the root, and its functions lie above it.
- `checker_state/src/checker.rs:791-873`: 33 fields. `error` (`:1526`) reads the place through `Where::place(&CheckerState)` (`:2370`), which reads `statement_index` (`:956`). `logs` holds seven logs (`logs.rs:197-217`), and their methods split among concepts.
- Tokens: `checked.rs:301` (`search_call`), `stages.rs:329-345` (`answer_at_end`), `waiting.rs:355-374` (`moves_answered`) and `checked.rs:376` (`viewed`) are where the requests ask the search.

## 4. What others do

- **rustc** (read: `rustc_hir_typeck/src/expr.rs:332` `check_expr_kind`, `fn_ctxt/mod.rs:47,214`). It dispatches by a direct `match`. `op.rs`, `_match.rs`, `callee.rs` and `pat.rs` call `check_expr` back (6, 5, 4 and 2 sites), so its modules are cyclic and nothing orders them. One `FnCtxt` with `Deref`. I took the direct dispatch. I left the unordered modules.
- **Lean 4** (read: `Elab/Term/TermElabM.lean:658,1735-1740`). It dispatches through a table keyed by syntax kind (`termElabAttribute`), which is an indirect call. The language forces its modules to be acyclic. I took the acyclic order with one way up. I left the table, because it needs extensibility that we do not have.
- **rust-analyzer** (`hir-ty/src/infer/expr.rs:317`) does the same as rustc: a direct `infer_expr_inner`.
- Papers: none read. This is a question of code structure, and the sources are the systems.

## 5. The design

### 5.1 The module graph (point 1)

The assignment is `close-walk/v9.txt`. It splits `expression.rs` by line ranges and moves 70 items by name. It is tested by `close-walk/groups.py v9.txt allowed5.txt state walkup`, over `knots.pickle` (names plus MIR uses, fields folded into their types, tests left out).

The order the tool derives, top to bottom:

```
dispatch      check_form, infer_form, infer_other, check_inferred; Step::go_on/chosen, in_its_place
block         statements.rs (block, statement, block_in), definition::check_block
patterns      rows, tags, casts, match_/match_on/case_on/Scrutinee
leave | operand   paths::leave | expression::operand, statements::taken_apart
decide | loops    decide.rs | loops, loop_heads, servers, waits
meetings      meetings.rs (+ writes::writing_part)
paths         paths.rs, labels.rs
statement     writes.rs (+ meetings::gives_tuple)
places        places, cells, records, starts, arrays, mention, read_at
binding | callform | names | some
definitions | operators
forms         functions, signatures, constructors, tuples (+ loops::calls_itself, local_recursion, recursive_join)
calls | termination
ending        definition::statement_ends..reserve, expected_types (+ role_owed, state_role)
front | standing   front, ends, refreezing | the loop and label in work (14 items of loops/labels), environment, root_module
walk          infer, check_against, written_type, type_form, call_written, steps, layer (Walking), loops::body
<concept>/state   the 232 items free of Walking (Row, Meetings, InWork, Step ...)
```

The recursion needs exactly these upward edges, all out of `walk/`:

1. `check_against → dispatch::check_form` (a part checked)
2. `infer_meeting → dispatch::infer_form` (a part inferred)
3. `take_up_alone → dispatch::in_its_place` (a step taken up)
4. `written_type → some::formed` and 5. `type_form → operators::operation` (a part where a type is written)
6. `call_written → calls::entry` (a call of values the checker writes, which `refreezing` needs)
7. `walk_part → labels::label` (new: the one place that decides "a part that jumps out is a label", replacing the copies in `bind_with` and `writing_part`)

Why this is the minimum. Without these edges the item graph has no cycle: with 1, 2, 3 and 6 removed, plus the two recursions inside a module (`Rows::value→tree`, `write_cell→started`), `sccs.py` finds no SCC. Each edge is one kind of entry into the walk. Edges 4 and 5 are two calls of one entry, and they become one if `written_type` gets a single call into the dispatch.

The grain is the concept folder. A file inside a folder may name a sibling. `places::write_cell ↔ starts::started` is real recursion (a field written a start is started in its own cell), and `loops ↔ loop_heads` is one concept (`v7files.txt` shows the five pairs left at file grain).

**What keeps it.** A line of `luminus_cli/tests/structure.rs` reads each file's `crate::<module>` paths and builds the graph of concept folders. It asserts that the graph has no cycle once the edges out of `walk/` are taken out. It holds no order and no list: the order is whatever the graph gives, and the one exception is a rule about one folder. Paths miss method calls on a value of another module's type. Of the 177 concept pairs, 4 are named only by a method or a field (`howedges.py`). `tools/structure` runs the same test on the fact base, which sees those 4. The previous `WALK_ORDER` was a hand-written list, and it was written upside down.

### 5.2 The dispatch (point 2): direct calls

The model is in `close-walk/door/`. 30 forms each walk their children through `check_against`. With the door, `check_against` is in an rlib and calls `(walk.door.check_form)(…)`. Without it, the call is direct in one crate. It is built with `rustc -C opt-level=1 -C debug-assertions -C overflow-checks -C codegen-units=256 -C incremental`, and the walk runs 20 times over 1,000,000 parts. Instructions retired come from `/usr/bin/time -l`:

| | run 1 | run 2 | tree alone | per part |
|---|---|---|---|---|
| direct | 2,241,816,838 | 2,240,360,166 | 51,233,370 | 109.5 |
| door | 2,260,053,248 | 2,259,638,376 | 51,035,842 | 110.4 |

So the door costs one load and one indirect call: +0.95 instructions per part. The pointer has a single target, so the branch is always predicted. The real compiler spends 343,652 instructions on a statement `bN: Choice = .One;`. I measured 500 against 1,000 such statements with `compiler/target/debug/luminus check` (196,015,717 against 367,841,962). The door would add under 0.002% there.

The door does not lose on cost. It loses because inside one crate it buys nothing the module check does not already give. Its one gain would be an order with no exception, but the exception is already one rule about one folder. Against that, the door adds 6 or 7 pointers to `Walking`, set where the block starts. A reader and rust-analyzer's call hierarchy stop at a field in place of `check_form`. And the fact base no longer sees the walk's knot. The rule that follows: **a door exists where a recursion crosses a crate, and nowhere else.** The search for proofs is such a place. The walk is one crate by the owner's decision.

### 5.3 The state (point 3), from the bodies

`close-walk/state.py` lists, for each of the 108 methods, the fields it names or writes, directly and through other methods (`state_methods.json`). `parts.py` assigns the fields:

| Part | Fields | Methods using it alone |
|---|---|---|
| `StatementInWork` | statements, statement, statement_index, statement_facts, finishing, check_asked | 10 |
| `Scope` | scope, innermost, innermost_of, binders, locals, surroundings, surrounding, its own trail (`changes`); logs `as_written`, `started` | 37 |
| `Said` | errors_said; logs `diagnostics`, `resting`, `failed` | 13 |
| `Library` | names, program, decided, roles_read, numbers, held | 12 |
| `Declared` | own, own_types, roles_in_work, instances_*, places, admissions, its own trail; logs `symbols`, `reasons` | 15 |
| `Cycles` | cycles | 6 |
| stay | `unknowns` (behind its door), `dependents`; `index` leaves for the count (typing design) | 2 |

The result is 95 one-part methods. Six belong to the root: `new`, `mark`, `back`, `keep`, `start` and `into_ended`. Each becomes the root calling each part's own `mark`/`back`. Seven need two parts, and they live as follows:

- `error`, `error_found_by`: `Said` + `StatementInWork` (for the place). `Where::place` takes `&StatementInWork`. They are called as `check.saying().error(…)`, with `Saying { said: &mut Said, statement: &StatementInWork }`.
- `constructors`, `instance`, `instance_told`, `played_by`: `Library` + `Declared`. This is one concept, a member found in the block in work or in another module: `Members { library: &Library, declared: &Declared }`.
- `may_write`: `Library` + `Said`. It is a method of `Saying` given `&Library`.
- `main_of_build`: `Library` + `StatementInWork`. It is a function of both, taken as arguments.

Against the old table: the verifier's 28 wrong methods disappear by construction. `held` belongs to `Library`, not `Scope`. `cycles` is a part of its own: `take_again`, `walk_source_again`, `keep_source`, `renamed`, `clear_renamed` and `holds_found` touch nothing else. `named_local` is `Scope` alone once `as_written` moves there.

**Who calls them** (`users.py`, 491 functions outside the struct): 347 use one part, 103 use two, 36 use three or more, and 5 use the root.

**What the walk's functions take** (`views.py`, the 797 functions of `luminus_checker`). Parts are the six above, `rules` (the rules' door) and each field of `Walking` (`frames`, `statement_walk`, `meetings` …):

| | today | after |
|---|---|---|
| takes no root | 118 | 118 |
| takes the whole root | 679 | 307 that reach the recursion (they walk a part) + 197 that call a lower crate's function over the layer (`stand_at`, `checked`, `give_fitted` …) |
| a view of 1 part | 0 | 95 (`rules` 26, `Said` 16, `StatementInWork` 14, `frames` 12 …) |
| a view of 2 parts | 0 | 49 |
| 3 or more | 0 | 31 |

If the lower crates also take views (each counted as one part), the 197 resolve, and the totals become 113 one-part, 101 two-part, 158 three-or-more, and 307 root. So the walk gains real boundaries at its leaves, between 144 and 214 functions. For the 307 functions that walk parts, the gain is names only.

### 5.4 Tokens (point 4): one crate

`close-walk/tokens/t8.txt` is the verifier's `tokens_v7` plus `waiting::{moves_answered, from_token, taken_from}`. Running `propose.py` on it leaves **4 upward pairs, which would be the door**: `checked::steps → search_call`, `checked::met → viewed`, `stages::token → answer_at_end` and `TokensStep::go_on → moves_answered`. It makes 104 items `pub`, and one impl is refused (`moves.rs:44`, `impl Instance`, which moves with its type). The search names 205 items of the requests. `luminus_checker` names both crates.

The cut is clean, but it buys little. The two crates form a chain: the upper depends on the lower, and `luminus_checker` depends on both. So nothing builds in parallel, and the boundary is 4 pointers plus 104 `pub` items. The search for proofs became four crates for a different reason: its theories are siblings, a decider is one line of a table, and they build side by side. Inside one crate, the same check as §5.1 keeps it. The four calls up move into one module, `requests/ask.rs`, the only module that names the search, and the search modules sit on top.

Name by concept: `luminus_token_search`, since "The search for tokens" is `lib.rs:1`. If it were ever split, the halves would be `luminus_token_requests` (calls that give binders last, stages, waits) and `luminus_token_search`.

## 6. Before and after

(a) A leaf that takes a view. `loops.rs:295` today:

```rust
pub(crate) fn loop_named(check: &Walking<'_>, name: &str) -> Option<usize> {
    let run = &check.below.state;
    let (of, _) = check.frames.iter::<InWork>().find(|(_, w)| w.name == name)?;
    match run.find_depth(name) { Some(d) if d >= check.frames.get::<InWork>(of).depth => None, _ => Some(of) }
}
```

After (`standing/loops_in_work.rs`):

```rust
pub(crate) fn loop_named(frames: &Context<'_, WalkFrame<'_>>, scope: &Scope<'_>, name: &str) -> Option<usize> {
    let (of, _) = frames.iter::<InWork>().find(|(_, w)| w.name == name)?;
    match scope.find_depth(name) { Some(d) if d >= frames.get::<InWork>(of).depth => None, _ => Some(of) }
}
```

(b) Two parts. `checker.rs:1287` today is `pub fn constructors(&self, block, member)` on `CheckerState`, and it reads `own_types`, `names` and `program`. After, it is `impl Members<'_> { pub fn constructors(&self, block, member) }`, and `rows.rs:672` calls `check.members().constructors(...)`.

(c) One rule in place of two copies. `bind_with` (`statements.rs:983-990`) and `writing_part` each write `if labels::jumps_out(check, value) { labels::label(...) } else { check_against(...) }`. After, both call `walk::walk_part(check, value, expected)`, which is the seventh entry of §5.1.

## 7. What the compiler refuses after

No verdict changes: every step here is a move or a split of state. `walk_part` must keep the order of the brackets in `bind_with` (`framed`, then the label or the part). The test that keeps the order refuses any new upward call between concepts. I did not check which fixes in `history.md` such a test would have refused. The verifier's reading is that the fix classes of this crate are "unkept" and "order", and a module order catches neither.

## 8. Cost

The module moves cost nothing to run. The door is not added (§5.2, measured). A part costs the same as today's field projection behind one more `.` (not measured). A view of two parts is two pointers made per call: the contexts design's cost, still to be counted on its prototype.

## 9. The moves in order

1. Split `expression.rs` into `walk/`, `dispatch/`, `names/`, `places/`, `calls/`, `patterns/` and `definitions/`, and move `Step::go_on`/`chosen`/`in_its_place` into `dispatch/`. This is mechanical, by `v9.txt`.
2. Make the 70 item moves of `v9.txt`. Each one is whole and changes no body.
3. Add `walk_part` and remove the two copies.
4. Add the folder-graph test (§5.1), and the same measure in `tools/structure`.
5. Split `CheckerState` into the six parts, each with its own mark and trail. Split `Logs` by part.
6. Add `Saying` and `Members`, and move the root brackets onto the root.
7. Make the 144 walk leaves take views, then rerun `views.py` as the lower crates gain views.
8. In tokens, move the four upward calls into `requests/ask.rs` and put the same test on the crate.

## 10. What stays open

- **Whether 197 functions can leave the root.** That depends on the views of `tokens`, `asking` and `search` (`stand_at` takes `&mut Tokens`, `checked.rs:75`). Rerun `views.py` with those crates' views. If their entry functions take one or two parts, the walk's one- and two-part views grow toward 214.
- **`walk_part`'s brackets.** A day's experiment: write it, then run `cargo test -p luminus_cli --test programs` on `tests/` for labels and loops. If any message changes place, the label must stay outside `framed`.

## 11. Claims

1. With 4 cross-module edges and 2 inside a module removed, `luminus_checker` has no item cycle: `python3 close-walk/sccs.py close-walk/c.txt`, which prints `SCCs>1: []` (run in this session).
2. With `v9.txt`, the concept graph is a DAG apart from the edges out of `walk/`: `python3 groups.py v9.txt allowed5.txt state walkup` prints `ORDER`.
3. `walk/` names up 7 times: the same run (`allowed used`).
4. `check_against` calls `check_form` directly: `expression.rs:187`. `in_its_place` calls `go_on`: `steps.rs:457`.
5. The door costs 0.95 instructions per part: `close-walk/door/`, `/usr/bin/time -l`.
6. One trivial statement costs 343,652 instructions: `close-walk/run/p{500,1000}.lus`.
7. 95 of 108 `CheckerState` methods use one part: `python3 close-walk/parts.py`.
8. `error` needs the statement's place: `checker.rs:1526-1529, 2370-2374, 956`.
9. 307 walk functions reach the recursion, and 95 + 49 take one or two parts: `python3 close-walk/views.py`.
10. Tokens split to 4 upward pairs with 104 items made `pub`: `python3 tools/structure/propose.py close-walk/tokens/t8.txt`.

What I read and what I counted: I read the code quoted in §3 and §6 and the sources in §4. The rest is counted from the fact base of eacc77d56 (the crates are unchanged at HEAD). The item graph misses calls through trait objects and generics, as before.

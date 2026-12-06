# Verification of `close-walk.md`

## 7. Verdict: not closed

Point 1, the module DAG, does not hold as the closing states it. At the grain it names, one node per concept folder, the graph has a cycle of 21 folders and 646 item edges, even with every edge out of `walk/` removed. It is a DAG only if each concept's 232 data items are a node of their own, below `walk`. That puts the data in a layer under the functions, the arrangement §3 describes in `layer.rs`. And at least six groups of the 70 moves put an item where the graph needs it, not where its concept is: moving any one of them back reopens a cycle. Points 2 (direct dispatch), 3 (six parts) and 4 (tokens as one crate) hold, with the small corrections below. A closing of point 1 needs two things: a test whose grain is stated (`<concept>/state` as its own node) and placements a reader would choose by concept. If a cycle survives that, it should say which concepts are really one.

## 1. The claims

1. **Holds.** `sccs.py c.txt` prints `SCCs>1: []`.
2. **Partly.** `groups.py v9.txt allowed5.txt state walkup` prints an ORDER, but over 45 nodes: 24 concepts plus 21 `X.state` nodes. With `X.state` folded into `X` (my `close-verify-walk/groups_merged.py`, the same script with one line changed) it prints `CYCLE [binding, block, callform, calls, definitions, ending, forms, front, leave, loops, meetings, names, operand, operators, paths, patterns, places, some, standing, statement, termination] 646`. Examples: `writes::hiding → loops::InWork` against 31 edges back, and `meetings::gives_tuple → meetings::Meeting`.
3. **Holds.** 3 + 1 + 1 + 1 walk edges, plus the two label edges.
4. **Holds.** `expression.rs:187`, `steps.rs:457`.
5. **Holds.** I rebuilt it in `close-verify-walk/door/`: 2,237,811,289 against 2,257,894,423 instructions, which is +1.0 per part.
6. **Holds.** 193,357,821 against 365,924,179, so 345k per statement.
7. **Partly.** `parts.py` prints 95 one-part methods. But it counts `error` and `error_found_by` as `Said` alone, because `at.place(self)` goes through the `Where` trait, which `state.py` does not follow. `instance_told` (`resolve.rs:477`) calls the free function `untyped` (`resolve.rs:129-144`), which writes `statement_facts`. So it needs `Declared`, `Library` and `StatementInWork`, and `Members` alone is not enough. `parts.py` also maps all of `logs` to `Said`, so the log split in the table was not measured. The true count is 93 or 94 one-part methods, 8 two-part and 1 three-part.
8. **Holds.** `checker.rs:1526-1529, 2370-2375, 956-958`.
9. **Holds** as printed. `views.py` gives 94 + 1 (zero parts), not 95.
10. **Holds.** My rerun of `propose.py t8.txt` matches: 4 pairs and 104 `pub` items.

## 2. The models and the runs

The door model is fair for what it measures, the cost of one indirect call. The run on two programs measures a trivial statement, which is enough to bound that cost. Nothing in the closing rests on the language text, so there is no text to check.

## 3. The design against the code

**The 70 moves.** I put six groups back where their concept is and reran `groups.py` each time:

| moved back | cycle that returns |
|---|---|
| `meetings::gives_tuple` to meetings, `writes::writing_part` to statement | meetings, paths, statement (18) |
| `cells::role`, `cells::Library` to places | callform, operators, places (10) |
| `statements::unit_typed` to binding | binding, forms (2) |
| `rows::in_block` to patterns | 9 groups (138) |
| `environment.rs` to names, `root_module.rs` to definitions | 5 groups (55) |
| `cells::cell_of` (one log lookup, `cells.rs:389`) to places | 10 groups (113) |

`standing` holds a lambda's environment, the root module and `main`, a cell lookup, and eleven loop helpers. Its only common trait is where it sits in the order. `gives_tuple` reads only `meetings[..].decided` but lives in `writes`. So the order is bought by placement: the moves follow the graph, not the concepts. One mitigation the closing does not use: once leaves take views, `cell_of` and others like it stop naming `Walking` and would drop into `.state` on their own. This was not measured.

**`walk_part`.** The two copies are not one rule written twice. The predicate is already one function, `labels::jumps_out` (`labels.rs:74`). The two sites call it differently. `bind_with` (`statements.rs:985-990`) chooses among `walk`, `label`, `check_against` and `infer`, inside `framed(open)`. `writing_part` (`writes.rs:860-868`) returns `None` first on `ends_at`, and its other branch is not `check_against` but the whole write-and-meet path, which returns `Option<Typed>`. A third site, `loops::loop_` (`loops.rs:812-814`), calls `label` under a different guard (`calls_a_loop` and not inherited). So §6(c) is wrong about `writing_part`. A shared `walk_part(check, value, expected)` would be wrong there: it can only hold `label` itself, which makes it a forwarder whose one effect is to move two upward edges under the `walk/` exception. Drop it, and list `binding → paths` and `meetings → paths` as real edges, or place `label` lower.

**The views.** `loop_named` after (§6a) is right: `find_depth` reads only `innermost` (`checker.rs:1282`). My 20 random methods (`close-verify-walk/sample.py`, seed 7) all matched their part by the fields they name. Across all 108, only `error`, `error_found_by`, `instance_told` and `innermost_named_unless` pass `self` on. The last passes `&Self` to a closure. Its one caller (`writes.rs:412`) reads `hides` and `origin_of`, which are both `Scope`, so it is fine.

## 4. What it claims to refuse

It claims none and checked none. I read `41fde6750` (a member ends at its end), `bd871d228` (a call meets its result before its entries) and `b94fb364b` (written names in binding order). None is a module-order or state-part defect, and the design refuses none of them. That agrees with the closing's reading that this crate's fixes are "unkept" and "order".

## 5. The cost

The hot path is `check_against → check_form`, which stays direct. A view is two pointers made at a call, on cold leaves such as `error`. I agree with the closing's account.

## 6. What it calls open, and what it misses

- The 197 functions: a real point, settled by rerunning `views.py` after the lower crates' views. It also changes the module order, through the `.state` set, so rerun `groups.py` then too.
- The brackets of `walk_part`: moot (§3).
- **Missing:** the grain of the test (§1.2). The concept fit of the moves. The split of `Logs` (`parts.py` gives every log to `Said`, so `named_local` as `Scope` alone is assumed, not measured). The third part of `instance_told`. And tokens: the closing says "the same check keeps it" with the four calls in `requests/ask.rs`, but it ran no module graph over `luminus_checker_tokens`, which has 34k lines and its own 17-item `find ↔ mend` knot (`verify-search.md` §5).

**Tokens.** One crate is defensible. The verifier's cut is real (4 pairs and 104 `pub`, confirmed), but it is a chain: `luminus_token_search` names 216 items of the requests half, which names 4 of it back. So it builds nothing in parallel and adds a door of 4 pointers. The test inside the crate is promised but not shown.

Working files: `/tmp/luminus-design/close-verify-walk/`.

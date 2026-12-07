# The structure of the compiler, measured

Measured on 1fa365242+changes (2026-12-07) by `python3 tools/structure/structure.py`, from rustc 1.102.0-nightly (5df8c02af 2026-11-16) (the compiler's own account, through `tools/structure/driver`) and rust-analyzer 1.100.0 (0ef1bc386 2026-11-09) (its index, the second source). The fact base is `compiler/target/structure/facts.sqlite` (`tools/structure/facts.py` gives its tables).

## How exact

Exact for the code `cargo check --workspace --all-targets` compiles: names as the compiler resolved them, a call through a trait naming the trait's method; what a derive or an attribute macro generates is not counted; no code is under a `cfg` other than `test`.

Against the index: of 131023 pairs (owner, item named) of the compiler, the index misses 5684 (4.34%); of its 126490 pairs, the compiler misses 506 (0.40%). Causes in `crosscheck_causes.tsv`, by package in `crosscheck.tsv`.

Uses no name writes, which the measures report as `unwritten`: fields 5610 of 33283, functions 0 of 6799, methods 0 of 23083, trait_methods 5970 of 11272, traits 24 of 49, types 41339 of 65107, variants 0 of 10397 pairs.

## 1. Boundaries

The widest, source only (`boundaries.tsv`):

- luminus_conversion -> luminus_values (declared): 469 items, methods 269, types 79, traits 3, fields 31, variants 81, constants 6
- luminus_typing -> luminus_terms (declared): 424 items, methods 102, trait_methods 10, types 52, traits 3, fields 127, variants 124, constants 6
- luminus_rules -> luminus_terms (declared): 358 items, methods 38, trait_methods 6, types 54, traits 1, fields 90, variants 167, constants 2
- luminus_checker -> luminus_checker_state (declared): 326 items, functions 53, methods 122, trait_methods 6, types 37, traits 6, fields 55, variants 45, constants 1, macros 1
- luminus_checker -> luminus_reduced (declared): 312 items, functions 1, methods 65, types 25, fields 85, variants 136
- luminus_conversion -> luminus_terms (declared): 311 items, methods 46, trait_methods 5, types 37, traits 2, fields 43, variants 176, constants 2
- luminus_typing -> luminus_conversion (declared): 306 items, functions 1, methods 82, trait_methods 76, types 33, traits 27, fields 34, variants 53
- luminus_values -> luminus_terms (declared): 288 items, methods 56, trait_methods 18, types 38, traits 2, fields 81, variants 90, constants 3
- luminus_checker_tokens -> luminus_typing (through -,luminus_rules): 273 items, functions 1, methods 109, trait_methods 9, types 42, traits 3, fields 38, variants 71
- luminus_typing -> luminus_values (declared): 262 items, methods 159, types 36, fields 13, variants 51, constants 3

Facades of more than 5 re-exports (`facade.tsv`), source:

- luminus_checker names 107 of the 266 items luminus_rules re-exports and 8 of its 28 own exported items; 496 parts of them
- luminus_checker_tokens names 94 of the 266 items luminus_rules re-exports and 1 of its 28 own exported items; 317 parts of them
- luminus_checker_asking names 84 of the 266 items luminus_rules re-exports and 3 of its 28 own exported items; 267 parts of them
- luminus_checker_state names 84 of the 266 items luminus_rules re-exports and 11 of its 28 own exported items; 187 parts of them
- luminus_checker_search names 74 of the 266 items luminus_rules re-exports and 2 of its 28 own exported items; 307 parts of them
- luminus_checker_report names 43 of the 266 items luminus_rules re-exports and 6 of its 28 own exported items; 357 parts of them
- luminus_names names 32 of the 266 items luminus_rules re-exports and 2 of its 28 own exported items; 188 parts of them
- luminus_cli names 4 of the 266 items luminus_rules re-exports and 3 of its 28 own exported items; 15 parts of them
- luminus_decide names 4 of the 266 items luminus_rules re-exports and 0 of its 28 own exported items; 2 parts of them

## 2. Public surface

7544 items and fields more visible than their module (`public_items.tsv`). Who names or uses them: crate 3155, one other crate 2403, several crates 1870, module 91, nobody 25.
What they could be: keep 7117, pub(crate) but for tests 109, private 91, pub(crate) 68, unused 25, moved to their one user 134.

## 3. Cycles

Modules (`module_cycles.tsv`):

- luminus_checker: 76 modules in a cycle, cut 176 pairs (exact)
- luminus_checker_asking: 12 modules in a cycle, cut 33 pairs (exact)
- luminus_checker_report: 3 modules in a cycle, cut 2 pairs (exact)
- luminus_checker_search: 25 modules in a cycle, cut 93 pairs (exact)
- luminus_checker_state: 10 modules in a cycle, cut 35 pairs (exact)
- luminus_checker_tokens: 24 modules in a cycle, cut 121 pairs (exact)
- luminus_cli: 3 modules in a cycle, cut 1 pairs (exact)
- luminus_conversion: 58 modules in a cycle, cut 243 pairs (heuristic, at least 221)
- luminus_count: 26 modules in a cycle, cut 56 pairs (exact)
- luminus_names: 3 modules in a cycle, cut 5 pairs (exact)
- luminus_reduced: 4 modules in a cycle, cut 13 pairs (exact)
- luminus_rules: 9 modules in a cycle, cut 6 pairs (exact)
- luminus_terms: 13 modules in a cycle, cut 66 pairs (exact)
- luminus_tidy: 4 modules in a cycle, cut 5 pairs (exact)
- luminus_typing: 43 modules in a cycle, cut 97 pairs (exact)
- luminus_values: 10 modules in a cycle, cut 62 pairs (exact)
- luminus_values: 9 modules in a cycle, cut 34 pairs (exact)
- luminus_work: 2 modules in a cycle, cut 1 pairs (exact)
- luminus_writer: 2 modules in a cycle, cut 4 pairs (exact)

Items, components of more than 10 (`function_cycles.tsv`):

- luminus_checker: 279 items, 588 edges, cut 19 places (exact), over places::place:22,places::cells:13,termination::order:11,definitions::local:10,statement_end::ends:10,functions::function:9,operators::literals:9,patterns::tree:8,blocks::binding:7,blocks::statement:7,dispatch::forms:6,loops::calls:6,meetings::meeting:6,operators::comparisons:6,operators::operation:6,paths::path_end:6,patterns::rows:6,walk::steps:6,blocks::block:5,calls::written:5,dispatch::taken_up:5,front::bound_in_front:5,loops::loop_heads:5,meetings::decided_early:5,patterns::matches:5,places::records:5,walk::entries:5,writes:5,construction::constructors:4,definitions::root_module:4,termination::fuel:4,calls::call:3,construction::tuples:3,definitions::lifted:3,definitions::types:3,functions::signatures:3,loops::entry:3,loops::join_point:3,loops::jumps:3,loops::local_recursion:3,operators::decide:3,patterns::shared_bodies:3,patterns::sides:3,places::arrays:3,places::starts:3,front::refreezing:2,functions::environment:2,meetings::decision:2,names:2,operators::called:2,places::operand:2,calls::entries:1,construction::some:1,loops::signature:1,operators::waiting:1,paths::labels:1,patterns::casts:1,termination::measure:1,termination::servers:1,termination::waits:1
- luminus_checker_asking: 22 items, 24 edges, cut 2 places (exact), over unify:10,heads:6,shapes:3,woken:3
- luminus_checker_search: 82 items, 133 edges, cut 14 places (exact), over valid:16,driver:10,goal:7,held:7,cases:6,conditional:5,contents:5,equality::exchange:5,decided:4,disjunction:4,equality:3,table:3,contradiction:2,equality::rounds:2,one_constructor:2,judgment:1
- luminus_checker_search: 11 items, 16 edges, cut 3 places (exact), over equality::reading:11
- luminus_checker_tokens: 102 items, 187 edges, cut 15 places (exact), over stages:15,sliced:13,checked:11,address:10,called:10,(root):10,moves:7,mend:6,reinterpreted:6,proof_casts:3,cases:2,fuel:2,pieces:2,facts:1,frozen:1,request:1,viewed:1,waiting:1
- luminus_conversion: 258 items, 580 edges, cut 64 places (exact), over types::equality:23,reduction::equation:20,layout:17,types::walk:17,comparison::machine:15,arithmetic::atom_keys:12,rep:10,arithmetic::propositions:9,comparison::opened:8,comparison::questions:8,reduction::rules_of_computation:8,types::telescope:8,types::constructors:7,comparison::one_value:6,arithmetic::depth:5,arithmetic::fractions:5,arithmetic::polynomials:5,comparison::waiting:5,reduction::cast:5,types::judgment:5,arithmetic::held_reading:4,arithmetic::number_layers:4,arithmetic::reader:4,comparison::unify:4,types::class:4,comparison::arguments:3,comparison::written:3,layout_node:3,reduction::checked:3,reduction::floats:3,types::built:3,comparison::literals:2,comparison::spines:2,reduction::addresses:2,reduction::held:2,reduction::operands:2,reduction::weak_head:2,types::calls:2,types::goals:2,types::type_of_waiting:2,arithmetic::numbers:1,comparison::matches:1,reduction::case_on_proof:1,reduction::spine:1
- luminus_typing: 39 items, 80 edges, cut 11 places (exact), over finished::walk:39
- luminus_typing: 30 items, 63 edges, cut 20 places (exact), over kernel::readback::quote:30
- luminus_values: 21 items, 34 edges, cut 12 places (exact), over nodes:20,value:1
- luminus_values: 19 items, 32 edges, cut 4 places (exact), over evaluate::machine:10,evaluate::sequences:6,evaluate::program:2,evaluate::opening:1

## 4. Dependencies

`dependencies.tsv`:

- luminus_checker -> luminus_levels (normal): thin: luminus_levels::ranks::LeastRanks; luminus_levels::ranks::LeastRanks::new
- luminus_cli -> luminus_checker (normal): thin: luminus_checker::definitions::block::check_block; luminus_checker_report::printer::dump_core; luminus_checker_state::main_of_build::MAIN
- luminus_decide -> luminus_rules (normal): thin: luminus_work::certificate::Reach; luminus_work::certificate::Reach::branches; luminus_work::certificate::Reach::steps; luminus_work::certificate::reach
- luminus_names -> luminus_diagnostics (normal): thin: luminus_diagnostics::diagnostic::Diagnostic

## 5. What holds each cycle

Module cycles by cause (`cycle_causes.tsv`): pairs inside one type, through a type whose methods sit in several modules, and separate; the modules left in cycles once the first, then the first two, are set aside:

- luminus_checker: 76 modules, 2992 pairs: one type 150, through a type 434, separate 2408; cut 176. Without one type: 76 modules, cut 171. Only separate: 74 modules, cut 155.
- luminus_checker_asking: 12 modules, 522 pairs: one type 3, through a type 276, separate 243; cut 33. Without one type: 12 modules, cut 33. Only separate: 12 modules, cut 27.
- luminus_checker_search: 25 modules, 1668 pairs: one type 0, through a type 0, separate 1668; cut 93. Without one type: 25 modules, cut 93. Only separate: 25 modules, cut 93.
- luminus_checker_state: 10 modules, 324 pairs: one type 20, through a type 192, separate 112; cut 35. Without one type: 10 modules, cut 35. Only separate: 6 modules, cut 15.
- luminus_checker_tokens: 24 modules, 1428 pairs: one type 0, through a type 2, separate 1426; cut 121. Without one type: 24 modules, cut 121. Only separate: 24 modules, cut 119.
- luminus_conversion: 58 modules, 4101 pairs: one type 1373, through a type 2277, separate 451; cut 243. Without one type: 42 modules, cut 129. Only separate: 15 modules, cut 21.
- luminus_count: 26 modules, 2786 pairs: one type 576, through a type 1588, separate 622; cut 56. Without one type: 21 modules, cut 48. Only separate: 9 modules, cut 19.
- luminus_rules: 9 modules, 262 pairs: one type 189, through a type 60, separate 13; cut 6. Without one type: 7 modules, cut 6. Only separate: 0 modules, cut 0.
- luminus_terms: 13 modules, 1718 pairs: one type 12, through a type 836, separate 870; cut 66. Without one type: 13 modules, cut 64. Only separate: 8 modules, cut 30.
- luminus_typing: 43 modules, 2943 pairs: one type 703, through a type 1595, separate 645; cut 97. Without one type: 26 modules, cut 82. Only separate: 7 modules, cut 5.
- luminus_values: 10 modules, 1416 pairs: one type 61, through a type 622, separate 733; cut 62. Without one type: 10 modules, cut 49. Only separate: 10 modules, cut 17.
- luminus_values: 9 modules, 386 pairs: one type 278, through a type 108, separate 0; cut 34. Without one type: 3 modules, cut 1. Only separate: 0 modules, cut 0.

Layers (`layering.tsv`, `module_layers.tsv`), and the items the greedy pick needs to end half, 80% and all of the pairs that point up (`upward_items.tsv`):

- luminus_checker: 77 modules in 33 layers; 176 of 2993 pairs point up (exact); items 13 / 40 / 75 of 987.
- luminus_checker_asking: 16 modules in 9 layers; 33 of 548 pairs point up (exact); items 5 / 10 / 16 of 346.
- luminus_checker_report: 5 modules in 4 layers; 2 of 30 pairs point up (exact); items 1 / 1 / 1 of 113.
- luminus_checker_search: 25 modules in 16 layers; 93 of 1668 pairs point up (exact); items 3 / 10 / 25 of 484.
- luminus_checker_state: 18 modules in 7 layers; 35 of 452 pairs point up (exact); items 2 / 5 / 12 of 512.
- luminus_checker_tokens: 25 modules in 16 layers; 121 of 1479 pairs point up (exact); items 9 / 23 / 43 of 596.
- luminus_cli: 8 modules in 6 layers; 1 of 172 pairs point up (exact); items 1 / 1 / 1 of 140.
- luminus_conversion: 59 modules in 22 layers; 243 of 4180 pairs point up (heuristic in 58); items 13 / 40 / 81 of 1235.
- luminus_count: 28 modules in 12 layers; 56 of 2977 pairs point up (exact); items 6 / 17 / 28 of 758.
- luminus_names: 7 modules in 5 layers; 5 of 116 pairs point up (exact); items 1 / 2 / 2 of 172.
- luminus_reduced: 6 modules in 4 layers; 13 of 490 pairs point up (exact); items 2 / 3 / 4 of 173.
- luminus_rules: 9 modules in 4 layers; 6 of 262 pairs point up (exact); items 1 / 2 / 2 of 294.
- luminus_terms: 16 modules in 11 layers; 66 of 2312 pairs point up (exact); items 3 / 8 / 16 of 647.
- luminus_tidy: 20 modules in 7 layers; 5 of 379 pairs point up (exact); items 1 / 2 / 3 of 109.
- luminus_typing: 47 modules in 23 layers; 97 of 3082 pairs point up (exact); items 11 / 24 / 43 of 1301.
- luminus_values: 24 modules in 15 layers; 96 of 3406 pairs point up (exact); items 6 / 19 / 38 of 913.
- luminus_work: 8 modules in 5 layers; 1 of 77 pairs point up (exact); items 1 / 1 / 1 of 259.
- luminus_writer: 5 modules in 3 layers; 4 of 76 pairs point up (exact); items 1 / 1 / 1 of 147.

Item components of 10 or more (`item_components.tsv`), and the shared edges that, removed one by one, leave none above half (`item_unravel.tsv`):

- luminus_checker #1: 279 items, cut 19 places on 6 edges (exact); halved by 3 edges (`check_against` -> `check_form`, `infer` -> `infer_meeting`, `take_up_alone` -> `in_its_place`), leaving 8,6,2.
- luminus_checker_asking #1: 22 items, cut 2 places on 1 edges (exact); halved by 1 edges (`inverted_any` -> `inverted`), leaving none.
- luminus_checker_search #1: 82 items, cut 14 places on 6 edges (exact); halved by 2 edges (`part` -> `part_asked`, `applied` -> `decided`), leaving 36,4.
- luminus_checker_search #2: 11 items, cut 3 places on 1 edges (exact); halved by 1 edges (`intern_level` -> `intern_once`), leaving none.
- luminus_checker_tokens #1: 102 items, cut 15 places on 8 edges (exact); halved by 2 edges (`steps` -> `search_call`, `stages` -> `staged`), leaving 17,6,5,5.
- luminus_conversion #1: 258 items, cut 64 places on 19 edges (exact); halved by 2 edges (`called_value` -> `computed_call`, `run` -> `machine`), leaving 104,26,6,4,3.
- luminus_rules #1: 10 items, cut 6 places on 2 edges (exact); halved by 1 edges (`strictly` -> `strictly_waiting`), leaving 4.
- luminus_typing #1: 39 items, cut 11 places on 5 edges (exact); halved by 1 edges (`infer_written` -> `walk_inferred`), leaving 11.
- luminus_typing #2: 30 items, cut 20 places on 3 edges (exact); halved by 1 edges (`value` -> `of_shape`), leaving 8.
- luminus_values #1: 21 items, cut 12 places on 6 edges (exact); halved by 2 edges (`Neutral` -> `NeutralNode`, `Value` -> `Local`), leaving 10.
- luminus_values #2: 19 items, cut 4 places on 1 edges (exact); halved by 1 edges (`machine` -> `turns`), leaving none.

## 6. The reach of a change

`reach.tsv`, `reach_modules.tsv`, `reach_items.tsv`. Compare within one grain:

- module grain: 502 nodes, 10976 edges, propagation cost 34.5%. Core 76 (15.1%), next 58: multi-core. Core packages: luminus_checker:76.
- item grain: 10605 nodes, 109960 edges, propagation cost 9.7%. Core 279 (2.6%), next 258: hierarchical. Core packages: luminus_checker:279.

The fixes of `history.md` by kind of module: a fix commit counts once in each module where it changed code, so a fix of three modules counts three times, and the rate is per thousand lines of the modules' files:

- core: 76 modules, 34710 lines, 8 fixes by module, 0.23 per thousand lines
- shared: 339 modules, 192778 lines, 317 fixes by module, 1.64 per thousand lines
- control: 6 modules, 2819 lines, 0 fixes by module, 0.0 per thousand lines
- periphery: 81 modules, 8584 lines, 45 fixes by module, 5.24 per thousand lines

## 7. Who writes each field

`field_writers.tsv`; the fields written from the most crates and modules:

- checker::Checker.rules (luminus_checker_state, `pub`): 655 functions (0 assign, 655 borrow) in 139 modules of 6 crates
- checker::Checker.members (luminus_checker_state, `pub`): 110 functions (0 assign, 110 borrow) in 56 modules of 6 crates
- checker::Checker.said (luminus_checker_state, `pub`): 30 functions (0 assign, 30 borrow) in 21 modules of 6 crates
- checker::Checker.scope (luminus_checker_state, `pub`): 70 functions (0 assign, 70 borrow) in 36 modules of 4 crates
- checker::Checker.here (luminus_checker_state, `pub`): 22 functions (0 assign, 22 borrow) in 11 modules of 3 crates
- builder::Writer.builder (luminus_work, `pub`): 58 functions (0 assign, 58 borrow) in 7 modules of 3 crates
- unknowns::UnknownEntry.role (luminus_checker_state, `pub`): 8 functions (8 assign, 0 borrow) in 7 modules of 3 crates
- unknowns::UnknownEntry.place (luminus_checker_state, `pub`): 5 functions (5 assign, 0 borrow) in 4 modules of 3 crates

Against `state.md` (`field_writers_against_state.tsv`): 0 fields of the workspace match 80, exact higher, in borrows 5, scan higher 4, not a count 3.

## 8. The door through `Deref`

`door.tsv`: for each crate, the `pub` methods of the layers of other crates its types reach by `Deref`, and those it calls:

- luminus_work: 1 layers below, 78 methods callable, 41 called (53%)

## 9. A proposal tested

`python3 tools/structure/propose.py <assignment> [--out <file.md>]` (its first lines say the format). An example and its result: `proposal_typing_layers.txt`, `proposal_typing_layers.md`.

# The structure of the compiler, measured

Measured on eacc77d56 (2026-12-06) by `python3 tools/structure/structure.py`, from rustc 1.102.0-nightly (5df8c02af 2026-11-16) (the compiler's own account, through `tools/structure/driver`) and rust-analyzer 1.100.0 (0ef1bc386 2026-11-09) (its index, the second source). The fact base is `compiler/target/structure/facts.sqlite` (`tools/structure/facts.py` gives its tables).

## How exact

Exact for the code `cargo check --workspace --all-targets` compiles: names as the compiler resolved them, a call through a trait naming the trait's method; what a derive or an attribute macro generates is not counted; no code is under a `cfg` other than `test`.

Against the index: of 121211 pairs (owner, item named) of the compiler, the index misses 5600 (4.62%); of its 116690 pairs, the compiler misses 471 (0.40%). Causes in `crosscheck_causes.tsv`, by package in `crosscheck.tsv`.

Uses no name writes, which the measures report as `unwritten`: fields 5572 of 29178, functions 0 of 6711, methods 0 of 22973, trait_methods 14380 of 18193, traits 24 of 50, types 45200 of 68728, variants 0 of 10240 pairs.

## 1. Boundaries

The widest, source only (`boundaries.tsv`):

- luminus_conversion -> luminus_values (declared): 454 items, methods 264, types 74, traits 1, fields 31, variants 78, constants 6
- luminus_typing -> luminus_terms (declared): 424 items, methods 102, trait_methods 10, types 52, traits 3, fields 127, variants 124, constants 6
- luminus_rules -> luminus_terms (declared): 358 items, methods 37, trait_methods 6, types 54, traits 2, fields 90, variants 167, constants 2
- luminus_checker -> luminus_checker_state (declared): 346 items, functions 52, methods 118, trait_methods 23, types 40, traits 9, fields 55, variants 45, constants 1, macros 3
- luminus_checker -> luminus_reduced (declared): 312 items, functions 1, methods 65, types 25, fields 85, variants 136
- luminus_conversion -> luminus_terms (declared): 311 items, methods 46, trait_methods 5, types 37, traits 2, fields 43, variants 176, constants 2
- luminus_values -> luminus_terms (declared): 287 items, methods 56, trait_methods 17, types 38, traits 2, fields 81, variants 90, constants 3
- luminus_typing -> luminus_conversion (declared): 278 items, methods 77, trait_methods 79, types 31, traits 3, fields 37, variants 51
- luminus_checker_tokens -> luminus_typing (through luminus_rules): 262 items, functions 1, methods 109, trait_methods 1, types 41, traits 1, fields 38, variants 71
- luminus_typing -> luminus_values (declared): 259 items, methods 157, types 35, fields 13, variants 51, constants 3

Facades of more than 5 re-exports (`facade.tsv`), source:

- luminus_checker names 100 of the 367 items luminus_rules re-exports and 8 of its 31 own exported items; 595 parts of them
- luminus_checker_tokens names 88 of the 367 items luminus_rules re-exports and 0 of its 31 own exported items; 377 parts of them
- luminus_checker_asking names 78 of the 367 items luminus_rules re-exports and 3 of its 31 own exported items; 347 parts of them
- luminus_checker_state names 73 of the 367 items luminus_rules re-exports and 11 of its 31 own exported items; 254 parts of them
- luminus_checker_search names 69 of the 367 items luminus_rules re-exports and 0 of its 31 own exported items; 372 parts of them
- luminus_checker_report names 40 of the 367 items luminus_rules re-exports and 6 of its 31 own exported items; 359 parts of them
- luminus_names names 32 of the 367 items luminus_rules re-exports and 2 of its 31 own exported items; 188 parts of them
- luminus_cli names 4 of the 367 items luminus_rules re-exports and 3 of its 31 own exported items; 15 parts of them
- luminus_decide names 4 of the 367 items luminus_rules re-exports and 0 of its 31 own exported items; 2 parts of them

## 2. Public surface

7191 items and fields more visible than their module (`public_items.tsv`). Who names or uses them: crate 2499, one other crate 2197, several crates 1840, module 560, nobody 95.
What they could be: keep 5897, private 580, pub(crate) 416, pub(crate) but for tests 97, unused 75, moved to their one user 126.

## 3. Cycles

Modules (`module_cycles.tsv`):

- luminus_checker: 39 modules in a cycle, cut 235 pairs (exact)
- luminus_checker_asking: 12 modules in a cycle, cut 33 pairs (exact)
- luminus_checker_report: 3 modules in a cycle, cut 2 pairs (exact)
- luminus_checker_search: 13 modules in a cycle, cut 64 pairs (exact)
- luminus_checker_state: 10 modules in a cycle, cut 55 pairs (exact)
- luminus_checker_tokens: 25 modules in a cycle, cut 122 pairs (exact)
- luminus_cli: 3 modules in a cycle, cut 1 pairs (exact)
- luminus_conversion: 36 modules in a cycle, cut 142 pairs (exact)
- luminus_count: 18 modules in a cycle, cut 99 pairs (exact)
- luminus_names: 3 modules in a cycle, cut 5 pairs (exact)
- luminus_reduced: 4 modules in a cycle, cut 13 pairs (exact)
- luminus_rules: 9 modules in a cycle, cut 6 pairs (exact)
- luminus_terms: 8 modules in a cycle, cut 75 pairs (exact)
- luminus_typing: 32 modules in a cycle, cut 200 pairs (exact)
- luminus_values: 8 modules in a cycle, cut 73 pairs (exact)
- luminus_work: 2 modules in a cycle, cut 1 pairs (exact)
- luminus_writer: 2 modules in a cycle, cut 3 pairs (exact)

Items, components of more than 10 (`function_cycles.tsv`):

- luminus_checker: 279 items, 588 edges, cut 13 places (exact), over expression:35,places:22,rows:20,loops:19,statements:19,measure:16,operators:15,meetings:13,cells:11,steps:11,ends:10,local:10,literals:9,functions:8,paths:7,front:5,loop_heads:5,records:5,writes:5,root_module:4,arrays:3,constructors:3,decide:3,definition:3,signatures:3,starts:3,tuples:3,environment:2,call:1,casts:1,labels:1,refreezing:1,servers:1,some:1,waits:1
- luminus_checker_asking: 22 items, 24 edges, cut 2 places (exact), over unify:10,heads:6,shapes:3,woken:3
- luminus_checker_search: 82 items, 133 edges, cut 14 places (exact), over deciders:24,valid:16,equality:10,held:7,cases:6,conditional:5,contents:5,decided:4,disjunction:4,judgment:1
- luminus_checker_search: 11 items, 16 edges, cut 2 places (exact), over equality:11
- luminus_checker_tokens: 102 items, 187 edges, cut 15 places (exact), over stages:15,sliced:13,checked:11,address:10,called:10,(root):10,moves:7,mend:6,reinterpreted:6,proof_casts:3,cases:2,fuel:2,pieces:2,facts:1,frozen:1,request:1,viewed:1,waiting:1
- luminus_conversion: 255 items, 572 edges, cut 51 places (exact), over convert:59,reading:32,equality:23,equation:19,layout:18,walk:15,atom_keys:12,rep:10,computation:8,telescope:8,constructors:6,cast:5,judgment:5,arithmetic:4,class:4,unify:4,built:3,checked:3,floats:3,layout_node:3,addresses:2,calls:2,goals:2,weak_head:2,numbers:1,proposition:1,spine:1
- luminus_typing: 103 items, 200 edges, cut 21 places (exact), over forms:41,quote:30,matching:17,entries:6,cells:5,typed:2,numbers:1,writes:1
- luminus_values: 21 items, 34 edges, cut 12 places (exact), over value:21
- luminus_values: 19 items, 32 edges, cut 3 places (exact), over evaluate:19

## 4. Dependencies

`dependencies.tsv`:

- luminus_checker -> luminus_decide (normal): unused
- luminus_checker_tokens -> luminus_decide (normal): unused
- luminus_cli -> luminus_decide (normal): unused
- luminus_count -> luminus_levels (normal): unused
- luminus_typing -> luminus_levels (normal): unused
- luminus_checker -> luminus_levels (normal): thin: luminus_levels::ranks::LeastRanks; luminus_levels::ranks::LeastRanks::new
- luminus_cli -> luminus_checker (normal): thin: luminus_checker::definition::check_block; luminus_checker_report::printer::dump_core; luminus_checker_state::main_of_build::MAIN
- luminus_decide -> luminus_rules (normal): thin: luminus_work::certificate::Reach; luminus_work::certificate::Reach::branches; luminus_work::certificate::Reach::steps; luminus_work::certificate::reach
- luminus_names -> luminus_diagnostics (normal): thin: luminus_diagnostics::diagnostic::Diagnostic
- luminus_writer -> luminus_levels (normal): thin: luminus_levels::facts::Keeping

## 5. What holds each cycle

Module cycles by cause (`cycle_causes.tsv`): pairs inside one type, through a type whose methods sit in several modules, and separate; the modules left in cycles once the first, then the first two, are set aside:

- luminus_checker: 39 modules, 2021 pairs: one type 0, through a type 46, separate 1975; cut 235. Without one type: 39 modules, cut 235. Only separate: 39 modules, cut 233.
- luminus_checker_asking: 12 modules, 444 pairs: one type 0, through a type 249, separate 195; cut 33. Without one type: 12 modules, cut 33. Only separate: 12 modules, cut 21.
- luminus_checker_search: 13 modules, 963 pairs: one type 0, through a type 0, separate 963; cut 64. Without one type: 13 modules, cut 64. Only separate: 13 modules, cut 64.
- luminus_checker_state: 10 modules, 398 pairs: one type 15, through a type 138, separate 245; cut 55. Without one type: 10 modules, cut 55. Only separate: 6 modules, cut 31.
- luminus_checker_tokens: 25 modules, 1359 pairs: one type 0, through a type 2, separate 1357; cut 122. Without one type: 25 modules, cut 122. Only separate: 25 modules, cut 120.
- luminus_conversion: 36 modules, 2031 pairs: one type 884, through a type 976, separate 171; cut 142. Without one type: 25 modules, cut 56. Only separate: 6 modules, cut 12.
- luminus_count: 18 modules, 1282 pairs: one type 164, through a type 594, separate 524; cut 99. Without one type: 13 modules, cut 32. Only separate: 8 modules, cut 18.
- luminus_rules: 9 modules, 79 pairs: one type 15, through a type 51, separate 13; cut 6. Without one type: 7 modules, cut 6. Only separate: 0 modules, cut 0.
- luminus_terms: 8 modules, 1448 pairs: one type 28, through a type 757, separate 663; cut 75. Without one type: 8 modules, cut 58. Only separate: 4 modules, cut 17.
- luminus_typing: 32 modules, 2178 pairs: one type 379, through a type 1425, separate 374; cut 200. Without one type: 25 modules, cut 143. Only separate: 5 modules, cut 3.
- luminus_values: 8 modules, 1903 pairs: one type 240, through a type 1462, separate 201; cut 73. Without one type: 6 modules, cut 34. Only separate: 5 modules, cut 5.

Layers (`layering.tsv`, `module_layers.tsv`), and the items the greedy pick needs to end half, 80% and all of the pairs that point up (`upward_items.tsv`):

- luminus_checker: 39 modules in 19 layers; 235 of 2021 pairs point up (exact); items 18 / 42 / 79 of 923.
- luminus_checker_asking: 16 modules in 10 layers; 33 of 468 pairs point up (exact); items 5 / 10 / 16 of 348.
- luminus_checker_report: 5 modules in 4 layers; 2 of 30 pairs point up (exact); items 1 / 1 / 1 of 113.
- luminus_checker_search: 13 modules in 8 layers; 64 of 963 pairs point up (exact); items 6 / 13 / 25 of 483.
- luminus_checker_state: 14 modules in 5 layers; 55 of 408 pairs point up (exact); items 4 / 11 / 21 of 502.
- luminus_checker_tokens: 25 modules in 15 layers; 122 of 1359 pairs point up (exact); items 9 / 24 / 45 of 591.
- luminus_cli: 8 modules in 6 layers; 1 of 170 pairs point up (exact); items 1 / 1 / 1 of 138.
- luminus_conversion: 37 modules in 20 layers; 142 of 2188 pairs point up (exact); items 11 / 27 / 50 of 1194.
- luminus_count: 20 modules in 9 layers; 99 of 1590 pairs point up (exact); items 3 / 6 / 19 of 703.
- luminus_names: 7 modules in 5 layers; 5 of 116 pairs point up (exact); items 1 / 2 / 2 of 168.
- luminus_reduced: 6 modules in 4 layers; 13 of 493 pairs point up (exact); items 2 / 3 / 4 of 175.
- luminus_rules: 9 modules in 4 layers; 6 of 79 pairs point up (exact); items 1 / 2 / 2 of 282.
- luminus_terms: 11 modules in 9 layers; 75 of 2043 pairs point up (exact); items 2 / 4 / 13 of 657.
- luminus_typing: 36 modules in 16 layers; 200 of 2379 pairs point up (exact); items 11 / 29 / 62 of 1234.
- luminus_values: 12 modules in 7 layers; 73 of 2312 pairs point up (exact); items 7 / 15 / 26 of 773.
- luminus_work: 8 modules in 5 layers; 1 of 120 pairs point up (exact); items 1 / 1 / 1 of 267.
- luminus_writer: 6 modules in 3 layers; 3 of 22 pairs point up (exact); items 2 / 3 / 3 of 135.

Item components of 10 or more (`item_components.tsv`), and the shared edges that, removed one by one, leave none above half (`item_unravel.tsv`):

- luminus_checker #1: 279 items, cut 13 places on 6 edges (exact); halved by 3 edges (`check_against` -> `check_form`, `infer` -> `infer_meeting`, `take_up_alone` -> `in_its_place`), leaving 8,6,2.
- luminus_checker_asking #1: 22 items, cut 2 places on 1 edges (exact); halved by 1 edges (`inverted_any` -> `inverted`), leaving none.
- luminus_checker_search #1: 82 items, cut 14 places on 6 edges (exact); halved by 2 edges (`part` -> `part_asked`, `applied` -> `decided`), leaving 36,4.
- luminus_checker_search #2: 11 items, cut 2 places on 1 edges (exact); halved by 1 edges (`intern_level` -> `intern_once`), leaving none.
- luminus_checker_tokens #1: 102 items, cut 15 places on 8 edges (exact); halved by 2 edges (`steps` -> `search_call`, `stages` -> `staged`), leaving 17,6,5,5.
- luminus_conversion #1: 255 items, cut 51 places on 17 edges (exact); halved by 2 edges (`called_value` -> `computed_call`, `run` -> `machine`), leaving 102,26,6,4,3.
- luminus_rules #1: 10 items, cut 6 places on 2 edges (exact); halved by 1 edges (`strictly` -> `strictly_waiting`), leaving 4.
- luminus_typing #1: 103 items, cut 21 places on 6 edges (exact); halved by 1 edges (`value` -> `of_shape`), leaving 39,8.
- luminus_values #1: 21 items, cut 12 places on 6 edges (exact); halved by 2 edges (`Neutral` -> `NeutralNode`, `Literal` -> `LiteralNode`), leaving 10.
- luminus_values #2: 19 items, cut 3 places on 1 edges (exact); halved by 1 edges (`argument` -> `evaluate`), leaving none.

## 6. The reach of a change

`reach.tsv`, `reach_modules.tsv`, `reach_items.tsv`. Compare within one grain:

- module grain: 338 nodes, 7016 edges, propagation cost 38.7%. Core 39 (11.5%), next 36: multi-core. Core packages: luminus_checker:39.
- item grain: 9989 nodes, 119824 edges, propagation cost 10.6%. Core 279 (2.8%), next 255: hierarchical. Core packages: luminus_checker:279.

The fixes of `history.md` by kind of module: a fix commit counts once in each module where it changed code, so a fix of three modules counts three times, and the rate is per thousand lines of the modules' files:

- core: 39 modules, 31633 lines, 125 fixes by module, 3.95 per thousand lines
- shared: 262 modules, 179980 lines, 467 fixes by module, 2.59 per thousand lines
- control: 6 modules, 2726 lines, 0 fixes by module, 0.0 per thousand lines
- periphery: 31 modules, 3792 lines, 2 fixes by module, 0.53 per thousand lines

## 7. Who writes each field

`field_writers.tsv`; the fields written from the most crates and modules:

- checker::Checker.state (luminus_checker_state, `pub`): 285 functions (0 assign, 285 borrow) in 74 modules of 6 crates
- checker::Checker.rules (luminus_checker_state, `pub`): 103 functions (0 assign, 103 borrow) in 42 modules of 6 crates
- builder::Writer.builder (luminus_work, `pub`): 57 functions (0 assign, 57 borrow) in 7 modules of 3 crates
- unknowns::UnknownEntry.role (luminus_checker_state, `pub`): 8 functions (8 assign, 0 borrow) in 7 modules of 3 crates
- unknowns::UnknownEntry.place (luminus_checker_state, `pub`): 5 functions (5 assign, 0 borrow) in 4 modules of 3 crates
- telescope::Record.telescope (luminus_conversion, `pub`): 5 functions (0 assign, 5 borrow) in 4 modules of 3 crates
- entries::Entries.told (luminus_work, `pub`): 4 functions (0 assign, 4 borrow) in 3 modules of 3 crates
- entries::Entries.kinds_waiting (luminus_work, `pub`): 3 functions (0 assign, 3 borrow) in 3 modules of 3 crates

Against `state.md` (`field_writers_against_state.tsv`): exact higher, in borrows 41, same 29, not a count 15, scan higher 6, exact higher, in assignments 1.

## 8. The door through `Deref`

`door.tsv`: for each crate, the `pub` methods of the layers of other crates its types reach by `Deref`, and those it calls:

- luminus_checker: 10 layers below, 432 methods callable, 228 called (53%)
- luminus_checker_asking: 7 layers below, 398 methods callable, 121 called (30%)
- luminus_checker_search: 8 layers below, 411 methods callable, 102 called (25%)
- luminus_checker_state: 6 layers below, 397 methods callable, 58 called (15%)
- luminus_checker_tokens: 9 layers below, 413 methods callable, 148 called (36%)
- luminus_conversion: 1 layers below, 5 methods callable, 2 called (40%)
- luminus_count: 2 layers below, 119 methods callable, 18 called (15%)
- luminus_rules: 5 layers below, 367 methods callable, 34 called (9%)
- luminus_typing: 3 layers below, 164 methods callable, 58 called (35%)
- luminus_work: 1 layers below, 78 methods callable, 41 called (53%)
- luminus_writer: 4 layers below, 331 methods callable, 33 called (10%)

## 9. A proposal tested

`python3 tools/structure/propose.py <assignment> [--out <file.md>]` (its first lines say the format). An example and its result: `proposal_typing_layers.txt`, `proposal_typing_layers.md`.

# The structure of the compiler, measured

Measured on 57e6fa1d2 (2026-12-07) by `python3 tools/structure/structure.py`, from rustc 1.102.0-nightly (5df8c02af 2026-11-16) (the compiler's own account, through `tools/structure/driver`) and rust-analyzer 1.100.0 (0ef1bc386 2026-11-09) (its index, the second source). The fact base is `compiler/target/structure/facts.sqlite` (`tools/structure/facts.py` gives its tables).

## How exact

Exact for the code `cargo check --workspace --all-targets` compiles: names as the compiler resolved them, a call through a trait naming the trait's method; what a derive or an attribute macro generates is not counted; no code is under a `cfg` other than `test`.

Against the index: of 124251 pairs (owner, item named) of the compiler, the index misses 5920 (4.76%); of its 119430 pairs, the compiler misses 464 (0.39%). Causes in `crosscheck_causes.tsv`, by package in `crosscheck.tsv`.

Uses no name writes, which the measures report as `unwritten`: fields 5625 of 29691, functions 0 of 6746, methods 0 of 23220, trait_methods 14523 of 18419, traits 24 of 50, types 45776 of 69532, variants 0 of 10343 pairs.

## 1. Boundaries

The widest, source only (`boundaries.tsv`):

- luminus_conversion -> luminus_values (declared): 464 items, methods 267, types 78, traits 1, fields 31, variants 81, constants 6
- luminus_typing -> luminus_terms (declared): 424 items, methods 102, trait_methods 10, types 52, traits 3, fields 127, variants 124, constants 6
- luminus_rules -> luminus_terms (declared): 356 items, methods 37, trait_methods 6, types 53, traits 1, fields 90, variants 167, constants 2
- luminus_checker -> luminus_checker_state (declared): 346 items, functions 52, methods 122, trait_methods 20, types 40, traits 8, fields 55, variants 45, constants 1, macros 3
- luminus_checker -> luminus_reduced (declared): 312 items, functions 1, methods 65, types 25, fields 85, variants 136
- luminus_conversion -> luminus_terms (declared): 311 items, methods 46, trait_methods 5, types 37, traits 2, fields 43, variants 176, constants 2
- luminus_values -> luminus_terms (declared): 287 items, methods 56, trait_methods 17, types 38, traits 2, fields 81, variants 90, constants 3
- luminus_typing -> luminus_conversion (declared): 278 items, methods 75, trait_methods 81, types 31, traits 3, fields 35, variants 53
- luminus_checker_tokens -> luminus_typing (through -,luminus_rules): 262 items, functions 1, methods 109, trait_methods 1, types 41, traits 1, fields 38, variants 71
- luminus_typing -> luminus_values (declared): 259 items, methods 157, types 35, fields 13, variants 51, constants 3

Facades of more than 5 re-exports (`facade.tsv`), source:

- luminus_checker names 100 of the 254 items luminus_rules re-exports and 8 of its 28 own exported items; 484 parts of them
- luminus_checker_tokens names 88 of the 254 items luminus_rules re-exports and 0 of its 28 own exported items; 304 parts of them
- luminus_checker_asking names 77 of the 254 items luminus_rules re-exports and 3 of its 28 own exported items; 255 parts of them
- luminus_checker_state names 73 of the 254 items luminus_rules re-exports and 11 of its 28 own exported items; 180 parts of them
- luminus_checker_search names 69 of the 254 items luminus_rules re-exports and 0 of its 28 own exported items; 297 parts of them
- luminus_checker_report names 40 of the 254 items luminus_rules re-exports and 6 of its 28 own exported items; 355 parts of them
- luminus_names names 32 of the 254 items luminus_rules re-exports and 2 of its 28 own exported items; 188 parts of them
- luminus_cli names 4 of the 254 items luminus_rules re-exports and 3 of its 28 own exported items; 15 parts of them
- luminus_decide names 4 of the 254 items luminus_rules re-exports and 0 of its 28 own exported items; 2 parts of them

## 2. Public surface

7351 items and fields more visible than their module (`public_items.tsv`). Who names or uses them: crate 3247, one other crate 2248, several crates 1808, nobody 25, module 23.
What they could be: keep 6999, pub(crate) but for tests 109, pub(crate) 64, unused 25, private 23, moved to their one user 131.

## 3. Cycles

Modules (`module_cycles.tsv`):

- luminus_checker: 76 modules in a cycle, cut 142 pairs (exact)
- luminus_checker_asking: 12 modules in a cycle, cut 33 pairs (exact)
- luminus_checker_report: 3 modules in a cycle, cut 2 pairs (exact)
- luminus_checker_search: 13 modules in a cycle, cut 68 pairs (exact)
- luminus_checker_state: 10 modules in a cycle, cut 53 pairs (exact)
- luminus_checker_tokens: 25 modules in a cycle, cut 121 pairs (exact)
- luminus_cli: 3 modules in a cycle, cut 1 pairs (exact)
- luminus_conversion: 56 modules in a cycle, cut 248 pairs (heuristic, at least 230)
- luminus_count: 21 modules in a cycle, cut 111 pairs (exact)
- luminus_names: 3 modules in a cycle, cut 5 pairs (exact)
- luminus_reduced: 4 modules in a cycle, cut 13 pairs (exact)
- luminus_rules: 9 modules in a cycle, cut 6 pairs (exact)
- luminus_terms: 13 modules in a cycle, cut 66 pairs (exact)
- luminus_tidy: 4 modules in a cycle, cut 5 pairs (exact)
- luminus_typing: 42 modules in a cycle, cut 74 pairs (exact)
- luminus_values: 9 modules in a cycle, cut 34 pairs (exact)
- luminus_values: 8 modules in a cycle, cut 123 pairs (exact)
- luminus_work: 2 modules in a cycle, cut 1 pairs (exact)
- luminus_writer: 2 modules in a cycle, cut 3 pairs (exact)

Items, components of more than 10 (`function_cycles.tsv`):

- luminus_checker: 279 items, 588 edges, cut 19 places (exact), over places::place:22,places::cells:13,termination::order:11,definitions::local:10,statement_end::ends:10,functions::function:9,operators::literals:9,patterns::tree:8,blocks::binding:7,blocks::statement:7,dispatch::forms:6,loops::calls:6,meetings::meeting:6,operators::comparisons:6,operators::operation:6,paths::path_end:6,patterns::rows:6,walk::steps:6,blocks::block:5,calls::written:5,dispatch::taken_up:5,front::bound_in_front:5,loops::loop_heads:5,meetings::decided_early:5,patterns::matches:5,places::records:5,walk::entries:5,writes:5,construction::constructors:4,definitions::root_module:4,termination::fuel:4,calls::call:3,construction::tuples:3,definitions::lifted:3,definitions::types:3,functions::signatures:3,loops::entry:3,loops::join_point:3,loops::jumps:3,loops::local_recursion:3,operators::decide:3,patterns::shared_bodies:3,patterns::sides:3,places::arrays:3,places::starts:3,front::refreezing:2,functions::environment:2,meetings::decision:2,names:2,operators::called:2,places::operand:2,calls::entries:1,construction::some:1,loops::signature:1,operators::waiting:1,paths::labels:1,patterns::casts:1,termination::measure:1,termination::servers:1,termination::waits:1
- luminus_checker_asking: 22 items, 24 edges, cut 2 places (exact), over unify:10,heads:6,shapes:3,woken:3
- luminus_checker_search: 82 items, 133 edges, cut 14 places (exact), over deciders:24,valid:16,equality:10,held:7,cases:6,conditional:5,contents:5,decided:4,disjunction:4,judgment:1
- luminus_checker_search: 11 items, 16 edges, cut 2 places (exact), over equality:11
- luminus_checker_tokens: 102 items, 187 edges, cut 15 places (exact), over stages:15,sliced:13,checked:11,address:10,called:10,(root):10,moves:7,mend:6,reinterpreted:6,proof_casts:3,cases:2,fuel:2,pieces:2,facts:1,frozen:1,request:1,viewed:1,waiting:1
- luminus_conversion: 257 items, 579 edges, cut 67 places (exact), over types::equality:23,reduction::equation:19,layout:17,types::walk:17,comparison::machine:15,arithmetic::atom_keys:12,rep:10,arithmetic::propositions:9,comparison::opened:8,comparison::questions:8,reduction::rules_of_computation:8,types::telescope:8,types::constructors:7,comparison::one_value:6,arithmetic::depth:5,arithmetic::fractions:5,arithmetic::polynomials:5,comparison::waiting:5,reduction::cast:5,types::judgment:5,arithmetic::held_reading:4,arithmetic::number_layers:4,arithmetic::reader:4,comparison::unify:4,types::class:4,comparison::arguments:3,comparison::written:3,layout_node:3,reduction::checked:3,reduction::floats:3,types::built:3,comparison::literals:2,comparison::spines:2,reduction::addresses:2,reduction::held:2,reduction::operands:2,reduction::weak_head:2,types::calls:2,types::goals:2,types::type_of_waiting:2,arithmetic::numbers:1,comparison::matches:1,reduction::case_on_proof:1,reduction::spine:1
- luminus_typing: 39 items, 80 edges, cut 12 places (exact), over finished::walk:39
- luminus_typing: 30 items, 63 edges, cut 20 places (exact), over kernel::readback::quote:30
- luminus_values: 21 items, 34 edges, cut 12 places (exact), over nodes:20,value:1
- luminus_values: 19 items, 32 edges, cut 4 places (exact), over evaluate::machine:10,evaluate::sequences:6,evaluate::program:2,evaluate::opening:1

## 4. Dependencies

`dependencies.tsv`:

- luminus_checker -> luminus_levels (normal): thin: luminus_levels::ranks::LeastRanks; luminus_levels::ranks::LeastRanks::new
- luminus_cli -> luminus_checker (normal): thin: luminus_checker::definitions::block::check_block; luminus_checker_report::printer::dump_core; luminus_checker_state::main_of_build::MAIN
- luminus_decide -> luminus_rules (normal): thin: luminus_work::certificate::Reach; luminus_work::certificate::Reach::branches; luminus_work::certificate::Reach::steps; luminus_work::certificate::reach
- luminus_names -> luminus_diagnostics (normal): thin: luminus_diagnostics::diagnostic::Diagnostic
- luminus_writer -> luminus_levels (normal): thin: luminus_levels::facts::Keeping

## 5. What holds each cycle

Module cycles by cause (`cycle_causes.tsv`): pairs inside one type, through a type whose methods sit in several modules, and separate; the modules left in cycles once the first, then the first two, are set aside:

- luminus_checker: 76 modules, 2754 pairs: one type 149, through a type 409, separate 2196; cut 142. Without one type: 76 modules, cut 137. Only separate: 74 modules, cut 118.
- luminus_checker_asking: 12 modules, 440 pairs: one type 0, through a type 246, separate 194; cut 33. Without one type: 12 modules, cut 33. Only separate: 12 modules, cut 21.
- luminus_checker_search: 13 modules, 964 pairs: one type 0, through a type 0, separate 964; cut 68. Without one type: 13 modules, cut 68. Only separate: 13 modules, cut 68.
- luminus_checker_state: 10 modules, 401 pairs: one type 19, through a type 143, separate 239; cut 53. Without one type: 10 modules, cut 53. Only separate: 6 modules, cut 31.
- luminus_checker_tokens: 25 modules, 1349 pairs: one type 0, through a type 2, separate 1347; cut 121. Without one type: 25 modules, cut 121. Only separate: 25 modules, cut 119.
- luminus_conversion: 56 modules, 3219 pairs: one type 1099, through a type 1707, separate 413; cut 248. Without one type: 30 modules, cut 100. Only separate: 15 modules, cut 21.
- luminus_count: 21 modules, 1629 pairs: one type 200, through a type 805, separate 624; cut 111. Without one type: 16 modules, cut 36. Only separate: 8 modules, cut 16.
- luminus_rules: 9 modules, 79 pairs: one type 15, through a type 51, separate 13; cut 6. Without one type: 7 modules, cut 6. Only separate: 0 modules, cut 0.
- luminus_terms: 13 modules, 1710 pairs: one type 12, through a type 831, separate 867; cut 66. Without one type: 13 modules, cut 64. Only separate: 8 modules, cut 30.
- luminus_typing: 42 modules, 2380 pairs: one type 425, through a type 1567, separate 388; cut 74. Without one type: 20 modules, cut 46. Only separate: 5 modules, cut 4.
- luminus_values: 9 modules, 384 pairs: one type 277, through a type 107, separate 0; cut 34. Without one type: 3 modules, cut 1. Only separate: 0 modules, cut 0.
- luminus_values: 8 modules, 1261 pairs: one type 225, through a type 779, separate 257; cut 123. Without one type: 8 modules, cut 63. Only separate: 8 modules, cut 12.

Layers (`layering.tsv`, `module_layers.tsv`), and the items the greedy pick needs to end half, 80% and all of the pairs that point up (`upward_items.tsv`):

- luminus_checker: 76 modules in 35 layers; 142 of 2754 pairs point up (exact); items 15 / 41 / 69 of 925.
- luminus_checker_asking: 16 modules in 9 layers; 33 of 464 pairs point up (exact); items 5 / 10 / 16 of 345.
- luminus_checker_report: 5 modules in 4 layers; 2 of 30 pairs point up (exact); items 1 / 1 / 1 of 113.
- luminus_checker_search: 13 modules in 8 layers; 68 of 964 pairs point up (exact); items 7 / 14 / 26 of 482.
- luminus_checker_state: 14 modules in 5 layers; 53 of 412 pairs point up (exact); items 4 / 11 / 21 of 491.
- luminus_checker_tokens: 25 modules in 15 layers; 121 of 1349 pairs point up (exact); items 9 / 24 / 44 of 595.
- luminus_cli: 8 modules in 6 layers; 1 of 172 pairs point up (exact); items 1 / 1 / 1 of 139.
- luminus_conversion: 58 modules in 31 layers; 248 of 3457 pairs point up (heuristic in 56); items 9 / 31 / 72 of 1202.
- luminus_count: 23 modules in 10 layers; 111 of 1883 pairs point up (exact); items 3 / 7 / 21 of 771.
- luminus_names: 7 modules in 5 layers; 5 of 116 pairs point up (exact); items 1 / 2 / 2 of 172.
- luminus_reduced: 6 modules in 4 layers; 13 of 490 pairs point up (exact); items 2 / 3 / 4 of 173.
- luminus_rules: 9 modules in 4 layers; 6 of 79 pairs point up (exact); items 1 / 2 / 2 of 282.
- luminus_terms: 16 modules in 11 layers; 66 of 2302 pairs point up (exact); items 3 / 8 / 16 of 644.
- luminus_tidy: 20 modules in 7 layers; 5 of 388 pairs point up (exact); items 1 / 2 / 3 of 113.
- luminus_typing: 47 modules in 23 layers; 74 of 2603 pairs point up (exact); items 7 / 19 / 33 of 1234.
- luminus_values: 21 modules in 13 layers; 157 of 3371 pairs point up (exact); items 11 / 30 / 56 of 792.
- luminus_work: 8 modules in 5 layers; 1 of 121 pairs point up (exact); items 1 / 1 / 1 of 278.
- luminus_writer: 6 modules in 3 layers; 3 of 22 pairs point up (exact); items 2 / 3 / 3 of 135.

Item components of 10 or more (`item_components.tsv`), and the shared edges that, removed one by one, leave none above half (`item_unravel.tsv`):

- luminus_checker #1: 279 items, cut 19 places on 6 edges (exact); halved by 3 edges (`check_against` -> `check_form`, `infer` -> `infer_meeting`, `take_up_alone` -> `in_its_place`), leaving 8,6,2.
- luminus_checker_asking #1: 22 items, cut 2 places on 1 edges (exact); halved by 1 edges (`inverted_any` -> `inverted`), leaving none.
- luminus_checker_search #1: 82 items, cut 14 places on 6 edges (exact); halved by 2 edges (`part` -> `part_asked`, `applied` -> `decided`), leaving 36,4.
- luminus_checker_search #2: 11 items, cut 2 places on 1 edges (exact); halved by 1 edges (`intern_level` -> `intern_once`), leaving none.
- luminus_checker_tokens #1: 102 items, cut 15 places on 8 edges (exact); halved by 2 edges (`steps` -> `search_call`, `stages` -> `staged`), leaving 17,6,5,5.
- luminus_conversion #1: 257 items, cut 67 places on 17 edges (exact); halved by 2 edges (`called_value` -> `computed_call`, `run` -> `machine`), leaving 104,26,6,4,3.
- luminus_rules #1: 10 items, cut 6 places on 2 edges (exact); halved by 1 edges (`strictly` -> `strictly_waiting`), leaving 4.
- luminus_typing #1: 39 items, cut 12 places on 3 edges (exact); halved by 1 edges (`infer_written` -> `walk_inferred`), leaving 11.
- luminus_typing #2: 30 items, cut 20 places on 3 edges (exact); halved by 1 edges (`value` -> `of_shape`), leaving 8.
- luminus_values #1: 21 items, cut 12 places on 6 edges (exact); halved by 2 edges (`Neutral` -> `NeutralNode`, `Value` -> `Local`), leaving 10.
- luminus_values #2: 19 items, cut 4 places on 1 edges (exact); halved by 1 edges (`machine` -> `turns`), leaving none.

## 6. The reach of a change

`reach.tsv`, `reach_modules.tsv`, `reach_items.tsv`. Compare within one grain:

- module grain: 476 nodes, 10466 edges, propagation cost 34.0%. Core 76 (16.0%), next 56: multi-core. Core packages: luminus_checker:76.
- item grain: 10209 nodes, 121282 edges, propagation cost 10.3%. Core 279 (2.7%), next 257: hierarchical. Core packages: luminus_checker:279.

The fixes of `history.md` by kind of module: a fix commit counts once in each module where it changed code, so a fix of three modules counts three times, and the rate is per thousand lines of the modules' files:

- core: 76 modules, 32001 lines, 8 fixes by module, 0.25 per thousand lines
- shared: 313 modules, 184613 lines, 352 fixes by module, 1.91 per thousand lines
- control: 6 modules, 2799 lines, 0 fixes by module, 0.0 per thousand lines
- periphery: 81 modules, 8742 lines, 45 fixes by module, 5.15 per thousand lines

## 7. Who writes each field

`field_writers.tsv`; the fields written from the most crates and modules:

- checker::Checker.state (luminus_checker_state, `pub`): 336 functions (0 assign, 336 borrow) in 107 modules of 6 crates
- checker::Checker.rules (luminus_checker_state, `pub`): 85 functions (0 assign, 85 borrow) in 48 modules of 6 crates
- builder::Writer.builder (luminus_work, `pub`): 57 functions (0 assign, 57 borrow) in 7 modules of 3 crates
- unknowns::UnknownEntry.role (luminus_checker_state, `pub`): 8 functions (8 assign, 0 borrow) in 7 modules of 3 crates
- unknowns::UnknownEntry.place (luminus_checker_state, `pub`): 5 functions (5 assign, 0 borrow) in 4 modules of 3 crates
- types::telescope::Record.telescope (luminus_conversion, `pub`): 5 functions (0 assign, 5 borrow) in 4 modules of 3 crates
- entries::Entries.told (luminus_work, `pub`): 5 functions (0 assign, 5 borrow) in 3 modules of 3 crates
- entries::Entries.kinds_waiting (luminus_work, `pub`): 4 functions (0 assign, 4 borrow) in 3 modules of 3 crates

Against `state.md` (`field_writers_against_state.tsv`): exact higher, in borrows 42, same 27, not a count 15, scan higher 5, 0 fields of the workspace match 2, exact higher, in assignments 1.

## 8. The door through `Deref`

`door.tsv`: for each crate, the `pub` methods of the layers of other crates its types reach by `Deref`, and those it calls:

- luminus_checker: 10 layers below, 424 methods callable, 228 called (54%)
- luminus_checker_asking: 7 layers below, 391 methods callable, 119 called (30%)
- luminus_checker_search: 8 layers below, 403 methods callable, 100 called (25%)
- luminus_checker_state: 6 layers below, 390 methods callable, 56 called (14%)
- luminus_checker_tokens: 9 layers below, 405 methods callable, 146 called (36%)
- luminus_conversion: 1 layers below, 4 methods callable, 2 called (50%)
- luminus_count: 2 layers below, 114 methods callable, 19 called (17%)
- luminus_rules: 5 layers below, 360 methods callable, 34 called (9%)
- luminus_typing: 3 layers below, 159 methods callable, 58 called (36%)
- luminus_work: 1 layers below, 77 methods callable, 41 called (53%)
- luminus_writer: 4 layers below, 324 methods callable, 33 called (10%)

## 9. A proposal tested

`python3 tools/structure/propose.py <assignment> [--out <file.md>]` (its first lines say the format). An example and its result: `proposal_typing_layers.txt`, `proposal_typing_layers.md`.

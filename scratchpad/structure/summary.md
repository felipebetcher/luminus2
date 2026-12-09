# The structure of the compiler, measured

Measured on 3ce34f709+changes (2026-12-09) by `python3 tools/structure/structure.py`, from rustc 1.102.0-nightly (5df8c02af 2026-11-16) (the compiler's own account, through `tools/structure/driver`) and rust-analyzer 1.100.0 (0ef1bc386 2026-11-09) (its index, the second source). The fact base is `compiler/target/structure/facts.sqlite` (`tools/structure/facts.py` gives its tables).

## How exact

Exact for the code `cargo check --workspace --all-targets` compiles: names as the compiler resolved them, a call through a trait naming the trait's method; what a derive or an attribute macro generates is not counted; no code is under a `cfg` other than `test`.

Against the index: of 151980 pairs (owner, item named) of the compiler, the index misses 7481 (4.92%); of its 145905 pairs, the compiler misses 674 (0.46%). Causes in `crosscheck_causes.tsv`, by package in `crosscheck.tsv`.

Uses no name writes, which the measures report as `unwritten`: fields 6391 of 38877, functions 0 of 7905, methods 0 of 26504, trait_methods 6659 of 12360, traits 26 of 51, types 46894 of 74866, variants 0 of 12704 pairs.

## 1. Boundaries

The widest, source only (`boundaries.tsv`):

- luminus_rules_conversion -> luminus_values (declared): 490 items, methods 280, types 77, traits 3, fields 41, variants 83, constants 6
- luminus_rules_typing -> luminus_terms (declared): 427 items, methods 106, trait_methods 10, types 52, traits 3, fields 127, variants 123, constants 6
- luminus_rules -> luminus_terms (declared): 378 items, methods 45, trait_methods 7, types 56, traits 1, fields 100, variants 167, constants 2
- luminus_checker -> luminus_checker_state (declared): 376 items, functions 55, methods 124, trait_methods 15, types 50, traits 8, fields 55, variants 67, constants 1, macros 1
- luminus_backend -> luminus_copies (declared): 317 items, methods 25, types 18, fields 87, variants 187
- luminus_checker -> luminus_abstract_syntax (declared): 313 items, functions 1, methods 66, types 25, fields 85, variants 136
- luminus_rules_conversion -> luminus_terms (declared): 297 items, methods 42, trait_methods 5, types 37, traits 2, fields 40, variants 169, constants 2
- luminus_values -> luminus_terms (declared): 291 items, methods 57, trait_methods 18, types 40, traits 2, fields 81, variants 90, constants 3
- luminus_rules_typing -> luminus_rules_conversion (declared): 287 items, functions 1, methods 73, trait_methods 76, types 33, traits 27, fields 35, variants 42
- luminus_rules_typing -> luminus_values (declared): 279 items, methods 168, types 39, fields 16, variants 53, constants 3

Facades of more than 5 re-exports (`facade.tsv`), source:

- luminus_checker names 112 of the 282 items luminus_rules re-exports and 9 of its 30 own exported items; 507 parts of them
- luminus_checker_tokens names 99 of the 282 items luminus_rules re-exports and 1 of its 30 own exported items; 328 parts of them
- luminus_checker_state names 88 of the 282 items luminus_rules re-exports and 11 of its 30 own exported items; 183 parts of them
- luminus_checker_asking names 86 of the 282 items luminus_rules re-exports and 4 of its 30 own exported items; 263 parts of them
- luminus_checker_theories names 45 of the 282 items luminus_rules re-exports and 2 of its 30 own exported items; 173 parts of them
- luminus_checker_report names 43 of the 282 items luminus_rules re-exports and 9 of its 30 own exported items; 364 parts of them
- luminus_checker_goals names 40 of the 282 items luminus_rules re-exports and 2 of its 30 own exported items; 133 parts of them
- luminus_checker_propositions names 37 of the 282 items luminus_rules re-exports and 2 of its 30 own exported items; 157 parts of them
- luminus_checker_search names 33 of the 282 items luminus_rules re-exports and 0 of its 30 own exported items; 121 parts of them
- luminus_names names 33 of the 282 items luminus_rules re-exports and 1 of its 30 own exported items; 188 parts of them
- luminus_cli names 7 of the 282 items luminus_rules re-exports and 2 of its 30 own exported items; 30 parts of them
- luminus_decision_procedures names 4 of the 282 items luminus_rules re-exports and 0 of its 30 own exported items; 2 parts of them

## 2. Public surface

8629 items and fields more visible than their module (`public_items.tsv`). Who names or uses them: crate 3806, one other crate 2529, several crates 2120, module 143, nobody 31.
What they could be: keep 8042, pub(crate) but for tests 189, private 143, pub(crate) 66, unused 31, moved to their one user 158.

## 3. Cycles

Modules (`module_cycles.tsv`):

- luminus_abstract_syntax: 4 modules in a cycle, cut 13 pairs (exact)
- luminus_checker: 76 modules in a cycle, cut 179 pairs (exact)
- luminus_checker_asking: 13 modules in a cycle, cut 34 pairs (exact)
- luminus_checker_goals: 4 modules in a cycle, cut 13 pairs (exact)
- luminus_checker_propositions: 2 modules in a cycle, cut 13 pairs (exact)
- luminus_checker_report: 3 modules in a cycle, cut 2 pairs (exact)
- luminus_checker_search: 2 modules in a cycle, cut 1 pairs (exact)
- luminus_checker_state: 10 modules in a cycle, cut 38 pairs (exact)
- luminus_checker_theories: 11 modules in a cycle, cut 60 pairs (exact)
- luminus_checker_tokens: 28 modules in a cycle, cut 107 pairs (exact)
- luminus_cli: 3 modules in a cycle, cut 1 pairs (exact)
- luminus_names: 3 modules in a cycle, cut 5 pairs (exact)
- luminus_rules: 13 modules in a cycle, cut 8 pairs (exact)
- luminus_rules_block_in_work: 2 modules in a cycle, cut 1 pairs (exact)
- luminus_rules_conversion: 57 modules in a cycle, cut 235 pairs (exact)
- luminus_rules_layout: 2 modules in a cycle, cut 12 pairs (exact)
- luminus_rules_typing: 43 modules in a cycle, cut 102 pairs (exact)
- luminus_rules_use_count: 26 modules in a cycle, cut 57 pairs (exact)
- luminus_rules_writer: 2 modules in a cycle, cut 4 pairs (exact)
- luminus_terms: 13 modules in a cycle, cut 66 pairs (exact)
- luminus_tidy: 4 modules in a cycle, cut 5 pairs (exact)
- luminus_values: 10 modules in a cycle, cut 80 pairs (exact)
- luminus_values: 9 modules in a cycle, cut 35 pairs (exact)

Items, components of more than 10 (`function_cycles.tsv`):

- luminus_checker: 285 items, 602 edges, cut 19 places (exact), over places::place:22,places::cells:13,termination::order:11,definitions::local:10,meetings::meeting:10,statement_end::ends:10,functions::function:9,operators::literals:9,patterns::tree:8,blocks::binding:7,blocks::statement:7,patterns::rows:7,dispatch::forms:6,loops::calls:6,operators::comparisons:6,operators::operation:6,paths::path_end:6,patterns::matches:6,walk::steps:6,blocks::block:5,calls::written:5,dispatch::taken_up:5,front::bound_in_front:5,loops::loop_heads:5,meetings::decided_early:5,places::records:5,walk::entries:5,writes:5,construction::constructors:4,definitions::root_module:4,termination::fuel:4,calls::call:3,construction::tuples:3,definitions::lifted:3,definitions::types:3,functions::signatures:3,loops::entry:3,loops::join_point:3,loops::jumps:3,loops::local_recursion:3,operators::decide:3,patterns::shared_bodies:3,patterns::sides:3,places::arrays:3,places::starts:3,front::refreezing:2,functions::environment:2,meetings::decision:2,names:2,operators::called:2,places::operand:2,calls::entries:1,construction::some:1,loops::signature:1,operators::waiting:1,paths::labels:1,patterns::casts:1,termination::measure:1,termination::servers:1,termination::waits:1
- luminus_checker_asking: 23 items, 25 edges, cut 2 places (exact), over unify:10,heads:7,shapes:3,woken:3
- luminus_checker_theories: 11 items, 16 edges, cut 3 places (exact), over equality::reading:11
- luminus_checker_tokens: 17 items, 24 edges, cut 8 places (exact), over moves::mend:4,search:4,moves::mend::pieces:2,moves::reinterpreted:2,moves::sliced:2,search::address:2,moves::mend::viewed:1
- luminus_rules_conversion: 239 items, 567 edges, cut 66 places (exact), over types::equality:25,types::walk:19,reduction::equation:17,comparison::machine:15,arithmetic::atom_keys:12,types::telescope:10,comparison::opened:8,comparison::questions:8,reduction::rules_of_computation:8,arithmetic::polynomials:7,arithmetic::reader:7,arithmetic::propositions:6,comparison::one_value:6,reduction::cast:6,types::constructors:6,arithmetic::depth:5,arithmetic::fractions:5,comparison::unify:5,comparison::waiting:5,types::judgment:5,arithmetic::held_reading:4,arithmetic::number_layers:4,types::class:4,comparison::arguments:3,comparison::written:3,reduction::checked:3,reduction::floats:3,reduction::lanes:3,types::goals:3,comparison::literals:2,comparison::spines:2,layer:2,reduction::addresses:2,reduction::held:2,reduction::operands:2,reduction::weak_head:2,types::built:2,types::calls:2,types::type_of_waiting:2,arithmetic::numbers:1,comparison::matches:1,reduction::case_on_proof:1,reduction::spine:1
- luminus_rules_typing: 39 items, 80 edges, cut 11 places (exact), over finished::walk:39
- luminus_rules_typing: 32 items, 67 edges, cut 20 places (exact), over kernel::readback::quote:32
- luminus_values: 23 items, 38 edges, cut 8 places (exact), over nodes:21,value:2
- luminus_values: 19 items, 32 edges, cut 4 places (exact), over evaluate::machine:10,evaluate::sequences:6,evaluate::program:2,evaluate::opening:1

## 4. Dependencies

`dependencies.tsv`:

- luminus_backend -> luminus_target (normal): thin: luminus_target::Target; luminus_target::Target::Arm64Apple; luminus_target::Target::X86_64Linux
- luminus_checker -> luminus_universe_levels (normal): thin: luminus_universe_levels::ranks::LeastRanks; luminus_universe_levels::ranks::LeastRanks::new
- luminus_checker_goals -> luminus_checker_report (normal): thin: luminus_checker_report::printer::field_signs; luminus_checker_report::printer::printed
- luminus_checker_propositions -> luminus_checker_report (normal): thin: luminus_checker_report::blame::blame; luminus_checker_report::printer::field_signs; luminus_checker_report::printer::printed
- luminus_checker_propositions -> luminus_structures (normal): thin: luminus_structures::map::Set; luminus_structures::map::Set::<K>::insert
- luminus_checker_theories -> luminus_checker_report (normal): thin: luminus_checker_report::printer::field_signs
- luminus_checker_theories -> luminus_diagnostics (normal): thin: luminus_diagnostics::code::Code; luminus_diagnostics::code::Code::CompilerFault; luminus_diagnostics::code::Code::EqualityHoleFails; luminus_diagnostics::diagnostic::Message; luminus_diagnostics::diagnostic::Message::new
- luminus_checker_tokens -> luminus_checker_propositions (normal): thin: luminus_checker_propositions::valid::reading::goal; luminus_checker_propositions::valid::reading::size
- luminus_copies -> luminus_terms (normal): thin: luminus_terms::block::Block; luminus_terms::handles::Member
- luminus_decision_procedures -> luminus_rules (normal): thin: luminus_rules_block_in_work::certificate::Reach; luminus_rules_block_in_work::certificate::Reach::branches; luminus_rules_block_in_work::certificate::Reach::steps; luminus_rules_block_in_work::certificate::reach
- luminus_names -> luminus_diagnostics (normal): thin: luminus_diagnostics::diagnostic::Diagnostic
- luminus_rules_typing -> luminus_rules_layout (normal): thin: luminus_rules_layout::layout::TagBytes; luminus_rules_layout::layout::TagBytes::Outside; luminus_rules_layout::layout::tag_bytes
- luminus_rules_writer -> luminus_rules_layout (normal): thin: luminus_rules_layout::EXTERNALS

## 5. What holds each cycle

Module cycles by cause (`cycle_causes.tsv`): pairs inside one type, through a type whose methods sit in several modules, and separate; the modules left in cycles once the first, then the first two, are set aside:

- luminus_checker: 76 modules, 3111 pairs: one type 158, through a type 454, separate 2499; cut 179. Without one type: 76 modules, cut 174. Only separate: 74 modules, cut 157.
- luminus_checker_asking: 13 modules, 559 pairs: one type 3, through a type 299, separate 257; cut 34. Without one type: 13 modules, cut 34. Only separate: 13 modules, cut 27.
- luminus_checker_state: 10 modules, 350 pairs: one type 20, through a type 210, separate 120; cut 38. Without one type: 10 modules, cut 38. Only separate: 8 modules, cut 22.
- luminus_checker_theories: 11 modules, 628 pairs: one type 0, through a type 0, separate 628; cut 60. Without one type: 11 modules, cut 60. Only separate: 11 modules, cut 60.
- luminus_checker_tokens: 28 modules, 1571 pairs: one type 1, through a type 76, separate 1494; cut 107. Without one type: 28 modules, cut 107. Only separate: 28 modules, cut 90.
- luminus_rules: 13 modules, 409 pairs: one type 245, through a type 155, separate 9; cut 8. Without one type: 6 modules, cut 6. Only separate: 0 modules, cut 0.
- luminus_rules_conversion: 57 modules, 3847 pairs: one type 1295, through a type 2088, separate 464; cut 235. Without one type: 44 modules, cut 136. Only separate: 15 modules, cut 21.
- luminus_rules_typing: 43 modules, 2976 pairs: one type 711, through a type 1615, separate 650; cut 102. Without one type: 26 modules, cut 88. Only separate: 7 modules, cut 5.
- luminus_rules_use_count: 26 modules, 2723 pairs: one type 611, through a type 1591, separate 521; cut 57. Without one type: 21 modules, cut 48. Only separate: 10 modules, cut 24.
- luminus_terms: 13 modules, 1722 pairs: one type 12, through a type 841, separate 869; cut 66. Without one type: 13 modules, cut 64. Only separate: 8 modules, cut 30.
- luminus_values: 10 modules, 1466 pairs: one type 62, through a type 718, separate 686; cut 80. Without one type: 10 modules, cut 64. Only separate: 10 modules, cut 17.
- luminus_values: 9 modules, 395 pairs: one type 284, through a type 111, separate 0; cut 35. Without one type: 3 modules, cut 1. Only separate: 0 modules, cut 0.

Layers (`layering.tsv`, `module_layers.tsv`), and the items the greedy pick needs to end half, 80% and all of the pairs that point up (`upward_items.tsv`):

- luminus_abstract_syntax: 6 modules in 4 layers; 13 of 490 pairs point up (exact); items 2 / 3 / 4 of 173.
- luminus_checker: 78 modules in 34 layers; 179 of 3112 pairs point up (exact); items 14 / 40 / 75 of 1030.
- luminus_checker_asking: 17 modules in 9 layers; 34 of 585 pairs point up (exact); items 5 / 10 / 16 of 359.
- luminus_checker_goals: 11 modules in 5 layers; 13 of 154 pairs point up (exact); items 2 / 4 / 5 of 217.
- luminus_checker_propositions: 7 modules in 2 layers; 13 of 55 pairs point up (exact); items 1 / 1 / 1 of 97.
- luminus_checker_report: 5 modules in 4 layers; 2 of 40 pairs point up (exact); items 1 / 2 / 2 of 119.
- luminus_checker_search: 6 modules in 4 layers; 1 of 24 pairs point up (exact); items 1 / 1 / 1 of 54.
- luminus_checker_state: 20 modules in 6 layers; 38 of 514 pairs point up (exact); items 3 / 11 / 18 of 577.
- luminus_checker_theories: 11 modules in 8 layers; 60 of 628 pairs point up (exact); items 2 / 4 / 12 of 192.
- luminus_checker_tokens: 30 modules in 16 layers; 107 of 1637 pairs point up (exact); items 7 / 19 / 36 of 626.
- luminus_cli: 12 modules in 6 layers; 1 of 253 pairs point up (exact); items 1 / 1 / 1 of 174.
- luminus_names: 7 modules in 5 layers; 5 of 123 pairs point up (exact); items 1 / 2 / 2 of 175.
- luminus_rules: 21 modules in 6 layers; 8 of 711 pairs point up (exact); items 1 / 3 / 3 of 392.
- luminus_rules_block_in_work: 8 modules in 5 layers; 1 of 77 pairs point up (exact); items 1 / 1 / 1 of 260.
- luminus_rules_conversion: 59 modules in 30 layers; 235 of 3950 pairs point up (exact); items 14 / 38 / 80 of 1202.
- luminus_rules_layout: 5 modules in 3 layers; 12 of 177 pairs point up (exact); items 1 / 2 / 3 of 96.
- luminus_rules_typing: 47 modules in 26 layers; 102 of 3115 pairs point up (exact); items 11 / 25 / 45 of 1315.
- luminus_rules_use_count: 32 modules in 14 layers; 57 of 3014 pairs point up (exact); items 7 / 20 / 31 of 832.
- luminus_rules_writer: 5 modules in 3 layers; 4 of 79 pairs point up (exact); items 1 / 1 / 1 of 149.
- luminus_terms: 16 modules in 11 layers; 66 of 2319 pairs point up (exact); items 3 / 8 / 16 of 650.
- luminus_tidy: 20 modules in 7 layers; 5 of 381 pairs point up (exact); items 1 / 2 / 3 of 109.
- luminus_values: 24 modules in 16 layers; 115 of 3553 pairs point up (exact); items 7 / 20 / 38 of 961.

Item components of 10 or more (`item_components.tsv`), and the shared edges that, removed one by one, leave none above half (`item_unravel.tsv`):

- luminus_checker #1: 285 items, cut 19 places on 6 edges (exact); halved by 2 edges (`check_against` -> `check_form`, `take_up_alone` -> `in_its_place`), leaving 126,8.
- luminus_checker_asking #1: 23 items, cut 2 places on 1 edges (exact); halved by 1 edges (`inverted_any` -> `inverted`), leaving none.
- luminus_checker_theories #1: 11 items, cut 3 places on 1 edges (exact); halved by 1 edges (`intern_level` -> `intern_once`), leaving none.
- luminus_checker_tokens #1: 17 items, cut 8 places on 3 edges (exact); halved by 1 edges (`chosen` -> `by_head`), leaving 3.
- luminus_rules #1: 10 items, cut 6 places on 2 edges (exact); halved by 1 edges (`strictly` -> `strictly_waiting`), leaving 4.
- luminus_rules_conversion #1: 239 items, cut 66 places on 18 edges (exact); halved by 2 edges (`called_value` -> `computed_call`, `run` -> `machine`), leaving 117,28,4,3.
- luminus_rules_typing #1: 39 items, cut 11 places on 5 edges (exact); halved by 1 edges (`infer_written` -> `walk_inferred`), leaving 11.
- luminus_rules_typing #2: 32 items, cut 20 places on 3 edges (exact); halved by 1 edges (`value` -> `of_shape`), leaving 8.
- luminus_values #1: 23 items, cut 8 places on 4 edges (exact); halved by 1 edges (`Value` -> `ValueForm`), leaving 5,2.
- luminus_values #2: 19 items, cut 4 places on 1 edges (exact); halved by 1 edges (`machine` -> `turns`), leaving none.

## 6. The reach of a change

`reach.tsv`, `reach_modules.tsv`, `reach_items.tsv`. Compare within one grain:

- module grain: 596 nodes, 12274 edges, propagation cost 29.5%. Core 76 (12.8%), next 57: multi-core. Core packages: luminus_checker:76.
- item grain: 11896 nodes, 123607 edges, propagation cost 8.2%. Core 285 (2.4%), next 239: hierarchical. Core packages: luminus_checker:285.

The fixes of `history.md` by kind of module: a fix commit counts once in each module where it changed code, so a fix of three modules counts three times, and the rate is per thousand lines of the modules' files:

- core: 76 modules, 36148 lines, 8 fixes by module, 0.22 per thousand lines
- shared: 383 modules, 206005 lines, 106 fixes by module, 0.51 per thousand lines
- control: 7 modules, 3481 lines, 0 fixes by module, 0.0 per thousand lines
- periphery: 130 modules, 25903 lines, 50 fixes by module, 1.93 per thousand lines

## 7. Who writes each field

`field_writers.tsv`; the fields written from the most crates and modules:

- checker::Checker.rules (luminus_checker_state, `pub`): 673 functions (0 assign, 673 borrow) in 153 modules of 9 crates
- checker::Checker.members (luminus_checker_state, `pub`): 102 functions (0 assign, 102 borrow) in 59 modules of 9 crates
- checker::Checker.said (luminus_checker_state, `pub`): 37 functions (0 assign, 37 borrow) in 24 modules of 6 crates
- checker::Checker.scope (luminus_checker_state, `pub`): 70 functions (0 assign, 70 borrow) in 36 modules of 4 crates
- checker::Checker.here (luminus_checker_state, `pub`): 22 functions (0 assign, 22 borrow) in 11 modules of 3 crates
- builder::Writer.builder (luminus_rules_block_in_work, `pub`): 58 functions (0 assign, 58 borrow) in 7 modules of 3 crates
- unknowns::UnknownEntry.role (luminus_checker_state, `pub`): 8 functions (8 assign, 0 borrow) in 7 modules of 3 crates
- unknowns::UnknownEntry.place (luminus_checker_state, `pub`): 5 functions (5 assign, 0 borrow) in 4 modules of 3 crates

Against `state.md` (`field_writers_against_state.tsv`): 0 fields of the workspace match 80, exact higher, in borrows 5, scan higher 4, not a count 3.

## 8. The door through `Deref`

`door.tsv`: for each crate, the `pub` methods of the layers of other crates its types reach by `Deref`, and those it calls:

- luminus_rules_block_in_work: 1 layers below, 78 methods callable, 40 called (51%)
- luminus_rules_conversion: 1 layers below, 17 methods callable, 14 called (82%)

## 9. A proposal tested

`python3 tools/structure/propose.py <assignment> [--out <file.md>]` (its first lines say the format). An example and its result: `proposal_typing_layers.txt`, `proposal_typing_layers.md`.

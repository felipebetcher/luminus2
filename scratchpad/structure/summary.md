# The structure of the compiler, measured

Measured on 0b93c5ebf (2026-12-06) by `python3 tools/structure/structure.py`, from rustc 1.102.0-nightly (5df8c02af 2026-11-16) (the compiler's own account, through `tools/structure/driver`) and rust-analyzer 1.100.0 (0ef1bc386 2026-11-09) (its index, the second source). The fact base is `compiler/target/structure/facts.sqlite` (`tools/structure/facts.py` gives its tables).

## How exact

Exact for the code `cargo check --workspace --all-targets` compiles: names as the compiler resolved them, a call through a trait naming the trait's method; what a derive or an attribute macro generates is not counted; no code is under a `cfg` other than `test`.

Against the index: of 120498 pairs (owner, item named) of the compiler, the index misses 4902 (4.07%); of its 116688 pairs, the compiler misses 484 (0.41%). Causes in `crosscheck_causes.tsv`, by package in `crosscheck.tsv`.

Uses no name writes, which the measures report as `unwritten`: fields 5558 of 29021, functions 0 of 6710, methods 0 of 22913, trait_methods 11212 of 14941, traits 24 of 50, types 44949 of 68311, variants 0 of 10240 pairs.

## 1. Boundaries

The widest, source only (`boundaries.tsv`):

- luminus_conversion -> luminus_values (declared): 444 items, methods 254, types 74, traits 1, fields 31, variants 78, constants 6
- luminus_typing -> luminus_terms (declared): 424 items, methods 102, trait_methods 10, types 52, traits 3, fields 127, variants 124, constants 6
- luminus_checker -> luminus_checker_state (declared): 359 items, functions 52, methods 118, trait_methods 23, types 41, traits 9, fields 67, variants 45, constants 1, macros 3
- luminus_rules -> luminus_terms (declared): 358 items, methods 37, trait_methods 6, types 54, traits 2, fields 90, variants 167, constants 2
- luminus_checker -> luminus_reduced (declared): 312 items, functions 1, methods 65, types 25, fields 85, variants 136
- luminus_conversion -> luminus_terms (declared): 311 items, methods 46, trait_methods 5, types 37, traits 2, fields 43, variants 176, constants 2
- luminus_values -> luminus_terms (declared): 287 items, methods 56, trait_methods 17, types 38, traits 2, fields 81, variants 90, constants 3
- luminus_typing -> luminus_conversion (declared): 278 items, methods 77, trait_methods 79, types 31, traits 3, fields 37, variants 51
- luminus_checker_tokens -> luminus_typing (through luminus_rules): 261 items, functions 1, methods 109, types 41, traits 1, fields 38, variants 71
- luminus_typing -> luminus_values (declared): 256 items, methods 154, types 35, fields 13, variants 51, constants 3

Facades of more than 5 re-exports (`facade.tsv`), source:

- luminus_checker names 101 of the 367 items luminus_rules re-exports and 8 of its 31 own exported items; 597 parts of them
- luminus_checker_tokens names 87 of the 367 items luminus_rules re-exports and 0 of its 31 own exported items; 374 parts of them
- luminus_checker_asking names 77 of the 367 items luminus_rules re-exports and 3 of its 31 own exported items; 344 parts of them
- luminus_checker_state names 73 of the 367 items luminus_rules re-exports and 11 of its 31 own exported items; 254 parts of them
- luminus_checker_search names 68 of the 367 items luminus_rules re-exports and 0 of its 31 own exported items; 369 parts of them
- luminus_checker_report names 40 of the 367 items luminus_rules re-exports and 6 of its 31 own exported items; 359 parts of them
- luminus_names names 32 of the 367 items luminus_rules re-exports and 2 of its 31 own exported items; 187 parts of them
- luminus_cli names 4 of the 367 items luminus_rules re-exports and 3 of its 31 own exported items; 15 parts of them
- luminus_decide names 4 of the 367 items luminus_rules re-exports and 0 of its 31 own exported items; 2 parts of them

## 2. Public surface

7092 items and fields more visible than their module (`public_items.tsv`). Who names or uses them: crate 2429, one other crate 2214, several crates 1836, module 537, nobody 76.
What they could be: keep 5869, private 557, pub(crate) 387, pub(crate) but for tests 97, unused 56, moved to their one user 126.

## 3. Cycles

Modules (`module_cycles.tsv`):

- luminus_checker: 39 modules in a cycle, cut 239 pairs (heuristic, at least 208)
- luminus_checker_asking: 12 modules in a cycle, cut 33 pairs (exact)
- luminus_checker_report: 3 modules in a cycle, cut 2 pairs (exact)
- luminus_checker_search: 13 modules in a cycle, cut 64 pairs (exact)
- luminus_checker_state: 10 modules in a cycle, cut 55 pairs (exact)
- luminus_checker_tokens: 25 modules in a cycle, cut 122 pairs (heuristic, at least 112)
- luminus_cli: 3 modules in a cycle, cut 1 pairs (exact)
- luminus_conversion: 36 modules in a cycle, cut 146 pairs (heuristic, at least 131)
- luminus_count: 18 modules in a cycle, cut 97 pairs (heuristic, at least 96)
- luminus_names: 3 modules in a cycle, cut 5 pairs (exact)
- luminus_reduced: 4 modules in a cycle, cut 13 pairs (exact)
- luminus_rules: 9 modules in a cycle, cut 6 pairs (exact)
- luminus_terms: 8 modules in a cycle, cut 75 pairs (exact)
- luminus_typing: 32 modules in a cycle, cut 201 pairs (heuristic, at least 197)
- luminus_values: 8 modules in a cycle, cut 73 pairs (exact)
- luminus_work: 2 modules in a cycle, cut 1 pairs (exact)
- luminus_writer: 2 modules in a cycle, cut 3 pairs (exact)

Items, components of more than 10 (`function_cycles.tsv`):

- luminus_checker: 279 items, 588 edges, cut 21 places (heuristic, at least 9), over expression:35,places:22,rows:20,loops:19,statements:19,measure:16,operators:15,meetings:13,cells:11,steps:11,ends:10,local:10,literals:9,functions:8,paths:7,front:5,loop_heads:5,records:5,writes:5,root_module:4,arrays:3,constructors:3,decide:3,definition:3,signatures:3,starts:3,tuples:3,environment:2,call:1,casts:1,labels:1,refreezing:1,servers:1,some:1,waits:1
- luminus_checker_asking: 22 items, 24 edges, cut 2 places (heuristic, at least 2), over unify:10,heads:6,shapes:3,woken:3
- luminus_checker_search: 82 items, 133 edges, cut 24 places (heuristic, at least 14), over deciders:24,valid:16,equality:10,held:7,cases:6,conditional:5,contents:5,decided:4,disjunction:4,judgment:1
- luminus_checker_search: 11 items, 16 edges, cut 2 places (exact), over equality:11
- luminus_checker_tokens: 102 items, 187 edges, cut 21 places (heuristic, at least 13), over stages:15,sliced:13,checked:11,address:10,called:10,(root):10,moves:7,mend:6,reinterpreted:6,proof_casts:3,cases:2,fuel:2,pieces:2,facts:1,frozen:1,request:1,viewed:1,waiting:1
- luminus_conversion: 255 items, 572 edges, cut 78 places (heuristic, at least 42), over convert:59,reading:32,equality:23,equation:19,layout:18,walk:15,atom_keys:12,rep:10,computation:8,telescope:8,constructors:6,cast:5,judgment:5,arithmetic:4,class:4,unify:4,built:3,checked:3,floats:3,layout_node:3,addresses:2,calls:2,goals:2,weak_head:2,numbers:1,proposition:1,spine:1
- luminus_typing: 103 items, 200 edges, cut 24 places (heuristic, at least 19), over forms:41,quote:30,matching:17,entries:6,cells:5,typed:2,numbers:1,writes:1
- luminus_values: 21 items, 34 edges, cut 16 places (heuristic, at least 12), over value:21
- luminus_values: 19 items, 32 edges, cut 6 places (heuristic, at least 3), over evaluate:19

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

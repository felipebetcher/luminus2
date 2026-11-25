(* Engine.v extracted to OCaml for the search (holes.ml), with the checks
   of its statements (Checks.v): natural numbers as native integers. *)
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
From Proof Require Import Engine EngineStatements fixpoint.Information Checks.

Extract Inlined Constant Nat.add => "(+)".
Extract Inlined Constant Nat.mul => "( * )".
Extract Constant Nat.sub => "fun n m -> Stdlib.max 0 (n-m)".
Extract Constant Nat.pred => "fun n -> Stdlib.max 0 (n-1)".
Extract Inlined Constant Nat.ltb => "(<)".
Extract Inlined Constant Nat.leb => "(<=)".
Extract Inlined Constant Nat.eqb => "(=)".
Extract Inlined Constant Init.Nat.ltb => "(<)".
Extract Inlined Constant Init.Nat.leb => "(<=)".
Extract Inlined Constant Nat.max => "Stdlib.max".
Extract Inlined Constant Nat.min => "Stdlib.min".

Extraction "engine.ml" steps propagation_steps decision_steps fault_now start settled_value held store_at class_values
  find_group chain well_formed settled ready_barrier own_step barrier_step step_task waits_on class_of
  made_around decision_of conflicting_in takes_tell failed_at within up_of kind_at step_ends gone roots places_of explanation explanation_of in_work block_around is_root group_decision alike_b frozen_now class_head labelled_steps items_of inform step_on in_equation equation_run covered_b covered_by_run_b groups_in at_rest_b fault_free_b one_head_each_b meetings_of
  wf_clash_free_check wf_items_check covered_refl_check local_check grows_check wf_steps_check ends_grow_check
  ends_read_groups_check meeting_grows_check meeting_joins_check meeting_reads_groups_check rises_checks
  covered_transitive_check start_kept_check run_covers_check completeness_check closed_checks frontier_checks
  ends_alike_check left_by_its_step_check names_are_points_check ends_covered_check.

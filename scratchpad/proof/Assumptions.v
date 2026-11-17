(* What each theorem reported rests on: every one prints "Closed under the
   global context", that is no axiom and nothing admitted. *)
From Proof Require Import Model Coverage Guarantees Exact Reuse Cost.

Print Assumptions deterministic.
Print Assumptions extent.
Print Assumptions grows.
Print Assumptions undo_restores.
Print Assumptions refused_leaves_nothing.
Print Assumptions readings_decide.
Print Assumptions readings_separate.
Print Assumptions told_reaches.
Print Assumptions puts_reach.
Print Assumptions every_operation_is_a_program.
Print Assumptions told_stays_told.
Print Assumptions cells_are_new.
Print Assumptions order_of_telling.
Print Assumptions needed_ask_fact.
Print Assumptions needed_look.
Print Assumptions each_look_sees.
Print Assumptions needed_open.
Print Assumptions needed_define.
Print Assumptions needed_refine.
Print Assumptions needed_context.
Print Assumptions needed_ask_ruled.
Print Assumptions each_edit_is_made.
Print Assumptions needed_tell_and_new_cell.
Print Assumptions depth_by_types.
Print Assumptions attempt_is_an_unnamed_question.
Print Assumptions net_effects_exact.
Print Assumptions puts_exact.
Print Assumptions outside_operations_break_guarantees.
Print Assumptions within_is_run.
Print Assumptions reuse_is_sound.
Print Assumptions record_is_minimal.
Print Assumptions failed_reads_dropped_is_unsound.
Print Assumptions unknown_unrecorded_is_unsound.
Print Assumptions depth_unrecorded_is_unsound.
Print Assumptions refused_tell_is_a_read.
Print Assumptions work_is_linear.
Print Assumptions check_reads_every_item.
Print Assumptions restoring_writes_every_change.

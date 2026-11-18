(* What each theorem rests on: every one is closed under the global
   context, with no axiom and nothing admitted. *)
From Proof Require Import Count Sorting.
Print Assumptions reading_reads_only.
Print Assumptions told_is_its_effect.
Print Assumptions made_inside_reads_only.
Print Assumptions tell_reads_only.
Print Assumptions woken_is_the_index.
Print Assumptions tell_writes.
Print Assumptions put_reads_only.
Print Assumptions view_reads_only.
Print Assumptions view_length.
Print Assumptions key_cost_is_least.
Print Assumptions judge_is_agreement.
Print Assumptions judge_count.
Print Assumptions judging_cost_is_least.
Print Assumptions undo_cost.
Print Assumptions attempt_opens_a_step.
Print Assumptions committed_reads_answers.
Print Assumptions committed_is_by_told.
Print Assumptions committed_is_what_was_told.
Print Assumptions next_item_reads_only.
Print Assumptions waits_outside_reads_only.
Print Assumptions settles_reads_only.
Print Assumptions sorting_needs_height.
From Proof Require Import Frame.
Print Assumptions at_or_after_iff.
Print Assumptions at_or_after_trans.
Print Assumptions at_block_place.
Print Assumptions frame_stays_after_its_mark.
Print Assumptions inner_mark_after.
Print Assumptions not_after_advance.
Print Assumptions start_after.
Print Assumptions hole_made_after_mark.

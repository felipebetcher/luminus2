(* What each theorem of this directory rests on: every one is closed
   under the global context. *)
From Proof Require Import Order Verdict Optimism Determinism Threads Cells Frozen Kernel Change Index Reports Locality Ends.

Print Assumptions every_conductor_ends_alike.
Print Assumptions done_iff_grounded.
Print Assumptions stuck_has_stuck_need.
Print Assumptions ordered_never_waits.
Print Assumptions unordered_waits.
Print Assumptions verdict_on_return_depends_on_order.
Print Assumptions attempt_end_receives_the_refusal.
Print Assumptions settled_verdicts_are_order_free.
Print Assumptions sound_stores_end_alike.
Print Assumptions two_threads_end_alike.
Print Assumptions conflict_in_every_order.
Print Assumptions identity_is_what_made_it.
Print Assumptions shape_is_not_enough.
Print Assumptions counting_is_not_schedule_free.
Print Assumptions woken_cells_are_named_by_their_maker.
Print Assumptions cells_of_two_questions_join.
Print Assumptions top_level_cells_alias.
Print Assumptions final_is_frozen.
Print Assumptions guards_see_alike.
Print Assumptions frame_is_given_back.
Print Assumptions unfinished_snapshot_waits.
Print Assumptions verdict_reads_only_what_crosses.
Print Assumptions any_way_only_refuses.
Print Assumptions admitted_is_valid.
Print Assumptions found_is_admitted.
Print Assumptions again_is_exact.
Print Assumptions redone_iff_a_look_changed.
Print Assumptions redone_is_caused.
Print Assumptions judging_reads_every_entry.
Print Assumptions index_finds_exactly_the_redone.
Print Assumptions redone_cannot_be_reused.
Print Assumptions block_check_never_refuses.
Print Assumptions waking_blocks_never_refuses.
Print Assumptions refusal_over_a_kept_check_waits.
Print Assumptions deterministic.
Print Assumptions more_facts_same_run.
Print Assumptions facts_grow_all.
Print Assumptions completes_more.
Print Assumptions stops_more.
Print Assumptions not_both.
Print Assumptions ended_alike.
Print Assumptions conductor_all.
Print Assumptions conduct_ends.
Print Assumptions ends_alike.

(* What each theorem of this directory rests on. Each prints "Closed
   under the global context": no axiom, nothing admitted. *)
From Proof Require Import Runs Features Listing Readers Handing Trying Form Restriction Relaxation Settled Stages Reached DRules Guarded Trials.

Print Assumptions runs_agree.
Print Assumptions extension.
Print Assumptions unconfined_changes_answers.
Print Assumptions extension_by_question.
Print Assumptions one_listing_free.
Print Assumptions same_key_first_answers.
Print Assumptions every_depends_on_order.
Print Assumptions every_stop_depends_on_order.
Print Assumptions outcomes_order_free.
Print Assumptions two_readers.
Print Assumptions stable_is_needed.
Print Assumptions postponed_is_needed.
Print Assumptions by_term_suffices_for_distinct_parts.
Print Assumptions by_term_misplaces_repeated_parts.
Print Assumptions by_slot_is_exact.
Print Assumptions greedy_depends_on_order.
Print Assumptions shortcut_order_free.
Print Assumptions followed_order_free.
Print Assumptions fields_are_forced.
Print Assumptions pattern_reaches_the_kind.
Print Assumptions restriction_only_refuses.
Print Assumptions relaxation_only_admits.
Print Assumptions common_answers_agree.
Print Assumptions relaxing_a_no_changes_answers.
Print Assumptions runs_agree_design.
Print Assumptions extension_design.
Print Assumptions extension_design_back.
Print Assumptions confined_leaves.
Print Assumptions restriction_settles.
Print Assumptions relaxation_settles.
Print Assumptions both_settle.
Print Assumptions one_never_ambiguous_design.
Print Assumptions one_listing_free_design.
Print Assumptions more_precise_is_chosen.
Print Assumptions stages_end_alike.
Print Assumptions trial_refusal_waits_on_outside.
Print Assumptions runs_agree_where.
Print Assumptions guard_no_passes.
Print Assumptions guarded_extension.
Print Assumptions guard_not_final_waits.
Print Assumptions guard_question_no_passes.
Print Assumptions guard_question_total.
Print Assumptions anything_answers_no.

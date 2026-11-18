(* What each theorem rests on: every one is closed under the global
   context, with no axiom and nothing admitted. *)
From Proof Require Import Terms.
Print Assumptions quote_eval_env.
Print Assumptions quote_eval_identity.
Print Assumptions quote_eval_empty.
Print Assumptions quote_eval_quote.
Print Assumptions eval_quote_not_identity.
Print Assumptions quote_deeper.
Print Assumptions quote_closure.
Print Assumptions alike_quote.
Print Assumptions quote_alike.
Print Assumptions call_reaches_a_hole_through_its_mention.
Print Assumptions contextual_commutes.
From Proof Require Import Least.
Print Assumptions eval_renamed.
Print Assumptions scoped_renamed.
Print Assumptions slots_are_forced.
Print Assumptions scope_needs_slots.
Print Assumptions used_is_forced.
Print Assumptions verdict_is_right.
Print Assumptions used_must_be_exact.
Print Assumptions deep_is_shallow.
From Proof Require Import Shape.
Print Assumptions canonical_renamed.
Print Assumptions canonical_translated_back.
Print Assumptions data_hides_it.
Print Assumptions as_a_part_it_is_found.
Print Assumptions kept_once_has_no_occurrence.
Print Assumptions beside_loses_nothing.
From Proof Require Import Own.
Print Assumptions one_cell_cannot.
Print Assumptions told_at_making_can.
Print Assumptions names_are_stable.
Print Assumptions terms_stay_where_moved.
Print Assumptions levels_in_terms_move.
Print Assumptions indices_in_values_move.
From Proof Require Import Forms.
Print Assumptions canonical_pays_the_body.
Print Assumptions closures_are_not_canonical.
From Proof Require Import Kept.
Print Assumptions kept_is_the_template.
Print Assumptions taken_again_is_answered_again.
Print Assumptions askers_share_no_hole.
Print Assumptions taking_again_is_reading_through.
From Proof Require Import Steps.
Print Assumptions made_eagerly_never_answers.
Print Assumptions asked_answers.
Print Assumptions made_eagerly_pays_the_unread_part.
Print Assumptions each_step_asked_is_needed.

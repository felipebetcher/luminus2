(* Prints what each theorem the catalogue's tables cite rests on. Each
   should print "Closed under the global context": no axiom, nothing
   admitted. *)
From Proof Require Model Coverage Guarantees Exact Reuse Bounds Waiting Designs RefusalModel.
From Catalogue Require Context Remembering Improving TakingBack Refinement Waking Choosing Walks Evidence Limits Reporting Computing Refusals.

(* The model's theorems the tables cite. *)
Print Assumptions Proof.Model.deterministic.
Print Assumptions Proof.Model.extent.
Print Assumptions Proof.Model.undo_restores.
Print Assumptions Proof.Reuse.reuse_is_sound.
Print Assumptions Proof.Reuse.record_is_minimal.
Print Assumptions Proof.Reuse.failed_reads_dropped_is_unsound.
Print Assumptions Proof.Reuse.unknown_unrecorded_is_unsound.
Print Assumptions Proof.Designs.record_is_forced.
Print Assumptions Proof.Guarantees.order_of_telling.
Print Assumptions Proof.Waiting.woken_once_depends_on_order.
Print Assumptions Proof.Exact.puts_exact.
Print Assumptions Proof.Bounds.budget_only_refuses.
Print Assumptions Proof.Bounds.caught_bound_changes_an_answer.

(* Group 1 *)
Print Assumptions Catalogue.Context.positions.
Print Assumptions Catalogue.Context.modes.
Print Assumptions Catalogue.Context.frames.
Print Assumptions Catalogue.Context.languages.
(* Group 2 *)
Print Assumptions Catalogue.Remembering.kept_while_read_same.
Print Assumptions Catalogue.Remembering.stuck_until_told.
Print Assumptions Catalogue.Remembering.refinement_read.
Print Assumptions Catalogue.Remembering.cycles.
Print Assumptions Catalogue.Remembering.position_moves.
Print Assumptions Catalogue.Remembering.made_once.
Print Assumptions Catalogue.Remembering.reads_by_part.
(* Group 3 *)
Print Assumptions Catalogue.Improving.opened_by_steps.
Print Assumptions Catalogue.Improving.least_then_final.
Print Assumptions Catalogue.Improving.strongest_fact.
Print Assumptions Catalogue.Improving.defined_at_the_end.
(* Group 4 *)
Print Assumptions Catalogue.TakingBack.attempt_over_everything.
Print Assumptions Catalogue.TakingBack.what_a_failure_leaves.
Print Assumptions Catalogue.TakingBack.summary_rides_on_waits.
Print Assumptions Catalogue.TakingBack.trial.
Print Assumptions Catalogue.TakingBack.backtracking.
Print Assumptions Catalogue.TakingBack.tentative_fact.
(* Group 5 *)
Print Assumptions Catalogue.Refinement.branch_sees_its_own.
Print Assumptions Catalogue.Refinement.branch_reentered.
Print Assumptions Catalogue.Refinement.outside_unknown.
(* Group 6 *)
Print Assumptions Catalogue.Waking.wait_and_wake.
Print Assumptions Catalogue.Waking.taken_up_later.
Print Assumptions Catalogue.Waking.order_of_waking.
Print Assumptions Catalogue.Waking.attempt_floor.
Print Assumptions Catalogue.Waking.stages.
Print Assumptions Catalogue.Waking.kept_context.
Print Assumptions Catalogue.Waking.lean_then_settle.
Print Assumptions Catalogue.Waking.reserved_slot.
Print Assumptions Catalogue.Waking.owed_to_the_end.
(* Group 7 *)
Print Assumptions Catalogue.Choosing.chain.
Print Assumptions Catalogue.Choosing.vetoes.
Print Assumptions Catalogue.Choosing.chosen_by_data.
Print Assumptions Catalogue.Choosing.stated_rules.
Print Assumptions Catalogue.Choosing.joins.
(* Group 8 *)
Print Assumptions Catalogue.Walks.replay_once.
Print Assumptions Catalogue.Walks.branches_disagree.
Print Assumptions Catalogue.Walks.spent_on_the_path.
Print Assumptions Catalogue.Walks.quiet_walk.
Print Assumptions Catalogue.Walks.in_front.
Print Assumptions Catalogue.Walks.passes_in_order.
Print Assumptions Catalogue.Walks.copies.
Print Assumptions Catalogue.Walks.actions.
Print Assumptions Catalogue.Walks.mentions_checked.
Print Assumptions Catalogue.Walks.tail_puts_are_one_extent.
Print Assumptions Catalogue.Walks.stopped_not_answered.
Print Assumptions Proof.Bounds.more_budget_same_answer.
(* Group 9 *)
Print Assumptions Catalogue.Evidence.certificate_checked.
Print Assumptions Catalogue.Evidence.every_part_read.
Print Assumptions Catalogue.Evidence.same_reading.
Print Assumptions Catalogue.Evidence.tokens_split.
Print Assumptions Catalogue.Evidence.deciders_exchange.
(* Groups 10 and 11 *)
Print Assumptions Catalogue.Limits.loop_stops.
Print Assumptions Catalogue.Limits.one_block_per_shape.
(* Group 12 *)
Print Assumptions Catalogue.Reporting.reported_once.
Print Assumptions Catalogue.Reporting.blame_by_phase.
(* Group 13 *)
Print Assumptions Catalogue.Computing.shortcut_changes_nothing.
Print Assumptions Catalogue.Computing.generative_call.
Print Assumptions Catalogue.Computing.quoted_in_modes.
Print Assumptions Catalogue.Computing.pattern_unification.
(* The variant where a refusal carries a reason *)
Print Assumptions Proof.RefusalModel.deterministic.
Print Assumptions Proof.RefusalModel.undo_restores.
Print Assumptions Catalogue.Refusals.probe.
Print Assumptions Catalogue.Refusals.refusal_is_data.
Print Assumptions Catalogue.Refusals.oracle_try.

(* Prints what each theorem the catalogue's tables cite rests on. Each
   should print "Closed under the global context": no axiom, nothing
   admitted. AttemptUndone.v and Forever.v, over variants of the design,
   print their own. *)
From Proof Require Design DBounds DCore Wakes DExact DPuts DReuse Records.
From Catalogue Require Context Remembering Improving TakingBack Refinement Waking Choosing Walks Evidence Limits Reporting Computing Orders.

(* The design's theorems the tables cite. *)
Print Assumptions Proof.DCore.extent.
Print Assumptions Proof.DCore.undo_restores.
Print Assumptions Proof.DCore.told_stays_told.
Print Assumptions Proof.DBounds.budget_only_refuses.
Print Assumptions Proof.Wakes.every_order_ends_alike.
Print Assumptions Proof.DExact.only_final_gives_values.
Print Assumptions Proof.DPuts.puts_exact.
Print Assumptions Proof.DReuse.reuse_is_sound.
Print Assumptions Proof.Records.record_is_forced.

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
Print Assumptions Catalogue.TakingBack.told_in_the_try_only.
Print Assumptions Catalogue.TakingBack.refusal_settles_over_its_holes.
Print Assumptions Catalogue.TakingBack.probe.
Print Assumptions Catalogue.TakingBack.trial.
Print Assumptions Catalogue.TakingBack.backtracking.
Print Assumptions Catalogue.TakingBack.tentative_fact.
Print Assumptions Catalogue.TakingBack.oracle_try.
Print Assumptions Catalogue.TakingBack.hole_tried_in_either_order.

(* Group 5 *)
Print Assumptions Catalogue.Refinement.branch_reentered.
Print Assumptions Catalogue.Refinement.outside_unknown.

(* Group 6 *)
Print Assumptions Catalogue.Waking.wait_and_wake.
Print Assumptions Catalogue.Waking.taken_up_later.
Print Assumptions Catalogue.Waking.order_of_waking.
Print Assumptions Catalogue.Waking.attempt_settles_its_own.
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

(* Group 9 *)
Print Assumptions Catalogue.Evidence.certificate_checked.
Print Assumptions Catalogue.Evidence.every_part_read.
Print Assumptions Catalogue.Evidence.same_reading.
Print Assumptions Catalogue.Evidence.tokens_split.
Print Assumptions Catalogue.Evidence.deciders_exchange.

(* Groups 10 and 11 *)
Print Assumptions Catalogue.Limits.loop_stops.
Print Assumptions Catalogue.Limits.a_hole_is_its_blocks.
Print Assumptions Catalogue.Limits.shape_is_its_key.
Print Assumptions Catalogue.Limits.threads_name_cells_alike.

(* Group 12 *)
Print Assumptions Catalogue.Reporting.refusal_is_data.
Print Assumptions Catalogue.Reporting.reported_once.
Print Assumptions Catalogue.Reporting.conflict_names_both_tells.
Print Assumptions Catalogue.Reporting.blame_by_phase.

(* Group 13 *)
Print Assumptions Catalogue.Computing.shortcut_changes_nothing.
Print Assumptions Catalogue.Computing.generative_call.
Print Assumptions Catalogue.Computing.quoted_in_modes.
Print Assumptions Catalogue.Computing.pattern_unification.

(* The programs whose verdict followed an order *)
Print Assumptions Catalogue.Orders.greedy_is_unwritable.
Print Assumptions Catalogue.Orders.store_does_not_decide_an_attempt.
Print Assumptions Catalogue.Orders.waking_order_alike.
Print Assumptions Catalogue.Orders.one_teller.

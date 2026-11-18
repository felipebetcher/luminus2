(* Prints what each theorem the boundary's tables cite rests on. Each
   should print "Closed under the global context". *)
From Proof Require DCore DReuse DCoverage DBounds.
From Boundary Require Intake Leaving Diagnostics Inputs.

Print Assumptions Proof.DCore.extent.
Print Assumptions Proof.DReuse.reuse_is_sound.

Print Assumptions Boundary.Intake.names_leave_no_trace.
Print Assumptions Boundary.Intake.place_of_a_shared_part.
Print Assumptions Boundary.Intake.place_in_force.
Print Assumptions Boundary.Intake.kept_check_keeps_its_place.

Print Assumptions Boundary.Leaving.untold_stays_untold.
Print Assumptions Boundary.Leaving.only_the_kernel_admits.
Print Assumptions Boundary.Leaving.what_leaves_is_read.
Print Assumptions Boundary.Leaving.the_way_leaves.

Print Assumptions Boundary.Diagnostics.second_place.
Print Assumptions Boundary.Diagnostics.warning_is_not_a_refusal.
Print Assumptions Boundary.Diagnostics.waking_keeps_every_refusal.
Print Assumptions Boundary.Diagnostics.conflict_names_one_tell_by_order.
Print Assumptions Boundary.Diagnostics.attempted_tell_names_both.

Print Assumptions Proof.DCoverage.readings_decide.
Print Assumptions Proof.DBounds.budget_only_refuses.
Print Assumptions Boundary.Inputs.option_is_read.
Print Assumptions Boundary.Inputs.assumed_is_an_input.
Print Assumptions Boundary.Inputs.order_is_data.
Print Assumptions Boundary.Inputs.exports_leave.

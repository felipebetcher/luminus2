(* Prints what each theorem the disk's tables cite rests on. Each should
   print "Closed under the global context". *)
From Proof Require Records Persist Cutoff.
From Disk Require Fingerprint OnDisk Forgetting Trust Together.

Print Assumptions Proof.Records.record_is_forced.
Print Assumptions Proof.Persist.key_is_forced.
Print Assumptions Proof.Persist.handle_is_not_a_read.
Print Assumptions Proof.Persist.keeping_is_a_policy.
Print Assumptions Proof.Cutoff.cutoff_is_forced.

Print Assumptions Disk.Fingerprint.judged_by_print_is_sound.
Print Assumptions Disk.Fingerprint.a_collision_is_unsound.
Print Assumptions Disk.Fingerprint.sound_iff_exact.
Print Assumptions Disk.Fingerprint.no_print_is_exact.
Print Assumptions Disk.Fingerprint.ids_are_exact.
Print Assumptions Disk.OnDisk.each_look_is_needed.
Print Assumptions Disk.OnDisk.each_look_is_needed_by_some_rule.
Print Assumptions Disk.OnDisk.judged_through_names.
Print Assumptions Disk.Forgetting.evicting_an_inner_record_changes_no_verdict.
Print Assumptions Disk.Forgetting.judging_costs_no_more_than_running.
Print Assumptions Disk.Trust.a_wrong_answer_is_taken.
Print Assumptions Disk.Trust.version_as_a_look.
Print Assumptions Disk.Trust.stale_version_is_unsound.
Print Assumptions Disk.Together.answer_is_decided_by_looks.
Print Assumptions Disk.Together.merged_in_either_order.
Print Assumptions Disk.Together.unsound_record_breaks_the_order.

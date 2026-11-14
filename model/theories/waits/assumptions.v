(** What the theorems of the rule of waits stand on. Each line prints
    "Closed under the global context": no axiom, and nothing admitted. *)

From luminus.waits Require Import termination counterexample bridge logic adequacy.

Print Assumptions no_fair_infinite_run.
Print Assumptions rule_as_written_does_not_end.
Print Assumptions machine_no_fair_infinite_run.
Print Assumptions waits_end.
Print Assumptions wp_plain.
Print Assumptions wp_call.
Print Assumptions wp_self_call.
Print Assumptions wp_wait.
Print Assumptions wp_return.
Print Assumptions wp_spawn.
Print Assumptions wp_make.
Print Assumptions wp_set.
Print Assumptions wp_observe.

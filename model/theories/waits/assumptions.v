(** What the theorems of the rule of waits stand on. Each line prints
    "Closed under the global context": no axiom, and nothing admitted. *)

From luminus.waits Require Import termination counterexample.

Print Assumptions no_fair_infinite_run.
Print Assumptions rule_as_written_does_not_end.

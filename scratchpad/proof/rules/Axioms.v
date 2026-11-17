(* What each theorem of this directory rests on. Each prints "Closed
   under the global context": no axiom, nothing admitted. *)
From Proof Require Import Runs Features.

Print Assumptions runs_agree.
Print Assumptions extension.
Print Assumptions unconfined_changes_answers.

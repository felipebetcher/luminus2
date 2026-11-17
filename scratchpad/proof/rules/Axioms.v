(* What each theorem of this directory rests on. Each prints "Closed
   under the global context": no axiom, nothing admitted. *)
From Proof Require Import Runs Features Listing.

Print Assumptions runs_agree.
Print Assumptions extension.
Print Assumptions unconfined_changes_answers.
Print Assumptions extension_by_question.
Print Assumptions one_listing_free.
Print Assumptions same_key_first_answers.
Print Assumptions every_depends_on_order.
Print Assumptions every_stop_depends_on_order.
Print Assumptions outcomes_order_free.

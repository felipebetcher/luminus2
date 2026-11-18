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
Print Assumptions call_misses_cell.
Print Assumptions contextual_commutes.

(* Engine.v extracted to OCaml for the search (holes.ml), with what
   EngineStatements.v says of the explanation's roots: natural numbers as
   native integers. *)
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
From Proof Require Import Engine EngineStatements.

Extract Inlined Constant Nat.add => "(+)".
Extract Inlined Constant Nat.mul => "( * )".
Extract Constant Nat.sub => "fun n m -> Stdlib.max 0 (n-m)".
Extract Constant Nat.pred => "fun n -> Stdlib.max 0 (n-1)".
Extract Inlined Constant Nat.ltb => "(<)".
Extract Inlined Constant Nat.leb => "(<=)".
Extract Inlined Constant Nat.eqb => "(=)".
Extract Inlined Constant Init.Nat.ltb => "(<)".
Extract Inlined Constant Init.Nat.leb => "(<=)".
Extract Inlined Constant Nat.max => "Stdlib.max".
Extract Inlined Constant Nat.min => "Stdlib.min".

Extraction "engine.ml" steps propagation_steps decision_steps fault_now start settled_value held store_at class_values
  find_group chain well_formed settled ready_barrier own_step barrier_step step_task waits_on held class_of
  made_around decision_of conflicting_in failed_at within up_of kind_at step_ends gone roots places_of.

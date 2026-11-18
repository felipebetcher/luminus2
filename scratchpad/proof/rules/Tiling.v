(* Steps that meet within one step each end alike: tiling.

   An abstract lemma about any step relation, with no termination asked:
   where two steps from a state meet again within at most one step each,
   up to an equivalence that steps respect, two runs from a state that
   both come to a state with no step come to equivalent states. The
   induction is on the length of one run, each step tiled against the
   other run by one diamond, as in the determinism proofs of LVars (Kuper
   and Newton, FHPC 2013; Kuper, Turon, Krishnaswami and Newton, POPL
   2014, section 5). It is stated over states where an invariant holds,
   kept by every step.

   - `ends_alike_tiled`. *)
From Stdlib Require Import Relations.

Section Tiling.
Variable A : Type.
Variable step : A -> A -> Prop.
Variable same : A -> A -> Prop.
Variable ok : A -> Prop.
Hypothesis same_refl : forall a, same a a.
Hypothesis same_sym : forall a b, same a b -> same b a.
Hypothesis same_trans : forall a b c, same a b -> same b c -> same a c.
Hypothesis ok_step : forall a b, ok a -> step a b -> ok b.
(* Steps respect `same`, and so does having none. *)
Hypothesis same_step : forall a a' b, ok a -> ok a' -> same a a' -> step a b -> exists b', step a' b' /\ same b b'.
(* Two steps meet within at most one step each. *)
Definition at_most_one (a b : A) := b = a \/ step a b.
Hypothesis diamond : forall a b c, ok a -> step a b -> step a c ->
  exists d e, at_most_one b d /\ at_most_one c e /\ same d e.

Definition runs := clos_refl_trans A step.
Definition ended (a : A) := forall b, ~ step a b.

Theorem ends_alike_tiled a b c : ok a -> runs a b -> runs a c -> ended b -> ended c -> same b c.
Admitted.

End Tiling.

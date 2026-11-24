(* The step of `Bound`: a decided hole's decision read (`decision_of`). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Proof Require Import Engine fixpoint.Information fixpoint.Ends fixpoint.lemmas.Reads.

Section Bound.
Variable L : language.
Definition is_bound (p : prog) : Prop := exists x k, p = Bound x k.
Definition sound_bound : Prop := local L is_bound.
Definition grows_bound : Prop := grows L is_bound.
Definition closed_bound (s0 : state) : Prop := closed L s0 is_bound.
Definition rises_bound : Prop := rises L is_bound.
Theorem grows_bound_holds : ends_grow L -> grows_bound.
Proof. apply grows_of_replace. intros s i t s' Hp. apply read_replaces. now right; right. Qed.
Theorem sound_bound_holds : sound_bound.
Proof. apply local_of_alike. eapply steps_alike_narrower; [|apply reads_alike]. intros p H; now right; right. Qed.
Theorem rises_bound_holds : chains_nest L -> chains_rise L -> rises_bound.
Proof. apply rises_bound_from_chains. Qed.
End Bound.

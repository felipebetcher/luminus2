(* The step of `AtLeast`: a fact read at least a value (`read`). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Proof Require Import Engine fixpoint.Information fixpoint.Ends fixpoint.lemmas.Reads.

Section AtLeast.
Variable L : language.
Definition is_at_least (p : prog) : Prop := exists f v k, p = AtLeast f v k.
Definition sound_at_least : Prop := local L is_at_least.
Definition grows_at_least : Prop := grows L is_at_least.
Definition closed_at_least (s0 : state) : Prop := closed L s0 is_at_least.
Definition rises_at_least : Prop := rises L is_at_least.
Theorem grows_at_least_holds : ends_grow L -> grows_at_least.
Proof. apply grows_of_replace. intros s i t s' Hp. apply read_replaces. now left. Qed.
Theorem sound_at_least_holds : sound_at_least.
Proof. apply local_of_alike. eapply steps_alike_narrower; [|apply reads_alike]. intros p H; now left. Qed.
Theorem rises_at_least_holds : chains_nest L -> chains_rise L -> rises_at_least.
Proof. apply rises_at_least_from_chains. Qed.
End AtLeast.

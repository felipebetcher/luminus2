(* The step of `TellFact`: a fact told a value, joined into its group's layer, or a conflict (`told_in`, `met_conflict`). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Proof Require Import Engine fixpoint.Information fixpoint.Ends fixpoint.lemmas.Reads fixpoint.lemmas.Heads.

Section TellFact.
Variable L : language.
Definition is_tell_fact (p : prog) : Prop := exists f v k, p = TellFact f v k.
Definition sound_tell_fact : Prop := local L is_tell_fact.
Definition grows_tell_fact : Prop := grows L is_tell_fact.
Definition closed_tell_fact (s0 : state) : Prop := closed L s0 is_tell_fact.
Definition rises_tell_fact : Prop := rises L is_tell_fact.
Theorem sound_tell_fact_holds : sound_tell_fact.
Proof. apply local_of_beside. intros s i t s' A _ Ht Hp HA TA Hs. exact (tell_fact_beside L s i t s' A Hp Ht HA TA Hs). Qed.
Theorem grows_tell_fact_holds : ends_grow L -> covered_refl L -> wf_clash_free L -> grows_tell_fact.
Proof. apply tell_fact_grows. Qed.
End TellFact.

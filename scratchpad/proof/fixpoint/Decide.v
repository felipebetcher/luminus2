(* The step of `Decide`: a decided hole's decision, its rule's, or a conflict with another (`decide`). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Proof Require Import Engine fixpoint.Information fixpoint.Ends fixpoint.lemmas.Foundations fixpoint.lemmas.Reads fixpoint.lemmas.Heads.

Section Decide.
Variable L : language.
Definition is_decide (p : prog) : Prop := exists x v k, p = Decide x v k.
Definition sound_decide : Prop := local L is_decide.
Definition grows_decide : Prop := grows L is_decide.
Definition closed_decide (s0 : state) : Prop := closed L s0 is_decide.
Definition rises_decide : Prop := rises L is_decide.
Theorem sound_decide_holds : sound_decide.
Proof. apply local_of_beside. intros s i t s' A _ _ Hp HA TA Hs. exact (decide_beside L s i t s' A Hp HA TA Hs). Qed.
Theorem grows_decide_holds : ends_grow L -> covered_refl L -> wf_clash_free L -> grows_decide.
Proof. apply decide_grows. Qed.
End Decide.

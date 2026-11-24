(* The step of `Decide`: a decided hole's decision, its rule's, or a conflict with another (`decide`). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Proof Require Import Engine fixpoint.Information fixpoint.lemmas.Foundations fixpoint.lemmas.Reads fixpoint.lemmas.Heads.

Section Decide.
Variable L : language.
Definition is_decide (p : prog) : Prop := exists x v k, p = Decide x v k.
Definition sound_decide : Prop := local L is_decide.
Definition grows_decide : Prop := grows L is_decide.
Definition closed_decide (s0 : state) : Prop := closed L s0 is_decide.
Definition rises_decide : Prop := rises L is_decide.
Theorem sound_decide_holds : sound_decide.
Proof. apply local_of_beside. intros s i t s' A _ _ Hp HA TA Hs. now apply (decide_beside L s i t s' A). Qed.
Theorem rises_decide_holds : chains_nest L -> chains_rise L -> rises_decide.
Proof.
  intros Hnest Hrise I J t s' _ (x & v & k & Hp) Hcov Hf WI WJ _ _ Hs.
  assert (HfJ : failed_at (with_tasks (state_of J) (t :: nil)) (group_of t) = false)
    by (rewrite (failed_at_of_groups (with_tasks (state_of J) (t :: nil)) (state_of J) _ eq_refl); exact Hf).
  unfold step_task in Hs |- *. rewrite Hp in Hs |- *. rewrite HfJ.
  destruct (failed_at (with_tasks (state_of I) (t :: nil)) (group_of t)); [discriminate|].
  destruct (made_around (with_tasks (state_of I) (t :: nil)) (group_of t) (decided_hole x)) eqn:E; [|discriminate].
  rewrite (made_around_rises L I J t _ Hnest Hrise Hcov Hf WI WJ E). eexists; reflexivity.
Qed.
End Decide.

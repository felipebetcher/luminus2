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
Theorem grows_decide_holds : ends_grow L -> wf_clash_free L -> grows_decide.
Proof. apply decide_grows. Qed.
(* Given that nothing on the less's chain of the task's group has failed
   in the more (findings/rises_at_least-reads.md). *)
Theorem rises_decide_given_holds : rises_given L is_decide.
Proof.
  intros I J t s' Hl (x & v & k & Hp) Hcov Hf Hun WI WJ Hq _ Hs.
  unfold step_task in Hs |- *. destruct (waits_for_ever _ _); [discriminate|]. rewrite (failed_SJ I J t Hun).
  destruct (failed_at (with_tasks (state_of I) (t :: nil)) (group_of t)); [discriminate|]. rewrite Hp in Hs |- *.
  destruct (keeping (stack t) (KeptDecide x v)); [eexists; reflexivity|].
  destruct (made_around (with_tasks (state_of I) (t :: nil)) (group_of t) (decided_hole x)) eqn:E; [|discriminate].
  rewrite (made_around_rises L I J t _ Hcov Hun WI WJ E). eexists; reflexivity.
Qed.
End Decide.

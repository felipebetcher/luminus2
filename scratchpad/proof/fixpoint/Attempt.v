(* The step of `Attempt`: an attempt opened: a group of its own, its body a task, the attempt waiting for it (`attempted`). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Proof Require Import Engine fixpoint.Information fixpoint.Ends fixpoint.lemmas.Reads fixpoint.lemmas.Heads fixpoint.lemmas.Bounded.

Section Attempt.
Variable L : language.
Definition is_attempt (p : prog) : Prop := exists body k, p = Attempt body k.
Definition sound_attempt : Prop := local L is_attempt.
Definition grows_attempt : Prop := grows L is_attempt.
Definition closed_attempt (s0 : state) : Prop := closed L s0 is_attempt.
Definition rises_attempt : Prop := rises L is_attempt.
Theorem rises_attempt_holds : rises_attempt.
Proof.
  intros I J t s' _ (body & k & Hp) _ Hun _ _ _ _ Hs. pose proof (unfailed_here _ _ _ Hun) as Hf.
  destruct (attempt_step L _ 0 t body k s' Hp Hs) as (_ & Hc & _).
  exists (attempted L (with_tasks (state_of J) (t :: nil)) 0 t body k).
  unfold step_task. rewrite (step_not_waiting L _ _ _ _ Hs), (step_not_ready L _ _ _ _ Hs), (failed_at_groups _ (state_of J)) by reflexivity. now rewrite Hf, Hp, Hc.
Qed.
Theorem sound_attempt_holds : sound_attempt.
Proof. apply local_of_alike, attempt_alike. Qed.
Theorem grows_attempt_holds : grows_attempt.
Proof. generalize (ends_grow_holds L) (wf_clash_free_holds L). apply grows_of_views. intros s i t s' Hwf Ht Hp. now apply attempt_keeps. Qed.
End Attempt.

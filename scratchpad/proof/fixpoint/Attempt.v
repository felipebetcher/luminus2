(* The step of `Attempt`: an attempt opened: a group of its own, its body a task, the attempt waiting for it (`attempted`). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Proof Require Import Engine fixpoint.Information fixpoint.Ends fixpoint.lemmas.Reads fixpoint.lemmas.Heads.

Section Attempt.
Variable L : language.
Definition is_attempt (p : prog) : Prop := exists body k, p = Attempt body k.
Definition sound_attempt : Prop := local L is_attempt.
Definition grows_attempt : Prop := grows L is_attempt.
Definition closed_attempt (s0 : state) : Prop := closed L s0 is_attempt.
Definition rises_attempt : Prop := rises L is_attempt.
Theorem sound_attempt_holds : sound_attempt.
Proof.
  intros s i t s' _ Hm Hwf Ht (body & k & Hp) Hs.
  destruct (attempt_step L s i t body k s' Hp Hs) as (Hf & Hc & ->).
  exists (attempted L (with_tasks (state_of (items_of s)) (t :: nil)) 0 t body k). split.
  - unfold step_task. rewrite (failed_at_groups _ s) by (cbn; now apply (groups_back L)). now rewrite Hf, Hp, Hc.
  - apply steps_alike_ends. now apply steps_alike_attempted.
Qed.
Theorem grows_attempt_holds : ends_grow L -> grows_attempt.
Proof.
  intros Hends s i t s' Hl _ Hwf Ht (body & k & Hp) Hs _ j Hj Hne.
  destruct (attempt_step L s i t body k s' Hp Hs) as (_ & _ & ->).
  apply Hends; [assumption | exact (attempted_names_apart L s i t body k Hwf Ht Hp) |].
  apply items_opened. now apply (items_replace _ _ t).
Qed.
Theorem rises_attempt_holds : rises_attempt.
Proof.
  intros I J t s' _ (body & k & Hp) _ Hf _ _ _ _ Hs.
  destruct (attempt_step L _ 0 t body k s' Hp Hs) as (_ & Hc & _).
  exists (attempted L (with_tasks (state_of J) (t :: nil)) 0 t body k).
  unfold step_task. rewrite (failed_at_groups _ (state_of J)) by reflexivity. now rewrite Hf, Hp, Hc.
Qed.
End Attempt.

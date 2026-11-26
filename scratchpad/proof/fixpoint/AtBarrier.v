(* The reads a barrier answers (`SettledValue`, `WholeValue`): a task
   steps on one only where a barrier of its chain froze what it reads
   (`barrier_reads_wait_for_a_barrier`), and the step reads that freeze
   (`frozen_read`), whenever it comes. What it reads and that it keeps
   what the state held are proved; that a state at rest is closed under
   it and that it rises with the information are stated. *)
From Stdlib Require Import List.
From Proof Require Import Engine EngineStatements EngineLayer1 fixpoint.Information fixpoint.Ends
  fixpoint.lemmas.Foundations fixpoint.lemmas.Reads fixpoint.lemmas.Bounded.
Import ListNotations.

Section AtBarrier.
Variable L : language.
Definition is_at_barrier (p : prog) : Prop :=
  (exists x k, p = SettledValue x k) \/ (exists f k, p = WholeValue f k).

(* A step of one reads a freeze and replaces the task. *)
Lemma at_barrier_step s i t s' : is_at_barrier (program t) -> step_task L s i t = Some s' ->
  exists p from, frozen_read s t = Some (p, from) /\ s' = replace s i [reading s t p from].
Proof.
  intros Hp Hs. unfold step_task in Hs. destruct (waits_for_ever _); [discriminate|]. destruct (ready_choice _ _); [discriminate|].
  destruct (failed_at s (group_of t)); [discriminate|].
  destruct Hp as [(x & k & Hp)|(f & k & Hp)]; rewrite Hp in Hs;
    destruct (frozen_read s t) as [[p from]|]; try discriminate; injection Hs as <-; eauto.
Qed.

Theorem grows_at_barrier : grows L is_at_barrier.
Proof.
  generalize (ends_grow_holds L) (wf_clash_free_holds L). apply grows_of_replace.
  intros s i t s' Hp Hs. destruct (at_barrier_step s i t s' Hp Hs) as (p & from & _ & ->). eauto.
Qed.

Theorem sound_at_barrier : local L is_at_barrier.
Proof.
  apply local_of_alike. intros s i t s' A Hm Ht Hp HA TA Hs.
  destruct (at_barrier_step s i t s' Hp Hs) as (p & from & Hr & ->).
  exists (replace A 0 [reading s t p from]), [reading s t p from].
  split.
  { unfold step_task. destruct (waits_for_ever t) eqn:W.
    { unfold step_task in Hs. rewrite W in Hs. discriminate. }
    destruct (ready_choice L t) eqn:Rc.
    { unfold step_task in Hs. rewrite W, Rc in Hs. discriminate. }
    rewrite (failed_alike s A _ HA). destruct (failed_at s (group_of t)) eqn:F.
    { unfold step_task in Hs. rewrite W, Rc, F in Hs. discriminate. }
    rewrite (frozen_read_alike s A t HA).
    destruct Hp as [(x & k & Hp)|(f & k & Hp)]; rewrite Hp; rewrite Hr, (reading_alike s A t p from HA); reflexivity. }
  split; [now apply replace_alike|]. split; [reflexivity|exact (tasks_replace_alone A t 0 _ TA eq_refl)].
Qed.

Definition closed_at_barrier (s0 : state) : Prop := closed L s0 is_at_barrier.
Definition rises_at_barrier : Prop := rises L is_at_barrier.
End AtBarrier.

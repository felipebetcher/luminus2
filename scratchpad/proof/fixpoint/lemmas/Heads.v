(* What the verbs `HeadOf`, `Decide`, `TellFact` and `Attempt` are proved
   from. A step of `Attempt` replaces its task and adds a group, a task
   and a waiter, so it keeps what the state held where the end of a step
   does (`ends_grow`); it is taken wherever its group has not failed and
   its run is no choice's, so it rises with any information. *)
From Stdlib Require Import List.
From Proof Require Import Engine fixpoint.Information fixpoint.Ends fixpoint.lemmas.Reads.
Import ListNotations.

Section Heads.
Variable L : language.

(* A state that adds a task, a group and a waiter in front holds what the
   state held. *)
Lemma items_opened s u h w f m j :
  In j (items_of s) ->
  In j (items_of (State (u :: tasks s) (h :: groups s) (w :: awaiting s) (choices s) (aside s) (verdicts s) (conflicts s) f m)).
Proof.
  unfold items_of; simpl. intros Hj.
  apply in_app_or in Hj as [Hj|Hj]; [right; apply in_or_app; left; apply in_or_app; now right|].
  right. apply in_or_app; right.
  apply in_app_or in Hj as [Hj|Hj]; [now right; apply in_or_app; left|].
  right. apply in_or_app; right.
  apply in_app_or in Hj as [Hj|Hj]; [now right; apply in_or_app; left|].
  right. apply in_or_app; now right.
Qed.

(* A step of an attempt opens it, where it steps at all. *)
Lemma attempt_step s i t body k s' :
  program t = Attempt body k -> step_task L s i t = Some s' ->
  failed_at s (group_of t) = false /\ choosing L t = false /\ s' = attempted L s i t body k.
Proof.
  intros Hp Hs. unfold step_task in Hs. rewrite Hp in Hs.
  destruct (failed_at s (group_of t)); [discriminate|].
  destruct (choosing L t); [discriminate|]. now injection Hs as <-.
Qed.
End Heads.

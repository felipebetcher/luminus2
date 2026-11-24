(* `alike_steps_alike` (EngineStatements.v) where the step is a barrier's
   decision: a state alike to one whose barrier decides runs to a state
   alike to the decision's end. It is the barrier's case of the
   statement (`alike_steps_alike_barrier_of_all`), and rests on the
   search: `alike_steps_alike_barrier` in `search/checks_reads.ml`
   checks it on every barrier's decision, against the state with every
   list reversed, and with PAIRS set against every state of the program
   alike to it.

   Its proof would carry `alike` through every branch of `barrier_step`:
   the choice opened as a trial (`rehomed`), the freezes and the readers
   they answer, the least read left open, the stuck groups refused
   (`ended`, `cleared`), and the end of the step (`refuted`). The state
   alike may hold equation tasks the other has run (`holds_task`), so
   the run that matches the decision first runs those, a step of
   another verb each. *)
From Stdlib Require Import List.
From Proof Require Import Engine EngineStatements necessary.Barrier necessary.BarrierStays.
Import ListNotations.

Section AlikeBarrier.
Variable L : language.

Definition alike_steps_alike_barrier : Prop :=
  forall s1 s2 g d, laws L -> reached L s1 -> mode_of s1 = Running -> fault_free L s1 -> alike L s1 s2 ->
    barrier_decision L s1 g = Some d -> exists s2', runs L s2 s2' /\ alike L (step_ends L d) s2'.

(* A barrier's decision on a running state with no fault is a step. *)
Lemma barrier_decision_steps s g d : mode_of s = Running -> fault_free L s ->
  barrier_decision L s g = Some d -> step L s (step_ends L d).
Proof.
  intros M (F & N) Hd. destruct (ready_of_decision L s g d Hd) as [R G].
  destruct (ready_found L s g R) as (h & Hh & E).
  unfold step, steps. rewrite F, N, M. apply in_map. apply in_or_app. right.
  unfold decision_steps. apply in_flat_map. exists h. split; [exact Hh|]. rewrite E, G. now left.
Qed.

Theorem alike_steps_alike_barrier_of_all : alike_steps_alike L -> alike_steps_alike_barrier.
Proof.
  intros H s1 s2 g d Hl R M F A Hd. exact (H s1 s2 (step_ends L d) Hl R M A (barrier_decision_steps s1 g d M F Hd)).
Qed.
End AlikeBarrier.

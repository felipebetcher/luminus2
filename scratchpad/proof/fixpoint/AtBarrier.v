(* The reads a barrier answers (`SettledValue`, `WholeValue`): no task steps
   on them (`barrier_reads_wait_for_a_barrier`), so each part of the fixed
   point holds of them at once. *)
From Proof Require Import Engine EngineStatements EngineLayer1 fixpoint.Information.

Section AtBarrier.
Variable L : language.
Definition is_at_barrier (p : prog) : Prop :=
  (exists x k, p = SettledValue x k) \/ (exists f k, p = WholeValue f k).

Lemma at_barrier_waits s i t : is_at_barrier (program t) -> step_task L s i t = None.
Proof. intros H; apply (barrier_reads_wait_for_a_barrier L); exact H. Qed.

Theorem sound_at_barrier : local L is_at_barrier.
Proof. intros s i t s' _ _ _ _ Hp Hs. now rewrite at_barrier_waits in Hs. Qed.

Theorem grows_at_barrier : grows L is_at_barrier.
Proof. intros s i t s' _ _ _ _ Hp Hs. now rewrite at_barrier_waits in Hs. Qed.

Theorem closed_at_barrier s0 : closed L s0 is_at_barrier.
Proof. intros H s I t s'' _ _ _ _ _ _ _ _ _ _ Hp _ Hs. now rewrite at_barrier_waits in Hs. Qed.

Theorem rises_at_barrier : rises L is_at_barrier.
Proof. intros I J t s' _ Hp _ _ _ _ _ _ Hs. now rewrite at_barrier_waits in Hs. Qed.
End AtBarrier.

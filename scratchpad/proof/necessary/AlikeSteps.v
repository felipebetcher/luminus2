(* `alike_steps_alike` (EngineStatements.v), split by verb: its case of
   a step of a task whose program [P] admits, before the step's end. The
   statement is assembled from the cases of every verb and of a group's
   own steps.

   - `alike_steps_alike_tell` rests on the search's check of pairs of
     reached states (`PAIRS=1 sh search/holes.sh`, the tally
     `alike_steps_alike (pairs of states reached) Tell`). A proof needs
     the tell's meeting to read the views alone, of states whose layers
     differ: its classes, canonical members, the equations posted around,
     and the refutation at the end of the step.
   - `alike_steps_alike_ret` is false: an equation task held by its
     classes alone accepts where the other state has no task
     (fixpoint/findings/alike_steps_alike_ret-tell.md). *)
From Stdlib Require Import List.
From Proof Require Import Engine EngineStatements fixpoint.Tell fixpoint.Ret.
Import ListNotations.

Section AlikeSteps.
Variable L : language.

Definition alike_steps_alike_by (P : prog -> Prop) : Prop :=
  forall s1 s2 i t r, laws L -> reached L s1 -> mode_of s1 = Running -> alike L s1 s2 -> fault_free L s1 ->
    nth_error (tasks s1) i = Some t -> P (program t) -> step_task L s1 i t = Some r ->
    exists s2', runs L s2 s2' /\ alike L (step_ends L r) s2'.

Definition alike_steps_alike_tell : Prop := alike_steps_alike_by is_tell.
Definition alike_steps_alike_ret : Prop := alike_steps_alike_by is_ret.
End AlikeSteps.

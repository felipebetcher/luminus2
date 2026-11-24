(* An explaining state steps to one state at most: the explanation takes
   one order, the least name's move first, else the least group's
   decision (`explaining_step`). So of two steps of tasks taken in either
   order from an explaining state, at most one order is on the run, and
   whether the two orders keep alike sources (`sources_commute`,
   Explanation.v) says nothing of a state the explanation reaches. A
   running run keeps no sources (`kept_sources`). *)
From Stdlib Require Import List.
From Proof Require Import Engine EngineStatements.
Import ListNotations.

Section ExplainingSteps.
Variable L : language.

Theorem explaining_steps_one s a b : mode_of s = Explaining -> In a (steps L s) -> In b (steps L s) -> a = b.
Proof.
  intros M. unfold steps. destruct (faulted s); [intros []|].
  destruct (fault_now L s); [intros [<-|[]] [<-|[]]; reflexivity|]. rewrite M.
  unfold explaining_step. cbv zeta.
  destruct (least _ (flat_map _ (indexed (tasks s)))) as [[? r]|];
    [|destruct (least _ (flat_map _ (groups s))) as [[? r]|]];
    cbn; [intros [<-|[]] [<-|[]]; reflexivity..|intros []].
Qed.
End ExplainingSteps.

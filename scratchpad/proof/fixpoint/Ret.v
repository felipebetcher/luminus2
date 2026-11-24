(* The step of `Ret`: the end of a run: an answer returned to its frame (`back_to`): to the asker, to a group's body, to a required answer, to an equation or an action's run. Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Stdlib Require Import List.
From Proof Require Import Engine fixpoint.Information fixpoint.lemmas.Foundations fixpoint.lemmas.Reads.
Import ListNotations.

Section Ret.
Variable L : language.
Definition is_ret (p : prog) : Prop := exists r, p = Ret r.
Definition sound_ret : Prop := local L is_ret.
Definition grows_ret : Prop := grows L is_ret.
Definition closed_ret (s0 : state) : Prop := closed L s0 is_ret.
Definition rises_ret : Prop := rises L is_ret.

(* A return steps wherever its group has not failed, but where its frame is
   a block's or another group's body: neither reads the information. *)
Theorem rises_ret_holds : rises_ret.
Proof.
  intros I J t s' _ [r Hr] _ HJ _ Hs.
  assert (Hf : failed_at (with_tasks (state_of J) [t]) (group_of t) = false)
    by (rewrite <- HJ; now apply failed_at_groups).
  revert Hs. unfold step_task. rewrite Hf, Hr.
  destruct (failed_at (with_tasks (state_of I) [t]) (group_of t)); [discriminate|].
  destruct (stack t) as [|[] ?]; try destruct (same_path (group_of t) _); try destruct l;
    intros H; try discriminate; eexists; reflexivity.
Qed.
End Ret.

(* The statements of `fixpoint/Assembly.v` and of `ends_from_the_fixed_point`
   proved, and what they rest on of the engine itself: a run of
   propagation is a `path`, a state no task steps in is `at_rest`, and a
   task's place in the list is its index. *)
From Stdlib Require Import List Arith Lia Relations.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.Assembly.
Import ListNotations.

(* ------------------------------------------------------------ indices *)

Lemma in_combine_seq {A} (l : list A) k i t :
  nth_error l i = Some t -> In (k + i, t) (combine (seq k (length l)) l).
Proof.
  revert k i. induction l as [|a l IH]; intros k i H; [destruct i; discriminate|].
  destruct i as [|i]; simpl in *.
  - inversion H; subst. left. f_equal. lia.
  - right. replace (k + S i) with (S k + i) by lia. apply IH, H.
Qed.

Lemma combine_seq_nth {A} (l : list A) k i t :
  In (i, t) (combine (seq k (length l)) l) -> k <= i /\ nth_error l (i - k) = Some t.
Proof.
  revert k. induction l as [|a l IH]; intros k H; [contradiction|].
  destruct H as [H|H].
  - inversion H; subst. rewrite Nat.sub_diag. split; [lia|reflexivity].
  - apply IH in H. destruct H as [Hk H]. split; [lia|].
    replace (i - k) with (S (i - S k)) by lia. exact H.
Qed.

Lemma in_indexed {A} (l : list A) i t : nth_error l i = Some t -> In (i, t) (indexed l).
Proof. intros H. exact (in_combine_seq l 0 i t H). Qed.

Lemma indexed_nth {A} (l : list A) i t : In (i, t) (indexed l) -> nth_error l i = Some t.
Proof. intros H. apply combine_seq_nth in H. rewrite Nat.sub_0_r in H. apply H. Qed.

Section Runs.
Variable L : language.

(* A step of propagation is a task's step, at its index, and the end of
   the step. *)
Lemma propagation_step_task s s' :
  propagation_step L s s' ->
  fault_free L s /\ exists i t s1, nth_error (tasks s) i = Some t /\ step_task L s i t = Some s1 /\ s' = step_ends L s1.
Proof.
  intros [Hf Hin]. split; [exact Hf|].
  apply in_map_iff in Hin. destruct Hin as [s1 [Hs' Hin]].
  unfold propagation_steps in Hin. apply in_flat_map in Hin. destruct Hin as [[i t] [Hit Hin]].
  simpl in Hin. destruct (step_task L s i t) as [s2|] eqn:E; [|contradiction].
  destruct Hin as [Hin|[]]; subst.
  exists i, t, s1. split; [apply indexed_nth, Hit|]. split; [exact E|reflexivity].
Qed.

Lemma task_step_propagates s i t s1 :
  fault_free L s -> nth_error (tasks s) i = Some t -> step_task L s i t = Some s1 ->
  propagation_step L s (step_ends L s1).
Proof.
  intros Hf Hn Hs. split; [exact Hf|]. apply in_map.
  unfold propagation_steps. apply in_flat_map. exists (i, t). split; [apply in_indexed, Hn|].
  simpl. rewrite Hs. left. reflexivity.
Qed.

(* A run of propagation is a path. *)
Lemma path_of_propagates s0 s : propagates L s0 s -> exists H, path L s0 H s.
Proof.
  intros Hp. apply clos_rt_rt1n in Hp. induction Hp as [s|s s1 s2 Hs _ [H Hpath]].
  - exists []. constructor.
  - exists (s1 :: H). econstructor; eassumption.
Qed.

(* A state no step of propagation leaves, and fault free, is at rest. *)
Lemma at_rest_of_no_step s : fault_free L s -> (forall s', ~ propagation_step L s s') -> at_rest L s.
Proof.
  intros Hf Hno i t Hn. destruct (step_task L s i t) as [s1|] eqn:E; [|reflexivity].
  exfalso. apply (Hno (step_ends L s1)). eapply task_step_propagates; eassumption.
Qed.
End Runs.

(* ------------------------------------------------------------ the end *)

Theorem ends_from_the_fixed_point L : Information.ends_from_the_fixed_point L.
Proof.
  intros Hfix s s1 s2 Hl Hr Hm Hp1 Hn1 Hf1 Ho1 Hp2 Hn2 Hf2 Ho2.
  destruct (path_of_propagates L s s1 Hp1) as [H1 Hpath1].
  destruct (path_of_propagates L s s2 Hp2) as [H2 Hpath2].
  apply (Hfix s Hr Hm H1 s1 H2 s2); try assumption; apply at_rest_of_no_step; assumption.
Qed.

(* What the assembly of the fixed point rests on, of the engine itself: a
   run of propagation is a `path`, a state no task steps in is `at_rest`,
   a task's place in the list is its index, no step of a task changes
   the mode, and a value is in its own class. With them,
   `ends_from_the_fixed_point` of Information.v, which is frozen. *)
From Stdlib Require Import List Arith Lia Relations.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.lemmas.Foundations EngineLayer1.
Import ListNotations.

(* ------------------------------------------------------------ classes *)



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

(* A task the items hold is a task of the state. *)
Lemma task_in_items s t : In (ITask t) (items_of s) -> In t (tasks s).
Proof.
  unfold items_of. intros H.
  apply in_app_or in H; destruct H as [H|H].
  - apply in_flat_map in H. destruct H as [h [_ H]]. unfold group_items in H.
    destruct H as [H|H]; [discriminate|].
    repeat (apply in_app_or in H; destruct H as [H|H]);
      try (apply in_map_iff in H; destruct H as [? [H _]]; discriminate).
    destruct (main h); cbn in H; [destruct H as [H|[]]; discriminate|contradiction].
  - apply in_app_or in H; destruct H as [H|H].
    + apply in_map_iff in H. destruct H as [u [E H]]. injection E as <-. exact H.
    + repeat (apply in_app_or in H; destruct H as [H|H]); apply in_map_iff in H; destruct H as [? [H _]]; discriminate.
Qed.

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

(* ------------------------------------------------------------ the mode *)

Section Mode.
Variable L : language.

Lemma mode_edit_group s g f : mode_of (edit_group s g f) = mode_of s.
Proof. unfold edit_group; destruct (find_group s g); reflexivity. Qed.

Lemma mode_met_conflict s g c on : mode_of (met_conflict s g c on) = mode_of s.
Proof.
  unfold met_conflict; destruct (explained s g); apply mode_edit_group.
Qed.

Lemma mode_fold {A} (F : state -> A -> state) l s :
  (forall s' x, mode_of (F s' x) = mode_of s') -> mode_of (fold_left F l s) = mode_of s.
Proof. intros HF; revert s; induction l as [|x l IH]; intros s; [reflexivity|]. cbn; now rewrite IH, HF. Qed.

Lemma mode_made_in s g x : mode_of (made_in s g x) = mode_of s.
Proof. apply mode_edit_group. Qed.

Lemma mode_make_parts s g x h n : mode_of (make_parts s g x h n) = mode_of s.
Proof. unfold make_parts; apply mode_fold; intros; apply mode_fold; intros; apply mode_made_in. Qed.

Lemma mode_two_decisions s g x : mode_of (two_decisions L s g x) = mode_of s.
Proof. unfold two_decisions. destruct (same_path g []); [reflexivity|apply mode_met_conflict]. Qed.

Lemma mode_resume s g r at_ : mode_of (resume s g r at_) = mode_of s.
Proof. unfold resume; destruct (find _ _) as [[[? ?] ?]|]; reflexivity. Qed.

Lemma mode_enter_rule s i t q k : mode_of (enter_rule L s i t q k) = mode_of s.
Proof.
  unfold enter_rule; destruct (assoc question_eqb (asked t) q) as [[?|]|]; try reflexivity.
  destruct (assumption L q); [destruct (in_equation (stack t))|]; reflexivity.
Qed.

Lemma some_eq {A} (a b : A) : Some a = Some b -> a = b.
Proof. intros H; injection H; trivial. Qed.

(* Destructs what the outermost match of [H] reads. *)
Local Ltac split_on H := match type of H with (match ?c with _ => _ end) = _ => destruct c eqn:? end.

End Mode.

(* ------------------------------------------------------------ two heads at rest *)

(* The case `propagation_ends_alike` leaves out, for layer 2: where a run
   of propagation rests with two heads in a class, every run from the same
   start rests with two heads in that class, and the runs on from there,
   through the barrier that refuses what is stuck, end alike: both fault
   or neither, and those that do not are observed alike. Stated, not
   proved. *)
Definition two_heads_end_alike (L : language) : Prop :=
  forall s s1 s2 g x, laws L -> reached L s -> mode_of s = Running ->
    propagates L s s1 -> (forall s', ~ propagation_step L s1 s') -> fault_free L s1 ->
    propagates L s s2 -> (forall s', ~ propagation_step L s2 s') -> fault_free L s2 ->
    1 < length (heads_of L s1 g x) ->
    1 < length (heads_of L s2 g x) /\
    forall e1 e2, runs L s1 e1 -> at_end L e1 -> runs L s2 e2 -> at_end L e2 ->
      (faulted e1 = None <-> faulted e2 = None) /\ (faulted e1 = None -> observed_alike L e1 e2).

(* ------------------------------------------------------------ the end *)

Theorem ends_from_the_fixed_point_holds L : ends_from_the_fixed_point L.
Proof.
  intros Hwf Hfix s s1 s2 Hl Hr Hm Hp1 Hn1 Hf1 Ho1 Hp2 Hn2 Hf2 Ho2.
  destruct (path_of_propagates L s s1 Hp1) as [H1 Hpath1].
  destruct (path_of_propagates L s s2 Hp2) as [H2 Hpath2].
  apply (Hfix s Hr Hm H1 s1 H2 s2);
    first [ assumption | apply Hwf; assumption | apply at_rest_of_no_step; assumption ].
Qed.

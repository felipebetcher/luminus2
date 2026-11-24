(* What the assembly of the fixed point rests on, of the engine itself: a
   run of propagation is a `path`, a state no task steps in is `at_rest`,
   a task's place in the list is its index, no step of a task changes
   the mode, and a value is in its own class. With them,
   `ends_from_the_fixed_point` of Information.v, which is frozen. *)
From Stdlib Require Import List Arith Lia Relations.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.lemmas.Foundations EngineLayer1.
Import ListNotations.

(* ------------------------------------------------------------ classes *)

Lemma through_keeps fuel eqs seen v : In v seen -> In v (equal_through fuel eqs seen).
Proof.
  revert seen. induction fuel as [|n IH]; intros seen Hv; [exact Hv|].
  cbn [equal_through]. destruct (flat_map _ eqs); [exact Hv|].
  apply IH. apply in_or_app. now right.
Qed.

Lemma same_class_same s g a : same_class s g a a = true.
Proof.
  apply existsb_exists. exists a. split; [|apply value_eqb_refl].
  apply through_keeps. now left.
Qed.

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
  unfold met_conflict; destruct (mode_of s) eqn:M; [now rewrite mode_edit_group|].
  destruct (in_trial s g); [now rewrite mode_edit_group|].
  destruct on; [rewrite mode_edit_group|]; exact M.
Qed.

Lemma mode_equate n s g by0 kept br a b : mode_of (equate L n s g by0 kept br a b) = mode_of s.
Proof.
  destruct (proj1 (meeting_alike L n) s s g by0 kept br a b eq_refl) as (_ & added & _ & A & _).
  apply A.
Qed.

Lemma mode_fold {A} (F : state -> A -> state) l s :
  (forall s' x, mode_of (F s' x) = mode_of s') -> mode_of (fold_left F l s) = mode_of s.
Proof. intros HF; revert s; induction l as [|x l IH]; intros s; [reflexivity|]. cbn; now rewrite IH, HF. Qed.

Lemma mode_made_in s g x : mode_of (made_in s g x) = mode_of s.
Proof. apply mode_edit_group. Qed.

Lemma mode_make_parts s g x h n : mode_of (make_parts s g x h n) = mode_of s.
Proof. unfold make_parts; apply mode_fold; intros; apply mode_fold; intros; apply mode_made_in. Qed.

Lemma mode_told_in s g f v s' : told_in L s g f v = Some s' -> mode_of s' = mode_of s.
Proof.
  unfold told_in, fact_tell_in. intros H.
  repeat match goal with
         | H : (if ?c then _ else _) = _ |- _ => destruct c
         | H : match ?c with _ => _ end = _ |- _ => destruct c
         end; try discriminate; injection H as <-; try destruct (value_eqb _ _); try reflexivity; apply mode_edit_group.
Qed.

Lemma mode_two_decisions s g x w v from : mode_of (two_decisions s g x w v from) = mode_of s.
Proof. unfold two_decisions. destruct (same_path g []); [reflexivity|apply mode_met_conflict]. Qed.

Lemma mode_decided_in s g by0 kept x v : mode_of (decided_in L s g by0 kept x v) = mode_of s.
Proof.
  unfold decided_in. destruct (decision_of L s g _); [destruct (value_eqb _ _); [reflexivity|apply mode_two_decisions]|].
  rewrite mode_equate. apply mode_fold. intros; apply mode_two_decisions.
Qed.

Lemma mode_decide s g from x v : mode_of (decide L s g from x v) = mode_of s.
Proof. apply mode_decided_in. Qed.

Lemma mode_kept_equation s u g e : mode_of (kept_equation L s u g e) = mode_of s.
Proof.
  unfold kept_equation; destruct (by_rule e); [|apply mode_equate].
  destruct (decided_side L e) as [[x v]|]; [|reflexivity].
  destruct x as [b [w|w]|]; try apply mode_decided_in;
    destruct (decision_of L s u _); first [reflexivity | apply mode_equate].
Qed.

Lemma mode_join_into s u g s1 : join_into L s u g = inl s1 -> mode_of s1 = mode_of s.
Proof.
  unfold join_into. intros H.
  match type of H with context [fold_right ?F (inl s) ?l] =>
    assert (Hf : forall s2, fold_right F (inl s) l = inl s2 -> mode_of s2 = mode_of s) end.
  { generalize (rev (fold_left (fun acc e => if existsb (fun x => fact_eqb (fst x) (fst e)) acc then acc else acc ++ [e])
                               (layer_facts s g) [])).
    intros l; induction l as [|[f v] l IH]; intros s2 E; cbn in E; [now injection E as <-|].
    destruct (fold_right _ (inl s) l) as [s3|]; [|discriminate].
    destruct (told_in L s3 u f v) eqn:T; [|discriminate]. injection E as <-.
    rewrite (mode_told_in _ _ _ _ _ T). now apply IH. }
  destruct (fold_right _ (inl s) _) as [s2|]; [|discriminate]. injection H as <-.
  rewrite mode_fold by (intros; apply mode_kept_equation). unfold kept_marks; rewrite mode_edit_group. now apply Hf.
Qed.

Lemma mode_resume s g r at_ : mode_of (resume s g r at_) = mode_of s.
Proof. unfold resume; destruct (find _ _) as [[[? ?] ?]|]; reflexivity. Qed.

Lemma mode_keep s g v : mode_of (keep L s g v) = mode_of s.
Proof.
  unfold keep. destruct (join_into L s (up_of s g) g) as [s1|[f w]] eqn:J; [|apply mode_met_conflict].
  rewrite mode_resume; cbn. rewrite mode_fold by (intros; apply mode_made_in). rewrite mode_edit_group.
  now apply (mode_join_into _ _ _ _ J).
Qed.

Lemma mode_back_to s i t r : mode_of (back_to L s i t r) = mode_of s.
Proof.
  unfold back_to, tell.
  destruct (stack t) as [|[] rest]; try reflexivity;
    repeat match goal with |- context [match ?c with _ => _ end] => destruct c end;
    first [reflexivity | rewrite mode_met_conflict; reflexivity | rewrite mode_equate; reflexivity
          | rewrite mode_keep; reflexivity
          | rewrite mode_fold by (intros; apply mode_equate); rewrite mode_equate; reflexivity].
Qed.

Lemma mode_enter_rule s i t q k : mode_of (enter_rule L s i t q k) = mode_of s.
Proof.
  unfold enter_rule; destruct (assoc question_eqb (asked t) q) as [[?|]|]; try reflexivity.
  destruct (assumption L q); reflexivity.
Qed.

Lemma some_eq {A} (a b : A) : Some a = Some b -> a = b.
Proof. intros H; injection H; trivial. Qed.

(* Destructs what the outermost match of [H] reads. *)
Local Ltac split_on H := match type of H with (match ?c with _ => _ end) = _ => destruct c eqn:? end.

(* No step of a task changes the mode. Each [Some] is taken apart by
   `some_eq`: `injection` reduces the state the step built. *)
Lemma mode_step_task s i t s' : step_task L s i t = Some s' -> mode_of s' = mode_of s.
Proof.
  unfold step_task; intros H. cbn zeta in H.
  repeat split_on H; try (match type of H with None = _ => discriminate H end); apply some_eq in H; subst s';
    first [ rewrite mode_equate; reflexivity
          | rewrite mode_decide; reflexivity
          | unfold tell; rewrite mode_equate, mode_make_parts, mode_edit_group; reflexivity
          | rewrite mode_met_conflict; reflexivity
          | rewrite mode_edit_group; reflexivity
          | apply mode_back_to | apply mode_enter_rule | apply mode_made_in
          | unfold posting; apply mode_edit_group
          | match goal with T : told_in _ _ _ _ _ = Some _ |- _ => apply (mode_told_in _ _ _ _ _ T) end
          | reflexivity ].
Qed.

(* Nor does the end of a step. *)
Lemma mode_step_ends s : mode_of (step_ends L s) = mode_of s.
Proof.
  unfold step_ends. destruct (refuted_reads_groups L (S (length (groups s))) s s eq_refl eq_refl eq_refl)
    as (_ & _ & K). apply K.
Qed.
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

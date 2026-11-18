(* Two steps from a reached machine meet again: the diamond.

   A step is a task's (`step_task` at a position) or a group's
   (`group_step`). Two of them from one machine meet within at most one
   step each, up to `alike` (Independence.v). The proof splits by the two
   steps' kinds:
   - task and task: each step's decision reads its task, the layers on
     its chain, the cells made around it and the verdicts; a step only
     grows those for the other, so the other decides alike, and the two
     edits commute; a conflict takes with it a step inside what it drops;
   - task and group: a group with a step is settled, so every task inside
     it is blocked, and the task's step is outside it;
   - group and group: two groups with a step are never one inside the
     other (`steps_apart`), and their edits meet only in a group around
     both, where joins and waiters commute.
   Each case is a lemma below. *)
From Stdlib Require Import List Arith Bool Permutation Lia.
From Proof Require Import Design Machine Invariants Independence Alike Respect.
Import ListNotations.

Section Diamond.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
Hypothesis laws : join_laws improve.
Hypothesis kept : final_is_kept improve final.

Local Abbreviation step_task := (step_task improve final cells_of rule declare).
Local Abbreviation group_step := (group_step improve final cells_of rule declare).
Local Abbreviation enabled := (enabled improve final cells_of rule declare).
Local Abbreviation settled := (settled improve final cells_of rule declare).
Local Abbreviation stable := (stable improve final cells_of rule declare).
Local Abbreviation deferring := (deferring improve final cells_of rule declare).

(* A step, by the task at a position or the group by its name. *)
Inductive does (m : machine) : machine -> Prop :=
  | does_task i t m' : nth_error (tasks m) i = Some t -> step_task m i t = Some m' -> does m m'
  | does_group h m' : In h (groups m) -> gid h <> [] -> group_step m (gid h) = Some m' -> does m m'.

Lemma enabled_does m m' : In m' (enabled m) <-> does m m'.
Proof.
  split.
  - intro H. destruct (in_enabled improve final cells_of rule declare m m' H) as [[i [t [Hi St]]] | [h [Hin [Hr Gs]]]].
    + eapply does_task; eassumption.
    + eapply does_group; eassumption.
  - intros [i t m'' Hi St | h m'' Hin Hr Gs].
    + eapply enabled_task; eassumption.
    + eapply enabled_group; eassumption.
Qed.

(* One step, or none. *)
Definition at_most_one (m m' : machine) := m' = m \/ In m' (enabled m).

Definition meet (m1 m2 : machine) := exists m3 m4, at_most_one m1 m3 /\ at_most_one m2 m4 /\ alike m3 m4.

Lemma meet_refl m : meet m m.
Proof. exists m, m. split; [left; reflexivity | split; [left; reflexivity | apply (proj1 (alike_equiv cells_of rule declare))]]. Qed.

Lemma meet_sym m1 m2 : meet m1 m2 -> meet m2 m1.
Proof.
  intros (m3 & m4 & H1 & H2 & H). exists m4, m3. split; [assumption | split; [assumption |]].
  apply (proj1 (proj2 (alike_equiv cells_of rule declare))). assumption.
Qed.

(* ------------------------------------------------------------ two replacements *)

Lemma in_without {A} (l : list A) i j x : i <> j -> nth_error l j = Some x -> In x (without i l).
Proof.
  unfold without. revert i j. induction l as [| y l IH]; intros [| i] [| j] Ne Hj; simpl in *; try discriminate.
  - contradiction.
  - eapply nth_error_In. eassumption.
  - injection Hj as ->. left. reflexivity.
  - right. apply (IH i j); [congruence | assumption].
Qed.

(* Two tasks replaced, at two positions, in either order. *)
Lemma replace_twice (l : list task) i j t u ts us i1 j1 :
  i <> j -> nth_error l i = Some t -> nth_error l j = Some u ->
  nth_error (ts ++ without i l) j1 = Some u -> nth_error (us ++ without j l) i1 = Some t ->
  Permutation (us ++ without j1 (ts ++ without i l)) (ts ++ without i1 (us ++ without j l)).
Proof.
  intros Ne Hi Hj Hj1 Hi1.
  pose proof (without_perm l i t Hi) as Pt.
  assert (Hu : In u (without i l)) by (apply (in_without l i j); assumption).
  apply In_nth_error in Hu as [k Hk]. pose proof (without_perm _ k u Hk) as Pu.
  set (R := without k (without i l)) in *.
  (* the left side is us ++ ts ++ R *)
  assert (L : Permutation (without j1 (ts ++ without i l)) (ts ++ R)).
  { apply (Permutation_cons_inv (a := u)). eapply Permutation_trans; [apply Permutation_sym, without_perm; assumption |].
    eapply Permutation_trans; [apply Permutation_app_head, Pu |]. apply Permutation_sym, Permutation_middle. }
  (* the right side is ts ++ us ++ R *)
  assert (W : Permutation (without j l) (t :: R)).
  { apply (Permutation_cons_inv (a := u)). eapply Permutation_trans; [apply Permutation_sym, without_perm; assumption |].
    eapply Permutation_trans; [apply Pt |]. eapply Permutation_trans; [apply perm_skip, Pu |]. apply perm_swap. }
  assert (Rr : Permutation (without i1 (us ++ without j l)) (us ++ R)).
  { apply (Permutation_cons_inv (a := t)). eapply Permutation_trans; [apply Permutation_sym, without_perm; assumption |].
    eapply Permutation_trans; [apply Permutation_app_head, W |]. apply Permutation_sym, Permutation_middle. }
  eapply Permutation_trans; [apply Permutation_app_head, L |].
  eapply Permutation_trans; [| apply Permutation_app_head, Permutation_sym, Rr].
  rewrite !app_assoc. apply Permutation_app_tail, Permutation_app_comm.
Qed.

Lemma nth_replace_other m i j ts u :
  i <> j -> nth_error (tasks m) j = Some u -> exists j1, nth_error (tasks (replace m i ts)) j1 = Some u.
Proof.
  intros Ne Hj. unfold replace, with_tasks; simpl. apply In_nth_error. apply in_or_app. right. apply (in_without _ i j); assumption.
Qed.

(* ------------------------------------------------------------ the plain machine *)

(* Rules where no question assumes anything of itself and every question
   is of stage 0: no round, no item, no trial. The diamond is proved for
   these first. *)
Definition simple_decl := (forall q, assumed (declare q) = None) /\ (forall q, stage (declare q) = 0).

(* What such rules leave out of every machine they reach. *)
Definition plain (m : machine) :=
  items m = [] /\ aside m = [] /\
  (forall h, In h (groups m) -> match kind h with Trial | Round _ _ _ _ => False | _ => True end) /\
  (forall t, In t (tasks m) -> stage_of t = 0) /\ (forall e, In e (awaiting m) -> stage_of (snd e) = 0).

Lemma reached_plain m : simple_decl -> reached improve final cells_of rule declare m -> plain m.
Admitted.

Lemma diamond_tasks_plain m i t j u m1 m2 :
  simple_decl -> reached improve final cells_of rule declare m -> i <> j ->
  nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  step_task m i t = Some m1 -> step_task m j u = Some m2 -> meet m1 m2.
Admitted.

Lemma diamond_task_group_plain m i t h m1 m2 :
  simple_decl -> reached improve final cells_of rule declare m ->
  nth_error (tasks m) i = Some t -> step_task m i t = Some m1 ->
  In h (groups m) -> gid h <> [] -> group_step m (gid h) = Some m2 -> meet m1 m2.
Admitted.

Lemma diamond_groups_plain m h k m1 m2 :
  simple_decl -> reached improve final cells_of rule declare m -> gid h <> gid k ->
  In h (groups m) -> In k (groups m) -> gid h <> [] -> gid k <> [] ->
  group_step m (gid h) = Some m1 -> group_step m (gid k) = Some m2 -> meet m1 m2.
Admitted.

Theorem local_confluence_plain m m1 m2 :
  simple_decl -> reached improve final cells_of rule declare m -> In m1 (enabled m) -> In m2 (enabled m) ->
  exists m3 m4, at_most_one m1 m3 /\ at_most_one m2 m4 /\ alike m3 m4.
Proof.
  intros D R E1 E2. apply enabled_does in E1, E2. fold (meet m1 m2).
  destruct E1 as [i t m1' Hi S1 | h m1' Hh Rh G1]; destruct E2 as [j u m2' Hj S2 | k m2' Hk Rk G2].
  - destruct (Nat.eq_dec i j) as [<- | Ne].
    + rewrite Hi in Hj. injection Hj as <-. rewrite S1 in S2. injection S2 as <-. apply meet_refl.
    + eapply diamond_tasks_plain; eassumption.
  - eapply diamond_task_group_plain; eassumption.
  - apply meet_sym. eapply diamond_task_group_plain; eassumption.
  - destruct (list_eq_dec Nat.eq_dec (gid h) (gid k)) as [E | Ne].
    + rewrite E in G1. rewrite G1 in G2. injection G2 as <-. apply meet_refl.
    + eapply diamond_groups_plain; eassumption.
Qed.

(* ------------------------------------------------------------ the three diamonds *)

Lemma diamond_tasks m i t j u m1 m2 :
  wf improve m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  step_task m i t = Some m1 -> step_task m j u = Some m2 -> meet m1 m2.
Admitted.

Lemma diamond_task_group m i t h m1 m2 :
  wf improve m -> nth_error (tasks m) i = Some t -> step_task m i t = Some m1 ->
  In h (groups m) -> gid h <> [] -> group_step m (gid h) = Some m2 -> meet m1 m2.
Admitted.

Lemma diamond_groups m h k m1 m2 :
  wf improve m -> gid h <> gid k -> In h (groups m) -> In k (groups m) -> gid h <> [] -> gid k <> [] ->
  group_step m (gid h) = Some m1 -> group_step m (gid k) = Some m2 -> meet m1 m2.
Admitted.

Theorem local_confluence_wf m m1 m2 :
  wf improve m -> In m1 (enabled m) -> In m2 (enabled m) ->
  exists m3 m4, at_most_one m1 m3 /\ at_most_one m2 m4 /\ alike m3 m4.
Proof.
  intros W E1 E2. apply enabled_does in E1, E2. fold (meet m1 m2).
  destruct E1 as [i t m1' Hi S1 | h m1' Hh Rh G1]; destruct E2 as [j u m2' Hj S2 | k m2' Hk Rk G2].
  - destruct (Nat.eq_dec i j) as [<- | Ne].
    + rewrite Hi in Hj. injection Hj as <-. rewrite S1 in S2. injection S2 as <-. apply meet_refl.
    + eapply diamond_tasks; eassumption.
  - eapply diamond_task_group; eassumption.
  - apply meet_sym. eapply diamond_task_group; eassumption.
  - destruct (list_eq_dec Nat.eq_dec (gid h) (gid k)) as [E | Ne].
    + rewrite E in G1. rewrite G1 in G2. injection G2 as <-. apply meet_refl.
    + eapply diamond_groups; eassumption.
Qed.

End Diamond.

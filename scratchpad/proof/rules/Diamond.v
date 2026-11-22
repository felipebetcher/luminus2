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
   The cases are in DiamondTasks.v and DiamondGroups.v, and those with a
   round kept as its rule answers in DiamondRounds.v. *)
From Stdlib Require Import List Arith Bool Permutation Lia.
From Proof Require Import Design Machine Invariants Independence Alike Respect.
Import ListNotations.

Section Diamond.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable whole : nat -> option nat.
Variable cells_of : nat -> list nat.
Variable shape_of : nat -> shape.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
Hypothesis laws : join_laws improve.
Hypothesis kept : final_is_kept improve final.

Local Abbreviation step_task := (step_task improve final cells_of shape_of rule declare).
Local Abbreviation group_step := (group_step improve final whole cells_of shape_of rule declare).
Local Abbreviation enabled := (enabled improve final whole cells_of shape_of rule declare).
Local Abbreviation settled := (settled improve final cells_of shape_of rule declare).
Local Abbreviation stable := (stable improve final cells_of shape_of rule declare).
Local Abbreviation deferring := (deferring improve final cells_of shape_of rule declare).

(* A step, by the task at a position or the group by its name. *)
Inductive does (m : machine) : machine -> Prop :=
  | does_task i t m' : nth_error (tasks m) i = Some t -> step_task m i t = Some m' -> does m m'
  | does_group h m' : In h (groups m) -> gid h <> [] -> group_step m (gid h) = Some m' -> does m m'.

(* Where no frozen fact has moved, the steps enabled are the tasks' and
   the groups'. *)
Lemma enabled_does m m' : moved_frozen improve whole m = None -> (In m' (enabled m) <-> does m m').
Proof.
  intro M. split.
  - intro H. destruct (in_enabled improve final whole cells_of shape_of rule declare m m' H) as
      [(? & ? & ? & M' & _) | [_ [[i [t [Hi St]]] | [h [Hin [Hr Gs]]]]]]; [rewrite M in M'; discriminate | |].
    + eapply does_task; eassumption.
    + eapply does_group; eassumption.
  - intros [i t m'' Hi St | h m'' Hin Hr Gs].
    + eapply enabled_task; eassumption.
    + eapply enabled_group; eassumption.
Qed.

(* A step reaches what is reached. *)
Lemma reached_does m m' : reached improve final whole cells_of shape_of rule declare m -> does m m' ->
  reached improve final whole cells_of shape_of rule declare m'.
Proof.
  intros (b & g & a & Gv & H) E. exists b, g, a. split; [exact Gv |].
  assert (S : stepped improve final whole cells_of shape_of rule declare m m').
  { destruct E as [i t m'' Hi St | h m'' Hin Hr Gs]; [left; exists i, t | right; exists h]; auto. }
  clear Gv E. induction H as [m | m m0 m2 H0 H IH | m m0 m2 H0 H IH].
  - eapply reaches_past; [exact S | apply reaches_here].
  - eapply reaches_step; [exact H0 | apply IH, S].
  - eapply reaches_past; [exact H0 | apply IH, S].
Qed.

(* One step of a task or a group, or none: the steps of the machine short
   of a fault (`enabled_does`). *)
Definition at_most_one (m m' : machine) := m' = m \/ does m m'.

Definition meet (m1 m2 : machine) := exists m3 m4, at_most_one m1 m3 /\ at_most_one m2 m4 /\ alike m3 m4.

Lemma meet_refl m : meet m m.
Proof. exists m, m. split; [left; reflexivity | split; [left; reflexivity | apply (proj1 (alike_equiv whole cells_of shape_of rule declare))]]. Qed.

Lemma meet_sym m1 m2 : meet m1 m2 -> meet m2 m1.
Proof.
  intros (m3 & m4 & H1 & H2 & H). exists m4, m3. split; [assumption | split; [assumption |]].
  apply (proj1 (proj2 (alike_equiv whole cells_of shape_of rule declare))). assumption.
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

End Diamond.

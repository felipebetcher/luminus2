(* Guarantees: what holds for every rule, whatever it does.

   Proved in Model.v and restated here by name:
   - `deterministic`: a run gives one answer and one state;
   - `extent`: what is put ends with its extent, and the questions open
     after a run are those open before;
   - `undo_restores` / `attempt_failed_restores` /
     `refused_leaves_nothing`: a failed attempt, or a question with no
     answer, gives back exactly the state before it, but for the cells it
     made, which stay made and empty;
   - `grows`: a run only adds to the log of facts and to the cells.
   Proved here:
   - `told_stays_told`: what was told stays told: a fact only improves;
   - `cells_are_new`: a cell made is never made again;
   - `order_of_telling`: under a join that is a semilattice, facts told in
     any order leave the same store. Waking a check tells what it tells,
     so the order the engine wakes checks in changes no fact.
   Memory (an answer kept is what running its rule again gives) is in
   Reuse.v. *)
From Stdlib Require Import List Arith Lia Permutation.
From Proof Require Import Model Coverage.
Import ListNotations.

Section Told.
Variable join : nat -> nat -> option nat.
Variable rule : nat -> prog.
(* How a fact improves: a preorder that every join climbs. *)
Variable le : nat -> nat -> Prop.
Hypothesis le_refl : forall a, le a a.
Hypothesis le_trans : forall a b c, le a b -> le b c -> le a c.
Hypothesis join_climbs : forall a b c, join a b = Some c -> le a c.

Definition improves (s s1 : state) : Prop :=
  forall f v, find (facts s) f = Some v -> exists w, find (facts s1) f = Some w /\ le v w.

Lemma improves_refl s : improves s s.
Proof. intros f v e. exists v. auto. Qed.

Lemma improves_trans s s1 s2 : improves s s1 -> improves s1 s2 -> improves s s2.
Proof.
  intros A B f v e. destruct (A f v e) as [w [e1 l1]]. destruct (B f w e1) as [u [e2 l2]].
  exists u. split; eauto.
Qed.

Lemma tell_improves s f v s1 : tell_fact join s f v = Some s1 -> improves s s1.
Proof.
  unfold tell_fact. intros e f' v' e'.
  destruct (find (facts s) f) as [w|] eqn:ew.
  - destruct (join w v) as [u|] eqn:j; [|discriminate].
    destruct (Nat.eqb u w); inversion e; subst; [exists v'; auto|].
    simpl. destruct (Nat.eqb f' f) eqn:x.
    + apply Nat.eqb_eq in x. subst. rewrite ew in e'. inversion e'; subst. exists u. eauto.
    + exists v'. auto.
  - inversion e; subst. simpl. destruct (Nat.eqb f' f) eqn:x.
    + apply Nat.eqb_eq in x. subst. congruence.
    + exists v'. auto.
Qed.

Lemma same_facts_improve s s1 : facts s1 = facts s -> improves s s1.
Proof. intros e f v e'. exists v. rewrite e. auto. Qed.

(* What was told stays told: after any run, every fact told before holds,
   the same or improved. *)
Theorem told_stays_told : forall s p r s1, run join rule s p r s1 -> improves s s1.
Proof.
  apply (run_mut join rule (fun s p r s1 _ => improves s s1) (fun s q r s1 _ => improves s s1)).
  - intros. apply improves_refl.
  - intros. eapply improves_trans; eauto.
  - intros. eapply improves_trans; [eapply tell_improves|]; eauto.
  - intros. auto.
  - intros s p body k s0 r s1 r2 s2 e _ IH1 _ IH2.
    eapply improves_trans; [| exact IH2].
    assert (facts s0 = facts s)
      by (destruct p; simpl in e; [| | destruct (nth_error (scope s) level) as [[? ? []]|] |];
          inversion e; subst; auto).
    intros f v e'. destruct (IH1 f v) as [w [e1 l1]]; [congruence|]. exists w. auto.
  - intros. auto.
  - intros s body k r s1 r2 s2 Hb IH1 _ IH2. eapply improves_trans; [| exact IH2].
    unfold settle. destruct (ok r); auto.
    rewrite (undo_restores join rule _ _ _ _ Hb). apply same_facts_improve. auto.
  - intros s q r s1 e. destruct q; simpl in e; inversion e; subst; try apply improves_refl.
    apply same_facts_improve. auto.
  - intros s q r s1 n Hb IH. unfold settle. destruct (ok r).
    + intros f v e. destruct (IH f v e) as [w [e1 l1]]. exists w. auto.
    + rewrite (undo_closed join rule _ _ _ _ _ Hb). apply same_facts_improve. auto.
  - intros. apply improves_refl.
Qed.

(* A cell made is never made again: the count only grows, and a cell is
   the count where it is made. *)
Theorem cells_are_new s p r s1 : run join rule s p r s1 -> cells s <= cells s1.
Proof. intros H. apply (grows join rule _ _ _ _ H). Qed.

End Told.

(* ------------------------------------------------- the order of telling *)

Section Order.
(* A join that is a semilattice, and never refuses. *)
Variable j : nat -> nat -> nat.
Hypothesis j_comm : forall a b, j a b = j b a.
Hypothesis j_assoc : forall a b c, j (j a b) c = j a (j b c).
Hypothesis j_idem : forall a, j a a = a.

Definition join := fun a b => Some (j a b).

Definition add (o : option nat) (v : nat) : option nat :=
  match o with None => Some v | Some w => Some (j w v) end.

(* What a fact comes to: what it was, joined with what is told of it. *)
Definition joined (o : option nat) (f : nat) (ws : list (nat * nat)) : option nat :=
  fold_left (fun acc w => if Nat.eqb (fst w) f then add acc (snd w) else acc) ws o.

Lemma tell_find s f v f' :
  exists s1, tell_fact join s f v = Some s1 /\
  find (facts s1) f' = if Nat.eqb f' f then add (find (facts s) f) v else find (facts s) f'.
Proof.
  unfold tell_fact, join. destruct (find (facts s) f) as [w|] eqn:ew.
  - destruct (Nat.eqb (j w v) w) eqn:x.
    + eexists. split; [reflexivity|]. apply Nat.eqb_eq in x.
      destruct (Nat.eqb f' f) eqn:y; auto. apply Nat.eqb_eq in y. subst. rewrite ew. simpl. congruence.
    + eexists. split; [reflexivity|]. simpl. destruct (Nat.eqb f' f) eqn:y; auto.
  - eexists. split; [reflexivity|]. simpl. destruct (Nat.eqb f' f) eqn:y; auto.
Qed.

Lemma told_all_find ws : forall s,
  exists s1, told_all join s ws = Some s1 /\ forall f, find (facts s1) f = joined (find (facts s) f) f ws.
Proof.
  induction ws as [|[f v] ws IH]; simpl; intros s.
  - exists s. auto.
  - destruct (tell_fact join s f v) as [s1|] eqn:e.
    2:{ exfalso. destruct (tell_find s f v 0) as [? [e' _]]. congruence. }
    destruct (IH s1) as [s2 [e2 F2]]. exists s2. split; auto. intros f'.
    rewrite F2. destruct (tell_find s f v f') as [s1' [e1 E1]]. rewrite e in e1. inversion e1; subst.
    rewrite E1. unfold joined. simpl.
    destruct (Nat.eqb f' f) eqn:y.
    + apply Nat.eqb_eq in y. subst. rewrite Nat.eqb_refl. auto.
    + rewrite Nat.eqb_sym, y. auto.
Qed.

Lemma add_comm o a b : add (add o a) b = add (add o b) a.
Proof.
  destruct o; simpl; f_equal; [rewrite !j_assoc, (j_comm a b); auto | apply j_comm].
Qed.

Lemma joined_perm ws ws' : Permutation ws ws' -> forall o f, joined o f ws = joined o f ws'.
Proof.
  induction 1; intros o f; unfold joined in *; simpl; auto.
  - destruct (Nat.eqb (fst y) f), (Nat.eqb (fst x) f); auto. rewrite add_comm. auto.
  - rewrite IHPermutation1. auto.
Qed.

(* Facts told in any order leave the same store. *)
Theorem order_of_telling s ws ws' :
  Permutation ws ws' ->
  exists s1 s1', told_all join s ws = Some s1 /\ told_all join s ws' = Some s1' /\
  forall f, find (facts s1) f = find (facts s1') f.
Proof.
  intros P. destruct (told_all_find ws s) as [s1 [e1 F1]], (told_all_find ws' s) as [s1' [e1' F1']].
  exists s1, s1'. repeat split; auto. intros f. rewrite F1, F1'. apply joined_perm. auto.
Qed.

End Order.

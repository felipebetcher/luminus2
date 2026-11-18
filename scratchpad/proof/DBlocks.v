(* A block keeps to itself, over the design.

   The block of a place is the outermost question open there: the one the
   conductor asked for the block. A cell is named with its block, and a
   tell of a cell whose block is not the teller's is a conflict
   (`may_tell`). So:

   - `blocks_keep_to_themselves`: a run whose questions open, and whose
     checks kept, all stand in blocks other than `c` changes no cell of
     block `c`. Woken checks run where they were kept, so this holds of
     everything a run does, waking included. It is what lets any order of
     blocks end alike (conduct/, `ends_alike`) with no condition on how
     rules are written. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore.
Import ListNotations.

(* Every place in play is outside block `c`. *)
Definition away (c : nat) (o : list (nat * option nat)) : Prop :=
  match outermost (map fst o) with Some b => S b <> c | None => False end.
Definition outside (c : nat) (s : state) : Prop :=
  away c (open s) /\ Forall (fun x => away c (at_open x)) (waiting s).
(* No cell of block `c` changed. *)
Definition same_cells (c : nat) (s s1 : state) : Prop :=
  forall n, block_of_name n = c -> find (facts s1) (fact_code (Made n)) = find (facts s) (fact_code (Made n)).

Lemma outermost_cons k o : o <> [] -> outermost (k :: o) = outermost o.
Proof. destruct o; [congruence | reflexivity]. Qed.

Lemma away_push c k a o : away c o -> away c ((k, a) :: o).
Proof.
  unfold away. simpl. destruct o as [|[k' a'] o]; simpl; [tauto |].
  intros A. exact A.
Qed.

Lemma forall_remove_one (P : pending -> Prop) c l : Forall P l -> Forall P (remove_one c l).
Proof.
  induction 1 as [|x l Px Pl IH]; simpl; auto. destruct (andb _ _); auto.
Qed.

Lemma forall_filter (P : pending -> Prop) g l : Forall P l -> Forall P (filter g l).
Proof. induction 1 as [|x l Px _ IH]; simpl; auto. destruct (g x); auto. Qed.

Lemma forall_in (P : pending -> Prop) x l : Forall P l -> In x l -> P x.
Proof. rewrite Forall_forall. auto. Qed.

Lemma find_tell_other improve s k v s1 k' :
  tell_fact improve s k v = Some s1 -> k' <> k -> find (facts s1) k' = find (facts s) k'.
Proof.
  intros e N. unfold tell_fact in e.
  destruct (find (facts s) k) as [w|]; [destruct (improve k w v) as [u|]; [destruct (Nat.eqb u w)|]|];
    inversion e; subst; simpl; auto; apply Nat.eqb_neq in N; rewrite N; auto.
Qed.

(* A tell from outside block `c` changes no cell of `c`. *)
Lemma tell_keeps c s f v s1 improve :
  away c (open s) -> may_tell s f = true -> tell_fact improve s (fact_code f) v = Some s1 -> same_cells c s s1.
Proof.
  intros A M e n B. apply (find_tell_other improve s (fact_code f) v s1); auto.
  destruct f as [m|m]; simpl.
  - lia.
  - intros E. assert (m = n) by lia. subst m. unfold may_tell, maker, away in *.
    apply Nat.eqb_eq in M. destruct (outermost (map fst (open s))) as [b|]; simpl in M; [| contradiction]. congruence.
Qed.

Section Blocks.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable rule : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.
Variable c : nat.

Definition kept_in (s s1 : state) := outside c s -> outside c s1 /\ same_cells c s s1.

Lemma same_refl s : same_cells c s s.
Proof. intros n _. auto. Qed.

Lemma same_trans a b d : same_cells c a b -> same_cells c b d -> same_cells c a d.
Proof. intros X Y n B. rewrite Y, X; auto. Qed.

Lemma same_facts a b : facts a = facts b -> same_cells c a b.
Proof. intros E n _. rewrite E. auto. Qed.

Lemma undo_same s s1 : grew s s1 -> same_cells c s (undo s s1).
Proof. intros G. apply same_facts. symmetry. apply grew_undo. exact G. Qed.

Lemma grew_closed s v q a o s1 :
  rounds improve final rule declare (viewed s v) q a o s1 -> grew s (closed s s1).
Proof. intros R. exact (grows_rounds improve final rule declare _ _ _ _ _ R). Qed.

Lemma grew_rejoined s body o s1 :
  run improve final rule declare (set_aside s) body o s1 -> grew s (rejoined s s1).
Proof. intros R. exact (grows improve final rule declare _ _ _ _ R). Qed.

Ltac flat := repeat match goal with H : _ /\ _ |- _ => destruct H end.

Theorem blocks_keep_to_themselves :
  forall s p o s1, run improve final rule declare s p o s1 -> kept_in s s1.
Proof.
  apply (run_ind5 improve final rule declare
    (fun s p o s1 _ => kept_in s s1) (fun s q o s1 _ => kept_in s s1)
    (fun s q a o s1 _ => kept_in s s1) (fun s q us a o s1 _ => kept_in s s1)
    (fun s cs o s1 _ => Forall (fun x => away c (at_open x)) cs -> kept_in s s1));
    unfold kept_in; intros.
  (* run *)
  - split; [auto | apply same_refl].
  - destruct (H H1). destruct (H0 H2). split; [auto | eapply same_trans; eauto].
  - auto.
  - match goal with T : tell_fact _ _ _ _ = Some _ |- _ => destruct (tell_frame improve _ _ _ _ T) as [[_ [_ Fo]] Fw] end.
    assert (Os1 : outside c s1) by (destruct H1 as [A W]; split; [rewrite Fo | rewrite Fw]; auto).
    destruct (H (forall_filter _ _ _ (proj2 Os1)) Os1). destruct (H0 H2). split; [auto |].
    eapply same_trans; [eapply tell_keeps; eauto; apply H1 | eapply same_trans; eauto].
  - match goal with T : tell_fact _ _ _ _ = Some _ |- _ => destruct (tell_frame improve _ _ _ _ T) as [[_ [_ Fo]] Fw] end.
    assert (Os1 : outside c s1) by (destruct H0 as [A W]; split; [rewrite Fo | rewrite Fw]; auto).
    destruct (H (forall_filter _ _ _ (proj2 Os1)) Os1). split; [auto |]. eapply same_trans; [eapply tell_keeps; eauto; apply H0 | auto].
  - split; [auto | apply same_refl].
  - split; [auto | apply same_refl].
  - destruct (H H1). destruct (H0 H2). split; [auto | eapply same_trans; eauto].
  - auto.
  - auto.
  - match goal with T : enter _ _ = Some _ |- _ => destruct (enter_open _ _ _ T) as [Eo [Ef [_ Ew]]] end.
    assert (O0 : outside c s0) by (destruct H1 as [A W]; split; [rewrite Eo | rewrite Ew]; auto).
    destruct (H O0) as [O1 S1].
    assert (Or : outside c (back s s1)) by (destruct H1, O1; split; unfold back; simpl; auto).
    destruct (H0 Or). split; [auto |].
    eapply same_trans; [apply same_facts; symmetry; exact Ef |]. eapply same_trans; [exact S1 |].
    eapply same_trans; [apply same_facts; reflexivity | auto].
  - match goal with T : enter _ _ = Some _ |- _ => destruct (enter_open _ _ _ T) as [Eo [Ef [_ Ew]]] end.
    assert (O0 : outside c s0) by (destruct H0 as [A W]; split; [rewrite Eo | rewrite Ew]; auto).
    destruct (H O0) as [O1 S1]. split; [destruct H0, O1; split; unfold back; simpl; auto |].
    eapply same_trans; [apply same_facts; symmetry; exact Ef |]. exact S1.
  - auto.
  - assert (Oa : outside c (set_aside s)) by (destruct H2; split; unfold set_aside; simpl; auto).
    destruct (H Oa) as [O1 S1].
    assert (Or : outside c (rejoined s s1)) by (destruct H2, O1; split; unfold rejoined; simpl; auto).
    destruct (H0 (proj2 H2) Or) as [O2 S2]. destruct (H1 O2) as [O3 S3]. split; [auto |].
    eapply same_trans; [exact S1 |]. eapply same_trans; [apply same_facts; reflexivity |]. eapply same_trans; eauto.
  - assert (Oa : outside c (set_aside s)) by (destruct H1; split; unfold set_aside; simpl; auto).
    destruct (H Oa) as [O1 S1].
    assert (Or : outside c (rejoined s s1)) by (destruct H1, O1; split; unfold rejoined; simpl; auto).
    destruct (H0 (proj2 H1) Or) as [O2 S2]. split; [auto |].
    eapply same_trans; [exact S1 |]. eapply same_trans; [apply same_facts; reflexivity | exact S2].
  - assert (Oa : outside c (set_aside s)) by (destruct H0; split; unfold set_aside; simpl; auto).
    destruct (H Oa) as [O1 S1]. split.
    + destruct H0, O1. split; unfold undo, rejoined; simpl; auto.
    + apply undo_same. eapply grew_rejoined; eassumption.
  - assert (Oa : outside c (set_aside s)) by (destruct H1; split; unfold set_aside; simpl; auto).
    destruct (H Oa) as [O1 S1].
    assert (Ou : outside c (undo s (rejoined s s1))) by (destruct H1, O1; split; unfold undo, rejoined; simpl; auto).
    destruct (H0 Ou) as [O2 S2]. split; [auto |].
    eapply same_trans; [apply undo_same; eapply grew_rejoined; eassumption | exact S2].
  - assert (Oa : outside c (set_aside s)) by (destruct H1; split; unfold set_aside; simpl; auto).
    destruct (H Oa) as [O1 S1].
    assert (Ou : outside c (undo s (rejoined s s1))) by (destruct H1, O1; split; unfold undo, rejoined; simpl; auto).
    destruct (H0 Ou) as [O2 S2]. split; [auto |].
    eapply same_trans; [apply undo_same; eapply grew_rejoined; eassumption | exact S2].
  - assert (Oa : outside c (set_aside s)) by (destruct H0; split; unfold set_aside; simpl; auto).
    destruct (H Oa) as [O1 S1]. split.
    + destruct H0, O1. split; unfold undo, rejoined; simpl; auto.
    + apply undo_same. eapply grew_rejoined; eassumption.
  (* asked *)
  - destruct q; simpl in e; try discriminate; inversion e; subst; split; auto; try apply same_refl;
      destruct H; split; unfold with_place; simpl; auto.
  - assert (Ov : outside c (viewed s v)) by (destruct H0; split; unfold viewed; simpl; auto).
    destruct (H Ov) as [O1 S1]. destruct (refused r).
    + split; [destruct H0, O1; split; unfold undo, closed; simpl; auto |].
      apply undo_same. eapply grew_closed; eassumption.
    + split; [destruct H0, O1; split; unfold closed; simpl; auto | exact S1].
  - assert (Ov : outside c (viewed s v)) by (destruct H0; split; unfold viewed; simpl; auto).
    destruct (H Ov) as [O1 S1].
    split; [destruct H0, O1; split; unfold undo, closed; simpl; auto |].
    apply undo_same. eapply grew_closed; eassumption.
  - assert (Ov : outside c (viewed s v)) by (destruct H0; split; unfold viewed; simpl; auto).
    destruct (H Ov) as [O1 S1].
    split; [destruct H0, O1; split; unfold undo, closed; simpl; auto |].
    apply undo_same. eapply grew_closed; eassumption.
  - split; [destruct H; split; unfold with_place; simpl; auto | apply same_facts; reflexivity].
  - split; [destruct H; split; unfold with_place; simpl; auto | apply same_facts; reflexivity].
  - split; [destruct H; split; unfold with_place; simpl; auto | apply same_facts; reflexivity].
  (* rounds *)
  - assert (Oo : outside c (opened (key_of q (scope s)) a s)) by (destruct H0; split; unfold opened; simpl; auto; apply away_push; auto).
    exact (H Oo).
  - auto.
  - assert (Oo : outside c (opened (key_of q (scope s)) (Some x) s)) by (destruct H0; split; unfold opened; simpl; auto; apply away_push; auto).
    exact (H Oo).
  - assert (Oo : outside c (opened (key_of q (scope s)) a s)) by (destruct H0; split; unfold opened; simpl; auto; apply away_push; auto).
    exact (H Oo).
  (* checked *)
  - auto.
  - auto.
  - split; [| apply same_facts; reflexivity].
    destruct H0 as [A W]. split; unfold keep; simpl; auto.
  - auto.
  - auto.
  (* wake *)
  - split; [auto | apply same_refl].
  - inversion H1 as [|? ? Ac Acs]; subst.
    assert (Or : outside c (rescope s c0)) by (destruct H2; split; unfold rescope; simpl; auto; apply forall_remove_one; auto).
    destruct (H Or) as [O1 S1].
    assert (Ob : outside c (back s s1)) by (destruct H2, O1; split; unfold back; simpl; auto).
    destruct (H0 Acs Ob) as [O2 S2]. split; [auto |].
    eapply same_trans; [exact S1 |]. eapply same_trans; [apply same_facts; reflexivity | exact S2].
  - inversion H1 as [|? ? Ac Acs]; subst.
    assert (Or : outside c (rescope s c0)) by (destruct H2; split; unfold rescope; simpl; auto; apply forall_remove_one; auto).
    destruct (H Or) as [O1 S1].
    assert (Ob : outside c (back s s1)) by (destruct H2, O1; split; unfold back; simpl; auto).
    destruct (H0 Acs Ob) as [O2 S2]. split; [auto |].
    eapply same_trans; [exact S1 |]. eapply same_trans; [apply same_facts; reflexivity | exact S2].
Qed.

End Blocks.

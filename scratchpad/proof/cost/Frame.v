(* C1 at a tell: the comparison of places against a counter.

   The design checks a tell of a hole by the hole's place: it stands
   where the place is at or after where the innermost frame began
   (`made_inside`, `at_or_after`). Compared as paths, that costs the
   length of the place. An implementation can hold it as a counter: one
   taken at the frame's entry, and one kept with each hole when it is
   made. Then the check is one look and one compare. This file proves the
   half of their agreement that holds of every run, and says what the
   counter must be for the other half.

   - `frame_stays_after_its_mark` and its companions over the seven
     relations: from a state whose place, and the places of the checks it
     keeps, are at or after its mark, every state a run reaches is so too,
     and the mark is given back as it was. Within a frame, every place
     where work runs is at or after the frame's mark. That holds of a
     woken check, which runs at the place it was kept, because a check is
     kept inside the frame that keeps it and set aside in every frame
     opened after it. A frame inside starts at a place at or after its
     mark (`inner_mark_after`), so by `at_or_after_trans` a hole made
     anywhere in a frame's run, nested frames included, is at or after
     the frame's mark (`hole_made_after_mark`). So the counter never
     accepts a tell the places refuse: what was made since the frame's
     entry is inside it.
   - The other half: a hole whose place is at or after the mark was made
     since the frame's entry. It holds where the counter is that of the
     hole's latest making. It fails where the counter is that of its
     first making, because one place is reached twice: a question whose
     round is run again (`rounds_again`) runs its rule again from the same
     state. A frame in that rule is entered again at the same place, and
     it makes its holes again at the same places, with the same names. At
     the second entry, a hole made in the first round has a first counter
     before the frame's new counter. So the counter refuses a tell the
     places allow. The latest making is right, because a rule holds a
     hole only by making it or reading it from what lives on (names are
     opaque), and a round taken back leaves nothing that lives on. This
     half is argued, not proved: it needs a model of which names a rule
     can hold. *)
From Stdlib Require Import List Arith Lia Bool.
From Proof Require Import Design DCore.
Import ListNotations.

(* ------------------------------------------------------------ places *)

Lemma same_path_iff a b : same_path a b = true <-> a = b.
Proof.
  revert b. induction a as [|x a IH]; intros [|y b]; simpl; split; intros H; try discriminate; auto.
  - apply andb_true_iff in H. destruct H as [E S]. apply Nat.eqb_eq in E. apply IH in S. subst. auto.
  - inversion H; subst. apply andb_true_iff. split; [apply Nat.eqb_refl | apply IH; auto].
Qed.

(* A place is at or after a mark where it is the mark's tail under a step
   at least the mark's, with any steps below. *)
Lemma at_or_after_iff p m :
  at_or_after p m = true <-> m = [] \/ exists pre h h' t, m = h :: t /\ p = pre ++ h' :: t /\ h <= h'.
Proof.
  unfold at_or_after. destruct m as [|h t]; [split; auto |]. split.
  - intros H. right. apply andb_true_iff in H. destruct H as [L R].
    destruct (skipn (length p - length (h :: t)) p) as [|h' t'] eqn:S; [discriminate |].
    apply andb_true_iff in R. destruct R as [A B]. apply Nat.leb_le in A. apply same_path_iff in B. subst.
    exists (firstn (length p - length (h :: t)) p), h, h', t. split; auto. split; auto.
    rewrite <- S. symmetry. apply firstn_skipn.
  - intros [D | [pre [g [h' [t' [E [P L]]]]]]]; [discriminate |]. inversion E; subst.
    apply andb_true_iff. split.
    + apply Nat.leb_le. rewrite length_app. cbn [length]. lia.
    + replace (length (pre ++ h' :: t') - length (g :: t')) with (length pre) by (rewrite length_app; cbn [length]; lia).
      rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app].
      apply andb_true_iff. split; [apply Nat.leb_le; auto | apply same_path_iff; auto].
Qed.

Lemma at_refl p : at_or_after p p = true.
Proof.
  apply at_or_after_iff. destruct p as [|h t]; [auto |]. right. exists [], h, h, t. auto.
Qed.

Lemma at_deeper x p m : at_or_after p m = true -> at_or_after (x :: p) m = true.
Proof.
  rewrite !at_or_after_iff. intros [D | [pre [h [h' [t [E [P L]]]]]]]; [auto |].
  right. exists (x :: pre), h, h', t. subst. auto.
Qed.

Lemma at_advance p m : at_or_after p m = true -> at_or_after (advance p) m = true.
Proof.
  rewrite !at_or_after_iff. intros [D | [pre [h [h' [t [E [P L]]]]]]]; [auto |]. right. subst.
  destruct pre as [|y pre]; simpl.
  - exists [], h, (S h'), t. auto.
  - exists (S y :: pre), h, h', t. auto.
Qed.

Theorem at_or_after_trans p m m0 : at_or_after p m = true -> at_or_after m m0 = true -> at_or_after p m0 = true.
Proof.
  intros A B. apply at_or_after_iff in A, B. apply at_or_after_iff.
  destruct B as [B | [pre0 [g [g' [t0 [E0 [M L0]]]]]]]; [left; auto |].
  destruct A as [A | [pre [h [h' [t [E [P L]]]]]]].
  - subst m. destruct pre0; discriminate.
  - right. subst m m0 p. destruct pre0 as [|z pre0]; simpl in M; inversion M; subst.
    + exists pre, g, h', t0. split; auto. split; auto. lia.
    + exists (pre ++ h' :: pre0), g, g', t0. split; auto. split; [rewrite <- app_assoc; auto | auto].
Qed.

Lemma block_place_app l z : block_place (l ++ [z]) = l.
Proof.
  unfold block_place. rewrite length_app. simpl. rewrite Nat.add_1_r. simpl.
  rewrite firstn_app, firstn_all, Nat.sub_diag. simpl. apply app_nil_r.
Qed.

(* Cut to the block, the order stays. *)
Lemma at_block_place p m : at_or_after p m = true -> at_or_after (block_place p) (block_place m) = true.
Proof.
  rewrite at_or_after_iff. intros [D | [pre [h [h' [t [E [P L]]]]]]].
  - subst. apply at_or_after_iff. left. auto.
  - subst. destruct t as [|y t'] using rev_ind.
    + replace (block_place [h]) with (@nil nat) by auto. apply at_or_after_iff. auto.
    + assert (Em : h :: t' ++ [y] = (h :: t') ++ [y]) by auto.
      assert (Ep : pre ++ h' :: t' ++ [y] = (pre ++ h' :: t') ++ [y]) by (rewrite <- app_assoc; auto).
      rewrite Em, Ep, !block_place_app. apply at_or_after_iff. right. exists pre, h, h', t'. auto.
Qed.

(* ------------------------------------------------------------ the invariant *)

(* Work runs at or after the mark, and every check kept is kept at or
   after it. *)
Definition after_mark (s : state) : Prop :=
  at_or_after (place s) (mark s) = true /\ forall c, In c (waiting s) -> at_or_after (at_place c) (mark s) = true.

Definition holds (s s1 : state) : Prop := mark s1 = mark s /\ (after_mark s -> after_mark s1).

Lemma remove_one_incl c l x : In x (remove_one c l) -> In x l.
Proof.
  induction l as [|y l IH]; simpl; [auto |]. destruct (same_check y c); simpl; [auto |]. intros [E | I]; auto.
Qed.

Lemma next_item_in declare l c : next_item declare l = Some c -> In c l.
Proof.
  induction l as [|y l IH]; simpl; [discriminate |].
  destruct (on y), (next_item declare l) as [c'|]; try (destruct (before declare c' y)); intros E; inversion E; subst; auto.
Qed.

Section Frame.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Lemma reading_holds s q o s1 : reading improve final s q = Some (o, s1) -> holds s s1.
Proof.
  destruct q; simpl; intros E; inversion E; subst; unfold holds, after_mark; simpl; split; auto.
  intros [P W]. split; [apply at_advance; auto | auto].
Qed.

Lemma told_holds s f v s1 : told improve cells_of s f v = Some s1 -> holds s s1.
Proof.
  intros E. destruct (tell_frame improve s (fact_code f) v s1 (told_tell improve cells_of s f v s1 E)) as [[_ [_ [_ M]]] [W P]].
  unfold holds, after_mark. rewrite M, W, P. auto.
Qed.

(* ------------------------------------------------------------ each operation on states *)

Lemma advance_after s : after_mark s -> after_mark (with_place s (advance (place s))).
Proof. intros [P W]. split; simpl; auto. apply at_advance; auto. Qed.

Lemma keep_after s c : after_mark s -> at_or_after (at_place c) (mark s) = true ->
  after_mark (keep (with_place s (advance (place s))) c).
Proof.
  intros [P W] C. split; simpl; [apply at_advance; auto |]. intros x [E | I]; [subst; auto | auto].
Qed.

Lemma restore_after s s1 : after_mark s1 -> after_mark (restore s s1).
Proof. intros [P W]. split; simpl; auto. Qed.

Lemma undo_after s s1 : after_mark s -> after_mark s1 -> mark s1 = mark s -> after_mark (undo s s1).
Proof. intros [P W] [P1 W1] M. split; simpl; [auto | rewrite M; auto]. Qed.

Lemma framed_after s : after_mark s -> after_mark (framed s).
Proof. intros _. split; simpl; [apply at_refl | tauto]. Qed.

Lemma rejoined_after s s2 : after_mark s -> after_mark s2 -> mark s2 = advance (place s) -> after_mark (rejoined s s2).
Proof.
  intros [P W] [P2 W2] M. split; simpl; [| auto]. rewrite M in P2.
  eapply at_or_after_trans; [exact P2 |]. apply at_advance. auto.
Qed.

Lemma rescope_after s c : after_mark s -> at_or_after (at_place c) (mark s) = true -> after_mark (rescope s c).
Proof.
  intros [P W] C. split; simpl; auto. intros x I. apply W. eapply remove_one_incl; eauto.
Qed.

Lemma back_after s s1 : after_mark s -> after_mark s1 -> mark s1 = mark s -> after_mark (back s s1).
Proof. intros [P W] [P1 W1] M. split; simpl; [auto | rewrite <- M; auto]. Qed.

Lemma readied_after s c : after_mark s -> at_or_after (at_place c) (mark s) = true ->
  after_mark (readied s c).
Proof.
  intros [P W] C. split; simpl; auto. intros x [E | I]; [subst; simpl; auto | apply W; eapply remove_one_incl; eauto].
Qed.

Lemma opened_after k a s : after_mark s -> after_mark (opened k a s).
Proof. intros [P W]. split; simpl; [apply at_deeper; auto | auto]. Qed.

Lemma closed_after s s1 : after_mark s -> after_mark s1 -> mark s1 = mark s -> after_mark (closed s s1).
Proof. intros [P W] [P1 W1] M. split; simpl; [apply at_advance; auto | rewrite <- M; auto]. Qed.

Lemma viewed_after s v : after_mark s -> after_mark (viewed s v).
Proof. intros [P W]. split; simpl; auto. Qed.

Lemma enter_after p s s0 : enter p s = Some s0 -> after_mark s -> after_mark s0 /\ mark s0 = mark s.
Proof.
  intros E [P W]. destruct (enter_open p s s0 E) as [_ [_ [Pl [Wt M]]]].
  unfold after_mark. rewrite Pl, Wt, M. auto.
Qed.

Lemma waiting_in_woken s f c : In c (woken s f) -> In c (waiting s).
Proof. unfold woken. rewrite filter_In. tauto. Qed.

Lemma waiting_in_committed s s1 c : In c (committed declare s s1) -> In c (waiting s).
Proof. unfold committed. destruct (staged declare s); [simpl; tauto |]. rewrite filter_In. tauto. Qed.

Local Abbreviation Run := (run improve final cells_of rule declare).

Lemma in_cons_place c cs m : (forall x, In x (c :: cs) -> at_or_after (at_place x) m = true) ->
  at_or_after (at_place c) m = true /\ (forall x, In x cs -> at_or_after (at_place x) m = true).
Proof. intros H. split; [apply H; left; auto | intros x I; apply H; right; auto]. Qed.

Ltac close_after :=
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : enter _ _ = Some _ |- _ => let Q := fresh in pose proof (enter_open _ _ _ H) as Q; destruct Q as [? [? [? [? ?]]]]; clear H
  | H : next_item _ _ = Some _ |- _ => apply next_item_in in H
  end;
  simpl in *;
  try (split; [congruence |]);
  try (match goal with |- (if ?b then _ else _) = _ /\ _ => destruct b; simpl in * end);
  try (split; [congruence |]).

(* The mark is given back, and work stays at or after it, through every
   relation. *)
Theorem frame_stays_after_its_mark :
  forall s p o s1, Run s p o s1 -> holds s s1.
Proof.
  apply (run_induction improve final cells_of rule declare
    (fun s p o s1 _ => holds s s1)
    (fun s p o s1 _ => holds s s1)
    (fun s o s1 _ => holds s s1)
    (fun s q o s1 _ => holds s s1)
    (fun s q a o s1 _ => holds s s1)
    (fun s q us a o s1 _ => holds s s1)
    (fun s cs o s1 _ => mark s1 = mark s /\
       (after_mark s -> (forall c, In c cs -> at_or_after (at_place c) (mark s) = true) -> after_mark s1)));
    unfold holds in *; intros; try (close_after; fail).
  (* run *)
  - split; auto.
  - destruct H, H0. split; [congruence | auto].
  - auto.
  - destruct H. simpl in *. split; auto. intros A. apply H0. apply advance_after. auto.
  - destruct (told_holds _ _ _ _ e) as [M1 A1]. destruct H as [M2 A2]. destruct H0 as [M3 A3].
    split; [congruence |]. intros A. apply A3. apply A2; [auto |]. intros c I. apply waiting_in_woken in I.
    destruct (A1 A) as [_ W]. auto.
  - destruct (told_holds _ _ _ _ e) as [M1 A1]. destruct H as [M2 A2].
    split; [congruence |]. intros A. apply A2; [auto |]. intros c I. apply waiting_in_woken in I.
    destruct (A1 A) as [_ W]. auto.
  - split; auto.
  - destruct H, H0. split; [congruence | auto].
  - auto.
  - destruct H. simpl in *. split; auto. intros A. apply H0. apply keep_after; auto. destruct A; auto.
  - destruct H as [M1 A1]. destruct H0 as [M2 A2]. destruct (enter_open _ _ _ e) as [_ [_ [_ [_ M0]]]].
    simpl in M2. split; [congruence |]. intros A. apply A2. apply restore_after. apply A1. apply (enter_after _ _ _ e A).
  - destruct H as [M1 A1]. destruct (enter_open _ _ _ e) as [_ [_ [_ [_ M0]]]].
    split; [simpl; congruence |]. intros A. apply restore_after. apply A1. apply (enter_after _ _ _ e A).
  - auto.
  - destruct H as [M1 A1]. destruct H0 as [M2 A2]. destruct H1 as [M3 A3]. split; [congruence |].
    intros A. apply A3. apply A2; [apply A1; auto |]. intros c I. apply waiting_in_committed in I.
    destruct A as [_ W]. rewrite M1. apply W; auto.
  - destruct H as [M1 A1]. destruct H0 as [M2 A2]. split; [congruence |].
    intros A. apply A2; [apply A1; auto |]. intros c I. apply waiting_in_committed in I.
    destruct A as [_ W]. rewrite M1. apply W; auto.
  - destruct H as [M1 A1]. destruct H0 as [M2 A2]. simpl in M2. split; [congruence |].
    intros A. apply A2. apply undo_after; auto.
  - destruct H as [M1 A1]. destruct H0 as [M2 A2]. simpl in M2. split; [congruence |].
    intros A. apply A2. apply undo_after; auto.
  - destruct H as [M1 A1]. split; [simpl; congruence |]. intros A. apply undo_after; auto.
  (* tried *)
  - auto.
  - auto.
  - auto.
  - destruct H as [M1 A1]. destruct H0 as [M2 A2]. simpl in M1. split; [simpl; auto |].
    intros A. apply rejoined_after; [exact A | | congruence]. apply A2, A1, framed_after; auto.
  - destruct H as [M1 A1]. simpl in M1. split; [simpl; auto |].
    intros A. apply rejoined_after; auto. apply A1, framed_after; auto.
  - destruct H as [M1 A1]. simpl in M1. split; [simpl; auto |].
    intros A. apply rejoined_after; auto. apply A1, framed_after; auto.
  - destruct H as [M1 A1]. simpl in M1. split; [simpl; auto |].
    intros A. apply rejoined_after; auto. apply A1, framed_after; auto.
  (* labels *)
  - split; auto.
  - split; auto.
  - apply next_item_in in e0. destruct H as [M1 A1]. destruct H0 as [M2 A2]. simpl in M1, M2.
    split; [congruence |]. intros A. apply A2. apply back_after; [exact A | | congruence].
    apply A1. apply rescope_after; auto. destruct A as [_ W]. apply W; auto.
  - apply next_item_in in e0. destruct H as [M1 A1]. simpl in M1.
    split; [simpl; auto |]. intros A. apply back_after; [exact A | | congruence].
    apply A1. apply rescope_after; auto. destruct A as [_ W]. apply W; auto.
  (* asked *)
  - apply (reading_holds _ _ _ _ e).
  - destruct H as [M1 A1]. simpl in M1. destruct (refused r); simpl; (split; [auto |]); intros A.
    + apply undo_after; [exact A | | simpl; auto]. apply closed_after; [exact A | apply A1, viewed_after; exact A | auto].
    + apply closed_after; [exact A | apply A1, viewed_after; exact A | auto].
  - destruct H as [M1 A1]. simpl in M1. simpl. split; [auto |]. intros A.
    apply undo_after; [exact A | | simpl; auto]. apply closed_after; [exact A | apply A1, viewed_after; exact A | auto].
  - destruct H as [M1 A1]. simpl in M1. simpl. split; [auto |]. intros A.
    apply undo_after; [exact A | | simpl; auto]. apply closed_after; [exact A | apply A1, viewed_after; exact A | auto].
  - split; auto. intros A. apply advance_after. auto.
  - split; auto. intros A. apply advance_after. auto.
  - split; auto. intros A. apply advance_after. auto.
  (* rounds *)
  - destruct H. simpl in *. split; auto. intros A. apply H0. apply opened_after. auto.
  - auto.
  - destruct H. simpl in *. split; auto. intros A. apply H0. apply opened_after. auto.
  - destruct H. simpl in *. split; auto. intros A. apply H0. apply opened_after. auto.
  (* checked *)
  - auto.
  - auto.
  - split; simpl; auto. intros A. apply keep_after; auto. destruct A; auto.
  - auto.
  (* wake *)
  - split; auto.
  - destruct H. split; auto. intros A C. apply H0; auto. intros c' I. apply C. right. auto.
  - destruct H as [M1 A1]. simpl in M1. split; [auto |]. intros A C.
    destruct (in_cons_place _ _ _ C) as [C1 C2]. apply A1; [apply readied_after; auto | simpl; auto].
  - destruct H as [M1 A1]. destruct H0 as [M2 A2]. simpl in M1, M2. split; [congruence |]. intros A C.
    destruct (in_cons_place _ _ _ C) as [C1 C2].
    apply A2; [apply back_after; [exact A | apply A1, rescope_after; auto | congruence] | simpl; auto].
  - destruct H as [M1 A1]. simpl in M1. split; [simpl; auto |]. intros A C.
    destruct (in_cons_place _ _ _ C) as [C1 C2].
    apply back_after; [exact A | apply A1, rescope_after; auto | congruence].
Qed.
(* Where a conductor starts, work is at or after its (empty) mark. *)
Lemma start_after : after_mark at_start.
Proof. split; simpl; [reflexivity | tauto]. Qed.

(* A place is never at or after its own next step. *)
Lemma not_after_advance p : at_or_after p (advance p) = false.
Proof.
  destruct (at_or_after p (advance p)) eqn:E; auto. exfalso. apply at_or_after_iff in E.
  destruct E as [E | [pre [g [h' [t' [E [P L]]]]]]]; [destruct p; discriminate |].
  destruct p as [|h t]; simpl in E; inversion E; subst.
  - destruct pre; simpl in P; [discriminate | destruct pre; discriminate].
  - assert (length pre = 0).
    { pose proof (f_equal (@length nat) P) as Q. rewrite length_app in Q. simpl in Q. lia. }
    destruct pre; [| discriminate]. simpl in P. inversion P. subst. lia.
Qed.

(* A frame opened inside starts strictly after the mark around it: it is
   a step, so no two frames share a mark. *)
Lemma inner_mark_after s : after_mark s ->
  at_or_after (mark (framed s)) (mark s) = true /\ mark (framed s) <> mark s.
Proof.
  intros [P _]. simpl. split; [apply at_advance; auto |]. intros E.
  rewrite <- E in P. rewrite not_after_advance in P. discriminate.
Qed.

(* A hole made where work runs, inside a frame whose mark is at or before
   the work's own mark (the frame itself, or one around it), is at or
   after the frame's mark, as C1 compares them: its place cut to the
   block (its name) against the mark cut to the block. *)
Theorem hole_made_after_mark s m :
  after_mark s -> at_or_after (mark s) m = true -> at_or_after (block_place (place s)) (block_place m) = true.
Proof.
  intros [P _] M. apply at_block_place. eapply at_or_after_trans; eauto.
Qed.
End Frame.

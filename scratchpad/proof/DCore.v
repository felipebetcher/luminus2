(* The frame of a run over the design: what is put ends with its extent,
   a run only adds to the facts and the cells, and a failed body is taken
   back exactly but for the cells it made. With checks kept and woken. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design.
Import ListNotations.

(* Each code of the store is one fact's. *)
Lemma fact_of_code_code k : fact_code (fact_of_code k) = k.
Proof.
  unfold fact_of_code. pose proof (Nat.div2_odd k) as E. destruct (Nat.odd k); simpl in *; lia.
Qed.

(* What the join laws give (`join_laws`, Design.v). *)
Section Laws.
Variable improve : nat -> nat -> nat -> option nat.
Hypothesis L : join_laws improve.

Lemma up_refl f a : up improve f a a.
Proof. destruct L as [I _]. apply I. Qed.

Lemma up_trans f a b c : up improve f a b -> up improve f b c -> up improve f a c.
Proof.
  destruct L as [_ [_ A]]. unfold up. intros Hab Hbc. specialize (A f a b c). rewrite Hab, Hbc in A. auto.
Qed.

Lemma improve_up f a b c : improve f a b = Some c -> up improve f a c.
Proof.
  destruct L as [I [_ A]]. unfold up. intros E. specialize (A f a a b). rewrite (I f a), E in A. auto.
Qed.

Lemma improve_up_right f a b c : improve f a b = Some c -> up improve f b c.
Proof. destruct L as [_ [C _]]. intros E. rewrite C in E. apply (improve_up f b a c E). Qed.

Lemma improve_least f a b c d : improve f a b = Some c -> up improve f a d -> up improve f b d -> up improve f c d.
Proof.
  destruct L as [_ [_ A]]. unfold up. intros E Ha Hb. specialize (A f a b d). rewrite E, Hb, Ha in A. auto.
Qed.

(* A join refuses only where no common upper bound exists; so a conflict
   stays a conflict higher up. *)
Lemma refuses_without_bound f a b d : improve f a b = None -> up improve f a d -> up improve f b d -> False.
Proof.
  destruct L as [_ [_ A]]. unfold up. intros E Ha Hb. specialize (A f a b d). rewrite E, Hb, Ha in A. discriminate.
Qed.

Lemma conflict_stays f a b a' : improve f a b = None -> up improve f a a' -> improve f a' b = None.
Proof.
  intros E U. destruct (improve f a' b) as [c|] eqn:E'; auto. exfalso.
  apply (refuses_without_bound f a b c E); [eapply up_trans; [exact U | eapply improve_up; eauto] | eapply improve_up_right; eauto].
Qed.
End Laws.

Section Core.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable rule : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.

Local Abbreviation run := (run improve final rule declare).

Scheme run_ind5 := Induction for Design.run Sort Prop
  with asked_ind5 := Induction for Design.asked Sort Prop
  with rounds_ind5 := Induction for Design.rounds Sort Prop
  with checked_ind5 := Induction for Design.checked Sort Prop
  with wake_ind5 := Induction for Design.wake Sort Prop.

Definition frame_same (s s1 : state) := scope s1 = scope s /\ forces s1 = forces s /\ open s1 = open s.

Lemma tell_frame s f v s1 : tell_fact improve s f v = Some s1 -> frame_same s s1 /\ waiting s1 = waiting s.
Proof.
  unfold tell_fact. destruct (find (facts s) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|];
    intros e; inversion e; subst; unfold frame_same; simpl; auto.
Qed.

Lemma enter_open p s s0 : enter p s = Some s0 -> open s0 = open s /\ facts s0 = facts s /\ cells s0 = cells s /\ waiting s0 = waiting s.
Proof.
  destruct p; simpl; [| | destruct (nth_error (scope s) level) as [[? ? []]|] |]; intros e; inversion e; subst; simpl; auto.
Qed.

Ltac frame_auto :=
  unfold frame_same in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H | H : exists _, _ |- _ => destruct H end;
  unfold frame_same, restore, undo, closed, opened, viewed, keep, with_cells, set_aside, rejoined in *; simpl in *;
  repeat split; congruence.

(* What is put ends with its extent; the questions open after are those
   open before. *)
Theorem extent :
  forall s p o s1, run s p o s1 -> frame_same s s1.
Proof.
  apply (run_ind5 improve final rule declare
    (fun s p o s1 _ => frame_same s s1)
    (fun s q o s1 _ => frame_same s s1)
    (fun s q a o s1 _ => scope s1 = scope s /\ forces s1 = forces s /\ exists a', open s1 = (key_of q (scope s), a') :: open s)
    (fun s q us a o s1 _ => frame_same s s1)
    (fun s f o s1 _ => frame_same s s1)); intros; try frame_auto.
  all: try (match goal with e : tell_fact _ _ _ _ = Some _ |- _ => destruct (tell_frame _ _ _ _ e) as [[? [? ?]] _] end; frame_auto).
  all: try (match goal with e : enter _ _ = Some _ |- _ => destruct (enter_open _ _ _ e) as [? _] end; frame_auto).
  all: try (match goal with e : reading _ _ _ _ = Some _ |- _ =>
              destruct q; simpl in e; inversion e; subst; frame_auto end).
  all: try (destruct (refused r); frame_auto).
  all: unfold frame_same, opened in *; simpl in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H | H : exists _, _ |- _ => destruct H end;
    (split; [congruence | split; [congruence | eexists; eauto]]).
Qed.

Theorem extent_rounds :
  forall s q a o s1, rounds improve final rule declare s q a o s1 ->
  scope s1 = scope s /\ forces s1 = forces s /\ exists a', open s1 = (key_of q (scope s), a') :: open s.
Proof.
  apply (rounds_ind5 improve final rule declare
    (fun s p o s1 _ => frame_same s s1)
    (fun s q o s1 _ => frame_same s s1)
    (fun s q a o s1 _ => scope s1 = scope s /\ forces s1 = forces s /\ exists a', open s1 = (key_of q (scope s), a') :: open s)
    (fun s q us a o s1 _ => frame_same s s1)
    (fun s f o s1 _ => frame_same s s1)); intros; try frame_auto.
  all: try (match goal with e : tell_fact _ _ _ _ = Some _ |- _ => destruct (tell_frame _ _ _ _ e) as [[? [? ?]] _] end; frame_auto).
  all: try (match goal with e : enter _ _ = Some _ |- _ => destruct (enter_open _ _ _ e) as [? _] end; frame_auto).
  all: try (match goal with e : reading _ _ _ _ = Some _ |- _ =>
              destruct q; simpl in e; inversion e; subst; frame_auto end).
  all: try (destruct (refused r); frame_auto).
  all: unfold frame_same, opened in *; simpl in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H | H : exists _, _ |- _ => destruct H end;
    (split; [congruence | split; [congruence | eexists; eauto]]).
Qed.

Lemma skip_front {A} (l m : list A) : skipn (length l) (l ++ m) = m.
Proof. induction l; simpl; auto. Qed.

Definition grew (s s1 : state) := (exists l, facts s1 = l ++ facts s) /\ cells s <= cells s1.

Lemma grew_undo s s1 : grew s s1 -> facts (undo s s1) = facts s.
Proof.
  intros [[l e] _]. unfold undo. simpl. rewrite e, length_app, Nat.add_sub, skip_front. auto.
Qed.

Lemma tell_grew s f v s1 : tell_fact improve s f v = Some s1 -> grew s s1.
Proof.
  unfold tell_fact, grew. destruct (find (facts s) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|];
    intros e; inversion e; subst; simpl; (split; [| lia]); [exists [] | exists [(f, u)] | exists [(f, v)]]; auto.
Qed.

Ltac grew_auto :=
  unfold grew in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H | H : exists _, _ |- _ => destruct H end;
  unfold restore, closed, opened, keep, with_cells, with_scope in *; simpl in *.

(* A run only adds to the log of facts and to the cells. *)
Ltac grows_cases :=
  (try (match goal with e : tell_fact _ _ _ _ = Some _ |- _ => pose proof (tell_grew _ _ _ _ e) end));
  (try (match goal with e : enter _ _ = Some _ |- _ => destruct (enter_open _ _ _ e) as [_ [? [? _]]] end));
  (try (match goal with e : reading _ _ _ ?qq = Some _ |- _ => destruct qq; simpl in e; inversion e; subst end));
  (try (unfold undo; simpl));
  (try (match goal with |- context [refused ?rr] => destruct (refused rr) end; unfold undo; simpl));
  (grew_auto);
  (try (split; [exists []; auto; fail | lia]));
  (try (split; [exists []; match goal with e : facts ?x = _ ++ facts ?y |- context [skipn _ (facts ?x)] => rewrite e, length_app, Nat.add_sub, skip_front end; auto; fail | lia]));
  (try (match goal with e : facts ?x = _ ++ facts ?y, e2 : facts _ = _ ++ skipn _ (facts ?x) |- _ =>
              rewrite e, length_app, Nat.add_sub, skip_front in e2 end;
            split; [eexists; eauto | lia]));
  (try (split; [eexists; repeat (match goal with e : facts _ = _ |- _ => rewrite e end); rewrite ?app_assoc; eauto; fail | lia])).

Theorem grows :
  forall s p o s1, run s p o s1 -> grew s s1.
Proof.
  apply (run_ind5 improve final rule declare
    (fun s p o s1 _ => grew s s1) (fun s q o s1 _ => grew s s1)
    (fun s q a o s1 _ => grew (with_cells s 0) s1) (fun s q us a o s1 _ => grew s s1) (fun s f o s1 _ => grew s s1)); intros; grows_cases.
Qed.

(* A question's rounds count cells from none. *)
Theorem grows_rounds :
  forall s q a o s1, rounds improve final rule declare s q a o s1 -> grew (with_cells s 0) s1.
Proof.
  apply (rounds_ind5 improve final rule declare
    (fun s p o s1 _ => grew s s1) (fun s q o s1 _ => grew s s1)
    (fun s q a o s1 _ => grew (with_cells s 0) s1) (fun s q us a o s1 _ => grew s s1) (fun s f o s1 _ => grew s s1)); intros; grows_cases.
Qed.

Lemma undo_closed_rounds s v q a o s1 :
  rounds improve final rule declare (viewed s v) q a o s1 -> undo s (closed s s1) = s.
Proof.
  intros H. destruct (grows_rounds _ _ _ _ _ H) as [[l e] _]. destruct (extent_rounds _ _ _ _ _ H) as [e1 [e2 _]].
  destruct s as [F C S X O W], s1 as [F1 C1 S1 X1 O1 W1]; unfold undo, closed, viewed, with_cells in *; simpl in *; subst.
  rewrite length_app, Nat.add_sub, skip_front. reflexivity.
Qed.

Lemma undo_set_aside s body o s1 :
  run (set_aside s) body o s1 -> undo s (rejoined s s1) = with_cells s (cells s1).
Proof.
  intros H. destruct (grows _ _ _ _ H) as [[l e] _]. destruct (extent _ _ _ _ H) as [e1 [e2 e3]].
  destruct s as [F C S X O W], s1 as [F1 C1 S1 X1 O1 W1]; unfold undo, rejoined, set_aside, with_cells in *; simpl in *; subst.
  rewrite length_app, Nat.add_sub, skip_front. reflexivity.
Qed.

(* A failed body is taken back exactly, but for the cells it made, which
   stay made; the checks it kept are taken back with it. *)
Theorem undo_restores s p o s1 : run s p o s1 -> undo s s1 = with_cells s (cells s1).
Proof.
  intros H. destruct (grows _ _ _ _ H) as [[l e] _]. destruct (extent _ _ _ _ H) as [e1 [e2 e3]].
  destruct s as [F C S X O W], s1 as [F1 C1 S1 X1 O1 W1]; unfold undo, with_cells; simpl in *; subst.
  rewrite length_app, Nat.add_sub, skip_front. reflexivity.
Qed.

(* What was told stays told: a fact only improves. *)
Section Told.
Variable le : nat -> nat -> nat -> Prop.
Hypothesis le_refl : forall f a, le f a a.
Hypothesis le_trans : forall f a b c, le f a b -> le f b c -> le f a c.
Hypothesis improve_climbs : forall f a b c, improve f a b = Some c -> le f a c.

Definition improved (F F1 : list (nat * nat)) :=
  forall f v, find F f = Some v -> exists w, find F1 f = Some w /\ le f v w.

Lemma improved_refl F : improved F F.
Proof. intros f v e. exists v. auto. Qed.

Lemma improved_trans F G H : improved F G -> improved G H -> improved F H.
Proof.
  intros A B f v e. destruct (A f v e) as [w [e1 l1]]. destruct (B f w e1) as [u [e2 l2]]. exists u. eauto.
Qed.

Lemma tell_improved s f v s1 : tell_fact improve s f v = Some s1 -> improved (facts s) (facts s1).
Proof.
  unfold tell_fact. intros e f' v' e'.
  destruct (find (facts s) f) as [w|] eqn:ew.
  - destruct (improve f w v) as [u|] eqn:j; [| discriminate].
    destruct (Nat.eqb u w); inversion e; subst; [exists v'; auto |].
    simpl. destruct (Nat.eqb f' f) eqn:x.
    + apply Nat.eqb_eq in x. subst. rewrite ew in e'. inversion e'; subst. exists u. eauto.
    + exists v'. auto.
  - inversion e; subst. simpl. destruct (Nat.eqb f' f) eqn:x.
    + apply Nat.eqb_eq in x. subst. congruence.
    + exists v'. auto.
Qed.

Theorem told_stays_told : forall s p o s1, run s p o s1 -> improved (facts s) (facts s1).
Proof.
  apply (run_ind5 improve final rule declare
    (fun s p o s1 _ => improved (facts s) (facts s1)) (fun s q o s1 _ => improved (facts s) (facts s1))
    (fun s q a o s1 _ => improved (facts s) (facts s1)) (fun s q us a o s1 _ => improved (facts s) (facts s1))
    (fun s f o s1 _ => improved (facts s) (facts s1))); intros.
  all: try (match goal with e : tell_fact _ _ _ _ = Some _ |- _ => pose proof (tell_improved _ _ _ _ e) end).
  all: try (match goal with e : enter _ _ = Some _ |- _ => destruct (enter_open _ _ _ e) as [_ [? _]] end).
  all: try (match goal with e : reading _ _ _ _ = Some _ |- _ => destruct q; simpl in e; inversion e; subst; apply improved_refl end).
  all: unfold restore, closed, opened, keep, with_cells in *; simpl in *.
  all: try (destruct (refused r)).
  all: try (match goal with H : run ?a _ _ ?b |- context [undo ?a ?b] => rewrite (grew_undo _ _ (grows _ _ _ _ H)) end).
  all: try apply improved_refl.
  all: repeat match goal with H : facts ?x = facts ?y |- _ => rewrite H in * end.
  all: try (eapply improved_trans; eauto; fail).
  all: try auto.
  all: try assumption.
  all: try match goal with
         H : run ?a _ _ ?b |- context [skipn (length (facts ?b) - length (facts ?a)) (facts ?b)] =>
           let G := fresh in pose proof (grew_undo _ _ (grows _ _ _ _ H)) as G; unfold undo in G; simpl in G; rewrite G; apply improved_refl
       end.
  all: try (match goal with H : run ?a _ _ ?b, H0 : improved (skipn _ (facts ?b)) _ |- _ =>
              let G := fresh in pose proof (grew_undo _ _ (grows _ _ _ _ H)) as G; unfold undo in G; simpl in G; rewrite G in H0; exact H0 end).
  all: try (match goal with H : rounds _ _ _ _ _ _ _ _ ?b |- _ =>
              let G := fresh in destruct (grows_rounds _ _ _ _ _ H) as [[l G] _];
              unfold undo; simpl; rewrite G, length_app, Nat.add_sub, skip_front; apply improved_refl end).
  all: try (match goal with H : run ?a _ _ ?b |- improved _ (skipn _ (facts ?b)) =>
              let G := fresh in destruct (grows _ _ _ _ H) as [[l G] _];
              rewrite G, length_app, Nat.add_sub, skip_front; apply improved_refl end).
  all: try (match goal with |- improved (skipn _ _) _ => idtac end; fail).
  all: try (eapply improved_trans; [eassumption | eapply improved_trans; eassumption]).
  all: try (eapply improved_trans; [eassumption | eapply improved_trans; [eassumption | eapply improved_trans; eassumption]]).
Qed.
End Told.

End Core.

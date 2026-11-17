(* The frame of a run over the design: what is put ends with its extent,
   a run only adds to the facts and the cells, and a failed body is taken
   back exactly but for the cells it made. The same theorems as Model.v's
   `extent`, `grows`, `undo_restores`, now over Design.v, with checks kept
   and woken. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design.
Import ListNotations.

Section Core.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable rule : list (nat * nat) -> nat -> prog.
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
  unfold frame_same, restore, undo, closed, opened, keep, with_cells in *; simpl in *;
  repeat split; congruence.

(* What is put ends with its extent; the questions open after are those
   open before. *)
Theorem extent :
  forall s p o s1, run s p o s1 -> frame_same s s1.
Proof.
  apply (run_ind5 improve final rule declare
    (fun s p o s1 _ => frame_same s s1)
    (fun s q o s1 _ => frame_same s s1)
    (fun s q a o s1 _ => scope s1 = scope s /\ forces s1 = forces s /\ exists a', open s1 = (q, a') :: open s)
    (fun s q a o s1 _ => frame_same s s1)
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
Theorem grows :
  forall s p o s1, run s p o s1 -> grew s s1.
Proof.
  apply (run_ind5 improve final rule declare
    (fun s p o s1 _ => grew s s1) (fun s q o s1 _ => grew s s1)
    (fun s q a o s1 _ => grew s s1) (fun s q a o s1 _ => grew s s1) (fun s f o s1 _ => grew s s1)); intros.
  all: try (match goal with e : tell_fact _ _ _ _ = Some _ |- _ => pose proof (tell_grew _ _ _ _ e) end).
  all: try (match goal with e : enter _ _ = Some _ |- _ => destruct (enter_open _ _ _ e) as [_ [? [? _]]] end).
  all: try (match goal with e : reading _ _ _ _ = Some _ |- _ => destruct q; simpl in e; inversion e; subst end).
  all: try (unfold undo; simpl).
  all: try (destruct (refused r); unfold undo; simpl).
  all: grew_auto.
  all: try (split; [exists []; auto; fail | lia]).
  all: try (split; [exists []; match goal with e : facts ?x = _ ++ facts ?y |- context [skipn _ (facts ?x)] => rewrite e, length_app, Nat.add_sub, skip_front end; auto; fail | lia]).
  all: try (match goal with e : facts ?x = _ ++ facts ?y, e2 : facts _ = _ ++ skipn _ (facts ?x) |- _ =>
              rewrite e, length_app, Nat.add_sub, skip_front in e2 end;
            split; [eexists; eauto | lia]).
  all: try (split; [eexists; repeat (match goal with e : facts _ = _ |- _ => rewrite e end); rewrite ?app_assoc; eauto; fail | lia]).
Qed.

(* A failed body is taken back exactly, but for the cells it made, which
   stay made; the checks it kept are taken back with it. *)
Theorem undo_restores s p o s1 : run s p o s1 -> undo s s1 = with_cells s (cells s1).
Proof.
  intros H. destruct (grows _ _ _ _ H) as [[l e] _]. destruct (extent _ _ _ _ H) as [e1 [e2 e3]].
  destruct s as [F C S X O W], s1 as [F1 C1 S1 X1 O1 W1]; unfold undo, with_cells; simpl in *; subst.
  rewrite length_app, Nat.add_sub, skip_front. reflexivity.
Qed.

End Core.

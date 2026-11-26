(* Why `covered_refl` asks a running state: for every language that
   keeps its laws, a well-formed state with no clash, explaining, can hold
   two decisions of one hole, each by its rule, beside the conflict they
   met, and cover neither. `decision_of` reads no decision where the decisions of a
   layer disagree, and `decisions_agree` (Engine.v) lets them disagree
   where the hole's class is marked. An explaining run reaches such a
   state: a block's own work keeps the conflict of two decisions, and a
   decision told after is kept beside it (`decided_in`, `kept_too`). *)
From Stdlib Require Import List Bool.
From Proof Require Import Engine EngineStatements EngineLayer1 fixpoint.Information fixpoint.lemmas.Foundations.
Import ListNotations.

Section CoveringCounterexample.
Variable L : language.
Hypothesis Hl : laws L.

Definition decided_x := Described (Block 0) (Decides 0).
Definition opened (w : nat) := of_hole L (Described (Block 0) (Opened w)).
Definition x_is (w : nat) := Equality (of_hole L decided_x) (opened w) [] true.
Definition two_decisions_kept :=
  State [] [Group [] [] Root None [] [x_is 2; x_is 1] [] [] None [] []
                  [(Conflict Unequal [], Some (OfValue (of_hole L decided_x)))] [] [] None] [] [] [] [] [] None Explaining.

Lemma shapes : forall y, shape_of L (of_hole L y) = IsHole y.
Proof. exact (proj1 (proj1 Hl)). Qed.

Lemma opened_apart w1 w2 : w1 <> w2 -> value_eqb (opened w1) (opened w2) = false.
Proof.
  intros N. apply value_eqb_false. intros E. apply N.
  assert (S := f_equal (shape_of L) E). unfold opened in S. rewrite !shapes in S. now injection S.
Qed.

Lemma x_decided w : decided_side L (x_is w) = Some (decided_x, opened w).
Proof. unfold decided_side. cbn [one other x_is]. now rewrite shapes. Qed.

Lemma x_marked : conflicting_in L two_decisions_kept [] (OnHole decided_x) = true.
Proof. unfold conflicting_in, marked, marked_as. cbn -[same_class]. now rewrite same_class_same. Qed.

Lemma kept_wf : wf L two_decisions_kept.
Proof.
  unfold wf, well_formed, well_formed_apart_from_tasks, well_formed_tasks. rewrite !andb_true_iff. repeat split; try reflexivity.
  1: unfold root_without_cycle, cycle_in; cbn -[class_of]; unfold opened; rewrite ?shapes, ?andb_false_r; reflexivity.
  all: match goal with |- context [Engine.decisions_agree] => idtac | |- _ => cbn -[decided_side]; rewrite ?x_decided; reflexivity end.
  unfold Engine.decisions_agree. apply forallb_forall. intros h [<-|[]]. apply orb_true_iff; right. cbv zeta.
  apply forallb_forall; intros d1 H1; apply forallb_forall; intros d2 _.
  assert (F : fst d1 = decided_x).
  { apply in_flat_map in H1 as (e & He & Hd). cbn in He. destruct He as [<-|[<-|[]]];
      cbn [by_rule x_is] in Hd; rewrite x_decided in Hd; destruct Hd as [<-|[]]; reflexivity. }
  rewrite F. cbn [gid]. rewrite x_marked, !orb_true_r. reflexivity.
Qed.

Lemma kept_clash_free : clash_free L two_decisions_kept.
Proof.
  intros g f _. exists (Value 0). intros x v _ A. unfold layer_facts in A.
  destruct (find_group _ x) as [h|] eqn:F; [|discriminate]. apply find_group_some in F as [[<-|[]] _]. discriminate A.
Qed.

Lemma kept_uncovered : ~ covered L two_decisions_kept (IEquality [] (x_is 1)).
Proof.
  assert (Dw : forall w, decision_in L decided_x (x_is w) = Some (opened w)).
  { intros w. unfold decision_in. rewrite x_decided. reflexivity. }
  intros [[g [Hg Hf]]|H]; [injection Hg as <-; discriminate Hf|].
  cbn [covered by_rule] in H. rewrite x_decided in H.
  unfold decision_of in H. cbn -[decision_in value_eqb] in H. rewrite !Dw in H. cbn -[value_eqb] in H.
  rewrite !x_decided in H. cbn -[value_eqb opened] in H. rewrite opened_apart in H by discriminate. discriminate H.
Qed.

(* `covered_refl` as it was stated without the mode. *)
Definition covered_refl_any_mode : Prop :=
  forall s j, laws L -> wf L s -> clash_free L s -> In j (items_of s) -> covered L s j.

Theorem covered_refl_fails : ~ covered_refl_any_mode.
Proof. intros H. apply kept_uncovered. apply H; [exact Hl|exact kept_wf|exact kept_clash_free|cbn; tauto]. Qed.
End CoveringCounterexample.

(* Layer 1 of EngineStatements.v, proved: what a read sees. *)
From Stdlib Require Import List Arith Bool PeanoNat.
From Proof Require Import Engine EngineStatements.
Import ListNotations.

Lemma value_eqb_true a b : value_eqb a b = true -> a = b.
Proof. destruct a, b; simpl; intros H; apply Nat.eqb_eq in H; now subst. Qed.

Lemma value_eqb_refl a : value_eqb a a = true.
Proof. destruct a; simpl; apply Nat.eqb_refl. Qed.

Lemma existsb_false {A} (f : A -> bool) l : (forall x, f x = false) -> existsb f l = false.
Proof. intros H. induction l as [|a l IH]; simpl; [reflexivity|]. now rewrite H, IH. Qed.

Lemma value_eqb_false a b : a <> b -> value_eqb a b = false.
Proof. intros H. destruct (value_eqb a b) eqn:E; [now apply value_eqb_true in E | reflexivity]. Qed.

(* The reads of an absence wait for a barrier: a step of one is a read of
   a freeze. *)
Theorem barrier_reads_wait_for_a_barrier L : EngineStatements.barrier_reads_wait_for_a_barrier L.
Proof.
  intros s i t Hp Hs. unfold step_task in Hs. destruct (waits_for_ever t); [contradiction|]. destruct (ready_choice L t); [contradiction|].
  destruct (failed_at _ _); [contradiction|].
  destruct Hp as [[x [k H]] | [f [k H]]]; rewrite H in Hs; unfold frozen_read in Hs; rewrite H in Hs; cbn [barrier_target] in Hs |- *;
    rewrite H; cbn [barrier_target]; eexists; split; try reflexivity;
    match type of Hs with context [frozen_at ?a ?b ?c] => destruct (frozen_at a b c); [discriminate|contradiction] end.
Qed.

(* Over a join with the laws, "at least" climbs: a value below [w], and [w]
   below [w2], is below [w2]. *)
Lemma below_climbs L f v w w2 :
  laws L -> join L f v w = Some w -> join L f w w2 = Some w2 -> join L f v w2 = Some w2.
Proof.
  intros ((_ & _ & _ & _ & _ & _ & Hassoc & _) & _) Hvw Hww2.
  specialize (Hassoc f v w w2). rewrite Hvw, Hww2 in Hassoc. now rewrite <- Hassoc.
Qed.

(* Every read a rule makes by threshold answers alike as the store grows. *)
Theorem reads_are_thresholds L : EngineStatements.reads_are_thresholds L.
Proof.
  intros s s2 t p from Hlaws Hgrows Hread.
  pose proof Hlaws as ((_ & _ & _ & _ & _ & _ & _ & Hfinal & _) & _).
  destruct Hgrows as (_ & Hconf & _ & Hseen & Hhead & Hdec).
  unfold read in Hread.
  destruct (program t) as [r|q k|q a k|f v k|f k|x k|x k|w k|w k|x v k|f v k|x v k|a k|body k|x k|f k|a body k] eqn:Hp;
    try discriminate.
  - (* a fact at least a value *)
    left. rewrite (proj1 (Hconf _ _)) in Hread.
    destruct (seen L s t f) as [w|] eqn:Hw; try discriminate.
    destruct (join L f v (holds w)) as [u|] eqn:Hu; try discriminate.
    destruct (value_eqb u (holds w)) eqn:Huw; try discriminate.
    apply value_eqb_true in Huw; subst u.
    injection Hread as <- <-.
    destruct (Hseen _ _ _ Hw) as (w2 & Hw2 & Hup).
    exists [ReadOf (OfFact f)]. unfold read. rewrite Hp, (proj2 (Hconf _ _)), Hw2.
    rewrite (below_climbs L f v (holds w) (holds w2) Hlaws Hu Hup), value_eqb_refl. reflexivity.
  - (* a fact's final value *)
    left. rewrite (proj1 (Hconf _ _)) in Hread.
    destruct (seen L s t f) as [w|] eqn:Hw; try discriminate.
    destruct (is_final L f (holds w)) eqn:Hf; try discriminate.
    injection Hread as <- <-.
    destruct (Hseen _ _ _ Hw) as (w2 & Hw2 & Hup).
    pose proof (Hfinal f (holds w) (holds w2) (holds w2) Hf Hup) as Heq.
    exists [ReadOf (OfFact f)]. unfold read. rewrite Hp, (proj2 (Hconf _ _)), Hw2, Heq, Hf. reflexivity.
  - (* a hole's head: a decided one by its decision where that is a head,
       which stays; else at its class's head *)
    rewrite (proj1 (Hconf _ _)) in Hread.
    unfold head_read_of in Hread.
    destruct (is_decided x) eqn:Hx;
      [destruct (decision_of L s (group_of t) x) as [w|] eqn:Hd; [|discriminate];
       destruct (shape_of L w) as [y|h0 ps| |] eqn:Hs|].
    all: try (injection Hread as <- <-; left; exists [ReadOf (OfValue (of_hole L x))];
              unfold read; rewrite Hp, (proj2 (Hconf _ _)); unfold head_read_of;
              rewrite Hx, (Hdec _ _ _ Hd), Hs; reflexivity).
    all: destruct (class_head L s (group_of t) x) as [[h n]|] eqn:Hc; try discriminate;
         injection Hread as <- <-;
         destruct (Hhead _ _ _ Hc) as [Hc2 | Htwo];
         [left; exists [ReadOf (OfValue (of_hole L x))]; unfold read; rewrite Hp, (proj2 (Hconf _ _));
          unfold head_read_of; rewrite Hx; try rewrite (Hdec _ _ _ Hd), Hs; rewrite Hc2; reflexivity
         | right; now exists x, k].
  - (* a decided hole's decision *)
    left. rewrite (proj1 (Hconf _ _)) in Hread.
    destruct (decision_of L s (group_of t) (decided_hole x)) as [w|] eqn:Hd; try discriminate.
    injection Hread as <- <-.
    exists [ReadOf (OfValue (of_hole L (decided_hole x)))]. unfold read. rewrite Hp, (proj2 (Hconf _ _)), (Hdec _ _ _ Hd). reflexivity.
Qed.

(* [least] of a list that holds something answers something. *)
Lemma least_some {A} (lt : A -> A -> bool) l x : In x l -> least lt l <> None.
Proof.
  unfold least. intros Hx.
  assert (Hkeep : forall l acc, acc <> None ->
            fold_left (fun acc x => match acc with Some y => if lt x y then Some x else acc | None => Some x end) l acc <> None).
  { induction l0 as [|a l0 IH]; intros acc Hacc; simpl; [assumption|].
    apply IH. destruct acc as [y|]; [destruct (lt a y)|]; discriminate. }
  destruct l as [|a l]; [destruct Hx|]. simpl. apply Hkeep. discriminate.
Qed.

(* A freeze its group no longer reads is a fault the state holds. *)
Theorem frozen_stays_holds L : EngineStatements.frozen_stays L.
Proof.
  intros s h x v Hh Hx Hc Hmoved. unfold fault_now.
  match goal with |- context [least ?lt ?l] =>
    assert (Hin : In (gid h, x) l); [|destruct (least lt l) eqn:E; [destruct p; discriminate|exfalso; exact (least_some lt l _ Hin E)]] end.
  apply in_flat_map. exists h. split; [assumption|].
  apply in_flat_map. exists (x, v). split; [assumption|]. rewrite Hc. cbn [orb].
  destruct (frozen_now L s (gid h) x) as [w|] eqn:Hw; [|now left].
  rewrite value_eqb_false by (intros ->; now apply Hmoved). now left.
Qed.

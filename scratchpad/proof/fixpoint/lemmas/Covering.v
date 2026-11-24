(* The information order (`covered`) on one state: a well-formed state
   covers what it holds, given the two premises `covered_refl` lacks
   (FINDINGS.md): a view's decisions of a hole agree outside a failed
   group, and a layer's older entries of a fact are below its first.

   Each item is covered by its own kind of read: a group's own layer is
   on its chain, so its equalities are in its view's closure, its first
   entry of a fact is below what `held` joins over the chain, and its
   decision is the one the view reads. *)
From Stdlib Require Import List Bool.
From Proof Require Import Engine EngineStatements EngineLayer1 fixpoint.Information fixpoint.lemmas.Foundations fixpoint.lemmas.Assembly.
Import ListNotations.

(* ------------------------------------------------------------ names *)

Lemma same_path_eq a b : same_path a b = true <-> a = b.
Proof.
  revert b; induction a as [|x a IH]; intros [|y b]; cbn; split; intros H; try discriminate; try reflexivity.
  - apply andb_prop in H as [E H]. apply PeanoNat.Nat.eqb_eq in E. apply IH in H. now subst.
  - injection H as -> ->. rewrite PeanoNat.Nat.eqb_refl. now apply IH.
Qed.

Lemma same_path_refl a : same_path a a = true.
Proof. now apply same_path_eq. Qed.

(* In a state whose groups are named apart, a group is found by its name. *)
Lemma find_group_named s h : groups_apart s = true -> In h (groups s) -> find_group s (gid h) = Some h.
Proof.
  unfold groups_apart, find_group. induction (groups s) as [|k l IH]; intros D H; [contradiction|].
  cbn in D |- *. apply andb_prop in D as [N D].
  destruct H as [<-|H]; [now rewrite same_path_refl|].
  destruct (same_path (gid k) (gid h)) eqn:E.
  - apply same_path_eq in E. apply negb_true_iff in N.
    assert (T : existsb (same_path (gid k)) (map gid l) = true).
    { apply existsb_exists. exists (gid h). split; [now apply in_map|]. rewrite E. apply same_path_refl. }
    congruence.
  - now apply IH.
Qed.

(* A group heads its own chain. *)
Lemma climb_head n s g : exists rest, climb n s g = g :: rest.
Proof. destruct n; cbn; [now exists []|]. destruct (same_path _ _); eexists; reflexivity. Qed.

Lemma chain_head s g : exists rest, chain s g = g :: rest.
Proof. apply climb_head. Qed.

(* ------------------------------------------------------------ classes *)

Lemma value_eqb_eq a b : value_eqb a b = true <-> a = b.
Proof. split; [apply value_eqb_true|intros <-; apply value_eqb_refl]. Qed.

(* An equality of a list joins its two sides in the list's closure: the
   first round from [one e] adds [other e], or holds it already. *)
Lemma in_class_in l e : In e l -> In (other e) (class_in l (one e)).
Proof.
  intros H. unfold class_in. cbn [equal_through].
  match goal with |- In _ (match ?next with [] => _ | _ => _ end) =>
    assert (B : In (other e) (next ++ [one e])); [|destruct next; [exact B|apply through_keeps, B]] end.
  destruct (existsb (value_eqb (other e)) [one e]) eqn:Hb.
  - apply in_or_app; right. apply existsb_exists in Hb as (x & Hx & E). apply value_eqb_eq in E. now subst.
  - apply in_or_app; left. apply in_flat_map. exists (one e, other e).
    split; [now apply in_map with (f := fun e => (one e, other e))|].
    cbn beta iota zeta. rewrite Hb. cbn [existsb negb andb orb]. rewrite value_eqb_refl. now left.
Qed.

(* ------------------------------------------------------------ the layers of a state *)

Section Covering.
Variable L : language.

(* What `covered_refl` lacks: a view's decisions of a hole agree outside a
   failed group, and a layer's older entries of a fact are below its
   first, which `held` reads. *)
Definition decisions_agree (s : state) : Prop :=
  forall g x e1 e2 v1 v2, failed_at s g = false -> In e1 (store_at s g) -> In e2 (store_at s g) ->
    by_rule e1 = true -> by_rule e2 = true -> is_side L x e1 = Some v1 -> is_side L x e2 = Some v2 -> v1 = v2.
Definition entries_below_first (s : state) : Prop :=
  forall h f v, In h (groups s) -> In (f, v) (facts h) ->
    exists w, assoc fact_eqb (facts h) f = Some w /\ join L f (holds v) (holds w) = Some (holds w).

(* A group's own layer is in its view. *)
Lemma store_has_layer s h : find_group s (gid h) = Some h -> incl (equations h) (store_at s (gid h)).
Proof.
  intros F e He. unfold store_at. destruct (chain_head s (gid h)) as [rest ->]. cbn.
  apply in_or_app; left. unfold layer_equations. now rewrite F.
Qed.

(* What `held` joins over a chain is above the first entry of the
   chain's own group: that layer is joined last. *)
Lemma held_above_first s g f v : laws L -> assoc fact_eqb (layer_facts s g) f = Some v ->
  exists w, held L s g f = Some w /\ join L f (holds v) (holds w) = Some (holds w).
Proof.
  intros [(_ & _ & _ & _ & Hi & Hc & Ha & _) _] A.
  unfold held. destruct (chain_head s g) as [rest ->]. cbn [fold_right]. rewrite A.
  destruct (fold_right _ None rest) as [w0|].
  - eexists; split; [reflexivity|]. unfold joined.
    destruct (join L f (holds w0) (holds v)) as [x|] eqn:J; cbn; [|apply Hi].
    specialize (Ha f (holds v) (holds v) (holds w0)). rewrite Hi, Hc, J in Ha. now rewrite <- Ha.
  - eexists; split; [reflexivity|]. apply Hi.
Qed.

(* An equality its rule decided names its hole on the side `is_side` reads. *)
Lemma decided_is_side e x v : laws L -> decided_side L e = Some (x, v) -> is_side L x e = Some v.
Proof.
  intros [(H1 & _ & H3 & _) _] D. unfold decided_side in D. unfold is_side.
  destruct (shape_of L (one e)) eqn:S1;
    [injection D as Ex Ev; subst v; rewrite Ex in S1; rewrite (H3 _ _ S1), value_eqb_refl; reflexivity|..];
    destruct (shape_of L (other e)) eqn:S2; try discriminate D; injection D as Ex Ev; subst v; rewrite Ex in S2;
    (destruct (value_eqb (one e) (of_hole L x)) eqn:E;
     [apply value_eqb_true in E; rewrite E, H1 in S1; discriminate S1
     |rewrite (H3 _ _ S2), value_eqb_refl; reflexivity]).
Qed.

(* Where decisions agree, a view reads the decision any of its by-rule
   equalities names. *)
Lemma decision_read s g x e v : decisions_agree s -> failed_at s g = false -> In e (store_at s g) ->
  by_rule e = true -> is_side L x e = Some v -> decision_of L s g x = Some v.
Proof.
  intros Ag F He Hb Hs. unfold decision_of.
  destruct (find _ (store_at s g)) as [e'|] eqn:Fd.
  - apply find_some in Fd as [He' P]. apply andb_prop in P as [Hb' P].
    destruct (is_side L x e') as [v'|] eqn:Hs'; [|discriminate].
    now rewrite (Ag g x e' e v' v F He' He Hb' Hb Hs' Hs).
  - apply find_none with (x := e) in Fd; [|exact He]. rewrite Hb, Hs in Fd. discriminate.
Qed.

Lemma task_alike_refl t : task_alike t t.
Proof. repeat split; apply incl_refl. Qed.

Lemma holds_own_task s t : In t (tasks s) -> holds_task s t.
Proof.
  intros H. unfold holds_task. destruct (joined_by t) as [[a b]|] eqn:J.
  - right. exists t, a, b. repeat split; try assumption. now rewrite !same_class_same.
  - exists t. split; [exact H|apply task_alike_refl].
Qed.

(* ------------------------------------------------------------ the items of a state *)

(* Splits a membership of [items_of] into one membership per kind of item,
   and closes those of another kind than [i]. *)
Local Ltac pieces H :=
  unfold items_of in H; apply in_app_or in H; destruct H as [H|H];
  [ apply in_flat_map in H; destruct H as [?h [?Hh H]]; unfold group_items in H; destruct H as [H|H];
    [try discriminate H|] |];
  repeat (apply in_app_or in H; destruct H as [H|H]);
  try (apply in_map_iff in H; destruct H as [?y [?E ?Hy]]; discriminate E);
  try (match type of H with In _ (match main ?h with _ => _ end) =>
         destruct (main h); cbn in H; [destruct H as [H|[]]; discriminate H|contradiction H] end).

Lemma fact_item s g f v : In (IFact g f v) (items_of s) -> exists h, In h (groups s) /\ gid h = g /\ In (f, v) (facts h).
Proof.
  intros H. pieces H. apply in_map_iff in H as ([f' v'] & E & Hy). injection E as E1 E2 E3. subst. eauto.
Qed.

Lemma equality_item s g e : In (IEquality g e) (items_of s) -> exists h, In h (groups s) /\ gid h = g /\ In e (equations h).
Proof.
  intros H. pieces H. apply in_map_iff in H as (e' & E & Hy). injection E as E1 E2. subst. eauto.
Qed.

(* ------------------------------------------------------------ reflexive *)

Theorem covered_refl_given s j : laws L -> wf L s -> decisions_agree s -> entries_below_first s ->
  In j (items_of s) -> covered L s j.
Proof.
  intros Hl Hw Ag Eb Hj.
  pose proof (wf_groups_apart L s Hw) as Ap.
  destruct j as [g up k a|t|t|w|c|b r|g f v|g e|g x|g [a|a b]|g o e|g x v|g x|g x|g x|e|c];
    try (right; exact Hj); try (right; exact I).
  - (* a task *)
    right. apply holds_own_task, task_in_items, Hj.
  - (* a fact: below the first entry of its layer, below what the view joins *)
    destruct (fact_item s g f v Hj) as (h & Hh & <- & Hf).
    destruct (Eb h f v Hh Hf) as (w0 & A & J0).
    assert (A' : assoc fact_eqb (layer_facts s (gid h)) f = Some w0)
      by (unfold layer_facts; now rewrite (find_group_named s h Ap Hh)).
    destruct (held_above_first s (gid h) f w0 Hl A') as (w & Hw' & J).
    right. exists w. split; [exact Hw'|]. exact (below_climbs L f _ _ _ Hl J0 J).
  - (* an equality: in its view's closure, or the decision it reads *)
    destruct (equality_item s g e Hj) as (h & Hh & <- & He).
    assert (Hs : In e (store_at s (gid h))) by exact (store_has_layer s h (find_group_named s h Ap Hh) e He).
    destruct (failed_at s (gid h)) eqn:F; [left; exists (gid h); split; [reflexivity|exact F]|right].
    cbn beta iota. destruct (by_rule e) eqn:B.
    + destruct (decided_side L e) as [[x v]|] eqn:D; [|exact I].
      exact (decision_read s (gid h) x e v Ag F Hs B (decided_is_side e x v Hl D)).
    + unfold same_class, class_of. apply existsb_exists. exists (other e).
      split; [apply in_class_in, Hs|apply value_eqb_refl].
Qed.
End Covering.

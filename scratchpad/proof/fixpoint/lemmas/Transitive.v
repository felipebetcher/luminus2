(* Covering carried from one state to another: what a well-formed state
   covers, a second covers, where the second covers every item of the
   first but its tasks. Given the premises `covered_transitive` lacks
   (FINDINGS.md): both states rooted, the second's decisions agree, and
   the first's decided equalities name a hole.

   The argument: the chain of a group in the first is in its chain in the
   second, or the second has failed it (`chain_kept`), each group on it
   keeping its parent; so what the first's view reads, its layers' first
   entries of a fact, its equalities, its decisions, the second's view
   reads too, or more. *)
From Stdlib Require Import List Bool Relations.
From Proof Require Import Engine EngineStatements EngineLayer1 fixpoint.Information
  fixpoint.lemmas.Assembly fixpoint.lemmas.Covering fixpoint.lemmas.Classes fixpoint.lemmas.Chains.
Import ListNotations.

Section Transitive.
Variable L : language.

(* Every item of [s1] but its tasks, [s2] covers. *)
Definition below_but_tasks (s1 s2 : state) : Prop :=
  forall i, In i (items_of s1) -> (forall t, i <> ITask t) -> covered L s2 i.
(* An equality decided by rule names a hole, as `decided_in` writes it. *)
Definition decisions_name_holes (s : state) : Prop :=
  forall h e, In h (groups s) -> In e (equations h) -> by_rule e = true -> decided_side L e <> None.

(* ------------------------------------------------------------ the items of a group *)

Local Ltac in_group_items :=
  unfold items_of; apply in_or_app; left; apply in_flat_map; eexists; split; [eassumption|];
  unfold group_items.

Lemma group_item_of s h : In h (groups s) -> In (IGroup (gid h) (up h) (kind_of_group h) (opened_at h)) (items_of s).
Proof. intros H. in_group_items. now left. Qed.

Lemma main_item_of s h o : In h (groups s) -> main h = Some o -> In (IMain (gid h) o (ends h)) (items_of s).
Proof.
  intros H M. in_group_items. right. rewrite M.
  do 4 (apply in_or_app; right). apply in_or_app; left. now left.
Qed.

Lemma equality_item_of s h e : In h (groups s) -> In e (equations h) -> In (IEquality (gid h) e) (items_of s).
Proof. intros H He. in_group_items. right. apply in_or_app; right. apply in_or_app; left. now apply in_map. Qed.

Lemma fact_item_of s h f v : In h (groups s) -> In (f, v) (facts h) -> In (IFact (gid h) f v) (items_of s).
Proof.
  intros H Hf. in_group_items. right. apply in_or_app; left.
  apply in_map_iff. exists (f, v). split; [reflexivity|exact Hf].
Qed.

(* Splits a membership of [items_of] by the kind of item, closing the
   kinds other than the one held. *)
Local Ltac pieces H :=
  unfold items_of in H; apply in_app_or in H; destruct H as [H|H];
  [ apply in_flat_map in H; destruct H as [?h [?Hh H]]; unfold group_items in H; destruct H as [H|H];
    [try discriminate H|] |];
  repeat (apply in_app_or in H; destruct H as [H|H]);
  try (apply in_map_iff in H; destruct H as [?y [?E ?Hy]]; discriminate E);
  try (match type of H with In _ (match main ?h with _ => _ end) =>
         destruct (main h) eqn:?M; cbn in H; [destruct H as [H|[]]; try discriminate H|contradiction H] end).

Lemma group_item_back s g u k a : In (IGroup g u k a) (items_of s) -> exists h, In h (groups s) /\ gid h = g /\ up h = u.
Proof. intros H. pieces H. injection H as E1 E2 _ _. subst. eauto. Qed.

Lemma main_item_back s g o e : In (IMain g o e) (items_of s) -> exists h, In h (groups s) /\ gid h = g /\ main h = Some o.
Proof.
  intros H. pieces H. injection H as E1 E2 E3. subst. eauto.
Qed.

(* ------------------------------------------------------------ chains and failures carried over *)

Lemma failed_witness s g : failed_at s g = true ->
  exists x h, In x (chain s g) /\ find_group s x = Some h /\ is_failed h = true.
Proof.
  unfold failed_at. intros H. apply existsb_exists in H as (x & Hx & F).
  destruct (find_group s x) as [h|] eqn:Fh; [|discriminate]. eauto.
Qed.

Lemma failed_from_group s g x h : In x (chain s g) -> find_group s x = Some h -> is_failed h = true -> failed_at s g = true.
Proof. intros Hx Fh F. unfold failed_at. apply existsb_exists. exists x. now rewrite Fh. Qed.

Lemma group_named s h : In h (groups s) -> wf L s -> find_group s (gid h) = Some h.
Proof. intros H W. apply find_group_named; [exact (wf_groups_apart L s W)|exact H]. Qed.

(* ------------------------------------------------------------ equalities and decisions *)

Lemma store_member s g e : In e (store_at s g) ->
  exists y h, In y (chain s g) /\ find_group s y = Some h /\ In e (equations h).
Proof.
  unfold store_at. intros H. apply in_flat_map in H as (y & Hy & He).
  unfold layer_equations in He. destruct (find_group s y) as [h|] eqn:F; [eauto|contradiction].
Qed.

(* The two values an equality joins, either way round. *)
Definition joins (e : equality) (a b : value) : Prop := (one e = a /\ other e = b) \/ (one e = b /\ other e = a).

Lemma is_side_joins x e v : is_side L x e = Some v -> joins e (of_hole L x) v.
Proof.
  unfold is_side, joins. destruct (value_eqb (one e) (of_hole L x)) eqn:E1.
  - intros H; injection H as <-. apply value_eqb_true in E1. now left.
  - destruct (value_eqb (other e) (of_hole L x)) eqn:E2; [|discriminate].
    intros H; injection H as <-. apply value_eqb_true in E2. now right.
Qed.

Lemma joins_is_side x e v : joins e (of_hole L x) v -> is_side L x e = Some v.
Proof.
  unfold is_side, joins. intros [[E1 E2]|[E1 E2]].
  - rewrite E1, value_eqb_refl. now f_equal.
  - destruct (value_eqb (one e) (of_hole L x)) eqn:E.
    + apply value_eqb_true in E. f_equal. congruence.
    + rewrite E2, value_eqb_refl. now f_equal.
Qed.

Local Ltac solve_joins :=
  unfold joins in *;
  repeat match goal with H : _ \/ _ |- _ => destruct H | H : _ /\ _ |- _ => destruct H end;
  first [left; split; congruence | right; split; congruence].

Lemma joins_moved e e' a b c d : joins e a b -> joins e c d -> joins e' c d -> joins e' a b.
Proof. intros. solve_joins. Qed.

(* A decision read by [x] in one equality and by [x'] in another that
   joins the same two values is read by [x] in the second. *)
Lemma decision_moved x x' e e' v v' :
  is_side L x e = Some v -> is_side L x' e = Some v' -> is_side L x' e' = Some v' -> is_side L x e' = Some v.
Proof.
  intros H1 H2 H3. apply joins_is_side.
  apply (joins_moved e e' _ _ (of_hole L x') v'); apply is_side_joins; assumption.
Qed.

Lemma decision_found s g x v : decision_of L s g x = Some v ->
  exists e, In e (store_at s g) /\ by_rule e = true /\ is_side L x e = Some v.
Proof.
  unfold decision_of. destruct (find _ (store_at s g)) as [e|] eqn:F; [|discriminate].
  intros H. apply find_some in F as [He P]. apply andb_prop in P as [Hb _]. eauto.
Qed.

Section Two.
Variables s1 s2 : state.
Hypotheses (W1 : wf L s1) (W2 : wf L s2) (R1 : rooted s1) (R2 : rooted s2) (B : below_but_tasks s1 s2).

Lemma not_task_group h : forall t, IGroup (gid h) (up h) (kind_of_group h) (opened_at h) <> ITask t.
Proof. discriminate. Qed.

(* The chain of [g] in [s1] is in its chain in [s2], where [s2] has not
   failed [g]. *)
Lemma chain_kept g : failed_at s2 g = false -> incl (chain s1 g) (chain s2 g).
Proof.
  intros F2.
  assert (K : forall n z, In z (chain s2 g) -> incl (climb n s1 z) (chain s2 g)).
  { induction n as [|n IH]; intros z Hz y Hy; [destruct Hy as [<-|[]]; exact Hz|].
    rewrite (climb_step s1) in Hy. destruct (stops s1 z) eqn:Sz; [destruct Hy as [<-|[]]; exact Hz|].
    destruct Hy as [<-|Hy]; [exact Hz|]. apply (IH (up_of s1 z)); [|exact Hy].
    destruct (find_group s1 z) as [h|] eqn:F.
    - assert (U1 : up_of s1 z = up h) by (unfold up_of; now rewrite F).
      apply find_some in F as [Hh Ez]. apply same_path_eq in Ez.
      destruct (B _ (group_item_of s1 h Hh) (not_task_group h)) as [(x & Ex & Fx)|In2].
      + injection Ex as <-. rewrite Ez in Fx. rewrite (failed_below L s2 g z W2 R2 Hz Fx) in F2. discriminate.
      + destruct (group_item_back s2 _ _ _ _ In2) as (k & Hk & Gk & Uk).
        assert (F2k : find_group s2 z = Some k) by (rewrite <- Ez, <- Gk; apply group_named; assumption).
        assert (U2 : up_of s2 z = up h) by (unfold up_of; rewrite F2k; exact Uk).
        assert (S2 : stops s2 z = false) by (unfold stops in *; rewrite U2, <- U1; exact Sz).
        rewrite U1, <- U2. apply (chain_parent L); assumption.
    - assert (U1 : up_of s1 z = []) by (unfold up_of; now rewrite F). rewrite U1. apply (root_in_chain L); assumption. }
  apply K. destruct (chain_head s2 g) as [rest ->]. now left.
Qed.

(* What [s1] failed, [s2] has failed. *)
Lemma failed_kept g : failed_at s1 g = true -> failed_at s2 g = true.
Proof.
  intros F1. destruct (failed_at s2 g) eqn:F2; [reflexivity|exfalso].
  destruct (failed_witness s1 g F1) as (x & h & Hx & Fh & Fail).
  pose proof (chain_kept g F2 x Hx) as Hx2.
  apply find_some in Fh as [Hh Ex]. apply same_path_eq in Ex.
  unfold is_failed in Fail. destruct (main h) as [[r|]|] eqn:M; try discriminate.
  destruct (B _ (main_item_of s1 h Failed Hh M) (fun t E => ltac:(discriminate E))) as [(y & Ey & Fy)|In2].
  - injection Ey as <-. rewrite Ex in Fy. rewrite (failed_below L s2 g x W2 R2 Hx2 Fy) in F2. discriminate.
  - destruct (main_item_back s2 _ _ _ In2) as (k & Hk & Gk & Mk).
    assert (Fk : find_group s2 x = Some k) by (rewrite <- Ex, <- Gk; apply group_named; assumption).
    assert (Fx : failed_at s2 x = true).
    { apply (failed_from_group s2 x x k); [destruct (chain_head s2 x) as [rest ->]; now left|exact Fk|].
      unfold is_failed. now rewrite Mk. }
    rewrite (failed_below L s2 g x W2 R2 Hx2 Fx) in F2. discriminate.
Qed.

Section Kept.
Hypotheses (Hl : laws L) (Holes : decisions_name_holes s1).
Variable g : list nat.
Hypothesis F2 : failed_at s2 g = false.

(* An equality of [s1]'s view of [g] is covered in [s2] at a group on
   [s2]'s chain of [g]. *)
Lemma equality_kept e : In e (store_at s1 g) ->
  exists y, In y (chain s2 g) /\ covered L s2 (IEquality y e) /\
    (by_rule e = true -> exists x v, decided_side L e = Some (x, v)).
Proof.
  intros He. destruct (store_member s1 g e He) as (y & h & Hy & Fh & Heh).
  pose proof (chain_kept g F2 y Hy) as Hy2.
  apply find_some in Fh as [Hh Ey]. apply same_path_eq in Ey.
  exists y. split; [exact Hy2|]. split.
  - rewrite <- Ey. apply B; [apply equality_item_of; assumption|discriminate].
  - intros Br. destruct (decided_side L e) as [[x v]|] eqn:D; [eauto|].
    exfalso. apply (Holes h e Hh Heh Br D).
Qed.

Lemma edge_kept e : In e (store_at s1 g) -> In (other e) (class_in (store_at s2 g) (one e)).
Proof.
  intros He. destruct (equality_kept e He) as (y & Hy & C & D).
  destruct C as [(z & Ez & Fz)|C]; [injection Ez as <-; rewrite (failed_below L s2 g y W2 R2 Hy Fz) in F2; discriminate|].
  cbn beta iota in C. destruct (by_rule e) eqn:Br.
  - destruct (D eq_refl) as (x & v & Dx). rewrite Dx in C.
    destruct (decision_found s2 y x v C) as (e' & He' & _ & Se').
    pose proof (in_class_in _ e' (store_below L s2 g y W2 R2 Hy e' He')) as K.
    rewrite class_iff in K |- *.
    pose proof (is_side_joins _ _ _ Se') as J'. pose proof (is_side_joins _ _ _ (decided_is_side L e x v Hl Dx)) as J.
    unfold joins in J, J'.
    destruct J as [[A1 A2]|[A1 A2]], J' as [[B1 B2]|[B1 B2]]; rewrite A1, A2; rewrite B1, B2 in K;
      first [exact K | apply connected_sym, K].
  - apply in_class_same in C. unfold class_of in C.
    apply (classes_grow (store_at s2 y)); [|exact C].
    intros e' He'. apply in_class_in, (store_below L s2 g y W2 R2 Hy e' He').
Qed.

Lemma decision_kept x v : decisions_agree L s2 -> decision_of L s1 g x = Some v -> decision_of L s2 g x = Some v.
Proof.
  intros Ag D1. destruct (decision_found s1 g x v D1) as (e & He & Br & Se).
  destruct (equality_kept e He) as (y & Hy & C & D).
  destruct C as [(z & Ez & Fz)|C]; [injection Ez as <-; rewrite (failed_below L s2 g y W2 R2 Hy Fz) in F2; discriminate|].
  cbn beta iota in C. rewrite Br in C. destruct (D Br) as (x' & v' & Dx). rewrite Dx in C.
  destruct (decision_found s2 y x' v' C) as (e' & He' & Br' & Se').
  apply (decision_read L s2 g x e' v Ag F2 (store_below L s2 g y W2 R2 Hy e' He') Br').
  exact (decision_moved x x' e e' v v' Se (decided_is_side L e x' v' Hl Dx) Se').
Qed.
End Kept.
End Two.
End Transitive.

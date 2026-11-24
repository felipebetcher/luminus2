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

(* ------------------------------------------------------------ facts: what `held` joins *)

Section Held.
Hypothesis Hl : laws L.
Variable f : fact.

Definition below_value (a b : value) : Prop := join L f a b = Some b.

Lemma below_trans a b c : below_value a b -> below_value b c -> below_value a c.
Proof. apply below_climbs, Hl. Qed.

Lemma below_refl a : below_value a a.
Proof. apply (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 Hl)))))). Qed.

(* A join is above both, and below every bound of both. *)
Lemma join_above a b x : join L f a b = Some x -> below_value a x /\ below_value b x.
Proof.
  destruct Hl as [(_ & _ & _ & _ & Hi & Hc & Ha & _) _]. intros J. unfold below_value. split.
  - specialize (Ha f a a b). rewrite Hi, J in Ha. now rewrite <- Ha.
  - specialize (Ha f b b a). rewrite Hi, Hc, J in Ha. now rewrite <- Ha.
Qed.

Lemma join_below a b x B : join L f a b = Some x -> below_value a B -> below_value b B -> below_value x B.
Proof.
  destruct Hl as [(_ & _ & _ & _ & _ & _ & Ha & _) _]. intros J A Bb. unfold below_value in *.
  specialize (Ha f a b B). rewrite J, Bb, A in Ha. exact Ha.
Qed.

Lemma join_bounded a b B : below_value a B -> below_value b B -> exists x, join L f a b = Some x.
Proof.
  destruct Hl as [(_ & _ & _ & _ & _ & _ & Ha & _) _]. intros A Bb. unfold below_value in *.
  specialize (Ha f a b B). rewrite Bb, A in Ha. destruct (join L f a b) as [x|]; [eauto|discriminate].
Qed.

Definition entry (s : state) (y : list nat) : option told := assoc fact_eqb (layer_facts s y) f.
Definition held_over (s : state) (c : list (list nat)) : option told :=
  fold_right (fun h acc => match entry s h, acc with
                           | Some v, Some w => Some (joined L f w v)
                           | Some v, None => Some v
                           | None, _ => acc end) None c.
Lemma held_is_over s g : held L s g f = held_over s (chain s g).
Proof. reflexivity. Qed.

Lemma held_over_cons s y c : held_over s (y :: c) =
  match entry s y, held_over s c with Some v, Some w => Some (joined L f w v) | Some v, None => Some v | None, _ => held_over s c end.
Proof. reflexivity. Qed.

Definition entries_below (s : state) (c : list (list nat)) (B : value) : Prop :=
  forall y v, In y c -> entry s y = Some v -> below_value (holds v) B.

(* What `held` joins is below every bound of what it joins. *)
Lemma held_below s c B : entries_below s c B -> forall w, held_over s c = Some w -> below_value (holds w) B.
Proof.
  induction c as [|y c IH]; intros E w H; [discriminate|]. rewrite held_over_cons in H.
  assert (Ec : entries_below s c B) by (intros z v Hz; apply E; now right).
  destruct (entry s y) as [v|] eqn:Ey; [destruct (held_over s c) as [w0|] eqn:Hc|].
  - injection H as <-. unfold joined. destruct (join L f (holds w0) (holds v)) as [x|] eqn:J.
    + apply (join_below _ _ _ _ J); [now apply IH|apply (E y); [now left|exact Ey]].
    + apply (E y); [now left|exact Ey].
  - injection H as <-. apply (E y); [now left|exact Ey].
  - now apply IH.
Qed.

Lemma held_none s c : held_over s c = None -> forall y, In y c -> entry s y = None.
Proof.
  induction c as [|y c IH]; intros H z Hz; [contradiction|]. rewrite held_over_cons in H.
  destruct (entry s y) as [v|] eqn:Ey; [destruct (held_over s c); discriminate|].
  destruct Hz as [<-|Hz]; [exact Ey|now apply IH].
Qed.

Lemma held_some s c y v : In y c -> entry s y = Some v -> exists w, held_over s c = Some w.
Proof.
  intros Hy Ey. destruct (held_over s c) as [w|] eqn:H; [eauto|].
  rewrite (held_none s c H y Hy) in Ey. discriminate.
Qed.

Lemma held_has_entry s c w : held_over s c = Some w -> exists y v, In y c /\ entry s y = Some v.
Proof.
  intros H. destruct (List.find (fun y => match entry s y with Some _ => true | None => false end) c) as [y|] eqn:F.
  - apply find_some in F as [Hy P]. destruct (entry s y) as [v|] eqn:Ey; [eauto|discriminate].
  - exfalso. assert (N : held_over s c = None); [|congruence].
    clear H. induction c as [|z c IH]; [reflexivity|]. cbn in F. rewrite held_over_cons.
    destruct (entry s z); [discriminate|]. now apply IH.
Qed.

(* Where what a chain holds is bounded, `held` is above all of it. *)
Lemma held_above s c W : entries_below s c W -> forall w, held_over s c = Some w -> entries_below s c (holds w).
Proof.
  induction c as [|y c IH]; intros E w H; [discriminate|]. rewrite held_over_cons in H.
  assert (Ec : entries_below s c W) by (intros z v Hz; apply E; now right).
  destruct (entry s y) as [v|] eqn:Ey; [destruct (held_over s c) as [w0|] eqn:Hc|].
  - injection H as <-. unfold joined.
    assert (Bv : below_value (holds v) W) by (apply (E y); [now left|exact Ey]).
    destruct (join_bounded (holds w0) (holds v) W (held_below s c W Ec w0 Hc) Bv) as (x & J). rewrite J. cbn.
    destruct (join_above _ _ _ J) as [A0 Av].
    intros z u [<-|Hz] Ez; [rewrite Ey in Ez; injection Ez as <-; exact Av|].
    exact (below_trans _ _ _ (IH Ec w0 eq_refl z u Hz Ez) A0).
  - injection H as <-. intros z u [<-|Hz] Ez; [rewrite Ey in Ez; injection Ez as <-; apply below_refl|].
    rewrite (held_none s c Hc z Hz) in Ez. discriminate.
  - intros z u [<-|Hz] Ez; [rewrite Ey in Ez; discriminate|]. exact (IH Ec w H z u Hz Ez).
Qed.

Lemma entry_item s y v : entry s y = Some v -> exists h, In h (groups s) /\ gid h = y /\ In (f, v) (facts h).
Proof.
  unfold entry, layer_facts. destruct (find_group s y) as [h|] eqn:F; [|discriminate].
  apply find_some in F as [Hh Ey]. apply same_path_eq in Ey. intros A. exists h. split; [exact Hh|]. split; [exact Ey|].
  clear Hh. induction (facts h) as [|[f' u] l IH]; [discriminate|]. cbn in A.
  destruct (fact_eqb f f') eqn:E.
  - injection A as ->. left. destruct f, f'. cbn in E. apply PeanoNat.Nat.eqb_eq in E. now subst.
  - right. now apply IH.
Qed.
End Held.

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

(* A fact [s1]'s view holds, [s2]'s view holds as high, where [s2] has no
   clash. *)
Lemma fact_kept f v : clash_free L s2 ->
  (exists w, held L s1 g f = Some w /\ join L f (holds v) (holds w) = Some (holds w)) ->
  exists w, held L s2 g f = Some w /\ join L f (holds v) (holds w) = Some (holds w).
Proof.
  intros Cf (w & Hw & Vw). rewrite held_is_over in Hw |- *.
  destruct (Cf g f F2) as (W & HW).
  assert (E2 : entries_below f s2 (chain s2 g) W).
  { intros y u Hy Ey. exact (HW y u Hy Ey). }
  (* each entry of [s1]'s chain is below what [s2] holds at its group *)
  assert (Up : forall y u, In y (chain s1 g) -> entry f s1 y = Some u ->
             exists w', held_over f s2 (chain s2 y) = Some w' /\ below_value f (holds u) (holds w') /\ In y (chain s2 g)).
  { intros y u Hy Ey. pose proof (chain_kept g F2 y Hy) as Hy2.
    destruct (entry_item f s1 y u Ey) as (h & Hh & Gy & Hu).
    destruct (B _ (fact_item_of s1 h f u Hh Hu) (fun t E => ltac:(discriminate E))) as [(z & Ez & Fz)|C].
    - injection Ez as <-. rewrite Gy in Fz. rewrite (failed_below L s2 g y W2 R2 Hy2 Fz) in F2. discriminate.
    - rewrite Gy in C. destruct C as (w' & Hw' & J). rewrite held_is_over in Hw'. eauto. }
  destruct (held_has_entry f s1 _ w Hw) as (y1 & u1 & Hy1 & Ey1).
  destruct (Up y1 u1 Hy1 Ey1) as (w1 & Hw1 & _ & Hy12).
  destruct (held_has_entry f s2 _ w1 Hw1) as (z & u & Hz & Ez).
  pose proof (chain_suffix L s2 g y1 W2 R2 Hy12 z Hz) as Hzg.
  destruct (held_some f s2 (chain s2 g) z u Hzg Ez) as (B2 & HB2).
  assert (All : entries_below f s2 (chain s2 g) (holds B2)) by exact (held_above Hl f s2 _ W E2 B2 HB2).
  exists B2. split; [exact HB2|].
  apply (below_trans Hl f _ (holds w)); [exact Vw|].
  apply (held_below Hl f s1 (chain s1 g) (holds B2)); [|exact Hw].
  intros y u' Hy Ey. destruct (Up y u' Hy Ey) as (w' & Hw' & Bu & Hy2).
  apply (below_trans Hl f _ (holds w')); [exact Bu|].
  apply (held_below Hl f s2 (chain s2 y) (holds B2)); [|exact Hw'].
  intros z' u'' Hz' Ez'. exact (All z' u'' (chain_suffix L s2 g y W2 R2 Hy2 z' Hz') Ez').
Qed.
End Kept.

Lemma class_moves g a b : laws L -> decisions_name_holes s1 -> failed_at s2 g = false ->
  same_class s1 g a b = true -> same_class s2 g a b = true.
Proof.
  intros Hl Holes F2 C. apply in_class_same. unfold class_of. apply (classes_grow (store_at s1 g)).
  - intros e' He'. eapply edge_kept; eassumption.
  - apply in_class_same in C. exact C.
Qed.

(* What [s1] covers, but a task, [s2] covers. *)
Theorem covered_moves j : laws L -> clash_free L s2 -> decisions_agree L s2 -> decisions_name_holes s1 ->
  (forall t, j <> ITask t) -> covered L s1 j -> covered L s2 j.
Proof.
  intros Hl Cf Ag Holes Nt [(g & Gj & F1)|C].
  - left. exists g. split; [exact Gj|]. exact (failed_kept g F1).
  - destruct j as [g up k a|t|t|w|c|b r|g f v|g e|g x|g [a|a b]|g o e|g x v|g x|g x|g x|e|c];
      try (apply B; [exact C|exact Nt]); try (right; exact I).
    + exfalso. exact (Nt t eq_refl).
    + destruct (failed_at s2 g) eqn:F2; [left; exists g; split; [reflexivity|exact F2]|right].
      eapply fact_kept; eassumption.
    + destruct (failed_at s2 g) eqn:F2; [left; exists g; split; [reflexivity|exact F2]|right].
      cbn beta iota in C |- *. destruct (by_rule e).
      * destruct (decided_side L e) as [[x v]|]; [|exact I]. eapply decision_kept; eassumption.
      * apply in_class_same. unfold class_of. apply (classes_grow (store_at s1 g)).
        -- intros e' He'. eapply edge_kept; eassumption.
        -- apply in_class_same in C. exact C.
Qed.

Lemma task_alike_trans t u w : task_alike t u -> task_alike u w -> task_alike t w.
Proof.
  intros (P1 & S1 & A1 & G1 & N1 & W1' & O1 & [D1 D1']) (P2 & S2 & A2 & G2 & N2 & W2' & O2 & [D2 D2']).
  repeat split; try congruence; eapply incl_tran; eassumption.
Qed.

(* Two pairs of values matched class by class, either way round. *)
Definition matched s g a b a' b' : bool :=
  (same_class s g a a' && same_class s g b b') || (same_class s g a b' && same_class s g b a').

Lemma matched_trans s g a b a' b' a'' b'' :
  matched s g a b a' b' = true -> matched s g a' b' a'' b'' = true -> matched s g a b a'' b'' = true.
Proof.
  unfold matched. intros H1 H2.
  repeat match goal with
         | H : _ || _ = true |- _ => apply orb_true_iff in H; destruct H
         | H : _ && _ = true |- _ => apply andb_prop in H; destruct H
         end;
  apply orb_true_iff; [left|right|right|left]; apply andb_true_intro; split;
    eapply same_class_trans; eassumption.
Qed.

Lemma matched_one s g a b a' b' : matched s g a b a' b' = true -> same_class s g a' b' = true -> same_class s g a b = true.
Proof.
  unfold matched. intros H E.
  apply orb_true_iff in H as [H|H]; apply andb_prop in H as [H1 H2].
  - apply (same_class_trans _ _ _ a'); [exact H1|]. apply (same_class_trans _ _ _ b'); [exact E|]. now apply same_class_sym.
  - apply (same_class_trans _ _ _ b'); [exact H1|]. apply (same_class_trans _ _ _ a'); [now apply same_class_sym|]. now apply same_class_sym.
Qed.

Lemma matched_moves g a b a' b' : laws L -> decisions_name_holes s1 -> failed_at s2 g = false ->
  matched s1 g a b a' b' = true -> matched s2 g a b a' b' = true.
Proof.
  intros Hl Holes F2. unfold matched. intros H.
  apply orb_true_iff in H as [H|H]; apply andb_prop in H as [H1 H2]; apply orb_true_iff; [left|right];
    apply andb_true_intro; split; eapply class_moves; eassumption.
Qed.

(* A task [s1] holds, [s2] holds, where [s2] covers each task of [s1]. *)
Lemma task_moves t : laws L -> decisions_name_holes s1 ->
  (forall u, In u (tasks s1) -> covered L s2 (ITask u)) -> holds_task s1 t -> covered L s2 (ITask t).
Proof.
  intros Hl Holes Bt H. destruct (failed_at s2 (group_of t)) eqn:F2; [left; exists (group_of t); split; [reflexivity|exact F2]|right].
  cbn beta iota. unfold holds_task in H |- *. destruct (joined_by t) as [[a b]|] eqn:J.
  - destruct H as [E|(t' & a' & b' & Ht' & J' & G' & M)]; [left; eapply class_moves; eassumption|].
    fold (matched s1 (group_of t) a b a' b') in M. apply (matched_moves _ _ _ _ _ Hl Holes F2) in M.
    destruct (Bt t' Ht') as [(z & Ez & Fz)|C]; [injection Ez as <-; rewrite G', F2 in Fz; discriminate|].
    cbn beta iota in C. unfold holds_task in C. rewrite J', G' in C.
    destruct C as [E|(t'' & a'' & b'' & Ht'' & J'' & G'' & M')].
    + left. exact (matched_one _ _ _ _ _ _ M E).
    + right. exists t'', a'', b''. split; [exact Ht''|]. split; [exact J''|]. split; [exact G''|].
      exact (matched_trans _ _ _ _ _ _ _ _ M M').
  - destruct H as (u & Hu & A).
    destruct (Bt u Hu) as [(z & Ez & Fz)|C].
    + injection Ez as <-. destruct A as (_ & _ & _ & G & _). rewrite <- G, F2 in Fz. discriminate.
    + cbn beta iota in C. unfold holds_task in C. destruct A as (P & S & A' & G & N & Wf & O & D).
      unfold joined_by in J, C. rewrite <- S, J in C. destruct C as (u' & Hu' & A2).
      exists u'. split; [exact Hu'|]. exact (task_alike_trans t u u' (conj P (conj S (conj A' (conj G (conj N (conj Wf (conj O D))))))) A2).
Qed.
End Two.

(* `covered_transitive`, with the premises it lacks: both states rooted,
   the second's decisions agree, and the first's decided equalities name
   a hole. *)
Theorem covered_transitive_given s1 s2 j : laws L -> wf L s1 -> wf L s2 -> rooted s1 -> rooted s2 ->
  clash_free L s2 -> decisions_agree L s2 -> decisions_name_holes s1 -> below L s1 s2 -> covered L s1 j -> covered L s2 j.
Proof.
  intros Hl W1 W2 R1 R2 Cf Ag Holes B C.
  assert (Bt : below_but_tasks s1 s2) by (intros i Hi _; exact (B i Hi)).
  destruct j as [g up k a|t|t|w|c|b r|g f v|g e|g x|g [a|a b]|g o e|g x v|g x|g x|g x|e|c];
    try (eapply covered_moves; solve [eassumption | discriminate]).
  destruct C as [(z & Gj & F1)|C]; [left; exists z; split; [exact Gj|eapply failed_kept; eassumption]|].
  eapply task_moves; try eassumption.
  intros u Hu. apply B. unfold items_of. apply in_or_app; right. apply in_or_app; left. now apply in_map.
Qed.
End Transitive.

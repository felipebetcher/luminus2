(* The information order (`covered`) on one state: a well-formed state
   that keeps no conflict covers what it holds (`covered_refl_given`).

   Each item is covered by its own kind of read: a group's own layer is
   on its chain, so its equalities are in its view's closure, its one
   entry of a fact is below what `held` joins over the chain, and its
   decision is the one the view reads, as the decisions of a view agree
   where no conflict is kept (`decisions_agree`, Engine.v). A state an
   explaining run reaches may keep two decisions of a hole beside the
   conflict they met, and covers neither (`covered_refl_fails`,
   CoveringCounterexamples.v). *)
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

(* ------------------------------------------------------------ equal by structure *)

Lemma hole_eqb_refl x : hole_eqb x x = true.
Proof. induction x as [[b] [w|w]|x IH [h] i]; cbn; rewrite ?PeanoNat.Nat.eqb_refl, ?IH; reflexivity. Qed.

Lemma hole_eqb_true x y : hole_eqb x y = true -> x = y.
Proof.
  revert y. induction x as [[b] [w|w]|x IH [h] i]; intros [[b'] [w'|w']|y [h'] j] E; cbn in E; try discriminate;
    repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end;
    repeat match goal with H : PeanoNat.Nat.eqb _ _ = true |- _ => apply PeanoNat.Nat.eqb_eq in H end;
    try discriminate; subst; try reflexivity.
  now rewrite (IH y).
Qed.

Lemma act_eqb_refl a : act_eqb a a = true.
Proof. destruct a as [[w]|a b]; cbn; [apply PeanoNat.Nat.eqb_refl|now rewrite !value_eqb_refl]. Qed.

Lemma fact_eqb_refl f : fact_eqb f f = true.
Proof. destruct f; apply PeanoNat.Nat.eqb_refl. Qed.

(* In a list whose keys are apart, a key reads the value beside it. *)
Lemma assoc_apart {B} (l : list (fact * B)) f v : distinct_facts (map fst l) = true -> In (f, v) l -> assoc fact_eqb l f = Some v.
Proof.
  induction l as [|[f' v'] l IH]; intros D H; [destruct H|]. cbn in D |- *. apply andb_prop in D as [N D].
  destruct H as [E|H]; [injection E as -> ->; now rewrite fact_eqb_refl|].
  destruct (fact_eqb f f') eqn:E; [|now apply IH].
  exfalso. destruct f as [a], f' as [b]. apply PeanoNat.Nat.eqb_eq in E. subst b.
  apply negb_true_iff in N. rewrite (proj2 (existsb_exists _ _)) in N; [discriminate|].
  exists (Fact a). split; [exact (in_map fst l (Fact a, v) H)|apply fact_eqb_refl].
Qed.

Section Covering.
Variable L : language.

(* What `steady` (Runs.v) reads: a view's decisions of a hole agree
   outside a failed group, and a layer's older entries of a fact are below
   its first, which `held` reads. *)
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


Lemma task_alike_refl t : task_alike t t.
Proof. repeat split; apply incl_refl. Qed.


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

Lemma made_item s g x : In (IMade g x) (items_of s) -> exists h, In h (groups s) /\ gid h = g /\ In x (made h).
Proof. intros H. pieces H. apply in_map_iff in H as (x' & E & Hy). injection E as E1 E2. subst. eauto. Qed.

Lemma posted_item s g a : In (IPosted g a) (items_of s) -> exists h, In h (groups s) /\ gid h = g /\ In a (posted h).
Proof. intros H. pieces H. apply in_map_iff in H as (a' & E & Hy). injection E as E1 E2. subst. eauto. Qed.

(* No group keeps a conflict: a running state, as only an explaining run
   keeps one (`met_conflict`). *)
Definition keeps_no_conflict (s : state) : Prop := forall h, In h (groups s) -> met_here h = [].

Lemma unmarked s g x : keeps_no_conflict s -> conflicting_in L s g x = false.
Proof.
  intros K. unfold conflicting_in, marked, marked_as, entries_around.
  replace (flat_map _ (chain s g)) with (@nil (conflict * option subject)); [reflexivity|].
  induction (chain s g) as [|y l IH]; [reflexivity|]. cbn. rewrite <- IH, app_nil_r.
  destruct (find_group s y) as [k|] eqn:F; [|reflexivity]. symmetry. exact (K k (proj1 (find_group_some s y k F))).
Qed.

(* A group's own decision of [x] is its view's, where the decisions of
   its view agree. *)
Lemma decision_own s h e x v : wf L s -> keeps_no_conflict s -> In h (groups s) -> failed_at s (gid h) = false ->
  In e (equations h) -> by_rule e = true -> decided_side L e = Some (x, v) -> decision_of L s (gid h) x = Some v.
Proof.
  intros Hw K Hh F He B D.
  pose proof (find_group_named s h (wf_groups_apart L s Hw) Hh) as Fh.
  assert (Ag : forall u, In u (flat_map (fun e => match decision_in L x e with Some w => [w] | None => [] end) (layer_equations s (gid h))) -> u = v).
  { intros u Hu. unfold layer_equations in Hu. rewrite Fh in Hu.
    apply in_flat_map in Hu as (e' & He' & Hu).
    unfold decision_in in Hu. destruct (by_rule e') eqn:B'; [|destruct Hu].
    destruct (decided_side L e') as [[y w]|] eqn:D'; [|destruct Hu].
    destruct (hole_eqb x y) eqn:Xy; [|destruct Hu]. destruct Hu as [->|[]].
    apply hole_eqb_true in Xy. subst y.
    pose proof (wf_decisions_agree L s Hw) as A. unfold Engine.decisions_agree in A.
    rewrite forallb_forall in A. specialize (A h Hh). rewrite F in A. cbn [orb] in A.
    set (ds := flat_map _ _) in A.
    assert (In1 : forall e0 d, In e0 (equations h) -> by_rule e0 = true -> decided_side L e0 = Some d -> In d ds).
    { intros e0 d H0 B0 D0. apply in_flat_map. exists e0. split; [exact (store_has_layer s h Fh e0 H0)|]. rewrite B0, D0. now left. }
    rewrite forallb_forall in A. specialize (A (x, v) (In1 e (x, v) He B D)). rewrite forallb_forall in A.
    specialize (A (x, u) (In1 e' (x, u) He' B' D')). cbn in A. rewrite hole_eqb_refl, unmarked in A by exact K.
    cbn in A. rewrite orb_false_r in A. symmetry. now apply value_eqb_true. }
  assert (In0 : In v (flat_map (fun e => match decision_in L x e with Some w => [w] | None => [] end) (layer_equations s (gid h)))).
  { unfold layer_equations. rewrite Fh. apply in_flat_map. exists e. split; [exact He|].
    unfold decision_in. rewrite B, D, hole_eqb_refl. now left. }
  unfold decision_of. destruct (chain_head s (gid h)) as [rest ->]. cbn [find]. cbv beta.
  destruct (flat_map _ (layer_equations s (gid h))) as [|w ws] eqn:Ds; [destruct In0|]. cbv iota beta. rewrite Ds.
  replace w with v by (symmetry; apply Ag; now left).
  rewrite (proj2 (forallb_forall _ _)); [reflexivity|].
  intros u Hu. rewrite (Ag u (or_intror Hu)). apply value_eqb_refl.
Qed.

Definition covered_refl_given : Prop :=
  forall s j, laws L -> wf L s -> clash_free L s -> keeps_no_conflict s -> In j (items_of s) -> covered L s j.

Theorem covered_refl_given_holds : covered_refl_given.
Proof.
  intros s j Hl Hw _ K Hj.
  pose proof (wf_groups_apart L s Hw) as Ap.
  destruct j as [g up k a|t|t|w|c|b r|g f v|g e|g x|g [a|a b]|g o e|g x v|g x|g x|g x|e|c];
    try (right; exact Hj); try (right; exact I).
  - right. apply holds_task_in, task_in_items, Hj.
  - destruct (fact_item s g f v Hj) as (h & Hh & <- & Hf).
    assert (A : assoc fact_eqb (layer_facts s (gid h)) f = Some v).
    { unfold layer_facts. rewrite (find_group_named s h Ap Hh). apply assoc_apart; [|exact Hf].
      pose proof (wf_facts_apart L s Hw) as Fa. unfold facts_apart in Fa. rewrite forallb_forall in Fa. exact (Fa h Hh). }
    destruct (held_above_first s (gid h) f v Hl A) as (w & Hw' & J).
    right. exists w. now split.
  - destruct (equality_item s g e Hj) as (h & Hh & <- & He).
    assert (Hs : In e (store_at s (gid h))) by exact (store_has_layer s h (find_group_named s h Ap Hh) e He).
    destruct (failed_at s (gid h)) eqn:F; [left; exists (gid h); split; [reflexivity|exact F]|right].
    cbn beta iota. destruct (by_rule e) eqn:B.
    + destruct (decided_side L e) as [[x v]|] eqn:D.
      * exact (decision_own s h e x v Hw K Hh F He B D).
      * unfold same_class, class_of. apply existsb_exists. exists (other e). split; [apply in_class_in, Hs|apply value_eqb_refl].
    + unfold same_class, class_of. apply existsb_exists. exists (other e). split; [apply in_class_in, Hs|apply value_eqb_refl].
  - destruct (made_item s g x Hj) as (h & Hh & <- & Hx). right. cbn.
    unfold made_around. destruct (chain_head s (gid h)) as [rest ->]. cbn. unfold made_of. rewrite (find_group_named s h Ap Hh).
    apply orb_true_iff; left. apply existsb_exists. exists x. split; [exact Hx|apply hole_eqb_refl].
  - destruct (posted_item s g (Performed a) Hj) as (h & Hh & <- & Hx). right. cbn.
    unfold posted_around. destruct (chain_head s (gid h)) as [rest ->]. cbn. unfold posted_of. rewrite (find_group_named s h Ap Hh).
    apply orb_true_iff; left. apply existsb_exists. exists (Performed a). split; [exact Hx|apply act_eqb_refl].
Qed.
End Covering.

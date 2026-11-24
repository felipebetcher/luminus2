(* A well-formed state has no clash outside a failed group
   (`wf_clash_free`, Information.v): where a view's layers join with no
   clash (`views_bounded`), their join bounds each, the join being
   idempotent, commutative and associative; a name that is no group
   views Root's layer alone.

   Cost: none; these are proofs. *)
From Stdlib Require Import List Bool.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.lemmas.Foundations fixpoint.lemmas.Chains
  fixpoint.lemmas.Reads.
Import ListNotations.

Section Bounded.
Variable L : language.

(* Where the view's layers join, the join bounds each: none where it
   holds none. *)
Lemma view_join_bounds s f C : laws L ->
  match fold_right (fun h acc => match acc, assoc fact_eqb (layer_facts s h) f with
                                 | Clashed, _ => Clashed
                                 | Unheld, None => Unheld
                                 | Unheld, Some v => HeldAt (holds v)
                                 | HeldAt w, None => HeldAt w
                                 | HeldAt w, Some v => match join L f w (holds v) with Some x => HeldAt x | None => Clashed end
                                 end) Unheld C with
  | Unheld => forall x v, In x C -> assoc fact_eqb (layer_facts s x) f = Some v -> False
  | HeldAt w => forall x v, In x C -> assoc fact_eqb (layer_facts s x) f = Some v -> le L f (holds v) w
  | Clashed => True
  end.
Proof.
  intros Hl. induction C as [|y C IH]; [intros x v []|]. cbn [fold_right].
  destruct (fold_right _ Unheld C) as [|w|] eqn:E;
    destruct (assoc fact_eqb (layer_facts s y) f) as [u|] eqn:A; try exact I.
  - intros x v [<-|Hx] Ax; [rewrite A in Ax; injection Ax as <-; apply le_refl, Hl|exfalso; exact (IH x v Hx Ax)].
  - intros x v [<-|Hx] Ax; [rewrite A in Ax; discriminate|exact (IH x v Hx Ax)].
  - destruct (join L f w (holds u)) as [z|] eqn:J; [|exact I].
    destruct (join_above L f _ _ _ Hl J) as [Hw Hu].
    intros x v [<-|Hx] Ax; [rewrite A in Ax; injection Ax as <-; exact Hu|].
    exact (le_trans L Hl _ _ _ _ (IH x v Hx Ax) Hw).
  - intros x v [<-|Hx] Ax; [rewrite A in Ax; discriminate|exact (IH x v Hx Ax)].
Qed.

(* A view that does not clash on [f] bounds what its layers hold of it. *)
Lemma view_bounded s g f : laws L -> view_join L s g f <> Clashed ->
  exists w, forall x v, In x (chain s g) -> assoc fact_eqb (layer_facts s x) f = Some v -> join L f (holds v) w = Some w.
Proof.
  intros Hl N. pose proof (view_join_bounds s f (chain s g) Hl) as B. unfold view_join in N.
  destruct (fold_right _ Unheld (chain s g)) as [|w|].
  - exists (Value 0). intros x v Hx Ax. exfalso. exact (B x v Hx Ax).
  - exists w. exact B.
  - contradiction.
Qed.

Lemma fact_eq_dec (a b : fact) : {a = b} + {a <> b}.
Proof. decide equality; apply PeanoNat.Nat.eq_dec. Qed.

(* Where the check of [g]'s view passes, its layers are bounded. *)
Lemma bounded_of_check s g f : laws L ->
  forallb (fun f => match view_join L s g f with Clashed => false | _ => true end)
          (flat_map (fun x => map fst (layer_facts s x)) (chain s g)) = true ->
  exists w, forall x v, In x (chain s g) -> assoc fact_eqb (layer_facts s x) f = Some v -> join L f (holds v) w = Some w.
Proof.
  intros Hl H. destruct (in_dec fact_eq_dec f (flat_map (fun x => map fst (layer_facts s x)) (chain s g))) as [Hf|Hf].
  - apply view_bounded; [exact Hl|]. rewrite forallb_forall in H. specialize (H f Hf). intros E. rewrite E in H. discriminate.
  - exists (Value 0). intros x v Hx Ax. exfalso. apply Hf. apply in_flat_map. exists x. split; [exact Hx|].
    apply in_map_iff. exists (f, v). split; [reflexivity|exact (assoc_in f _ v Ax)].
Qed.

Theorem wf_clash_free_holds : wf_clash_free L.
Proof.
  intros s Hl W g f Fg.
  pose proof (wf_views_bounded L s W) as V. unfold views_bounded in V. rewrite forallb_forall in V.
  destruct (find_group s g) as [h|] eqn:F.
  - destruct (find_group_some s g h F) as [Hh <-]. specialize (V h Hh). rewrite Fg in V. exact (bounded_of_check s _ f Hl V).
  - (* no group of that name: its view is Root's *)
    pose proof (wf_rooted L s W) as R. destruct R as (r & Fr & Ur).
    destruct (find_group_some s [] r Fr) as [Hr Gr].
    assert (Ng : g <> []) by (intros ->; congruence).
    assert (Cr : chain s [] = [[]]) by (unfold chain; apply climb_root; exists r; now split).
    assert (Cg : chain s g = [g; []]).
    { unfold chain. destruct (length (groups s)) as [|n] eqn:N; [destruct (groups s); [contradiction|discriminate]|].
      rewrite climb_step. unfold stops, up_of. rewrite F.
      destruct (same_path [] g) eqn:E; [apply same_path_eq in E; congruence|]. f_equal. apply climb_root. exists r; now split. }
    assert (Fr0 : failed_at s [] = false).
    { unfold failed_at in Fg |- *. rewrite Cg in Fg. rewrite Cr. cbn in Fg |- *. rewrite F in Fg. cbn in Fg. exact Fg. }
    specialize (V r Hr). rewrite Gr, Fr0 in V. destruct (bounded_of_check s [] f Hl V) as (w & Hw).
    exists w. intros x v Hx Ax. rewrite Cg in Hx. destruct Hx as [<-|[<-|[]]].
    + unfold layer_facts in Ax. rewrite F in Ax. discriminate.
    + apply (Hw [] v); [rewrite Cr; now left|exact Ax].
Qed.
End Bounded.

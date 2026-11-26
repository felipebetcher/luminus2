(* What an edit of one group keeps: an edit that keeps the group's name,
   parent and layers, adds to what is made and posted in it, and fails it
   at most (`keeps_layers`), keeps every read of the layers
   (`edit_layers_kept`) and what is covered (`covered_edit`). A conflict
   met is such an edit: it fails the attempt around, or, explaining, keeps
   the conflict in it (`met_conflict_edit`).

   Cost: none; these are proofs. *)
From Stdlib Require Import List Bool.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.lemmas.Foundations fixpoint.lemmas.Equate.
Import ListNotations.

Section Edits.
Variable L : language.

(* An edit that keeps a group's name, parent and layers, adds to what is
   made and posted in it, and fails it at most. *)
Definition keeps_layers (e : group -> group) : Prop :=
  forall h, gid (e h) = gid h /\ up (e h) = up h /\ facts (e h) = facts h /\ equations (e h) = equations h /\
            incl (made h) (made (e h)) /\ incl (posted h) (posted (e h)) /\ (is_failed h = true -> is_failed (e h) = true) /\
            forall i, In i (group_items h) -> In i (group_items (e h)) \/ (is_failed (e h) = true /\ item_group i = Some (gid h)).

Lemma find_edited s a e hh x : find_group s a = Some hh -> keeps_layers e ->
  find_group (edit_group s a e) x = match find_group s x with Some k => Some (if same_path x a then e k else k) | None => None end.
Proof.
  intros F E. rewrite (find_group_edit s a e hh x F (fun k => proj1 (E k))).
  destruct (same_path x a) eqn:S; [apply same_path_eq in S; subst x; now rewrite F|]. now destruct (find_group s x).
Qed.

Lemma edit_layers_kept s a e : keeps_layers e -> layers_kept s (edit_group s a e).
Proof.
  intros E. destruct (find_group s a) as [hh|] eqn:F.
  2:{ unfold edit_group; rewrite F. repeat split; trivial. }
  split; [unfold edit_group; rewrite F; cbn; apply length_map|].
  split; [unfold edit_group; rewrite F; reflexivity|]. intros g.
  unfold up_of, layer_facts, layer_equations, failed_here. rewrite (find_edited s a e hh g F E).
  destruct (find_group s g) as [k|]; [|repeat split; trivial].
  destruct (same_path g a); [|repeat split; trivial].
  destruct (E k) as (_ & U & Fa & Eq & _ & _ & Fl & _). rewrite U, Fa, Eq. repeat split; trivial.
Qed.

Lemma made_of_edit s a e x : keeps_layers e -> incl (made_of s x) (made_of (edit_group s a e) x).
Proof.
  intros E. unfold made_of. destruct (find_group s a) as [hh|] eqn:F; [|unfold edit_group; rewrite F; apply incl_refl].
  rewrite (find_edited s a e hh x F E). destruct (find_group s x) as [k|]; [|apply incl_refl].
  destruct (same_path x a); [apply (E k)|apply incl_refl].
Qed.

Lemma posted_of_edit s a e x : keeps_layers e -> incl (posted_of s x) (posted_of (edit_group s a e) x).
Proof.
  intros E. unfold posted_of. destruct (find_group s a) as [hh|] eqn:F; [|unfold edit_group; rewrite F; apply incl_refl].
  rewrite (find_edited s a e hh x F E). destruct (find_group s x) as [k|]; [|apply incl_refl].
  destruct (same_path x a); [apply (E k)|apply incl_refl].
Qed.

(* A membership found on a chain holds on a chain whose lists grew. *)
Lemma existsb_grows {A B} (l : list A) (P Q : A -> list B) (f : B -> bool) :
  (forall y, incl (P y) (Q y)) -> existsb (fun y => existsb f (P y)) l = true -> existsb (fun y => existsb f (Q y)) l = true.
Proof.
  intros H E. apply existsb_exists in E as (y & Hy & E). apply existsb_exists. exists y. split; [exact Hy|].
  apply existsb_exists in E as (z & Hz & E). apply existsb_exists. exists z. split; [now apply H|exact E].
Qed.

(* Every item of [s] the edited state holds, or it is of a group the
   edited state has failed. *)
Lemma items_edit s a e j : names_apart s -> keeps_layers e -> In j (items_of s) ->
  In j (items_of (edit_group s a e)) \/ exists g, item_group j = Some g /\ failed_at (edit_group s a e) g = true.
Proof.
  intros D E Hj. destruct (find_group s a) as [hh|] eqn:F; [|left; unfold edit_group; now rewrite F].
  pose proof (find_group_some s a hh F) as [Hhh Ga].
  unfold items_of in Hj. apply in_app_or in Hj as [Hj|Hj]; [|left; unfold edit_group; rewrite F; unfold items_of; cbn; apply in_or_app; now right].
  apply in_flat_map in Hj as (k & Hk & Hj).
  destruct (same_path (gid k) (gid hh)) eqn:S.
  - apply same_path_eq in S. rewrite (names_apart_one s k hh D Hk Hhh S) in Hj.
    destruct (E hh) as (_ & _ & _ & _ & _ & _ & _ & It). destruct (It j Hj) as [Hi|(Fl & Ig)].
    + left. unfold edit_group. rewrite F. unfold items_of. cbn. apply in_or_app; left. apply in_flat_map.
      exists (e hh). split; [|exact Hi]. apply in_map_iff. exists hh. split; [|exact Hhh].
      rewrite (proj1 (E hh)), same_path_refl. reflexivity.
    + right. exists (gid hh). split; [exact Ig|]. unfold failed_at. apply existsb_exists. exists (gid hh).
      split; [apply chain_has|]. rewrite (find_edited s a e hh (gid hh) F E), Ga, F, same_path_refl. exact Fl.
  - left. unfold edit_group. rewrite F. unfold items_of. cbn. apply in_or_app; left. apply in_flat_map.
    exists k. split; [|exact Hj]. apply in_map_iff. exists k. split; [|exact Hk]. now rewrite (proj1 (E hh)), S.
Qed.

(* An edit that keeps every layer keeps what is covered. *)
Lemma holds_task_kept s s' t : layers_kept s s' -> (forall x, incl (posted_of s x) (posted_of s' x)) ->
  holds_task L s t -> holds_task L s' t.
Proof.
  intros K P H. unfold holds_task, holds_task_here in *. pose proof K as (_ & T & _). rewrite T.
  destruct (joined_by t) as [[a b]|].
  - destruct H as [H|(t' & a' & b' & Ht & J & Eg & E)]; [left; now rewrite (same_class_kept s s' _ _ _ K)|right].
    exists t', a', b'. repeat rewrite (same_member_kept L s s' _ _ _ K). auto.
  - exact H.
Qed.

Lemma covered_edit s a e j : names_apart s -> keeps_layers e -> covered L s j -> covered L (edit_group s a e) j.
Proof.
  intros D E C. pose proof (edit_layers_kept s a e E) as K.
  destruct C as [(g & Ig & Fg)|C]; [left; exists g; split; [exact Ig|]; now apply (failed_at_kept s)|].
  destruct j; cbn -[held decision_of same_class decided_side items_of made_around posted_here] in C;
    try (destruct (items_edit s a e _ D E C) as [Hi|(g' & Ig & Fg)]; [right; exact Hi|left; exists g'; split; [exact Ig|exact Fg]]);
    right; cbn -[held decision_of same_class decided_side items_of made_around posted_here].
  - apply (holds_task_kept s); [exact K|intros x; apply posted_of_edit, E|exact C].
  - exact I.
  - destruct C as (w & Hw & J). exists w. now rewrite (held_kept L s _ _ _ K).
  - destruct (by_rule e0); [destruct (decided_side L e0) as [[x0 v0]|]|];
      first [rewrite (decision_of_kept L s _ _ _ K); exact C | rewrite (same_class_kept s _ _ _ _ K); exact C].
  - unfold made_around in *. rewrite (chain_kept s _ _ K). revert C. apply existsb_grows. intros y. now apply made_of_edit.
  - destruct a0; [|exact I]. unfold posted_here in *. apply existsb_exists in C as (z & Hz & Ez).
    apply existsb_exists. exists z. split; [now apply posted_of_edit|exact Ez].
Qed.

(* A conflict met fails a group, or, explaining, keeps the conflict in
   it: either keeps what is covered. *)
Lemma met_conflict_edit s g c on : exists e, keeps_layers e /\ met_conflict s g c on = edit_group s (attempt_of s g) e.
Proof.
  unfold met_conflict. destruct (explained s g); (eexists; split; [|reflexivity]); intros h.
  - repeat split; try reflexivity; try apply incl_refl; first [intros F; exact F | intros i Hi; now apply with_met_here_items].
  - destruct (failed_by_keeps (mode_of s) c h) as (G & U & F & Q & M & P & X).
    repeat split; try assumption; try (rewrite M; apply incl_refl); try (rewrite P; apply incl_refl);
      first [intros _; exact X | intros i Hi; now apply failed_by_items].
Qed.

Lemma covered_met_conflict s g c on j : names_apart s -> covered L s j -> covered L (met_conflict s g c on) j.
Proof. intros D C. destruct (met_conflict_edit s g c on) as (e & E & ->). now apply covered_edit. Qed.

Lemma met_conflict_layers s g c on : layers_kept s (met_conflict s g c on).
Proof. destruct (met_conflict_edit s g c on) as (e & E & ->). now apply edit_layers_kept. Qed.

Lemma met_conflict_names_apart s g c on : names_apart s -> names_apart (met_conflict s g c on).
Proof. intros D. destruct (met_conflict_edit s g c on) as (e & E & ->). apply names_apart_edit; [apply E|exact D]. Qed.
End Edits.

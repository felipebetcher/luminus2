(* Two alike states (`alike`, EngineStatements.v) that take the same
   simple step stay alike. The steps of `MakeHole`, `MakeDecided`, `Post`
   and `Require` replace their task and edit no group but in what it made
   and posted (`edits`), which `alike` reads only through the view
   (`made_around`) and the actions posted, and which no other read of a
   view reads. So the proof has three parts:
   - an edit of what groups made and posted leaves every other read of a
     view as it was (`chain_edit` and the rest);
   - between two well-formed alike states, a group of the first that has
     not failed has a partner of its name in the second, alike, and its
     chain is the same in both (`chain_same`);
   - the tasks: the task that steps and its partner are each replaced by
     tasks alike, and no other task is held by them, for no two tasks
     share a name (`tasks_alike_after`).

   Cost: none; these are proofs. *)
From Stdlib Require Import List Bool Permutation.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.lemmas.Foundations fixpoint.lemmas.General.
From Proof Require fixpoint.lemmas.Equate fixpoint.lemmas.Covering fixpoint.lemmas.Chains fixpoint.lemmas.Reads.
From Proof Require Import fixpoint.lemmas.Asides.
Import ListNotations.

(* ------------------------------------------------------------ an edit of what groups made and posted *)

(* [h'] is [h] but what it made, and the acts [add] gives its name posted
   in front. *)
Definition edited (add : list nat -> list act) (h h' : group) : Prop :=
  gid h' = gid h /\ up h' = up h /\ kind_of_group h' = kind_of_group h /\ opened_at h' = opened_at h /\
  facts h' = facts h /\ equations h' = equations h /\ posted h' = add (gid h) ++ posted h /\
  main h' = main h /\ ends h' = ends h /\ frozen h' = frozen h /\ heads_read h' = heads_read h /\
  met_here h' = met_here h /\ kept_makers h' = kept_makers h.

Definition edits (add : list nat -> list act) (s r : state) : Prop := Forall2 (edited add) (groups s) (groups r).

Section Edits.
Variable L : language.
Variables (add : list nat -> list act) (s r : state).
Hypothesis E : edits add s r.

Lemma find_edit g :
  match find_group s g, find_group r g with
  | Some h, Some h' => edited add h h'
  | None, None => True
  | _, _ => False
  end.
Proof.
  unfold find_group. generalize E; unfold edits; generalize (groups s) (groups r); intros l1 l2 H.
  induction H as [|x y l1 l2 Hxy _ IH]; cbn; [exact I|].
  rewrite (proj1 Hxy). destruct (same_path (gid x) g); [exact Hxy|exact IH].
Qed.

Ltac field_edit g := pose proof (find_edit g) as F;
  destruct (find_group s g), (find_group r g); try contradiction; [apply F|reflexivity].

Lemma up_of_edit g : up_of r g = up_of s g. Proof. unfold up_of. field_edit g. Qed.
Lemma layer_facts_edit g : layer_facts r g = layer_facts s g. Proof. unfold layer_facts. field_edit g. Qed.
Lemma layer_equations_edit g : layer_equations r g = layer_equations s g. Proof. unfold layer_equations. field_edit g. Qed.
Lemma failed_here_edit g :
  match find_group r g with Some h => is_failed h | None => false end =
  match find_group s g with Some h => is_failed h | None => false end.
Proof. pose proof (find_edit g) as F. destruct (find_group s g), (find_group r g); try contradiction; [|reflexivity].
  unfold is_failed. now rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 F)))))))). Qed.
Lemma kept_here_edit g :
  match find_group r g with Some k => met_here k | None => [] end = match find_group s g with Some k => met_here k | None => [] end.
Proof. field_edit g. Qed.

Lemma climb_edit n g : climb n r g = climb n s g.
Proof. revert g; induction n as [|n IH]; intros g; cbn; [reflexivity|]. now rewrite up_of_edit, IH. Qed.
Lemma chain_edit g : chain r g = chain s g.
Proof. unfold chain. rewrite <- (Forall2_length E). apply climb_edit. Qed.

Lemma store_at_edit g : store_at r g = store_at s g.
Proof. unfold store_at. rewrite chain_edit. apply flat_map_ext. intros; apply layer_equations_edit. Qed.
Lemma class_of_edit g v : class_of r g v = class_of s g v.
Proof. unfold class_of. now rewrite store_at_edit. Qed.
Lemma same_class_edit g a b : same_class r g a b = same_class s g a b.
Proof. unfold same_class. now rewrite class_of_edit. Qed.
Lemma held_edit g f : held L r g f = held L s g f.
Proof.
  unfold held. rewrite chain_edit. induction (chain s g) as [|x l IH]; cbn; [reflexivity|]. now rewrite layer_facts_edit, IH.
Qed.
Lemma decision_of_edit g x : decision_of L r g x = decision_of L s g x.
Proof.
  unfold decision_of. rewrite chain_edit. cbv zeta.
  rewrite (find_ext _ (fun h => match flat_map (fun e => match decision_in L x e with Some w => [w] | None => [] end)
                                                (layer_equations s h) with [] => false | _ => true end))
    by (intros h; now rewrite layer_equations_edit).
  destruct (find _ _) as [h|]; [|reflexivity]. now rewrite layer_equations_edit.
Qed.
Lemma failed_at_edit g : failed_at r g = failed_at s g.
Proof. unfold failed_at. rewrite chain_edit. apply existsb_ext. intros x. apply failed_here_edit. Qed.
Lemma failed_above_edit g : failed_above r g = failed_above s g.
Proof. unfold failed_above. now rewrite up_of_edit, failed_at_edit. Qed.
Lemma entries_around_edit g : entries_around r g = entries_around s g.
Proof. unfold entries_around. rewrite chain_edit. apply flat_map_ext. intros; apply kept_here_edit. Qed.
Lemma same_subject_edit g x y : same_subject r g x y = same_subject s g x y.
Proof. unfold same_subject. destruct x, y; try reflexivity. apply same_class_edit. Qed.
Lemma marked_as_edit g k x : marked_as r g k x = marked_as s g k x.
Proof.
  unfold marked_as. rewrite entries_around_edit. apply existsb_ext. intros e.
  destruct (snd e); [now rewrite same_subject_edit|reflexivity].
Qed.
Lemma subject_sources_edit g x : subject_sources L r g x = subject_sources L s g x.
Proof. unfold subject_sources. destruct x; [now rewrite class_of_edit, store_at_edit|now rewrite held_edit]. Qed.
Lemma kept_in_edit g w x src : kept_in r g w x src <-> kept_in s g w x src.
Proof.
  unfold kept_in. pose proof (find_edit g) as F.
  destruct (find_group s g) as [h|], (find_group r g) as [h'|]; try contradiction.
  - rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 F)))))))))))).
    split; intros (from & y & H1 & H2 & H3); exists from, y; (split; [exact H1|]); (split; [|exact H3]);
      destruct x, y; try exact H2; [rewrite same_subject_edit in *; exact H2..].
  - split; intros (from & y & [] & _).
Qed.

Lemma store_values_edit : store_values r = store_values s.
Proof.
  unfold store_values. generalize E; unfold edits; generalize (groups s) (groups r); intros l1 l2 H.
  induction H as [|x y l1 l2 Hxy _ IH]; cbn; [reflexivity|].
  now rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hxy)))))), IH.
Qed.
Lemma grown_edit n g seen : grown L n r g seen = grown L n s g seen.
Proof.
  revert seen; induction n as [|n IH]; intros seen; [reflexivity|]. cbn [grown].
  replace (flat_map (fun u => class_of r g u ++ flat_map (parts_of L) (class_of r g u)) seen)
    with (flat_map (fun u => class_of s g u ++ flat_map (parts_of L) (class_of s g u)) seen)
    by (apply flat_map_ext; intros u; now rewrite class_of_edit).
  destruct (filter _ _); [reflexivity|]. apply IH.
Qed.
Lemma cycle_in_edit g : cycle_in L r g = cycle_in L s g.
Proof.
  unfold cycle_in, reached_from, universe. rewrite store_at_edit, store_values_edit.
  rewrite (filter_ext' _ (fun v => let cl := class_of s g v in
                                existsb (fun u => match shape_of L u with IsHole _ => true | _ => false end) cl &&
                                match shape_of L v with
                                | HeadOver _ ps => existsb (fun u => existsb (value_eqb u) cl)
                                                     (grown L (S (length (flat_map (subterms L) (ps ++ store_values s)))) s g ps)
                                | _ => false end)).
  - destruct (least_by _ _); [|reflexivity]. now rewrite class_of_edit.
  - intros v. cbv zeta. rewrite class_of_edit. destruct (shape_of L v); try reflexivity. now rewrite grown_edit.
Qed.
Lemma refutation_edit g : refutation L r g = refutation L s g.
Proof.
  unfold refutation. rewrite failed_at_edit, cycle_in_edit, up_of_edit, cycle_in_edit.
  destruct (cycle_in L s g) as [[x v]|]; [|reflexivity]. destruct (cycle_in L s (up_of s g)); [reflexivity|].
  now rewrite marked_as_edit.
Qed.

(* A well-formed state edited so ends its step where it is. *)
Lemma step_ends_edit : refuted_failed L s = true -> (forall h, In h (groups r) -> refutation L r (gid h) = None) /\
  step_ends L r = r.
Proof.
  intros R. assert (N : forall h, In h (groups r) -> refutation L r (gid h) = None).
  { intros h' Hh'. rewrite refutation_edit.
    destruct (fixpoint.lemmas.Equate.Forall2_partner _ _ _ h' (Forall2_flip E) Hh') as (h & Hh & Eh). rewrite (proj1 Eh).
    unfold refuted_failed in R. rewrite forallb_forall in R. specialize (R h Hh).
    destruct (refutation L s (gid h)); [discriminate|reflexivity]. }
  split; [exact N|]. unfold step_ends. cbn [refuted].
  rewrite filter_none_in; [reflexivity|]. intros g Hg. apply in_map_iff in Hg as (h & <- & Hh). now rewrite (N h Hh).
Qed.
End Edits.

(* ------------------------------------------------------------ two alike states, well formed *)

Lemma gat_gid h k : group_alike_top h k -> gid h = gid k.
Proof. unfold group_alike_top, group_alike. destruct (main h) as [[]|]; intros H; apply H. Qed.
Lemma gat_up h k : group_alike_top h k -> up h = up k.
Proof. unfold group_alike_top, group_alike. destruct (main h) as [[]|]; intros H; apply H. Qed.
Lemma gat_main h k : group_alike_top h k -> main h = main k.
Proof.
  unfold group_alike_top, group_alike. destruct (main h) as [[]|] eqn:M; intros H;
    first [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H)))))))|exact (proj2 (proj2 (proj2 H)))].
Qed.

Section Partners.
Variable L : language.
Variables s1 s2 : state.
Hypotheses (W1 : wf L s1) (W2 : wf L s2) (A : alike L s1 s2).

Let R1 := fixpoint.lemmas.Reads.wf_rooted L s1 W1.

Lemma partner h1 : In h1 (groups s1) -> failed_above s1 (gid h1) = false ->
  exists h2, In h2 (groups s2) /\ failed_above s2 (gid h2) = false /\ group_alike_top h1 h2.
Proof.
  intros Hh F. destruct A as (_ & _ & (l & P & G) & _).
  assert (H1 : In h1 (filter (fun h => negb (failed_above s1 (gid h))) (groups s1))) by (apply filter_In; now rewrite F).
  destruct (fixpoint.lemmas.Equate.Forall2_partner _ _ _ h1 G H1) as (h2 & Hh2 & Gh).
  apply (Permutation_in _ (Permutation_sym P)), filter_In in Hh2 as [Hh2 F2].
  exists h2. split; [exact Hh2|]. split; [now apply negb_true_iff in F2|exact Gh].
Qed.

Lemma find_partner g h1 : find_group s1 g = Some h1 -> failed_above s1 g = false ->
  exists h2, find_group s2 g = Some h2 /\ group_alike_top h1 h2.
Proof.
  intros E F. destruct (find_group_some s1 g h1 E) as [Hh <-].
  destruct (partner h1 Hh F) as (h2 & Hh2 & _ & Gh). exists h2. split; [|exact Gh].
  rewrite (gat_gid _ _ Gh). exact (fixpoint.lemmas.Covering.find_group_named s2 h2 (wf_groups_apart L s2 W2) Hh2).
Qed.

(* Every name on the chain of a group of a well-formed state is a group. *)
Lemma climb_found s n g : wf L s -> find_group s g <> None -> forall y, In y (climb n s g) -> find_group s y <> None.
Proof.
  intros W. revert g; induction n as [|n IH]; intros g F y Hy; [destruct Hy as [<-|[]]; exact F|].
  rewrite fixpoint.lemmas.Chains.climb_step in Hy. destruct (fixpoint.lemmas.Chains.stops s g) eqn:St;
    [destruct Hy as [<-|[]]; exact F|].
  destruct Hy as [<-|Hy]; [exact F|]. apply (IH (up_of s g)); [|exact Hy].
  destruct (find_group s g) as [k|] eqn:Ek; [|contradiction]. destruct (find_group_some s g k Ek) as [Hk <-].
  unfold up_of. rewrite Ek. pose proof (wf_parents_held L s W) as P. unfold parents_held in P.
  rewrite forallb_forall in P. specialize (P k Hk). apply orb_true_iff in P as [P|P].
  - exfalso. apply same_path_eq in P. unfold fixpoint.lemmas.Chains.stops, up_of in St. rewrite Ek in St.
    pose proof (wf_root_held L s W) as Rh. unfold root_held in Rh. apply existsb_exists in Rh as (k' & Hk' & E').
    apply andb_prop in E' as [E1 E2]. apply same_path_eq in E1, E2.
    rewrite (names_apart_one s k k' (wf_names_apart L s W) Hk Hk' (eq_trans P (eq_sym E1))), E2, <- E1 in St.
    rewrite same_path_refl in St. discriminate.
  - apply andb_prop in P as [_ P]. apply existsb_exists in P as (k' & Hk' & E'). apply same_path_eq in E'.
    unfold find_group. intros N. rewrite <- E' in N. pose proof (find_none _ _ N k' Hk') as N'. cbn beta in N'. rewrite same_path_refl in N'. discriminate.
Qed.

Lemma chain_found s g : wf L s -> find_group s g <> None -> forall y, In y (chain s g) -> find_group s y <> None.
Proof. intros W; apply climb_found, W. Qed.

Lemma unfailed_on_chain s g y : wf L s -> failed_at s g = false -> In y (chain s g) ->
  failed_at s y = false /\ failed_above s y = false.
Proof.
  intros W F Hy. pose proof (fixpoint.lemmas.Reads.wf_rooted L s W) as R.
  assert (Fy : failed_at s y = false).
  { destruct (failed_at s y) eqn:E; [|reflexivity]. rewrite (fixpoint.lemmas.Chains.failed_below L s g y W R Hy E) in F. discriminate. }
  split; [exact Fy|]. unfold failed_above. destruct (same_path (up_of s y) y) eqn:St; [reflexivity|]. cbn.
  destruct (failed_at s (up_of s y)) eqn:E; [|reflexivity].
  pose proof (fixpoint.lemmas.Chains.chain_parent L s g y W R Hy St) as Hu.
  rewrite (fixpoint.lemmas.Chains.failed_below L s g _ W R Hu E) in F. discriminate.
Qed.

Lemma up_same g y : find_group s1 g <> None -> failed_at s1 g = false -> In y (chain s1 g) -> up_of s1 y = up_of s2 y.
Proof.
  intros F U Hy. destruct (find_group s1 y) as [k|] eqn:Ek; [|exfalso; exact (chain_found s1 g W1 F y Hy Ek)].
  destruct (find_partner y k Ek (proj2 (unfailed_on_chain s1 g y W1 U Hy))) as (k2 & Ek2 & G).
  unfold up_of. rewrite Ek, Ek2. exact (gat_up _ _ G).
Qed.

Lemma climb_same n g : (forall y, In y (climb n s1 g) -> up_of s1 y = up_of s2 y) -> climb n s1 g = climb n s2 g.
Proof.
  revert g; induction n as [|n IH]; intros g H; [reflexivity|]. cbn [climb].
  rewrite <- (H g) by (cbn; destruct (same_path _ _); now left).
  destruct (same_path (up_of s1 g) g) eqn:St; [reflexivity|]. f_equal. apply IH.
  intros y Hy. apply H. cbn. rewrite St. now right.
Qed.

Lemma chain_same g : find_group s1 g <> None -> failed_at s1 g = false -> chain s1 g = chain s2 g.
Proof.
  intros F U. assert (Up : forall y, In y (chain s1 g) -> up_of s1 y = up_of s2 y) by (intros y; now apply up_same).
  pose proof (climb_same _ g Up) as C. unfold chain in *.
  pose proof (fixpoint.lemmas.Chains.chain_stops L s1 g W1 R1) as St1. unfold chain in St1.
  assert (St : fixpoint.lemmas.Chains.stops s2 (last (climb (length (groups s1)) s2 g) [0]) = true).
  { rewrite <- C. unfold fixpoint.lemmas.Chains.stops in *. rewrite <- (Up _); [exact St1|].
    destruct (climb (length (groups s1)) s1 g) eqn:Ec; [exfalso; exact (fixpoint.lemmas.Chains.climb_not_nil s1 _ g Ec)|].
    apply fixpoint.lemmas.Chains.last_in. }
  rewrite C. destruct (Compare_dec.le_ge_dec (length (groups s1)) (length (groups s2))) as [Le|Ge].
  - symmetry. exact (fixpoint.lemmas.Chains.climb_stable s2 _ g St _ Le).
  - pose proof (fixpoint.lemmas.Chains.chain_stops L s2 g W2 (fixpoint.lemmas.Reads.wf_rooted L s2 W2)) as St2.
    exact (fixpoint.lemmas.Chains.climb_stable s2 _ g St2 _ Ge).
Qed.

Lemma failed_same g : find_group s1 g <> None -> failed_at s1 g = false -> failed_at s2 g = false.
Proof.
  intros F U. pose proof U as U'. unfold failed_at in U' |- *. rewrite <- (chain_same g F U).
  apply existsb_none_in. intros y Hy. pose proof (existsb_false_in' _ _ _ U' Hy) as Fy. cbn beta in Fy.
  destruct (find_group s1 y) as [k|] eqn:Ek; [|exfalso; exact (chain_found s1 g W1 F y Hy Ek)].
  destruct (find_partner y k Ek (proj2 (unfailed_on_chain s1 g y W1 U Hy))) as (k2 & Ek2 & G).
  rewrite Ek2. unfold is_failed in *. now rewrite <- (gat_main _ _ G).
Qed.
End Partners.

(* ------------------------------------------------------------ the tasks *)

Lemma distinct_nodup l : distinct_paths l = true -> NoDup l.
Proof.
  induction l as [|x l IH]; intros D; [constructor|]. cbn in D. apply andb_prop in D as [N D].
  constructor; [|exact (IH D)]. intros Hx. apply negb_true_iff in N.
  assert (T : existsb (same_path x) l = true) by (apply existsb_exists; exists x; split; [exact Hx|apply same_path_refl]).
  congruence.
Qed.

(* No two tasks share a name: a task other than the one at [i] has
   another name. *)
Lemma name_apart (l : list task) i t w : distinct_paths (map name l) = true -> nth_error l i = Some t ->
  In w (without i l) -> name w <> name t.
Proof.
  intros D Ht Hw E. pose proof (distinct_nodup _ D) as N.
  rewrite <- (firstn_skipn i l), (fixpoint.lemmas.Reads.skipn_at l i t Ht), map_app in N. cbn in N.
  apply NoDup_remove_2 in N. apply N. rewrite <- map_app, <- E. apply in_map. exact Hw.
Qed.

Definition task_alike_sym t u : task_alike t u -> task_alike u t.
Proof. intros (P & S & A & G & N & W & O & D1 & D2). repeat split; try (symmetry; assumption); assumption. Qed.
Definition task_alike_trans t u v : task_alike t u -> task_alike u v -> task_alike t v.
Proof.
  intros (P & S & A & G & N & W & O & D1 & D2) (P' & S' & A' & G' & N' & W' & O' & D1' & D2').
  repeat split; try congruence; eapply incl_tran; eassumption.
Qed.

Lemma same_member_of_class (L : language) s1 s2 :
  (forall g x y, same_class s1 g x y = same_class s2 g x y) ->
  forall g x y, same_member L s1 g x y = same_member L s2 g x y.
Proof. intros H g x y; unfold same_member; now rewrite H. Qed.

(* What the first held of the second, the two states each with their
   stepping task replaced by tasks alike still hold. *)
Lemma tasks_held_after (L : language) (a b ra rb : state) i j t u (ns ns' : list task) :
  distinct_paths (map name (tasks a)) = true -> nth_error (tasks a) i = Some t -> nth_error (tasks b) j = Some u ->
  task_alike t u -> joined_by u = None ->
  (forall w, In w (tasks a) -> failed_at a (group_of w) = false -> holds_task_here L b w) ->
  tasks ra = ns ++ without i (tasks a) -> tasks rb = ns' ++ without j (tasks b) ->
  (forall w, In w ns -> exists w', In w' ns' /\ task_alike w w') -> (forall w, In w ns -> joined_by w = None) ->
  (forall g, failed_at ra g = failed_at a g) -> (forall g x y, same_class rb g x y = same_class b g x y) ->
  forall w, In w (tasks ra) -> failed_at ra (group_of w) = false -> holds_task_here L rb w.
Proof.
  intros D Ht Hu Tu Ju Held Ta Tb New NewJ Fa Sb w Hw Fw. rewrite Ta in Hw. apply in_app_or in Hw as [Hw|Hw].
  - destruct (New w Hw) as (w' & Hw' & Aw). unfold holds_task_here. rewrite (NewJ w Hw).
    exists w'. split; [rewrite Tb; apply in_or_app; now left|exact Aw].
  - pose proof (Held w (fixpoint.lemmas.Reads.in_of_without _ _ _ Hw) ltac:(rewrite <- Fa; exact Fw)) as H.
    unfold holds_task_here in H |- *. destruct (joined_by w) as [[x y]|] eqn:Jw.
    + cbv zeta in H |- *. destruct H as (t' & a' & b' & Ht' & J & G & E).
      exists t', a', b'. split; [|split; [exact J|split; [exact G|rewrite !(same_member_of_class L _ _ Sb); exact E]]].
      rewrite Tb. apply in_or_app; right. apply (fixpoint.lemmas.Reads.in_without _ j u); [exact Hu|exact Ht'|].
      intros ->. congruence.
    + destruct H as (v & Hv & Av). exists v. split; [|exact Av]. rewrite Tb. apply in_or_app; right.
      apply (fixpoint.lemmas.Reads.in_without _ j u); [exact Hu|exact Hv|]. intros ->.
      apply (name_apart _ i t w D Ht Hw). destruct Av as (_ & _ & _ & _ & N1 & _), Tu as (_ & _ & _ & _ & N2 & _). congruence.
Qed.

(* ------------------------------------------------------------ alike, after *)

Lemma Forall2_filter {A B} (R : A -> B -> Prop) p q l1 l2 :
  Forall2 R l1 l2 -> (forall x y, R x y -> p x = q y) -> Forall2 R (filter p l1) (filter q l2).
Proof.
  intros H E; induction H as [|x y l1 l2 Hxy _ IH]; cbn; [constructor|]. rewrite (E x y Hxy).
  destruct (q y); [constructor; assumption|exact IH].
Qed.

Lemma Forall2_square {A B C D} (R : A -> B -> Prop) (S : A -> C -> Prop) (T : B -> D -> Prop) (R' : C -> D -> Prop) a b a' b' :
  Forall2 R a b -> Forall2 S a a' -> Forall2 T b b' -> (forall x y x' y', R x y -> S x x' -> T y y' -> R' x' y') ->
  Forall2 R' a' b'.
Proof.
  intros H; revert a' b'; induction H as [|x y a b Hxy _ IH]; intros a' b' Ha Hb Hs;
    inversion Ha; subst; inversion Hb; subst; constructor; eauto.
Qed.

Lemma same_set_app {A} (x a b : list A) : same_set a b -> same_set (x ++ a) (x ++ b).
Proof. intros [I1 I2]. split; apply incl_app; try apply incl_appl, incl_refl; apply incl_appr; assumption. Qed.

Lemma gat_edit add x y x' y' : group_alike_top x y -> edited add x x' -> edited add y y' -> group_alike_top x' y'.
Proof.
  intros G (A1 & B1 & C1 & D1 & E1 & F1 & P1 & M1 & N1 & O1 & H1 & K1 & Q1) (A2 & B2 & C2 & D2 & E2 & F2 & P2 & M2 & N2 & O2 & H2 & K2 & Q2).
  pose proof (gat_gid _ _ G) as Eg.
  unfold group_alike_top, group_alike in *. rewrite M1. destruct (main x) as [[]|] eqn:Mx;
    try (destruct G as (Ga & Gb & Gc & Gd & Ge & Gf & Gg & Gh & Gi & Gj & Gk);
         rewrite A1, B1, C1, D1, E1, N1, O1, H1, Q1, P1, A2, B2, C2, D2, E2, M2, N2, O2, H2, Q2, P2, Eg;
         do 10 (split; [first [assumption|reflexivity]|]); rewrite !filter_app; apply same_set_app; assumption).
  destruct G as (Ga & Gb & Gc & Gd). rewrite A1, B1, C1, A2, B2, C2, M2. repeat split; congruence.
Qed.

Theorem alike_after (L : language) s1 s2 r1 r2 add i j t u ns ns' :
  wf L s1 -> wf L s2 -> alike L s1 s2 -> edits add s1 r1 -> edits add s2 r2 ->
  nth_error (tasks s1) i = Some t -> nth_error (tasks s2) j = Some u -> task_alike t u -> joined_by t = None ->
  tasks r1 = ns ++ without i (tasks s1) -> tasks r2 = ns' ++ without j (tasks s2) ->
  Forall2 task_alike ns ns' -> (forall w, In w ns -> joined_by w = None) ->
  awaiting r1 = awaiting s1 -> awaiting r2 = awaiting s2 -> aside r1 = aside s1 -> aside r2 = aside s2 ->
  verdicts r1 = verdicts s1 -> verdicts r2 = verdicts s2 -> conflicts r1 = conflicts s1 -> conflicts r2 = conflicts s2 ->
  faulted r1 = faulted s1 -> faulted r2 = faulted s2 -> mode_of r1 = mode_of s1 -> mode_of r2 = mode_of s2 ->
  same_set (filter (fun e => negb (failed_at s1 (fst e))) (choices r1)) (filter (fun e => negb (failed_at s2 (fst e))) (choices r2)) ->
  (forall h, In h (groups s1) -> failed_at s1 (gid h) = false -> forall y, made_around r1 (gid h) y = made_around r2 (gid h) y) ->
  alike L r1 r2.
Proof.
  intros W1 W2 A E1 E2 Ht Hu Tu Jt Ta Tb Fn Jn Aw1 Aw2 X1 X2 V1 V2 K1 K2 F1 F2 M1 M2 Ch Md.
  destruct A as (T1 & T2 & (l & P & G) & Vw & Aw & _ & X & Ve & C1 & C2 & F & M).
  assert (Ju : joined_by u = None) by (unfold joined_by in *; now rewrite <- (proj1 (proj2 Tu))).
  assert (Fr1 : forall g, failed_at r1 g = failed_at s1 g) by (intros; apply (failed_at_edit add s1 r1 E1)).
  assert (Fr2 : forall g, failed_at r2 g = failed_at s2 g) by (intros; apply (failed_at_edit add s2 r2 E2)).
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]]].
  - apply (tasks_held_after L s1 s2 r1 r2 i j t u ns ns' (wf_tasks_apart L s1 W1) Ht Hu Tu Ju T1 Ta Tb); [| |exact Fr1|].
    + intros w Hw. exact (fixpoint.lemmas.Equate.Forall2_partner _ _ _ w Fn Hw).
    + exact Jn.
    + intros; apply (same_class_edit add s2 r2 E2).
  - apply (tasks_held_after L s2 s1 r2 r1 j i u t ns' ns (wf_tasks_apart L s2 W2) Hu Ht (task_alike_sym _ _ Tu) Jt T2 Tb Ta);
      [| |exact Fr2|].
    + intros w Hw. destruct (fixpoint.lemmas.Equate.Forall2_partner _ _ _ w (Forall2_flip Fn) Hw) as (w' & Hw' & Aw').
      exists w'. split; [exact Hw'|exact (task_alike_sym _ _ Aw')].
    + intros w Hw. destruct (fixpoint.lemmas.Equate.Forall2_partner _ _ _ w (Forall2_flip Fn) Hw) as (w' & Hw' & Aw').
      unfold joined_by. rewrite <- (proj1 (proj2 Aw')). exact (Jn w' Hw').
    + intros; apply (same_class_edit add s1 r1 E1).
  - assert (Fe1 : Forall2 (edited add) (filter (fun h => negb (failed_above s1 (gid h))) (groups s1))
                                       (filter (fun h => negb (failed_above r1 (gid h))) (groups r1))).
    { apply Forall2_filter; [exact E1|]. intros x y Exy. now rewrite (failed_above_edit add s1 r1 E1), (proj1 Exy). }
    assert (Fe2 : Forall2 (edited add) (filter (fun h => negb (failed_above s2 (gid h))) (groups s2))
                                       (filter (fun h => negb (failed_above r2 (gid h))) (groups r2))).
    { apply Forall2_filter; [exact E2|]. intros x y Exy. now rewrite (failed_above_edit add s2 r2 E2), (proj1 Exy). }
    destruct (Permutation_Forall2 P Fe2) as (l' & P' & Fl). exists l'. split; [exact P'|].
    apply (Forall2_square _ _ _ _ _ _ _ _ G Fe1 Fl). intros x y x' y' Gxy Ex Ey. exact (gat_edit add x y x' y' Gxy Ex Ey).
  - intros h Hh Fh. destruct (fixpoint.lemmas.Equate.Forall2_partner _ _ _ h (Forall2_flip E1) Hh) as (h0 & Hh0 & Eh).
    rewrite (proj1 Eh) in Fh |- *. rewrite Fr1 in Fh.
    destruct (Vw h0 Hh0 Fh) as (Cv & Sv & Kv & Dv & Mv). split; [|split; [|split; [|split]]].
    + intros v w. rewrite (class_of_edit add s1 r1 E1), (class_of_edit add s2 r2 E2). apply Cv.
    + intros v src. rewrite (subject_sources_edit L add s1 r1 E1), (subject_sources_edit L add s2 r2 E2). apply Sv.
    + intros w x src. rewrite (kept_in_edit add s1 r1 E1), (kept_in_edit add s2 r2 E2). apply Kv.
    + intros x. rewrite (decision_of_edit L add s1 r1 E1), (decision_of_edit L add s2 r2 E2). apply Dv.
    + intros x. exact (Md h0 Hh0 Fh x).
  - rewrite Aw1, Aw2, (filter_ext' _ _ (awaiting s1) (fun e => f_equal negb (Fr1 _))),
      (filter_ext' _ _ (awaiting s2) (fun e => f_equal negb (Fr2 _))). exact Aw.
  - rewrite (filter_ext' _ _ (choices r1) (fun e => f_equal negb (Fr1 _))),
      (filter_ext' _ _ (choices r2) (fun e => f_equal negb (Fr2 _))). exact Ch.
  - apply (asides_alike_same s1 s2 r1 r2 X1 X2); [intros; apply Fr1|intros; apply Fr2| |exact X].
    intros e _. split; [apply (up_of_edit add s1 r1 E1)|apply (store_at_edit add s1 r1 E1)].
  - now rewrite V1, V2.
  - now rewrite K1, K2.
  - now rewrite K1, K2.
  - now rewrite F1, F2.
  - now rewrite M1, M2.
Qed.

(* ------------------------------------------------------------ the edits the steps make *)

Lemma edited_self add x : add (gid x) = [] -> edited add x x.
Proof. intros A. repeat split; try reflexivity. now rewrite A. Qed.

Lemma edits_same s : edits (fun _ => []) s s.
Proof. unfold edits. induction (groups s); constructor; [apply edited_self; reflexivity|assumption]. Qed.

Lemma Forall2_same_in {A} (R : A -> A -> Prop) l : (forall x, In x l -> R x x) -> Forall2 R l l.
Proof. induction l as [|a l IH]; intros H; constructor; [apply H; now left|apply IH; intros; apply H; now right]. Qed.

Lemma edits_edit_group add s g f : names_apart s ->
  (forall h, find_group s g = Some h -> edited add h (f h)) -> (forall x, In x (groups s) -> gid x <> g -> add (gid x) = []) ->
  edits add s (edit_group s g f).
Proof.
  intros D Hf Ha. unfold edit_group. destruct (find_group s g) as [h|] eqn:F.
  - destruct (find_group_some s g h F) as [Hh Eg]. specialize (Hf h eq_refl). unfold edits. cbn.
    apply fixpoint.lemmas.Equate.Forall2_map_r. intros x Hx.
    destruct (same_path (gid x) (gid (f h))) eqn:E.
    + apply same_path_eq in E. rewrite (proj1 Hf) in E. now rewrite (names_apart_one s x h D Hx Hh E).
    + apply edited_self, Ha; [exact Hx|]. intros Ex. rewrite (proj1 Hf), Eg, Ex, same_path_refl in E. discriminate.
  - unfold edits. apply Forall2_same_in. intros x Hx. apply edited_self, Ha; [exact Hx|]. intros Ex.
    pose proof (find_none _ _ F x Hx) as N. cbn beta in N. rewrite Ex, same_path_refl in N. discriminate.
Qed.

Lemma hole_eqb_refl x : hole_eqb x x = true.
Proof. induction x as [[b] [w|w]|x IH [h] i]; cbn; rewrite ?PeanoNat.Nat.eqb_refl, ?IH; reflexivity. Qed.

Lemma existsb_orb {A} (f g : A -> bool) l : existsb (fun z => f z || g z) l = existsb f l || existsb g l.
Proof. induction l as [|a l IH]; cbn; [reflexivity|]. rewrite IH. destruct (f a), (g a), (existsb f l), (existsb g l); reflexivity. Qed.

Lemma made_in_edits s g x : names_apart s -> edits (fun _ => []) s (made_in s g x).
Proof.
  intros D. apply edits_edit_group; [exact D| |reflexivity]. intros h _. destruct (existsb _ _); repeat split; reflexivity.
Qed.

Lemma posting_edits s g a : names_apart s ->
  edits (fun g' => if same_path g' g then [a] else []) s (posting s g a).
Proof.
  intros D. apply edits_edit_group; [exact D| |].
  - intros h F. destruct (find_group_some s g h F) as [_ <-]. repeat split; try reflexivity. cbn. now rewrite same_path_refl.
  - intros x _ N. destruct (same_path (gid x) g) eqn:E; [|reflexivity]. apply same_path_eq in E. contradiction.
Qed.

(* What a view has made after a hole is made in [g]: what it had, and the
   hole where [g] is on its chain. *)
Lemma made_around_made_in s g x h y : names_apart s -> find_group s g <> None ->
  made_around (made_in s g x) h y = made_around s h y || (hole_eqb y x && within s h g).
Proof.
  intros D F. destruct (find_group s g) as [hh|] eqn:Fg; [|contradiction].
  unfold made_around. rewrite (chain_edit _ s _ (made_in_edits s g x D) h).
  unfold within. rewrite <- existsb_orb_and.
  apply existsb_ext. intros z. unfold made_of, made_in.
  rewrite (fixpoint.lemmas.Equate.find_group_edit s g _ hh z Fg) by (intros k; destruct (existsb _ _); reflexivity).
  rewrite (fixpoint.lemmas.Reads.same_path_comm g z).
  destruct (same_path z g) eqn:Ez; [|now rewrite andb_false_r, orb_false_r].
  apply same_path_eq in Ez; subst z. rewrite Fg, andb_true_r.
  destruct (existsb (hole_eqb x) (made hh)) eqn:Ex; cbn [made with_made].
  - destruct (hole_eqb y x) eqn:Ey; [|now rewrite orb_false_r]. apply fixpoint.lemmas.Equate.hole_eqb_true in Ey; subst y.
    now rewrite Ex.
  - cbn. now rewrite orb_comm.
Qed.

(* Posting changes no group's holes made. *)
Lemma made_around_posting s g a h y : names_apart s -> made_around (posting s g a) h y = made_around s h y.
Proof.
  intros D. unfold made_around. rewrite (chain_edit _ s _ (posting_edits s g a D) h). apply existsb_ext. intros z.
  unfold made_of, posting, edit_group. destruct (find_group s g) as [hh|] eqn:Fg; [|reflexivity].
  fold (edit_group s g (fun h0 => with_posted h0 (a :: posted h0))).
  replace (set_group s (with_posted hh (a :: posted hh))) with (edit_group s g (fun h0 => with_posted h0 (a :: posted h0)))
    by (unfold edit_group; now rewrite Fg).
  rewrite (fixpoint.lemmas.Equate.find_group_edit s g _ hh z Fg) by reflexivity.
  destruct (same_path z g) eqn:Ez; [|reflexivity]. apply same_path_eq in Ez; subst z. now rewrite Fg.
Qed.

(* Whether an action is posted in [g] reads alike in two alike states. *)
Lemma posted_performed a l :
  existsb (act_eqb (Performed a)) l =
  existsb (act_eqb (Performed a)) (filter (fun x => match x with Performed _ => true | Equated _ _ => false end) l).
Proof. induction l as [|[] l IH]; cbn; [reflexivity| |exact IH]. now rewrite IH. Qed.

Lemma existsb_same_set {A} (f : A -> bool) l1 l2 : same_set l1 l2 -> existsb f l1 = existsb f l2.
Proof.
  intros [I1 I2]. destruct (existsb f l1) eqn:E1; symmetry; [exact (existsb_incl f _ _ I1 E1)|].
  destruct (existsb f l2) eqn:E2; [|reflexivity]. rewrite (existsb_incl f _ _ I2 E2) in E1. discriminate.
Qed.

Lemma posted_here_same (L : language) s1 s2 g a : wf L s1 -> wf L s2 -> alike L s1 s2 ->
  find_group s1 g <> None -> failed_at s1 g = false -> posted_here s1 g (Performed a) = posted_here s2 g (Performed a).
Proof.
  intros W1 W2 A F U. destruct (find_group s1 g) as [h1|] eqn:E1; [|contradiction].
  destruct (find_partner L s1 s2 W2 A g h1 E1 (proj2 (unfailed_on_chain L s1 g g W1 U (chain_has s1 g)))) as (h2 & E2 & G).
  assert (Nf : is_failed h1 = false).
  { unfold failed_at in U. pose proof (existsb_false_in' _ _ g U (chain_has s1 g)) as N. cbn beta in N. now rewrite E1 in N. }
  unfold posted_here, posted_of. rewrite E1, E2, (posted_performed a (posted h1)), (posted_performed a (posted h2)). apply existsb_same_set.
  unfold group_alike_top, is_failed in *. destruct (main h1) as [[]|]; try discriminate;
    exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 G)))))))))).
Qed.

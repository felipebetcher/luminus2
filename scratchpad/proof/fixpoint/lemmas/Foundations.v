(* What the tell's meeting (`equate`, `meet`, `meet_one`) and the end of a
   step (`step_ends`) read and change. Every read of both is of the groups:
   two states with the same groups read alike. `equate` adds equation tasks
   in front of the tasks and changes nothing else but the groups;
   `step_ends` changes the groups and, in the explanation, the conflicts. *)
From Stdlib Require Import List Bool.
From Proof Require Import Engine EngineStatements EngineLayer1 fixpoint.Information.
Import ListNotations.

Lemma existsb_ext {A} (f g : A -> bool) l : (forall x, f x = g x) -> existsb f l = existsb g l.
Proof. intros H; induction l as [|a l IH]; simpl; [reflexivity|]. now rewrite H, IH. Qed.

Lemma find_ext {A} (f g : A -> bool) l : (forall x, f x = g x) -> find f l = find g l.
Proof. intros H; induction l as [|a l IH]; simpl; [reflexivity|]. now rewrite H, IH. Qed.

Lemma filter_ext' {A} (f g : A -> bool) l : (forall x, f x = g x) -> filter f l = filter g l.
Proof. intros H; induction l as [|a l IH]; simpl; [reflexivity|]. now rewrite H, IH. Qed.

(* Two states that hold the same groups. Destructing both makes every
   non-recursive read of the groups convertible; the recursive ones
   (`climb`, `reaches`) take the state whole and need a lemma each. *)
Ltac same_groups :=
  match goal with
  | H : groups ?s1 = groups ?s2 |- _ => destruct s1, s2; cbn in H; subst
  end.

Section Reads.
Variable L : language.

Lemma climb_groups n s1 s2 g : groups s1 = groups s2 -> climb n s1 g = climb n s2 g.
Proof.
  intros H; revert g; induction n as [|n IH]; intros g; [reflexivity|].
  same_groups. cbn [climb]. rewrite IH; reflexivity.
Qed.

Lemma chain_groups s1 s2 g : groups s1 = groups s2 -> chain s1 g = chain s2 g.
Proof. intros H; unfold chain; rewrite H; now apply climb_groups. Qed.

Lemma within_groups s1 s2 g a : groups s1 = groups s2 -> within s1 g a = within s2 g a.
Proof. intros H; unfold within; now rewrite (chain_groups _ _ _ H). Qed.

Lemma strictly_groups s1 s2 g a : groups s1 = groups s2 -> strictly s1 g a = strictly s2 g a.
Proof. intros H; unfold strictly; now rewrite (within_groups _ _ _ _ H). Qed.

Lemma store_at_groups s1 s2 g : groups s1 = groups s2 -> store_at s1 g = store_at s2 g.
Proof. intros H; unfold store_at; rewrite (chain_groups _ _ _ H). same_groups; reflexivity. Qed.

Lemma class_of_groups s1 s2 g v : groups s1 = groups s2 -> class_of s1 g v = class_of s2 g v.
Proof. intros H; unfold class_of; now rewrite (store_at_groups _ _ _ H). Qed.

Lemma same_class_groups s1 s2 g a b : groups s1 = groups s2 -> same_class s1 g a b = same_class s2 g a b.
Proof. intros H; unfold same_class; now rewrite (class_of_groups _ _ _ _ H). Qed.

Lemma holds_more_groups s1 s2 h c v : groups s1 = groups s2 -> holds_more L s1 h c v = holds_more L s2 h c v.
Proof. intros H; unfold holds_more; now rewrite (class_of_groups _ _ _ _ H). Qed.

Lemma made_inside_groups s1 s2 g x : groups s1 = groups s2 -> made_inside L s1 g x = made_inside L s2 g x.
Proof.
  intros H; unfold made_inside; destruct x; rewrite H; apply existsb_ext; intros h;
    now rewrite (within_groups _ _ _ _ H).
Qed.

Lemma posted_around_groups s1 s2 g a : groups s1 = groups s2 -> posted_around s1 g a = posted_around s2 g a.
Proof. intros H; unfold posted_around; rewrite (chain_groups _ _ _ H). same_groups; reflexivity. Qed.

Lemma block_around_groups s1 s2 g : groups s1 = groups s2 -> block_around s1 g = block_around s2 g.
Proof. intros H; unfold block_around; rewrite (chain_groups _ _ _ H). same_groups; reflexivity. Qed.

Lemma two_makers_groups s1 s2 g x : groups s1 = groups s2 -> two_makers s1 g x = two_makers s2 g x.
Proof.
  intros H; unfold two_makers; rewrite (chain_groups _ _ _ H).
  assert (Hk : forall h, kept_makers_of s1 h = kept_makers_of s2 h) by (intros; same_groups; reflexivity).
  assert (Hm : forall h, made_of s1 h = made_of s2 h) by (intros; same_groups; reflexivity).
  rewrite (find_ext _ (fun h => existsb (hole_eqb x) (kept_makers_of s2 h))) by (intros; now rewrite Hk).
  destruct (find _ _); [|reflexivity].
  f_equal; apply existsb_ext; intros h; now rewrite (strictly_groups _ _ _ _ H), Hm.
Qed.

Lemma meeting_groups s1 s2 g by0 a b : groups s1 = groups s2 -> meeting L s1 g by0 a b = meeting L s2 g by0 a b.
Proof.
  intros H; unfold meeting; destruct (about by0); [reflexivity|].
  now rewrite (find_ext _ (two_makers s2 g)) by (intros; now apply two_makers_groups).
Qed.

Lemma grown_groups n s1 s2 g seen : groups s1 = groups s2 -> grown L n s1 g seen = grown L n s2 g seen.
Proof.
  intros H; revert seen; induction n as [|n IH]; intros seen; [reflexivity|].
  cbn [grown].
  replace (flat_map (fun u => class_of s1 g u ++ flat_map (parts_of L) (class_of s1 g u)) seen)
    with (flat_map (fun u => class_of s2 g u ++ flat_map (parts_of L) (class_of s2 g u)) seen)
    by (apply flat_map_ext; intros u; now rewrite (class_of_groups _ _ _ _ H)).
  destruct (filter _ _); [reflexivity|]. apply IH.
Qed.

Lemma reached_from_groups s1 s2 g vs : groups s1 = groups s2 -> reached_from L s1 g vs = reached_from L s2 g vs.
Proof.
  intros H; unfold reached_from, universe, store_values. rewrite H. now apply grown_groups.
Qed.

Lemma cycle_in_groups s1 s2 g : groups s1 = groups s2 -> cycle_in L s1 g = cycle_in L s2 g.
Proof.
  intros H; unfold cycle_in; rewrite (store_at_groups _ _ _ H).
  rewrite (find_ext _ (fun v => let cl := class_of s2 g v in
                                existsb (fun u => match shape_of L u with IsHole _ => true | _ => false end) cl &&
                                match shape_of L v with
                                | HeadOver _ ps => existsb (fun u => existsb (value_eqb u) cl) (reached_from L s2 g ps)
                                | _ => false end)).
  - destruct (find _ _); [|reflexivity]. now rewrite (class_of_groups _ _ _ _ H).
  - intros v. cbv zeta. rewrite (class_of_groups _ _ _ _ H). destruct (shape_of L v); try reflexivity.
    now rewrite (reached_from_groups _ _ _ _ H).
Qed.

Lemma failed_at_of_groups s1 s2 g : groups s1 = groups s2 -> failed_at s1 g = failed_at s2 g.
Proof.
  intros H; unfold failed_at; rewrite (chain_groups _ _ _ H).
  apply existsb_ext; intros x; unfold find_group; now rewrite H.
Qed.

Lemma refutation_groups s1 s2 g : groups s1 = groups s2 -> refutation L s1 g = refutation L s2 g.
Proof.
  intros H; unfold refutation; rewrite (failed_at_of_groups _ _ _ H), (cycle_in_groups _ _ _ H).
  replace (up_of s1 g) with (up_of s2 g) by (same_groups; reflexivity).
  now rewrite (cycle_in_groups _ _ (up_of s2 g) H).
Qed.

(* ------------------------------------------------------------ the meeting *)

(* What [r] keeps of [s]: everything but the groups, and the tasks, to
   which it adds [added] in front. *)
Definition adds_tasks (s r : state) (added : list task) : Prop :=
  tasks r = added ++ tasks s /\ awaiting r = awaiting s /\ choices r = choices s /\ aside r = aside s /\
  verdicts r = verdicts s /\ conflicts r = conflicts s /\ faulted r = faulted s /\ mode_of r = mode_of s.

(* [s1] and [s2], with the same groups, go to [r1] and [r2] with the same
   groups, each adding the same equation tasks. *)
Definition alike_meeting (s1 s2 r1 r2 : state) : Prop :=
  groups r1 = groups r2 /\
  exists added, (forall t, In t added -> joined_by t <> None) /\ adds_tasks s1 r1 added /\ adds_tasks s2 r2 added.

Lemma alike_meeting_refl s1 s2 : groups s1 = groups s2 -> alike_meeting s1 s2 s1 s2.
Proof. intros H; split; [exact H|]. exists []; split; [intros t []|]. split; repeat split; reflexivity. Qed.

Lemma alike_meeting_trans s1 s2 m1 m2 r1 r2 :
  alike_meeting s1 s2 m1 m2 -> alike_meeting m1 m2 r1 r2 -> alike_meeting s1 s2 r1 r2.
Proof.
  intros [_ [a [Ha [A1 A2]]]] [Hg [b [Hb [B1 B2]]]]; split; [exact Hg|].
  exists (b ++ a); split.
  - intros t Ht; apply in_app_or in Ht; destruct Ht; auto.
  - destruct A1 as (T1 & A1), A2 as (T2 & A2), B1 as (U1 & B1), B2 as (U2 & B2).
    split; split; [rewrite U1, T1, app_assoc; reflexivity| | rewrite U2, T2, app_assoc; reflexivity|];
      repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; congruence.
Qed.

(* An edit of one group keeps everything but the groups. *)
Lemma edit_group_alike s1 s2 g f : groups s1 = groups s2 ->
  alike_meeting s1 s2 (edit_group s1 g f) (edit_group s2 g f).
Proof.
  intros H; same_groups; unfold edit_group, find_group; cbn.
  destruct (find _ _); [|now apply alike_meeting_refl].
  split; [reflexivity|]. exists []; split; [intros t []|]. split; repeat split; reflexivity.
Qed.

Lemma equation_task_alike s1 s2 g by_ a b : groups s1 = groups s2 ->
  alike_meeting s1 s2 (equation_task L s1 g by_ a b) (equation_task L s2 g by_ a b).
Proof.
  intros H; unfold equation_task; destruct (oriented L a b) as [x y].
  rewrite (posted_around_groups _ _ _ _ H), (block_around_groups _ _ _ H).
  destruct (value_eqb x y || posted_around s2 g (Equated x y)); [now apply alike_meeting_refl|].
  eapply alike_meeting_trans; [apply edit_group_alike, H|].
  pose proof (edit_group_alike s1 s2 g (fun h => with_posted h (Equated x y :: posted h)) H) as [Hg _].
  split; [exact Hg|].
  exists [Task (equation L x y) [EquationOf x y (about by_) []] [] g (0 :: word_of_value y :: word_of_value x :: 3 :: g) (block_around s2 g) (Equating x y (about by_)) (told_from by_)].
  split; [intros t [<-|[]]; discriminate|].
  split; repeat split; reflexivity.
Qed.

Lemma fold_alike {A} (l : list A) (F1 F2 : state -> A -> state) s1 s2 a1 a2 :
  (forall x b1 b2, groups b1 = groups b2 -> alike_meeting b1 b2 (F1 b1 x) (F2 b2 x)) ->
  alike_meeting s1 s2 a1 a2 -> alike_meeting s1 s2 (fold_left F1 l a1) (fold_left F2 l a2).
Proof.
  intros HF; revert a1 a2; induction l as [|x l IH]; intros a1 a2 Ha; [exact Ha|].
  cbn; apply IH. eapply alike_meeting_trans; [exact Ha|]. apply HF, Ha.
Qed.

Lemma meeting_alike n :
  (forall s1 s2 g by0 kept br a b, groups s1 = groups s2 ->
     alike_meeting s1 s2 (equate L n s1 g by0 kept br a b) (equate L n s2 g by0 kept br a b)) /\
  (forall s1 s2 g by_ c1 c2, groups s1 = groups s2 ->
     alike_meeting s1 s2 (meet L n s1 g by_ c1 c2) (meet L n s2 g by_ c1 c2)) /\
  (forall s1 s2 g by_ a b, groups s1 = groups s2 ->
     alike_meeting s1 s2 (meet_one L n s1 g by_ a b) (meet_one L n s2 g by_ a b)).
Proof.
  induction n as [|m [IHe [IHm IHo]]]; (split; [|split]).
  - intros s1 s2 g by0 kept br a b H; cbn [equate].
    rewrite (meeting_groups _ _ _ _ _ _ H), (same_class_groups _ _ _ _ _ H).
    destruct (_ && _); [now apply alike_meeting_refl|]. now apply equation_task_alike.
  - intros s1 s2 g by_ c1 c2 H; cbn [meet].
    destruct (canonical L (values_in L c1)), (canonical L (values_in L c2));
      first [now apply equation_task_alike | now apply alike_meeting_refl].
  - intros; cbn [meet_one]; now apply equation_task_alike.
  - intros s1 s2 g by0 kept br a b H; cbn [equate].
    rewrite (meeting_groups _ _ _ _ _ _ H), (same_class_groups _ _ _ _ _ H).
    set (by_ := meeting L s2 g by0 a b).
    destruct (same_class s2 g a b && negb br) eqn:E; [now apply alike_meeting_refl|].
    set (e := Equality a b (told_from by_) br).
    pose proof (edit_group_alike s1 s2 g (fun h => with_equations h (e :: equations h)) H) as Hadd.
    fold (add_equation s1 g e) (add_equation s2 g e) in Hadd.
    pose proof (proj1 Hadd) as Hg1.
    rewrite Hg1. apply fold_alike.
    + intros h b1 b2 Hb.
      rewrite (strictly_groups (add_equation s1 g e) (add_equation s2 g e) _ _ Hg1),
              (same_class_groups _ _ _ _ _ H).
      repeat rewrite (holds_more_groups s1 s2 _ _ _ H). repeat rewrite (class_of_groups s1 s2 _ _ H).
      destruct (_ && _ && _); [|now apply alike_meeting_refl].
      replace (match kept with
               | Some c => find (fun x => is_opened x && made_inside L (add_equation s1 g e) c (OnHole x)
                                         && made_inside L (add_equation s1 g e) (gid h) (OnHole x)
                                         && negb (within (add_equation s1 g e) (gid h) c)) (holes_of L [a; b])
               | None => None end)
        with (match kept with
              | Some c => find (fun x => is_opened x && made_inside L (add_equation s2 g e) c (OnHole x)
                                        && made_inside L (add_equation s2 g e) (gid h) (OnHole x)
                                        && negb (within (add_equation s2 g e) (gid h) c)) (holes_of L [a; b])
              | None => None end).
      * now apply IHm.
      * destruct kept as [c|]; [|reflexivity]. symmetry; apply find_ext; intros x.
        now rewrite (made_inside_groups _ _ _ _ Hg1), (made_inside_groups _ _ _ _ Hg1), (within_groups _ _ _ _ Hg1).
    + destruct (same_class s2 g a b).
      * now apply alike_meeting_trans with (add_equation s1 g e) (add_equation s2 g e);
          [|apply alike_meeting_refl].
      * repeat rewrite (class_of_groups s1 s2 _ _ H).
        eapply alike_meeting_trans; [exact Hadd|]. now apply IHm.
  - intros s1 s2 g by_ c1 c2 H; cbn [meet].
    destruct (canonical L (values_in L c1)) as [x|], (canonical L (values_in L c2)) as [y|];
      [pose proof (IHo s1 s2 g by_ x y H) as Hs|pose proof (alike_meeting_refl _ _ H) as Hs ..];
      repeat match goal with |- context [match ?z with _ => _ end] => destruct z end;
      try exact Hs; (eapply alike_meeting_trans; [exact Hs|]; apply equation_task_alike, Hs).
  - intros s1 s2 g by_ a b H; cbn [meet_one].
    destruct (oriented L a b) as [x y].
    rewrite (posted_around_groups _ _ _ _ H).
    destruct (_ || _); [now apply alike_meeting_refl|].
    destruct (taken_apart L x y); [|now apply equation_task_alike].
    apply fold_alike; [intros p b1 b2 Hb; now apply IHe|]. now apply edit_group_alike.
Qed.

(* ------------------------------------------------------------ the end of a step *)

(* What [r] keeps of [s]: everything but the groups and the conflicts. *)
Definition keeps_but_groups (s r : state) : Prop :=
  tasks r = tasks s /\ awaiting r = awaiting s /\ choices r = choices s /\ aside r = aside s /\
  verdicts r = verdicts s /\ faulted r = faulted s /\ mode_of r = mode_of s.

Lemma met_conflict_reads_groups s1 s2 g c on :
  groups s1 = groups s2 -> conflicts s1 = conflicts s2 -> mode_of s1 = mode_of s2 ->
  groups (met_conflict s1 g c on) = groups (met_conflict s2 g c on) /\
  conflicts (met_conflict s1 g c on) = conflicts (met_conflict s2 g c on) /\
  keeps_but_groups s1 (met_conflict s1 g c on).
Proof.
  intros H Hc Hm. assert (Hi : in_trial s1 g = in_trial s2 g) by (unfold in_trial; rewrite (chain_groups _ _ _ H); same_groups; reflexivity).
  assert (Ha : attempt_of s1 g = attempt_of s2 g) by (unfold attempt_of; rewrite (chain_groups _ _ _ H); same_groups; reflexivity).
  assert (E : forall a b g f, groups a = groups b -> groups (edit_group a g f) = groups (edit_group b g f) /\ keeps_but_groups a (edit_group a g f) /\ conflicts (edit_group a g f) = conflicts a).
  { intros a b g0 f Hab. split; [now apply edit_group_alike|].
    unfold edit_group; destruct (find_group a g0); repeat split. }
  unfold met_conflict; rewrite Hi, Ha, Hm.
  destruct (mode_of s2) eqn:M2; [|destruct (in_trial s2 g); [|destruct on as [x|]]].
  1,2: destruct (E s1 s2 (attempt_of s2 g) with_failed H) as (G & K & C); split; [exact G|]; split; [|exact K];
       rewrite C, Hc; symmetry; apply (E s2 s1 _ _ (eq_sym H)).
  - destruct (E (with_conflicts s1 (c :: conflicts s1)) (with_conflicts s2 (c :: conflicts s2)) g
               (fun h => with_conflicting h (x :: conflicting h)) H) as (G & K & C).
    split; [exact G|]. split.
    + rewrite C. destruct (E (with_conflicts s2 (c :: conflicts s2)) (with_conflicts s1 (c :: conflicts s1)) g
               (fun h => with_conflicting h (x :: conflicting h)) (eq_sym H)) as (_ & _ & C2).
      rewrite C2; cbn; now rewrite Hc.
    + destruct K as (? & ? & ? & ? & ? & ? & ?); repeat split; assumption.
  - cbn; split; [exact H|]. split; [now rewrite Hc|]. repeat split.
Qed.

Lemma refuted_reads_groups n s1 s2 :
  groups s1 = groups s2 -> conflicts s1 = conflicts s2 -> mode_of s1 = mode_of s2 ->
  groups (refuted L n s1) = groups (refuted L n s2) /\ conflicts (refuted L n s1) = conflicts (refuted L n s2) /\
  keeps_but_groups s1 (refuted L n s1).
Proof.
  revert s1 s2; induction n as [|n IH]; intros s1 s2 H Hc Hm.
  - cbn; repeat split; first [assumption|reflexivity].
  - cbn [refuted].
    assert (F : filter (fun g => match refutation L s1 g with Some _ => true | None => false end) (map gid (groups s1))
              = filter (fun g => match refutation L s2 g with Some _ => true | None => false end) (map gid (groups s2)))
      by (rewrite H; apply filter_ext'; intros; now rewrite (refutation_groups _ _ _ H)).
    rewrite F.
    destruct (least earlier (filter _ (map gid (groups s2)))) as [g|]; [|repeat split; first [assumption|reflexivity]].
    rewrite (refutation_groups _ _ _ H).
    destruct (refutation L s2 g) as [[x v]|]; [|repeat split; first [assumption|reflexivity]].
    destruct (met_conflict_reads_groups s1 s2 g (Conflict (Cycle x v) [] []) (Some (OnHole x)) H Hc Hm) as (G & C & K).
    assert (Hm' : mode_of (met_conflict s1 g (Conflict (Cycle x v) [] []) (Some (OnHole x)))
                  = mode_of (met_conflict s2 g (Conflict (Cycle x v) [] []) (Some (OnHole x)))).
    { destruct (met_conflict_reads_groups s2 s1 g (Conflict (Cycle x v) [] []) (Some (OnHole x))) as (_ & _ & K2);
        try congruence.
      destruct K as (_ & _ & _ & _ & _ & _ & K), K2 as (_ & _ & _ & _ & _ & _ & K2); congruence. }
    destruct (IH _ _ G C Hm') as (G' & C' & K').
    split; [exact G'|split; [exact C'|]].
    destruct K as (? & ? & ? & ? & ? & ? & ?), K' as (? & ? & ? & ? & ? & ? & ?); repeat split; congruence.
Qed.

End Reads.

(* ------------------------------------------------------------ the end of a step keeps what is covered *)

(* `step_ends` only marks groups failed and, in the explanation, adds a
   conflict and a mark: every layer a read reads stays as it was, and a
   failed group stays failed. So what a state covers, the state after
   `step_ends` covers. It reads the layers by `find_group`, which reads the
   first group of a name, and the items of every group: where no two
   groups share a name, the group edited is the only one of its name. *)
Section Kept.
Variable L : language.

Lemma same_path_eq a b : same_path a b = true -> a = b.
Proof.
  revert b; induction a as [|x a IH]; intros [|y b]; cbn; try discriminate; [reflexivity|].
  intros H; apply andb_prop in H as [H1 H2]. apply PeanoNat.Nat.eqb_eq in H1. now rewrite H1, (IH b H2).
Qed.

Lemma same_path_refl a : same_path a a = true.
Proof. induction a as [|x a IH]; cbn; [reflexivity|]. now rewrite PeanoNat.Nat.eqb_refl, IH. Qed.

Lemma find_map {A} (p : A -> bool) (m : A -> A) l :
  (forall x, p (m x) = p x) -> find p (map m l) = option_map m (find p l).
Proof. intros H; induction l as [|x l IH]; cbn; [reflexivity|]. rewrite H; now destruct (p x). Qed.

(* Whether the group [g] names has failed. *)
Definition failed_here (s : state) g : bool := match find_group s g with Some h => is_failed h | None => false end.

(* [s'] reads every layer as [s] does, and holds every group failed that
   [s] holds failed. *)
Definition layers_kept (s s' : state) : Prop :=
  length (groups s') = length (groups s) /\ tasks s' = tasks s /\
  forall g, up_of s' g = up_of s g /\ layer_facts s' g = layer_facts s g /\ layer_equations s' g = layer_equations s g /\
            (failed_here s g = true -> failed_here s' g = true).

Lemma climb_kept n s s' g : (forall g, up_of s' g = up_of s g) -> climb n s' g = climb n s g.
Proof. intros H; revert g; induction n as [|n IH]; intros g; cbn; [reflexivity|]. now rewrite H, IH. Qed.

Lemma chain_kept s s' g : layers_kept s s' -> chain s' g = chain s g.
Proof. intros (Hn & _ & H); unfold chain; rewrite Hn; apply climb_kept; apply H. Qed.

Lemma store_at_kept s s' g : layers_kept s s' -> store_at s' g = store_at s g.
Proof.
  intros K; unfold store_at; rewrite (chain_kept _ _ _ K).
  destruct K as (_ & _ & H). induction (chain s g) as [|x l IH]; cbn; [reflexivity|]. now rewrite (proj1 (proj2 (proj2 (H x)))), IH.
Qed.

Lemma same_class_kept s s' g a b : layers_kept s s' -> same_class s' g a b = same_class s g a b.
Proof. intros K; unfold same_class, class_of; now rewrite (store_at_kept _ _ _ K). Qed.

Lemma decision_of_kept s s' g x : layers_kept s s' -> decision_of L s' g x = decision_of L s g x.
Proof. intros K; unfold decision_of; now rewrite (store_at_kept _ _ _ K). Qed.

Lemma held_kept s s' g f : layers_kept s s' -> held L s' g f = held L s g f.
Proof.
  intros K; unfold held; rewrite (chain_kept _ _ _ K).
  destruct K as (_ & _ & H). induction (chain s g) as [|x l IH]; cbn; [reflexivity|]. now rewrite (proj1 (proj2 (H x))), IH.
Qed.

Lemma failed_at_kept s s' g : layers_kept s s' -> failed_at s g = true -> failed_at s' g = true.
Proof.
  intros K; unfold failed_at; rewrite (chain_kept _ _ _ K).
  destruct K as (_ & _ & H). induction (chain s g) as [|x l IH]; cbn; [discriminate|].
  intros E; apply orb_true_iff in E as [E|E]; apply orb_true_iff; [left|right; now apply IH].
  exact (proj2 (proj2 (proj2 (H x))) E).
Qed.

(* What [s] covers, [s'] covers, where it reads the layers alike and holds
   each item of [s], or fails its group. *)
Lemma covered_kept s s' j : layers_kept s s' ->
  (forall i, In i (items_of s) -> In i (items_of s') \/ exists g, item_group i = Some g /\ failed_at s' g = true) ->
  covered L s j -> covered L s' j.
Proof.
  intros K Hi [[g [Hg Hf]]|H]; [left; exists g; split; [exact Hg|]; now apply (failed_at_kept s)|].
  assert (Hin : forall i, In i (items_of s) -> (exists g, item_group i = Some g /\ failed_at s' g = true) \/ In i (items_of s')).
  { intros i Hj; destruct (Hi i Hj) as [X|X]; [now right|now left]. }
  destruct j; cbn -[decision_of held same_class decided_side items_of] in H |- *; try (right; exact I); try (apply Hin; exact H).
  - right; unfold holds_task in *; pose proof K as (Kn & Kt & Kg).
    destruct (joined_by t) as [[a b]|]; [|now rewrite Kt].
    destruct H as [H|(t' & a' & b' & H1 & H2 & H3 & H4)]; [left; now rewrite (same_class_kept s s' _ _ _ K)|right].
    exists t', a', b'; rewrite Kt, !(same_class_kept s s' _ _ _ K); now repeat split.
  - right; now rewrite (held_kept _ _ _ _ K).
  - right; destruct (by_rule e); [destruct (decided_side L e) as [[x v]|]|].
    + rewrite (decision_of_kept _ _ _ _ K); exact H.
    + rewrite (same_class_kept _ _ _ _ _ K); exact H.
    + rewrite (same_class_kept _ _ _ _ _ K); exact H.
  - destruct a; [apply Hin; exact H|now right].
Qed.
Lemma find_group_some s g x : find_group s g = Some x -> In x (groups s) /\ gid x = g.
Proof.
  unfold find_group; intros E; destruct (find_some _ _ E) as [Hin Hp]. split; [exact Hin|]. now apply same_path_eq.
Qed.

Lemma names_apart_one s x y : names_apart s -> In x (groups s) -> In y (groups s) -> gid x = gid y -> x = y.
Proof.
  unfold names_apart; generalize (groups s) as l; intros l.
  induction l as [|z l IH]; intros D Hx Hy E; [destruct Hx|].
  cbn in D; apply andb_prop in D as [D1 D2]; apply negb_true_iff in D1.
  assert (N : forall w, In w l -> gid w <> gid z).
  { intros w Hw Hg. assert (T : existsb (same_path (gid z)) (map gid l) = true).
    { apply existsb_exists; exists (gid w); split; [now apply in_map|rewrite Hg; apply same_path_refl]. }
    congruence. }
  destruct Hx as [<-|Hx], Hy as [<-|Hy]; [reflexivity| |  |now apply IH].
  - exfalso; apply (N y Hy); congruence.
  - exfalso; apply (N x Hx); congruence.
Qed.

Lemma chain_has s g : In g (chain s g).
Proof. unfold chain; destruct (length (groups s)); cbn; [now left|]. destruct (same_path _ _); now left. Qed.

(* A group edited in place, its layers and its parent kept, failed if it
   was: what the state covers, the state after the edit covers. *)
Lemma edit_keeps_covered s a f j :
  names_apart s ->
  (forall h, gid (f h) = gid h /\ up (f h) = up h /\ facts (f h) = facts h /\ equations (f h) = equations h /\
             (is_failed h = true -> is_failed (f h) = true)) ->
  (forall h i, In i (group_items h) -> In i (group_items (f h)) \/ (is_failed (f h) = true /\ item_group i = Some (gid h))) ->
  covered L s j -> covered L (edit_group s a f) j.
Proof.
  intros D Hf Hi Hc. unfold edit_group. destruct (find_group s a) as [h|] eqn:Ea; [|trivial].
  destruct (find_group_some _ _ _ Ea) as [Hh Ga].
  destruct (Hf h) as (G & U & F & Q & Fl).
  set (m := fun x => if same_path (gid x) (gid (f h)) then f h else x).
  assert (Fm : forall g, find_group (set_group s (f h)) g = option_map m (find_group s g)).
  { intros g; unfold find_group, set_group; cbn. apply find_map; intros x; unfold m.
    destruct (same_path (gid x) (gid (f h))) eqn:E; [|reflexivity]. now rewrite (same_path_eq _ _ E). }
  assert (Same : forall g x, find_group s g = Some x -> same_path (gid x) (gid (f h)) = true -> x = h).
  { intros g x E S. destruct (find_group_some _ _ _ E) as [Hx _]. apply (names_apart_one s); auto.
    rewrite G in S; now apply same_path_eq. }
  apply (covered_kept s); [| |exact Hc].
  - split; [cbn; now rewrite length_map|split; [reflexivity|]].
    intros g; unfold up_of, layer_facts, layer_equations, failed_here; rewrite Fm.
    destruct (find_group s g) as [x|] eqn:E; cbn; [|repeat split; auto].
    unfold m; destruct (same_path (gid x) (gid (f h))) eqn:S; [|repeat split; auto].
    rewrite (Same _ _ E S). repeat split; auto.
  - intros i Hin. unfold items_of in Hin |- *. cbn [groups set_group with_groups].
    apply in_app_or in Hin as [Hin|Hin]; [|left; apply in_or_app; right; exact Hin].
    apply in_flat_map in Hin as [x [Hx Hix]].
    destruct (same_path (gid x) (gid (f h))) eqn:S.
    + assert (x = h) by (apply (names_apart_one s); auto; rewrite G in S; now apply same_path_eq). subst x.
      destruct (Hi h i Hix) as [Hj|[Hfl Hg]].
      * left; apply in_or_app; left; apply in_flat_map. exists (f h); split; [|exact Hj].
        apply in_map_iff; exists h; split; [unfold m; now rewrite G, same_path_refl|exact Hh].
      * right; exists (gid h); split; [exact Hg|].
        unfold failed_at. apply existsb_exists; exists (gid h); split; [|].
        -- apply chain_has.
        -- rewrite Fm, Ga, Ea; cbn; unfold m; rewrite G, same_path_refl; exact Hfl.
    + left; apply in_or_app; left; apply in_flat_map. exists x; split; [|exact Hix].
      apply in_map_iff; exists x; split; [unfold m; now rewrite S|exact Hx].
Qed.
Lemma names_apart_edit s a f : (forall h, gid (f h) = gid h) -> names_apart s -> names_apart (edit_group s a f).
Proof.
  intros G D; unfold edit_group; destruct (find_group s a) as [h|]; [|exact D].
  unfold names_apart, set_group in *; cbn. rewrite map_map.
  erewrite map_ext; [exact D|]. intros x; cbn.
  destruct (same_path (gid x) (gid (f h))) eqn:E; [|reflexivity]. symmetry; now apply same_path_eq.
Qed.

Lemma with_failed_items h i : In i (group_items h) ->
  In i (group_items (with_failed h)) \/ (is_failed (with_failed h) = true /\ item_group i = Some (gid h)).
Proof.
  unfold group_items; cbn [with_failed gid up kind_of_group opened_at facts equations made posted main ends frozen
                          heads_read conflicting kept_makers].
  intros [H|H]; [left; now left|].
  repeat rewrite in_app_iff in H.
  destruct H as [H|[H|[H|[H|[H|H]]]]];
    try (left; right; repeat rewrite in_app_iff; tauto).
  destruct (main h); cbn in H; [destruct H as [<-|[]]; right; now split|destruct H].
Qed.

Lemma with_conflicting_items h x i : In i (group_items h) ->
  In i (group_items (with_conflicting h (x :: conflicting h))) \/
  (is_failed (with_conflicting h (x :: conflicting h)) = true /\ item_group i = Some (gid h)).
Proof.
  intros H; left. unfold group_items in *; cbn [with_conflicting gid up kind_of_group opened_at facts equations made posted
                                               main ends frozen heads_read conflicting kept_makers] in *.
  destruct H as [H|H]; [now left|right].
  repeat rewrite in_app_iff in *.
  destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]; try tauto.
  do 7 right; left; now right.
Qed.

Lemma conflicts_keep_covered s c j : covered L s j -> covered L (with_conflicts s (c :: conflicts s)) j.
Proof.
  apply covered_kept; [repeat split; auto|].
  intros i H; left. unfold items_of in *; cbn [with_conflicts groups tasks awaiting choices verdicts aside conflicts] in *.
  repeat rewrite in_app_iff in *. destruct H as [H|[H|[H|[H|[H|[H|H]]]]]]; try tauto.
  do 6 right; now right.
Qed.

Lemma met_conflict_keeps_covered s g c on j : names_apart s ->
  names_apart (met_conflict s g c on) /\ (covered L s j -> covered L (met_conflict s g c on) j).
Proof.
  intros D.
  assert (Fl : forall a, names_apart (edit_group s a with_failed) /\ (covered L s j -> covered L (edit_group s a with_failed) j)).
  { intros a; split; [now apply names_apart_edit|]. apply edit_keeps_covered; [exact D| |apply with_failed_items].
    intros h; repeat split; auto. }
  unfold met_conflict; destruct (mode_of s); [apply Fl|]. destruct (in_trial s g); [apply Fl|].
  assert (D1 : names_apart (with_conflicts s (c :: conflicts s))) by exact D.
  destruct on as [x|]; [|split; [exact D1|apply conflicts_keep_covered]].
  split; [now apply names_apart_edit|]. intros H.
  apply edit_keeps_covered; [exact D1| |intros h i; apply with_conflicting_items|now apply conflicts_keep_covered].
  intros h; repeat split; auto.
Qed.

Lemma refuted_keeps_covered n s j : names_apart s -> covered L s j -> covered L (refuted L n s) j.
Proof.
  revert s; induction n as [|n IH]; intros s D H; cbn [refuted]; [exact H|].
  destruct (least earlier _) as [g|]; [|exact H].
  destruct (refutation L s g) as [[x v]|]; [|exact H].
  destruct (met_conflict_keeps_covered s g (Conflict (Cycle x v) [] []) (Some (OnHole x)) j D) as [D' K].
  apply IH; [exact D'|now apply K].
Qed.

(* `ends_grow` as it holds: the end of a step keeps what the state covers. *)
Theorem ends_keep_covered s j : names_apart s -> covered L s j -> covered L (step_ends L s) j.
Proof. apply refuted_keeps_covered. Qed.

(* ------------------------------------------------------------ what a change of tasks keeps *)

Lemma through_keeps fuel eqs seen v : In v seen -> In v (equal_through fuel eqs seen).
Proof.
  revert seen. induction fuel as [|n IH]; intros seen Hv; [exact Hv|].
  cbn [equal_through]. destruct (flat_map _ eqs); [exact Hv|].
  apply IH. apply in_or_app. now right.
Qed.

Lemma same_class_same s g a : same_class s g a a = true.
Proof.
  apply existsb_exists. exists a. split; [|apply value_eqb_refl].
  apply through_keeps. now left.
Qed.

Lemma held_with_tasks s ts g f : held L (with_tasks s ts) g f = held L s g f.
Proof. unfold held. now rewrite (chain_groups (with_tasks s ts) s g eq_refl). Qed.

Lemma decision_of_with_tasks s ts g x : decision_of L (with_tasks s ts) g x = decision_of L s g x.
Proof. unfold decision_of. now rewrite (store_at_groups (with_tasks s ts) s g eq_refl). Qed.

Lemma items_with_tasks s ts j : In j (items_of s) -> (forall u, j <> ITask u) -> In j (items_of (with_tasks s ts)).
Proof.
  unfold items_of, with_tasks; simpl. intros H Hnt.
  apply in_app_or in H as [H|H]; apply in_or_app; [now left|right].
  apply in_app_or in H as [H|H]; [apply in_map_iff in H as (u & <- & _); exfalso; now apply (Hnt u)|].
  apply in_or_app; now right.
Qed.

(* What is not a task, a state covers as the same state with other tasks. *)
Lemma covered_with_tasks s ts j : (forall u, j <> ITask u) -> covered L s j -> covered L (with_tasks s ts) j.
Proof.
  intros Hnt [[g [Hg Hf]]|H]; [left; exists g; split; [exact Hg|]; now rewrite (failed_at_of_groups (with_tasks s ts) s g eq_refl)|].
  right. destruct j; cbn -[held decision_of same_class decided_side items_of] in H |- *;
    try (exfalso; eapply Hnt; reflexivity); try exact I;
    try (apply items_with_tasks; [exact H|exact Hnt]).
  - destruct H as (w & Hw & Hj). exists w. now rewrite held_with_tasks.
  - destruct (by_rule e); [destruct (decided_side L e) as [[x v]|]|];
      first [rewrite decision_of_with_tasks; exact H | rewrite (same_class_groups (with_tasks s ts) s _ _ _ eq_refl); exact H].
  - destruct a; [apply items_with_tasks; [exact H|exact Hnt]|exact I].
Qed.

(* A task a state holds, it holds. *)
Lemma holds_task_in s u : In u (tasks s) -> holds_task s u.
Proof.
  intros Hu. unfold holds_task. destruct (joined_by u) as [[a b]|] eqn:J.
  - right. exists u, a, b. split; [exact Hu|]. split; [exact J|]. split; [reflexivity|]. now rewrite !same_class_same.
  - exists u. split; [exact Hu|]. repeat split; intros x Hx; exact Hx.
Qed.

End Kept.

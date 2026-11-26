(* What the tell's meeting (`equate`, `meet`, `meet_one`) and the end of a
   step (`step_ends`) read and change. Every read of both is of the groups:
   two states with the same groups read alike. `equate` adds equation tasks
   in front of the tasks and changes nothing else but the groups;
   `step_ends` changes the groups and, in the explanation, the conflicts. *)
From Stdlib Require Import List Bool Lia.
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

Lemma climb_length n s g : length (climb n s g) <= S n.
Proof.
  revert g; induction n as [|n IH]; intros g; cbn [climb]; [cbn; lia|].
  destruct (same_path (up_of s g) g); cbn; [lia|]. specialize (IH (up_of s g)). lia.
Qed.

(* Every group of the list is walked, and nothing else. *)
Lemma outside_in_iff s l h : In h (outside_in s l) <-> In h l.
Proof.
  unfold outside_in. rewrite in_flat_map. split.
  - intros (d & _ & Hh). now apply filter_In in Hh.
  - intros Hh. exists (length (chain s (gid h))). split.
    + apply in_seq. pose proof (climb_length (length (groups s)) s (gid h)). unfold chain. lia.
    + apply filter_In. split; [exact Hh|]. apply PeanoNat.Nat.eqb_refl.
Qed.

Lemma outside_in_groups s1 s2 l : groups s1 = groups s2 -> outside_in s1 l = outside_in s2 l.
Proof.
  intros H; unfold outside_in. rewrite H. apply flat_map_ext; intros d. apply filter_ext; intros h.
  now rewrite (chain_groups _ _ _ H).
Qed.

Lemma store_at_groups s1 s2 g : groups s1 = groups s2 -> store_at s1 g = store_at s2 g.
Proof. intros H; unfold store_at; rewrite (chain_groups _ _ _ H). same_groups; reflexivity. Qed.

Lemma class_of_groups s1 s2 g v : groups s1 = groups s2 -> class_of s1 g v = class_of s2 g v.
Proof. intros H; unfold class_of; now rewrite (store_at_groups _ _ _ H). Qed.

Lemma same_class_groups s1 s2 g a b : groups s1 = groups s2 -> same_class s1 g a b = same_class s2 g a b.
Proof. intros H; unfold same_class; now rewrite (class_of_groups _ _ _ _ H). Qed.

Lemma layer_equations_groups s1 s2 g : groups s1 = groups s2 -> layer_equations s1 g = layer_equations s2 g.
Proof. intros H; unfold layer_equations, find_group; now rewrite H. Qed.

Lemma holds_more_groups s1 s2 h c v : groups s1 = groups s2 -> holds_more L s1 h c v = holds_more L s2 h c v.
Proof. intros H; unfold holds_more; now rewrite (class_of_groups _ _ _ _ H). Qed.

Lemma made_inside_groups s1 s2 g x : groups s1 = groups s2 -> made_inside L s1 g x = made_inside L s2 g x.
Proof.
  intros H; unfold made_inside; destruct x; rewrite H; apply existsb_ext; intros h;
    now rewrite (within_groups _ _ _ _ H).
Qed.

Lemma posted_around_groups s1 s2 g a : groups s1 = groups s2 -> posted_around s1 g a = posted_around s2 g a.
Proof. intros H; unfold posted_around; rewrite (chain_groups _ _ _ H). same_groups; reflexivity. Qed.

Lemma posted_here_groups s1 s2 g a : groups s1 = groups s2 -> posted_here s1 g a = posted_here s2 g a.
Proof. intros H; unfold posted_here, posted_of; same_groups; reflexivity. Qed.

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
  rewrite (filter_ext' _ (fun v => let cl := class_of s2 g v in
                                existsb (fun u => match shape_of L u with IsHole _ => true | _ => false end) cl &&
                                match shape_of L v with
                                | HeadOver _ ps => existsb (fun u => existsb (value_eqb u) cl) (reached_from L s2 g ps)
                                | _ => false end)).
  - destruct (least_by _ _); [|reflexivity]. now rewrite (class_of_groups _ _ _ _ H).
  - intros v. cbv zeta. rewrite (class_of_groups _ _ _ _ H). destruct (shape_of L v); try reflexivity.
    now rewrite (reached_from_groups _ _ _ _ H).
Qed.

Lemma failed_at_of_groups s1 s2 g : groups s1 = groups s2 -> failed_at s1 g = failed_at s2 g.
Proof.
  intros H; unfold failed_at; rewrite (chain_groups _ _ _ H).
  apply existsb_ext; intros x; unfold find_group; now rewrite H.
Qed.

Lemma same_subject_groups s1 s2 g x y : groups s1 = groups s2 -> same_subject s1 g x y = same_subject s2 g x y.
Proof.
  intros H; unfold same_subject; destruct x, y; try reflexivity.
  now rewrite (same_class_groups _ _ _ _ _ H).
Qed.

Lemma entries_around_groups s1 s2 g : groups s1 = groups s2 -> entries_around s1 g = entries_around s2 g.
Proof.
  intros H; unfold entries_around; rewrite (chain_groups _ _ _ H).
  assert (Hf : forall h, find_group s1 h = find_group s2 h) by (intros h; unfold find_group; now rewrite H).
  apply flat_map_ext; intros h; now rewrite Hf.
Qed.
Lemma passed_on_groups s1 s2 g from r : groups s1 = groups s2 -> passed_on s1 g from r = passed_on s2 g from r.
Proof. intros H. unfold passed_on, after_conflicts. now rewrite (entries_around_groups _ _ g H). Qed.

(* What a run read that another conflict had met already, as [met_conflict]
   writes it. *)
Lemma what_follows_groups s1 s2 g c on : groups s1 = groups s2 ->
  flat_map (fun x => if match on with Some y => same_subject s1 g x y | None => false end then []
                     else flat_map (fun e => match snd e with
                                             | Some y => if same_subject s1 g x y then [AfterConflict (what_of (fst e))] else []
                                             | None => [] end) (entries_around s1 g)) (reads_named (from_of c))
  = flat_map (fun x => if match on with Some y => same_subject s2 g x y | None => false end then []
                       else flat_map (fun e => match snd e with
                                               | Some y => if same_subject s2 g x y then [AfterConflict (what_of (fst e))] else []
                                               | None => [] end) (entries_around s2 g)) (reads_named (from_of c)).
Proof.
  intros H; apply flat_map_ext; intros x. rewrite (entries_around_groups _ _ g H).
  match goal with |- context [flat_map ?f (entries_around s2 g)] =>
    assert (Hi : flat_map f (entries_around s2 g) = flat_map (fun e => match snd e with
              | Some y => if same_subject s2 g x y then [AfterConflict (what_of (fst e))] else [] | None => [] end) (entries_around s2 g))
      by (apply flat_map_ext; intros e; destruct (snd e) as [y|]; [rewrite (same_subject_groups _ _ g x y H)|]; reflexivity);
    rewrite Hi end.
  destruct on as [y|]; [rewrite (same_subject_groups _ _ g x y H)|]; reflexivity.
Qed.

Lemma marked_as_groups s1 s2 g k x : groups s1 = groups s2 -> marked_as s1 g k x = marked_as s2 g k x.
Proof.
  intros H; unfold marked_as, entries_around; rewrite (chain_groups _ _ _ H).
  assert (Hf : forall h, find_group s1 h = find_group s2 h) by (intros h; unfold find_group; now rewrite H).
  erewrite flat_map_ext by (intros h; now rewrite Hf). apply existsb_ext; intros e.
  destruct (snd e) as [y|]; [|reflexivity]. unfold same_subject; destruct x, y; try reflexivity.
  now rewrite (same_class_groups _ _ _ _ _ H).
Qed.

Lemma refutation_groups s1 s2 g : groups s1 = groups s2 -> refutation L s1 g = refutation L s2 g.
Proof.
  intros H; unfold refutation; rewrite (failed_at_of_groups _ _ _ H), (cycle_in_groups _ _ _ H).
  replace (up_of s1 g) with (up_of s2 g) by (same_groups; reflexivity).
  rewrite (cycle_in_groups _ _ (up_of s2 g) H).
  destruct (cycle_in L s2 g) as [[x v]|]; [|reflexivity]. destruct (cycle_in L s2 (up_of s2 g)); [reflexivity|].
  now rewrite (marked_as_groups _ _ _ _ _ H).
Qed.

(* What [r] keeps of [s]: everything but the groups and the conflicts. *)
Definition keeps_but_groups (s r : state) : Prop :=
  tasks r = tasks s /\ awaiting r = awaiting s /\ choices r = choices s /\ aside r = aside s /\
  verdicts r = verdicts s /\ faulted r = faulted s /\ mode_of r = mode_of s.

(* An edit of a group changes the groups alone, by the groups. *)
Lemma edit_group_reads_groups s1 s2 g f : groups s1 = groups s2 ->
  groups (edit_group s1 g f) = groups (edit_group s2 g f) /\
  conflicts (edit_group s1 g f) = conflicts s1 /\ keeps_but_groups s1 (edit_group s1 g f).
Proof.
  intros H. unfold edit_group, find_group, set_group, with_groups. rewrite H.
  destruct (find _ (groups s2)); cbn; [|rewrite H]; repeat split.
Qed.

(* A conflict met edits one group, chosen by the groups and the mode. *)
Lemma met_conflict_reads_groups s1 s2 g c on :
  groups s1 = groups s2 -> mode_of s1 = mode_of s2 ->
  groups (met_conflict s1 g c on) = groups (met_conflict s2 g c on) /\
  conflicts (met_conflict s1 g c on) = conflicts s1 /\ keeps_but_groups s1 (met_conflict s1 g c on).
Proof.
  intros H Hm.
  assert (A : attempt_of s1 g = attempt_of s2 g)
    by (unfold attempt_of, is_round, kind_at, find_group; rewrite (chain_groups _ _ _ H), H; reflexivity).
  assert (E : explained s1 g = explained s2 g) by (unfold explained, kind_at, find_group; rewrite A, Hm, H; reflexivity).
  unfold met_conflict; rewrite A, E.
  cbv zeta; rewrite (what_follows_groups _ _ g c on H), Hm.
  destruct (explained s2 g); apply edit_group_reads_groups, H.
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

Lemma alike_meeting_mode s1 s2 r1 r2 : alike_meeting s1 s2 r1 r2 -> mode_of r1 = mode_of s1 /\ mode_of r2 = mode_of s2.
Proof. intros [_ [a [_ [A1 A2]]]]; split; [apply A1|apply A2]. Qed.

(* A conflict met changes the groups alone, by the groups and the mode. *)
Lemma met_conflict_alike s1 s2 g c on : groups s1 = groups s2 -> mode_of s1 = mode_of s2 ->
  alike_meeting s1 s2 (met_conflict s1 g c on) (met_conflict s2 g c on).
Proof.
  intros H Hm.
  destruct (met_conflict_reads_groups s1 s2 g c on H Hm) as (G & C1 & T1 & W1 & Ch1 & A1 & V1 & F1 & M1).
  destruct (met_conflict_reads_groups s2 s1 g c on (eq_sym H) (eq_sym Hm)) as (_ & C2 & T2 & W2 & Ch2 & A2 & V2 & F2 & M2).
  split; [exact G|]. exists []; split; [intros t []|]. split; repeat split; cbn; congruence.
Qed.

Lemma equation_task_alike s1 s2 g by_ a b : groups s1 = groups s2 -> mode_of s1 = mode_of s2 ->
  alike_meeting s1 s2 (equation_task L s1 g by_ a b) (equation_task L s2 g by_ a b).
Proof.
  intros H Hm; unfold equation_task; destruct (oriented L a b) as [x y].
  rewrite (posted_here_groups _ _ _ _ H), (block_around_groups _ _ _ H).
  destruct (value_eqb x y || posted_here s2 g (Equated x y)); [now apply alike_meeting_refl|].
  eapply alike_meeting_trans; [apply edit_group_alike, H|].
  pose proof (edit_group_alike s1 s2 g (fun h => with_posted h (Equated x y :: posted h)) H) as Hp.
  destruct (unmatched L x y && _).
  { unfold kept_sources; rewrite Hm. unfold posting. apply met_conflict_alike; [apply Hp|].
    destruct (alike_meeting_mode _ _ _ _ Hp) as [M1 M2]. rewrite M1, M2; exact Hm. }
  destruct Hp as [Hg _].
  split; [exact Hg|].
  exists [Task (equation L x y) [EquationOf x y (about by_) []] [] g (0 :: word_of_value y :: word_of_value x :: 3 :: g) (block_around s2 g) (Equating x y (about by_)) []].
  split; [intros t [<-|[]]; discriminate|].
  split; repeat split; reflexivity.
Qed.

Lemma fold_alike {A} (l : list A) (F1 F2 : state -> A -> state) s1 s2 a1 a2 :
  (forall x b1 b2, groups b1 = groups b2 -> mode_of b1 = mode_of b2 -> alike_meeting b1 b2 (F1 b1 x) (F2 b2 x)) ->
  mode_of s1 = mode_of s2 -> alike_meeting s1 s2 a1 a2 -> alike_meeting s1 s2 (fold_left F1 l a1) (fold_left F2 l a2).
Proof.
  intros HF Hm; revert a1 a2; induction l as [|x l IH]; intros a1 a2 Ha; [exact Ha|].
  cbn; apply IH. eapply alike_meeting_trans; [exact Ha|].
  destruct (alike_meeting_mode _ _ _ _ Ha) as [M1 M2]. apply HF; [apply Ha|congruence].
Qed.

(* The meeting reads the groups and the mode: explaining, a tell the view
   holds already is added for where it comes from. *)
Lemma meeting_alike n :
  (forall s1 s2 g by0 kept br a b, groups s1 = groups s2 -> mode_of s1 = mode_of s2 ->
     alike_meeting s1 s2 (equate L n s1 g by0 kept br a b) (equate L n s2 g by0 kept br a b)) /\
  (forall s1 s2 g by_ c1 c2, groups s1 = groups s2 -> mode_of s1 = mode_of s2 ->
     alike_meeting s1 s2 (meet L n s1 g by_ c1 c2) (meet L n s2 g by_ c1 c2)) /\
  (forall s1 s2 g by_ a b, groups s1 = groups s2 -> mode_of s1 = mode_of s2 ->
     alike_meeting s1 s2 (meet_one L n s1 g by_ a b) (meet_one L n s2 g by_ a b)).
Proof.
  induction n as [|m [IHe [IHm IHo]]]; (split; [|split]).
  - intros s1 s2 g by0 kept br a b H Hm; cbn [equate].
    rewrite (meeting_groups _ _ _ _ _ _ H), (same_class_groups _ _ _ _ _ H), Hm, (layer_equations_groups _ _ _ H).
    destruct (_ && _); [|now apply equation_task_alike].
    destruct (existsb _ _); [destruct (mode_of s2); [now apply alike_meeting_refl|now apply edit_group_alike]|].
    (* a meeting cut short: the equation, after the equality added *)
    unfold add_equation. eapply alike_meeting_trans; [apply edit_group_alike, H|].
    apply equation_task_alike; [exact (proj1 (edit_group_alike s1 s2 g _ H))|].
    destruct (alike_meeting_mode _ _ _ _ (edit_group_alike s1 s2 g (fun h => with_equations h (Equality a b (told_from (meeting L s2 g by0 a b)) false :: equations h)) H)); congruence.
  - intros s1 s2 g by_ c1 c2 H Hm; cbn [meet].
    destruct (canonical L (values_in L c1)), (canonical L (values_in L c2));
      first [now apply equation_task_alike | now apply alike_meeting_refl].
  - intros s1 s2 g by_ a b H Hm; cbn [meet_one]; now apply equation_task_alike.
  - intros s1 s2 g by0 kept br a b H Hm; cbn [equate].
    rewrite (meeting_groups _ _ _ _ _ _ H), (same_class_groups _ _ _ _ _ H), Hm.
    set (by_ := meeting L s2 g by0 a b).
    rewrite (layer_equations_groups _ _ _ H).
    destruct (same_class s2 g a b && negb br) eqn:E.
    { destruct (existsb (value_eqb b) (class_in (layer_equations s2 g) a));
        [destruct (mode_of s2); [now apply alike_meeting_refl|now apply edit_group_alike]|].
      pose proof (edit_group_alike s1 s2 g (fun h => with_equations h (Equality a b (told_from by_) false :: equations h)) H) as Hadd.
      fold (add_equation s1 g (Equality a b (told_from by_) false)) (add_equation s2 g (Equality a b (told_from by_) false)) in Hadd.
      rewrite !(marked_as_groups _ _ _ _ _ H).
      destruct (_ || _); [exact Hadd|].
      eapply alike_meeting_trans; [exact Hadd|]. apply IHm; [apply Hadd|].
      destruct (alike_meeting_mode _ _ _ _ Hadd) as [M1 M2]; congruence. }
    set (e := Equality a b (told_from by_) br).
    pose proof (edit_group_alike s1 s2 g (fun h => with_equations h (e :: equations h)) H) as Hadd.
    fold (add_equation s1 g e) (add_equation s2 g e) in Hadd.
    pose proof (proj1 Hadd) as Hg1.
    rewrite (outside_in_groups (add_equation s1 g e) (add_equation s2 g e) _ Hg1).
    rewrite Hg1. apply fold_alike; [|exact Hm|].
    + intros h b1 b2 Hb Hbm.
      rewrite (strictly_groups (add_equation s1 g e) (add_equation s2 g e) _ _ Hg1),
              (same_class_groups _ _ _ _ _ H), !(marked_as_groups _ _ _ _ _ H).
      repeat rewrite (holds_more_groups s1 s2 _ _ _ H). repeat rewrite (class_of_groups s1 s2 _ _ H).
      destruct (_ && _ && _ && _); [|now apply alike_meeting_refl].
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
    + rewrite !(marked_as_groups _ _ _ _ _ H).
      destruct (same_class s2 g a b || _).
      * now apply alike_meeting_trans with (add_equation s1 g e) (add_equation s2 g e);
          [|apply alike_meeting_refl].
      * repeat rewrite (class_of_groups s1 s2 _ _ H).
        eapply alike_meeting_trans; [exact Hadd|]. apply IHm; [apply Hadd|].
        destruct (alike_meeting_mode _ _ _ _ Hadd) as [M1 M2]; congruence.
  - intros s1 s2 g by_ c1 c2 H Hm; cbn [meet].
    destruct (canonical L (values_in L c1)) as [x|], (canonical L (values_in L c2)) as [y|];
      [pose proof (IHo s1 s2 g by_ x y H Hm) as Hs|pose proof (alike_meeting_refl _ _ H) as Hs ..];
      repeat match goal with |- context [match ?z with _ => _ end] => destruct z end;
      try exact Hs; (eapply alike_meeting_trans; [exact Hs|]; apply equation_task_alike; [apply Hs|];
                     destruct (alike_meeting_mode _ _ _ _ Hs); congruence).
  - intros s1 s2 g by_ a b H Hm; cbn [meet_one].
    destruct (oriented L a b) as [x y].
    rewrite (posted_here_groups _ _ _ _ H), (block_around_groups _ _ _ H).
    destruct (_ || _); [now apply alike_meeting_refl|].
    destruct (taken_apart L x y); [|now apply equation_task_alike].
    match goal with |- alike_meeting _ _ (if _ then _ else ?r1) (if _ then _ else ?r2) =>
      assert (F : alike_meeting s1 s2 r1 r2) by
        (apply fold_alike; [intros p b1 b2 Hb Hbm; now apply IHe|exact Hm|]; now apply edit_group_alike) end.
    destruct (heads_apart L x y); [|exact F].
    eapply alike_meeting_trans; [exact F|].
    destruct F as [Hg _]. split; [exact Hg|].
    exists [Task (equation L x y) [EquationOf x y (about by_) []] [] g (0 :: word_of_value y :: word_of_value x :: 3 :: g) (block_around s2 g) (Equating x y (about by_)) []].
    split; [intros t [<-|[]]; discriminate|].
    split; repeat split; reflexivity.
Qed.

(* The meeting at the depth `equated` gives it, which reads the groups. *)
Lemma equated_alike s1 s2 g by0 kept br a b : groups s1 = groups s2 -> mode_of s1 = mode_of s2 ->
  alike_meeting s1 s2 (equated L s1 g by0 kept br a b) (equated L s2 g by0 kept br a b).
Proof.
  intros H Hm. unfold equated.
  replace (meeting_depth L s1 a b) with (meeting_depth L s2 a b) by (unfold meeting_depth, universe, store_values; now rewrite H).
  now apply (proj1 (meeting_alike _)).
Qed.

(* ------------------------------------------------------------ the end of a step *)

(* The end of a step edits groups alone, each chosen by the groups and the
   mode. *)
Lemma refuted_reads_groups n s1 s2 :
  groups s1 = groups s2 -> conflicts s1 = conflicts s2 -> mode_of s1 = mode_of s2 ->
  groups (refuted L n s1) = groups (refuted L n s2) /\ conflicts (refuted L n s1) = conflicts (refuted L n s2) /\
  keeps_but_groups s1 (refuted L n s1).
Proof.
  revert s1 s2; induction n as [|n IH]; intros s1 s2 H Hc Hm.
  - cbn; repeat split; assumption.
  - cbn [refuted].
    assert (F : filter (fun g => match refutation L s1 g with Some _ => true | None => false end) (map gid (groups s1))
              = filter (fun g => match refutation L s2 g with Some _ => true | None => false end) (map gid (groups s2)))
      by (rewrite H; apply filter_ext'; intros; now rewrite (refutation_groups _ _ _ H)).
    rewrite F.
    destruct (least (earlier L) (filter _ (map gid (groups s2)))) as [g|]; [|repeat split; assumption].
    rewrite (refutation_groups _ _ _ H).
    destruct (refutation L s2 g) as [[x v]|]; [|repeat split; assumption].
    unfold kept_sources; rewrite Hm.
    set (c := Conflict Cycle _).
    destruct (met_conflict_reads_groups s1 s2 g c (Some (OfValue (of_hole L x))) H Hm) as (G & C & K).
    destruct (met_conflict_reads_groups s2 s1 g c (Some (OfValue (of_hole L x))) (eq_sym H) (eq_sym Hm)) as (_ & C2 & K2).
    destruct (IH _ _ G ltac:(congruence) ltac:(destruct K as (? & ? & ? & ? & ? & ? & ?), K2 as (? & ? & ? & ? & ? & ? & ?); congruence))
      as (G' & C' & K').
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

Lemma same_member_kept s s' g a b : layers_kept s s' -> same_member L s' g a b = same_member L s g a b.
Proof. intros K; unfold same_member; now rewrite (same_class_kept s s' _ _ _ K). Qed.

Lemma decision_of_kept s s' g x : layers_kept s s' -> decision_of L s' g x = decision_of L s g x.
Proof.
  intros K; unfold decision_of; rewrite (chain_kept _ _ _ K).
  assert (Hl : forall h, layer_equations s' h = layer_equations s h) by (intros h; exact (proj1 (proj2 (proj2 (proj2 (proj2 K) h))))).
  cbv zeta. erewrite find_ext by (intros h; rewrite Hl; reflexivity).
  destruct (find _ _) as [h|]; [|reflexivity]. now rewrite Hl.
Qed.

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
                          met_here kept_makers].
  intros [H|H]; [left; now left|].
  repeat rewrite in_app_iff in H.
  destruct H as [H|[H|[H|[H|[H|H]]]]];
    try (left; right; repeat rewrite in_app_iff; tauto).
  destruct (main h); cbn in H; [destruct H as [<-|[]]; right; now split|destruct H].
Qed.

Lemma with_met_here_items h x i : In i (group_items h) ->
  In i (group_items (with_met_here h (x :: met_here h))) \/
  (is_failed (with_met_here h (x :: met_here h)) = true /\ item_group i = Some (gid h)).
Proof.
  intros H; left. unfold group_items in *; cbn [with_met_here gid up kind_of_group opened_at facts equations made posted
                                               main ends frozen met_here kept_makers] in *.
  destruct H as [H|H]; [now left|right].
  repeat rewrite in_app_iff in *.
  destruct H as [H|[H|[H|[H|[H|[H|[H|H]]]]]]]; try tauto.
  do 6 right; left; now right.
Qed.

Lemma with_trials_given_up_items h x i : In i (group_items h) ->
  In i (group_items (with_trials_given_up h (x :: trials_given_up h))).
Proof.
  unfold group_items; cbn [with_trials_given_up gid up kind_of_group opened_at facts equations made posted
                           main ends frozen met_here kept_makers trials_given_up for_hole].
  intros [H|H]; [now left|right].
  repeat rewrite in_app_iff in *.
  destruct H as [H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]; try tauto.
  do 8 right; left; now right.
Qed.

(* An attempt failed by a conflict keeps its layer, and its items. *)
Lemma failed_by_keeps m c h :
  gid (failed_by m c h) = gid h /\ up (failed_by m c h) = up h /\ facts (failed_by m c h) = facts h /\
  equations (failed_by m c h) = equations h /\ made (failed_by m c h) = made h /\
  posted (failed_by m c h) = posted h /\ is_failed (failed_by m c h) = true.
Proof. unfold failed_by. destruct m; [|destruct (for_hole h)]; repeat split. Qed.

Lemma failed_by_met_here m c h : met_here (failed_by m c h) = met_here h.
Proof. unfold failed_by. destruct m; [|destruct (for_hole h)]; reflexivity. Qed.

Lemma failed_by_items m c h i : In i (group_items h) ->
  In i (group_items (failed_by m c h)) \/ (is_failed (failed_by m c h) = true /\ item_group i = Some (gid h)).
Proof.
  intros H. unfold failed_by. destruct m; [|destruct (for_hole h) as [x|]]; try now apply with_failed_items.
  exact (with_failed_items _ i (with_trials_given_up_items h (x, c) i H)).
Qed.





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

Lemma same_member_same s g a : same_member L s g a a = true.
Proof.
  unfold same_member. destruct (is_value L a); cbn; [apply same_class_same|apply value_eqb_refl].
Qed.

Lemma held_with_tasks s ts g f : held L (with_tasks s ts) g f = held L s g f.
Proof. unfold held. now rewrite (chain_groups (with_tasks s ts) s g eq_refl). Qed.

Lemma decision_of_with_tasks s ts g x : decision_of L (with_tasks s ts) g x = decision_of L s g x.
Proof. unfold decision_of. rewrite (chain_groups (with_tasks s ts) s g eq_refl). reflexivity. Qed.

Lemma items_with_tasks s ts j : In j (items_of s) -> (forall u, j <> ITask u) -> In j (items_of (with_tasks s ts)).
Proof.
  unfold items_of, with_tasks; simpl. intros H Hnt.
  apply in_app_or in H as [H|H]; apply in_or_app; [now left|right].
  apply in_app_or in H as [H|H]; [apply in_map_iff in H as (u & <- & _); exfalso; now apply (Hnt u)|].
  apply in_or_app; now right.
Qed.



(* What is not a task, a state covers as the same state with other tasks. *)
Lemma made_around_with_tasks s ts g x : made_around (with_tasks s ts) g x = made_around s g x.
Proof. unfold made_around. now rewrite (chain_groups (with_tasks s ts) s g eq_refl). Qed.

Lemma covered_with_tasks s ts j : (forall u, j <> ITask u) -> covered L s j -> covered L (with_tasks s ts) j.
Proof.
  intros Hnt [[g [Hg Hf]]|H]; [left; exists g; split; [exact Hg|]; now rewrite (failed_at_of_groups (with_tasks s ts) s g eq_refl)|].
  right. destruct j; cbn -[held decision_of same_class decided_side items_of made_around posted_here] in H |- *;
    try (exfalso; eapply Hnt; reflexivity); try exact I;
    try (apply items_with_tasks; [exact H|exact Hnt]).
  - destruct H as (w & Hw & Hj). exists w. now rewrite held_with_tasks.
  - destruct (by_rule e); [destruct (decided_side L e) as [[x v]|]|];
      first [rewrite decision_of_with_tasks; exact H | rewrite (same_class_groups (with_tasks s ts) s _ _ _ eq_refl); exact H].
  - now rewrite made_around_with_tasks.
  - destruct a; [now rewrite (posted_here_groups (with_tasks s ts) s _ _ eq_refl)|exact I].
Qed.

(* A task a state holds, it holds. *)
Lemma holds_task_in s u : In u (tasks s) -> holds_task L s u.
Proof.
  intros Hu. unfold holds_task, holds_task_here. destruct (joined_by u) as [[a b]|] eqn:J.
  - right. exists u, a, b. split; [exact Hu|]. split; [exact J|]. split; [reflexivity|]. now rewrite !same_member_same.
  - exists u. split; [exact Hu|]. repeat split; intros x Hx; exact Hx.
Qed.

End Kept.

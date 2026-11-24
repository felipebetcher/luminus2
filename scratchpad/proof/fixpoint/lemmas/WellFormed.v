(* What keeps a state well formed (`wf`, fixpoint/Information.v): the
   information of a well-formed state is well formed (`wf_items`), and the
   start is (`wf_start`). `well_formed` reads a state's groups, tasks,
   waiters and choices and nothing else (`well_formed_parts`), so a step
   that leaves those four as they were leaves it as it was. *)
From Stdlib Require Import List Bool PeanoNat Lia.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.lemmas.Foundations.
Import ListNotations.

Section WellFormed.
Variable L : language.

(* ------------------------------------------------------------ paths *)

Lemma same_path_refl a : same_path a a = true.
Proof. induction a as [|x a IH]; simpl; [reflexivity|]. now rewrite Nat.eqb_refl. Qed.

Lemma same_path_eq a b : same_path a b = true -> a = b.
Proof.
  revert b; induction a as [|x a IH]; intros [|y b]; simpl; try discriminate; [reflexivity|].
  intros H; apply andb_prop in H as [Hx Hab]. apply Nat.eqb_eq in Hx. now rewrite Hx, (IH b Hab).
Qed.

Lemma forallb_ext {A} (f g : A -> bool) l : (forall x, f x = g x) -> forallb f l = forallb g l.
Proof. intros H; induction l as [|x l IH]; simpl; [reflexivity|]. now rewrite H, IH. Qed.

(* ------------------------------------------------------------ what well_formed reads *)

Lemma well_formed_parts s1 s2 :
  groups s1 = groups s2 -> tasks s1 = tasks s2 -> awaiting s1 = awaiting s2 -> choices s1 = choices s2 ->
  well_formed L s1 = well_formed L s2.
Proof.
  intros Hg Ht Ha Hc. unfold well_formed.
  unfold groups_apart, ends_after_main, opened_fresh, root_without_cycle, refuted_failed, parents_held,
    chains_reach_root, tasks_in_groups, tasks_apart, waiters_apart, choices_apart.
  rewrite (cycle_in_groups L s1 s2 [] Hg), Hg, Ht, Ha, Hc.
  replace (forallb (fun h => same_path (last (chain s1 (gid h)) [0]) []) (groups s2))
    with (forallb (fun h => same_path (last (chain s2 (gid h)) [0]) []) (groups s2))
    by (apply forallb_ext; intros h; now rewrite (chain_groups s1 s2 _ Hg)).
  replace (forallb (fun h => match refutation L s1 (gid h) with None => true | Some _ => false end) (groups s2))
    with (forallb (fun h => match refutation L s2 (gid h) with None => true | Some _ => false end) (groups s2))
    by (apply forallb_ext; intros h; now rewrite (refutation_groups L s1 s2 _ Hg)).
  reflexivity.
Qed.

Lemma wf_parts s1 s2 :
  groups s1 = groups s2 -> tasks s1 = tasks s2 -> awaiting s1 = awaiting s2 -> choices s1 = choices s2 ->
  wf L s1 -> wf L s2.
Proof. intros Hg Ht Ha Hc. unfold wf. now rewrite (well_formed_parts s1 s2 Hg Ht Ha Hc). Qed.

(* ------------------------------------------------------------ the information of a state *)

Lemma flat_map_map' {A B C} (f : B -> list C) (g : A -> B) l : flat_map f (map g l) = flat_map (fun x => f (g x)) l.
Proof. induction l as [|x l IH]; simpl; [reflexivity|]. now rewrite IH. Qed.
Lemma flat_map_nil {A B} (f : A -> list B) l : (forall x, f x = []) -> flat_map f l = [].
Proof. intros H; induction l as [|x l IH]; simpl; [reflexivity|]. now rewrite H, IH. Qed.
Lemma flat_map_self {A} (f : A -> list A) l : (forall x, f x = [x]) -> flat_map f l = l.
Proof. intros H; induction l as [|x l IH]; simpl; [reflexivity|]. now rewrite H, IH. Qed.

(* The group an item is a part of, for the parts of a group. *)
Definition part_of (i : item) : option (list nat) :=
  match i with
  | IGroup g _ _ _ | IFact g _ _ | IEquality g _ | IMade g _ | IPosted g _ | IMain g _ _
  | IFrozen g _ _ | IHeadRead g _ | IConflicting g _ | IMark g _ => Some g
  | _ => None
  end.

Lemma part_of_group_items h i : In i (group_items h) -> part_of i = Some (gid h).
Proof.
  unfold group_items. intros [<-|Hi]; [reflexivity|].
  repeat (apply in_app_or in Hi as [Hi|Hi]);
    try (apply in_map_iff in Hi as (? & <- & _); reflexivity).
  destruct (main h); [destruct Hi as [<-|[]]; reflexivity|destruct Hi].
Qed.

Lemma flat_map_nil_in {A B} (f : A -> list B) l : (forall x, In x l -> f x = []) -> flat_map f l = [].
Proof.
  intros H; induction l as [|x l IH]; simpl; [reflexivity|].
  rewrite (H x (or_introl eq_refl)), IH; [reflexivity|]. intros y Hy; apply H; now right.
Qed.

(* Among groups with names of their own, what reads only the parts of one
   group reads that group's. *)
Lemma flat_map_one_group {A} (F : group -> list A) l h :
  distinct_paths (map gid l) = true -> In h l ->
  (forall h', In h' l -> same_path (gid h) (gid h') = false -> F h' = []) -> flat_map F l = F h.
Proof.
  induction l as [|x l IH]; intros Hd Hin HF; [destruct Hin|].
  simpl in Hd. apply andb_prop in Hd as [Hx Hd]. apply negb_true_iff in Hx.
  assert (Hout : forall y, In y l -> same_path (gid x) (gid y) = false).
  { intros y Hy. destruct (same_path (gid x) (gid y)) eqn:E; [|reflexivity].
    rewrite <- Hx. symmetry. apply existsb_exists. exists (gid y). split; [now apply in_map|exact E]. }
  simpl. destruct Hin as [<-|Hin].
  - rewrite (flat_map_nil_in F l), app_nil_r; [reflexivity|].
    intros y Hy. apply HF; [now right|now apply Hout].
  - rewrite (HF x (or_introl eq_refl)).
    + apply IH; [exact Hd|exact Hin|]. intros h' Hh' E. apply HF; [now right|exact E].
    + destruct (same_path (gid h) (gid x)) eqn:E; [|reflexivity].
      apply same_path_eq in E. pose proof (Hout h Hin) as Hh. rewrite E, same_path_refl in Hh. discriminate.
Qed.

Lemma flat_map_flat_map {A B C} (f : B -> list C) (g : A -> list B) l :
  flat_map f (flat_map g l) = flat_map (fun x => flat_map f (g x)) l.
Proof. induction l as [|x l IH]; simpl; [reflexivity|]. now rewrite flat_map_app, IH. Qed.

Lemma items_split {A} (f : item -> list A) s :
  flat_map f (items_of s) =
  flat_map (fun h => flat_map f (group_items h)) (groups s) ++
  flat_map f (map ITask (tasks s) ++ map IWaiter (awaiting s) ++ map IChoice (choices s) ++
              map (fun e => IVerdict (fst e) (snd e)) (verdicts s) ++ map IAside (aside s) ++ map IConflict (conflicts s)).
Proof. unfold items_of. now rewrite flat_map_app, flat_map_flat_map. Qed.

(* What reads the parts of one group, over the items of a state whose
   groups have names of their own, reads that group's items alone. *)
Lemma items_of_one_group {A} (f : item -> list A) s h :
  names_apart s -> In h (groups s) ->
  (forall i, part_of i = None -> f i = []) ->
  (forall i g', part_of i = Some g' -> same_path (gid h) g' = false -> f i = []) ->
  flat_map f (items_of s) = flat_map f (group_items h).
Proof.
  intros Hn Hin Hnone Hsome. rewrite items_split.
  rewrite (flat_map_nil_in f (map ITask _ ++ _)), app_nil_r.
  - apply (flat_map_one_group (fun h' => flat_map f (group_items h')) (groups s) h Hn Hin).
    intros h' _ E. apply flat_map_nil_in. intros i Hi. apply (Hsome i (gid h')); [|exact E].
    now apply part_of_group_items.
  - intros i Hi. apply Hnone.
    repeat (apply in_app_or in Hi as [Hi|Hi]); apply in_map_iff in Hi as (? & <- & _); reflexivity.
Qed.

(* What reads no part of a group, over the items of a state, reads the
   rest of them alone. *)
Lemma items_of_no_group {A} (f : item -> list A) s :
  (forall i, part_of i <> None -> f i = []) ->
  flat_map f (items_of s) =
  flat_map f (map ITask (tasks s) ++ map IWaiter (awaiting s) ++ map IChoice (choices s) ++
              map (fun e => IVerdict (fst e) (snd e)) (verdicts s) ++ map IAside (aside s) ++ map IConflict (conflicts s)).
Proof.
  intros H. rewrite items_split, (flat_map_nil_in (fun h => flat_map f (group_items h))); [reflexivity|].
  intros h _. apply flat_map_nil_in. intros i Hi. apply H. now rewrite (part_of_group_items h i Hi).
Qed.

Ltac parts_side :=
  first [ intros i Hi; destruct i; simpl in Hi; try discriminate; reflexivity
        | intros i g' Hi E; destruct i; simpl in Hi; try discriminate; try reflexivity;
          injection Hi as <-; simpl; now rewrite E ].

(* A group, rebuilt from the items of a well-formed state, is the group. *)
Lemma group_from_items s h :
  names_apart s -> ends_after_main s = true -> In h (groups s) ->
  group_from (items_of s) (gid h) (up h) (kind_of_group h) (opened_at h) = h.
Proof.
  intros Hn He Hin. unfold group_from. cbv zeta.
  repeat (rewrite (items_of_one_group _ s h Hn Hin) by parts_side).
  unfold group_items. cbn [flat_map].
  rewrite !flat_map_app, !flat_map_map'.
  unfold ends_after_main in He. rewrite forallb_forall in He. specialize (He h Hin).
  destruct h as [g u k a fs es ms ps mn ens fr hr cf km]. cbn - [same_path] in *.
  destruct mn as [o|]; cbn - [same_path]; rewrite ?same_path_refl;
    repeat match goal with |- context [flat_map ?f ?l] =>
      first [ rewrite (flat_map_nil f l) by (intros; reflexivity)
            | rewrite (flat_map_self f l) by (intros [? ?]; reflexivity)
            | rewrite (flat_map_self f l) by (intros; reflexivity) ] end;
    rewrite ?app_nil_r; cbn.
  - reflexivity.
  - destruct ens; [reflexivity|discriminate].
Qed.

Lemma flat_map_ext_in {A B} (f g : A -> list B) l : (forall x, In x l -> f x = g x) -> flat_map f l = flat_map g l.
Proof.
  intros H; induction l as [|x l IH]; simpl; [reflexivity|].
  rewrite (H x (or_introl eq_refl)), IH; [reflexivity|]. intros y Hy; apply H; now right.
Qed.

Ltac segments :=
  repeat match goal with |- context [flat_map ?f ?l] =>
    first [ rewrite (flat_map_nil f l) by (intros; reflexivity)
          | rewrite (flat_map_self f l) by (intros [? ?]; reflexivity)
          | rewrite (flat_map_self f l) by (intros; reflexivity) ] end;
  rewrite ?app_nil_r, ?app_nil_l.

Ltac no_group_part := intros i Hi; destruct i; simpl in Hi; try congruence; reflexivity.

Lemma groups_of_items s :
  names_apart s -> ends_after_main s = true -> groups (state_of (items_of s)) = groups s.
Proof.
  intros Hn He.
  transitivity (flat_map (fun i => match i with IGroup g u k a => [group_from (items_of s) g u k a] | _ => [] end) (items_of s)).
  { unfold state_of. simpl. apply flat_map_ext_in. intros [] _; reflexivity. }
  rewrite items_split, (flat_map_nil_in _ (map ITask _ ++ _)), app_nil_r.
  - rewrite <- (map_id (groups s)) at 2.
    transitivity (map (fun h => group_from (items_of s) (gid h) (up h) (kind_of_group h) (opened_at h)) (groups s)).
    + induction (groups s) as [|h hs IH]; [reflexivity|]. cbn [flat_map map]. rewrite IH. f_equal.
      unfold group_items. cbn [flat_map]. rewrite !flat_map_app, !flat_map_map'.
      destruct (main h); cbn; segments; reflexivity.
    + apply map_ext_in. intros h Hh. now apply group_from_items.
  - intros i Hi. repeat (apply in_app_or in Hi as [Hi|Hi]); apply in_map_iff in Hi as (? & <- & _); reflexivity.
Qed.

Lemma awaiting_of_items s : awaiting (state_of (items_of s)) = awaiting s.
Proof.
  transitivity (flat_map (fun i => match i with IWaiter w => [w] | _ => [] end) (items_of s)).
  { unfold state_of. simpl. apply flat_map_ext_in. intros [] _; reflexivity. }
  rewrite items_of_no_group by no_group_part. rewrite !flat_map_app, !flat_map_map'. segments. reflexivity.
Qed.

Lemma choices_of_items s : choices (state_of (items_of s)) = choices s.
Proof.
  transitivity (flat_map (fun i => match i with IChoice c => [c] | _ => [] end) (items_of s)).
  { unfold state_of. simpl. apply flat_map_ext_in. intros [] _; reflexivity. }
  rewrite items_of_no_group by no_group_part. rewrite !flat_map_app, !flat_map_map'. segments. reflexivity.
Qed.

(* A well-formed state with one of its tasks alone is well formed. *)
Lemma wf_one_task s t : wf L s -> In t (tasks s) -> wf L (with_tasks s [t]).
Proof.
  intros Hwf Ht. unfold wf, well_formed. repeat rewrite andb_true_iff. repeat split;
  first
    [ exact (wf_groups_apart L s Hwf) | exact (wf_ends_after_main L s Hwf) | exact (wf_parents_held L s Hwf)
    | exact (wf_waiters_apart L s Hwf) | exact (wf_choices_apart L s Hwf) | reflexivity
    | pose proof (wf_opened_fresh L s Hwf) as H; unfold opened_fresh in *; rewrite forallb_forall in H;
      simpl; rewrite (H t Ht); reflexivity
    | pose proof (wf_tasks_in_groups L s Hwf) as H; unfold tasks_in_groups in *; rewrite forallb_forall in H;
      simpl; rewrite (H t Ht); reflexivity
    | unfold root_without_cycle; rewrite (cycle_in_groups L (with_tasks s [t]) s [] eq_refl);
      exact (wf_root_without_cycle L s Hwf)
    | pose proof (wf_refuted_failed L s Hwf) as H; unfold refuted_failed in *;
      erewrite forallb_ext; [exact H|]; intros h; now rewrite (refutation_groups L (with_tasks s [t]) s _ eq_refl)
    | pose proof (wf_chains_reach_root L s Hwf) as H; unfold chains_reach_root in *;
      erewrite forallb_ext; [exact H|]; intros h; now rewrite (chain_groups (with_tasks s [t]) s _ eq_refl) ].
Qed.

Theorem wf_items_holds : wf_items L.
Proof.
  intros s t Hwf Ht.
  apply (wf_parts (with_tasks s [t])); [| reflexivity | | | now apply wf_one_task].
  - exact (eq_sym (groups_of_items s (wf_names_apart L s Hwf) (wf_ends_after_main L s Hwf))).
  - exact (eq_sym (awaiting_of_items s)).
  - exact (eq_sym (choices_of_items s)).
Qed.

(* ------------------------------------------------------------ the start *)

Lemma same_path_sym a b : same_path a b = same_path b a.
Proof. revert b; induction a as [|x a IH]; destruct b as [|y b]; simpl; try reflexivity. now rewrite Nat.eqb_sym, IH. Qed.

Lemma existsb_none {A} (f : A -> bool) l : (forall x, In x l -> f x = false) -> existsb f l = false.
Proof.
  intros H. destruct (existsb f l) eqn:E; [|reflexivity].
  apply existsb_exists in E as (x & Hx & E). now rewrite (H x Hx) in E.
Qed.

Lemma distinct_paths_map (f : nat -> list nat) ks :
  NoDup ks -> (forall a b, same_path (f a) (f b) = true -> a = b) -> distinct_paths (map f ks) = true.
Proof.
  intros Hnd Hf. induction Hnd as [|k ks Hk Hnd IH]; [reflexivity|]. simpl. rewrite IH, andb_true_r.
  apply negb_true_iff, existsb_none. intros p Hp. apply in_map_iff in Hp as (b & <- & Hb).
  destruct (same_path (f k) (f b)) eqn:E; [|reflexivity]. apply Hf in E. subst. contradiction.
Qed.

Lemma distinct_paths_snoc l x :
  distinct_paths l = true -> existsb (same_path x) l = false -> distinct_paths (l ++ [x]) = true.
Proof.
  induction l as [|a l IH]; intros Hd Hx; [reflexivity|].
  simpl in *. apply andb_prop in Hd as [Ha Hd]. apply orb_false_iff in Hx as [Hxa Hx].
  rewrite IH by assumption. rewrite andb_true_r, existsb_app. simpl. rewrite same_path_sym, Hxa.
  now rewrite orb_false_r.
Qed.

Lemma map_fst_combine {A B} (l1 : list A) (l2 : list B) : length l1 = length l2 -> map fst (combine l1 l2) = l1.
Proof.
  revert l2; induction l1 as [|x l1 IH]; intros [|y l2] H; simpl in *; try discriminate; [reflexivity|].
  f_equal. apply IH. now injection H.
Qed.

(* A state whose groups all lie under Root, with no equation, as the start. *)
Section Flat.
Variable s : state.
Hypothesis Hup : forall h, In h (groups s) -> up h = [].
Hypothesis Heq : forall h, In h (groups s) -> equations h = [].

Lemma flat_up x : up_of s x = [].
Proof.
  unfold up_of, find_group. destruct (find _ _) as [h|] eqn:E; [|reflexivity].
  apply find_some in E as [Hh _]. now apply Hup.
Qed.

Lemma flat_store x : store_at s x = [].
Proof.
  unfold store_at. apply flat_map_nil. intros y. unfold layer_equations, find_group.
  destruct (find _ _) as [h|] eqn:E; [|reflexivity]. apply find_some in E as [Hh _]. now apply Heq.
Qed.

Lemma flat_cycle x : cycle_in L s x = None.
Proof. unfold cycle_in. now rewrite flat_store. Qed.

Lemma flat_climb n x : last (climb (S n) s x) [0] = [].
Proof.
  simpl. rewrite flat_up. destruct (same_path [] x) eqn:E.
  - apply same_path_eq in E. now subst.
  - assert (Hr : climb n s [] = [[]]) by (destruct n; simpl; [reflexivity|]; now rewrite flat_up).
    rewrite Hr. destruct x; reflexivity.
Qed.
End Flat.

Theorem wf_start_holds : wf_start L.
Proof.
  intros m blocks given. unfold wf, start. cbv zeta.
  set (bs := combine (seq 1 (length blocks)) blocks).
  assert (Hnd : NoDup (map fst bs)) by (unfold bs; rewrite map_fst_combine by apply length_seq; apply seq_NoDup).
  assert (H0 : ~ In 0 (map fst bs)) by (unfold bs; rewrite map_fst_combine by apply length_seq; rewrite in_seq; lia).
  clearbody bs.
  match goal with |- well_formed L ?S = true => set (st := S) end.
  assert (Hg : forall h, In h (groups st) -> up h = [] /\ equations h = [] /\ main h = None /\ ends h = [] /\
                                            (gid h = [] \/ exists e, In e bs /\ gid h = [fst e])).
  { intros h Hh. simpl in Hh. apply in_app_or in Hh as [Hh|[<-|[]]].
    - apply in_map_iff in Hh as (e & <- & He). repeat split; try reflexivity. right. now exists e.
    - repeat split; try reflexivity. now left. }
  assert (Hroot : In (Group [] [] Root None (map (fun e => (fst e, Told (snd e) [])) given) [] [] [] None [] [] [] [] []) (groups st))
    by (simpl; apply in_or_app; right; now left).
  unfold well_formed. repeat rewrite andb_true_iff. repeat split.
  - unfold groups_apart. simpl. rewrite map_app, map_map. simpl.
    apply distinct_paths_snoc.
    + rewrite <- (map_map fst (fun k => [k])). apply distinct_paths_map; [exact Hnd|].
      intros a b E. simpl in E. rewrite andb_true_r in E. now apply Nat.eqb_eq.
    + apply existsb_none. intros p Hp. apply in_map_iff in Hp as (? & <- & _). reflexivity.
  - unfold ends_after_main. apply forallb_forall. intros h Hh. destruct (Hg h Hh) as (_ & _ & -> & -> & _). reflexivity.
  - unfold opened_fresh. apply forallb_forall. intros t Ht. simpl in Ht. apply in_map_iff in Ht as (e & <- & _). simpl.
    apply negb_true_iff, existsb_none. intros h Hh. destruct (Hg h Hh) as (_ & _ & _ & _ & [->|(e' & _ & ->)]); simpl;
      [reflexivity|]. now rewrite andb_false_r.
  - unfold root_without_cycle. rewrite flat_cycle; [reflexivity|]; intros h Hh; now apply Hg.
  - unfold refuted_failed, refutation. apply forallb_forall. intros h _.
    destruct (same_path (gid h) [] || failed_at st (gid h)); [reflexivity|].
    rewrite flat_cycle; [reflexivity|]; intros h' Hh'; now apply Hg.
  - unfold parents_held. apply forallb_forall. intros h Hh. destruct (Hg h Hh) as (Hu & _ & _ & _ & [Hr|(e & _ & Hr)]);
      rewrite Hr; [reflexivity|]. rewrite Hu. simpl. apply existsb_exists. exists (Group [] [] Root None (map (fun e => (fst e, Told (snd e) [])) given) [] [] [] None [] [] [] [] []).
    split; [exact Hroot|reflexivity].
  - unfold chains_reach_root, chain. apply forallb_forall. intros h _.
    replace (length (groups st)) with (S (length bs)) by (simpl; rewrite length_app, length_map; simpl; lia).
    rewrite flat_climb; [apply same_path_refl|]; intros h' Hh'; now apply Hg.
  - unfold tasks_in_groups. apply forallb_forall. intros t Ht. simpl in Ht. apply in_map_iff in Ht as (e & <- & He).
    apply existsb_exists. exists (Group [fst e] [] (OfBlock (snd e)) None [] [] [] [] None [] [] [] [] []).
    split; [simpl; apply in_or_app; left; apply in_map_iff; now exists e|apply same_path_refl].
  - unfold tasks_apart. simpl. rewrite map_map. simpl. rewrite <- (map_map fst (fun k => [0; k])).
    apply distinct_paths_map; [exact Hnd|]. intros a b E. simpl in E. rewrite andb_true_r in E. now apply Nat.eqb_eq.
Qed.

End WellFormed.

(* What the steps of `Tell` and `Ret` are proved from. A well-formed
   state's items give its groups back (`groups_of_items`): no two groups
   share a name, so the parts of a group's layer the items name are its
   own, and a group with no main keeps no end. A step that reads only the
   groups then reads the items alone (`local_of_groups`). *)
From Stdlib Require Import List Bool PeanoNat Setoid.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.lemmas.Foundations fixpoint.Ends.
Import ListNotations.

Lemma same_path_eq a b : same_path a b = true <-> a = b.
Proof.
  revert b; induction a as [|x a IH]; intros [|y b]; cbn; split; intros H; try discriminate; try reflexivity.
  - apply andb_true_iff in H as [Hx Hr]. apply Nat.eqb_eq in Hx. apply IH in Hr. now subst.
  - injection H as -> ->. apply andb_true_iff. split; [apply Nat.eqb_refl|now apply IH].
Qed.
Lemma same_path_refl a : same_path a a = true.
Proof. now apply same_path_eq. Qed.
Lemma same_path_comm a b : same_path a b = same_path b a.
Proof.
  destruct (same_path a b) eqn:E; symmetry.
  - apply same_path_eq in E. subst. apply same_path_refl.
  - destruct (same_path b a) eqn:F; [|reflexivity]. apply same_path_eq in F. subst. now rewrite same_path_refl in E.
Qed.

Lemma some_inj {A} (a b : A) : Some a = Some b -> a = b.
Proof. now intros [= ->]. Qed.

Lemma flat_map_nil {A B} (f : A -> list B) l : (forall a, In a l -> f a = []) -> flat_map f l = [].
Proof.
  induction l as [|a l IH]; intros H; [reflexivity|].
  cbn. rewrite H by now left. apply IH. intros; apply H; now right.
Qed.
Lemma flat_map_map' {A B C} (f : B -> list C) (c : A -> B) l : flat_map f (map c l) = flat_map (fun x => f (c x)) l.
Proof. induction l as [|a l IH]; cbn; [reflexivity|now rewrite IH]. Qed.
Lemma flat_map_one {A B} (f : A -> B) l : flat_map (fun x => [f x]) l = map f l.
Proof. induction l as [|a l IH]; cbn; [reflexivity|now rewrite IH]. Qed.
Lemma flat_map_flat_map' {A B C} (f : B -> list C) (g : A -> list B) l :
  flat_map f (flat_map g l) = flat_map (fun x => flat_map f (g x)) l.
Proof. induction l as [|a l IH]; cbn; [reflexivity|now rewrite flat_map_app, IH]. Qed.
Lemma flat_map_none {A B} (l : list A) : flat_map (fun _ => @nil B) l = [].
Proof. now apply flat_map_nil. Qed.
Lemma flat_map_self {A} (l : list A) : flat_map (fun x => [x]) l = l.
Proof. induction l as [|a l IH]; cbn; [reflexivity|now rewrite IH]. Qed.
Lemma flat_map_pair {A B} (l : list (A * B)) : flat_map (fun x => [(fst x, snd x)]) l = l.
Proof. induction l as [|[a b] l IH]; cbn; [reflexivity|now rewrite IH]. Qed.
Lemma flat_map_ext_in' {A B} (f g : A -> list B) l : (forall a, In a l -> f a = g a) -> flat_map f l = flat_map g l.
Proof.
  induction l as [|a l IH]; intros H; cbn; [reflexivity|].
  rewrite H by now left. f_equal. apply IH. intros; apply H; now right.
Qed.
Lemma map_pair {A B} (l : list (A * B)) : map (fun e => (fst e, snd e)) l = l.
Proof. induction l as [|[a b] l IH]; cbn; [reflexivity|now rewrite IH]. Qed.

Lemma in_skipn' {A} n (l : list A) u : In u (skipn n l) -> In u l.
Proof.
  revert l; induction n as [|n IH]; intros [|a l] H; cbn in *; try tauto.
  right; now apply IH.
Qed.
Lemma in_firstn' {A} n (l : list A) u : In u (firstn n l) -> In u l.
Proof.
  revert l; induction n as [|n IH]; intros [|a l] H; cbn in *; try tauto.
  destruct H as [H|H]; [now left|right; now apply IH].
Qed.
Lemma in_without' {A} i (l : list A) u : In u (without i l) -> In u l.
Proof.
  unfold without. intros H. apply in_app_or in H as [H|H]; [now apply (in_firstn' i)|now apply (in_skipn' (S i))].
Qed.

(* ------------------------------------------------------------ the items give the groups back *)

(* An item of a layer of a group named [g]. *)
Definition part_of (g : list nat) (i : item) : bool :=
  match i with
  | IFact g' _ _ | IEquality g' _ | IMade g' _ | IPosted g' _ | IMain g' _ _ | IFrozen g' _ _
  | IHeadRead g' _ | IConflicting g' _ | IMark g' _ => same_path g g'
  | _ => false
  end.

(* Items of no layer of [g], before and after, change nothing of [g]. *)
Lemma group_from_silent I0 I1 I g u k a :
  (forall i, In i I0 -> part_of g i = false) -> (forall i, In i I1 -> part_of g i = false) ->
  group_from (I0 ++ I ++ I1) g u k a = group_from I g u k a.
Proof.
  intros H0 H1. unfold group_from. cbv zeta.
  repeat rewrite flat_map_app.
  repeat (rewrite (flat_map_nil _ I0);
          [|intros i Hi; specialize (H0 i Hi); destruct i; cbn in *; try rewrite H0; reflexivity]).
  repeat (rewrite (flat_map_nil _ I1);
          [|intros i Hi; specialize (H1 i Hi); destruct i; cbn in *; try rewrite H1; reflexivity]).
  repeat rewrite app_nil_r. reflexivity.
Qed.

(* A group's own items give it back, where it keeps no end without a main. *)
Lemma group_from_own h :
  (main h = None -> ends h = []) ->
  group_from (group_items h) (gid h) (up h) (kind_of_group h) (opened_at h) = h.
Proof.
  intros He. destruct h as [g u k a fs es ms ps mn en fz hr cf km]; cbn in He.
  unfold group_from, group_items; cbv zeta; cbn [gid up kind_of_group opened_at facts equations made posted main ends
    frozen heads_read conflicting kept_makers flat_map].
  repeat rewrite flat_map_app. repeat rewrite flat_map_map'. cbn beta iota.
  rewrite !same_path_refl.
  destruct mn as [o|]; cbn [flat_map]; rewrite ?same_path_refl;
    rewrite ?flat_map_none, ?flat_map_self, ?flat_map_pair; cbn; rewrite ?app_nil_r; [reflexivity|].
  now rewrite He.
Qed.

Lemma part_of_group_items g h i : In i (group_items h) -> part_of g i = true -> same_path g (gid h) = true.
Proof.
  unfold group_items. intros Hi Hp. destruct Hi as [<-|Hi]; [discriminate|].
  repeat (apply in_app_or in Hi; destruct Hi as [Hi|Hi]);
    try (destruct (main h); [destruct Hi as [<-|[]]|destruct Hi]; exact Hp);
    apply in_map_iff in Hi as (e & <- & _); exact Hp.
Qed.

Lemma distinct_paths_split pre h post :
  distinct_paths (map gid (pre ++ h :: post)) = true ->
  forall h', In h' pre \/ In h' post -> same_path (gid h) (gid h') = false.
Proof.
  induction pre as [|p pre IH]; intros Hd h' Hin; cbn in Hd; apply andb_true_iff in Hd as [Hn Hd].
  - destruct Hin as [[]|Hin]. apply negb_true_iff in Hn.
    destruct (same_path (gid h) (gid h')) eqn:E; [|reflexivity].
    rewrite <- Hn. symmetry. apply existsb_exists. exists (gid h'). split; [now apply in_map|exact E].
  - destruct Hin as [[<-|Hin]|Hin]; [|now apply IH; [|left]|now apply IH; [|right]].
    apply negb_true_iff in Hn. rewrite same_path_comm.
    destruct (same_path (gid p) (gid h)) eqn:E; [|reflexivity].
    rewrite <- Hn. symmetry. apply existsb_exists. exists (gid h). split; [|exact E].
    rewrite map_app. apply in_or_app. right. now left.
Qed.

(* The items that are no group's part. *)
Definition rest_of (s : state) : list item :=
  map ITask (tasks s) ++ map IWaiter (awaiting s) ++ map IChoice (choices s) ++
  map (fun e => IVerdict (fst e) (snd e)) (verdicts s) ++ map IAside (aside s) ++ map IConflict (conflicts s).

Lemma items_split s : items_of s = flat_map group_items (groups s) ++ rest_of s.
Proof. reflexivity. Qed.

Lemma rest_silent s g i : In i (rest_of s) -> part_of g i = false.
Proof.
  unfold rest_of. intros Hi.
  repeat (apply in_app_or in Hi; destruct Hi as [Hi|Hi]); apply in_map_iff in Hi as (e & <- & _); reflexivity.
Qed.

Section Items.
Variable L : language.

(* A well-formed state's items give its groups back. *)
Lemma groups_of_items s : wf L s -> groups (state_of (items_of s)) = groups s.
Proof.
  intros Hwf. set (I := items_of s).
  assert (Hn := wf_names_apart L s Hwf). assert (He := wf_ends_after_main L s Hwf).
  assert (Hown : forall h, In h (groups s) -> group_from I (gid h) (up h) (kind_of_group h) (opened_at h) = h).
  { intros h Hh. destruct (in_split h (groups s) Hh) as (pre & post & Hs).
    unfold I. rewrite items_split, Hs, flat_map_app. cbn [flat_map].
    rewrite <- !app_assoc, group_from_silent.
    - apply group_from_own. intros Hm. unfold ends_after_main in He. rewrite forallb_forall in He.
      specialize (He h Hh). rewrite Hm in He. now destruct (ends h).
    - intros i Hi. apply in_flat_map in Hi as (h' & Hh' & Hi).
      destruct (part_of (gid h) i) eqn:E; [|reflexivity].
      pose proof (part_of_group_items _ _ _ Hi E) as E'.
      rewrite (distinct_paths_split pre h post) in E'; [discriminate| |now left].
      unfold names_apart in Hn. now rewrite Hs in Hn.
    - intros i Hi. apply in_app_or in Hi as [Hi|Hi]; [|now apply (rest_silent s)].
      apply in_flat_map in Hi as (h' & Hh' & Hi).
      destruct (part_of (gid h) i) eqn:E; [|reflexivity].
      pose proof (part_of_group_items _ _ _ Hi E) as E'.
      rewrite (distinct_paths_split pre h post) in E'; [discriminate| |now right].
      unfold names_apart in Hn. now rewrite Hs in Hn. }
  cbn [state_of groups]. unfold I at 2. rewrite items_split, flat_map_app.
  rewrite (flat_map_nil _ (rest_of s)), app_nil_r.
  2: { intros i Hi. unfold rest_of in Hi.
       repeat (apply in_app_or in Hi; destruct Hi as [Hi|Hi]); apply in_map_iff in Hi as (e & <- & _); reflexivity. }
  rewrite flat_map_flat_map'.
  transitivity (flat_map (fun h => [h]) (groups s)); [|apply flat_map_self].
  apply flat_map_ext_in'. intros h Hh. rewrite <- (Hown h Hh) at 2.
  unfold group_items. cbn [flat_map app]. f_equal.
  apply flat_map_nil. intros i Hi.
  repeat (apply in_app_or in Hi; destruct Hi as [Hi|Hi]);
    try (destruct (main h); [destruct Hi as [<-|[]]|destruct Hi]; reflexivity);
    apply in_map_iff in Hi as (e & <- & _); reflexivity.
Qed.

(* And its conflicts. *)
Lemma conflicts_of_items s : conflicts (state_of (items_of s)) = conflicts s.
Proof.
  cbn [state_of conflicts]. rewrite items_split, flat_map_app.
  rewrite (flat_map_nil _ (flat_map group_items (groups s))).
  2: { intros i Hi. apply in_flat_map in Hi as (h & _ & Hi). unfold group_items in Hi.
       destruct Hi as [<-|Hi]; [reflexivity|].
       repeat (apply in_app_or in Hi; destruct Hi as [Hi|Hi]);
         try (destruct (main h); [destruct Hi as [<-|[]]|destruct Hi]; reflexivity);
         apply in_map_iff in Hi as (e & <- & _); reflexivity. }
  unfold rest_of. rewrite !flat_map_app.
  repeat (rewrite (flat_map_nil _ (map _ _)); [|intros i Hi; apply in_map_iff in Hi as (e & <- & _); reflexivity]).
  rewrite flat_map_map'. cbn. apply flat_map_self.
Qed.

Lemma made_around_groups s1 s2 g : groups s1 = groups s2 -> made_around s1 g = made_around s2 g.
Proof. intros H. unfold made_around, made_of, find_group. now rewrite (chain_groups _ _ _ H), H. Qed.

(* ------------------------------------------------------------ a step that reads the groups *)

(* Where a step's end [a] has the groups and conflicts of [b]'s, every
   task of [a] is the state's or [b]'s, and the rest is the state's, what
   [a] holds is the state's or [b]'s. *)
Lemma local_placement s a b :
  groups a = groups b -> conflicts a = conflicts b ->
  (forall u, In u (tasks a) -> In u (tasks s) \/ In u (tasks b)) ->
  awaiting a = awaiting s -> choices a = choices s -> aside a = aside s -> verdicts a = verdicts s ->
  forall j, In j (items_of a) -> In j (items_of s) \/ In j (items_of b).
Proof.
  intros G C T W X A V j Hj. unfold items_of in *. rewrite W, X, A, V in Hj. rewrite G, C in Hj.
  apply in_app_or in Hj as [Hj|Hj]; [right; apply in_or_app; now left|].
  apply in_app_or in Hj as [Hj|Hj].
  - apply in_map_iff in Hj as (u & <- & Hu). destruct (T u Hu) as [H|H]; [left|right];
      apply in_or_app; right; apply in_or_app; left; now apply in_map.
  - apply in_app_or in Hj as [Hj|Hj]; [left; do 2 (apply in_or_app; right); apply in_or_app; now left|].
    apply in_app_or in Hj as [Hj|Hj]; [left; do 3 (apply in_or_app; right); apply in_or_app; now left|].
    apply in_app_or in Hj as [Hj|Hj]; [left; do 4 (apply in_or_app; right); apply in_or_app; now left|].
    apply in_app_or in Hj as [Hj|Hj]; [left; do 5 (apply in_or_app; right); apply in_or_app; now left|].
    right; do 6 (apply in_or_app; right); exact Hj.
Qed.

(* The same through the end of the step, which reads the groups and the
   conflicts and keeps the rest. *)
Lemma local_of_ends s r1 r2 :
  groups r1 = groups r2 -> conflicts r1 = conflicts r2 -> mode_of r1 = mode_of r2 ->
  (forall u, In u (tasks r1) -> In u (tasks s) \/ In u (tasks r2)) ->
  awaiting r1 = awaiting s -> choices r1 = choices s -> aside r1 = aside s -> verdicts r1 = verdicts s ->
  forall j, In j (items_of (step_ends L r1)) -> In j (items_of s) \/ In j (items_of (step_ends L r2)).
Proof.
  intros G C M T W X A V. unfold step_ends. rewrite G.
  destruct (refuted_reads_groups L (S (length (groups r2))) r1 r2 G C M) as (G' & C' & T1 & W1 & X1 & A1 & V1 & _).
  destruct (refuted_reads_groups L (S (length (groups r2))) r2 r1 (eq_sym G) (eq_sym C) (eq_sym M)) as (_ & _ & T2 & _).
  apply local_placement; try assumption; [|congruence ..].
  rewrite T1, T2. exact T.
Qed.

End Items.

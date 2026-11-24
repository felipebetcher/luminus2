(* What the verbs `HeadOf`, `Decide`, `TellFact` and `Attempt` are proved
   from. A step of `Attempt` replaces its task and adds a group, a task
   and a waiter, so it keeps what the state held where the end of a step
   does (`ends_grow`); it is taken wherever its group has not failed and
   its run is no choice's, so it rises with any information. *)
From Stdlib Require Import List Bool PeanoNat.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.lemmas.Foundations fixpoint.Ends fixpoint.lemmas.Reads.
Import ListNotations.

Section Heads.
Variable L : language.

(* A state that adds a task, a group and a waiter in front holds what the
   state held. *)
Lemma items_opened s u h w f m j :
  In j (items_of s) ->
  In j (items_of (State (u :: tasks s) (h :: groups s) (w :: awaiting s) (choices s) (aside s) (verdicts s) (conflicts s) f m)).
Proof.
  unfold items_of; simpl. intros Hj.
  apply in_app_or in Hj as [Hj|Hj]; [right; apply in_or_app; left; apply in_or_app; now right|].
  right. apply in_or_app; right.
  apply in_app_or in Hj as [Hj|Hj]; [now right; apply in_or_app; left|].
  right. apply in_or_app; right.
  apply in_app_or in Hj as [Hj|Hj]; [now right; apply in_or_app; left|].
  right. apply in_or_app; now right.
Qed.

(* A step of an attempt opens it, where it steps at all. *)
Lemma attempt_step s i t body k s' :
  program t = Attempt body k -> step_task L s i t = Some s' ->
  failed_at s (group_of t) = false /\ choosing L t = false /\ s' = attempted L s i t body k.
Proof.
  intros Hp Hs. unfold step_task in Hs. rewrite Hp in Hs.
  destruct (failed_at s (group_of t)); [discriminate|].
  destruct (choosing L t); [discriminate|]. now injection Hs as <-.
Qed.
Lemma same_path_sym a b : same_path a b = same_path b a.
Proof. revert b; induction a as [|x a IH]; destruct b as [|y b]; simpl; try reflexivity. now rewrite Nat.eqb_sym, IH. Qed.

(* The group an attempt opens has a name no group holds, in a well-formed
   state. *)
Lemma attempted_names_apart s i t body k : wf L s -> nth_error (tasks s) i = Some t -> program t = Attempt body k ->
  names_apart (attempted L s i t body k).
Proof.
  intros Hwf Ht Hp.
  pose proof (wf_opened_fresh L s Hwf) as Hfresh. pose proof (wf_names_apart L s Hwf) as Hnames.
  unfold opened_fresh in Hfresh. unfold names_apart in Hnames.
  rewrite forallb_forall in Hfresh. specialize (Hfresh t (nth_error_In _ _ Ht)). rewrite Hp in Hfresh.
  unfold names_apart, attempted. simpl. rewrite Hnames, andb_true_r.
  replace (existsb (same_path (advance (name t))) (map gid (groups s)))
    with (existsb (fun h => same_path (gid h) (advance (name t)) || false) (groups s)); [exact Hfresh|].
  clear. induction (groups s) as [|h gs IH]; simpl; [reflexivity|]. now rewrite IH, same_path_sym, orb_false_r.
Qed.

(* ------------------------------------------------------------ the information gives a state back *)

Lemma same_path_refl a : same_path a a = true.
Proof. induction a as [|x a IH]; simpl; [reflexivity|]. now rewrite Nat.eqb_refl. Qed.

Lemma same_path_eq a b : same_path a b = true -> a = b.
Proof.
  revert b; induction a as [|x a IH]; destruct b as [|y b]; simpl; try discriminate; [reflexivity|].
  intros H. apply andb_true_iff in H as [H1 H2]. apply Nat.eqb_eq in H1. now rewrite H1, (IH b H2).
Qed.

Lemma flat_map_nil_on {A B} (F : A -> list B) l : (forall x, In x l -> F x = []) -> flat_map F l = [].
Proof.
  induction l as [|a l IH]; intros H; simpl; [reflexivity|].
  rewrite H by (now left). apply IH. intros; apply H; now right.
Qed.

Lemma flat_map_map_of {A B C} (F : B -> list C) (c : A -> B) l : flat_map F (map c l) = flat_map (fun x => F (c x)) l.
Proof. induction l as [|a l IH]; simpl; congruence. Qed.

Lemma flat_map_flat_map {A B C} (F : B -> list C) (G : A -> list B) l :
  flat_map F (flat_map G l) = flat_map (fun x => flat_map F (G x)) l.
Proof. induction l as [|a l IH]; simpl; [reflexivity|]. now rewrite flat_map_app, IH. Qed.

Lemma flat_map_single {A B} (c : A -> B) l : flat_map (fun x => [c x]) l = map c l.
Proof. induction l as [|a l IH]; simpl; congruence. Qed.

(* What picks from the items only what a group holds reads the groups. *)
Lemma flat_map_items {A} (F : item -> list A) s :
  (forall t, F (ITask t) = []) -> (forall w, F (IWaiter w) = []) -> (forall c, F (IChoice c) = []) ->
  (forall b r, F (IVerdict b r) = []) -> (forall e, F (IAside e) = []) -> (forall c, F (IConflict c) = []) ->
  flat_map F (items_of s) = flat_map (fun h => flat_map F (group_items h)) (groups s).
Proof.
  intros H1 H2 H3 H4 H5 H6. unfold items_of. repeat rewrite flat_map_app. rewrite flat_map_flat_map.
  repeat rewrite flat_map_map_of.
  rewrite (flat_map_nil_on (fun x => F (ITask x)) (tasks s)) by (intros; apply H1).
  rewrite (flat_map_nil_on (fun x => F (IWaiter x)) (awaiting s)) by (intros; apply H2).
  rewrite (flat_map_nil_on (fun x => F (IChoice x)) (choices s)) by (intros; apply H3).
  rewrite (flat_map_nil_on (fun x => F (IVerdict (fst x) (snd x))) (verdicts s)) by (intros; apply H4).
  rewrite (flat_map_nil_on (fun x => F (IAside x)) (aside s)) by (intros; apply H5).
  rewrite (flat_map_nil_on (fun x => F (IConflict x)) (conflicts s)) by (intros; apply H6).
  now repeat rewrite app_nil_r.
Qed.

Lemma in_group_items h i : In i (group_items h) -> item_group i = Some (gid h).
Proof.
  unfold group_items. intros [<-|Hi]; [reflexivity|].
  repeat (apply in_app_or in Hi as [Hi|Hi];
          [first [apply in_map_iff in Hi as (? & <- & _); reflexivity
                 | destruct (main h); [destruct Hi as [<-|[]]; reflexivity|destruct Hi]]|]).
  apply in_map_iff in Hi as (? & <- & _); reflexivity.
Qed.

Lemma in_group_items_kind h i : In i (group_items h) ->
  match i with ITask _ | IStepped _ | IWaiter _ | IChoice _ | IVerdict _ _ | IAside _ | IConflict _ => False | _ => True end.
Proof.
  unfold group_items. intros [<-|Hi]; [exact I|].
  repeat (apply in_app_or in Hi as [Hi|Hi];
          [first [apply in_map_iff in Hi as (? & <- & _); exact I
                 | destruct (main h); [destruct Hi as [<-|[]]; exact I|destruct Hi]]|]).
  apply in_map_iff in Hi as (? & <- & _); exact I.
Qed.

(* Over groups of names apart, what reads one name reads one group. *)
Lemma flat_map_one_group {A} (F : group -> list A) gs h :
  distinct_paths (map gid gs) = true -> In h gs ->
  (forall h', In h' gs -> same_path (gid h) (gid h') = false -> F h' = []) -> flat_map F gs = F h.
Proof.
  induction gs as [|a gs IH]; intros Hd Hh HF; [destruct Hh|].
  simpl in Hd. apply andb_true_iff in Hd as [Ha Hd]. apply negb_true_iff in Ha.
  simpl. destruct Hh as [<-|Hh].
  - rewrite (flat_map_nil_on F gs), app_nil_r; [reflexivity|].
    intros h' Hh'. apply HF; [now right|].
    destruct (same_path (gid a) (gid h')) eqn:E; [|reflexivity].
    exfalso. assert (existsb (same_path (gid a)) (map gid gs) = true) by (apply existsb_exists; exists (gid h'); split; [now apply in_map|exact E]).
    congruence.
  - rewrite HF, IH; try (reflexivity || assumption || (intros; apply HF; [now right|assumption])); [now left|].
    destruct (same_path (gid h) (gid a)) eqn:E; [|reflexivity].
    exfalso. assert (existsb (same_path (gid a)) (map gid gs) = true).
    { apply existsb_exists. exists (gid h). split; [now apply in_map|]. apply same_path_eq in E. rewrite E. apply same_path_refl. }
    congruence.
Qed.

(* An item a group of another name holds is no part of [h]'s. *)
Ltac other_group Hne :=
  intros h' Hh' Hne; apply flat_map_nil_on; intros i Hi; pose proof (in_group_items h' i Hi) as Hg;
  destruct i; simpl in Hg; try reflexivity; injection Hg as Hg; simpl; rewrite Hg, Hne; reflexivity.
(* What picks [h]'s own items of one kind gives them back. *)
Ltac own_group :=
  unfold group_items; simpl; repeat rewrite flat_map_app; repeat rewrite flat_map_map_of; simpl;
  rewrite ?same_path_refl; simpl;
  repeat match goal with
         | |- context [flat_map (fun _ => []) ?l] => rewrite (flat_map_nil_on (fun _ => []) l) by reflexivity
         end;
  repeat rewrite app_nil_r; repeat rewrite app_nil_l;
  try rewrite flat_map_single; try (match goal with |- context [main ?h] => destruct (main h) end; reflexivity);
  try (rewrite map_ext with (g := fun x => x) by (intros [? ?]; reflexivity); apply map_id);
  try apply map_id.

(* A well-formed state's information gives each of its groups back. *)
Lemma group_back s h : wf L s -> In h (groups s) ->
  group_from (items_of s) (gid h) (up h) (kind_of_group h) (opened_at h) = h.
Proof.
  intros Hwf Hh.
  pose proof (wf_names_apart L s Hwf) as Hn. unfold names_apart in Hn.
  assert (He : main h = None -> ends h = []).
  { pose proof (wf_ends_after_main L s Hwf) as Hm. unfold ends_after_main in Hm.
    rewrite forallb_forall in Hm. specialize (Hm h Hh). intros E. rewrite E in Hm. now destruct (ends h). }
  transitivity (Group (gid h) (up h) (kind_of_group h) (opened_at h) (facts h) (equations h) (made h) (posted h)
                      (main h) (ends h) (frozen h) (heads_read h) (conflicting h) (kept_makers h));
    [|destruct h; reflexivity].
  unfold group_from. cbv zeta.
  f_equal.
  all: rewrite flat_map_items by (intros; reflexivity).
  all: rewrite (flat_map_one_group _ (groups s) h Hn Hh); [|other_group Hne].
  all: own_group.
  all: destruct (main h) eqn:Em; simpl; rewrite ?same_path_refl; simpl; rewrite ?app_nil_r, ?app_nil_l;
    try (rewrite map_ext with (g := fun x => x) by (intros [? ?]; reflexivity)); rewrite ?map_id;
    try reflexivity; symmetry; now apply He.
Qed.

(* A well-formed state's information gives its groups back. *)
Lemma groups_back s : wf L s -> groups (state_of (items_of s)) = groups s.
Proof.
  intros Hwf. unfold state_of. cbn [groups]. rewrite flat_map_items by (intros; reflexivity).
  transitivity (map (fun h => group_from (items_of s) (gid h) (up h) (kind_of_group h) (opened_at h)) (groups s)).
  - rewrite <- flat_map_single. apply flat_map_ext. intros h.
    unfold group_items. simpl. f_equal.
    apply flat_map_nil_on. intros i Hi.
    assert (Hk := in_group_items_kind h i (or_intror Hi)). destruct i; try destruct Hk; try reflexivity.
    exfalso.
    repeat (apply in_app_or in Hi as [Hi|Hi];
            [first [apply in_map_iff in Hi as (? & ? & _); discriminate
                   | destruct (main h); [destruct Hi as [?|[]]; discriminate|destruct Hi]]|]).
    apply in_map_iff in Hi as (? & ? & _); discriminate.
  - rewrite <- (map_id (groups s)) at 2. apply map_ext_in. intros h Hh. now apply group_back.
Qed.

(* What a state holds outside its groups, its information gives back. *)
Ltac rest_back := intros; unfold state_of, items_of; cbn;
  repeat rewrite flat_map_app; rewrite flat_map_flat_map;
  rewrite (flat_map_nil_on _ (groups _))
    by (intros h _; apply flat_map_nil_on; intros i Hi; assert (Hk := in_group_items_kind h i Hi);
        destruct i; try destruct Hk; reflexivity);
  repeat rewrite flat_map_map_of; cbn;
  repeat match goal with
         | |- context [flat_map (fun _ => []) ?l] => rewrite (flat_map_nil_on (fun _ => []) l) by reflexivity
         end;
  repeat rewrite app_nil_l; repeat rewrite app_nil_r;
  rewrite ?flat_map_single; rewrite ?map_id;
  try (rewrite map_ext with (g := fun x => x) by (intros [? ?]; reflexivity); apply map_id); try reflexivity.
Lemma awaiting_back s : awaiting (state_of (items_of s)) = awaiting s. Proof. rest_back. Qed.
Lemma choices_back s : choices (state_of (items_of s)) = choices s. Proof. rest_back. Qed.
Lemma aside_back s : aside (state_of (items_of s)) = aside s. Proof. rest_back. Qed.
Lemma verdicts_back s : verdicts (state_of (items_of s)) = verdicts s. Proof. rest_back. Qed.
Lemma conflicts_back s : conflicts (state_of (items_of s)) = conflicts s. Proof. rest_back. Qed.

(* ------------------------------------------------------------ a step from the information *)

(* What a state holds beside its groups and its conflicts. *)
Definition rest_of (s : state) : list item :=
  map ITask (tasks s) ++ map IWaiter (awaiting s) ++ map IChoice (choices s) ++
  map (fun e => IVerdict (fst e) (snd e)) (verdicts s) ++ map IAside (aside s).

Lemma items_parts s j : In j (items_of s) <->
  In j (flat_map group_items (groups s)) \/ In j (rest_of s) \/ In j (map IConflict (conflicts s)).
Proof. unfold items_of, rest_of. repeat rewrite in_app_iff. tauto. Qed.

(* Two steps alike but for tasks, from [s] and from the state its
   information holds: the same groups, conflicts and mode, and what the
   first holds beside them is what [s] held or the second holds. *)
Definition steps_alike (s r1 r2 : state) : Prop :=
  groups r1 = groups r2 /\ conflicts r1 = conflicts r2 /\ mode_of r1 = mode_of r2 /\
  forall j, In j (rest_of r1) -> In j (items_of s) \/ In j (rest_of r2).

Lemma rest_of_ends r : rest_of (step_ends L r) = rest_of r.
Proof.
  destruct (ends_read_groups_holds L r r eq_refl eq_refl eq_refl) as (_ & _ & T & W & C & A & V & _).
  unfold rest_of. now rewrite T, W, C, A, V.
Qed.

(* Where two steps are alike, the end of the first holds what [s] held or
   the end of the second holds. *)
Lemma steps_alike_ends s r1 r2 : steps_alike s r1 r2 ->
  forall j, In j (items_of (step_ends L r1)) -> In j (items_of s) \/ In j (items_of (step_ends L r2)).
Proof.
  intros (G & C & M & R) j Hj.
  destruct (ends_read_groups_holds L r1 r2 G C M) as (G' & C' & _).
  apply items_parts in Hj. rewrite G', C', rest_of_ends in Hj.
  destruct Hj as [Hj|[Hj|Hj]].
  - right. apply items_parts. now left.
  - destruct (R j Hj) as [Hs|Hr]; [now left|]. right. apply items_parts. right; left. now rewrite rest_of_ends.
  - right. apply items_parts. now right; right.
Qed.

Lemma steps_alike_meeting s x y r1 r2 : steps_alike s x y -> alike_meeting x y r1 r2 -> steps_alike s r1 r2.
Proof.
  intros (G & C & M & R) (G' & added & _ & (T1 & W1 & Ch1 & A1 & V1 & C1 & _ & M1) & (T2 & W2 & Ch2 & A2 & V2 & C2 & _ & M2)).
  split; [exact G'|]. split; [congruence|]. split; [congruence|].
  intros j Hj. unfold rest_of in Hj |- *. rewrite T1, W1, Ch1, A1, V1 in Hj. rewrite T2, W2, Ch2, A2, V2.
  rewrite map_app in Hj |- *. rewrite <- app_assoc in Hj |- *.
  apply in_app_or in Hj as [Hj|Hj]; [right; apply in_or_app; now left|].
  destruct (R j Hj) as [Hs|Hr]; [now left|]. right. apply in_or_app. now right.
Qed.

Lemma steps_alike_fault s x y f : steps_alike s x y -> steps_alike s (with_fault x f) (with_fault y f).
Proof.
  intros (G & C & M & R). split; [exact G|]. split; [exact C|]. split; [exact M|].
  intros j Hj. unfold rest_of in Hj |- *. cbn in Hj |- *. rewrite app_nil_r in Hj.
  apply in_map_iff in Hj as (v & <- & Hv).
  assert (Hr : In (IVerdict (fst v) (snd v)) (rest_of x)).
  { unfold rest_of. do 3 (apply in_or_app; right). apply in_or_app. left. now apply (in_map (fun e => IVerdict (fst e) (snd e))). }
  destruct (R _ Hr) as [Hs|Hy]; [now left|]. right. rewrite app_nil_r.
  unfold rest_of in Hy. repeat (apply in_app_or in Hy as [Hy|Hy]; [try (apply in_map_iff in Hy as (? & ? & _); discriminate)|]);
    [exact Hy|apply in_map_iff in Hy as (? & ? & _); discriminate].
Qed.

Lemma steps_alike_conflict s x y g c on : steps_alike s x y -> steps_alike s (met_conflict x g c on) (met_conflict y g c on).
Proof.
  intros (G & C & M & R).
  destruct (met_conflict_reads_groups x y g c on G C M) as (G' & C' & K1).
  destruct (met_conflict_reads_groups y x g c on (eq_sym G) (eq_sym C) (eq_sym M)) as (_ & _ & K2).
  destruct K1 as (T1 & W1 & Ch1 & A1 & V1 & _ & M1), K2 as (T2 & W2 & Ch2 & A2 & V2 & _ & M2).
  split; [exact G'|]. split; [exact C'|]. split; [congruence|].
  intros j Hj. unfold rest_of in Hj |- *. rewrite T1, W1, Ch1, A1, V1 in Hj. rewrite T2, W2, Ch2, A2, V2. exact (R j Hj).
Qed.

(* What reads the groups reads alike in the state and in its information. *)
Lemma frame_kind_groups s1 s2 g : groups s1 = groups s2 -> kind_at s1 (frame_of s1 g) = kind_at s2 (frame_of s2 g).
Proof.
  intros H. unfold frame_of, through, kind_at, find_group. rewrite (chain_groups _ _ _ H). now rewrite H.
Qed.

(* The step of [t] in [s] and in the state [s]'s information holds,
   [t] its only task, start alike where each replaces [t] by [ts]. *)
Lemma steps_alike_start s i t ts : wf L s -> mode_of s = Running -> nth_error (tasks s) i = Some t ->
  steps_alike s (replace s i ts) (replace (with_tasks (state_of (items_of s)) [t]) 0 ts).
Proof.
  intros Hwf Hm Ht. split; [cbn; symmetry; now apply groups_back|]. split; [cbn; symmetry; apply conflicts_back|].
  split; [cbn; exact Hm|].
  intros j Hj. unfold rest_of in Hj. cbn in Hj. rewrite map_app, <- app_assoc in Hj.
  apply in_app_or in Hj as [Hj|Hj]; [right; unfold rest_of; cbn; rewrite app_nil_r; apply in_or_app; left; exact Hj|].
  left. apply items_parts. right; left. unfold rest_of.
  apply in_app_or in Hj as [Hj|Hj].
  - apply in_or_app; left. apply in_map_iff in Hj as (u & <- & Hu). apply in_map.
    unfold without in Hu. apply in_app_or in Hu as [Hu|Hu].
    + rewrite <- (firstn_skipn i (tasks s)). apply in_or_app. now left.
    + rewrite <- (firstn_skipn (S i) (tasks s)). apply in_or_app. now right.
  - apply in_or_app; right. exact Hj.
Qed.

(* A step that adds a task, a group and a waiter in front of each keeps
   two steps alike. *)
Lemma rest_of_opened y u h w f m j : In j (rest_of y) ->
  In j (rest_of (State (u :: tasks y) (h :: groups y) (w :: awaiting y) (choices y) (aside y) (verdicts y) (conflicts y) f m)).
Proof.
  unfold rest_of; cbn. intros Hj. right.
  apply in_app_or in Hj as [Hj|Hj]; [apply in_or_app; now left|].
  apply in_or_app; right. now right.
Qed.

Lemma steps_alike_opened s x y u h w f1 f2 : steps_alike s x y ->
  steps_alike s (State (u :: tasks x) (h :: groups x) (w :: awaiting x) (choices x) (aside x) (verdicts x) (conflicts x) f1 (mode_of x))
                (State (u :: tasks y) (h :: groups y) (w :: awaiting y) (choices y) (aside y) (verdicts y) (conflicts y) f2 (mode_of y)).
Proof.
  intros (G & C & M & R). split; [cbn; congruence|]. split; [exact C|]. split; [exact M|].
  intros j Hj.
  assert (Hx : j = ITask u \/ j = IWaiter w \/ In j (rest_of x)).
  { unfold rest_of in Hj |- *. cbn in Hj. destruct Hj as [<-|Hj]; [now left|].
    apply in_app_or in Hj as [Hj|Hj]; [right; right; apply in_or_app; now left|].
    destruct Hj as [<-|Hj]; [now right; left|]. right; right. apply in_or_app. now right. }
  destruct Hx as [->|[->|Hx]].
  - right. unfold rest_of. now left.
  - right. unfold rest_of. cbn. right. apply in_or_app. right. now left.
  - destruct (R j Hx) as [Hs|Hy]; [now left|]. right. now apply rest_of_opened.
Qed.

Lemma steps_alike_attempted s i t body k : wf L s -> mode_of s = Running -> nth_error (tasks s) i = Some t ->
  steps_alike s (attempted L s i t body k) (attempted L (with_tasks (state_of (items_of s)) [t]) 0 t body k).
Proof.
  intros Hwf Hm Ht. unfold attempted. cbv zeta.
  rewrite (frame_kind_groups s (with_tasks (state_of (items_of s)) [t])) by (cbn; symmetry; now apply groups_back).
  apply steps_alike_opened. now apply steps_alike_start.
Qed.
End Heads.

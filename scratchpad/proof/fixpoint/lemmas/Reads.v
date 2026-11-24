(* What the verbs that read and make are proved from.

   - A step of `AtLeast`, `FinalValue`, `Bound` or `Require` only replaces
     its task, so it keeps what the state held where the end of a step
     does (`ends_grow`).
   - A step of `Ask`, `Require`, `MakeHole`, `MakeDecided` or `Post` is
     taken wherever its group has not failed, so it rises with any
     information.
   - A well-formed state is read back from its items, but its tasks
     (`state_of_items`), so each of these verbs steps alike on the state
     and on what it holds, the task alone (`steps_alike`), and reads only
     the state's items (`local_of_alike`).
   - A step of `MakeHole`, `MakeDecided`, `Post` or `Ask` keeps every item
     of the state but its task, and no two groups of one name
     (`grows_of_kept`): an edit keeps the group's name and items, and a
     round's group is fresh (`opened_fresh`). *)
From Stdlib Require Import List Bool PeanoNat.
From Proof Require Import Engine fixpoint.Information fixpoint.Ends fixpoint.lemmas.Foundations.
Import ListNotations.

(* ------------------------------------------------------------ a task replaced *)

Lemma skipn_at {A} (l : list A) i (t : A) : nth_error l i = Some t -> skipn i l = t :: skipn (S i) l.
Proof.
  revert l. induction i as [|i IH]; intros [|a l] H; simpl in *; try discriminate.
  - now injection H as ->.
  - now apply IH.
Qed.

(* Every other task stays where one is taken out. *)
Lemma in_without {A} (l : list A) i (t u : A) : nth_error l i = Some t -> In u l -> u <> t -> In u (without i l).
Proof.
  intros Ht Hu Hne. unfold without.
  rewrite <- (firstn_skipn i l), (skipn_at l i t Ht) in Hu.
  apply in_app_or in Hu as [Hu|[Hu|Hu]]; [now apply in_or_app; left| congruence | now apply in_or_app; right].
Qed.

Section Reads.
Variable L : language.

(* What a state holds, but the task replaced, a state that replaces it holds. *)
Lemma items_replace s i t ts j :
  nth_error (tasks s) i = Some t -> In j (items_of s) -> j <> ITask t -> In j (items_of (replace s i ts)).
Proof.
  intros Ht Hj Hne. unfold items_of, replace, with_tasks in *; simpl in *.
  apply in_app_or in Hj as [Hj|Hj]; apply in_or_app; [now left|right].
  apply in_app_or in Hj as [Hj|Hj]; apply in_or_app; [left|now right].
  apply in_map_iff in Hj as (u & <- & Hu). apply in_map. apply in_or_app; right.
  apply (in_without _ _ t); [assumption|assumption|congruence].
Qed.

(* A verb whose step only replaces its task keeps what the state held. *)
Lemma grows_of_replace (P : prog -> Prop) :
  (forall s i t s', P (program t) -> step_task L s i t = Some s' -> exists ts, s' = replace s i ts) ->
  ends_grow L -> grows L P.
Proof.
  intros Hrep Hends s i t s' Hl _ Hwf Ht Hp Hs _ j Hj Hne.
  destruct (Hrep _ _ _ _ Hp Hs) as (ts & ->).
  apply Hends; [assumption | exact (wf_names_apart L s Hwf) | now apply (items_replace _ _ t)].
Qed.

(* Whether a group has failed reads the groups alone. *)
Lemma failed_at_groups s1 s2 g : groups s1 = groups s2 -> failed_at s1 g = failed_at s2 g.
Proof.
  intros E. unfold failed_at, chain, find_group. rewrite E.
  assert (Hc : forall n g, climb n s1 g = climb n s2 g).
  { intros n; induction n as [|n IH]; intros g'; simpl; [reflexivity|].
    unfold up_of, find_group. rewrite E, IH. reflexivity. }
  now rewrite Hc.
Qed.

(* A verb taken wherever its group has not failed rises. *)
Lemma rises_of_unread (P : prog -> Prop) :
  (forall s i t, P (program t) -> failed_at s (group_of t) = false -> step_task L s i t <> None) -> rises L P.
Proof.
  intros Hstep I J t s' _ Hp _ Hf _ _ _ _.
  destruct (step_task L (with_tasks (state_of J) [t]) 0 t) as [s''|] eqn:E; [now exists s''|].
  exfalso. apply (Hstep (with_tasks (state_of J) [t]) 0 t Hp); [rewrite (failed_at_groups _ (state_of J)); [exact Hf|reflexivity]|exact E].
Qed.

(* A read that answers replaces its task by the one reading on. *)
Lemma read_replaces s i t s' :
  (exists f v k, program t = AtLeast f v k) \/ (exists f k, program t = FinalValue f k) \/ (exists x k, program t = Bound x k) ->
  step_task L s i t = Some s' -> exists ts, s' = replace s i ts.
Proof.
  intros Hp Hs. unfold step_task in Hs. destruct (failed_at s (group_of t)); [discriminate|].
  destruct Hp as [(f & v & k & Hp)|[(f & k & Hp)|(x & k & Hp)]]; rewrite Hp in Hs;
    destruct (read L s t) as [[p from]|]; try discriminate; injection Hs as <-; eauto.
Qed.
End Reads.

(* Each of these steps wherever its group has not failed. *)
Ltac taken Hp Hf := unfold step_task; rewrite Hf, Hp;
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; discriminate.

(* ------------------------------------------------------------ a state read back from its items *)

Definition picks {A} (pick : item -> option A) (I : list item) : list A :=
  flat_map (fun i => match pick i with Some a => [a] | None => [] end) I.

Lemma picks_app {A} (pick : item -> option A) I J : picks pick (I ++ J) = picks pick I ++ picks pick J.
Proof. apply flat_map_app. Qed.

Lemma picks_map {A B} (pick : item -> option A) (f : B -> item) l :
  picks pick (map f l) = flat_map (fun x => match pick (f x) with Some a => [a] | None => [] end) l.
Proof. unfold picks. induction l; simpl; [reflexivity|]. now rewrite IHl. Qed.

Lemma flat_map_none {A B} (f : A -> list B) l : (forall x, f x = []) -> flat_map f l = [].
Proof. intros H; induction l; simpl; [reflexivity|]. now rewrite H, IHl. Qed.

Lemma flat_map_one {A} (f : A -> list A) l : (forall x, f x = [x]) -> flat_map f l = l.
Proof. intros H; induction l; simpl; [reflexivity|]. now rewrite H, IHl. Qed.

Lemma same_path_true a b : same_path a b = true -> a = b.
Proof.
  revert b; induction a as [|x a IH]; intros [|y b]; simpl; try discriminate; [reflexivity|].
  rewrite andb_true_iff, Nat.eqb_eq; intros [-> H]; now rewrite (IH b H).
Qed.

Lemma same_path_refl a : same_path a a = true.
Proof. induction a; simpl; [reflexivity|]. now rewrite Nat.eqb_refl. Qed.

Lemma flat_map_none_in {A B} (f : A -> list B) l : (forall x, In x l -> f x = []) -> flat_map f l = [].
Proof. intros H; induction l; simpl; [reflexivity|]. rewrite H by (simpl; auto). rewrite IHl; [reflexivity|]. intros; apply H; simpl; auto. Qed.

Lemma existsb_false_in {A} (f : A -> bool) l x : existsb f l = false -> In x l -> f x = false.
Proof. intros H Hx. destruct (f x) eqn:E; [|reflexivity]. rewrite <- H; symmetry; apply existsb_exists; eauto. Qed.

(* Over groups of distinct names, what each group gives where it is the one
   named, and nothing else. *)
Lemma unique_named {A} (F : group -> list A) gs h :
  distinct_paths (map gid gs) = true -> In h gs ->
  flat_map (fun h' => if same_path (gid h) (gid h') then F h' else []) gs = F h.
Proof.
  induction gs as [|h1 gs IH]; simpl; [contradiction|].
  rewrite andb_true_iff, negb_true_iff; intros [Hn Hd] [<-|Hin].
  - rewrite same_path_refl, flat_map_none_in, app_nil_r; [reflexivity|].
    intros h' Hh'. rewrite (existsb_false_in _ _ (gid h') Hn); [reflexivity|now apply in_map].
  - destruct (same_path (gid h) (gid h1)) eqn:E.
    + apply same_path_true in E. exfalso.
      pose proof (existsb_false_in _ _ (gid h) Hn) as X. rewrite <- E, same_path_refl in X.
      discriminate X. now apply in_map.
    + simpl. now apply IH.
Qed.

Lemma picks_cons {A} (pick : item -> option A) i I :
  picks pick (i :: I) = match pick i with Some a => [a] | None => [] end ++ picks pick I.
Proof. reflexivity. Qed.

Lemma picks_flat_map {A B} (pick : item -> option A) (f : B -> list item) l :
  picks pick (flat_map f l) = flat_map (fun x => picks pick (f x)) l.
Proof. induction l; simpl; [reflexivity|]. now rewrite picks_app, IHl. Qed.

(* What the items of a state give a pick that sees only the items of groups. *)
Lemma picks_items {A} (p : item -> option A) s :
  (forall t, p (ITask t) = None) -> (forall w, p (IWaiter w) = None) -> (forall c, p (IChoice c) = None) ->
  (forall b r, p (IVerdict b r) = None) -> (forall e, p (IAside e) = None) -> (forall c, p (IConflict c) = None) ->
  picks p (items_of s) = flat_map (fun h => picks p (group_items h)) (groups s).
Proof.
  intros H1 H2 H3 H4 H5 H6. unfold items_of. rewrite !picks_app, !picks_map.
  rewrite (flat_map_none _ (tasks s)), (flat_map_none _ (awaiting s)), (flat_map_none _ (choices s)),
    (flat_map_none _ (verdicts s)), (flat_map_none _ (aside s)), (flat_map_none _ (conflicts s))
    by (intros; simpl; now rewrite ?H1, ?H2, ?H3, ?H4, ?H5, ?H6).
  rewrite !app_nil_r. apply picks_flat_map.
Qed.

(* The picks `group_from` makes, named. *)
Definition pick_fact g i := match i with IFact g' f v => if same_path g g' then Some (f, v) else None | _ => None end.
Definition pick_equality g i := match i with IEquality g' e => if same_path g g' then Some e else None | _ => None end.
Definition pick_made g i := match i with IMade g' x => if same_path g g' then Some x else None | _ => None end.
Definition pick_posted g i := match i with IPosted g' a => if same_path g g' then Some a else None | _ => None end.
Definition pick_main g i := match i with IMain g' o e => if same_path g g' then Some (o, e) else None | _ => None end.
Definition pick_frozen g i := match i with IFrozen g' x v => if same_path g g' then Some (x, v) else None | _ => None end.
Definition pick_head_read g i := match i with IHeadRead g' x => if same_path g g' then Some x else None | _ => None end.
Definition pick_conflicting g i := match i with IConflicting g' x => if same_path g g' then Some x else None | _ => None end.
Definition pick_mark g i := match i with IMark g' x => if same_path g g' then Some x else None | _ => None end.

Lemma group_from_picks I g up k a :
  group_from I g up k a =
  Group g up k a (picks (pick_fact g) I) (picks (pick_equality g) I) (picks (pick_made g) I) (picks (pick_posted g) I)
        (option_map fst (hd_error (picks (pick_main g) I)))
        (match hd_error (picks (pick_main g) I) with Some (_, e) => e | None => [] end)
        (picks (pick_frozen g) I) (picks (pick_head_read g) I) (picks (pick_conflicting g) I) (picks (pick_mark g) I).
Proof. reflexivity. Qed.

Lemma flat_map_nil {A B} (l : list A) : flat_map (fun _ => @nil B) l = [].
Proof. now apply flat_map_none. Qed.

Ltac one_group := unfold group_items; rewrite !picks_cons, !picks_app, !picks_map; simpl;
  destruct (same_path _ _); destruct (main _); simpl; rewrite ?flat_map_nil;
  try (rewrite flat_map_one by (intros []; reflexivity)); rewrite ?app_nil_r; try reflexivity.

Lemma pick_fact_group g h : picks (pick_fact g) (group_items h) = if same_path g (gid h) then facts h else [].
Proof. one_group. Qed.
Lemma pick_equality_group g h : picks (pick_equality g) (group_items h) = if same_path g (gid h) then equations h else [].
Proof. one_group. Qed.
Lemma pick_made_group g h : picks (pick_made g) (group_items h) = if same_path g (gid h) then made h else [].
Proof. one_group. Qed.
Lemma pick_posted_group g h : picks (pick_posted g) (group_items h) = if same_path g (gid h) then posted h else [].
Proof. one_group. Qed.
Lemma pick_frozen_group g h : picks (pick_frozen g) (group_items h) = if same_path g (gid h) then frozen h else [].
Proof. one_group. Qed.
Lemma pick_head_read_group g h : picks (pick_head_read g) (group_items h) = if same_path g (gid h) then heads_read h else [].
Proof. one_group. Qed.
Lemma pick_conflicting_group g h : picks (pick_conflicting g) (group_items h) = if same_path g (gid h) then conflicting h else [].
Proof. one_group. Qed.
Lemma pick_mark_group g h : picks (pick_mark g) (group_items h) = if same_path g (gid h) then kept_makers h else [].
Proof. one_group. Qed.
Lemma pick_main_group g h : picks (pick_main g) (group_items h) =
  if same_path g (gid h) then match main h with Some o => [(o, ends h)] | None => [] end else [].
Proof.
  unfold group_items; rewrite !picks_cons, !picks_app, !picks_map; simpl.
  destruct (main h); simpl; destruct (same_path g (gid h)); simpl; rewrite ?flat_map_nil; reflexivity.
Qed.

Section RoundTrip.
Variable L : language.

(* A field of a group, read back from the items of a state whose groups
   have distinct names. *)
Lemma field_back {A} (p : list nat -> item -> option A) (F : group -> list A) s h :
  names_apart s -> In h (groups s) ->
  (forall g h', picks (p g) (group_items h') = if same_path g (gid h') then F h' else []) ->
  (forall g t, p g (ITask t) = None) -> (forall g w, p g (IWaiter w) = None) -> (forall g c, p g (IChoice c) = None) ->
  (forall g b r, p g (IVerdict b r) = None) -> (forall g e, p g (IAside e) = None) -> (forall g c, p g (IConflict c) = None) ->
  picks (p (gid h)) (items_of s) = F h.
Proof.
  intros Hn Hh HF H1 H2 H3 H4 H5 H6. rewrite picks_items by auto.
  erewrite flat_map_ext by (intros; apply HF). now apply unique_named.
Qed.

Ltac field := apply field_back; try assumption; first [intros ? ?; apply pick_fact_group | intros ? ?; apply pick_equality_group
  | intros ? ?; apply pick_made_group | intros ? ?; apply pick_posted_group | intros ? ?; apply pick_frozen_group
  | intros ? ?; apply pick_head_read_group | intros ? ?; apply pick_conflicting_group | intros ? ?; apply pick_mark_group
  | intros ? ?; apply pick_main_group | reflexivity | intros; reflexivity].

(* Each group of a well-formed state is read back from its items. *)
Lemma group_from_items s h : wf L s -> In h (groups s) ->
  group_from (items_of s) (gid h) (up h) (kind_of_group h) (opened_at h) = h.
Proof.
  intros Hwf Hh. pose proof (wf_names_apart L s Hwf) as Hn.
  rewrite group_from_picks.
  rewrite (field_back pick_fact facts), (field_back pick_equality equations), (field_back pick_made made),
    (field_back pick_posted posted), (field_back pick_frozen frozen), (field_back pick_head_read heads_read),
    (field_back pick_conflicting conflicting), (field_back pick_mark kept_makers),
    (field_back pick_main (fun h => match main h with Some o => [(o, ends h)] | None => [] end));
    try assumption; try (intros; reflexivity);
    try (intros ? ?; first [apply pick_fact_group | apply pick_equality_group | apply pick_made_group | apply pick_posted_group
      | apply pick_frozen_group | apply pick_head_read_group | apply pick_conflicting_group | apply pick_mark_group | apply pick_main_group]).
  pose proof (wf_ends_after_main L s Hwf) as He. unfold ends_after_main in He.
  rewrite forallb_forall in He. specialize (He h Hh).
  destruct h as [g u k a fs es ms ps [o|] e z r c m]; simpl in *; [reflexivity|].
  destruct e; [reflexivity|discriminate].
Qed.

Lemma flat_map_one_in {A} (f : A -> list A) l : (forall x, In x l -> f x = [x]) -> flat_map f l = l.
Proof. intros H; induction l; simpl; [reflexivity|]. rewrite H by (simpl; auto). rewrite IHl; [reflexivity|]. intros; apply H; simpl; auto. Qed.

(* A pick that sees no item of a group but the group gives the group alone. *)
Lemma picks_no_group {A} (p : item -> option A) h :
  (forall g f v, p (IFact g f v) = None) -> (forall g e, p (IEquality g e) = None) ->
  (forall g x, p (IMade g x) = None) -> (forall g a, p (IPosted g a) = None) -> (forall g o e, p (IMain g o e) = None) ->
  (forall g x v, p (IFrozen g x v) = None) -> (forall g x, p (IHeadRead g x) = None) -> (forall g x, p (IConflicting g x) = None) ->
  (forall g x, p (IMark g x) = None) ->
  picks p (group_items h) = match p (IGroup (gid h) (up h) (kind_of_group h) (opened_at h)) with Some a => [a] | None => [] end.
Proof.
  intros H0 H1 H2 H3 H4 H5 H6 H7 H8. unfold group_items; rewrite !picks_cons, !picks_app, !picks_map.
  destruct (main h); simpl; rewrite ?H4;
  rewrite (flat_map_none _ (facts h)), (flat_map_none _ (equations h)), (flat_map_none _ (made h)), (flat_map_none _ (posted h)),
    (flat_map_none _ (frozen h)), (flat_map_none _ (heads_read h)), (flat_map_none _ (conflicting h)), (flat_map_none _ (kept_makers h))
    by (intros; rewrite ?H0, ?H1, ?H2, ?H3, ?H5, ?H6, ?H7, ?H8; reflexivity); now rewrite ?app_nil_r.
Qed.

(* A well-formed state is read back from its items, but its tasks, its
   fault and its mode. *)
Lemma state_of_items s : wf L s ->
  groups (state_of (items_of s)) = groups s /\ awaiting (state_of (items_of s)) = awaiting s /\
  choices (state_of (items_of s)) = choices s /\ aside (state_of (items_of s)) = aside s /\
  verdicts (state_of (items_of s)) = verdicts s /\ conflicts (state_of (items_of s)) = conflicts s.
Proof.
  intros Hwf.
  change (groups (state_of (items_of s))) with
    (picks (fun i => match i with IGroup g up k a => Some (group_from (items_of s) g up k a) | _ => None end) (items_of s)).
  split.
  { rewrite picks_items by reflexivity.
    apply flat_map_one_in. intros h Hh. rewrite picks_no_group by reflexivity.
    now rewrite (group_from_items s h Hwf Hh). }
  Ltac list_back pick :=
    match goal with |- ?l (state_of (items_of ?s)) = _ => change (l (state_of (items_of s))) with (picks pick (items_of s)) end;
    unfold items_of; rewrite !picks_app, picks_flat_map, !picks_map;
    rewrite (flat_map_none (fun h => picks _ (group_items h))) by (intros; now rewrite picks_no_group);
    simpl; rewrite ?flat_map_nil;
    try (rewrite flat_map_one by (intros []; reflexivity)); try (rewrite flat_map_one by reflexivity);
    rewrite ?app_nil_r; reflexivity.
  split; [list_back (fun i => match i with IWaiter w => Some w | _ => None end)|].
  split; [list_back (fun i => match i with IChoice c => Some c | _ => None end)|].
  split; [list_back (fun i => match i with IAside e => Some e | _ => None end)|].
  split; [list_back (fun i => match i with IVerdict b r => Some (b, r) | _ => None end)|].
  list_back (fun i => match i with IConflict c => Some c | _ => None end).
Qed.
End RoundTrip.

Section Alike.
Variable L : language.

(* Two states that hold the same but their tasks and their fault. *)
Definition same_but_tasks (a b : state) : Prop :=
  groups a = groups b /\ awaiting a = awaiting b /\ choices a = choices b /\ aside a = aside b /\
  verdicts a = verdicts b /\ conflicts a = conflicts b /\ mode_of a = mode_of b.

Lemma read_alike s1 s2 t : same_but_tasks s1 s2 -> read L s1 t = read L s2 t.
Proof.
  intros (G & _ & _ & _ & V & _ & M). unfold read.
  destruct (program t); try reflexivity; unfold seen, held, gone, conflicting_in, decision_of, class_head, heads_of, class_values;
    rewrite ?(chain_groups _ _ _ G), ?(store_at_groups _ _ _ G), ?(class_of_groups _ _ _ _ G);
    try (erewrite existsb_ext; [|intros; rewrite (chain_groups _ _ _ G); reflexivity]);
    destruct s1, s2; cbn in *; subst; reflexivity.
Qed.

(* The rebuilt state a task steps on alone, beside the state. *)
Lemma alone_alike s t : wf L s -> mode_of s = Running ->
  same_but_tasks s (with_tasks (state_of (items_of s)) [t]) /\ tasks (with_tasks (state_of (items_of s)) [t]) = [t].
Proof.
  intros Hwf Hm. destruct (state_of_items L s Hwf) as (G & W & C & X & V & K).
  split; [|reflexivity]. unfold same_but_tasks.
  split; [exact (eq_sym G)|]. split; [exact (eq_sym W)|]. split; [exact (eq_sym C)|].
  split; [exact (eq_sym X)|]. split; [exact (eq_sym V)|]. split; [exact (eq_sym K)|]. exact Hm.
Qed.

Lemma replace_alike a b i j ts : same_but_tasks a b -> same_but_tasks (replace a i ts) (replace b j ts).
Proof. intros H; destruct a, b; exact H. Qed.

Lemma edit_group_same a b g e : same_but_tasks a b ->
  same_but_tasks (edit_group a g e) (edit_group b g e) /\ tasks (edit_group a g e) = tasks a /\ tasks (edit_group b g e) = tasks b.
Proof.
  intros H. destruct a, b. destruct H as (G & H). cbn in G; subst.
  unfold edit_group, find_group, set_group, with_groups; cbn.
  destruct (find _ _); repeat split; apply H.
Qed.
End Alike.

Lemma in_of_without {A} (l : list A) i u : In u (without i l) -> In u l.
Proof.
  unfold without. revert i; induction l as [|a l IH]; intros [|i]; simpl; auto.
  intros [H|H]; [now left|right; exact (IH i H)].
Qed.

Section Local.
Variable L : language.

Lemma tasks_replace_alone A t i ts : tasks A = [t] -> i = 0 -> tasks (replace A i ts) = ts.
Proof. intros H ->. unfold replace, with_tasks; cbn. rewrite H; cbn. apply app_nil_r. Qed.

(* A verb whose step on a state and on what it holds, beside the task
   alone, ends alike but the tasks it leaves, reads only what the state
   holds. *)
Definition steps_alike (P : prog -> Prop) : Prop :=
  forall s i t s' A, mode_of s = Running -> nth_error (tasks s) i = Some t -> P (program t) ->
    same_but_tasks s A -> tasks A = [t] -> step_task L s i t = Some s' ->
    exists s'' new, step_task L A 0 t = Some s'' /\ same_but_tasks s' s'' /\
      tasks s' = new ++ without i (tasks s) /\ tasks s'' = new.

Lemma local_of_alike P : steps_alike P -> local L P.
Proof.
  intros Hal s i t s' Hl Hm Hwf Ht Hp Hs.
  destruct (alone_alike L s t Hwf Hm) as [HA TA].
  destruct (Hal s i t s' _ Hm Ht Hp HA TA Hs) as (s'' & new & Hs'' & (G & W & C & X & V & K & M) & T1 & T2).
  exists s''; split; [exact Hs''|].
  destruct (ends_read_groups_holds L s' s'' G K M) as (G' & K' & T1' & W1 & C1 & X1 & V1 & _).
  destruct (ends_read_groups_holds L s'' s' (eq_sym G) (eq_sym K) (eq_sym M)) as (_ & _ & T2' & W2 & C2 & X2 & V2 & _).
  intros j Hj. unfold items_of in Hj |- *.
  rewrite G', T1', W1, C1, X1, V1, K' in Hj. rewrite T2', W2, C2, X2, V2.
  rewrite <- W, <- C, <- X, <- V.
  apply in_app_or in Hj as [Hj|Hj]; [right; now apply in_or_app; left|].
  apply in_app_or in Hj as [Hj|Hj].
  - apply in_map_iff in Hj as (u & <- & Hu). rewrite T1 in Hu. apply in_app_or in Hu as [Hu|Hu].
    + right. apply in_or_app; right; apply in_or_app; left. apply in_map. now rewrite T2.
    + left. apply in_or_app; right; apply in_or_app; left. apply in_map. exact (in_of_without _ _ _ Hu).
  - right. apply in_or_app; right; apply in_or_app; right. exact Hj.
Qed.

Lemma same_sym a b : same_but_tasks a b -> same_but_tasks b a.
Proof. intros (G & W & C & X & V & K & M); repeat split; symmetry; assumption. Qed.

Lemma failed_alike s A g : same_but_tasks s A -> failed_at A g = failed_at s g.
Proof. intros H; symmetry; apply failed_at_of_groups, H. Qed.

Lemma reading_alike s A t p from : same_but_tasks s A -> reading A t p from = reading s t p from.
Proof. intros (_ & _ & _ & _ & _ & _ & M). unfold reading, kept_sources. now rewrite M. Qed.

Lemma reads_alike : steps_alike (fun p => (exists f v k, p = AtLeast f v k) \/ (exists f k, p = FinalValue f k) \/ (exists x k, p = Bound x k)).
Proof.
  intros s i t s' A Hm Ht Hp HA TA Hs. unfold step_task in Hs |- *. rewrite (failed_alike s A _ HA).
  destruct (failed_at s (group_of t)); [discriminate|]. rewrite (read_alike L A s t (same_sym _ _ HA)).
  assert (E : exists p from, read L s t = Some (p, from) /\ s' = replace s i [reading s t p from] /\
                 match program t with AtLeast _ _ _ | FinalValue _ _ | Bound _ _ => True | _ => False end).
  { destruct Hp as [(f & v & k & Hp)|[(f & k & Hp)|(x & k & Hp)]]; rewrite Hp in Hs |- *;
      destruct (read L s t) as [[p from]|]; try discriminate; injection Hs as <-; eauto. }
  destruct E as (p & from & Hr & -> & Hk).
  exists (replace A 0 [reading s t p from]), [reading s t p from].
  split; [destruct (program t); try contradiction; rewrite Hr, (reading_alike s A t p from HA); reflexivity|].
  split; [now apply replace_alike|]. split; [reflexivity|exact (tasks_replace_alone A t 0 _ TA eq_refl)].
Qed.

Ltac open_step HA Hs Hp := unfold step_task in Hs |- *; rewrite (failed_alike _ _ _ HA);
  destruct (failed_at _ _); [discriminate|]; rewrite Hp in Hs |- *.

Lemma require_alike : steps_alike (fun p => exists q a k, p = Require q a k).
Proof.
  intros s i t s' A Hm Ht (q & a & k & Hp) HA TA Hs. open_step HA Hs Hp. injection Hs as <-.
  eexists; eexists; split; [reflexivity|]. split; [now apply replace_alike|].
  split; [reflexivity|exact (tasks_replace_alone A t 0 _ TA eq_refl)].
Qed.

(* A step that edits the task's group, then replaces the task. *)
Lemma edited_alike s A i t g e ts : same_but_tasks s A -> tasks A = [t] ->
  same_but_tasks (replace (edit_group s g e) i ts) (replace (edit_group A g e) 0 ts) /\
  tasks (replace (edit_group s g e) i ts) = ts ++ without i (tasks s) /\ tasks (replace (edit_group A g e) 0 ts) = ts.
Proof.
  intros HA TA. destruct (edit_group_same s A g e HA) as (H & T1 & T2).
  split; [now apply replace_alike|]. split.
  - unfold replace, with_tasks; cbn. now rewrite T1.
  - apply (tasks_replace_alone _ t); [now rewrite T2|reflexivity].
Qed.

Lemma make_hole_alike : steps_alike (fun p => exists w k, p = MakeHole w k).
Proof.
  intros s i t s' A Hm Ht (w & k & Hp) HA TA Hs. open_step HA Hs Hp. injection Hs as <-.
  unfold made_in. edestruct (edited_alike s A i t) as (H & T1 & T2); [exact HA|exact TA|].
  eexists; eexists; split; [reflexivity|]. split; [exact H|]. split; [exact T1|exact T2].
Qed.

Lemma make_decided_alike : steps_alike (fun p => exists w k, p = MakeDecided w k).
Proof.
  intros s i t s' A Hm Ht (w & k & Hp) HA TA Hs. open_step HA Hs Hp. injection Hs as <-.
  unfold made_in. edestruct (edited_alike s A i t) as (H & T1 & T2); [exact HA|exact TA|].
  eexists; eexists; split; [reflexivity|]. split; [exact H|]. split; [exact T1|exact T2].
Qed.

Lemma post_alike : steps_alike (fun p => exists a k, p = Post a k).
Proof.
  intros s i t s' A Hm Ht (a & k & Hp) HA TA Hs. open_step HA Hs Hp.
  rewrite (posted_around_groups A s _ _ (proj1 (same_sym _ _ HA))).
  destruct (posted_around s (group_of t) (Performed a)).
  - injection Hs as <-. eexists; eexists; split; [reflexivity|]. split; [now apply replace_alike|].
    split; [reflexivity|exact (tasks_replace_alone A t 0 _ TA eq_refl)].
  - unfold posting in *. destruct (Nat.eqb (stage L a) 0); injection Hs as <-.
    + edestruct (edited_alike s A i t) as (H & T1 & T2); [exact HA|exact TA|].
      eexists; eexists; split; [reflexivity|]. split; [exact H|]. split; [exact T1|exact T2].
    + edestruct (edited_alike s A i t) as (H & T1 & T2); [exact HA|exact TA|].
      eexists; eexists; split; [reflexivity|].
      destruct H as (G & W & C & X & V & K & M).
      split; [|split; [exact T1|exact T2]].
      unfold with_choices; repeat split; cbn; try assumption.
      f_equal; exact C.
Qed.

Lemma steps_alike_narrower (P Q : prog -> Prop) : (forall p, P p -> Q p) -> steps_alike Q -> steps_alike P.
Proof. intros H HQ s i t s' A Hm Ht Hp. apply HQ; auto. Qed.

Lemma ask_alike : steps_alike (fun p => exists q k, p = Ask q k).
Proof.
  intros s i t s' A Hm Ht (q & k & Hp) HA TA Hs. open_step HA Hs Hp. injection Hs as <-.
  unfold enter_rule. destruct (assoc question_eqb (asked t) q) as [[a|]|]; [| |destruct (assumption L q) as [x|]].
  1,2,4: eexists; eexists; split; [reflexivity|]; split; [now apply replace_alike|];
    split; [reflexivity|exact (tasks_replace_alone A t 0 _ TA eq_refl)].
  eexists; eexists (_ :: []); split; [reflexivity|].
  destruct HA as (G & W & C & X & V & K & M).
  split; [unfold same_but_tasks; cbn; repeat split; first [f_equal; assumption | assumption]|].
  split; cbn; [reflexivity|]. rewrite TA; reflexivity.
Qed.
End Local.

(* ------------------------------------------------------------ a step that keeps every item *)

Lemma distinct_one (gs : list group) x h :
  distinct_paths (map gid gs) = true -> In x gs -> In h gs -> same_path (gid x) (gid h) = true -> x = h.
Proof.
  induction gs as [|a gs IH]; simpl; [contradiction|].
  rewrite andb_true_iff, negb_true_iff; intros [Hn Hd] Hx Hh E.
  destruct Hx as [<-|Hx], Hh as [<-|Hh]; auto.
  - apply same_path_true in E. exfalso. pose proof (existsb_false_in _ _ (gid h) Hn ltac:(now apply in_map)) as X.
    rewrite <- E, same_path_refl in X. discriminate X.
  - apply same_path_true in E. exfalso. pose proof (existsb_false_in _ _ (gid x) Hn ltac:(now apply in_map)) as X.
    rewrite E, same_path_refl in X. discriminate X.
Qed.

Lemma tasks_edit_group s g e : tasks (edit_group s g e) = tasks s.
Proof. unfold edit_group; destruct (find_group s g); reflexivity. Qed.

Section Grows.
Variable L : language.

(* An edit of a group that keeps its name and every item it held keeps
   every item of the state, and the names apart. *)
Lemma edit_keeps s g e :
  names_apart s -> (forall h, gid (e h) = gid h) ->
  (forall h j, In j (group_items h) -> In j (group_items (e h))) ->
  names_apart (edit_group s g e) /\ forall j, In j (items_of s) -> In j (items_of (edit_group s g e)).
Proof.
  intros Hn Hg Hk. unfold edit_group.
  destruct (find_group s g) as [h|] eqn:F; [|split; auto].
  assert (Hh : In h (groups s)) by (apply (find_some _ _ F)).
  unfold set_group, with_groups, names_apart, items_of in *; cbn. rewrite Hg.
  split.
  - rewrite map_map. erewrite map_ext_in; [exact Hn|]. intros x Hx; cbn.
    destruct (same_path (gid x) (gid h)) eqn:E; [|reflexivity].
    rewrite (distinct_one _ x h Hn Hx Hh E). apply Hg.
  - intros j Hj. apply in_app_or in Hj as [Hj|Hj]; apply in_or_app; [left|now right].
    apply in_flat_map in Hj as (x & Hx & Hj). apply in_flat_map.
    destruct (same_path (gid x) (gid h)) eqn:E.
    + rewrite (distinct_one _ x h Hn Hx Hh E) in *. exists (e h). split; [apply in_map_iff; exists h; now rewrite same_path_refl|now apply Hk].
    + exists x. split; [apply in_map_iff; exists x; now rewrite E|exact Hj].
Qed.

(* A verb whose step keeps every item but its task, and the names apart,
   keeps what the state held. *)
Lemma grows_of_kept (P : prog -> Prop) :
  (forall s i t s', wf L s -> nth_error (tasks s) i = Some t -> P (program t) -> step_task L s i t = Some s' ->
     names_apart s' /\ forall j, In j (items_of s) -> j <> ITask t -> In j (items_of s')) ->
  ends_grow L -> grows L P.
Proof.
  intros Hk Hends s i t s' Hl _ Hwf Ht Hp Hs _ j Hj Hne.
  destruct (Hk s i t s' Hwf Ht Hp Hs) as [Hn Hi]. apply Hends; auto.
Qed.

Lemma made_in_keeps s g x : names_apart s ->
  names_apart (made_in s g x) /\ forall j, In j (items_of s) -> In j (items_of (made_in s g x)).
Proof.
  intros Hn. apply edit_keeps; [exact Hn| |].
  - intros h; destruct (existsb _ _); reflexivity.
  - intros h j Hj; destruct (existsb _ _); [exact Hj|].
    unfold group_items in *; cbn in *. rewrite !in_app_iff in *. cbn in *. rewrite ?in_app_iff in *. tauto.
Qed.

Lemma posting_keeps s g a : names_apart s ->
  names_apart (posting s g a) /\ forall j, In j (items_of s) -> In j (items_of (posting s g a)).
Proof.
  intros Hn. apply edit_keeps; [exact Hn|reflexivity|].
  intros h j Hj. unfold group_items in *; cbn in *. rewrite !in_app_iff in *. cbn in *. rewrite ?in_app_iff in *. tauto.
Qed.

Lemma names_apart_replace s i ts : names_apart (replace s i ts) = names_apart s.
Proof. reflexivity. Qed.

Lemma kept_replace s i t ts j : nth_error (tasks s) i = Some t -> In j (items_of s) -> j <> ITask t -> In j (items_of (replace s i ts)).
Proof. apply items_replace. Qed.

Lemma items_with_choice s c j : In j (items_of s) -> In j (items_of (with_choices s (c :: choices s))).
Proof.
  unfold items_of, with_choices; simpl. rewrite !in_app_iff. simpl. rewrite ?in_app_iff. tauto.
Qed.

Ltac step_open Hs Hp := unfold step_task in Hs; destruct (failed_at _ _); [discriminate|]; rewrite Hp in Hs.

Lemma make_hole_kept s i t s' : wf L s -> nth_error (tasks s) i = Some t -> (exists w k, program t = MakeHole w k) ->
  step_task L s i t = Some s' -> names_apart s' /\ forall j, In j (items_of s) -> j <> ITask t -> In j (items_of s').
Proof.
  intros Hwf Ht (w & k & Hp) Hs. step_open Hs Hp. injection Hs as <-.
  destruct (made_in_keeps s (group_of t) (Described (works_for t) (Opened w)) (wf_names_apart L s Hwf)) as [Hn Hk].
  split; [exact Hn|]. intros j Hj Hne. apply (items_replace _ _ t); [unfold made_in; now rewrite tasks_edit_group|now apply Hk|exact Hne].
Qed.

Lemma make_decided_kept s i t s' : wf L s -> nth_error (tasks s) i = Some t -> (exists w k, program t = MakeDecided w k) ->
  step_task L s i t = Some s' -> names_apart s' /\ forall j, In j (items_of s) -> j <> ITask t -> In j (items_of s').
Proof.
  intros Hwf Ht (w & k & Hp) Hs. step_open Hs Hp. injection Hs as <-.
  destruct (made_in_keeps s (group_of t) (decided_hole (DecidedHole (works_for t) w)) (wf_names_apart L s Hwf)) as [Hn Hk].
  split; [exact Hn|]. intros j Hj Hne. apply (items_replace _ _ t); [unfold made_in; now rewrite tasks_edit_group|now apply Hk|exact Hne].
Qed.

Lemma post_kept s i t s' : wf L s -> nth_error (tasks s) i = Some t -> (exists a k, program t = Post a k) ->
  step_task L s i t = Some s' -> names_apart s' /\ forall j, In j (items_of s) -> j <> ITask t -> In j (items_of s').
Proof.
  intros Hwf Ht (a & k & Hp) Hs. step_open Hs Hp. pose proof (wf_names_apart L s Hwf) as Hn0.
  destruct (posted_around s (group_of t) (Performed a)).
  { injection Hs as <-. split; [exact Hn0|]. intros j Hj Hne. now apply (items_replace _ _ t). }
  destruct (posting_keeps s (group_of t) (Performed a) Hn0) as [Hn Hk].
  assert (Ht' : nth_error (tasks (posting s (group_of t) (Performed a))) i = Some t) by (unfold posting; now rewrite tasks_edit_group).
  destruct (Nat.eqb (stage L a) 0); injection Hs as <-; (split; [exact Hn|]); intros j Hj Hne.
  - apply (items_replace _ _ t); [exact Ht'|now apply Hk|exact Hne].
  - apply (items_with_choice (replace (posting s (group_of t) (Performed a)) i [goes_on t k])). apply (items_replace _ _ t); [exact Ht'|now apply Hk|exact Hne].
Qed.

Lemma same_path_comm a b : same_path a b = same_path b a.
Proof.
  destruct (same_path a b) eqn:E, (same_path b a) eqn:F; auto.
  - apply same_path_true in E; subst. now rewrite same_path_refl in F.
  - apply same_path_true in F; subst. now rewrite same_path_refl in E.
Qed.

Lemma ask_kept s i t s' : wf L s -> nth_error (tasks s) i = Some t -> (exists q k, program t = Ask q k) ->
  step_task L s i t = Some s' -> names_apart s' /\ forall j, In j (items_of s) -> j <> ITask t -> In j (items_of s').
Proof.
  intros Hwf Ht (q & k & Hp) Hs. step_open Hs Hp. injection Hs as <-. pose proof (wf_names_apart L s Hwf) as Hn0.
  unfold enter_rule. destruct (assoc question_eqb (asked t) q) as [[a|]|]; [| |destruct (assumption L q) as [x|]].
  1,2,4: split; [exact Hn0|]; intros j Hj Hne; now apply (items_replace _ _ t).
  split.
  - (* the round's name is fresh *)
    pose proof (wf_opened_fresh L s Hwf) as Hf. unfold opened_fresh in Hf. rewrite forallb_forall in Hf.
    specialize (Hf t (nth_error_In _ _ Ht)). rewrite Hp in Hf. rewrite negb_true_iff in Hf.
    assert (Fresh : existsb (same_path (0 :: name t)) (map gid (groups s)) = false).
    { destruct (existsb (same_path (0 :: name t)) (map gid (groups s))) eqn:E; [|reflexivity]. exfalso.
      apply existsb_exists in E as (y & Hy & Ey). apply in_map_iff in Hy as (h & <- & Hh).
      pose proof (existsb_false_in _ _ h Hf Hh) as X. cbn [existsb] in X. rewrite same_path_comm, Ey in X. discriminate X. }
    unfold names_apart in *. change (distinct_paths ((0 :: name t) :: map gid (groups s)) = true).
    cbn [distinct_paths]. now rewrite Fresh, Hn0.
  - intros j Hj Hne. pose proof (items_replace s i t [] j Ht Hj Hne) as Hr.
    unfold items_of in Hr |- *; simpl in *. rewrite !in_app_iff in *; simpl in *. rewrite ?in_app_iff in *. simpl in *. rewrite ?in_app_iff in *. tauto.
Qed.
End Grows.

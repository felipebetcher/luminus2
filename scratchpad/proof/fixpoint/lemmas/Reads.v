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
     of the state but its task, no two groups of one name, every group
     failed, and the view of every group not failed, or more
     (`keeps_views`): an edit keeps a group's name, parent, layers and
     outcome and only adds to what was made and posted in it; a round's
     group is fresh and opens under a group of the state, so no chain of
     the state passes through it (`views_of_opened`). So what the state
     covers, the state after covers (`covered_kept`), and the verb grows
     where the end of a step does (`grows_of_views`).
   - A read by `AtLeast`, `FinalValue`, `Bound` or `HeadOf`, or a tell by
     `TellFact`, the less information takes, the more takes, where
     nothing on the less's chain of the task's group has failed in the
     more (`chain_unfailed`, a premise of `rises`): that chain is then the
     more's, each group on it of the same kind (`chains_same`,
     `kinds_same`), so the frame that takes a tell is the same
     (`takes_tell_rises`); each equality of the less's view is joined in
     the more's (`store_rises`); each layer of the less is covered in the
     more, the more is
     clash-free so `held` is the join of its layers (`fold_above`,
     `fold_below`), and a decision is covered by the same decision in its
     layer's view, which the more's view of the task's group reads, the
     decisions of one layer agreeing (`decision_somewhere`). Without the
     premise the statement is false (`rises_at_least_fails`,
     ReadsCounterexamples.v). *)
From Stdlib Require Import List Bool PeanoNat.
From Proof Require Import Engine fixpoint.Information fixpoint.Ends fixpoint.lemmas.Foundations fixpoint.lemmas.KeepsNone.
From Proof Require fixpoint.lemmas.Chains fixpoint.lemmas.Covering fixpoint.lemmas.Classes.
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

(* What a state held but the task replaced, a state that replaces it
   covers: the state covers each of its items (`covered_running`), and the
   state the step leaves holds them but the task. *)
Lemma covered_replace s i t ts j : laws L -> wf L s -> mode_of s = Running -> wf_clash_free L ->
  nth_error (tasks s) i = Some t -> In j (items_of s) -> j <> ITask t -> covered L (replace s i ts) j.
Proof.
  intros Hl Hwf Hm Hcf Ht Hj Hne.
  destruct j as [| u | | | | | | | | | | | | | | | |];
    try (apply covered_with_tasks; [intros ? E; discriminate E|]; apply (covered_running L s); [exact Hl|exact Hwf|exact Hm|now apply Hcf|exact Hj]).
  right. apply holds_task_in.
  pose proof (items_replace s i t ts (ITask u) Ht Hj Hne) as Hu.
  unfold items_of in Hu. apply in_app_or in Hu as [Hu|Hu]; [apply in_flat_map in Hu as (h & _ & Hh); exfalso;
    unfold group_items in Hh; destruct Hh as [E|Hh]; [discriminate E|];
    repeat (apply in_app_or in Hh as [Hh|Hh]); try (apply in_map_iff in Hh as (? & E & _); discriminate E);
    destruct (main h); [destruct Hh as [E|[]]; discriminate E|destruct Hh]|].
  apply in_app_or in Hu as [Hu|Hu]; [apply in_map_iff in Hu as (u' & E & Hu'); injection E as ->; exact Hu'|].
  repeat (apply in_app_or in Hu as [Hu|Hu]); apply in_map_iff in Hu as (? & E & _); discriminate E.
Qed.

(* A verb whose step only replaces its task keeps what the state held,
   where the end of a step keeps what is covered (`ends_grow`). *)
Lemma grows_of_replace (P : prog -> Prop) :
  (forall s i t s', P (program t) -> step_task L s i t = Some s' -> exists ts, s' = replace s i ts) ->
  ends_grow L -> wf_clash_free L -> grows L P.
Proof.
  intros Hrep Hends Hcf s i t s' Hl Hm Hwf Ht Hp Hs _ j Hj Hne.
  destruct (Hrep _ _ _ _ Hp Hs) as (ts & ->).
  apply Hends; [assumption | exact (wf_names_apart L s Hwf) |]. now apply (covered_replace s i t).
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

(* The task's own group is on its chain. *)
Lemma unfailed_here I J t : chain_unfailed I J t -> failed_at (state_of J) (group_of t) = false.
Proof. intros H. apply H, chain_has. Qed.

(* A verb taken wherever its group has not failed rises. *)
Lemma rises_of_unread (P : prog -> Prop) :
  (forall s i t, P (program t) -> failed_at s (group_of t) = false -> waits_for_ever t = false -> ready_choice L t = false ->
     step_task L s i t <> None) -> rises L P.
Proof.
  intros Hstep I J t s' _ Hp _ Hun _ _ _ _ HI. pose proof (unfailed_here _ _ _ Hun) as Hf.
  assert (W : waits_for_ever t = false) by (destruct (waits_for_ever t) eqn:W; [unfold step_task in HI; now rewrite W in HI|reflexivity]).
  assert (R : ready_choice L t = false)
    by (destruct (ready_choice L t) eqn:R; [unfold step_task in HI; now rewrite W, R in HI|reflexivity]).
  destruct (step_task L (with_tasks (state_of J) [t]) 0 t) as [s''|] eqn:E; [now exists s''|].
  exfalso. apply (Hstep (with_tasks (state_of J) [t]) 0 t Hp); [rewrite (failed_at_groups _ (state_of J)); [exact Hf|reflexivity]|exact W|exact R|exact E].
Qed.

(* A task that steps does not wait for ever. *)
Lemma step_not_waiting s i t s' : step_task L s i t = Some s' -> waits_for_ever t = false.
Proof. intros H. destruct (waits_for_ever t) eqn:W; [|reflexivity]. unfold step_task in H. now rewrite W in H. Qed.

(* A task that steps is no choice's run ready to write. *)
Lemma step_not_ready s i t s' : step_task L s i t = Some s' -> ready_choice L t = false.
Proof.
  intros H. destruct (ready_choice L t) eqn:R; [|reflexivity]. unfold step_task in H.
  destruct (waits_for_ever t); [discriminate|]. now rewrite R in H.
Qed.

(* A read that answers replaces its task by the one reading on. *)
Lemma read_replaces s i t s' :
  (exists f v k, program t = AtLeast f v k) \/ (exists f k, program t = FinalValue f k) \/ (exists x k, program t = Bound x k) ->
  step_task L s i t = Some s' -> exists ts, s' = replace s i ts.
Proof.
  intros Hp Hs. unfold step_task in Hs. destruct (waits_for_ever _); [discriminate|]. destruct (ready_choice _ _); [discriminate|]. destruct (failed_at s (group_of t)); [discriminate|].
  destruct Hp as [(f & v & k & Hp)|[(f & k & Hp)|(x & k & Hp)]]; rewrite Hp in Hs;
    destruct (read L s t) as [[p from]|]; try discriminate; injection Hs as <-; eauto.
Qed.
End Reads.

(* Each of these steps wherever its group has not failed. *)
Ltac taken Hp Hf := unfold step_task; rewrite Hf, Hp;
  match goal with W : waits_for_ever _ = false |- _ => rewrite W end;
  match goal with R : ready_choice _ _ = false |- _ => rewrite R end;
  repeat match goal with |- context [match ?b with _ => _ end] => destruct b end; discriminate.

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
Definition pick_kept g i := match i with IKept g' x => if same_path g g' then Some x else None | _ => None end.
Definition pick_mark g i := match i with IMark g' x => if same_path g g' then Some x else None | _ => None end.
Definition pick_given_up g i := match i with IGivenUp g' x => if same_path g g' then Some x else None | _ => None end.
Definition pick_for_hole g i := match i with IForHole g' x => if same_path g g' then Some x else None | _ => None end.

Lemma group_from_picks I g up k a :
  group_from I g up k a =
  Group g up k a (picks (pick_fact g) I) (picks (pick_equality g) I) (picks (pick_made g) I) (picks (pick_posted g) I)
        (option_map fst (hd_error (picks (pick_main g) I)))
        (match hd_error (picks (pick_main g) I) with Some (_, e) => e | None => [] end)
        (picks (pick_frozen g) I) (picks (pick_kept g) I) (picks (pick_mark g) I)
        (picks (pick_given_up g) I) (hd_error (picks (pick_for_hole g) I)).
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
Lemma pick_kept_group g h : picks (pick_kept g) (group_items h) = if same_path g (gid h) then met_here h else [].
Proof. one_group. Qed.
Lemma pick_mark_group g h : picks (pick_mark g) (group_items h) = if same_path g (gid h) then kept_makers h else [].
Proof. one_group. Qed.
Lemma pick_given_up_group g h :
  picks (pick_given_up g) (group_items h) = if same_path g (gid h) then trials_given_up h else [].
Proof. one_group. Qed.
Lemma pick_for_hole_group g h :
  picks (pick_for_hole g) (group_items h) =
  if same_path g (gid h) then match for_hole h with Some x => [x] | None => [] end else [].
Proof. destruct (for_hole h) eqn:F; one_group; rewrite F; reflexivity. Qed.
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
  | intros ? ?; apply pick_kept_group | intros ? ?; apply pick_mark_group
  | intros ? ?; apply pick_given_up_group | intros ? ?; apply pick_for_hole_group
  | intros ? ?; apply pick_main_group | reflexivity | intros; reflexivity].

(* Each group of a well-formed state is read back from its items. *)
Lemma group_from_items s h : wf L s -> In h (groups s) ->
  group_from (items_of s) (gid h) (up h) (kind_of_group h) (opened_at h) = h.
Proof.
  intros Hwf Hh. pose proof (wf_names_apart L s Hwf) as Hn.
  rewrite group_from_picks.
  rewrite (field_back pick_fact facts), (field_back pick_equality equations), (field_back pick_made made),
    (field_back pick_posted posted), (field_back pick_frozen frozen),
    (field_back pick_kept met_here), (field_back pick_mark kept_makers),
    (field_back pick_given_up trials_given_up),
    (field_back pick_for_hole (fun h => match for_hole h with Some x => [x] | None => [] end)),
    (field_back pick_main (fun h => match main h with Some o => [(o, ends h)] | None => [] end));
    try assumption; try (intros; reflexivity);
    try (intros ? ?; first [apply pick_fact_group | apply pick_equality_group | apply pick_made_group | apply pick_posted_group
      | apply pick_frozen_group | apply pick_kept_group | apply pick_mark_group | apply pick_main_group
      | apply pick_given_up_group | apply pick_for_hole_group]).
  pose proof (wf_ends_after_main L s Hwf) as He. unfold ends_after_main in He.
  rewrite forallb_forall in He. specialize (He h Hh).
  destruct h as [g u k a fs es ms ps [o|] e z c m gu fh]; simpl in *.
  all: destruct fh; try reflexivity.
  all: destruct e; [reflexivity|discriminate].
Qed.

Lemma flat_map_one_in {A} (f : A -> list A) l : (forall x, In x l -> f x = [x]) -> flat_map f l = l.
Proof. intros H; induction l; simpl; [reflexivity|]. rewrite H by (simpl; auto). rewrite IHl; [reflexivity|]. intros; apply H; simpl; auto. Qed.

(* A pick that sees no item of a group but the group gives the group alone. *)
Lemma picks_no_group {A} (p : item -> option A) h :
  (forall g f v, p (IFact g f v) = None) -> (forall g e, p (IEquality g e) = None) ->
  (forall g x, p (IMade g x) = None) -> (forall g a, p (IPosted g a) = None) -> (forall g o e, p (IMain g o e) = None) ->
  (forall g x v, p (IFrozen g x v) = None) -> (forall g x, p (IKept g x) = None) ->
  (forall g x, p (IMark g x) = None) -> (forall g e, p (IGivenUp g e) = None) -> (forall g x, p (IForHole g x) = None) ->
  picks p (group_items h) = match p (IGroup (gid h) (up h) (kind_of_group h) (opened_at h)) with Some a => [a] | None => [] end.
Proof.
  intros H0 H1 H2 H3 H4 H5 H7 H8 H9 H10. unfold group_items; rewrite !picks_cons, !picks_app, !picks_map.
  destruct (main h); simpl; rewrite ?H4;
  rewrite (flat_map_none _ (facts h)), (flat_map_none _ (equations h)), (flat_map_none _ (made h)), (flat_map_none _ (posted h)),
    (flat_map_none _ (frozen h)), (flat_map_none _ (met_here h)), (flat_map_none _ (kept_makers h)),
    (flat_map_none _ (trials_given_up h)), (flat_map_none _ (match for_hole h with Some x => [x] | None => [] end))
    by (intros; rewrite ?H0, ?H1, ?H2, ?H3, ?H5, ?H7, ?H8, ?H9, ?H10; reflexivity); now rewrite ?app_nil_r.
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
  destruct (program t); try reflexivity; unfold seen, held, gone, conflicting_in, marked, head_read_of, decision_of, class_head, heads_of, class_values;
    rewrite ?(marked_as_groups _ _ _ _ _ G), ?(chain_groups _ _ _ G), ?(store_at_groups _ _ _ G), ?(class_of_groups _ _ _ _ G);
    try (erewrite existsb_ext; [|intros; rewrite (chain_groups _ _ _ G); reflexivity]);
    destruct s1, s2; cbn in *; subst; reflexivity.
Qed.

(* What a freeze gives a read reads the groups alone. *)
Lemma frozen_at_groups s1 s2 g x : groups s1 = groups s2 -> frozen_at s1 g x = frozen_at s2 g x.
Proof. intros G. unfold frozen_at. rewrite (chain_groups _ _ _ G). destruct s1, s2; cbn in *; subst; reflexivity. Qed.

Lemma frozen_read_alike s A t : same_but_tasks s A -> frozen_read A t = frozen_read s t.
Proof.
  intros (G & _). unfold frozen_read. destruct (barrier_target (program t)) as [x|]; [|reflexivity].
  rewrite (frozen_at_groups A s _ x (eq_sym G)). destruct (frozen_at s (group_of t) x) as [[y v]|]; [|reflexivity].
  unfold after_conflicts. now rewrite (entries_around_groups A s y (eq_sym G)).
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

(* The same, where the step may leave fewer of the other tasks: a step
   that faults leaves none. *)
Definition steps_within (P : prog -> Prop) : Prop :=
  forall s i t s' A, mode_of s = Running -> nth_error (tasks s) i = Some t -> P (program t) ->
    same_but_tasks s A -> tasks A = [t] -> step_task L s i t = Some s' ->
    exists s'' new, step_task L A 0 t = Some s'' /\ same_but_tasks s' s'' /\
      incl (tasks s') (new ++ without i (tasks s)) /\ tasks s'' = new.

Lemma within_of_alike P : steps_alike P -> steps_within P.
Proof.
  intros Hal s i t s' A Hm Ht Hp HA TA Hs.
  destruct (Hal s i t s' A Hm Ht Hp HA TA Hs) as (s'' & new & H1 & H2 & T1 & T2).
  exists s'', new. split; [exact H1|]. split; [exact H2|]. split; [rewrite T1; apply incl_refl|exact T2].
Qed.

Lemma local_of_within P : steps_within P -> local L P.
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
  - apply in_map_iff in Hj as (u & <- & Hu). apply T1, in_app_or in Hu as [Hu|Hu].
    + right. apply in_or_app; right; apply in_or_app; left. apply in_map. now rewrite T2.
    + left. apply in_or_app; right; apply in_or_app; left. apply in_map. exact (in_of_without _ _ _ Hu).
  - right. apply in_or_app; right; apply in_or_app; right. exact Hj.
Qed.

Lemma local_of_alike P : steps_alike P -> local L P.
Proof. intros H. apply local_of_within, within_of_alike, H. Qed.

(* Two states alike but their tasks stay so through a meeting, which adds
   the same tasks to both; through a conflict met, which adds none; and
   through a fault, which leaves none. *)
Lemma meeting_same x1 x2 r1 r2 : same_but_tasks x1 x2 -> alike_meeting x1 x2 r1 r2 ->
  exists added, same_but_tasks r1 r2 /\ tasks r1 = added ++ tasks x1 /\ tasks r2 = added ++ tasks x2.
Proof.
  intros (G & W & C & X & V & K & M) [Gr [added [_ [(T1 & W1 & C1 & X1 & V1 & K1 & _ & M1) (T2 & W2 & C2 & X2 & V2 & K2 & _ & M2)]]]].
  exists added. split; [|split; assumption]. repeat split; congruence.
Qed.

Lemma met_conflict_same x1 x2 g c on : same_but_tasks x1 x2 ->
  same_but_tasks (met_conflict x1 g c on) (met_conflict x2 g c on) /\ tasks (met_conflict x1 g c on) = tasks x1 /\
  tasks (met_conflict x2 g c on) = tasks x2.
Proof.
  intros (G & W & C & X & V & K & M).
  destruct (met_conflict_reads_groups x1 x2 g c on G M) as (G1 & K1 & T1 & W1 & C1 & X1 & V1 & _ & M1).
  destruct (met_conflict_reads_groups x2 x1 g c on (eq_sym G) (eq_sym M)) as (_ & K2 & T2 & W2 & C2 & X2 & V2 & _ & M2).
  split; [repeat split; congruence|split; assumption].
Qed.

Lemma with_fault_same x1 x2 f : same_but_tasks x1 x2 -> same_but_tasks (with_fault x1 f) (with_fault x2 f) /\ tasks (with_fault x1 f) = [].
Proof. intros (G & W & C & X & V & K & M). split; [repeat split; cbn; assumption|reflexivity]. Qed.

Lemma same_sym a b : same_but_tasks a b -> same_but_tasks b a.
Proof. intros (G & W & C & X & V & K & M); repeat split; symmetry; assumption. Qed.

Lemma failed_alike s A g : same_but_tasks s A -> failed_at A g = failed_at s g.
Proof. intros H; symmetry; apply failed_at_of_groups, H. Qed.

Lemma reading_alike s A t p from : same_but_tasks s A -> reading A t p from = reading s t p from.
Proof. intros (_ & _ & _ & _ & _ & _ & M). unfold reading, kept_sources. now rewrite M. Qed.

Lemma reads_alike : steps_alike (fun p => (exists f v k, p = AtLeast f v k) \/ (exists f k, p = FinalValue f k) \/ (exists x k, p = Bound x k)).
Proof.
  intros s i t s' A Hm Ht Hp HA TA Hs. unfold step_task in Hs |- *. destruct (waits_for_ever _); [discriminate|]. destruct (ready_choice _ _); [discriminate|]. rewrite (failed_alike s A _ HA).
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

Ltac open_step HA Hs Hp := unfold step_task in Hs |- *; destruct (waits_for_ever _); [discriminate|]; destruct (ready_choice _ _); [discriminate|]; rewrite (failed_alike _ _ _ HA);
  destruct (failed_at _ _); [discriminate|]; rewrite Hp in Hs |- *.

Lemma require_alike : steps_alike (fun p => exists q a k, p = Require q a k).
Proof.
  intros s i t s' A Hm Ht (q & a & k & Hp) HA TA Hs. open_step HA Hs Hp. injection Hs as <-.
  eexists; eexists; split; [reflexivity|]. split; [now apply replace_alike|].
  split; [reflexivity|exact (tasks_replace_alone A t 0 _ TA eq_refl)].
Qed.

Lemma known_by_alike : steps_alike (fun p => exists a body k, p = KnownBy a body k).
Proof.
  intros s i t s' A Hm Ht (a & body & k & Hp) HA TA Hs. open_step HA Hs Hp. injection Hs as <-.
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
  unfold made_by, kept_step, made_in. destruct (keeping (stack t) _);
    first [ edestruct (edited_alike s A i t) as (H & T1 & T2); [exact HA|exact TA|];
            eexists; eexists; split; [reflexivity|]; split; [exact H|]; split; [exact T1|exact T2]
          | eexists; eexists; split; [reflexivity|]; split; [now apply replace_alike|];
            split; [reflexivity|exact (tasks_replace_alone A t 0 _ TA eq_refl)] ].
Qed.

Lemma make_decided_alike : steps_alike (fun p => exists w k, p = MakeDecided w k).
Proof.
  intros s i t s' A Hm Ht (w & k & Hp) HA TA Hs. open_step HA Hs Hp. injection Hs as <-.
  unfold made_by, kept_step, made_in. destruct (keeping (stack t) _);
    first [ edestruct (edited_alike s A i t) as (H & T1 & T2); [exact HA|exact TA|];
            eexists; eexists; split; [reflexivity|]; split; [exact H|]; split; [exact T1|exact T2]
          | eexists; eexists; split; [reflexivity|]; split; [now apply replace_alike|];
            split; [reflexivity|exact (tasks_replace_alone A t 0 _ TA eq_refl)] ].
Qed.

Lemma post_alike : steps_alike (fun p => exists a k, p = Post a k).
Proof.
  intros s i t s' A Hm Ht (a & k & Hp) HA TA Hs. open_step HA Hs Hp.
  destruct (keeping (stack t) (KeptPost a)).
  - injection Hs as <-. unfold kept_step. eexists; eexists; split; [reflexivity|]. split; [now apply replace_alike|].
    split; [reflexivity|exact (tasks_replace_alone A t 0 _ TA eq_refl)].
  - injection Hs as <-. unfold post_in.
    pose proof (replace_alike s A i 0 [goes_on t k] HA) as R.
    rewrite (posted_here_groups (replace A 0 _) (replace s i _) _ _ (proj1 (same_sym _ _ R))).
    destruct (posted_here (replace s i [goes_on t k]) (group_of t) (Performed a)).
    + eexists; eexists; split; [reflexivity|]. split; [exact R|].
      split; [reflexivity|exact (tasks_replace_alone A t 0 _ TA eq_refl)].
    + unfold posting. destruct (edit_group_same _ _ (group_of t) (fun h => with_posted h (Performed a :: posted h)) R) as (H & T1 & T2).
      destruct H as (G & W & C & X & V & K & M).
      destruct (Nat.eqb (stage L a) 0).
      * eexists. exists [Task (perform L a) [ActionOf a] [] (group_of t) (0 :: word_of_action a :: 1 :: group_of t) (works_for t) (Performing a) (depends t); goes_on t k].
        split; [reflexivity|]. split; [repeat split; cbn; assumption|].
        split; cbn [tasks with_tasks]; [rewrite T1; reflexivity|rewrite T2, (tasks_replace_alone A t 0 _ TA eq_refl); reflexivity].
      * eexists; eexists; split; [reflexivity|]. split; [repeat split; cbn; try assumption; f_equal; exact C|].
        split; cbn [tasks with_choices]; [rewrite T1; reflexivity|rewrite T2, (tasks_replace_alone A t 0 _ TA eq_refl); reflexivity].
Qed.

Lemma steps_alike_narrower (P Q : prog -> Prop) : (forall p, P p -> Q p) -> steps_alike Q -> steps_alike P.
Proof. intros H HQ s i t s' A Hm Ht Hp. apply HQ; auto. Qed.

Lemma ask_alike : steps_alike (fun p => exists q k, p = Ask q k).
Proof.
  intros s i t s' A Hm Ht (q & k & Hp) HA TA Hs. open_step HA Hs Hp. injection Hs as <-.
  unfold enter_rule. destruct (assoc question_eqb (asked t) q) as [[a|]|]; [| |destruct (assumption L q) as [x|]; [destruct (in_equation (stack t))|]].
  1,2,3,5: eexists; eexists; split; [reflexivity|]; split; [now apply replace_alike|];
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

Lemma items_with_choice s c j : In j (items_of s) -> In j (items_of (with_choices s (c :: choices s))).
Proof.
  unfold items_of, with_choices; simpl. rewrite !in_app_iff. simpl. rewrite ?in_app_iff. tauto.
Qed.

Lemma items_with_task s u j : In j (items_of s) -> In j (items_of (with_tasks s (u :: tasks s))).
Proof.
  unfold items_of, with_tasks; simpl. rewrite !in_app_iff. simpl. rewrite ?in_app_iff. tauto.
Qed.

Ltac step_open Hs Hp := unfold step_task in Hs; destruct (waits_for_ever _); [discriminate|]; destruct (ready_choice _ _); [discriminate|]; destruct (failed_at _ _); [discriminate|]; rewrite Hp in Hs.

Lemma make_hole_kept s i t s' : wf L s -> nth_error (tasks s) i = Some t -> (exists w k, program t = MakeHole w k) ->
  step_task L s i t = Some s' -> names_apart s' /\ forall j, In j (items_of s) -> j <> ITask t -> In j (items_of s').
Proof.
  intros Hwf Ht (w & k & Hp) Hs. step_open Hs Hp. injection Hs as <-.
  pose proof (wf_names_apart L s Hwf) as Hn0.
  destruct (made_in_keeps s (group_of t) (Described (works_for t) (Opened w)) Hn0) as [Hn Hk].
  unfold made_by, kept_step. destruct (keeping (stack t) _);
    first [ split; [exact Hn|]; intros j Hj Hne; apply (items_replace _ _ t); [unfold made_in; now rewrite tasks_edit_group|now apply Hk|exact Hne]
          | split; [exact Hn0|]; intros j Hj Hne; now apply (items_replace _ _ t) ].
Qed.

Lemma make_decided_kept s i t s' : wf L s -> nth_error (tasks s) i = Some t -> (exists w k, program t = MakeDecided w k) ->
  step_task L s i t = Some s' -> names_apart s' /\ forall j, In j (items_of s) -> j <> ITask t -> In j (items_of s').
Proof.
  intros Hwf Ht (w & k & Hp) Hs. step_open Hs Hp. injection Hs as <-.
  pose proof (wf_names_apart L s Hwf) as Hn0.
  destruct (made_in_keeps s (group_of t) (decided_hole (DecidedHole (works_for t) w)) Hn0) as [Hn Hk].
  unfold made_by, kept_step. destruct (keeping (stack t) _);
    first [ split; [exact Hn|]; intros j Hj Hne; apply (items_replace _ _ t); [unfold made_in; now rewrite tasks_edit_group|now apply Hk|exact Hne]
          | split; [exact Hn0|]; intros j Hj Hne; now apply (items_replace _ _ t) ].
Qed.

Lemma post_kept s i t s' : wf L s -> nth_error (tasks s) i = Some t -> (exists a k, program t = Post a k) ->
  step_task L s i t = Some s' -> names_apart s' /\ forall j, In j (items_of s) -> j <> ITask t -> In j (items_of s').
Proof.
  intros Hwf Ht (a & k & Hp) Hs. step_open Hs Hp. pose proof (wf_names_apart L s Hwf) as Hn0.
  destruct (keeping (stack t) (KeptPost a)).
  { injection Hs as <-. unfold kept_step. split; [exact Hn0|]. intros j Hj Hne. now apply (items_replace _ _ t). }
  injection Hs as <-. unfold post_in.
  assert (Hr : names_apart (replace s i [goes_on t k]) /\
               forall j, In j (items_of s) -> j <> ITask t -> In j (items_of (replace s i [goes_on t k])))
    by (split; [exact Hn0|intros j Hj Hne; now apply (items_replace _ _ t)]).
  destruct (posted_here _ _ _); [exact Hr|].
  destruct (posting_keeps _ (group_of t) (Performed a) (proj1 Hr)) as [Hn Hk].
  destruct (Nat.eqb (stage L a) 0); (split; [exact Hn|]); intros j Hj Hne.
  - apply items_with_task, Hk, (proj2 Hr _ Hj Hne).
  - apply items_with_choice, Hk, (proj2 Hr _ Hj Hne).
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
  unfold enter_rule. destruct (assoc question_eqb (asked t) q) as [[a|]|]; [| |destruct (assumption L q) as [x|]; [destruct (in_equation (stack t))|]].
  1,2,3,5: split; [exact Hn0|]; intros j Hj Hne; now apply (items_replace _ _ t).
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

(* ------------------------------------------------------------ a step that keeps what is covered *)

Lemma existsb_ext_in {A} (f g : A -> bool) l : (forall x, In x l -> f x = g x) -> existsb f l = existsb g l.
Proof. induction l as [|a l IH]; intros H; cbn; [reflexivity|]. rewrite H by now left. now rewrite IH by (intros; apply H; now right). Qed.

Section Views.
Variable L : language.

(* [s'] reads the view of [g] as [s] does, or more: the same chain, each
   layer's facts and equalities the same, what is made and posted in it
   kept. *)
Definition view_kept (s s' : state) g : Prop :=
  chain s' g = chain s g /\
  forall x, In x (chain s g) -> layer_facts s' x = layer_facts s x /\ layer_equations s' x = layer_equations s x /\
    incl (made_of s x) (made_of s' x) /\ incl (posted_of s x) (posted_of s' x).

Section Kept.
Variables (s s' : state) (g : list nat).
Hypothesis V : view_kept s s' g.

Lemma held_view f : held L s' g f = held L s g f.
Proof.
  destruct V as (C & H). unfold held. rewrite C. revert H. generalize (chain s g) as l.
  induction l as [|x l IH]; intros H; cbn; [reflexivity|].
  rewrite (proj1 (H x (or_introl eq_refl))), IH by (intros; apply H; now right). reflexivity.
Qed.

Lemma store_view : store_at s' g = store_at s g.
Proof.
  destruct V as (C & H). unfold store_at. rewrite C. revert H. generalize (chain s g) as l.
  induction l as [|x l IH]; intros H; cbn; [reflexivity|].
  rewrite (proj1 (proj2 (H x (or_introl eq_refl)))), IH by (intros; apply H; now right). reflexivity.
Qed.

Lemma same_class_view a b : same_class s' g a b = same_class s g a b.
Proof. unfold same_class, class_of. now rewrite store_view. Qed.

Lemma decision_view x : decision_of L s' g x = decision_of L s g x.
Proof.
  destruct V as (C & H). unfold decision_of. rewrite C. cbv zeta. revert H. generalize (chain s g) as l.
  induction l as [|y l IH]; intros H; cbn; [reflexivity|].
  destruct (H y (or_introl eq_refl)) as (_ & E & _). rewrite E.
  destruct (flat_map _ (layer_equations s y)) eqn:D; cbn; rewrite ?E, ?D; [|reflexivity]. apply IH. intros; apply H; now right.
Qed.

Lemma made_around_view x : made_around s g x = true -> made_around s' g x = true.
Proof.
  destruct V as (C & H). unfold made_around. rewrite C. intros E. apply existsb_exists in E as (y & Hy & E).
  apply existsb_exists. exists y. split; [exact Hy|]. apply existsb_exists in E as (z & Hz & E).
  apply existsb_exists. exists z. split; [|exact E]. now apply (proj1 (proj2 (proj2 (H y Hy)))).
Qed.

Lemma posted_here_view a : posted_here s g a = true -> posted_here s' g a = true.
Proof.
  destruct V as (C & H).
  assert (I : incl (posted_of s g) (posted_of s' g)) by (apply (proj2 (proj2 (proj2 (H g (chain_has s g)))))).
  unfold posted_here. intros Hp. apply existsb_exists in Hp as (z & Hz & Ez).
  apply existsb_exists. exists z. split; [now apply I|exact Ez].
Qed.
End Kept.

Lemma item_group_items h j : In j (group_items h) -> item_group j = Some (gid h).
Proof.
  unfold group_items. intros [<-|H]; [reflexivity|].
  repeat (apply in_app_or in H as [H|H]; [try (apply in_map_iff in H as (? & <- & _); reflexivity)|]);
    try (apply in_map_iff in H as (? & <- & _); reflexivity).
  destruct (main h); [destruct H as [<-|[]]; reflexivity|destruct H].
Qed.

(* An item of a group's layer is of a group of the state. *)
Lemma group_item_in s j g : In j (items_of s) -> item_group j = Some g ->
  (forall t, j <> ITask t) -> (forall w, j <> IWaiter w) -> (forall c, j <> IChoice c) -> exists h, In h (groups s) /\ gid h = g.
Proof.
  intros Hj Hg Ht Hw Hc. unfold items_of in Hj. apply in_app_or in Hj as [Hj|Hj].
  - apply in_flat_map in Hj as (h & Hh & Hj). exists h. split; [exact Hh|].
    rewrite (item_group_items h j Hj) in Hg. now injection Hg.
  - exfalso. repeat (apply in_app_or in Hj as [Hj|Hj]); apply in_map_iff in Hj as (y & <- & _);
      first [eapply Ht; reflexivity | eapply Hw; reflexivity | eapply Hc; reflexivity | discriminate Hg].
Qed.

(* What [s] covers of its own items but its tasks, [s'] covers, where [s']
   fails what [s] failed, holds its items, and reads the view of every
   group of [s] not failed as [s] does, or more. *)
Lemma covered_kept s s' j :
  (forall g, failed_at s g = true -> failed_at s' g = true) ->
  (forall h, In h (groups s) -> failed_at s (gid h) = false -> view_kept s s' (gid h)) ->
  (forall i, In i (items_of s) -> (forall u, i <> ITask u) -> In i (items_of s')) ->
  In j (items_of s) -> (forall u, j <> ITask u) -> covered L s j -> covered L s' j.
Proof.
  intros F V K Hj Hnt [(g & Hg & Hf)|Hc]; [left; exists g; split; [exact Hg|now apply F]|].
  assert (Vg : forall g, item_group j = Some g -> (forall w, j <> IWaiter w) -> (forall c, j <> IChoice c) ->
                 covered L s' j \/ view_kept s s' g).
  { intros g Hg Hw Hc'. destruct (group_item_in s j g Hj Hg Hnt Hw Hc') as (h & Hh & <-).
    destruct (failed_at s (gid h)) eqn:E; [left; left; exists (gid h); split; [exact Hg|now apply F]|right; now apply V]. }
  destruct j; try (exfalso; eapply Hnt; reflexivity); try (right; exact I);
    try (right; apply K; [exact Hj|exact Hnt]);
    (destruct (Vg _ eq_refl ltac:(discriminate) ltac:(discriminate)) as [C|W]; [exact C|right]);
    cbn -[held decision_of same_class made_around posted_here items_of decided_side] in Hc |- *.
  - destruct Hc as (w & Hw & J). exists w. now rewrite (held_view _ _ _ W).
  - destruct (by_rule e); [destruct (decided_side L e) as [[x v]|]|];
      first [rewrite (decision_view _ _ _ W); exact Hc | rewrite (same_class_view _ _ _ W); exact Hc].
  - exact (made_around_view _ _ _ W _ Hc).
  - destruct a; [exact (posted_here_view _ _ _ W _ Hc)|exact I].
Qed.
End Views.

(* ------------------------------------------------------------ the groups a step keeps *)

(* [h'] is [h] grown: the same parent, facts, equalities and outcome, and
   what was made and posted in it, kept. *)
Definition group_grown (h h' : group) : Prop :=
  up h' = up h /\ facts h' = facts h /\ equations h' = equations h /\ main h' = main h /\
  incl (made h) (made h') /\ incl (posted h) (posted h').
(* [s'] finds under [x] what [s] finds, or the same group grown. *)
Definition found_grown (s s' : state) x : Prop :=
  find_group s' x = find_group s x \/ exists h h', find_group s x = Some h /\ find_group s' x = Some h' /\ group_grown h h'.

Lemma group_grown_refl h : group_grown h h.
Proof. repeat split; apply incl_refl. Qed.

Lemma up_grown s s' x : found_grown s s' x -> up_of s' x = up_of s x.
Proof. unfold up_of. intros [E|(h & h' & E & E' & G)]; [now rewrite E|rewrite E, E'; apply G]. Qed.

Lemma failed_here_grown s s' x : found_grown s s' x ->
  match find_group s' x with Some h => is_failed h | None => false end = match find_group s x with Some h => is_failed h | None => false end.
Proof.
  intros [E|(h & h' & E & E' & G)]; [now rewrite E|rewrite E, E'].
  unfold is_failed. now rewrite (proj1 (proj2 (proj2 (proj2 G)))).
Qed.

Lemma layers_grown s s' x : found_grown s s' x ->
  layer_facts s' x = layer_facts s x /\ layer_equations s' x = layer_equations s x /\
  incl (made_of s x) (made_of s' x) /\ incl (posted_of s x) (posted_of s' x).
Proof.
  unfold layer_facts, layer_equations, made_of, posted_of.
  intros [E|(h & h' & E & E' & (U & F & Q & M & Mk & P))]; [rewrite E; repeat split; apply incl_refl|].
  rewrite E, E'. repeat split; assumption.
Qed.

Section Climb.
Variable L : language.

(* A climb that ends where it stops is climbed alike, with as much fuel
   or more, in a state that finds the same parents on it. *)
Lemma climb_agree s s' n m g : (forall y, In y (climb n s g) -> up_of s' y = up_of s y) ->
  Chains.stops s (last (climb n s g) [0]) = true -> n <= m -> climb m s' g = climb n s g.
Proof.
  revert g m. induction n as [|n IH]; intros g m U St Hm.
  - cbn in St |- *. destruct m as [|m]; [reflexivity|]. cbn. unfold Chains.stops in St.
    rewrite (U g (or_introl eq_refl)), St. reflexivity.
  - destruct m as [|m]; [inversion Hm|]. rewrite (Chains.climb_step s n g) in U, St |- *. cbn [climb].
    unfold Chains.stops in *. rewrite (U g ltac:(destruct (same_path (up_of s g) g); now left)).
    destruct (same_path (up_of s g) g) eqn:Sg; [reflexivity|]. f_equal.
    rewrite Chains.last_cons_ne in St by apply Chains.climb_not_nil.
    apply IH; [intros y Hy; apply U; now right|exact St|now apply le_S_n].
Qed.

(* Root is a group, and its own parent, in a well-formed state. *)
Lemma wf_rooted s : wf L s -> Chains.rooted s.
Proof.
  intros W. pose proof (wf_root_held L s W) as R. unfold root_held in R.
  apply existsb_exists in R as (r & Hr & E). apply andb_prop in E as [Er Ur].
  apply same_path_eq in Er, Ur. exists r. split; [|exact Ur].
  unfold find_group. destruct (find (fun h => same_path (gid h) []) (groups s)) as [h|] eqn:F.
  - apply find_some in F as [Hh Eh]. apply same_path_eq in Eh. f_equal.
    apply (names_apart_one s h r (wf_names_apart L s W) Hh Hr). congruence.
  - exfalso. apply (find_none _ _ F r) in Hr. rewrite Er in Hr. discriminate.
Qed.

(* Every parent a well-formed state finds is a group of it. *)
Lemma up_in_groups s z : wf L s -> In (up_of s z) (map gid (groups s)).
Proof.
  intros W. destruct (wf_rooted s W) as (r & Fr & Ur). pose proof (find_group_some s _ r Fr) as [Hr Gr].
  unfold up_of. destruct (find_group s z) as [h|] eqn:F; [|rewrite <- Gr; now apply in_map].
  pose proof (find_group_some s _ h F) as [Hh _].
  pose proof (wf_parents_held L s W) as P. unfold parents_held in P. rewrite forallb_forall in P.
  pose proof (P h Hh) as Ph. apply orb_true_iff in Ph as [E|E].
  - apply same_path_eq in E. rewrite (names_apart_one s h r (wf_names_apart L s W) Hh Hr ltac:(congruence)), Ur, <- Gr.
    now apply in_map.
  - apply andb_prop in E as [_ E]. apply existsb_exists in E as (k & Hk & E). apply same_path_eq in E.
    rewrite <- E. now apply in_map.
Qed.

(* On a climb, every group but the first is a group of the state. *)
Lemma climb_in s n g y : wf L s -> In y (climb n s g) -> y = g \/ In y (map gid (groups s)).
Proof.
  intros W. revert g. induction n as [|n IH]; intros g Hy.
  - destruct Hy as [<-|[]]; now left.
  - rewrite (Chains.climb_step s n g) in Hy. destruct (Chains.stops s g); [destruct Hy as [<-|[]]; now left|].
    destruct Hy as [<-|Hy]; [now left|]. right.
    destruct (IH _ Hy) as [->|H]; [apply up_in_groups, W|exact H].
Qed.

(* A state that finds on [g]'s chain what [s] finds, or grown, with as
   many groups or more, fails [g] as [s] does and reads its view as [s]
   does, or more. *)
Lemma views_of_finds s s' g : wf L s -> length (groups s) <= length (groups s') ->
  (forall y, In y (chain s g) -> found_grown s s' y) -> failed_at s' g = failed_at s g /\ view_kept s s' g.
Proof.
  intros W Hn F.
  assert (C : chain s' g = chain s g).
  { unfold chain. apply climb_agree; [intros y Hy; now apply up_grown, F| |exact Hn].
    exact (Chains.chain_stops L s g W (wf_rooted s W)). }
  split; [|split; [exact C|intros x Hx; now apply layers_grown, F]].
  unfold failed_at. rewrite C. apply existsb_ext_in. intros x Hx. now apply failed_here_grown, F.
Qed.

(* An edit of a group that keeps its name, and grows it. *)
Lemma edit_grown s g e : names_apart s -> (forall h, gid (e h) = gid h) -> (forall h, group_grown h (e h)) ->
  length (groups (edit_group s g e)) = length (groups s) /\ forall x, found_grown s (edit_group s g e) x.
Proof.
  intros D G Gr. unfold edit_group. destruct (find_group s g) as [h|] eqn:Fg; [|split; [reflexivity|now left]].
  pose proof (find_group_some s g h Fg) as [Hh _].
  unfold set_group, with_groups, found_grown, find_group; cbn. rewrite length_map. split; [reflexivity|]. intros x.
  rewrite (find_map _ (fun y => if same_path (gid y) (gid (e h)) then e h else y)).
  2:{ intros y. destruct (same_path (gid y) (gid (e h))) eqn:E; [|reflexivity]. apply same_path_eq in E. now rewrite E. }
  destruct (find (fun y => same_path (gid y) x) (groups s)) as [y|] eqn:Fy; cbn; [|now left].
  destruct (same_path (gid y) (gid (e h))) eqn:E; [|now left].
  apply find_some in Fy as [Hy _]. apply same_path_eq in E. rewrite G in E.
  rewrite (names_apart_one s y h D Hy Hh E). right. exists h, (e h). split; [reflexivity|]. split; [reflexivity|apply Gr].
Qed.
End Climb.

Section GrowsViews.
Variable L : language.

Lemma task_item_back s u : In (ITask u) (items_of s) -> In u (tasks s).
Proof.
  unfold items_of. intros Hu. apply in_app_or in Hu as [Hu|Hu].
  - exfalso. apply in_flat_map in Hu as (h & _ & Hh). pose proof (item_group_items h _ Hh) as E. cbn in E.
    unfold group_items in Hh. destruct Hh as [E'|Hh]; [discriminate E'|].
    repeat (apply in_app_or in Hh as [Hh|Hh]); try (apply in_map_iff in Hh as (? & E' & _); discriminate E');
      destruct (main h); [destruct Hh as [E'|[]]; discriminate E'|destruct Hh].
  - apply in_app_or in Hu as [Hu|Hu]; [apply in_map_iff in Hu as (u' & E & Hu'); injection E as ->; exact Hu'|].
    repeat (apply in_app_or in Hu as [Hu|Hu]); apply in_map_iff in Hu as (? & E & _); discriminate E.
Qed.

(* What a step must keep for its verb to grow: the names apart, the items
   but its task, what is failed, and the view of every group not failed. *)
Definition keeps_views (s s' : state) (t : task) : Prop :=
  names_apart s' /\ (forall j, In j (items_of s) -> j <> ITask t -> In j (items_of s')) /\
  (forall g, failed_at s g = true -> failed_at s' g = true) /\
  (forall h, In h (groups s) -> failed_at s (gid h) = false -> view_kept s s' (gid h)).

Lemma grows_of_views (P : prog -> Prop) :
  (forall s i t s', wf L s -> nth_error (tasks s) i = Some t -> P (program t) -> step_task L s i t = Some s' -> keeps_views s s' t) ->
  ends_grow L -> wf_clash_free L -> grows L P.
Proof.
  intros Hk Hends Hcf s i t s' Hl Hm Hwf Ht Hp Hs _ j Hj Hne.
  destruct (Hk s i t s' Hwf Ht Hp Hs) as (Hn & K & F & V). apply Hends; [exact Hl|exact Hn|].
  destruct j as [| u | | | | | | | | | | | | | | | |];
    try (apply (covered_kept L s s'); [exact F|exact V| |exact Hj|intros ? E; discriminate E|];
         [intros i' Hi' Hnt; apply K; [exact Hi'|intros E; eapply Hnt; exact E]
         |apply (covered_running L s); [exact Hl|exact Hwf|exact Hm|now apply Hcf|exact Hj]]).
  right. apply holds_task_in, task_item_back, K; assumption.
Qed.

(* A state whose groups [s]'s are, each found as it was or grown, with as
   many or more, fails what [s] failed and reads every view as [s] does,
   or more. *)
Lemma views_step s s' : wf L s -> length (groups s) <= length (groups s') -> (forall x, found_grown s s' x) ->
  (forall g, failed_at s g = true -> failed_at s' g = true) /\
  (forall h, In h (groups s) -> failed_at s (gid h) = false -> view_kept s s' (gid h)).
Proof.
  intros W N F. split.
  - intros g E. now rewrite (proj1 (views_of_finds L s s' g W N (fun y _ => F y))).
  - intros h _ _. exact (proj2 (views_of_finds L s s' (gid h) W N (fun y _ => F y))).
Qed.

Lemma same_found s s' : groups s' = groups s -> length (groups s) <= length (groups s') /\ forall x, found_grown s s' x.
Proof. intros G. rewrite G. split; [constructor|]. intros x; left. unfold find_group. now rewrite G. Qed.

Lemma made_in_grown s g x : names_apart s ->
  length (groups s) <= length (groups (made_in s g x)) /\ forall y, found_grown s (made_in s g x) y.
Proof.
  intros D. destruct (edit_grown s g (fun h => if existsb (hole_eqb x) (made h) then h else with_made h (x :: made h)) D) as [N F].
  - intros h. destruct (existsb _ _); reflexivity.
  - intros h. destruct (existsb _ _); [apply group_grown_refl|]. repeat split; try apply incl_refl. apply incl_tl, incl_refl.
  - split; [rewrite <- N at 1; constructor|exact F].
Qed.

Lemma posting_grown s g a : names_apart s ->
  length (groups s) <= length (groups (posting s g a)) /\ forall y, found_grown s (posting s g a) y.
Proof.
  intros D. destruct (edit_grown s g (fun h => with_posted h (a :: posted h)) D) as [N F]; [reflexivity| |].
  - intros h. repeat split; try apply incl_refl. apply incl_tl, incl_refl.
  - split; [rewrite <- N at 1; constructor|exact F].
Qed.

(* A group opened, fresh and under a group of [s], fails what [s] failed
   and reads every view of [s] as [s] does. *)
Lemma views_of_opened s s' G : wf L s -> groups s' = G :: groups s ->
  ~ In (gid G) (map gid (groups s)) -> In (up G) (map gid (groups s)) ->
  (forall g, failed_at s g = true -> failed_at s' g = true) /\
  (forall h, In h (groups s) -> failed_at s (gid h) = false -> view_kept s s' (gid h)).
Proof.
  intros W Gs Fresh Up.
  assert (Fx : forall x, x <> gid G -> found_grown s s' x).
  { intros x Ne. left. unfold find_group. rewrite Gs. cbn.
    destruct (same_path (gid G) x) eqn:E; [apply same_path_eq in E; congruence|reflexivity]. }
  assert (Ch : forall g y, g <> gid G -> In y (chain s g) -> y <> gid G).
  { intros g y Ne Hy E. destruct (climb_in L s _ g y W Hy) as [->|Hy']; [congruence|]. rewrite E in Hy'. contradiction. }
  assert (Len : length (groups s) <= length (groups s')) by (rewrite Gs; cbn; constructor; constructor).
  assert (VF : forall g, g <> gid G -> failed_at s' g = failed_at s g /\ view_kept s s' g)
    by (intros g Ne; apply (views_of_finds L s s' g W Len); intros y Hy; apply Fx, (Ch g y Ne Hy)).
  assert (Ng : forall h, In h (groups s) -> gid h <> gid G) by (intros h Hh E; apply Fresh; rewrite <- E; now apply in_map).
  split; [|intros h Hh _; exact (proj2 (VF _ (Ng h Hh)))].
  intros g Fg. destruct (list_eq_dec Nat.eq_dec g (gid G)) as [->|Ne]; [|now rewrite (proj1 (VF g Ne))].
  pose proof (wf_rooted L s W) as R. destruct R as (r & Fr & Ur).
  pose proof (find_group_some s _ r Fr) as [Hr Gr].
  assert (Root : [] <> gid G) by (intros E; apply Fresh; rewrite <- E, <- Gr; now apply in_map).
  (* in [s], the chain of the new group is it and Root *)
  assert (NotS : find_group s (gid G) = None).
  { destruct (find_group s (gid G)) as [h|] eqn:F; [|reflexivity]. exfalso.
    destruct (find_group_some s _ h F) as [Hh Gh]. now apply (Ng h Hh). }
  assert (C : chain s (gid G) = [gid G; []]).
  { unfold chain. destruct (length (groups s)) as [|n] eqn:N; [destruct (groups s); [contradiction|discriminate]|].
    rewrite (Chains.climb_step s n). unfold Chains.stops, up_of. rewrite NotS.
    destruct (same_path [] (gid G)) eqn:E; [apply same_path_eq in E; congruence|].
    rewrite (Chains.climb_root s n (wf_rooted L s W)). reflexivity. }
  unfold failed_at in Fg. rewrite C in Fg. cbn in Fg. rewrite NotS in Fg. cbn in Fg. rewrite orb_false_r in Fg.
  (* in [s'], Root is on it, under the group it opened in *)
  unfold failed_at. apply existsb_exists. exists []. split.
  - unfold chain. rewrite Gs. cbn [length]. rewrite (Chains.climb_step s').
    assert (U : up_of s' (gid G) = up G) by (unfold up_of, find_group; rewrite Gs; cbn; now rewrite same_path_refl).
    unfold Chains.stops. rewrite U.
    destruct (same_path (up G) (gid G)) eqn:E; [apply same_path_eq in E; rewrite E in Up; contradiction|]. right.
    assert (Nu : up G <> gid G) by (intros E'; rewrite E' in Up; contradiction).
    rewrite (climb_agree s s' (length (groups s)) (length (groups s)) (up G)).
    + exact (Chains.root_in_chain L s (up G) W (wf_rooted L s W)).
    + intros y Hy. apply up_grown, Fx, (Ch (up G) y Nu Hy).
    + exact (Chains.chain_stops L s (up G) W (wf_rooted L s W)).
    + constructor.
  - destruct (Fx [] Root) as [E|(h & h' & E & E' & Gh)]; [rewrite E; exact Fg|].
    rewrite E'. rewrite E in Fg. unfold is_failed in *. now rewrite (proj1 (proj2 (proj2 (proj2 Gh)))).
Qed.
End GrowsViews.

Section VerbsKeep.
Variable L : language.

Ltac opened Hs Hp := unfold step_task in Hs; destruct (waits_for_ever _); [discriminate|]; destruct (ready_choice _ _); [discriminate|]; destruct (failed_at _ _); [discriminate|]; rewrite Hp in Hs.
Ltac by_edit Hwf :=
  match goal with
  | |- context [made_in ?s ?g ?x] => let G := constr:(made_in_grown s g x (wf_names_apart L s Hwf)) in
                                    apply (views_step L); [exact Hwf|exact (proj1 G)|exact (proj2 G)]
  | |- context [posting ?s ?g ?a] => let G := constr:(posting_grown s g a (wf_names_apart L s Hwf)) in
                                    apply (views_step L); [exact Hwf|exact (proj1 G)|exact (proj2 G)]
  end.
Ltac by_same Hwf := apply (views_step L); [exact Hwf|exact (proj1 (same_found _ _ eq_refl))|exact (proj2 (same_found _ _ eq_refl))].

Lemma make_hole_keeps s i t s' : wf L s -> nth_error (tasks s) i = Some t -> (exists w k, program t = MakeHole w k) ->
  step_task L s i t = Some s' -> keeps_views s s' t.
Proof.
  intros Hwf Ht Hp Hs. destruct (make_hole_kept L s i t s' Hwf Ht Hp Hs) as [Hn Hk]. split; [exact Hn|split; [exact Hk|]].
  destruct Hp as (w & k & Hp). opened Hs Hp. injection Hs as <-.
  unfold made_by, kept_step. destruct (keeping (stack t) _); first [by_edit Hwf | by_same Hwf].
Qed.

Lemma make_decided_keeps s i t s' : wf L s -> nth_error (tasks s) i = Some t -> (exists w k, program t = MakeDecided w k) ->
  step_task L s i t = Some s' -> keeps_views s s' t.
Proof.
  intros Hwf Ht Hp Hs. destruct (make_decided_kept L s i t s' Hwf Ht Hp Hs) as [Hn Hk]. split; [exact Hn|split; [exact Hk|]].
  destruct Hp as (w & k & Hp). opened Hs Hp. injection Hs as <-.
  unfold made_by, kept_step. destruct (keeping (stack t) _); first [by_edit Hwf | by_same Hwf].
Qed.

(* What `keeps_views` reads of the later state is its groups. *)
Lemma views_same_groups s s1 s2 : groups s1 = groups s2 ->
  (forall g, failed_at s g = true -> failed_at s2 g = true) /\
  (forall h, In h (groups s) -> failed_at s (gid h) = false -> view_kept s s2 (gid h)) ->
  (forall g, failed_at s g = true -> failed_at s1 g = true) /\
  (forall h, In h (groups s) -> failed_at s (gid h) = false -> view_kept s s1 (gid h)).
Proof.
  intros G [F V]. split.
  - intros g E. rewrite (failed_at_of_groups s1 s2 g G). exact (F g E).
  - intros h Hh Hf. destruct (V h Hh Hf) as [C X]. split.
    + rewrite (chain_groups s1 s2 _ G). exact C.
    + intros x Hx. unfold layer_facts, layer_equations, made_of, posted_of, find_group in *. rewrite G. exact (X x Hx).
Qed.

Lemma posting_replace_groups s i ts g a : groups (posting (replace s i ts) g a) = groups (posting s g a).
Proof. unfold posting, edit_group, set_group, find_group, replace, with_tasks, with_groups. cbn. destruct (find _ _); reflexivity. Qed.

Lemma post_keeps s i t s' : wf L s -> nth_error (tasks s) i = Some t -> (exists a k, program t = Post a k) ->
  step_task L s i t = Some s' -> keeps_views s s' t.
Proof.
  intros Hwf Ht Hp Hs. destruct (post_kept L s i t s' Hwf Ht Hp Hs) as [Hn Hk]. split; [exact Hn|split; [exact Hk|]].
  destruct Hp as (a & k & Hp). opened Hs Hp.
  destruct (keeping (stack t) (KeptPost a)); [injection Hs as <-; unfold kept_step; by_same Hwf|].
  injection Hs as <-. unfold post_in. destruct (posted_here _ _ _); [by_same Hwf|].
  pose proof (posting_grown s (group_of t) (Performed a) (wf_names_apart L s Hwf)) as G.
  apply (views_same_groups _ _ (posting s (group_of t) (Performed a)));
    [destruct (Nat.eqb (stage L a) 0); apply posting_replace_groups
    |apply (views_step L); [exact Hwf|exact (proj1 G)|exact (proj2 G)]].
Qed.

Lemma ask_keeps s i t s' : wf L s -> nth_error (tasks s) i = Some t -> (exists q k, program t = Ask q k) ->
  step_task L s i t = Some s' -> keeps_views s s' t.
Proof.
  intros Hwf Ht Hp Hs. destruct (ask_kept L s i t s' Hwf Ht Hp Hs) as [Hn Hk]. split; [exact Hn|split; [exact Hk|]].
  destruct Hp as (q & k & Hp). opened Hs Hp. injection Hs as <-.
  unfold enter_rule. destruct (assoc question_eqb (asked t) q) as [[a|]|]; [by_same Hwf|by_same Hwf|].
  destruct (assumption L q) as [x|]; [|by_same Hwf]. destruct (in_equation (stack t)); [by_same Hwf|].
  eapply (views_of_opened L s); [exact Hwf|reflexivity| |]; cbn [gid up].
  - (* the round's name is fresh *)
    pose proof (wf_opened_fresh L s Hwf) as Hf. unfold opened_fresh in Hf. rewrite forallb_forall in Hf.
    specialize (Hf t (nth_error_In _ _ Ht)). rewrite Hp in Hf. rewrite negb_true_iff in Hf.
    intros Hin. apply in_map_iff in Hin as (h & E & Hh).
    pose proof (existsb_false_in _ _ h Hf Hh) as X. cbn [existsb] in X. rewrite E, same_path_refl in X. discriminate X.
  - (* it opens under its task's group *)
    pose proof (wf_tasks_in_groups L s Hwf) as Hg. unfold tasks_in_groups in Hg. rewrite forallb_forall in Hg.
    pose proof (Hg t (nth_error_In _ _ Ht)) as Ht'. apply existsb_exists in Ht' as (h & Hh & E).
    apply same_path_true in E. rewrite <- E. now apply in_map.
Qed.
End VerbsKeep.

(* ------------------------------------------------------------ the reads rise *)

Section Order.
Variable L : language.
Hypothesis Hl : laws L.

(* [a] is at most [b] in the lattice of [f]. *)
Definition le f a b := join L f a b = Some b.

Lemma le_refl f a : le f a a.
Proof. destruct Hl as ((_ & _ & _ & _ & Hi & _) & _). apply Hi. Qed.

Lemma le_trans f a b c : le f a b -> le f b c -> le f a c.
Proof.
  destruct Hl as ((_ & _ & _ & _ & _ & _ & Ha & _) & _). unfold le; intros Hab Hbc.
  specialize (Ha f a b c). rewrite Hab, Hbc in Ha. now rewrite <- Ha.
Qed.

(* A join is above both, and below every bound of both. *)
Lemma join_bound f a b w : le f a w -> le f b w -> exists u, join L f a b = Some u /\ le f a u /\ le f b u /\ le f u w.
Proof.
  destruct Hl as ((_ & _ & _ & _ & Hi & Hc & Ha & _) & _). unfold le; intros Haw Hbw.
  pose proof (Ha f a b w) as E. rewrite Hbw, Haw in E.
  destruct (join L f a b) as [u|] eqn:Hu; [|discriminate].
  exists u. split; [reflexivity|]. split; [|split; [|exact E]].
  - pose proof (Ha f a a b) as E2. rewrite Hi, Hu in E2. now rewrite E2.
  - pose proof (Ha f a b b) as E2. rewrite Hu, Hi, Hu in E2. now rewrite Hc, E2.
Qed.

(* What a fold of `held` gives: below every bound of the layers it reads. *)
Definition layer_value s f x := assoc fact_eqb (layer_facts s x) f.
Definition fold_held s f (C : list (list nat)) : option told :=
  fold_right (fun h acc =>
                match assoc fact_eqb (layer_facts s h) f, acc with
                | Some v, Some w => Some (joined L f w v)
                | Some v, None => Some v
                | None, _ => acc
                end) None C.

Lemma held_fold s g f : held L s g f = fold_held s f (chain s g).
Proof. reflexivity. Qed.

Lemma fold_below s f C W :
  (forall x v, In x C -> layer_value s f x = Some v -> le f (holds v) W) -> forall r, fold_held s f C = Some r -> le f (holds r) W.
Proof.
  induction C as [|x C IH]; cbn; [discriminate|]. intros Hb r.
  pose proof (fun v => Hb x v (or_introl eq_refl)) as Hx. unfold layer_value in Hx.
  destruct (assoc fact_eqb (layer_facts s x) f) as [v|] eqn:E; fold (fold_held s f C);
    [destruct (fold_held s f C) as [w|] eqn:F|].
  - intros H; injection H as <-. pose proof (IH (fun y u Hy => Hb y u (or_intror Hy)) w eq_refl) as Hw.
    destruct (join_bound f (holds w) (holds v) W Hw (Hx v eq_refl)) as (u & Hu & _ & _ & Huw).
    unfold joined; rewrite Hu; exact Huw.
  - intros H; injection H as <-. exact (Hx v eq_refl).
  - apply IH. intros y u Hy; apply Hb; now right.
Qed.

(* With a bound of every layer, the fold is defined where a layer holds a
   value, and above each. *)
Lemma fold_above s f C w0 :
  (forall x v, In x C -> layer_value s f x = Some v -> le f (holds v) w0) ->
  forall x v, In x C -> layer_value s f x = Some v -> exists r, fold_held s f C = Some r /\ le f (holds v) (holds r) /\ le f (holds r) w0.
Proof.
  induction C as [|y C IH]; cbn; [contradiction|]. intros Hb x v Hx Hv.
  pose proof (fun u => Hb y u (or_introl eq_refl)) as Hy. unfold layer_value in Hy.
  assert (HC : forall z u, In z C -> layer_value s f z = Some u -> le f (holds u) w0) by (intros z u Hz Hu; apply (Hb z u); [right; exact Hz|exact Hu]).
  fold (fold_held s f C).
  destruct (assoc fact_eqb (layer_facts s y) f) as [a|] eqn:E.
  - destruct (fold_held s f C) as [w|] eqn:F.
    + assert (Hw : le f (holds w) w0) by (exact (fold_below s f C w0 HC w F)).
      destruct (join_bound f (holds w) (holds a) w0 Hw (Hy a eq_refl)) as (u & Hu & Hwu & Hau & Huw).
      exists (joined L f w a). unfold joined; rewrite Hu; cbn. split; [reflexivity|]. split; [|exact Huw].
      destruct Hx as [<-|Hx].
      * unfold layer_value in Hv; rewrite E in Hv; injection Hv as <-; exact Hau.
      * destruct (IH HC x v Hx Hv) as (r & Hr & Hvr & _). assert (Er : r = w) by (unfold fold_held in *; congruence); subst r.
        exact (le_trans _ _ _ _ Hvr Hwu).
    + exists a. split; [reflexivity|]. split; [|exact (Hy a eq_refl)].
      destruct Hx as [<-|Hx].
      * unfold layer_value in Hv; rewrite E in Hv; injection Hv as <-; apply le_refl.
      * destruct (IH HC x v Hx Hv) as (r & Hr & _). unfold fold_held in *; congruence.
  - destruct Hx as [<-|Hx]; [unfold layer_value in Hv; rewrite E in Hv; discriminate|].
    exact (IH HC x v Hx Hv).
Qed.
End Order.

Lemma in_picks {A} (p : item -> option A) I a : In a (picks p I) -> exists i, In i I /\ p i = Some a.
Proof.
  unfold picks; intros H. apply in_flat_map in H as (i & Hi & H).
  destruct (p i) eqn:E; [|contradiction]. destruct H as [<-|[]]. eauto.
Qed.

Lemma fact_eqb_true a b : fact_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; intros H; apply Nat.eqb_eq in H; now subst. Qed.

Lemma assoc_in {B} f (l : list (fact * B)) v : assoc fact_eqb l f = Some v -> In (f, v) l.
Proof.
  induction l as [|[f' v'] l IH]; cbn; [discriminate|].
  destruct (fact_eqb f f') eqn:E; [intros H; injection H as <-; apply fact_eqb_true in E; subst; now left|].
  intros H; right; auto.
Qed.

(* The group a well-formed... information holds under a name, by its items. *)
Lemma found_from_items I x h :
  find_group (state_of I) x = Some h -> exists u k a, In (IGroup x u k a) I /\ h = group_from I x u k a.
Proof.
  unfold find_group; intros F. pose proof (find_some _ _ F) as [Hh E].
  change (groups (state_of I)) with (picks (fun i => match i with IGroup g up k a => Some (group_from I g up k a) | _ => None end) I) in Hh.
  apply in_picks in Hh as (i & Hi & Hp). destruct i; try discriminate. injection Hp as <-.
  cbn in E. apply same_path_true in E. subst. eauto.
Qed.

Section Rises.
Variable L : language.

Lemma layer_from_items I ts x f v :
  layer_value (with_tasks (state_of I) ts) f x = Some v -> In (IFact x f v) I.
Proof.
  unfold layer_value, layer_facts. change (find_group (with_tasks (state_of I) ts) x) with (find_group (state_of I) x).
  destruct (find_group (state_of I) x) as [h|] eqn:F; [|discriminate].
  destruct (found_from_items I x h F) as (u & k & a & _ & ->).
  intros H. apply assoc_in in H. rewrite group_from_picks in H. cbn in H.
  apply in_picks in H as (i & Hi & Hp). destruct i; try discriminate. cbn in Hp.
  destruct (same_path x g) eqn:E; [|discriminate]. injection Hp as -> ->. apply same_path_true in E; now subst.
Qed.

Lemma held_groups s1 s2 g f : groups s1 = groups s2 -> held L s1 g f = held L s2 g f.
Proof. intros G; unfold held; rewrite (chain_groups _ _ _ G). destruct s1, s2; cbn in G; subst; reflexivity. Qed.

Lemma conflicting_groups s1 s2 g x : groups s1 = groups s2 -> conflicting_in L s1 g x = conflicting_in L s2 g x.
Proof. intros G; unfold conflicting_in, marked; apply marked_as_groups, G. Qed.

Lemma clash_free_groups s1 s2 : groups s1 = groups s2 -> clash_free L s1 -> clash_free L s2.
Proof.
  intros G Hc g f Hf. rewrite <- (failed_at_of_groups _ _ _ G) in Hf. destruct (Hc g f Hf) as (w & Hw).
  exists w. intros x v Hx Hv. apply (Hw x v); [now rewrite (chain_groups _ _ _ G)|].
  unfold layer_facts, find_group in *; now rewrite G.
Qed.

Lemma fold_some s f C r : fold_held L s f C = Some r -> exists x v, In x C /\ layer_value s f x = Some v.
Proof.
  induction C as [|x C IH]; cbn; [discriminate|]. unfold layer_value.
  destruct (assoc fact_eqb (layer_facts s x) f) as [v|] eqn:E; [intros _; exists x, v; auto|].
  intros H. destruct (IH H) as (y & u & Hy & Hu). exists y, u; auto.
Qed.

(* Of chains, in a well-formed state and between two: a chain read from a
   group on [g]'s chain stays on [g]'s chain; and where nothing on the
   less information's chain of a task's group has failed in the more,
   that chain is on its chain in the more, each group on it being
   covered, so held there under the same parent. *)
Definition chains_nest : Prop :=
  forall s g x z, wf L s -> In x (chain s g) -> In z (chain s x) -> In z (chain s g).

(* What the more covers of the less, as `rises` asks it: what is not a
   task and lies inside no group the more has failed. *)
Definition covers_outside_failed (I J : list item) : Prop :=
  forall j, In j I -> (forall u, j <> ITask u) ->
    (forall g x, item_group j = Some g -> In x (chain (state_of I) g) -> failed_at (state_of J) x = false) ->
    covered L (state_of J) j.

Definition chains_rise : Prop :=
  forall I J t, covers_outside_failed I J -> chain_unfailed I J t ->
    wf L (with_tasks (state_of I) [t]) -> wf L (with_tasks (state_of J) [t]) ->
    forall x, In x (chain (with_tasks (state_of I) [t]) (group_of t)) -> In x (chain (with_tasks (state_of J) [t]) (group_of t)).


Theorem chains_nest_holds : chains_nest.
Proof. intros s g x z W Hx Hz. exact (Chains.chain_suffix L s g x W (wf_rooted L s W) Hx z Hz). Qed.

Lemma group_item_back s g u k a : In (IGroup g u k a) (items_of s) ->
  exists h, In h (groups s) /\ gid h = g /\ up h = u /\ kind_of_group h = k.
Proof.
  unfold items_of. intros H. apply in_app_or in H as [H|H].
  - apply in_flat_map in H as (h & Hh & H). unfold group_items in H. destruct H as [E|H].
    + injection E as E1 E2 E3 _. eauto.
    + exfalso. repeat (apply in_app_or in H as [H|H]); try (apply in_map_iff in H as (? & E & _); discriminate E).
      destruct (main h); [destruct H as [E|[]]; discriminate E|destruct H].
  - exfalso. repeat (apply in_app_or in H as [H|H]); apply in_map_iff in H as (? & E & _); discriminate E.
Qed.

(* Two climbs that each end where they stop, through groups whose parents
   the two states agree on, are one. *)
Lemma climb_same s s' n m g : Chains.stops s (last (climb n s g) [0]) = true -> Chains.stops s' (last (climb m s' g) [0]) = true ->
  (forall y, In y (climb n s g) -> up_of s' y = up_of s y) -> climb m s' g = climb n s g.
Proof.
  revert g m. induction n as [|n IH]; intros g m St St' U.
  - assert (Sg : Chains.stops s' g = true) by (unfold Chains.stops in *; rewrite (U g (or_introl eq_refl)); exact St).
    destruct m; [reflexivity|]. rewrite Chains.climb_step, Sg. reflexivity.
  - assert (E : Chains.stops s' g = Chains.stops s g)
      by (unfold Chains.stops; rewrite (U g ltac:(destruct (Covering.climb_head (S n) s g) as [r ->]; now left)); reflexivity).
    rewrite Chains.climb_step in St, U |- *. destruct (Chains.stops s g) eqn:Sg.
    + destruct m; [reflexivity|]. rewrite Chains.climb_step, E. reflexivity.
    + destruct m as [|m]; [cbn in St'; congruence|]. rewrite Chains.climb_step, E. f_equal.
      rewrite Chains.climb_step, E, Chains.last_cons_ne in St' by apply Chains.climb_not_nil.
      rewrite Chains.last_cons_ne in St by apply Chains.climb_not_nil.
      rewrite (U g (or_introl eq_refl)) in St' |- *. apply IH; [exact St|exact St'|intros y Hy; apply U; now right].
Qed.

Section Same.
Variables (I J : list item) (t : task).
Let SI := with_tasks (state_of I) [t].
Let SJ := with_tasks (state_of J) [t].
Hypothesis Hcov : covers_outside_failed I J.
Hypothesis Hun : chain_unfailed I J t.
Hypothesis WI : wf L SI.
Hypothesis WJ : wf L SJ.

(* Each group on the less's chain of the task's group is covered, so held
   in the more under the same parent and of the same kind. *)
Lemma chain_found y : In y (chain SI (group_of t)) ->
  exists h h', find_group SI y = Some h /\ find_group SJ y = Some h' /\ up h' = up h /\ kind_of_group h' = kind_of_group h.
Proof.
  intros Hy. set (g := group_of t) in *.
  assert (Fy : exists h, find_group SI y = Some h).
  { destruct (climb_in L SI _ g y WI Hy) as [->|Hin].
    - pose proof (wf_tasks_in_groups L SI WI) as T. unfold tasks_in_groups in T. cbn in T. rewrite andb_true_r in T.
      apply existsb_exists in T as (h & Hh & E). apply same_path_true in E. exists h. unfold g. rewrite <- E.
      unfold find_group. destruct (find (fun x => same_path (gid x) (gid h)) (groups SI)) as [x|] eqn:F.
      + apply find_some in F as [Hx Ex]. apply same_path_true in Ex. f_equal. exact (names_apart_one SI x h (wf_names_apart L SI WI) Hx Hh Ex).
      + exfalso. apply (find_none _ _ F h) in Hh. rewrite same_path_refl in Hh. discriminate.
    - apply in_map_iff in Hin as (h & <- & Hh). exists h.
      unfold find_group. destruct (find (fun x => same_path (gid x) (gid h)) (groups SI)) as [x|] eqn:F.
      + apply find_some in F as [Hx Ex]. apply same_path_true in Ex. f_equal. exact (names_apart_one SI x h (wf_names_apart L SI WI) Hx Hh Ex).
      + exfalso. apply (find_none _ _ F h) in Hh. rewrite same_path_refl in Hh. discriminate. }
  destruct Fy as (h & F). exists h.
  pose proof F as F0. change (find_group (state_of I) y = Some h) in F0.
  destruct (found_from_items I y h F0) as (u & k & a & Hi & Eh).
  assert (Fu : forall x, In x (chain (state_of I) y) -> failed_at (state_of J) x = false).
  { intros x Hx. rewrite (chain_groups (state_of I) SI y eq_refl) in Hx. apply Hun.
    rewrite (chain_groups (state_of I) SI (group_of t) eq_refl). exact (Chains.chain_suffix L SI g y WI (wf_rooted L SI WI) Hy x Hx). }
  destruct (Hcov _ Hi ltac:(discriminate) ltac:(intros g' x E; injection E as <-; exact (Fu x))) as [(g' & E & Fg)|Hin].
  { injection E as <-. rewrite (Fu y (chain_has _ _)) in Fg. discriminate. }
  destruct (group_item_back _ _ _ _ _ Hin) as (h' & Hh' & Gh' & Uh' & Kh'). exists h'.
  split; [exact F|]. split; [|rewrite Eh; split; assumption].
  unfold find_group. destruct (find (fun x => same_path (gid x) y) (groups SJ)) as [x|] eqn:Fx.
  - apply find_some in Fx as [Hx Ex]. apply same_path_eq in Ex. f_equal.
    apply (names_apart_one SJ x h' (wf_names_apart L SJ WJ) Hx Hh'). congruence.
  - exfalso. apply (find_none _ _ Fx h') in Hh'. rewrite Gh', same_path_refl in Hh'. discriminate.
Qed.

(* So every chain from a group on it is the same in both, and so is the
   kind of each group on it. *)
Lemma chains_same y : In y (chain SI (group_of t)) -> chain SJ y = chain SI y.
Proof.
  intros Hy. unfold chain at 1 2. apply climb_same.
  - exact (Chains.chain_stops L SI y WI (wf_rooted L SI WI)).
  - exact (Chains.chain_stops L SJ y WJ (wf_rooted L SJ WJ)).
  - intros z Hz. assert (Hz' : In z (chain SI (group_of t))) by exact (Chains.chain_suffix L SI _ y WI (wf_rooted L SI WI) Hy z Hz).
    destruct (chain_found z Hz') as (h & h' & F & F' & U & _). unfold up_of. now rewrite F, F'.
Qed.

Lemma kinds_same y : In y (chain SI (group_of t)) -> kind_at SJ y = kind_at SI y.
Proof. intros Hy. destruct (chain_found y Hy) as (h & h' & F & F' & _ & K). unfold kind_at. now rewrite F, F'. Qed.

Lemma frame_in s g : In (frame_of s g) (chain s g).
Proof.
  unfold frame_of. destruct (filter _ (chain s g)) as [|x l] eqn:F; [apply chain_has|].
  cbn. assert (Hx : In x (filter (fun h => negb (through s h)) (chain s g))) by (rewrite F; now left).
  now apply filter_In in Hx as [Hx _].
Qed.

Lemma frame_same : frame_of SJ (group_of t) = frame_of SI (group_of t).
Proof.
  unfold frame_of. rewrite (chains_same _ (chain_has _ _)). f_equal. apply filter_ext_in.
  intros h Hh. unfold through. now rewrite (kinds_same h Hh).
Qed.

(* Where the less takes a tell of a fact, the more does: the frame, its
   kind and a try inside it not failed are on the chain. *)
Lemma takes_tell_rises f : takes_tell L SI (group_of t) f = true -> takes_tell L SJ (group_of t) f = true.
Proof.
  unfold takes_tell. rewrite frame_same. set (g := group_of t). pose proof (frame_in SI g) as Hfr.
  rewrite (kinds_same _ Hfr). set (fr := frame_of SI g) in *.
  destruct (kind_at SI fr); try (intros H; exact H); (destruct (whole L f); [|intros H; exact H]); intros H;
    apply existsb_exists in H as (h & Hh & E); apply existsb_exists;
    (destruct (kind_of_group h) eqn:Kh; try discriminate E);
    repeat rewrite andb_true_iff in E; destruct E as ((Eb & Ew) & Ef);
    (assert (Hhg : In (gid h) (chain SI g))
       by (unfold within in Ew; apply existsb_exists in Ew as (z & Hz & Ez); apply same_path_true in Ez; subst z;
           exact (Chains.chain_suffix L SI g fr WI (wf_rooted L SI WI) Hfr _ Hz)));
    destruct (chain_found _ Hhg) as (h0 & h' & F & F' & _ & K);
    (assert (E0 : h0 = h)
       by (apply find_group_some in F as [Hh0 G0]; exact (names_apart_one SI h0 h (wf_names_apart L SI WI) Hh0 Hh G0)));
    subst h0; apply find_group_some in F' as [Hh' G'];
    exists h'; (split; [exact Hh'|]); rewrite K, Kh, Eb, G'; cbn [andb];
    (assert (Wf : within SJ fr (gid h) = true) by (unfold within; rewrite (chains_same fr Hfr); exact Ew));
    rewrite Wf; cbn [andb];
    rewrite (failed_at_of_groups SJ (state_of J) _ eq_refl), (Hun (gid h)) by (rewrite (chain_groups (state_of I) SI _ eq_refl); exact Hhg);
    reflexivity.
Qed.
End Same.

(* A join is above both it joins. *)
Lemma join_above f a b u : laws L -> join L f a b = Some u -> le L f a u /\ le L f b u.
Proof.
  intros ((_ & _ & _ & _ & Hi & Hc & Ha & _) & _) E. unfold le. split.
  - pose proof (Ha f a a b) as A. rewrite Hi, E in A. now rewrite <- A.
  - rewrite Hc in E. pose proof (Ha f b b a) as A. rewrite Hi, E in A. now rewrite <- A.
Qed.

Theorem chains_rise_holds : chains_rise.
Proof.
  intros I J t Hcov Hun WI WJ x Hx. rewrite (chains_same I J t Hcov Hun WI WJ _ (chain_has _ _)). exact Hx.
Qed.

Section Held.
Hypothesis Hl : laws L.
Variables (I J : list item) (t : task).
Let SI := with_tasks (state_of I) [t].
Let SJ := with_tasks (state_of J) [t].
Hypothesis Hcov : covers_outside_failed I J.
Hypothesis Hun : chain_unfailed I J t.
Hypothesis WI : wf L SI.
Hypothesis WJ : wf L SJ.
Hypothesis Hq : quiet L (state_of J).

Lemma unfailed x : In x (chain SI (group_of t)) -> failed_at (state_of J) x = false.
Proof. intros Hx. apply Hun. now rewrite (chain_groups (state_of I) SI _ eq_refl). Qed.
Lemma unfailed_SJ x : In x (chain SI (group_of t)) -> failed_at SJ x = false.
Proof. intros Hx. rewrite (failed_at_of_groups SJ (state_of J) x eq_refl). now apply unfailed. Qed.

Lemma groups_SJ : groups SJ = groups (state_of J). Proof. reflexivity. Qed.

(* What the less information's view holds of a fact, the more holds as
   high. *)
Lemma held_rises f w : held L SI (group_of t) f = Some w -> exists R, held L SJ (group_of t) f = Some R /\ le L f (holds w) (holds R).
Proof.
  intros Hw. set (g := group_of t).
  assert (HfJ : failed_at SJ g = false) by (apply unfailed_SJ, chain_has).
  destruct (clash_free_groups _ _ (eq_sym groups_SJ) (proj2 Hq) g f HfJ) as (w0 & Hw0).
  assert (Hb : forall x v, In x (chain SJ g) -> layer_value SJ f x = Some v -> le L f (holds v) w0) by exact Hw0.
  (* each layer of the less is below a value the more holds on its chain *)
  assert (Hlayer : forall x a, In x (chain SI g) -> layer_value SI f x = Some a ->
            exists r, fold_held L SJ f (chain SJ x) = Some r /\ le L f (holds a) (holds r) /\ In x (chain SJ g)).
  { intros x a Hx Ha. pose proof (chains_rise_holds I J t Hcov Hun WI WJ x Hx) as HxJ.
    pose proof (layer_from_items I [t] x f a Ha) as Hi.
    destruct (Hcov _ Hi ltac:(discriminate)
                ltac:(intros g' z E Hz; injection E as <-; apply unfailed;
                      rewrite (chain_groups (state_of I) SI x eq_refl) in Hz; exact (chains_nest_holds SI g x z WI Hx Hz)))
      as [(g' & E & Hg')|(r & Hr & Hle)].
    - cbn in E; injection E as <-. exfalso. rewrite (unfailed x Hx) in Hg'. discriminate.
    - exists r. rewrite (held_groups _ SJ _ _ (eq_sym groups_SJ)) in Hr. split; [exact Hr|]. split; [exact Hle|exact HxJ]. }
  destruct (fold_some SI f (chain SI g) w Hw) as (x0 & a0 & Hx0 & Ha0).
  destruct (Hlayer x0 a0 Hx0 Ha0) as (r0 & Hr0 & _ & Hx0J).
  destruct (fold_some SJ f (chain SJ x0) r0 Hr0) as (y0 & b0 & Hy0 & Hb0).
  assert (Hy0g : In y0 (chain SJ g)) by exact (chains_nest_holds SJ g x0 y0 WJ Hx0J Hy0).
  destruct (fold_above L Hl SJ f (chain SJ g) w0 Hb y0 b0 Hy0g Hb0) as (R & HR & _ & _).
  (* every layer of the more's chain is below R *)
  assert (HRb : forall y b, In y (chain SJ g) -> layer_value SJ f y = Some b -> le L f (holds b) (holds R)).
  { intros y b Hy Hyb. destruct (fold_above L Hl SJ f (chain SJ g) w0 Hb y b Hy Hyb) as (R' & HR' & Hle & _).
    unfold fold_held in *; rewrite HR in HR'; injection HR' as <-; exact Hle. }
  exists R. split; [exact HR|].
  apply (fold_below L Hl SI f (chain SI g)); [|exact Hw].
  intros x a Hx Ha. destruct (Hlayer x a Hx Ha) as (r & Hr & Har & HxJ).
  apply (le_trans L Hl _ _ (holds r)); [exact Har|].
  apply (fold_below L Hl SJ f (chain SJ x)); [|exact Hr].
  intros y b Hy Hyb. apply (HRb y b); [exact (chains_nest_holds SJ g x y WJ HxJ Hy)|exact Hyb].
Qed.

Lemma picks_in {A} (p : item -> option A) l i a : In i l -> p i = Some a -> In a (picks p l).
Proof. intros Hi Hp. unfold picks. apply in_flat_map. exists i. split; [exact Hi|rewrite Hp; now left]. Qed.

Lemma verdict_in_items s b r : In (IVerdict b r) (items_of s) -> In (b, r) (verdicts s).
Proof.
  intros H. pose proof (picks_in (fun i => match i with IVerdict b r => Some (b, r) | _ => None end) _ _ (b, r) H eq_refl) as P.
  unfold items_of in P. rewrite !picks_app, picks_flat_map, !picks_map in P.
  rewrite (flat_map_none (fun h => picks _ (group_items h))) in P by (intros; now rewrite picks_no_group).
  cbn in P. rewrite ?flat_map_nil in P. rewrite flat_map_one in P by (intros []; reflexivity). cbn in P. now rewrite app_nil_r in P.
Qed.

Lemma gone_rises b : gone SI b = true -> gone SJ b = true.
Proof.
  unfold gone; intros H. apply existsb_exists in H as ([b' r] & He & E). apply existsb_exists. exists (b', r). split; [|exact E].
  change (verdicts SI) with (picks (fun i => match i with IVerdict b r => Some (b, r) | _ => None end) I) in He.
  apply in_picks in He as (i & Hi & Hp). destruct i; try discriminate. injection Hp as -> ->.
  destruct (Hcov _ Hi ltac:(discriminate) ltac:(discriminate)) as [(g & E' & _)|Hin]; [discriminate|].
  exact (verdict_in_items _ _ _ Hin).
Qed.

(* A fact the less information's task sees, the more sees as high. *)
Lemma seen_rises f w : seen L SI t f = Some w -> exists R, seen L SJ t f = Some R /\ le L f (holds w) (holds R).
Proof.
  unfold seen. destruct (block_eqb (owner L f) (works_for t)) eqn:B; [rewrite !orb_true_l; apply held_rises|].
  rewrite !orb_false_l. destruct (gone SI (owner L f)) eqn:G; [|intros H; discriminate H].
  rewrite (gone_rises _ G). apply held_rises.
Qed.

Lemma conflicting_SJ g x : conflicting_in L SJ g x = false.
Proof. rewrite (conflicting_groups SJ (state_of J)) by reflexivity. apply (proj1 Hq). Qed.

Lemma failed_SJ : failed_at SJ (group_of t) = false.
Proof. exact (unfailed_SJ _ (chain_has _ _)). Qed.
End Held.

Lemma value_eqb_eq a b : value_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; intros H; apply Nat.eqb_eq in H; now subst. Qed.
Lemma value_eqb_same a : value_eqb a a = true.
Proof. destruct a; cbn; apply Nat.eqb_refl. Qed.

Lemma equality_from_items I ts x e :
  In e (layer_equations (with_tasks (state_of I) ts) x) -> In (IEquality x e) I.
Proof.
  unfold layer_equations. change (find_group (with_tasks (state_of I) ts) x) with (find_group (state_of I) x).
  destruct (find_group (state_of I) x) as [h|] eqn:F; [|intros []].
  destruct (found_from_items I x h F) as (u & k & a & _ & ->).
  intros H. rewrite group_from_picks in H. cbn in H.
  apply in_picks in H as (i & Hi & Hp). destruct i; try discriminate. cbn in Hp.
  destruct (same_path x g) eqn:E; [|discriminate]. injection Hp as ->. apply same_path_true in E; now subst.
Qed.

(* A decision a view reads is held by an equality of a layer on its
   chain. *)
Lemma decision_layer s g x w : decision_of L s g x = Some w ->
  exists y e, In y (chain s g) /\ In e (layer_equations s y) /\ decision_in L x e = Some w.
Proof.
  unfold decision_of. cbv zeta.
  match goal with |- context [find ?P (chain s g)] => destruct (find P (chain s g)) as [y|] eqn:F end; [|discriminate].
  apply find_some in F as [Hy Ne]. intros E. exists y.
  destruct (flat_map _ (layer_equations s y)) as [|v l] eqn:D; [discriminate Ne|].
  destruct (forallb (value_eqb v) l); [injection E as <-|discriminate].
  assert (Hv : In v (flat_map (fun e => match decision_in L x e with Some w => [w] | None => [] end) (layer_equations s y)))
    by (rewrite D; now left).
  apply in_flat_map in Hv as (e & He & Hv). exists e. split; [exact Hy|]. split; [exact He|].
  destruct (decision_in L x e); [destruct Hv as [<-|[]]; reflexivity|destruct Hv].
Qed.

(* Where a layer on a group's chain decides [x], the group's view reads
   a decision of [x]: the decisions of one layer agree, the group not
   failed and [x]'s class not marked (`decisions_agree`). *)
Lemma decision_somewhere s g x y e : wf L s -> In g (map gid (groups s)) -> failed_at s g = false ->
  conflicting_in L s g (OnHole x) = false -> In y (chain s g) -> In e (layer_equations s y) -> decision_in L x e <> None ->
  exists w, decision_of L s g x = Some w.
Proof.
  intros W Hg Fg Cg Hy He Hd.
  assert (Pair : forall h e1 w1, In h (chain s g) -> In e1 (layer_equations s h) -> decision_in L x e1 = Some w1 ->
            In (x, w1) (flat_map (fun e => if by_rule e then match decided_side L e with Some d => [d] | None => [] end else [])
                                 (store_at s g))).
  { intros h e1 w1 Hh He1 D1. apply in_flat_map. exists e1. split; [unfold store_at; apply in_flat_map; eauto|].
    unfold decision_in in D1. destruct (by_rule e1); [|discriminate].
    destruct (decided_side L e1) as [[x' v]|]; [|discriminate].
    destruct (hole_eqb x x') eqn:E; [|discriminate]. apply Covering.hole_eqb_true in E. injection D1 as <-. subst. now left. }
  pose proof (wf_decisions_agree L s W) as A. unfold decisions_agree in A. rewrite forallb_forall in A.
  apply in_map_iff in Hg as (hg & Gg & Hhg). specialize (A hg Hhg). rewrite Gg, Fg in A. cbv zeta in A. cbn [orb] in A.
  unfold decision_of. cbv zeta.
  match goal with |- context [find ?P (chain s g)] => destruct (find P (chain s g)) as [h|] eqn:F end.
  - apply find_some in F as [Hh Ne]. cbn beta iota.
    destruct (flat_map _ (layer_equations s h)) as [|w1 rest] eqn:D; [discriminate Ne|]. exists w1.
    assert (Hin : forall w, In w (w1 :: rest) -> exists e1, In e1 (layer_equations s h) /\ decision_in L x e1 = Some w).
    { intros w Hw. rewrite <- D in Hw. apply in_flat_map in Hw as (e1 & He1 & Hw). exists e1. split; [exact He1|].
      destruct (decision_in L x e1); [destruct Hw as [<-|[]]; reflexivity|destruct Hw]. }
    replace (forallb (value_eqb w1) rest) with true; [reflexivity|]. symmetry. apply forallb_forall. intros w2 Hw2.
    destruct (Hin w1 (or_introl eq_refl)) as (e1 & He1 & D1). destruct (Hin w2 (or_intror Hw2)) as (e2 & He2 & D2).
    rewrite forallb_forall in A. specialize (A _ (Pair h e1 w1 Hh He1 D1)). rewrite forallb_forall in A.
    specialize (A _ (Pair h e2 w2 Hh He2 D2)). cbn [fst snd] in A. rewrite Covering.hole_eqb_refl, Cg in A.
    cbn in A. now rewrite orb_false_r in A.
  - exfalso. apply (find_none _ _ F y) in Hy. cbv beta in Hy.
    destruct (decision_in L x e) as [v|] eqn:E; [|now apply Hd].
    assert (Hv : In v (flat_map (fun e => match decision_in L x e with Some w => [w] | None => [] end) (layer_equations s y)))
      by (apply in_flat_map; exists e; rewrite E; split; [exact He|now left]).
    destruct (flat_map _ (layer_equations s y)); [destruct Hv|discriminate Hy].
Qed.

(* An equality its rule decided equates its hole and its value. *)
Lemma decided_pair e X v : laws L -> decided_side L e = Some (X, v) ->
  (one e = of_hole L X /\ other e = v) \/ (other e = of_hole L X /\ one e = v).
Proof.
  intros ((_ & _ & Hh & _) & _). unfold decided_side.
  destruct (shape_of L (one e)) eqn:S1;
    try (intros E; injection E as <- <-; left; split; [now apply Hh|reflexivity]);
    destruct (shape_of L (other e)) eqn:S2; try discriminate; intros E; injection E as <- <-; right; (split; [now apply Hh|reflexivity]).
Qed.

(* A class of a view whose store is held in another's is held in it. *)
Lemma same_class_lift s y g a b : incl (store_at s y) (store_at s g) -> same_class s y a b = true -> same_class s g a b = true.
Proof.
  intros Inc. rewrite !Classes.in_class_same. unfold class_of. apply Classes.classes_grow.
  intros e He. apply Covering.in_class_in, Inc, He.
Qed.

Section Classes.
Hypothesis Hl : laws L.
Variables (I J : list item) (t : task).
Let SI := with_tasks (state_of I) [t].
Let SJ := with_tasks (state_of J) [t].
Hypothesis Hcov : covers_outside_failed I J.
Hypothesis Hun : chain_unfailed I J t.
Hypothesis WI : wf L SI.
Hypothesis WJ : wf L SJ.

(* Each equality the less's view of the task's group holds, the more's
   view joins: by the closure of its layer's view, or by the same
   decision. *)
Lemma store_rises e : In e (store_at SI (group_of t)) -> same_class SJ (group_of t) (one e) (other e) = true.
Proof.
  intros He. set (g := group_of t) in *. unfold store_at in He. apply in_flat_map in He as (y & Hy & He).
  pose proof (chains_rise_holds I J t Hcov Hun WI WJ y Hy) as HyJ.
  pose proof (Chains.store_below L SJ g y WJ (wf_rooted L SJ WJ) HyJ) as Inc.
  destruct (Hcov _ (equality_from_items I [t] y e He) ltac:(discriminate)
              ltac:(intros g' z E Hz; injection E as <-; apply (unfailed I J t Hun);
                    rewrite (chain_groups (state_of I) SI y eq_refl) in Hz; exact (chains_nest_holds SI g y z WI Hy Hz)))
    as [(g' & E & Fy)|Hc].
  { injection E as <-. rewrite (unfailed I J t Hun y Hy) in Fy. discriminate. }
  cbn [covered] in Hc.
  assert (Same : same_class (state_of J) y (one e) (other e) = true -> same_class SJ g (one e) (other e) = true).
  { intros H. apply (same_class_lift SJ y); [exact Inc|]. now rewrite (same_class_groups SJ (state_of J) y _ _ eq_refl). }
  destruct (by_rule e); [|exact (Same Hc)].
  destruct (decided_side L e) as [[X v]|] eqn:D; [|exact (Same Hc)].
  rewrite <- (decision_of_with_tasks L (state_of J) [t]) in Hc. fold SJ in Hc.
  destruct (decision_layer SJ y X v Hc) as (z & e' & Hz & He' & Hd).
  unfold decision_in in Hd. destruct (by_rule e'); [|discriminate].
  destruct (decided_side L e') as [[X' v']|] eqn:D'; [|discriminate].
  destruct (hole_eqb X X') eqn:EX; [|discriminate]. apply Covering.hole_eqb_true in EX. injection Hd as ->. subst X'.
  assert (J' : same_class SJ g (one e') (other e') = true).
  { rewrite Classes.in_class_same. apply Covering.in_class_in, Inc. unfold store_at. apply in_flat_map. eauto. }
  destruct (decided_pair e X v Hl D) as [(E1 & E2)|(E1 & E2)], (decided_pair e' X v Hl D') as [(F1 & F2)|(F1 & F2)];
    rewrite E1, E2; rewrite F1, F2 in J'; [exact J'|now apply Classes.same_class_sym|now apply Classes.same_class_sym|exact J'].
Qed.

(* So each class of the less's view is in the more's. *)
Lemma class_rises a u : In u (class_of SI (group_of t) a) -> In u (class_of SJ (group_of t) a).
Proof.
  unfold class_of. apply Classes.classes_grow. intros e He. apply Classes.in_class_same, store_rises, He.
Qed.
End Classes.

(* What `heads_in` adds of a value. *)
Definition head_step (acc : list (head * nat)) (v : value) : list (head * nat) :=
  match shape_of L v with
  | HeadOver h ps => let k := head_key L h in
                     if existsb (fun e => head_eqb (fst e) k && Nat.eqb (snd e) (length ps)) acc then acc else acc ++ [(k, length ps)]
  | _ => acc
  end.

Lemma heads_in_fold vs : heads_in L vs = fold_left head_step vs [].
Proof. reflexivity. Qed.

Lemma fold_heads_grow vs acc : acc <> [] -> fold_left head_step vs acc <> [].
Proof.
  revert acc. induction vs as [|v vs IH]; intros acc N; [exact N|]. cbn. apply IH. unfold head_step.
  destruct (shape_of L v); try exact N. destruct (existsb _ acc); [exact N|]. destruct acc; [contradiction|discriminate].
Qed.

(* A list with a value of a head has a head. *)
Lemma fold_heads_some vs acc v h ps : In v vs -> shape_of L v = HeadOver h ps -> fold_left head_step vs acc <> [].
Proof.
  revert acc. induction vs as [|a vs IH]; intros acc Hv S; [destruct Hv|]. cbn. destruct Hv as [<-|Hv]; [|now apply IH].
  apply fold_heads_grow. unfold head_step. rewrite S. destruct (existsb _ acc) eqn:E; [|now destruct acc].
  destruct acc; [discriminate E|discriminate].
Qed.

(* A head a list has is of a value of the list. *)
Lemma fold_heads_member vs acc p : In p (fold_left head_step vs acc) ->
  In p acc \/ exists v h ps, In v vs /\ shape_of L v = HeadOver h ps.
Proof.
  revert acc. induction vs as [|a vs IH]; intros acc H; [now left|]. cbn in H.
  destruct (IH _ H) as [Ha|(v & h & ps & Hv & S)]; [|right; exists v, h, ps; split; [now right|exact S]].
  unfold head_step in Ha. destruct (shape_of L a) eqn:S; try now left.
  destruct (existsb _ acc); [now left|]. apply in_app_or in Ha as [Ha|Ha]; [now left|].
  right. exists a, h, parts. split; [now left|exact S].
Qed.


End Rises.

(* What the verbs `HeadOf`, `Decide`, `TellFact` and `Attempt` are proved
   from.
   - Each step reads the groups and the mode alone, so it steps alike in
     a state and in the information the state holds, beside the task
     alone (`beside`): the two ends hold the same groups, and every task
     the first holds is one the state held or the second holds. A
     decision at Root that meets another faults, and then neither keeps a
     task. With the end of a step (`ends_read_groups`), that is `local`
     (`local_of_beside`). A read by head and a decision tell through the
     meeting, which steps alike (`meeting_alike`).
   - An attempt replaces its task and adds a group, a task and a waiter, so
     it keeps what the state held where the end of a step does
     (`ends_grow`); it is taken wherever its group has not failed and its
     run is no choice's, so it rises with any information.
   - A read by head and a decision keep what the state held, but their
     task: they replace it, edit groups by keeping each layer and adding
     to it (`keeps_layers`), fail a group where two decisions meet, and
     tell through the meeting (`meeting_grows`). A decision at Root that
     meets another faults, which `grows` leaves out.
   - A fact told keeps what the state held, but its task: the value of a
     fact is covered by its layer's own entry (`held_above_first`), which
     a tell only raises (`rises_to`), and every other item keeps its cover
     through edits that leave every layer but the facts as it was
     (`views_kept`); a view that clashes fails its group.
   - A decision steps where its hole is made on its group's chain; on more
     information, where nothing on the less's chain has failed
     (`chain_unfailed`), the hole is made there too
     (`made_around_rises`). *)
From Stdlib Require Import List Bool PeanoNat.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.lemmas.Foundations fixpoint.Ends fixpoint.lemmas.Reads
  fixpoint.lemmas.Covering fixpoint.lemmas.WellFormed fixpoint.lemmas.Equate fixpoint.Meeting fixpoint.lemmas.KeepsNone fixpoint.lemmas.Edits.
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
  intros Hp Hs. unfold step_task in Hs. destruct (waits_for_ever _); [discriminate|]. destruct (ready_choice _ _); [discriminate|]. rewrite Hp in Hs.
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

(* What reads the frame of a group reads the groups alone. *)
Lemma frame_kind_groups s1 s2 g : groups s1 = groups s2 -> kind_at s1 (frame_of s1 g) = kind_at s2 (frame_of s2 g).
Proof.
  intros H. unfold frame_of, through, kind_at, find_group. rewrite (chain_groups _ _ _ H). now rewrite H.
Qed.

(* An attempt steps alike in a state and in the information it holds,
   beside the attempt alone: it opens the same group, task and waiter. *)
Lemma attempt_alike : steps_alike L (fun p => exists body k, p = Attempt body k).
Proof.
  intros s i t s' A _ _ (body & k & Hp) HA TA Hs.
  destruct (attempt_step s i t body k s' Hp Hs) as (Hf & Hc & ->).
  exists (attempted L A 0 t body k), [Task body [MainOf (advance (name t))] (asked t) (advance (name t)) (0 :: advance (name t))
                                           (works_for t) (origin_of t) (depends t)]. split.
  - unfold step_task. rewrite (step_not_waiting L _ _ _ _ Hs), (step_not_ready L _ _ _ _ Hs), (failed_alike s A _ HA), Hf, Hp, Hc. reflexivity.
  - unfold attempted. cbv zeta. rewrite (frame_kind_groups s A _ (proj1 HA)).
    destruct HA as (G & W & C & X & V & K & M).
    split; [unfold same_but_tasks; cbn; repeat split; first [f_equal; assumption | assumption]|].
    split; [cbn; reflexivity|]. cbn. rewrite TA. reflexivity.
Qed.



Lemma frame_of_groups s1 s2 g : groups s1 = groups s2 -> frame_of s1 g = frame_of s2 g.
Proof. intros H. unfold frame_of, through, kind_at, find_group. rewrite (chain_groups _ _ _ H). now rewrite H. Qed.



Lemma sources_alike s A t : same_but_tasks s A -> sources_of L A t = sources_of L s t.
Proof. intros (_ & _ & _ & _ & _ & _ & M). unfold sources_of, kept_sources. now rewrite M. Qed.


(* ------------------------------------------------------------ a step beside the task alone *)

(* [x] and [y] alike but their tasks, and every task [x] holds is one [s]
   held or [y] holds: where a step faults, it keeps no task at all. *)
Definition beside (s x y : state) : Prop :=
  same_but_tasks x y /\ forall u, In u (tasks x) -> In u (tasks s) \/ In u (tasks y).

Lemma beside_start s i t A ts : same_but_tasks s A -> tasks A = [t] -> beside s (replace s i ts) (replace A 0 ts).
Proof.
  intros HA TA. split; [now apply replace_alike|]. intros u Hu. cbn in Hu.
  apply in_app_or in Hu as [Hu|Hu]; [right|left; exact (in_of_without _ _ _ Hu)].
  rewrite (tasks_replace_alone A t 0 ts TA eq_refl). exact Hu.
Qed.

Lemma beside_edit s x y g e : beside s x y -> beside s (edit_group x g e) (edit_group y g e).
Proof.
  intros (H & T). destruct (edit_group_same x y g e H) as (H' & T1 & T2).
  split; [exact H'|]. rewrite T1, T2. exact T.
Qed.

Lemma beside_fault s x y f : beside s x y -> beside s (with_fault x f) (with_fault y f).
Proof.
  intros ((G & W & C & X & V & K & M) & _). split; [repeat split; cbn; assumption|]. intros u [].
Qed.

Lemma beside_meeting s x y r1 r2 : beside s x y -> alike_meeting x y r1 r2 -> beside s r1 r2.
Proof.
  intros ((G & W & C & X & V & K & M) & T) (G' & added & _ & (T1 & W1 & C1 & X1 & V1 & K1 & _ & M1) & (T2 & W2 & C2 & X2 & V2 & K2 & _ & M2)).
  split; [repeat split; congruence|].
  intros u Hu. rewrite T1 in Hu. rewrite T2.
  apply in_app_or in Hu as [Hu|Hu]; [right; apply in_or_app; now left|].
  destruct (T u Hu) as [Hs|Hy]; [now left|]. right. apply in_or_app. now right.
Qed.


(* ------------------------------------------------------------ a decision *)

Lemma decision_of_groups s1 s2 g x : groups s1 = groups s2 -> decision_of L s1 g x = decision_of L s2 g x.
Proof. intros H. unfold decision_of. rewrite (chain_groups _ _ _ H). same_groups; reflexivity. Qed.

Lemma own_decision_groups s1 s2 g x : groups s1 = groups s2 -> own_decision L s1 g x = own_decision L s2 g x.
Proof. intros H. unfold own_decision, layer_equations, find_group. now rewrite H. Qed.


Lemma made_around_groups s1 s2 g x : groups s1 = groups s2 -> made_around s1 g x = made_around s2 g x.
Proof.
  intros H. unfold made_around. rewrite (chain_groups _ _ _ H). apply existsb_ext. intros h.
  unfold made_of, find_group. now rewrite H.
Qed.


(* ------------------------------------------------------------ a read by head *)

Lemma fold_beside {A} s (F : state -> A -> state) l x y :
  (forall a b z, beside s a b -> beside s (F a z) (F b z)) -> beside s x y -> beside s (fold_left F l x) (fold_left F l y).
Proof. intros HF. revert x y. induction l as [|z l IH]; intros x y H; [exact H|]. cbn. apply IH. now apply HF. Qed.

Lemma make_parts_beside s x y g xh h n : beside s x y -> beside s (make_parts x g xh h n) (make_parts y g xh h n).
Proof.
  intros H. unfold make_parts.
  assert (G : groups x = groups y) by exact (proj1 (proj1 H)).
  assert (Hk : forall k, kind_at x k = kind_at y k) by (intros k; unfold kind_at, find_group; now rewrite G).
  rewrite G, (chain_groups _ _ g G).
  assert (Sc : filter (fun y0 => match kind_at x y0 with Trial _ => true | _ => false end) (chain y g)
             = filter (fun y0 => match kind_at y y0 with Trial _ => true | _ => false end) (chain y g))
    by (apply filter_ext'; intros k; now rewrite Hk).
  rewrite Sc.
  assert (Mk : forall sc, filter (fun k => existsb (hole_eqb xh) (made k) && within x (gid k) sc) (groups y)
                        = filter (fun k => existsb (hole_eqb xh) (made k) && within y (gid k) sc) (groups y))
    by (intros sc; apply filter_ext'; intros k; now rewrite (within_groups x y _ _ G)).
  rewrite Mk.
  apply fold_beside; [|exact H]. intros a b k Hab.
  apply fold_beside; [|exact Hab]. intros c d p Hcd. unfold made_in. now apply beside_edit.
Qed.

Lemma class_head_groups s1 s2 g x : groups s1 = groups s2 -> class_head L s1 g x = class_head L s2 g x.
Proof. intros H. unfold class_head, class_values. now rewrite (class_of_groups _ _ _ _ H). Qed.

(* An option's value, read without reducing it: `injection` reduces a
   tell's fuel. *)
Lemma some_inj {B} (a b : B) : Some a = Some b -> a = b.
Proof. intros E. injection E. tauto. Qed.


(* ------------------------------------------------------------ a hole made, read on a chain *)

(* A hole the information's group made is an item of it. *)
Lemma made_from_items I ts x y : In y (made_of (with_tasks (state_of I) ts) x) -> In (IMade x y) I.
Proof.
  unfold made_of. change (find_group (with_tasks (state_of I) ts) x) with (find_group (state_of I) x).
  destruct (find_group (state_of I) x) as [h|] eqn:F; [|intros []].
  destruct (found_from_items I x h F) as (u & k & a & _ & ->).
  intros H. rewrite group_from_picks in H. cbn in H.
  apply in_picks in H as (i & Hi & Hp). destruct i; try discriminate. cbn in Hp.
  destruct (same_path x g) eqn:E; [|discriminate]. injection Hp as ->. apply same_path_true in E; now subst.
Qed.

(* ------------------------------------------------------------ what a step reads *)

Lemma local_of_beside (P : prog -> Prop) :
  (forall s i t s' A, mode_of s = Running -> nth_error (tasks s) i = Some t -> P (program t) ->
     same_but_tasks s A -> tasks A = [t] -> step_task L s i t = Some s' ->
     exists s'', step_task L A 0 t = Some s'' /\ beside s s' s'') -> local L P.
Proof.
  intros Hal s i t s' Hl Hm Hwf Ht Hp Hs.
  destruct (alone_alike L s t Hwf Hm) as [HA TA].
  destruct (Hal s i t s' _ Hm Ht Hp HA TA Hs) as (s'' & Hs'' & (G & W & C & X & V & K & M) & T).
  exists s''; split; [exact Hs''|].
  destruct (ends_read_groups_holds L s' s'' G K M) as (G' & K' & T1' & W1 & C1 & X1 & V1 & _).
  destruct (ends_read_groups_holds L s'' s' (eq_sym G) (eq_sym K) (eq_sym M)) as (_ & _ & T2' & W2 & C2 & X2 & V2 & _).
  intros j Hj. unfold items_of in Hj |- *.
  rewrite G', T1', W1, C1, X1, V1, K' in Hj. rewrite T2', W2, C2, X2, V2.
  rewrite <- W, <- C, <- X, <- V.
  apply in_app_or in Hj as [Hj|Hj]; [right; now apply in_or_app; left|].
  apply in_app_or in Hj as [Hj|Hj].
  - apply in_map_iff in Hj as (u & <- & Hu). destruct (T u Hu) as [Hs1|Hs2].
    + left. apply in_or_app; right; apply in_or_app; left. now apply in_map.
    + right. apply in_or_app; right; apply in_or_app; left. now apply in_map.
  - right. apply in_or_app; right; apply in_or_app; right. exact Hj.
Qed.

Lemma beside_conflict s x y g c on : beside s x y -> beside s (met_conflict x g c on) (met_conflict y g c on).
Proof.
  intros ((G & W & C & X & V & K & M) & T).
  destruct (met_conflict_reads_groups x y g c on G M) as (G' & C1 & (T1 & W1 & C1' & X1 & V1 & F1 & M1)).
  destruct (met_conflict_reads_groups y x g c on (eq_sym G) (eq_sym M)) as (_ & C2 & (T2 & W2 & C2' & X2 & V2 & F2 & M2)).
  split; [repeat split; congruence|]. rewrite T1, T2. exact T.
Qed.

Lemma meeting_depth_groups s1 s2 a b : groups s1 = groups s2 -> meeting_depth L s1 a b = meeting_depth L s2 a b.
Proof. intros H. unfold meeting_depth, universe, store_values. now rewrite H. Qed.

Lemma beside_equated s x y g by0 kept br a b : beside s x y ->
  beside s (equated L x g by0 kept br a b) (equated L y g by0 kept br a b).
Proof.
  intros H. pose proof H as ((G & _ & _ & _ & _ & _ & M) & _). unfold equated.
  rewrite (meeting_depth_groups x y a b G). apply (beside_meeting s x y); [exact H|]. now apply (proj1 (meeting_alike L _)).
Qed.

Lemma kept_sources_alike s A l : same_but_tasks s A -> kept_sources A l = kept_sources s l.
Proof. intros (_ & _ & _ & _ & _ & _ & M). unfold kept_sources. now rewrite M. Qed.

(* ------------------------------------------------------------ a decision *)

Lemma two_decisions_beside s x y g xd : beside s x y -> beside s (two_decisions L x g xd) (two_decisions L y g xd).
Proof.
  intros H. unfold two_decisions. rewrite (kept_sources_alike y x _ (same_sym _ _ (proj1 H))).
  now apply beside_conflict.
Qed.

Lemma decided_in_beside s x y g by_ kept xd v : beside s x y ->
  beside s (decided_in L x g by_ kept xd v) (decided_in L y g by_ kept xd v).
Proof.
  intros H. pose proof H as ((G & _ & _ & _ & _ & _ & M) & _). unfold decided_in. cbv zeta.
  rewrite (marked_as_groups x y _ _ _ G), (decision_of_groups x y _ _ G), M.
  assert (Kt : forall a b, beside s a b ->
            beside s (match mode_of y with Running => a | Explaining => add_equation a g (Equality (of_hole L (decided_hole xd)) v (told_from by_) true) end)
                     (match mode_of y with Running => b | Explaining => add_equation b g (Equality (of_hole L (decided_hole xd)) v (told_from by_) true) end)).
  { intros a b Hab. destruct (mode_of y); [exact Hab|now apply beside_edit]. }
  destruct (marked_as y g is_unequal _); [now apply Kt|].
  destruct (decision_of L y g (decided_hole xd)) as [w|].
  - destruct (value_eqb w v); apply Kt; [exact H|now apply two_decisions_beside].
  - rewrite G. erewrite (filter_ext' _ _ (groups y)) at 1;
      [|intros h; rewrite (strictly_groups x y _ _ G), (own_decision_groups x y _ _ G); reflexivity].
    apply beside_equated. apply fold_beside; [|exact H]. intros a b z Hab. now apply two_decisions_beside.
Qed.

Lemma decide_beside s i t s' A : (exists x v k, program t = Decide x v k) ->
  same_but_tasks s A -> tasks A = [t] -> step_task L s i t = Some s' ->
  exists s'', step_task L A 0 t = Some s'' /\ beside s s' s''.
Proof.
  intros (x & v & k & Hp) HA TA Hs.
  unfold step_task in Hs |- *. destruct (waits_for_ever _); [discriminate|]. destruct (ready_choice _ _); [discriminate|]. rewrite (failed_alike s A _ HA).
  destruct (failed_at s (group_of t)); [discriminate|]. rewrite Hp in Hs |- *.
  destruct (keeping (stack t) (KeptDecide x v)).
  { apply some_inj in Hs. subst s'. eexists; split; [reflexivity|]. unfold kept_step. exact (beside_start s i t A _ HA TA). }
  rewrite (made_around_groups A s _ _ (eq_sym (proj1 HA))), (sources_alike s A t HA).
  destruct (made_around s (group_of t) (decided_hole x)); [|discriminate]. injection Hs as <-.
  eexists; split; [reflexivity|]. unfold decide. apply decided_in_beside. exact (beside_start s i t A _ HA TA).
Qed.

(* ------------------------------------------------------------ a read by head *)

Lemma head_of_beside s i t s' A : (exists x k, program t = HeadOf x k) ->
  same_but_tasks s A -> tasks A = [t] -> step_task L s i t = Some s' ->
  exists s'', step_task L A 0 t = Some s'' /\ beside s s' s''.
Proof.
  intros (x & k & Hp) HA TA Hs. pose proof (proj1 HA) as G.
  unfold step_task in Hs |- *. destruct (waits_for_ever _); [discriminate|]. destruct (ready_choice _ _); [discriminate|]. rewrite (failed_alike s A _ HA).
  destruct (failed_at s (group_of t)); [discriminate|]. rewrite Hp in Hs |- *.
  rewrite (frozen_read_alike s A t HA). destruct (frozen_read s t) as [[p0 from0]|].
  { rewrite (reading_alike s A t p0 from0 HA). apply some_inj in Hs. subst s'.
    eexists; split; [reflexivity|exact (beside_start s i t A _ HA TA)]. }
  assert (HR : head_read_of L A (group_of t) x = head_read_of L s (group_of t) x)
    by (unfold head_read_of; now rewrite (class_head_groups A s _ _ (eq_sym G)), (decision_of_groups A s _ _ (eq_sym G))).
  rewrite (read_alike L A s t (same_sym _ _ HA)), HR.
  destruct (read L s t) as [[p from]|]; [|discriminate].
  destruct (head_read_of L s (group_of t) x) as [[w|h n]|]; [| |discriminate]; cbv zeta in Hs |- *.
  { rewrite (reading_alike s A t p from HA). apply some_inj in Hs; subst s'.
    eexists; split; [reflexivity|exact (beside_start s i t A _ HA TA)]. }
  rewrite (reading_alike s A t p from HA), (kept_sources_alike s A from HA).
  destruct (keeping (stack t) (KeptRead x h n)).
  { apply some_inj in Hs; subst s'; eexists; split; [reflexivity|exact (beside_start s i t A _ HA TA)]. }
  all: apply some_inj in Hs; subst s'; unfold read_head; eexists; split; [reflexivity|].
  all: pose proof (beside_start s i t A [reading s t p from] HA TA) as H1.
  all: rewrite (same_class_groups (replace A 0 [reading s t p from]) s _ _ _ (eq_sym G)),
    (same_class_groups (replace s i [reading s t p from]) s _ _ _ eq_refl);
    destruct (same_class s (group_of t) (of_hole L x) (imitation L x h n)); [exact H1|].
  all: unfold tell; apply beside_equated; apply make_parts_beside; exact H1.
Qed.

(* ------------------------------------------------------------ a fact told *)

Lemma fold_beside_two {A} s (F G : state -> A -> state) l x y :
  (forall a b z, beside s a b -> beside s (F a z) (G b z)) -> beside s x y -> beside s (fold_left F l x) (fold_left G l y).
Proof. intros HF. revert x y. induction l as [|z l IH]; intros x y H; [exact H|]. cbn. apply IH. now apply HF. Qed.

Lemma explained_groups s1 s2 g : groups s1 = groups s2 -> mode_of s1 = mode_of s2 -> explained s1 g = explained s2 g.
Proof.
  intros H Hm.
  assert (A : attempt_of s1 g = attempt_of s2 g)
    by (unfold attempt_of, is_round, kind_at, find_group; rewrite (chain_groups _ _ _ H), H; reflexivity).
  unfold explained, kind_at, find_group; rewrite A, Hm, H; reflexivity.
Qed.

Lemma layer_facts_groups s1 s2 g : groups s1 = groups s2 -> layer_facts s1 g = layer_facts s2 g.
Proof. intros H. unfold layer_facts, find_group. now rewrite H. Qed.

Lemma takes_tell_groups s1 s2 g f : groups s1 = groups s2 -> takes_tell L s1 g f = takes_tell L s2 g f.
Proof.
  intros H. unfold takes_tell. rewrite (frame_of_groups s1 s2 g H). unfold kind_at, find_group. rewrite H.
  destruct (find _ (groups s2)) as [k|]; [destruct (kind_of_group k)|]; try reflexivity; destruct (whole L f); try reflexivity;
    apply existsb_ext; intros h; destruct (kind_of_group h); try reflexivity;
    now rewrite (within_groups s1 s2 _ _ H), (failed_at_of_groups s1 s2 _ H).
Qed.

Lemma clashed_beside s x y g f from : beside s x y -> beside s (clashed x g f from) (clashed y g f from).
Proof.
  intros H. pose proof H as ((G & _ & _ & _ & _ & _ & M) & _). unfold clashed.
  rewrite (layer_facts_groups x y g G), (kept_sources_alike y x _ (same_sym _ _ (proj1 H))), (explained_groups x y g G M).
  destruct (explained y g); [apply beside_edit|]; now apply beside_conflict.
Qed.

Lemma told_fold_beside s a b g f from : beside s a b ->
  beside s (fold_left (fun s' h => if strictly a (gid h) g && negb (failed_at s' (gid h)) && negb (marked s' (gid h) (OfFact f))
                                      && match view_join L a (gid h) f with Clashed => true | _ => false end
                                   then clashed s' (gid h) f from else s') (outside_in a (groups a)) a)
           (fold_left (fun s' h => if strictly b (gid h) g && negb (failed_at s' (gid h)) && negb (marked s' (gid h) (OfFact f))
                                      && match view_join L b (gid h) f with Clashed => true | _ => false end
                                   then clashed s' (gid h) f from else s') (outside_in b (groups b)) b).
Proof.
  intros H. pose proof H as ((G & _ & _ & _ & _ & _ & _) & _). rewrite (outside_in_groups a b (groups a) G), G at 1.
  apply fold_beside_two; [|exact H]. intros c d z Hcd. pose proof Hcd as ((Gc & _ & _ & _ & _ & _ & _) & _).
  unfold marked. rewrite (strictly_groups a b _ _ G), (view_join_groups L a b _ _ G), (failed_at_of_groups c d _ Gc),
    (marked_as_groups c d _ _ _ Gc).
  destruct (_ && _); [now apply clashed_beside|exact Hcd].
Qed.

Lemma told_in_beside s x y g f v : beside s x y ->
  match told_in L x g f v, told_in L y g f v with
  | Some a, Some b => beside s a b | None, None => True | _, _ => False end.
Proof.
  intros H. pose proof H as ((G & _ & _ & _ & _ & _ & M) & _). unfold told_in.
  assert (Mk : marked x g (OfFact f) = marked y g (OfFact f)) by (unfold marked; apply marked_as_groups, G).
  rewrite Mk, (explained_groups x y g G M), (view_join_groups L x y _ _ G), (layer_facts_groups x y g G).
  destruct (marked y g (OfFact f)); [destruct (explained y g); [now apply beside_conflict|exact H]|].
  destruct (negb _); [exact I|]. cbv zeta. apply told_fold_beside.
  destruct (assoc fact_eqb (layer_facts y g) f) as [o|]; [destruct (join L f (holds o) (holds v))|];
    first [now apply beside_edit | exact H].
Qed.

Lemma met_conflict_tasks x g c on : tasks (met_conflict x g c on) = tasks x.
Proof. exact (proj1 (proj2 (proj2 (met_conflict_reads_groups x x g c on eq_refl eq_refl)))). Qed.

Lemma clashed_tasks x g f from : tasks (clashed x g f from) = tasks x.
Proof. unfold clashed. destruct (explained _ g); rewrite ?tasks_edit_group; apply met_conflict_tasks. Qed.

Lemma fold_tasks {A} (F : state -> A -> state) l x : (forall s' z, tasks (F s' z) = tasks s') -> tasks (fold_left F l x) = tasks x.
Proof. intros HF. revert x. induction l as [|z l IH]; intros x; [reflexivity|]. cbn. now rewrite IH, HF. Qed.

Lemma told_in_tasks x g f v a : told_in L x g f v = Some a -> tasks a = tasks x.
Proof.
  unfold told_in. destruct (marked x g (OfFact f)).
  - intros E. injection E as <-. destruct (explained x g); [apply met_conflict_tasks|reflexivity].
  - destruct (negb _); [discriminate|]. cbv zeta. intros E. injection E as <-.
    match goal with |- tasks (fold_left _ _ ?s1) = _ => assert (T1 : tasks s1 = tasks x) end.
    { destruct (assoc _ _ _) as [o|]; [destruct (join L f (holds o) (holds v))|]; unfold fact_tell_in; rewrite ?tasks_edit_group; reflexivity. }
    rewrite fold_tasks; [exact T1|]. intros s' h. destruct (_ && _); [apply clashed_tasks|reflexivity].
Qed.

(* A fact told beside: each of its ways reads the groups and the mode alone. *)
Lemma fact_told_beside s x y g from mine f v : beside s x y ->
  match fact_told L x g from mine f v, fact_told L y g from mine f v with
  | Some a, Some b => beside s a b | None, None => True | _, _ => False end.
Proof.
  intros H. pose proof H as ((G & _ & _ & _ & _ & _ & M) & _).
  unfold fact_told. cbv zeta.
  rewrite (takes_tell_groups x y _ _ G), (kept_sources_alike y x _ (same_sym _ _ (proj1 H))), (held_groups L x y _ _ G).
  destruct (takes_tell L y g f).
  - pose proof (told_in_beside s x y g f (Told v from) H) as T.
    destruct (told_in L x g f _), (told_in L y g f _); try contradiction; [exact T|now apply clashed_beside].
  - destruct (negb mine); [now apply beside_conflict|].
    destruct (held L y g f) as [w|]; [|exact I].
    destruct (join L f (holds w) v) as [u|]; [|now apply beside_conflict].
    destruct (value_eqb u (holds w)); [exact H|exact I].
Qed.

Lemma fact_told_tasks x g from mine f v a : fact_told L x g from mine f v = Some a -> tasks a = tasks x.
Proof.
  unfold fact_told. cbv zeta. destruct (takes_tell L x g f).
  - destruct (told_in L x g f _) as [a'|] eqn:T; intros E; apply some_inj in E; subst a; [exact (told_in_tasks _ _ _ _ _ T)|apply clashed_tasks].
  - destruct (negb mine); [intros E; apply some_inj in E; subst a; apply met_conflict_tasks|].
    destruct (held L x g f) as [w|]; [|discriminate].
    destruct (join L f (holds w) v) as [u|]; [|intros E; apply some_inj in E; subst a; apply met_conflict_tasks].
    destruct (value_eqb u (holds w)); [|discriminate]. intros E; apply some_inj in E; subst a. reflexivity.
Qed.

(* An action posted beside: the task or the choice it adds, both add. *)
Lemma post_in_beside s x y g a b deps : beside s x y -> beside s (post_in L x g a b deps) (post_in L y g a b deps).
Proof.
  intros H. pose proof H as ((G & _ & _ & _ & _ & _ & _) & _). unfold post_in. cbv zeta.
  rewrite (posted_here_groups x y _ _ G).
  destruct (posted_here y g (Performed a)); [exact H|].
  pose proof (beside_edit s x y g (fun h => with_posted h (Performed a :: posted h)) H) as P. unfold posting.
  destruct P as ((G1 & W1 & C1 & X1 & V1 & K1 & M1) & T1).
  destruct (Nat.eqb (stage L a) 0).
  - split; [repeat split; cbn; assumption|]. intros u [<-|Hu]; [right; now left|].
    destruct (T1 u Hu) as [Hs|Hy]; [now left|right; now right].
  - split; [repeat split; cbn; try assumption; congruence|]. exact T1.
Qed.

Lemma set_group_beside s x y h : beside s x y -> beside s (set_group x h) (set_group y h).
Proof.
  intros ((G & W & C & X & V & K & M) & T).
  split; [unfold set_group, with_groups; cbn; rewrite G; repeat split; assumption|exact T].
Qed.

Lemma beside_replace s i t A a b ts : nth_error (tasks s) i = Some t -> tasks A = [t] ->
  beside s a b -> tasks a = tasks s -> beside s (replace a i ts) (replace b 0 ts).
Proof.
  intros Ht TA ((G & W & C & X & V & K & M) & _) Ta. split; [repeat split; assumption|].
  intros u Hu. cbn in Hu. apply in_app_or in Hu as [Hu|Hu]; [right; cbn; apply in_or_app; now left|].
  left. rewrite <- Ta. exact (in_of_without _ _ _ Hu).
Qed.

Lemma tell_fact_beside s i t s' A : (exists f v k, program t = TellFact f v k) -> nth_error (tasks s) i = Some t ->
  same_but_tasks s A -> tasks A = [t] -> step_task L s i t = Some s' ->
  exists s'', step_task L A 0 t = Some s'' /\ beside s s' s''.
Proof.
  intros (f & v & k & Hp) Ht HA TA Hs. pose proof (proj1 HA) as G.
  unfold step_task in Hs |- *. destruct (waits_for_ever _); [discriminate|]. destruct (ready_choice _ _); [discriminate|]. rewrite (failed_alike s A _ HA).
  destruct (failed_at s (group_of t)); [discriminate|]. rewrite Hp in Hs |- *.
  rewrite (sources_alike s A t HA).
  assert (H0 : beside s s A) by (split; [exact HA|intros u Hu; now left]).
  pose proof (fact_told_beside s s A (group_of t) (sources_of L s t) (block_eqb (owner L f) (works_for t)) f v H0) as T.
  destruct (fact_told L s _ _ _ f v) as [a|] eqn:E; [|discriminate].
  destruct (fact_told L A _ _ _ f v) as [b|]; [|contradiction].
  destruct (keeping (stack t) (KeptFact f v)); apply some_inj in Hs; subst s'; eexists; (split; [reflexivity|]).
  - unfold kept_step. exact (beside_start s i t A _ HA TA).
  - exact (beside_replace s i t A a b _ Ht TA T (fact_told_tasks _ _ _ _ _ _ _ E)).
Qed.
(* ------------------------------------------------------------ what a step keeps *)

(* An attempt opens a fresh group under its task's, and keeps every item
   but its task. *)
Lemma attempt_keeps s i t s' : wf L s -> nth_error (tasks s) i = Some t -> (exists body k, program t = Attempt body k) ->
  step_task L s i t = Some s' -> keeps_views s s' t.
Proof.
  intros Hwf Ht (body & k & Hp) Hs.
  destruct (attempt_step s i t body k s' Hp Hs) as (_ & _ & ->).
  split; [exact (attempted_names_apart s i t body k Hwf Ht Hp)|].
  split; [intros j Hj Hne; apply items_opened; now apply (items_replace _ _ t)|].
  eapply (views_of_opened L s); [exact Hwf|reflexivity| |]; cbn [gid up].
  - pose proof (wf_opened_fresh L s Hwf) as Hf. unfold opened_fresh in Hf. rewrite forallb_forall in Hf.
    specialize (Hf t (nth_error_In _ _ Ht)). rewrite Hp in Hf. rewrite negb_true_iff in Hf.
    intros Hin. apply in_map_iff in Hin as (h & E & Hh).
    pose proof (existsb_false_in _ _ h Hf Hh) as X. cbn [existsb] in X. rewrite E, same_path_refl in X. discriminate X.
  - pose proof (wf_tasks_in_groups L s Hwf) as Hg. unfold tasks_in_groups in Hg. rewrite forallb_forall in Hg.
    pose proof (Hg t (nth_error_In _ _ Ht)) as Ht'. apply existsb_exists in Ht' as (h & Hh & E).
    apply same_path_true in E. rewrite <- E. now apply in_map.
Qed.


(* What a meeting leaves holds the fault it was given. *)
Lemma equated_faulted s g by0 kept br a b : names_apart s -> faulted (equated L s g by0 kept br a b) = faulted s.
Proof.
  intros D. unfold equated. destruct (proj1 (meeting_grown L (meeting_depth L s a b)) s g by0 kept br a b D) as [G|[_ G]];
    rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 G)))))))); [reflexivity|].
  unfold told_by_rule, add_equation, edit_group. destruct (find_group s g); reflexivity.
Qed.

Lemma equated_names_apart s g by0 kept br a b : names_apart s -> names_apart (equated L s g by0 kept br a b).
Proof.
  intros D. unfold equated. destruct (proj1 (meeting_grown L (meeting_depth L s a b)) s g by0 kept br a b D) as [G|[_ G]];
    [exact (names_apart_grown _ _ _ (proj1 G) D)|].
  apply (names_apart_grown _ _ _ (proj1 G)). apply names_apart_edit; [reflexivity|exact D].
Qed.

Lemma equated_grown r g by0 kept br a b : names_apart r -> grown (fun _ => True) r (equated L r g by0 kept br a b).
Proof.
  intros D. unfold equated.
  destruct (proj1 (meeting_grown L (meeting_depth L r a b)) r g by0 kept br a b D) as [Gr|[_ Gr]].
  - eapply grown_weaker; [|exact Gr]. intros; exact I.
  - eapply grown_trans; [apply add_equation_grown; [exact D|exact I]|].
    eapply grown_weaker; [|exact Gr]. intros; exact I.
Qed.

(* Two decisions met at [g]: Root faults; any other group fails. Either
   keeps what is covered where it does not fault. *)
Definition kept_or_faulted (j : item) (r : state) : Prop :=
  names_apart r /\ (faulted r = None -> covered L r j).

Lemma two_decisions_kept j r g' xd : kept_or_faulted j r -> kept_or_faulted j (two_decisions L r g' xd).
Proof.
  intros (D & C). unfold two_decisions.
  split; [now apply met_conflict_names_apart|].
  intros F. apply covered_met_conflict; [exact D|]. apply C. rewrite <- F.
  destruct (met_conflict_reads_groups r r g' (Conflict Unequal (kept_sources r [ReadOf (OfValue (of_hole L (decided_hole xd)))]))
              (Some (OfValue (of_hole L (decided_hole xd)))) eq_refl eq_refl) as (_ & _ & (_ & _ & _ & _ & _ & Fr & _)).
  now rewrite Fr.
Qed.

Lemma two_decisions_decision r g' xd g y : decision_of L (two_decisions L r g' xd) g y = decision_of L r g y.
Proof.
  unfold two_decisions.
  apply decision_of_kept, met_conflict_layers.
Qed.

Lemma fold_invariant {A} (P : state -> Prop) (F : state -> A -> state) l x :
  (forall r z, P r -> P (F r z)) -> P x -> P (fold_left F l x).
Proof. intros HF. revert x. induction l as [|z l IH]; intros x H; [exact H|]. cbn. apply IH, HF, H. Qed.

(* A decision keeps what the state held, but its task. *)
Lemma decide_grows : ends_grow L -> wf_clash_free L -> grows L (fun p => exists x v k, p = Decide x v k).
Proof.
  intros Hends Hcf s i t s' Hl Hm Hwf Ht (x & v & k & Hp) Hs Hf j Hj Hne.
  unfold step_task in Hs. destruct (waits_for_ever _); [discriminate|]. destruct (ready_choice _ _); [discriminate|]. destruct (failed_at s (group_of t)); [discriminate|]. rewrite Hp in Hs.
  assert (Ends : forall r, kept_or_faulted j r -> faulted (step_ends L r) = None -> covered L (step_ends L r) j).
  { intros r (D & C) F. apply Hends; [exact Hl|exact D|]. apply C.
    rewrite <- F. symmetry. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (ends_read_groups_holds L r r eq_refl eq_refl eq_refl)))))))). }
  destruct (keeping (stack t) (KeptDecide x v)) as [st|].
  { (* kept in the frame of an equation's run: the task alone is replaced *)
    apply some_inj in Hs. subst s'. unfold kept_step. apply Ends; [|exact Hf].
    split; [exact (wf_names_apart L s Hwf)|]. intros _. destruct j;
      try (apply covered_with_tasks; [intros ? E; discriminate E|]; apply (covered_running L s); [exact Hl|exact Hwf|exact Hm|now apply Hcf|exact Hj]).
    right. apply holds_task_in, task_item_back. now apply (items_replace s i t). }
  clear Ends.
  destruct (made_around s (group_of t) (decided_hole x)); [|discriminate]. apply some_inj in Hs. subst s'.
  set (s0 := replace s i [goes_on t k]).
  assert (D0 : names_apart s0) by exact (wf_names_apart L s Hwf).
  assert (C0 : kept_or_faulted j s0).
  { split; [exact D0|]. intros _. destruct j;
      try (apply covered_with_tasks; [intros ? E; discriminate E|]; apply (covered_running L s); [exact Hl|exact Hwf|exact Hm|now apply Hcf|exact Hj]).
    right. apply holds_task_in, task_item_back. now apply (items_replace s i t). }
  assert (Ends : forall r, kept_or_faulted j r -> faulted (step_ends L r) = None -> covered L (step_ends L r) j).
  { intros r (D & C) F. apply Hends; [exact Hl|exact D|]. apply C.
    rewrite <- F. symmetry. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (ends_read_groups_holds L r r eq_refl eq_refl eq_refl)))))))). }
  apply Ends; [|exact Hf]. clear Hf Ends. fold s0.
  unfold decide, decided_in. cbv zeta. replace (mode_of s0) with Running by (symmetry; exact Hm).
  destruct (marked_as s0 (group_of t) is_unequal _); [exact C0|].
  destruct (decision_of L s0 (group_of t) (decided_hole x)) as [w|] eqn:N.
  - destruct (value_eqb w v); [exact C0|now apply two_decisions_kept].
  - set (s1 := fold_left _ _ s0).
    assert (C1 : kept_or_faulted j s1) by (apply fold_invariant; [intros r z; apply two_decisions_kept|exact C0]).
    assert (N1 : decision_of L s1 (group_of t) (decided_hole x) = None)
      by (unfold s1; rewrite <- N; apply (fold_invariant (fun r => decision_of L r _ _ = decision_of L s0 _ _)); [intros r z E; now rewrite two_decisions_decision|reflexivity]).
    destruct C1 as (D1 & C1). split; [now apply equated_names_apart|].
    intros F. rewrite (equated_faulted s1 _ _ _ _ _ _ D1) in F.
    apply meeting_grows_holds; [exact Hl|exact D1| |exact (C1 F)].
    intros _ y w D. unfold decided_side in D. cbn [one other] in D. rewrite (proj1 (proj1 Hl)) in D.
    injection D as <- _. exact N1.
Qed.

Lemma faulted_edit_group r g e : faulted (edit_group r g e) = faulted r.
Proof. unfold edit_group. destruct (find_group r g); reflexivity. Qed.

Lemma met_conflict_faulted r g c on : faulted (met_conflict r g c on) = faulted r.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (met_conflict_reads_groups r r g c on eq_refl eq_refl))))))))). Qed.

Lemma clashed_faulted r g f from : faulted (clashed r g f from) = faulted r.
Proof. unfold clashed. destruct (explained _ g); rewrite ?faulted_edit_group; apply met_conflict_faulted. Qed.

Lemma told_in_faulted r g f v r' : told_in L r g f v = Some r' -> faulted r' = faulted r.
Proof.
  unfold told_in. destruct (marked r g (OfFact f)).
  - intros E. injection E as <-. destruct (explained r g); [apply met_conflict_faulted|reflexivity].
  - destruct (negb _); [discriminate|]. cbv zeta. intros E. injection E as <-.
    match goal with |- faulted (fold_left _ _ ?s1) = _ => assert (T1 : faulted s1 = faulted r) end.
    { destruct (assoc _ _ _) as [o|]; [destruct (join L f (holds o) (holds v))|]; unfold fact_tell_in; rewrite ?faulted_edit_group; reflexivity. }
    rewrite <- T1. apply (fold_invariant (fun q => faulted q = faulted _)); [|reflexivity].
    intros q h E. destruct (_ && _); [now rewrite clashed_faulted|exact E].
Qed.

(* What is covered and names apart, an edit that keeps the layers keeps. *)
Definition kept_apart (j : item) (r : state) : Prop := names_apart r /\ covered L r j.

Lemma edit_kept_apart j r a e : keeps_layers e -> kept_apart j r -> kept_apart j (edit_group r a e).
Proof. intros E (D & C). split; [apply names_apart_edit; [apply E|exact D]|now apply covered_edit]. Qed.

Lemma made_in_keeps_layers x : keeps_layers (fun h => if existsb (hole_eqb x) (made h) then h else with_made h (x :: made h)).
Proof.
  intros h. destruct (existsb _ _).
  - repeat split; try reflexivity; try apply incl_refl; first [intros F; exact F | intros i Hi; now left].
  - repeat split; try reflexivity; try apply incl_refl; try (apply incl_tl, incl_refl); [intros F; exact F|].
    intros i Hi; left. unfold group_items in *; cbn in *. destruct Hi as [Hi|Hi]; [now left|right].
    rewrite !in_app_iff in *. cbn in *. rewrite ?in_app_iff in *. tauto.
Qed.

Lemma made_in_kept_apart j r a y : kept_apart j r -> kept_apart j (made_in r a y).
Proof. apply edit_kept_apart, made_in_keeps_layers. Qed.

Lemma make_parts_kept_apart j r a y hd n : kept_apart j r -> kept_apart j (make_parts r a y hd n).
Proof.
  intros H. unfold make_parts. apply fold_invariant; [|exact H]. intros r' z H'.
  apply fold_invariant; [|exact H']. intros r'' p H''. now apply made_in_kept_apart.
Qed.

(* A read by head writes the parts of its imitation and the imitation's
   tell: each keeps the names apart and what is covered. *)
Lemma read_head_kept_apart j r g from x hd n : laws L -> kept_apart j r -> kept_apart j (read_head L r g from x hd n).
Proof.
  intros Hl C1. unfold read_head.
  destruct (same_class r g (of_hole L x) (imitation L x hd n)); [exact C1|].
  pose proof (make_parts_kept_apart j _ g x hd n C1) as (D2 & C2).
  unfold tell. split; [now apply equated_names_apart|].
  apply meeting_grows_holds; [exact Hl|exact D2|intros E; discriminate E|exact C2].
Qed.

(* A read by head keeps what the state held, but its task: outside an
   equation's run it writes the read (`read_head`); inside one it keeps
   the read in the run's frame, and the step replaces the task alone. *)
Lemma head_of_grows : ends_grow L -> wf_clash_free L -> grows L (fun p => exists x k, p = HeadOf x k).
Proof.
  intros Hends Hcf s i t s' Hl Hm Hwf Ht (x & k & Hp) Hs Hf j Hj Hne.
  unfold step_task in Hs. destruct (waits_for_ever _); [discriminate|]. destruct (ready_choice _ _); [discriminate|]. destruct (failed_at s (group_of t)); [discriminate|]. rewrite Hp in Hs.
  assert (Rep : forall u, kept_apart j (replace s i [u])).
  { intros u. split; [exact (wf_names_apart L s Hwf)|]. destruct j;
      try (apply covered_with_tasks; [intros ? E; discriminate E|]; apply (covered_running L s); [exact Hl|exact Hwf|exact Hm|now apply Hcf|exact Hj]).
    right. apply holds_task_in, task_item_back. now apply (items_replace s i t). }
  assert (Ends : forall r, kept_apart j r -> covered L (step_ends L r) j) by (intros r (D & C); now apply Hends).
  destruct (frozen_read s t) as [[p0 from0]|]; [apply some_inj in Hs; subst s'; apply Ends, Rep|].
  destruct (read L s t) as [[p from]|]; [|discriminate].
  destruct (head_read_of L s (group_of t) x) as [[w|hd n]|]; [| |discriminate].
  { apply some_inj in Hs; subst s'; apply Ends, Rep. }
  destruct (keeping (stack t) (KeptRead x hd n)); apply some_inj in Hs; subst s'; apply Ends;
    first [apply Rep | apply read_head_kept_apart; [exact Hl|apply Rep]].
Qed.
(* ------------------------------------------------------------ a decision rises *)

(* A hole the less information makes on the chain of the task's group,
   the more makes there too. *)
Lemma made_around_rises I J t y : covers_outside_failed L I J -> chain_unfailed I J t ->
  wf L (with_tasks (state_of I) [t]) -> wf L (with_tasks (state_of J) [t]) ->
  made_around (with_tasks (state_of I) [t]) (group_of t) y = true -> made_around (with_tasks (state_of J) [t]) (group_of t) y = true.
Proof.
  intros Hcov Hun WI WJ H. set (SI := with_tasks (state_of I) [t]) in *. set (SJ := with_tasks (state_of J) [t]) in *.
  unfold made_around in H. apply existsb_exists in H as (h & Hh & Hm). apply existsb_exists in Hm as (y' & Hy' & E).
  pose proof (made_from_items I [t] h y' Hy') as Hi.
  destruct (Hcov _ Hi ltac:(discriminate)
              ltac:(intros g' z Eg Hz; injection Eg as <-; apply (unfailed I J t Hun);
                    rewrite (chain_groups (state_of I) SI h eq_refl) in Hz; exact (chains_nest_holds L SI _ h z WI Hh Hz)))
    as [(g' & Eg & Hg')|Hin].
  - cbn in Eg; injection Eg as <-. rewrite (unfailed I J t Hun h Hh) in Hg'. discriminate.
  - cbn -[made_around] in Hin. pose proof (chains_rise_holds L I J t Hcov Hun WI WJ h Hh) as HhJ.
    unfold made_around in Hin |- *. rewrite <- (chain_groups SJ (state_of J) h eq_refl) in Hin.
    apply existsb_exists in Hin as (z & Hz & Ez). apply existsb_exists. exists z.
    split; [exact (chains_nest_holds L SJ _ h z WJ HhJ Hz)|]. rewrite <- (hole_eqb_true _ _ E) in Ez.
    exact Ez.
Qed.
(* ------------------------------------------------------------ a fact told keeps what was held *)

(* [s'] reads every view of [s] as [s] does, or more, but the facts. *)
Definition views_kept (s s' : state) : Prop :=
  length (groups s') = length (groups s) /\ tasks s' = tasks s /\
  forall g, up_of s' g = up_of s g /\ layer_equations s' g = layer_equations s g /\
            incl (made_of s g) (made_of s' g) /\ incl (posted_of s g) (posted_of s' g) /\
            (failed_here s g = true -> failed_here s' g = true).

Lemma chain_views s s' g : views_kept s s' -> chain s' g = chain s g.
Proof. intros (Hn & _ & H); unfold chain; rewrite Hn; apply climb_kept; apply H. Qed.

Lemma store_views s s' g : views_kept s s' -> store_at s' g = store_at s g.
Proof.
  intros K; unfold store_at; rewrite (chain_views _ _ _ K).
  destruct K as (_ & _ & H). induction (chain s g) as [|x l IH]; cbn; [reflexivity|]. now rewrite (proj1 (proj2 (H x))), IH.
Qed.

Lemma same_class_views s s' g a b : views_kept s s' -> same_class s' g a b = same_class s g a b.
Proof. intros K; unfold same_class, class_of; now rewrite (store_views _ _ _ K). Qed.

Lemma same_member_views s s' g a b : views_kept s s' -> same_member L s' g a b = same_member L s g a b.
Proof. intros K; unfold same_member; now rewrite (same_class_views s s' _ _ _ K). Qed.

Lemma decision_views s s' g x : views_kept s s' -> decision_of L s' g x = decision_of L s g x.
Proof.
  intros K; unfold decision_of; rewrite (chain_views _ _ _ K).
  assert (Hq : forall h, layer_equations s' h = layer_equations s h) by (intros h; exact (proj1 (proj2 (proj2 (proj2 K) h)))).
  cbv zeta. erewrite find_ext by (intros h; rewrite Hq; reflexivity).
  destruct (find _ _) as [h|]; [|reflexivity]. now rewrite Hq.
Qed.

Lemma failed_views s s' g : views_kept s s' -> failed_at s g = true -> failed_at s' g = true.
Proof.
  intros K; unfold failed_at; rewrite (chain_views _ _ _ K).
  destruct K as (_ & _ & H). induction (chain s g) as [|x l IH]; cbn; [discriminate|].
  intros E; apply orb_true_iff in E as [E|E]; apply orb_true_iff; [left|right; now apply IH].
  exact (proj2 (proj2 (proj2 (proj2 (H x)))) E).
Qed.

Lemma holds_task_views s s' t : views_kept s s' -> holds_task L s t -> holds_task L s' t.
Proof.
  intros K H. unfold holds_task, holds_task_here in *. pose proof K as (_ & T & _). rewrite T.
  destruct (joined_by t) as [[a b]|].
  - destruct H as [H|(t' & a' & b' & Ht & J & Eg & E)]; [left; now rewrite (same_class_views s s' _ _ _ K)|right].
    exists t', a', b'. repeat rewrite (same_member_views s s' _ _ _ K). auto.
  - exact H.
Qed.

Lemma covered_with_choices r c j : covered L r j -> covered L (with_choices r (c :: choices r)) j.
Proof.
  assert (I : forall i, In i (items_of r) -> In i (items_of (with_choices r (c :: choices r)))).
  { intros i. unfold items_of. cbn [with_choices groups tasks awaiting choices verdicts aside conflicts map]. rewrite !in_app_iff. cbn [In]. tauto. }
  intros [(g & Ig & F)|H]; [left; exists g; split; [exact Ig|now rewrite (failed_at_of_groups (with_choices r (c :: choices r)) r g eq_refl)]|right].
  assert (G : groups (with_choices r (c :: choices r)) = groups r) by reflexivity.
  destruct j; try first [exact H | exact (I _ H)].
  - apply (holds_task_views r); [|exact H]. repeat split; intros; try reflexivity; try apply incl_refl; assumption.
  - destruct H as (w & Hw & J). exists w. now rewrite (held_groups L _ r g f G).
  - cbn -[decision_of same_class decided_side] in H |- *.
    destruct (by_rule e); [destruct (decided_side L e) as [[x v]|]|];
      first [rewrite (decision_of_groups _ r _ _ G); exact H | rewrite (same_class_groups _ r _ _ _ G); exact H].
  - now rewrite (made_around_groups _ r _ _ G).
Qed.

(* What is not a fact's value, a state that reads every view as [s] does,
   but the facts, and holds every other item of [s] or failed it,
   covers. *)
Lemma covered_views s s' j : views_kept s s' ->
  (forall i, In i (items_of s) -> (forall g f v, i <> IFact g f v) ->
     In i (items_of s') \/ exists g, item_group i = Some g /\ failed_at s' g = true) ->
  (forall g f v, j <> IFact g f v) -> covered L s j -> covered L s' j.
Proof.
  intros K Hi Nf C.
  destruct C as [(g & Ig & Fg)|C]; [left; exists g; split; [exact Ig|]; now apply (failed_views s)|].
  destruct j; cbn -[held decision_of same_class decided_side items_of made_around posted_here] in C;
    try (destruct (Hi _ C ltac:(intros ? ? ? E; discriminate E)) as [Hi'|(g' & Ig & Fg)];
         [right; exact Hi'|left; exists g'; split; [exact Ig|exact Fg]]);
    try (exfalso; eapply Nf; reflexivity);
    right; cbn -[held decision_of same_class decided_side items_of made_around posted_here].
  - now apply (holds_task_views s).
  - exact I.
  - destruct (by_rule e); [destruct (decided_side L e) as [[x0 v0]|]|];
      first [rewrite (decision_views s _ _ _ K); exact C | rewrite (same_class_views s _ _ _ _ K); exact C].
  - unfold made_around in *. rewrite (chain_views s _ _ K). revert C. apply existsb_grows. intros y. apply K.
  - destruct a; [|exact I]. unfold posted_here in *. revert C. intros C.
    apply existsb_exists in C as (z & Hz & E). apply existsb_exists. exists z. split; [|exact E].
    exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 K) g)))) z Hz).
Qed.

Definition with_entry (f : fact) (v : told) (h : group) : group :=
  with_facts h ((f, v) :: filter (fun e => negb (fact_eqb (fst e) f)) (facts h)).

Lemma find_told s g f v hh x : find_group s g = Some hh ->
  find_group (fact_tell_in s g f v) x = if same_path x g then Some (with_entry f v hh) else find_group s x.
Proof. intros F. exact (find_group_edit s g (with_entry f v) hh x F (fun k => eq_refl)). Qed.

Lemma told_views s g f v : views_kept s (fact_tell_in s g f v).
Proof.
  destruct (find_group s g) as [hh|] eqn:F.
  2:{ unfold fact_tell_in, edit_group; rewrite F. repeat split; trivial; apply incl_refl. }
  split; [unfold fact_tell_in, edit_group; rewrite F; cbn; apply length_map|].
  split; [apply tasks_edit_group|]. intros x.
  unfold up_of, layer_equations, made_of, posted_of, failed_here. rewrite (find_told s g f v hh x F).
  destruct (same_path x g) eqn:S; [apply same_path_eq in S; subst x; rewrite F|]; repeat split; trivial; apply incl_refl.
Qed.

(* Every item but the values of facts, a fact told keeps. *)
Lemma told_items s g f v i : names_apart s -> In i (items_of s) -> (forall g' f' w, i <> IFact g' f' w) ->
  In i (items_of (fact_tell_in s g f v)).
Proof.
  intros D Hi Nf. destruct (find_group s g) as [hh|] eqn:F; [|unfold fact_tell_in, edit_group; now rewrite F].
  pose proof (find_group_some s g hh F) as [Hhh Ga].
  unfold fact_tell_in, edit_group. rewrite F. unfold items_of in Hi |- *. cbn.
  apply in_app_or in Hi as [Hi|Hi]; apply in_or_app; [left|now right].
  apply in_flat_map in Hi as (k & Hk & Hj). apply in_flat_map.
  destruct (same_path (gid k) (gid hh)) eqn:S.
  - apply same_path_eq in S. rewrite (names_apart_one s k hh D Hk Hhh S) in Hj.
    exists (with_entry f v hh). split; [apply in_map_iff; exists hh; split; [cbn; now rewrite same_path_refl|exact Hhh]|].
    unfold group_items in Hj |- *. cbn [with_entry with_facts gid up kind_of_group opened_at facts equations made posted main
                                         ends frozen met_here kept_makers] in Hj |- *.
    destruct Hj as [Hj|Hj]; [now left|right]. apply in_app_or in Hj as [Hj|Hj].
    + exfalso. apply in_map_iff in Hj as ([f' w] & <- & _). eapply Nf. reflexivity.
    + apply in_or_app. right. exact Hj.
  - exists k. split; [|exact Hj]. apply in_map_iff. exists k. split; [|exact Hk]. cbn. now rewrite S.
Qed.

Lemma told_names_apart s g f v : names_apart s -> names_apart (fact_tell_in s g f v).
Proof. apply names_apart_edit. reflexivity. Qed.

Lemma fact_eqb_sym a b : fact_eqb a b = fact_eqb b a.
Proof. destruct a, b; apply Nat.eqb_sym. Qed.

(* Another fact reads the same entry once one is told. *)
Lemma assoc_without {B} (l : list (fact * B)) f f' : fact_eqb f' f = false ->
  assoc fact_eqb (filter (fun e => negb (fact_eqb (fst e) f)) l) f' = assoc fact_eqb l f'.
Proof.
  intros N. induction l as [|[k w] l IH]; [reflexivity|]. cbn.
  destruct (fact_eqb k f) eqn:E; cbn.
  - destruct (fact_eqb f' k) eqn:E'; [|exact IH]. exfalso.
    destruct f', k, f; cbn in *. apply Nat.eqb_eq in E, E'. subst. rewrite Nat.eqb_refl in N. discriminate.
  - destruct (fact_eqb f' k); [reflexivity|exact IH].
Qed.

Lemma explained_running s g : mode_of s = Running -> explained s g = false.
Proof. intros M. unfold explained. now rewrite M. Qed.

Section Entries.
Hypothesis Hl : laws L.

(* [r] fails what [s] failed, and holds every entry of [s] as high, or
   fails its group. *)
Definition rises_to (s r : state) : Prop :=
  (forall g, failed_at s g = true -> failed_at r g = true) /\
  forall g f w, assoc fact_eqb (layer_facts s g) f = Some w ->
    failed_at r g = true \/ exists w', assoc fact_eqb (layer_facts r g) f = Some w' /\ le L f (holds w) (holds w').

Lemma rises_to_trans s r q : rises_to s r -> rises_to r q -> rises_to s q.
Proof.
  intros (F1 & E1) (F2 & E2). split; [auto|]. intros g f w A.
  destruct (E1 g f w A) as [Fg|(w' & A' & Le)]; [left; now apply F2|].
  destruct (E2 g f w' A') as [Fg|(w'' & A'' & Le')]; [now left|right].
  exists w''. split; [exact A''|]. exact (le_trans L Hl _ _ _ _ Le Le').
Qed.

Lemma rises_to_layers s r : layers_kept s r -> rises_to s r.
Proof.
  intros K. split; [intros g; apply failed_at_kept, K|]. intros g f w A. right. exists w.
  destruct K as (_ & _ & H). rewrite (proj1 (proj2 (H g))). split; [exact A|apply le_refl, Hl].
Qed.

Lemma rises_to_refl s : rises_to s s.
Proof. apply rises_to_layers. repeat split; trivial. Qed.

Lemma rises_to_told s g f nv : (forall o, assoc fact_eqb (layer_facts s g) f = Some o -> le L f (holds o) (holds nv)) ->
  rises_to s (fact_tell_in s g f nv).
Proof.
  intros Up. split; [intros x; apply failed_views, told_views|]. intros x f' w A. right.
  destruct (find_group s g) as [hh|] eqn:F.
  2:{ exists w. unfold fact_tell_in, edit_group. rewrite F. split; [exact A|apply le_refl, Hl]. }
  unfold layer_facts in A |- *. rewrite (find_told s g f nv hh x F).
  destruct (same_path x g) eqn:S; [|exists w; split; [exact A|apply le_refl, Hl]].
  apply same_path_eq in S. subst x. rewrite F in A. cbn [with_entry with_facts facts assoc].
  destruct (fact_eqb f' f) eqn:E.
  - exists nv. split; [reflexivity|]. destruct f', f; cbn in E; apply Nat.eqb_eq in E; subst.
    apply Up. unfold layer_facts. now rewrite F.
  - exists w. rewrite (assoc_without _ _ _ E). split; [exact A|apply le_refl, Hl].
Qed.

Lemma rises_to_groups r r' : groups r' = groups r -> rises_to r r'.
Proof.
  intros G. split; [intros g F; now rewrite (failed_at_of_groups r' r g G)|].
  intros g f w A. right. exists w. rewrite (layer_facts_groups r' r g G). split; [exact A|apply le_refl, Hl].
Qed.

Variables (s : state) (t : task).

(* What a tell keeps on its way: the names apart, the mode, the tasks, the
   entries raised, and what is covered but the values of facts. *)
Definition on_way (r : state) : Prop :=
  names_apart r /\ mode_of r = Running /\ rises_to s r /\ tasks r = tasks s /\
  forall j, (forall u, j <> ITask u) -> (forall g f w, j <> IFact g f w) -> covered L s j -> covered L r j.

Lemma on_way_conflict r g c on : on_way r -> on_way (met_conflict r g c on).
Proof.
  intros (D & M & R & T & C).
  destruct (met_conflict_reads_groups r r g c on eq_refl eq_refl) as (_ & _ & (Tr & _ & _ & _ & _ & _ & Mr)).
  split; [now apply met_conflict_names_apart|]. split; [congruence|]. split; [exact (rises_to_trans _ _ _ R (rises_to_layers _ _ (met_conflict_layers _ _ _ _)))|].
  split; [congruence|]. intros j Nt Nf Cs. apply covered_met_conflict; [exact D|]. now apply C.
Qed.

Lemma on_way_clashed r g f from : on_way r -> on_way (clashed r g f from).
Proof.
  intros H. pose proof H as (_ & M & _). unfold clashed. rewrite (explained_running r g M). now apply on_way_conflict.
Qed.

Lemma on_way_told r g f nv : (forall o, assoc fact_eqb (layer_facts r g) f = Some o -> le L f (holds o) (holds nv)) ->
  on_way r -> on_way (fact_tell_in r g f nv).
Proof.
  intros Up (D & M & R & T & C).
  split; [now apply told_names_apart|]. split; [unfold fact_tell_in, edit_group; destruct (find_group r g); exact M|].
  split; [exact (rises_to_trans _ _ _ R (rises_to_told r g f nv Up))|].
  split; [rewrite <- T; apply (told_views r g f nv)|].
  intros j Nt Nf Cs. apply (covered_views r); [apply told_views| |exact Nf|now apply C].
  intros i Hi Ni. left. now apply told_items.
Qed.

Lemma on_way_told_in r g f v r' : on_way r -> told_in L r g f v = Some r' -> on_way r'.
Proof.
  intros H T. pose proof H as (_ & M & _). unfold told_in in T. rewrite (explained_running r g M) in T.
  destruct (marked r g (OfFact f)); [injection T as <-; exact H|].
  destruct (negb _); [discriminate|]. cbv zeta in T. injection T as <-.
  apply fold_invariant; [intros q h Hq; destruct (_ && _); [now apply on_way_clashed|exact Hq]|].
  destruct (assoc fact_eqb (layer_facts r g) f) as [o|] eqn:A.
  - destruct (join L f (holds o) (holds v)) as [x|] eqn:J; [|exact H].
    apply on_way_told; [|exact H]. intros o' A'. rewrite A in A'. injection A' as <-. cbn.
    exact (proj1 (join_above L f _ _ _ Hl J)).
  - apply on_way_told; [|exact H]. intros o' A'. rewrite A in A'. discriminate.
Qed.
End Entries.

(* A fact told keeps what the state held, but its task: a value only
   rises in its layer, and every other item keeps its cover. *)
(* A conflict and a task replaced, in either order. *)
Lemma state_ext a b : tasks a = tasks b -> groups a = groups b -> awaiting a = awaiting b -> choices a = choices b ->
  aside a = aside b -> verdicts a = verdicts b -> conflicts a = conflicts b -> faulted a = faulted b -> mode_of a = mode_of b -> a = b.
Proof. destruct a, b; cbn; intros; subst; reflexivity. Qed.

(* A conflict and a task replaced, in either order. *)
Lemma replace_met_conflict s i ts g c on : replace (met_conflict s g c on) i ts = met_conflict (replace s i ts) g c on.
Proof.
  destruct (met_conflict_reads_groups (replace s i ts) s g c on eq_refl eq_refl) as (G & Cf1 & T1 & W1 & C1 & X1 & V1 & F1 & M1).
  destruct (met_conflict_reads_groups s s g c on eq_refl eq_refl) as (_ & Cf2 & T2 & W2 & C2 & X2 & V2 & F2 & M2).
  apply state_ext.
  - change (tasks (replace (met_conflict s g c on) i ts)) with (ts ++ without i (tasks (met_conflict s g c on))). rewrite T2, T1. reflexivity.
  - change (groups (replace (met_conflict s g c on) i ts)) with (groups (met_conflict s g c on)). symmetry. exact G.
  - change (awaiting (replace (met_conflict s g c on) i ts)) with (awaiting (met_conflict s g c on)). rewrite W2, W1. reflexivity.
  - change (choices (replace (met_conflict s g c on) i ts)) with (choices (met_conflict s g c on)). rewrite C2, C1. reflexivity.
  - change (aside (replace (met_conflict s g c on) i ts)) with (aside (met_conflict s g c on)). rewrite X2, X1. reflexivity.
  - change (verdicts (replace (met_conflict s g c on) i ts)) with (verdicts (met_conflict s g c on)). rewrite V2, V1. reflexivity.
  - change (conflicts (replace (met_conflict s g c on) i ts)) with (conflicts (met_conflict s g c on)). rewrite Cf2, Cf1. reflexivity.
  - change (faulted (replace (met_conflict s g c on) i ts)) with (faulted (met_conflict s g c on)). rewrite F2, F1. reflexivity.
  - change (mode_of (replace (met_conflict s g c on) i ts)) with (mode_of (met_conflict s g c on)). rewrite M2, M1. reflexivity.
Qed.

Lemma tell_fact_grows : ends_grow L -> wf_clash_free L -> grows L (fun p => exists f v k, p = TellFact f v k).
Proof.
  intros Hends Hcf s i t s' Hl Hm Hwf Ht (f & v & k & Hp) Hs _ j Hj Hne.
  pose proof (wf_names_apart L s Hwf) as D0.
  (* a state the step leaves, before its end: the names apart, the
     entries raised, every other task kept, and what is covered but the
     values of facts *)
  set (Done := fun q => names_apart q /\ rises_to s q /\ (forall u, In u (tasks s) -> u <> t -> In u (tasks q)) /\
                        forall j', (forall u, j' <> ITask u) -> (forall g f w, j' <> IFact g f w) -> covered L s j' -> covered L q j').
  assert (Key : forall q, Done q -> covered L (step_ends L q) j).
  { intros q (D & R & T & C). apply Hends; [exact Hl|exact D|].
    destruct j; try (apply C; [intros ? E; discriminate E|intros ? ? ? E; discriminate E|];
                     apply (covered_running L s); [exact Hl|exact Hwf|exact Hm|now apply Hcf|exact Hj]).
    - right. apply holds_task_in. apply T; [exact (task_item_back _ _ Hj)|intros ->; now apply Hne].
    - destruct (fact_item s g f0 v0 Hj) as (h & Hh & <- & Hf).
      assert (A : assoc fact_eqb (layer_facts s (gid h)) f0 = Some v0).
      { unfold layer_facts. rewrite (find_group_named s h (wf_groups_apart L s Hwf) Hh). apply assoc_apart; [|exact Hf].
        pose proof (wf_facts_apart L s Hwf) as Fa. unfold facts_apart in Fa. rewrite forallb_forall in Fa. exact (Fa h Hh). }
      destruct (proj2 R _ _ _ A) as [Fg|(w' & A' & Le)]; [left; exists (gid h); now split|].
      right. destruct (held_above_first L q (gid h) f0 w' Hl A') as (w & Hw & J).
      exists w. split; [exact Hw|]. exact (le_trans L Hl _ _ _ _ Le J). }
  assert (Rep : forall r u, on_way s r -> Done (replace r i [u])).
  { intros r u0 (D & M & R & T & C). split; [exact D|]. split.
    - destruct R as (F & E). split; [intros g Fg; rewrite (failed_at_of_groups (replace r i [u0]) r _ eq_refl); now apply F|].
      intros g f0 w A. rewrite (failed_at_of_groups (replace r i [u0]) r _ eq_refl). exact (E g f0 w A).
    - split; [|intros j' Nt Nf Cs; apply covered_with_tasks; [exact Nt|now apply C]].
      intros u Hu Ne. cbn. right. rewrite T. now apply (in_without _ i t). }
  assert (Con : forall q g c on, mode_of q = Running -> Done q -> Done (met_conflict q g c on)).
  { intros q g c on M (D & R & T & C).
    destruct (met_conflict_reads_groups q q g c on eq_refl eq_refl) as (_ & _ & (Tq & _)).
    split; [now apply met_conflict_names_apart|]. split; [exact (rises_to_trans Hl _ _ _ R (rises_to_layers Hl _ _ (met_conflict_layers _ _ _ _)))|].
    split; [intros u Hu Ne; rewrite Tq; now apply T|]. intros j' Nt Nf Cs. apply covered_met_conflict; [exact D|]. now apply C. }
  assert (W0 : on_way s s) by (split; [exact D0|split; [exact Hm|split; [exact (rises_to_refl Hl s)|split; [reflexivity|auto]]]]).
  assert (M0 : mode_of (replace s i [goes_on t k]) = Running) by exact Hm.
  unfold step_task in Hs. destruct (waits_for_ever _); [discriminate|]. destruct (ready_choice _ _); [discriminate|]. destruct (failed_at s (group_of t)); [discriminate|]. rewrite Hp in Hs.
  destruct (fact_told L s (group_of t) _ _ f v) as [s1|] eqn:E; [|discriminate].
  destruct (keeping (stack t) (KeptFact f v)).
  { apply some_inj in Hs. subst s'. unfold kept_step. apply Key, Rep, W0. }
  apply some_inj in Hs. subst s'. unfold fact_told in E. cbv zeta in E.
  destruct (takes_tell L s (group_of t) f).
  - destruct (told_in L s (group_of t) f (Told v (sources_of L s t))) as [s2|] eqn:T; apply some_inj in E; subst s1.
    + apply Key, Rep. exact (on_way_told_in Hl s s _ _ _ _ W0 T).
    + apply Key. unfold clashed. rewrite (explained_running _ _ Hm). cbv zeta. rewrite replace_met_conflict.
      apply Con; [exact M0|]. apply Rep, W0.
  - destruct (negb _); [apply some_inj in E; subst s1; rewrite replace_met_conflict; apply Key, Con; [exact M0|apply Rep, W0]|].
    destruct (held L s (group_of t) f) as [w|]; [|discriminate].
    destruct (join L f (holds w) v) as [u|]; [|apply some_inj in E; subst s1; rewrite replace_met_conflict; apply Key, Con; [exact M0|apply Rep, W0]].
    destruct (value_eqb u (holds w)); [|discriminate]. apply some_inj in E; subst s1. apply Key, Rep, W0.
Qed.
End Heads.

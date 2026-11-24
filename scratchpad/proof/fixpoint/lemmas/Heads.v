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
     run is no choice's, so it rises with any information. *)
From Stdlib Require Import List Bool PeanoNat.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.lemmas.Foundations fixpoint.Ends fixpoint.lemmas.Reads
  fixpoint.lemmas.Covering fixpoint.lemmas.WellFormed.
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
  - unfold step_task. rewrite (failed_alike s A _ HA), Hf, Hp, Hc. reflexivity.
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
  destruct (same_path g []); [now apply beside_fault|now apply beside_conflict].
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
  unfold step_task in Hs |- *. rewrite (failed_alike s A _ HA).
  destruct (failed_at s (group_of t)); [discriminate|]. rewrite Hp in Hs |- *.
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
  unfold step_task in Hs |- *. rewrite (failed_alike s A _ HA).
  destruct (failed_at s (group_of t)); [discriminate|]. rewrite Hp in Hs |- *.
  rewrite (read_alike L A s t (same_sym _ _ HA)), (class_head_groups A s _ _ (eq_sym G)).
  destruct (read L s t) as [[p from]|]; [|discriminate].
  destruct (class_head L s (group_of t) x) as [[h n]|]; [|discriminate]. cbv zeta in Hs |- *.
  rewrite (reading_alike s A t p from HA), (kept_sources_alike s A from HA).
  destruct (stack t) as [|[| | |? ? ? ?| |] ?];
    first [ apply some_inj in Hs; subst s'; eexists; split; [reflexivity|exact (beside_start s i t A _ HA TA)]
          | idtac ].
  all: apply some_inj in Hs; subst s'; unfold read_head; eexists; split; [reflexivity|].
  all: assert (H1 : beside s (edit_group (replace s i [reading s t p from]) (group_of t) (fun k => with_heads_read k (x :: heads_read k)))
                        (edit_group (replace A 0 [reading s t p from]) (group_of t) (fun k => with_heads_read k (x :: heads_read k))))
    by (apply beside_edit; exact (beside_start s i t A _ HA TA)).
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
                                   then clashed s' (gid h) f from else s') (groups a) a)
           (fold_left (fun s' h => if strictly b (gid h) g && negb (failed_at s' (gid h)) && negb (marked s' (gid h) (OfFact f))
                                      && match view_join L b (gid h) f with Clashed => true | _ => false end
                                   then clashed s' (gid h) f from else s') (groups b) b).
Proof.
  intros H. pose proof H as ((G & _ & _ & _ & _ & _ & _) & _). rewrite G at 1.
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
  unfold step_task in Hs |- *. rewrite (failed_alike s A _ HA).
  destruct (failed_at s (group_of t)); [discriminate|]. rewrite Hp in Hs |- *.
  rewrite (takes_tell_groups A s _ _ (eq_sym G)), (sources_alike s A t HA), (kept_sources_alike s A _ HA),
    (held_groups L A s _ _ (eq_sym G)).
  assert (H0 : beside s s A) by (split; [exact HA|intros u Hu; now left]).
  pose proof (beside_start s i t A [goes_on t k] HA TA) as H1.
  destruct (takes_tell L s (group_of t) f).
  - pose proof (told_in_beside s s A (group_of t) f (Told v (sources_of L s t)) H0) as T.
    destruct (told_in L s _ f _) as [a|] eqn:E1, (told_in L A _ f _) as [b|]; try contradiction.
    + apply some_inj in Hs. subst s'. eexists; split; [reflexivity|].
      exact (beside_replace s i t A a b _ Ht TA T (told_in_tasks _ _ _ _ _ E1)).
    + apply some_inj in Hs. subst s'. eexists; split; [reflexivity|]. now apply clashed_beside.
  - destruct (negb _); [apply some_inj in Hs; subst s'; eexists; split; [reflexivity|]; now apply beside_conflict|].
    destruct (held L s (group_of t) f) as [w|]; [|discriminate].
    destruct (join L f (holds w) v) as [u|]; [|apply some_inj in Hs; subst s'; eexists; split; [reflexivity|]; now apply beside_conflict].
    destruct (value_eqb u (holds w)); [|discriminate]. apply some_inj in Hs; subst s'. eexists; split; [reflexivity|exact H1].
Qed.
End Heads.

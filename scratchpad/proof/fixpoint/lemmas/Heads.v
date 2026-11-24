(* What the verbs `HeadOf`, `Decide`, `TellFact` and `Attempt` are proved
   from.
   - Each step reads the groups alone, so it steps alike in a state and in
     the information the state holds, beside the task alone (`beside`):
     the two ends hold the same groups, and every task the first holds is
     one the state held or the second holds. A decision at Root that meets
     another faults, and then neither keeps a task. With the end of a
     step (`ends_read_groups`), that is `local` (`local_of_beside`).
   - An attempt replaces its task and adds a group, a task and a waiter, so
     it keeps what the state held where the end of a step does
     (`ends_grow`); it is taken wherever its group has not failed and its
     run is no choice's, so it rises with any information.
   - A decision steps where its hole is made on its group's chain; on more
     information the hole is made there too (`made_around_rises`). *)
From Stdlib Require Import List Bool PeanoNat.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.lemmas.Foundations fixpoint.Ends fixpoint.lemmas.Reads
  fixpoint.lemmas.Covering.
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

(* ------------------------------------------------------------ a fact told *)

Lemma upto_round_groups s1 s2 l : groups s1 = groups s2 -> upto_round s1 l = upto_round s2 l.
Proof.
  intros G. induction l as [|h l IH]; [reflexivity|]. cbn.
  replace (is_round s1 h) with (is_round s2 h) by (unfold is_round, kind_at, find_group; now rewrite G).
  now rewrite IH.
Qed.

(* A met conflict keeps two states alike but their tasks, and their tasks. *)
Lemma met_conflict_same a b g c x : same_but_tasks a b ->
  same_but_tasks (met_conflict a g c x) (met_conflict b g c x) /\
  tasks (met_conflict a g c x) = tasks a /\ tasks (met_conflict b g c x) = tasks b.
Proof.
  intros (G & W & C & X & V & K & M).
  destruct (met_conflict_reads_groups a b g c x G K M) as (G' & K' & (T1 & W1 & C1 & X1 & V1 & _ & M1)).
  destruct (met_conflict_reads_groups b a g c x (eq_sym G) (eq_sym K) (eq_sym M)) as (_ & _ & (T2 & W2 & C2 & X2 & V2 & _ & M2)).
  repeat split; congruence.
Qed.

(* A fact told reads the groups alone: two states alike but their tasks
   tell it alike, or both refuse it. *)
Lemma told_in_alike a b g f v : same_but_tasks a b ->
  (told_in L a g f v = None -> told_in L b g f v = None) /\
  (forall a1, told_in L a g f v = Some a1 -> exists b1, told_in L b g f v = Some b1 /\
     same_but_tasks a1 b1 /\ tasks a1 = tasks a /\ tasks b1 = tasks b).
Proof.
  intros HA. pose proof HA as (G & _).
  unfold told_in. rewrite (chain_groups a b g G), (upto_round_groups a b _ G).
  destruct a as [ta ga wa ca xa va ka fa ma], b as [tb gb wb cb xb vb kb fb mb].
  cbn in G. subst gb.
  change (layer_facts (State tb ga wb cb xb vb kb fb mb)) with (layer_facts (State ta ga wa ca xa va ka fa ma)).
  destruct (negb _); [split; [reflexivity|discriminate]|].
  destruct (assoc fact_eqb (layer_facts (State ta ga wa ca xa va ka fa ma) g) f) as [o|].
  - destruct (join L f (holds o) (holds v)) as [x|]; [|split; [reflexivity|discriminate]].
    split; [discriminate|]. intros a1 E. injection E as <-.
    destruct (value_eqb x (holds o)).
    + eexists; split; [reflexivity|]. split; [exact HA|split; reflexivity].
    + unfold fact_tell_in. destruct (edit_group_same _ _ g (fun h => with_facts h ((f, Told x (told_by o ++ told_by v)) :: facts h)) HA) as (H & T1 & T2).
      eexists; split; [reflexivity|]. split; [exact H|split; assumption].
  - split; [discriminate|]. intros a1 E. injection E as <-.
    unfold fact_tell_in. destruct (edit_group_same _ _ g (fun h => with_facts h ((f, v) :: facts h)) HA) as (H & T1 & T2).
    eexists; split; [reflexivity|]. split; [exact H|split; assumption].
Qed.

Lemma frame_of_groups s1 s2 g : groups s1 = groups s2 -> frame_of s1 g = frame_of s2 g.
Proof. intros H. unfold frame_of, through, kind_at, find_group. rewrite (chain_groups _ _ _ H). now rewrite H. Qed.

Lemma takes_tell_groups s1 s2 g f : groups s1 = groups s2 -> takes_tell L s1 g f = takes_tell L s2 g f.
Proof.
  intros H. unfold takes_tell. rewrite (frame_of_groups _ _ _ H).
  replace (kind_at s1 (frame_of s2 g)) with (kind_at s2 (frame_of s2 g)) by (unfold kind_at, find_group; now rewrite H).
  destruct (kind_at s2 (frame_of s2 g)); try reflexivity;
    (destruct (whole L f); [|reflexivity]); rewrite H; apply existsb_ext; intros h;
    destruct (kind_of_group h); try reflexivity; now rewrite (within_groups _ _ _ _ H).
Qed.

Lemma held_groups s1 s2 g f : groups s1 = groups s2 -> held L s1 g f = held L s2 g f.
Proof.
  intros H. unfold held. rewrite (chain_groups _ _ _ H).
  induction (chain s2 g) as [|x l IH]; [reflexivity|]. cbn. rewrite IH.
  replace (layer_facts s1 x) with (layer_facts s2 x) by (unfold layer_facts, find_group; now rewrite H). reflexivity.
Qed.

Lemma sources_alike s A t : same_but_tasks s A -> sources_of L A t = sources_of L s t.
Proof. intros (_ & _ & _ & _ & _ & _ & M). unfold sources_of, kept_sources. now rewrite M. Qed.

(* A fact told steps alike in a state and in the information it holds,
   beside the task alone. *)
Lemma tell_fact_alike : steps_alike L (fun p => exists f v k, p = TellFact f v k).
Proof.
  intros s i t s' A _ _ (f & v & k & Hp) HA TA Hs.
  pose proof (proj1 HA) as G.
  set (g := group_of t) in *.
  assert (Hstay : forall a, same_but_tasks (replace s i [stays t k]) a -> tasks a = [stays t k] ->
            exists s'' new, Some a = Some s'' /\ same_but_tasks (replace s i [stays t k]) s'' /\
              tasks (replace s i [stays t k]) = new ++ without i (tasks s) /\ tasks s'' = new).
  { intros a Ha Ta. exists a, [stays t k]. split; [reflexivity|]. split; [exact Ha|]. split; [reflexivity|exact Ta]. }
  assert (Hrep : same_but_tasks (replace s i [stays t k]) (replace A 0 [stays t k])) by now apply replace_alike.
  assert (Trep : tasks (replace A 0 [stays t k]) = [stays t k]) by exact (tasks_replace_alone A t 0 _ TA eq_refl).
  assert (Hconf : forall c x, exists s'' new, Some (met_conflict (replace A 0 [stays t k]) g c x) = Some s'' /\
            same_but_tasks (met_conflict (replace s i [stays t k]) g c x) s'' /\
            tasks (met_conflict (replace s i [stays t k]) g c x) = new ++ without i (tasks s) /\ tasks s'' = new).
  { intros c x. destruct (met_conflict_same _ _ g c x Hrep) as (H & T1 & T2).
    exists (met_conflict (replace A 0 [stays t k]) g c x), [stays t k]. split; [reflexivity|]. split; [exact H|].
    split; [now rewrite T1|now rewrite T2]. }
  unfold step_task in Hs |- *. fold g in Hs |- *. rewrite (failed_alike s A _ HA).
  destruct (failed_at s g); [discriminate|]. rewrite Hp in Hs |- *.
  rewrite (takes_tell_groups A s g f (eq_sym G)), (held_groups A s g f (eq_sym G)), (sources_alike s A t HA).
  destruct (takes_tell L s g f).
  - destruct (told_in L s g f (Told v (sources_of L s t))) as [s1|] eqn:E.
    + injection Hs as <-.
      destruct (proj2 (told_in_alike s A g f (Told v (sources_of L s t)) HA) s1 E) as (b1 & Eb & H1 & T1 & T2).
      rewrite Eb. exists (replace b1 0 [stays t k]), [stays t k]. split; [reflexivity|].
      split; [now apply replace_alike|]. split; [unfold replace, with_tasks; cbn; now rewrite T1|].
      apply (tasks_replace_alone b1 t); [now rewrite T2|reflexivity].
    + rewrite (proj1 (told_in_alike s A g f (Told v (sources_of L s t)) HA) E). injection Hs as <-. apply Hconf.
  - destruct (negb (block_eqb (owner L f) (works_for t))); [injection Hs as <-; apply Hconf|].
    destruct (held L s g f) as [w|]; [|discriminate].
    destruct (join L f (holds w) v) as [u|]; [|injection Hs as <-; apply Hconf].
    destruct (value_eqb u (holds w)); [|discriminate]. injection Hs as <-.
    exists (replace A 0 [stays t k]), [stays t k]. split; [reflexivity|]. split; [exact Hrep|]. split; [reflexivity|exact Trep].
Qed.

(* ------------------------------------------------------------ a step beside the task alone *)

(* [x] and [y] alike but their tasks, and every task [x] holds is one [s]
   held or [y] holds: where a step faults, it keeps no task at all. *)
Definition beside (s x y : state) : Prop :=
  same_but_tasks x y /\ forall u, In u (tasks x) -> In u (tasks s) \/ In u (tasks y).

(* A verb whose step on a state and on what it holds, beside the task
   alone, ends beside it reads only what the state holds. *)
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

Lemma beside_conflict s x y g c on : beside s x y -> beside s (met_conflict x g c on) (met_conflict y g c on).
Proof.
  intros (H & T). destruct (met_conflict_same x y g c on H) as (H' & T1 & T2).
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

Lemma beside_equate s x y g by0 kept br a b : beside s x y ->
  beside s (equate L tell_fuel x g by0 kept br a b) (equate L tell_fuel y g by0 kept br a b).
Proof. intros H. apply (beside_meeting s x y); [exact H|]. apply (proj1 (meeting_alike L tell_fuel)). exact (proj1 (proj1 H)). Qed.

(* ------------------------------------------------------------ a decision *)

Lemma decision_of_groups s1 s2 g x : groups s1 = groups s2 -> decision_of L s1 g x = decision_of L s2 g x.
Proof. intros H. unfold decision_of. now rewrite (store_at_groups _ _ _ H). Qed.

Lemma own_decision_groups s1 s2 g x : groups s1 = groups s2 -> own_decision L s1 g x = own_decision L s2 g x.
Proof. intros H. unfold own_decision, layer_equations, find_group. now rewrite H. Qed.

Lemma two_decisions_beside s x y g xd w v from : beside s x y ->
  beside s (two_decisions x g xd w v from) (two_decisions y g xd w v from).
Proof. intros H. unfold two_decisions. destruct (same_path g []); [now apply beside_fault|now apply beside_conflict]. Qed.

Lemma fold_two_decisions_beside s l xd v from (W1 W2 : group -> value) x y : (forall h, W1 h = W2 h) -> beside s x y ->
  beside s (fold_left (fun s' h => two_decisions s' (gid h) xd (W1 h) v from) l x)
           (fold_left (fun s' h => two_decisions s' (gid h) xd (W2 h) v from) l y).
Proof.
  intros HW. revert x y. induction l as [|h l IH]; intros x y H; [exact H|]. cbn. apply IH. rewrite HW. now apply two_decisions_beside.
Qed.

(* A decision reads the groups alone. *)
Lemma decided_in_beside s x y g by0 kept xd v : beside s x y ->
  beside s (decided_in L x g by0 kept xd v) (decided_in L y g by0 kept xd v).
Proof.
  intros H. pose proof (proj1 (proj1 H)) as G. unfold decided_in. cbv zeta.
  rewrite (decision_of_groups x y g _ G).
  destruct (decision_of L y g (decided_hole xd)) as [w|].
  - destruct (value_eqb w v); [exact H|now apply two_decisions_beside].
  - rewrite G.
    replace (filter (fun h => strictly x (gid h) g &&
                              match own_decision L x (gid h) (decided_hole xd) with Some w => negb (value_eqb w v) | None => false end) (groups y))
      with (filter (fun h => strictly y (gid h) g &&
                              match own_decision L y (gid h) (decided_hole xd) with Some w => negb (value_eqb w v) | None => false end) (groups y))
      by (apply filter_ext'; intros h; now rewrite (strictly_groups _ _ _ _ G), (own_decision_groups x y _ _ G)).
    apply beside_equate. apply fold_two_decisions_beside; [|exact H].
    intros h. now rewrite (own_decision_groups x y _ _ G).
Qed.

Lemma made_around_groups s1 s2 g x : groups s1 = groups s2 -> made_around s1 g x = made_around s2 g x.
Proof.
  intros H. unfold made_around. rewrite (chain_groups _ _ _ H). apply existsb_ext. intros h.
  unfold made_of, find_group. now rewrite H.
Qed.

(* A decision steps beside the task alone. *)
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

Lemma fold_beside {A} s (F : state -> A -> state) l x y :
  (forall a b z, beside s a b -> beside s (F a z) (F b z)) -> beside s x y -> beside s (fold_left F l x) (fold_left F l y).
Proof. intros HF. revert x y. induction l as [|z l IH]; intros x y H; [exact H|]. cbn. apply IH. now apply HF. Qed.

Lemma make_parts_beside s x y g xh h n : beside s x y -> beside s (make_parts x g xh h n) (make_parts y g xh h n).
Proof.
  intros H. unfold make_parts. rewrite (proj1 (proj1 H)).
  apply fold_beside; [|exact H]. intros a b k Hab.
  apply fold_beside; [|exact Hab]. intros c d p Hcd. unfold made_in. now apply beside_edit.
Qed.

Lemma class_head_groups s1 s2 g x : groups s1 = groups s2 -> class_head L s1 g x = class_head L s2 g x.
Proof. intros H. unfold class_head, class_values. now rewrite (class_of_groups _ _ _ _ H). Qed.

(* An option's value, read without reducing it: `injection` reduces a
   tell's fuel. *)
Lemma some_inj {B} (a b : B) : Some a = Some b -> a = b.
Proof. intros E. injection E. tauto. Qed.

(* A read by head steps beside the task alone. *)
Lemma head_of_beside s i t s' A : (exists x k, program t = HeadOf x k) ->
  same_but_tasks s A -> tasks A = [t] -> step_task L s i t = Some s' ->
  exists s'', step_task L A 0 t = Some s'' /\ beside s s' s''.
Proof.
  intros (x & k & Hp) HA TA Hs. pose proof (proj1 HA) as G.
  unfold step_task in Hs |- *. rewrite (failed_alike s A _ HA).
  destruct (failed_at s (group_of t)); [discriminate|]. rewrite Hp in Hs |- *.
  rewrite (read_alike L A s t (same_sym _ _ HA)), (class_head_groups A s _ _ (eq_sym G)).
  destruct (read L s t) as [[p from]|]; [|discriminate]. cbv zeta in Hs |- *.
  assert (H1 : beside s (edit_group (replace s i [stays t p]) (group_of t) (fun k => with_heads_read k (x :: heads_read k)))
                        (edit_group (replace A 0 [stays t p]) (group_of t) (fun k => with_heads_read k (x :: heads_read k))))
    by (apply beside_edit; exact (beside_start s i t A _ HA TA)).
  destruct (class_head L s (group_of t) x) as [[h n]|]; [|injection Hs as <-; eexists; split; [reflexivity|exact H1]].
  rewrite (same_class_groups A s _ _ _ (eq_sym G)), (sources_alike s A t HA).
  destruct (same_class s (group_of t) (of_hole L x) (imitation L x h n)); apply some_inj in Hs; subst s';
    (eexists; split; [reflexivity|]); [exact H1|]. unfold tell. apply beside_equate. apply make_parts_beside. exact H1.
Qed.

(* ------------------------------------------------------------ a hole made, read on a chain *)

(* A hole a group made, as an item, is in the group of that name. *)
Lemma made_item s g x : In (IMade g x) (items_of s) -> exists h, In h (groups s) /\ gid h = g /\ In x (made h).
Proof.
  unfold items_of. intros H. apply in_app_or in H as [H|H].
  - apply in_flat_map in H as (h & Hh & H). exists h. split; [exact Hh|].
    unfold group_items in H. destruct H as [H|H]; [discriminate H|].
    repeat (apply in_app_or in H as [H|H];
            [first [apply in_map_iff in H as (y & E & Hy); first [discriminate E | injection E as E1 E2; subst; now split]
                   | destruct (main h); cbn in H; [destruct H as [H|[]]; discriminate H|contradiction H]]|]).
    apply in_map_iff in H as (y & E & _); discriminate E.
  - repeat (apply in_app_or in H as [H|H]; [apply in_map_iff in H as (y & E & _); discriminate E|]).
    apply in_map_iff in H as (y & E & _); discriminate E.
Qed.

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

Lemma made_around_rises I J t y : chains_nest L -> chains_rise L ->
  (forall j, In j I -> covered L (state_of J) j) -> failed_at (state_of J) (group_of t) = false ->
  wf L (with_tasks (state_of I) [t]) -> wf L (with_tasks (state_of J) [t]) ->
  made_around (with_tasks (state_of I) [t]) (group_of t) y = true -> made_around (with_tasks (state_of J) [t]) (group_of t) y = true.
Proof.
  intros Hnest Hrise Hcov Hf WI WJ H.
  unfold made_around in H |- *. apply existsb_exists in H as (h & Hh & Hm).
  apply existsb_exists in Hm as (y' & Hy' & E).
  pose proof (Hrise I J t Hcov Hf WI WJ h Hh) as HhJ.
  pose proof (made_from_items I [t] h y' Hy') as Hi.
  apply existsb_exists. exists h. split; [exact HhJ|].
  destruct (Hcov _ Hi) as [(g' & Eg & Hg')|Hin].
  - cbn in Eg; injection Eg as <-. exfalso.
    assert (HfJ : failed_at (with_tasks (state_of J) [t]) (group_of t) = false)
      by (rewrite (failed_at_of_groups (with_tasks (state_of J) [t]) (state_of J) _ eq_refl); exact Hf).
    rewrite <- (failed_at_of_groups (with_tasks (state_of J) [t]) (state_of J) _ eq_refl) in Hg'.
    rewrite (failed_inside _ (group_of t) _ (fun z Hz => Hnest _ _ _ z WJ HhJ Hz) Hg') in HfJ. discriminate.
  - destruct (made_item _ _ _ Hin) as (k & Hk & Ek & Hx). subst h.
    apply existsb_exists. exists y'. split; [|exact E].
    unfold made_of. rewrite (find_group_named (with_tasks (state_of J) [t]) k (wf_groups_apart L _ WJ) Hk). exact Hx.
Qed.
End Heads.

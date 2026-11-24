(* The step of `Ret`: the end of a run: an answer returned to its frame (`back_to`): to the asker, to a group's body, to a required answer, to an equation or an action's run. Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Stdlib Require Import List.
From Proof Require Import Engine fixpoint.Information fixpoint.Ends fixpoint.Tell fixpoint.lemmas.Foundations fixpoint.lemmas.Equate
  fixpoint.lemmas.Reads fixpoint.lemmas.Heads.
Import ListNotations.

Section Ret.
Variable L : language.
Definition is_ret (p : prog) : Prop := exists r, p = Ret r.
Definition sound_ret : Prop := local L is_ret.
Definition grows_ret : Prop := grows L is_ret.
Definition closed_ret (s0 : state) : Prop := closed L s0 is_ret.
Definition rises_ret : Prop := rises L is_ret.

(* A return steps wherever its group has not failed, but where its frame is
   a block's or another group's body: neither reads the information. *)
Theorem rises_ret_holds : rises_ret.
Proof.
  intros I J t s' _ [r Hr] _ HJ _ Hs.
  assert (Hf : failed_at (with_tasks (state_of J) [t]) (group_of t) = false)
    by (rewrite <- HJ; now apply failed_at_groups).
  revert Hs. unfold step_task. destruct (waits_for_ever t); [intros; discriminate|]. rewrite Hf, Hr.
  destruct (failed_at (with_tasks (state_of I) [t]) (group_of t)); [discriminate|].
  destruct (stack t) as [|[] ?]; try destruct (same_path (group_of t) _); try destruct l;
    intros H; try discriminate; eexists; reflexivity.
Qed.

(* A hole made, the parts of an imitation made, and a read by head each
   write the groups alone: from two states of one groups and mode, two
   states of one groups, adding the same equation tasks. *)
Lemma made_in_alike s1 s2 g x : groups s1 = groups s2 -> alike_meeting s1 s2 (made_in s1 g x) (made_in s2 g x).
Proof. intros H. unfold made_in. now apply edit_group_alike. Qed.

Lemma make_parts_alike s1 s2 g x h n : groups s1 = groups s2 -> mode_of s1 = mode_of s2 ->
  alike_meeting s1 s2 (make_parts s1 g x h n) (make_parts s2 g x h n).
Proof.
  intros G M. unfold make_parts.
  assert (Hk : forall k, kind_at s1 k = kind_at s2 k) by (intros k; unfold kind_at, find_group; now rewrite G).
  rewrite (chain_groups _ _ g G).
  assert (Sc : filter (fun y0 => match kind_at s1 y0 with Trial _ => true | _ => false end) (chain s2 g)
             = filter (fun y0 => match kind_at s2 y0 with Trial _ => true | _ => false end) (chain s2 g))
    by (apply filter_ext'; intros k; now rewrite Hk).
  rewrite Sc, G.
  assert (Mk : forall sc, filter (fun k => existsb (hole_eqb x) (made k) && within s1 (gid k) sc) (groups s2)
                        = filter (fun k => existsb (hole_eqb x) (made k) && within s2 (gid k) sc) (groups s2))
    by (intros sc; apply filter_ext'; intros k; now rewrite (within_groups s1 s2 _ _ G)).
  rewrite Mk.
  apply fold_alike; [|exact M|now apply alike_meeting_refl].
  intros k b1 b2 Gb Mb. apply fold_alike; [|exact Mb|now apply alike_meeting_refl].
  intros p c1 c2 Gc _. now apply made_in_alike.
Qed.

Lemma read_head_alike s1 s2 g from x h n : groups s1 = groups s2 -> mode_of s1 = mode_of s2 ->
  alike_meeting s1 s2 (read_head L s1 g from x h n) (read_head L s2 g from x h n).
Proof.
  intros G M. unfold read_head. rewrite (same_class_groups _ _ _ _ _ G).
  pose proof (edit_group_alike s1 s2 g (fun k => with_heads_read k (x :: heads_read k)) G) as E.
  destruct (same_class s2 g (of_hole L x) (imitation L x h n)); [exact E|].
  eapply alike_meeting_trans; [exact E|].
  destruct (alike_meeting_mode _ _ _ _ E) as [M1 M2].
  assert (ME : mode_of (edit_group s1 g (fun k => with_heads_read k (x :: heads_read k)))
             = mode_of (edit_group s2 g (fun k => with_heads_read k (x :: heads_read k)))) by congruence.
  pose proof (make_parts_alike _ _ g x h n (proj1 E) ME) as P.
  eapply alike_meeting_trans; [exact P|].
  destruct (alike_meeting_mode _ _ _ _ P) as [P1 P2].
  unfold tell. apply equated_alike; [exact (proj1 P)|congruence].
Qed.

(* What an accepted equation's run writes, one kept write at a time. *)
Definition kept_step (from : list source) (about : option hole) g (b : state) (e : kept_write) : state :=
  match e with
  | KeptTell x y => equated L b g (Teller from about) None false x y
  | KeptMade x => made_in b g x
  | KeptRead x h n => read_head L b g from x h n
  end.
Lemma kept_step_alike from about g e b1 b2 : groups b1 = groups b2 -> mode_of b1 = mode_of b2 ->
  alike_meeting b1 b2 (kept_step from about g b1 e) (kept_step from about g b2 e).
Proof.
  intros G M. destruct e; unfold kept_step; [apply equated_alike; assumption|now apply made_in_alike|now apply read_head_alike].
Qed.

(* A return to its frame reads the groups alone: the group whose body it
   ends, whether a required answer agrees, and an equation's acceptance,
   which tells as any tell does (`equated_alike`). A block's question
   returns by the block's own step, not by this one. *)
Lemma back_to_within s A i t r : mode_of s = Running -> same_but_tasks s A -> tasks A = [t] ->
  (forall b rest, stack t <> BlockOf b :: rest) ->
  exists new, same_but_tasks (back_to L s i t r) (back_to L A 0 t r) /\
    incl (tasks (back_to L s i t r)) (new ++ without i (tasks s)) /\ tasks (back_to L A 0 t r) = new.
Proof.
  intros Hm HA TA NB. pose proof HA as (G & W & C & X & V & K & M).
  assert (R : same_but_tasks (replace s i []) (replace A 0 [])) by now apply replace_alike.
  assert (TR : tasks (replace A 0 []) = []) by exact (tasks_replace_alone A t 0 _ TA eq_refl).
  assert (Sr : sources_of L A t = sources_of L s t) by (unfold sources_of, kept_sources; now rewrite M).
  (* a step that only replaces the task *)
  assert (Rep : forall ts, exists new, same_but_tasks (replace s i ts) (replace A 0 ts) /\
                  incl (tasks (replace s i ts)) (new ++ without i (tasks s)) /\ tasks (replace A 0 ts) = new).
  { intros ts. exists ts. split; [now apply replace_alike|]. split; [apply incl_refl|exact (tasks_replace_alone A t 0 _ TA eq_refl)]. }
  (* a conflict met where the task was *)
  assert (Met : forall g c on, exists new, same_but_tasks (met_conflict (replace s i []) g c on) (met_conflict (replace A 0 []) g c on) /\
                  incl (tasks (met_conflict (replace s i []) g c on)) (new ++ without i (tasks s)) /\
                  tasks (met_conflict (replace A 0 []) g c on) = new).
  { intros g c on. destruct (met_conflict_same _ _ g c on R) as (S & T1 & T2). exists []. split; [exact S|].
    rewrite T1, T2, TR. split; [apply incl_refl|reflexivity]. }
  unfold back_to. rewrite Sr. destruct (stack t) as [|fr rest] eqn:St; [apply Rep|].
  destruct fr as [k op nm|g|q a|a b about kept|a|b]; try apply Rep.
  - replace (find_group A g) with (find_group s g) by (unfold find_group; now rewrite G).
    destruct (find_group s g) as [h|]; [|apply Rep]. destruct (is_failed h); [apply Rep|].
    exists []. split; [unfold same_but_tasks, set_group, with_groups in *; cbn in *; rewrite G; repeat split; assumption|].
    cbn. rewrite TA. split; [apply incl_refl|reflexivity].
  - destruct (agrees L q a r); [apply Rep|apply Met].
  - destruct r as [v|d|]; [|destruct about as [x|]; [|apply Met]|destruct about as [x|]; [|apply Met]].
    + cbv zeta. unfold tell.
      pose proof (fold_alike kept (kept_step (sources_of L s t) about (group_of t)) (kept_step (sources_of L s t) about (group_of t))
                    (replace s i []) (replace A 0 []) _ _
                    (fun e b1 b2 Hb Hbm => kept_step_alike _ _ _ e b1 b2 Hb Hbm) M
                    (equated_alike L (replace s i []) (replace A 0 []) (group_of t) (Teller (sources_of L s t) None) None false a b
                       G M)) as F.
      cbv beta delta [kept_step] in F.
      destruct (meeting_same _ _ _ _ R F) as (added & S & T1 & T2).
      exists added. split; [exact S|]. rewrite T1, T2, TR, app_nil_r. split; [apply incl_refl|reflexivity].
    + exists []. destruct (with_fault_same _ _ (OneHoleTwoUnknowns x) R) as [S T]. split; [exact S|].
      rewrite T. split; [intros u []|reflexivity].
    + exists []. destruct (with_fault_same _ _ (OneHoleTwoUnknowns x) R) as [S T]. split; [exact S|].
      rewrite T. split; [intros u []|reflexivity].
  - exfalso. exact (NB b rest eq_refl).
Qed.

Lemma ret_within : steps_within L is_ret.
Proof.
  intros s i t s' A Hm Ht (r & Hp) HA TA Hs.
  unfold step_task in Hs |- *. destruct (waits_for_ever _); [discriminate|]. rewrite (failed_alike s A _ HA).
  destruct (failed_at s (group_of t)); [discriminate|]. rewrite Hp in Hs |- *.
  assert (Go : (forall b rest, stack t <> BlockOf b :: rest) -> Some (back_to L s i t r) = Some s' ->
               exists s'' new, Some (back_to L A 0 t r) = Some s'' /\ same_but_tasks s' s'' /\
                 incl (tasks s') (new ++ without i (tasks s)) /\ tasks s'' = new).
  { intros NB E. assert (E' : s' = back_to L s i t r) by congruence. subst s'.
    destruct (back_to_within s A i t r Hm HA TA NB) as (new & S & T1 & T2). eexists; exists new.
    split; [reflexivity|]. split; [exact S|]. split; assumption. }
  destruct (stack t) as [|fr rest] eqn:St; [apply Go; [intros b rest E; discriminate E|exact Hs]|].
  destruct fr; try (apply Go; [intros b' rest' E; injection E as E; discriminate E|exact Hs]).
  - destruct (same_path (group_of t) g); [|discriminate]. apply Go; [intros b' rest' E; injection E as E; discriminate E|exact Hs].
  - discriminate.
Qed.

Theorem sound_ret_holds : sound_ret.
Proof. apply local_of_within, ret_within. Qed.

(* A task returns to a group's body only where the group has no outcome
   yet, or has failed: a group's body is one task, which ends where it
   returns. `well_formed` does not hold this, and without it a return
   writes the group's outcome over the one it held (`grows_ret_fails`,
   fixpoint/lemmas/RetCounterexamples.v). *)
Definition body_unanswered (s : state) (t : task) : Prop :=
  forall g rest h, stack t = MainOf g :: rest -> find_group s g = Some h -> main h = None \/ is_failed h = true.
Definition grows_ret_given : Prop :=
  forall s i t s', laws L -> mode_of s = Running -> wf L s -> nth_error (tasks s) i = Some t -> is_ret (program t) ->
    body_unanswered s t -> step_task L s i t = Some s' -> faulted (step_ends L s') = None ->
    forall j, In j (items_of s) -> j <> ITask t -> covered L (step_ends L s') j.

(* A step that only grows the groups, and adds no equation, keeps what is
   covered and the names apart. *)
Lemma grown_covers x r j : names_apart x -> grown (fun _ => False) x r -> covered L x j -> names_apart r /\ covered L r j.
Proof.
  intros D G C. split; [exact (names_apart_grown _ _ _ (proj1 G) D)|].
  apply (covered_grown L (fun _ => False) x); [exact D|exact G| |exact C].
  intros g y w Hw. rewrite (decision_of_grown L _ _ _ (proj1 G)); [exact Hw|]. intros e [].
Qed.

Theorem grows_ret_given_holds : ends_grow L -> wf_clash_free L -> grows_ret_given.
Proof.
  intros Hends Hcf s i t s' Hl Hm Hwf Ht (r & Hp) Once Hs Hf j Hj Hne.
  pose proof (wf_names_apart L s Hwf) as D.
  assert (Rep : forall ts, covered L (replace s i ts) j) by (intros ts; now apply (covered_replace L s i t)).
  assert (D0 : names_apart (replace s i [])) by exact D.
  assert (M0 : mode_of (replace s i []) = Running) by exact Hm.
  (* the end of a step from a state whose names are apart and covers [j] *)
  assert (End : forall x, names_apart x -> covered L x j -> s' = x -> covered L (step_ends L s') j).
  { intros x Dx Cx ->. now apply Hends. }
  unfold step_task in Hs. destruct (waits_for_ever _); [discriminate|]. destruct (failed_at s (group_of t)); [discriminate|]. rewrite Hp in Hs.
  assert (Back : (forall b rest, stack t <> BlockOf b :: rest) -> Some (back_to L s i t r) = Some s' ->
                 covered L (step_ends L s') j).
  { intros NB E. assert (E' : s' = back_to L s i t r) by congruence. clear E.
    unfold back_to in E'. destruct (stack t) as [|fr rest] eqn:St; [exact (End (replace s i _) D (Rep _) E')|].
    destruct fr as [k op nm|g|q a|a b about kept|a|b].
    - exact (End (replace s i _) D (Rep _) E').
    - destruct (find_group s g) as [h|] eqn:F; [|exact (End (replace s i _) D (Rep _) E')].
      destruct (is_failed h) eqn:Fh; [exact (End (replace s i _) D (Rep _) E')|].
      destruct (Once g rest h St F) as [Mh|Fh']; [|congruence].
      destruct (grown_covers _ _ j D0 (with_main_grown _ (replace s i []) g h r (name t) D0 F Mh) (Rep _)) as [Dr Cr].
      exact (End _ Dr Cr E').
    - destruct (agrees L q a r); [exact (End (replace s i _) D (Rep _) E')|].
      destruct (grown_covers _ _ j D0 (met_conflict_grown _ _ (group_of t) (Conflict (Unmet q a) (sources_of L s t)) None M0 D0) (Rep _))
        as [Dr Cr].
      exact (End _ Dr Cr E').
    - assert (Refused_ : (forall v, r <> Ok v) ->
                         covered L (step_ends L s') j).
      { intros Nr. destruct r as [v|d|]; [now destruct (Nr v)| |];
          (destruct about as [x|]; [subst s'; now rewrite faulted_ends in Hf|]);
          (destruct (grown_covers _ _ j D0 (met_conflict_grown _ _ (group_of t) (Conflict Unequal (sources_of L s t)) (Some (OfValue a)) M0 D0) (Rep _))
             as [Dr Cr]; exact (End _ Dr Cr E')). }
      destruct r as [v|d|]; [|apply Refused_; intros v E; discriminate E..].
      destruct (tell_grows L (replace s i []) (group_of t) (Teller (sources_of L s t) None) None a b j Hl D0 (Rep _)) as [D1 C1].
      (* each write an accepted equation's run kept keeps the names apart
         and what is covered *)
      assert (Fo : forall l x0, names_apart x0 -> covered L x0 j ->
                names_apart (fold_left (kept_step (sources_of L s t) about (group_of t)) l x0) /\
                covered L (fold_left (kept_step (sources_of L s t) about (group_of t)) l x0) j).
      { intros l; induction l as [|e l IH]; intros x0 Dx Cx; [split; assumption|]. cbn [fold_left].
        assert (Step : names_apart (kept_step (sources_of L s t) about (group_of t) x0 e) /\
                       covered L (kept_step (sources_of L s t) about (group_of t) x0 e) j).
        { destruct e; unfold kept_step.
          - exact (tell_grows L x0 (group_of t) (Teller (sources_of L s t) about) None _ _ j Hl Dx Cx).
          - exact (made_in_kept_apart L j x0 (group_of t) _ (conj Dx Cx)).
          - exact (read_head_kept_apart L j x0 (group_of t) _ _ _ _ Hl (conj Dx Cx)). }
        exact (IH _ (proj1 Step) (proj2 Step)). }
      destruct (Fo kept _ D1 C1) as [Df Cf]. cbv beta delta [kept_step] in Df, Cf. cbv zeta in E'. unfold tell in E'.
      exact (End _ Df Cf E').
    - exact (End (replace s i _) D (Rep _) E').
    - exfalso. exact (NB b rest eq_refl). }
  destruct (stack t) as [|fr rest] eqn:St; [apply Back; [intros b rest E; discriminate E|exact Hs]|].
  destruct fr; try (apply Back; [intros b' rest' E; injection E as E; discriminate E|exact Hs]).
  - destruct (same_path (group_of t) g); [|discriminate]. apply Back; [intros b' rest' E; injection E as E; discriminate E|exact Hs].
  - discriminate.
Qed.

End Ret.

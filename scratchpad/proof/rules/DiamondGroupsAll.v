(* The diamond in its two cases with a group's step, for every rule:
   rounds, items and trials included.

   A group with a step is settled, so every task inside it is blocked,
   and two groups with a step are never one inside the other
   (`steps_apart`). What a stepping group reads lies inside its home: the
   group itself, where it is a frame, a block's try or group, or a round
   (a round steps only where it has settled on itself, `stable_alone`);
   and the frame around, where it is a trial, since a task in a trial may
   wait on a fact made anywhere in the trial's frame.

   A trial opened in a round has a frame that holds more than the trial:
   the round's frame holds the round's siblings too. Nothing of them
   moves while the trial is open (`still_beside_trials`): the round got
   the trial's opener from an item its frame chose, settled, and since
   then only the round's own work has run, whose tells stay in the round.
   So the other step of a diamond is never in the home of a stepping
   trial (`task_outside_trial_frame`, `group_outside_trial_frame`).

   A round with a step has answered and has settled on itself
   (`round_step_alone`), since a round whose answer moves nothing is
   kept at once (`rounds_throw`): what its tasks wait on is made inside
   it, and its siblings' steps cannot take its step away. *)
From Stdlib Require Import List Arith Bool Permutation Lia.
From Proof Require Import Design Machine Invariants Independence Alike Respect Diamond DiamondGroups.
Import ListNotations.

Section DiamondGroupsAll.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
Hypothesis laws : join_laws improve.
Hypothesis kept : final_is_kept improve final.

Local Abbreviation step_task := (step_task improve final cells_of rule declare).
Local Abbreviation group_step := (group_step improve final cells_of rule declare).
Local Abbreviation enabled := (enabled improve final cells_of rule declare).
Local Abbreviation settled := (settled improve final cells_of rule declare).
Local Abbreviation stable := (stable improve final cells_of rule declare).
Local Abbreviation stable_in := (stable_in improve final cells_of rule declare).
Local Abbreviation can_step := (can_step improve final cells_of rule declare).
Local Abbreviation deferring := (deferring improve final cells_of rule declare).
Local Abbreviation reached := (reached improve final cells_of rule declare).

(* ------------------------------------------------------------ an invariant this proof needs *)

(* Beside an open trial, in its frame but outside the group it opened in,
   nothing steps: no task there can step and no group there has a step.
   Where the trial opened in its frame this is empty
   (`trial_holds_frame`). Where it opened in a round, the round's frame
   holds the round's siblings, and they are still: the opener came to the
   round as an item its attempt chose, settled, and since then only work
   inside the round has run, whose tells stay in the round's layer.

   Without it the diamond fails on a machine that is `wf`: a trial [k]
   opened by a round [R] in a frame [F], whose body waits on a hole made
   in a sibling [g] of [R] in [F] (stable, since the hole is made inside
   [F]), and [g] settled with its body's refusal. [g]'s step clears the
   hole, after which [k] is no longer stable and its step is gone. *)
Definition still_beside_trials (m : machine) :=
  forall h, In h (groups m) -> kind h = Trial ->
  (forall i t, nth_error (tasks m) i = Some t -> within m (group_of t) (frame_of m (gid h)) = true ->
               within m (group_of t) (up h) = false -> step_task m i t = None) /\
  (forall x, In x (groups m) -> within m (gid x) (frame_of m (gid h)) = true ->
             within m (gid x) (up h) = false -> group_step m (gid x) = None).

Theorem reached_still_beside_trials m : reached m -> still_beside_trials m.
Admitted.

(* A round whose rule has answered throws its work away: a round whose
   answer moves nothing is kept at once, as its body answers (`back_to`).
   Without it a round could take its step (run again at the value it
   assumed) while not settled on itself, and a sibling's step could
   take that step away: what the round's tasks wait on would be read in
   the round's frame. *)
Definition rounds_throw (m : machine) :=
  forall h, In h (groups m) -> main h <> None ->
  match kind h with Round _ _ _ _ => throws declare h = true | _ => True end.

Theorem reached_rounds_throw m : reached m -> rounds_throw m.
Admitted.

(* ------------------------------------------------------------ what a group's step reads first *)

(* A group with a step is settled, found, and not a deferring round. *)
Lemma group_step_some m g m1 :
  group_step m g = Some m1 -> settled m g = true /\ exists h, find_group m g = Some h /\ deferring m h = false.
Proof.
  unfold Machine.group_step. destruct (settled m g) eqn:S; [simpl | discriminate].
  destruct (find_group m g) as [h |] eqn:F; [| discriminate].
  destruct (deferring m h) eqn:D; [discriminate |]. intros _. split; [reflexivity | exists h; split; [reflexivity | assumption]].
Qed.

(* A settled group is stable: no task inside it can step. *)
Lemma settled_blocks m g i t :
  settled m g = true -> nth_error (tasks m) i = Some t -> within m (group_of t) g = true -> step_task m i t = None.
Proof.
  intros S Hi W. unfold Machine.settled, Machine.stable in S. apply andb_true_iff in S as [S _].
  unfold Machine.stable_in in S. rewrite forallb_forall in S.
  specialize (S (i, t) (nth_in_indexed _ _ _ Hi)). simpl in S. rewrite W in S. simpl in S.
  apply andb_true_iff in S as [S _]. unfold Machine.can_step in S.
  destruct (step_task m i t); [discriminate | reflexivity].
Qed.

(* A task that can step is outside every group with a step. *)
Lemma task_outside_step m g m2 i t m1 :
  group_step m g = Some m2 -> nth_error (tasks m) i = Some t -> step_task m i t = Some m1 -> within m (group_of t) g = false.
Proof.
  intros G Hi St. destruct (group_step_some m g m2 G) as [S _].
  destruct (within m (group_of t) g) eqn:W; [| reflexivity].
  rewrite (settled_blocks m g i t S Hi W) in St. discriminate.
Qed.

(* A settled group holds no group with a step strictly inside it. *)
Lemma settled_inner m g x m1 :
  names_once m -> settled m g = true -> In x (groups m) -> strictly m (gid x) g = true ->
  group_step m (gid x) = Some m1 -> False.
Proof.
  intros N S Hin St G. destruct (group_step_some m (gid x) m1 G) as [Sx [hx [Fx Dx]]].
  rewrite (find_group_in m x N Hin) in Fx. injection Fx as <-.
  unfold Machine.settled in S. apply andb_true_iff in S as [_ S]. rewrite forallb_forall in S.
  specialize (S x Hin). rewrite St, Dx in S. simpl in S. rewrite orb_false_r in S.
  unfold Machine.settled in Sx. apply andb_true_iff in Sx as [Sx _]. rewrite Sx in S. discriminate.
Qed.

(* Two groups with a step are never one inside the other. *)
Lemma steps_apart m hk g m1 m2 :
  names_once m -> In hk (groups m) -> gid hk <> g ->
  group_step m g = Some m1 -> group_step m (gid hk) = Some m2 -> within m (gid hk) g = false.
Proof.
  intros N Hin Ne G K. destruct (within m (gid hk) g) eqn:W; [| reflexivity]. exfalso.
  destruct (group_step_some m g m1 G) as [S _].
  apply (settled_inner m g hk m2 N S Hin); [apply strictly_iff; split; assumption | assumption].
Qed.

(* ------------------------------------------------------------ the home of a trial *)

(* A group inside [u], other than [u], is inside a child of [u]. *)
Lemma child_on_way m u x :
  tree m -> find_group m x <> None -> within m x u = true -> x <> u ->
  exists c, find_group m c <> None /\ up_of m c = u /\ c <> u /\ within m x c = true.
Proof.
  intros T. remember (length (chain m x)) as n eqn:En. revert x En.
  induction n as [n IH] using lt_wf_ind. intros x En Fx W Ne.
  assert (Nx : x <> []).
  { intro E. subst x. apply within_chain in W. unfold chain in W.
    pose proof T as (_ & Hr & _). destruct (length (groups m)); simpl in W.
    - destruct W as [W | []]. congruence.
    - rewrite Hr in W. simpl in W. destruct W as [W | []]. congruence. }
  apply (within_up m x u T Fx Nx) in W as [W | W]; [contradiction |].
  destruct (list_eq_dec Nat.eq_dec (up_of m x) u) as [Eu | Eu].
  - exists x. split; [assumption | split; [assumption | split; [assumption | apply within_refl]]].
  - assert (Fu : find_group m (up_of m x) <> None).
    { apply (chain_found m x T Fx). rewrite (chain_up m x T Fx Nx). right. apply chain_head. }
    destruct (IH (length (chain m (up_of m x)))) with (x := up_of m x) as (c & Fc & Uc & Nc & Wc); try assumption; try reflexivity.
    + rewrite En, (chain_up m x T Fx Nx). simpl. lia.
    + exists c. split; [assumption | split; [assumption | split; [assumption |]]].
      apply (within_up m x c T Fx Nx). right. assumption.
Qed.

(* Inside the group a trial opened in, everything is inside the trial. *)
Lemma inside_trial_up m k hk x :
  wf improve m -> find_group m k = Some hk -> kind hk = Trial -> find_group m x <> None ->
  within m x (up hk) = true -> x <> up hk -> within m x k = true.
Proof.
  intros W Hk Kt Fx Wx Ne. pose proof W as (T & _ & _ & _ & Th & _).
  destruct (child_on_way m (up hk) x T Fx Wx Ne) as (c & Fc & Uc & Nc & Wc).
  destruct (find_group_found m c Fc) as [hc Hc]. apply find_group_some in Hc as Hc'. destruct Hc' as [Hcin Hcid].
  apply find_group_some in Hk as Hk'. destruct Hk' as [Hkin Hkid].
  assert (Uh : up hc = up hk) by (unfold up_of in Uc; rewrite Hc in Uc; assumption).
  destruct (Th hk Hkin Kt) as (_ & G & _).
  pose proof (G hc Hcin Uh ltac:(congruence)) as E. rewrite <- Hkid, <- E, Hcid. assumption.
Qed.

(* A task that can step is outside the frame of a trial with a step. *)
Lemma task_outside_trial_frame m k hk i t m1 m2 :
  reached m -> find_group m k = Some hk -> kind hk = Trial -> group_step m k = Some m2 ->
  nth_error (tasks m) i = Some t -> step_task m i t = Some m1 -> within m (group_of t) (frame_of m k) = false.
Proof.
  intros R Hk Kt G Hi St. pose proof (reached_invariants improve final cells_of rule declare m R) as W.
  pose proof W as (T & _ & _ & _ & Th & _).
  apply find_group_some in Hk as Hk'. destruct Hk' as [Hkin Hkid].
  destruct (within m (group_of t) (frame_of m k)) eqn:Wf; [exfalso | reflexivity].
  destruct (within m (group_of t) (up hk)) eqn:Wu.
  - destruct (list_eq_dec Nat.eq_dec (group_of t) (up hk)) as [E | E].
    + destruct (Th hk Hkin Kt) as (Ht & _). apply (Ht t (nth_error_In _ _ Hi) E).
    + assert (Fx : find_group m (group_of t) <> None) by (apply (in_groups_task improve m W); eapply nth_error_In; eassumption).
      pose proof (inside_trial_up m k hk (group_of t) W Hk Kt Fx Wu E) as Wk.
      rewrite (task_outside_step m k m2 i t m1 G Hi St) in Wk. discriminate.
  - destruct (reached_still_beside_trials m R hk Hkin Kt) as [Hs _]. rewrite Hkid in Hs.
    rewrite (Hs i t Hi Wf Wu) in St. discriminate.
Qed.

(* Another group with a step is outside the frame of a trial with a step. *)
Lemma group_outside_trial_frame m k hk hx m1 m2 :
  reached m -> find_group m k = Some hk -> kind hk = Trial -> group_step m k = Some m2 ->
  In hx (groups m) -> gid hx <> k -> group_step m (gid hx) = Some m1 -> within m (gid hx) (frame_of m k) = false.
Proof.
  intros R Hk Kt G Hin Ne Gx. pose proof (reached_invariants improve final cells_of rule declare m R) as W.
  pose proof W as (T & N & _).
  apply find_group_some in Hk as Hk'. destruct Hk' as [Hkin Hkid].
  destruct (within m (gid hx) (frame_of m k)) eqn:Wf; [exfalso | reflexivity].
  destruct (within m (gid hx) (up hk)) eqn:Wu.
  - destruct (list_eq_dec Nat.eq_dec (gid hx) (up hk)) as [E | E].
    + (* the group the trial opened in holds the trial, which is stable *)
      destruct (group_step_some m (gid hx) m1 Gx) as [Sx _].
      apply (settled_inner m (gid hx) hk m2 N Sx Hkin); [| rewrite Hkid; assumption].
      assert (Nk : k <> []).
      { intro Ek. destruct (Invariants.reached_shaped improve final cells_of rule declare m R) as (Sr & _).
        unfold kind_of in Sr. rewrite <- Ek, Hk, Kt in Sr. discriminate. }
      pose proof T as (_ & _ & Hu & _). destruct (Hu hk Hkin) as [_ Hne]; [congruence |].
      apply strictly_iff. split.
      * rewrite E, Hkid. apply within_chain.
        rewrite (chain_up m k T ltac:(congruence) Nk). right. unfold up_of. rewrite Hk. apply chain_head.
      * rewrite E. congruence.
    + pose proof (inside_trial_up m k hk (gid hx) W Hk Kt (group_found m hx N Hin) Wu E) as Wk.
      rewrite (steps_apart m hx k m2 m1 N Hin Ne G Gx) in Wk. discriminate.
  - destruct (reached_still_beside_trials m R hk Hkin Kt) as [_ Hs]. rewrite Hkid in Hs.
    rewrite (Hs hx Hin Wf Wu) in Gx. discriminate.
Qed.

(* ------------------------------------------------------------ the home of a round *)

(* A round with a step has answered and has settled on itself: its
   tasks wait only on what is made inside it, and no group inside it is
   stable. *)
Lemma round_step_alone m h q key x st m1 :
  names_once m -> rounds_throw m -> In h (groups m) -> kind h = Round q key x st -> group_step m (gid h) = Some m1 ->
  main h <> None /\ stable_alone improve final cells_of rule declare m (gid h) = true /\
  (forall y, In y (groups m) -> strictly m (gid y) (gid h) = true -> stable m (gid y) = false).
Proof.
  intros N Rt Hin Kh G. destruct (group_step_some m (gid h) m1 G) as [_ [h' [F D]]].
  rewrite (find_group_in m h N Hin) in F. injection F as <-.
  unfold Machine.deferring in D. rewrite Kh in D.
  destruct (main h) as [r |] eqn:Mh; [| discriminate].
  pose proof (Rt h Hin ltac:(congruence)) as Th. rewrite Kh in Th. rewrite Th in D. simpl in D.
  apply negb_false_iff, andb_true_iff in D as [A I]. split; [discriminate | split; [exact A |]].
  intros y Hy Sy. rewrite forallb_forall in I. specialize (I y Hy). rewrite Sy in I. simpl in I.
  apply negb_true_iff in I. exact I.
Qed.

End DiamondGroupsAll.

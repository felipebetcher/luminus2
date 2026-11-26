(* `barrier_stays` (Barrier.v), from two lemmas over what a barrier's
   decision reads (`reads_kept`).

   A ready barrier is stable and settled, so every other step of the
   state is beside it (`beside`): a task outside it steps, or a group
   neither inside it nor around it decides (`beside_of_step`, proved).

   - `beside_keeps_reads`: a step beside a ready barrier keeps what its
     decision reads: everything inside the barrier's frame, each with its
     chain; the groups around the frame; Root but the facts of a block
     that left by the step; the mode; and the blocks that have left. It
     is proved (`beside_keeps_reads_given`) from two lemmas over the
     barrier's block, a group's chain below Root (`apart`):
     - `block_still_beside_barrier`: nothing of the barrier's block steps
       beside it. A property of the runs: the block was stable when the
       barrier's trial opened, and nothing it waits on is written but
       inside the trial.
     - `another_block_keeps_reads`: a step of another block keeps what
       the decision reads. A block writes its own groups, and Root only
       with its own facts as it leaves.
   - `decision_reads_kept`: a ready barrier on a state that keeps what its
     decision read decides alike inside it. This is the decision's
     locality: it reads its frame, its chain, and the facts of its own
     block and of blocks that have left.

   The search checks `reads_kept` on every step beside a barrier's
   decision, running and explaining (`beside_keeps_reads`,
   search/holes.ml), and `block_still_beside_barrier` at every barrier's
   decision, running (search/checks_barrier.ml). *)
From Stdlib Require Import List Bool Relations.
From Proof Require Import Engine EngineStatements fixpoint.lemmas.Assembly fixpoint.lemmas.Covering necessary.Barrier.
Import ListNotations.

Section BarrierStays.
Variable L : language.

(* [s2] keeps what [g]'s decision reads in [s]. *)
Definition reads_kept (s s2 : state) (g : list nat) : Prop :=
  let home := frame_of s g in
  let inside st x := within st x home in
  filter (fun t => inside s2 (group_of t)) (tasks s2) = filter (fun t => inside s (group_of t)) (tasks s) /\
  filter (fun h => inside s2 (gid h)) (groups s2) = filter (fun h => inside s (gid h)) (groups s) /\
  filter (fun e => inside s2 (fst e)) (choices s2) = filter (fun e => inside s (fst e)) (choices s) /\
  filter (fun e => inside s2 (fst (fst e))) (awaiting s2) = filter (fun e => inside s (fst (fst e))) (awaiting s) /\
  filter (fun e => inside s2 (trial_of e)) (aside s2) = filter (fun e => inside s (trial_of e)) (aside s) /\
  (forall y, inside s y = true -> chain s2 y = chain s y /\ find_group s2 y = find_group s y) /\
  (forall y, In y (chain s home) -> y <> [] -> find_group s2 y = find_group s y) /\
  (exists h h2, find_group s [] = Some h /\ find_group s2 [] = Some h2 /\ h2 = with_facts h (facts h2) /\
     forall f, gone s (owner L f) = gone s2 (owner L f) -> assoc fact_eqb (facts h2) f = assoc fact_eqb (facts h) f) /\
  mode_of s2 = mode_of s /\
  (forall b, gone s b = true -> gone s2 b = true).

(* A step beside [g]: of a task outside it, or the decision of a group
   neither inside it nor around it. *)
Definition beside (s s2 : state) (g : list nat) : Prop :=
  (exists i t x, nth_error (tasks s) i = Some t /\ within s (group_of t) g = false /\
                 step_task L s i t = Some x /\ s2 = step_ends L x) \/
  (exists h x, In h (groups s) /\ within s (gid h) g = false /\ within s g (gid h) = false /\
               group_decision L s (gid h) = Some x /\ s2 = step_ends L x).

(* No group but Root is on both [x]'s chain and [g]'s: [x] is of another
   block than [g]. *)
Definition apart (s : state) x g : bool := forallb (fun y => same_path y [] || negb (within s g y)) (chain s x).

Definition block_still_beside_barrier : Prop :=
  forall s g d, laws L -> reached L s -> barrier_decision L s g = Some d ->
    (forall i t, nth_error (tasks s) i = Some t -> within s (group_of t) g = false -> apart s (group_of t) g = false ->
       step_task L s i t = None) /\
    (forall h, In h (groups s) -> within s (gid h) g = false -> within s g (gid h) = false -> apart s (gid h) g = false ->
       group_decision L s (gid h) = None).

Definition another_block_keeps_reads : Prop :=
  forall s s2 g d, laws L -> reached L s -> barrier_decision L s g = Some d ->
    ((exists i t x, nth_error (tasks s) i = Some t /\ apart s (group_of t) g = true /\
                    step_task L s i t = Some x /\ s2 = step_ends L x) \/
     (exists h x, In h (groups s) /\ apart s (gid h) g = true /\ group_decision L s (gid h) = Some x /\ s2 = step_ends L x)) ->
    fault_free L s2 -> find_group s2 g <> None -> failed_at s2 g = false -> reads_kept s s2 g.

Definition beside_keeps_reads : Prop :=
  forall s s2 g d, laws L -> reached L s -> barrier_decision L s g = Some d -> beside s s2 g ->
    fault_free L s2 -> find_group s2 g <> None -> failed_at s2 g = false -> reads_kept s s2 g.

Definition decision_reads_kept : Prop :=
  forall s s2 g d, laws L -> reached L s -> reached L s2 -> barrier_decision L s g = Some d -> reads_kept s s2 g ->
    fault_free L s2 -> find_group s2 g <> None -> failed_at s2 g = false ->
    exists d2, barrier_decision L s2 g = Some d2 /\ alike_inside g (step_ends L d) (step_ends L d2).

(* ------------------------------------------------------------ every other step is beside *)

Lemma ready_of_decision s g d :
  barrier_decision L s g = Some d -> ready_barrier L s g = true /\ group_decision L s g = Some d.
Proof. unfold barrier_decision. now destruct (ready_barrier L s g). Qed.

Lemma failed_steps_not s i t : failed_at s (group_of t) = true -> step_task L s i t = None.
Proof. intros H. unfold step_task. destruct (waits_for_ever t); [reflexivity|]. destruct (ready_choice L t); [reflexivity|]. now rewrite H. Qed.

(* A ready barrier is a group of the state. *)
Lemma ready_found s g : ready_barrier L s g = true -> exists hg, In hg (groups s) /\ gid hg = g.
Proof.
  unfold ready_barrier, is_barrier, kind_at, find_group. intros H.
  destruct (find (fun h => same_path (gid h) g) (groups s)) as [hg|] eqn:E.
  - exists hg. apply find_some in E as [Hin Hs]. split; [assumption|]. now apply same_path_eq.
  - rewrite !andb_true_iff in H. destruct H as [[[_ _] Hk] _]. discriminate.
Qed.

(* Nothing inside a stable group steps. *)
Lemma stable_none_steps s g i t x :
  stable L s g = true -> nth_error (tasks s) i = Some t -> within s (group_of t) g = true ->
  step_task L s i t = Some x -> False.
Proof.
  unfold stable, stable_in. intros Hst Hi Hw Hx.
  apply andb_prop in Hst as [Hts _].
  rewrite forallb_forall in Hts. specialize (Hts (i, t) (in_indexed _ _ _ Hi)). cbn in Hts.
  rewrite Hw in Hts. cbn in Hts.
  destruct (failed_at s (group_of t)) eqn:Hf.
  - rewrite (failed_steps_not s i t Hf) in Hx. discriminate.
  - cbn in Hts. unfold can_step in Hts. rewrite Hx in Hts. discriminate.
Qed.

(* A group with a decision has a step ready. *)
Lemma decision_ready s y x :
  group_decision L s y = Some x -> settled L s y = true /\ (ready_own L s y || ready_barrier L s y) = true.
Proof.
  unfold group_decision. destruct (same_path y [] || negb (settled L s y)) eqn:E; [discriminate|].
  apply orb_false_iff in E as [_ Hs]. apply negb_false_iff in Hs.
  intros Hd. split; [assumption|].
  unfold settled in Hs. apply andb_prop in Hs as [Hst _].
  unfold ready_own. rewrite Hst. cbn.
  destruct (own_step L s y); [reflexivity|].
  destruct (ready_barrier L s y); [apply orb_true_r | discriminate].
Qed.

(* What [least] answers is in its list. *)
Lemma least_in {A} (lt : A -> A -> bool) l x : least lt l = Some x -> In x l.
Proof.
  unfold least.
  assert (H : forall l acc, fold_left (fun acc x => match acc with Some y => if lt x y then Some x else acc | None => Some x end) l acc = Some x ->
                            acc = Some x \/ In x l).
  { induction l0 as [|a l0 IH]; intros acc Hf; cbn in Hf; [now left|].
    destruct (IH _ Hf) as [Hacc|Hin]; [|right; now right].
    destruct acc as [y|]; [destruct (lt a y)|].
    - injection Hacc as ->. right. now left.
    - now left.
    - injection Hacc as ->. right. now left. }
  intros Hl. destruct (H l None Hl) as [Hn|Hin]; [discriminate|assumption].
Qed.

(* The explanation's one step is one of the steps a run may take. *)
Lemma explaining_is_a_step s x :
  In x (explaining_step L s) -> In x (propagation_steps L s ++ decision_steps L s).
Proof.
  unfold explaining_step.
  destruct (least _ (flat_map _ (indexed (tasks s)))) as [[n r]|] eqn:Em.
  - intros [<-|[]]. apply in_or_app. left.
    apply least_in in Em. apply in_flat_map in Em as ([i t] & Hit & Hr). cbn in Hr.
    unfold propagation_steps. apply in_flat_map. exists (i, t). split; [assumption|]. cbn.
    destruct (step_task L s i t); [|destruct Hr]. destruct Hr as [Hr|[]]. injection Hr as _ ->. now left.
  - destruct (least _ (flat_map _ (groups s))) as [[n r]|] eqn:Ed; [|intros []].
    intros [<-|[]]. apply in_or_app. right.
    apply least_in in Ed. apply in_flat_map in Ed as (h & Hh & Hr).
    unfold decision_steps. apply in_flat_map. exists h. split; [assumption|].
    destruct (group_decision L s (gid h)); [|destruct Hr]. destruct Hr as [Hr|[]]. injection Hr as _ ->. now left.
Qed.

(* Every other step a state with a ready barrier takes is beside it. *)
Lemma beside_of_step s s2 g d :
  barrier_decision L s g = Some d -> step L s s2 -> s2 <> step_ends L d -> fault_free L s2 -> beside s s2 g.
Proof.
  intros Hd Hstep Hne [Hfault Hnow].
  apply ready_of_decision in Hd as [Hready Hgd].
  unfold step, steps in Hstep.
  destruct (faulted s); [destruct Hstep|].
  destruct (fault_now L s) as [f|].
  { destruct Hstep as [<-|[]]. discriminate. }
  assert (Hstep' : exists x, s2 = step_ends L x /\ In x (propagation_steps L s ++ decision_steps L s)).
  { destruct (mode_of s); apply in_map_iff in Hstep as (x & Hx2 & Hx); exists x; (split; [now symmetry|]).
    - assumption.
    - now apply explaining_is_a_step. }
  clear Hstep. destruct Hstep' as (x & -> & Hx).
  apply in_app_or in Hx as [Hx|Hx].
  - (* a task's step *)
    left. unfold propagation_steps in Hx. apply in_flat_map in Hx as ([i t] & Hit & Hx).
    cbn in Hx. destruct (step_task L s i t) as [x'|] eqn:Ht; [|destruct Hx].
    destruct Hx as [<-|[]].
    pose proof (indexed_nth _ _ _ Hit) as Hi.
    exists i, t, x'. repeat split; try assumption; try reflexivity.
    destruct (within s (group_of t) g) eqn:Hw; [|reflexivity]. exfalso.
    unfold ready_barrier in Hready. rewrite !andb_true_iff in Hready.
    destruct Hready as [[[_ Hst] _] _].
    exact (stable_none_steps s g i t x' Hst Hi Hw Ht).
  - (* a group's decision *)
    right. unfold decision_steps in Hx. apply in_flat_map in Hx as (h & Hh & Hx).
    destruct (group_decision L s (gid h)) as [x'|] eqn:Hdx; [|destruct Hx].
    destruct Hx as [<-|[]].
    destruct (same_path (gid h) g) eqn:Esame.
    { apply same_path_eq in Esame. rewrite Esame, Hgd in Hdx. injection Hdx as <-. now exfalso. }
    destruct (decision_ready s (gid h) x' Hdx) as [Hsh Hrh].
    exists h, x'. repeat split; try assumption; try reflexivity.
    + (* not inside [g]: [g] is settled *)
      apply decision_ready in Hgd as [Hsg _].
      unfold settled in Hsg. apply andb_prop in Hsg as [_ Hall].
      rewrite forallb_forall in Hall. specialize (Hall h Hh).
      rewrite Hrh, orb_false_r in Hall. apply negb_true_iff in Hall.
      unfold strictly in Hall. rewrite Esame in Hall. cbn in Hall. now rewrite andb_true_r in Hall.
    + (* not around [g]: [h] is settled, and [g] is ready inside it *)
      destruct (ready_found s g Hready) as (hg & Hhg & Hgid).
      unfold settled in Hsh. apply andb_prop in Hsh as [_ Hall].
      rewrite forallb_forall in Hall. specialize (Hall hg Hhg).
      rewrite Hgid, Hready, orb_true_r in Hall. cbn in Hall. rewrite orb_false_r in Hall.
      apply negb_true_iff in Hall. unfold strictly in Hall.
      destruct (same_path g (gid h)) eqn:E2.
      { apply same_path_eq in E2. rewrite E2, same_path_refl in Esame. discriminate. }
      cbn in Hall. now rewrite andb_true_r in Hall.
Qed.

(* ------------------------------------------------------------ a step beside is another block's *)

Theorem beside_keeps_reads_given :
  block_still_beside_barrier -> another_block_keeps_reads -> beside_keeps_reads.
Proof.
  intros Hstill Hother s s2 g d Hlaws Hreached Hd Hbeside Hfree Hfound Hunfailed.
  destruct (Hstill s g d Hlaws Hreached Hd) as [Htasks Hgroups].
  apply (Hother s s2 g d Hlaws Hreached Hd); [|assumption..].
  destruct Hbeside as [(i & t & x & Hi & Hw & Hx & ->)|(h & x & Hh & Hin & Har & Hx & ->)].
  - left. exists i, t, x. repeat split; try assumption.
    destruct (apart s (group_of t) g) eqn:Ha; [reflexivity|].
    now rewrite (Htasks i t Hi Hw Ha) in Hx.
  - right. exists h, x. repeat split; try assumption.
    destruct (apart s (gid h) g) eqn:Ha; [reflexivity|].
    now rewrite (Hgroups h Hh Hin Har Ha) in Hx.
Qed.

(* ------------------------------------------------------------ the statement *)

Theorem barrier_stays_holds :
  beside_keeps_reads -> decision_reads_kept -> barrier_stays L.
Proof.
  intros Hkeeps Hlocal s s2 g d Hlaws Hreached Hd Hstep Hne Hfree Hfound Hunfailed.
  pose proof (beside_of_step s s2 g d Hd Hstep Hne Hfree) as Hbeside.
  assert (Hreached2 : reached L s2).
  { destruct Hreached as (m & bs & given & Hruns). exists m, bs, given. eapply rt_trans; [eassumption | now apply rt_step]. }
  pose proof (Hkeeps s s2 g d Hlaws Hreached Hd Hbeside Hfree Hfound Hunfailed) as Hkept.
  exact (Hlocal s s2 g d Hlaws Hreached Hreached2 Hd Hkept Hfree Hfound Hunfailed).
Qed.

End BarrierStays.

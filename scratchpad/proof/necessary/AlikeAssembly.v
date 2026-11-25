(* `alike_steps_alike` (EngineStatements.v) assembled from its cases: a
   step of a task, by its verb (`alike_steps_alike_by`, AlikeSteps.v); a
   group's own step; the barrier's step; and the fault. `SettledValue` and
   `WholeValue` take no step of a task (`barrier_reads_wait_for_a_barrier`).

   The statement assembled takes the other state reached too
   (`alike_steps_alike_given`): `Ask`'s case is false without it
   (fixpoint/findings/alike_steps_alike_ask-waits.md). Each case is taken
   in that form, which every case stated without it gives
   (`given_of_by`).

   The fault's case is proved from `alike_faults_alike`, that alike
   states hold the same fault, which the cases of the tell track take too
   (`fault_free_alike`); that premise, and the cases of a group's own step
   and the barrier's step, are stated here and not proved. Each rests on
   the search's check of pairs of reached states (`PAIRS=1 sh
   search/holes.sh`, a tally for each; NECESSARY.md, "What the set rests
   on", gives the counts). A group's own step breaks there on E2
   (fixpoint/findings/alike_steps_alike-kept-marks.md): an attempt keeps
   in one state, and in the other it must first run an equation of its
   own, which writes what the first state lacks. A proof of either case
   needs what every case of a task needs besides its own share
   (AlikeTaskSteps.v): that the end of a step keeps alike states alike,
   and that a read through the layers of a chain answers alike; and, for
   a group's own step, that whether a group is settled reads only what
   `alike` compares. *)
From Stdlib Require Import List Permutation Relations.
From Proof Require Import Engine EngineStatements EngineLayer1 necessary.AlikeSteps
  fixpoint.lemmas.Foundations fixpoint.lemmas.Heads fixpoint.lemmas.Reads
  fixpoint.lemmas.Assembly fixpoint.Ask fixpoint.Require fixpoint.AtLeast fixpoint.FinalValue
  fixpoint.HeadOf fixpoint.Bound fixpoint.MakeHole fixpoint.MakeDecided fixpoint.Tell
  fixpoint.TellFact fixpoint.Decide fixpoint.Post fixpoint.Attempt fixpoint.Ret.
Import ListNotations.

Section Assembly.
Variable L : language.

(* `alike_steps_alike` of two states each reached. *)
Definition alike_steps_alike_given : Prop :=
  forall s1 s2 s1', laws L -> reached L s1 -> reached L s2 -> mode_of s1 = Running -> alike L s1 s2 -> step L s1 s1' ->
    exists s2', runs L s2 s2' /\ alike L s1' s2'.

(* A verb's case, of two states each reached. *)
Definition alike_steps_alike_by_given (P : prog -> Prop) : Prop :=
  forall s1 s2 i t r, laws L -> reached L s1 -> reached L s2 -> mode_of s1 = Running -> alike L s1 s2 -> fault_free L s1 ->
    nth_error (tasks s1) i = Some t -> P (program t) -> step_task L s1 i t = Some r ->
    exists s2', runs L s2 s2' /\ alike L (step_ends L r) s2'.

Lemma given_of_by P : alike_steps_alike_by L P -> alike_steps_alike_by_given P.
Proof. intros H s1 s2 i t r La R1 _ M A F N Pt S. exact (H s1 s2 i t r La R1 M A F N Pt S). Qed.

(* A group's decision, whose kind [own] tells apart: its own step, or
   the barrier's where it has none. *)
Definition alike_steps_alike_decision (own : bool) : Prop :=
  forall s1 s2 g r, laws L -> reached L s1 -> reached L s2 -> mode_of s1 = Running -> alike L s1 s2 -> fault_free L s1 ->
    group_decision L s1 g = Some r ->
    match own_step L s1 g with Some _ => own = true | None => own = false end ->
    exists s2', runs L s2 s2' /\ alike L (step_ends L r) s2'.
Definition alike_steps_alike_own_step : Prop := alike_steps_alike_decision true.
Definition alike_steps_alike_barrier_step : Prop := alike_steps_alike_decision false.

(* The fault a state holds, which ends the run. *)
Definition alike_steps_alike_fault : Prop :=
  forall s1 s2 f, laws L -> reached L s1 -> reached L s2 -> mode_of s1 = Running -> alike L s1 s2 ->
    faulted s1 = None -> fault_now L s1 = Some f ->
    exists s2', runs L s2 s2' /\ alike L (with_fault s1 f) s2'.

Theorem alike_steps_alike_from_cases :
  alike_steps_alike_fault ->
  alike_steps_alike_by_given is_ret -> alike_steps_alike_by_given is_ask -> alike_steps_alike_by_given is_require ->
  alike_steps_alike_by_given is_at_least -> alike_steps_alike_by_given is_final_value ->
  alike_steps_alike_by_given is_head_of -> alike_steps_alike_by_given is_bound ->
  alike_steps_alike_by_given is_make_hole -> alike_steps_alike_by_given is_make_decided ->
  alike_steps_alike_by_given is_tell -> alike_steps_alike_by_given is_tell_fact ->
  alike_steps_alike_by_given is_decide -> alike_steps_alike_by_given is_post ->
  alike_steps_alike_by_given is_attempt ->
  alike_steps_alike_own_step -> alike_steps_alike_barrier_step ->
  alike_steps_alike_given.
Proof.
  intros Fa Rt Ak Rq AL FV HO Bd MH MD Tl TF Dc Ps At Own Bar s1 s2 s1' La R1 R2 M A St.
  unfold step, steps in St.
  destruct (faulted s1) as [x|] eqn:Fd; [contradiction St|].
  destruct (fault_now L s1) as [f|] eqn:Fn.
  { destruct St as [<-|[]]. exact (Fa s1 s2 f La R1 R2 M A Fd Fn). }
  assert (FF : fault_free L s1) by (split; assumption).
  rewrite M in St. apply in_map_iff in St as [r [<- Hr]]. apply in_app_or in Hr as [Hr|Hr].
  - unfold propagation_steps in Hr. apply in_flat_map in Hr as [[i t] [Hi Hs]]. cbn [fst snd] in Hs.
    destruct (step_task L s1 i t) as [r'|] eqn:S; [|destruct Hs].
    destruct Hs as [<-|[]]. apply indexed_nth in Hi.
    destruct (program t) eqn:P.
    + exact (Rt s1 s2 i t r' La R1 R2 M A FF Hi (ex_intro _ _ P) S).
    + exact (Ak s1 s2 i t r' La R1 R2 M A FF Hi (ex_intro _ _ (ex_intro _ _ P)) S).
    + exact (Rq s1 s2 i t r' La R1 R2 M A FF Hi (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ P))) S).
    + exact (AL s1 s2 i t r' La R1 R2 M A FF Hi (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ P))) S).
    + exact (FV s1 s2 i t r' La R1 R2 M A FF Hi (ex_intro _ _ (ex_intro _ _ P)) S).
    + exact (HO s1 s2 i t r' La R1 R2 M A FF Hi (ex_intro _ _ (ex_intro _ _ P)) S).
    + exact (Bd s1 s2 i t r' La R1 R2 M A FF Hi (ex_intro _ _ (ex_intro _ _ P)) S).
    + exact (MH s1 s2 i t r' La R1 R2 M A FF Hi (ex_intro _ _ (ex_intro _ _ P)) S).
    + exact (MD s1 s2 i t r' La R1 R2 M A FF Hi (ex_intro _ _ (ex_intro _ _ P)) S).
    + exact (Tl s1 s2 i t r' La R1 R2 M A FF Hi (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ P))) S).
    + exact (TF s1 s2 i t r' La R1 R2 M A FF Hi (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ P))) S).
    + exact (Dc s1 s2 i t r' La R1 R2 M A FF Hi (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ P))) S).
    + exact (Ps s1 s2 i t r' La R1 R2 M A FF Hi (ex_intro _ _ (ex_intro _ _ P)) S).
    + exact (At s1 s2 i t r' La R1 R2 M A FF Hi (ex_intro _ _ (ex_intro _ _ P)) S).
    + rewrite (barrier_reads_wait_for_a_barrier L s1 i t (or_introl (ex_intro _ _ (ex_intro _ _ P)))) in S. discriminate.
    + rewrite (barrier_reads_wait_for_a_barrier L s1 i t (or_intror (ex_intro _ _ (ex_intro _ _ P)))) in S. discriminate.
  - unfold decision_steps in Hr. apply in_flat_map in Hr as [h [_ Hs]].
    destruct (group_decision L s1 (gid h)) as [r'|] eqn:D; [|destruct Hs].
    destruct Hs as [<-|[]].
    destruct (own_step L s1 (gid h)) eqn:O.
    + apply (Own s1 s2 (gid h) r' La R1 R2 M A FF D). now rewrite O.
    + apply (Bar s1 s2 (gid h) r' La R1 R2 M A FF D). now rewrite O.
Qed.

(* ------------------------------------------------------------ the fault *)

(* Two alike states a run reaches hold the same fault, or none. Not proved:
   it rests on the search's check of pairs of reached states (`PAIRS=1 sh
   search/holes.sh`, the tally `alike states fault alike`). A proof needs
   what `fault_now` reads to be what `alike` compares, and three of its
   reads are not:
   - `FedBack` reads what every group froze, a failed group and the groups
     inside it too, which `group_alike_top` does not compare, through
     `frozen_now` of their views, which `views_alike` does not compare;
   - `TwoHeads` reads every task at a `HeadOf`, an equation's run partway
     among them, which `holds_task_here` holds by the two classes it
     joins and not by where its run stands;
   - `frozen_now` settles a value with a fuel of every equation every
     layer holds (`value_settled`), which alike states need not share; a
     proof needs the settled value the same at every fuel past the
     depth of a view with no cycle.
   Beside those, the least of a list by a strict total order is the least
   of any permutation of it, and `heads_of` counts heads as a set. *)
Definition alike_faults_alike : Prop :=
  forall s1 s2, laws L -> reached L s1 -> reached L s2 -> mode_of s1 = Running -> alike L s1 s2 ->
    fault_now L s1 = fault_now L s2.

(* Of two alike states, the second is free of faults where the first is:
   what the cases of the tell track take as `fault_free s2`. *)
Lemma fault_free_alike : alike_faults_alike ->
  forall s1 s2, laws L -> reached L s1 -> reached L s2 -> mode_of s1 = Running -> alike L s1 s2 ->
    fault_free L s1 -> fault_free L s2.
Proof.
  intros F s1 s2 La R1 R2 M A [D N]. split.
  - destruct A as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fd & _). now rewrite <- Fd.
  - now rewrite <- (F s1 s2 La R1 R2 M A).
Qed.

(* What a view holds, it holds of any state with the same groups. *)
Lemma kept_in_groups a b g w x src : groups a = groups b -> kept_in a g w x src -> kept_in b g w x src.
Proof.
  intros G (from & y & H1 & H2 & H3). exists from, y. split; [|split; [|exact H3]].
  - unfold find_group in *. now rewrite <- G.
  - destruct x as [x|], y as [z|]; try exact H2. now rewrite <- (same_subject_groups a b g x z G).
Qed.

Lemma subject_sources_groups a b g v : groups a = groups b ->
  subject_sources L a g (OfValue v) = subject_sources L b g (OfValue v).
Proof. intros G. unfold subject_sources. now rewrite (class_of_groups a b g v G), (store_at_groups a b g G). Qed.

Lemma views_alike_groups a1 a2 b1 b2 g : groups a1 = groups b1 -> groups a2 = groups b2 ->
  views_alike L a1 a2 g -> views_alike L b1 b2 g.
Proof.
  intros G1 G2 (C & S & K & D & Mk). split; [|split; [|split; [|split]]].
  - intros v w. rewrite <- (class_of_groups a1 b1 g v G1), <- (class_of_groups a2 b2 g v G2). apply C.
  - intros v src. rewrite <- (subject_sources_groups a1 b1 g v G1), <- (subject_sources_groups a2 b2 g v G2). apply S.
  - intros w x src. split; intros H.
    + apply (kept_in_groups a2 b2 g w x src G2). apply K. exact (kept_in_groups b1 a1 g w x src (eq_sym G1) H).
    + apply (kept_in_groups a1 b1 g w x src G1). apply K. exact (kept_in_groups b2 a2 g w x src (eq_sym G2) H).
  - intros x. rewrite <- (decision_of_groups L a1 b1 g x G1), <- (decision_of_groups L a2 b2 g x G2). apply D.
  - intros x. rewrite <- (made_around_groups a1 b1 g x G1), <- (made_around_groups a2 b2 g x G2). apply Mk.
Qed.

Lemma failed_above_groups a b g : groups a = groups b -> failed_above a g = failed_above b g.
Proof.
  intros G. unfold failed_above. rewrite (failed_at_of_groups a b _ G).
  unfold up_of, find_group. now rewrite G.
Qed.

(* Two alike states, each at the same fault, are alike. *)
Lemma with_fault_alike s1 s2 f : alike L s1 s2 -> alike L (with_fault s1 f) (with_fault s2 f).
Proof.
  intros (_ & _ & Gs & V & _ & _ & _ & Vd & C1 & C2 & _ & Md).
  assert (G1 : groups (with_fault s1 f) = groups s1) by reflexivity.
  assert (G2 : groups (with_fault s2 f) = groups s2) by reflexivity.
  split; [intros t []|]. split; [intros t []|]. split.
  { rewrite (filter_ext _ _ (fun h => f_equal negb (failed_above_groups _ _ (gid h) G1))).
    rewrite (filter_ext _ _ (fun h => f_equal negb (failed_above_groups _ _ (gid h) G2))). exact Gs. }
  split.
  { intros h Hh Hf. rewrite (failed_at_of_groups _ _ _ G1) in Hf.
    exact (views_alike_groups s1 s2 _ _ (gid h) (eq_sym G1) (eq_sym G2) (V h Hh Hf)). }
  split; [split; intros e []|]. split; [split; intros e []|].
  split; [exists []; split; [apply Permutation_refl|constructor]|].
  split; [exact Vd|]. split; [exact C1|]. split; [exact C2|]. split; [reflexivity|exact Md].
Qed.

(* The fault's case, from the premise that alike states fault alike. *)
Theorem alike_steps_alike_fault_holds : alike_faults_alike -> alike_steps_alike_fault.
Proof.
  intros F s1 s2 f La R1 R2 M A D N. exists (with_fault s2 f). split.
  - apply rt_step. unfold step, steps.
    assert (D2 : faulted s2 = None).
    { destruct A as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fd & _). now rewrite <- Fd. }
    rewrite D2, <- (F s1 s2 La R1 R2 M A), N. now left.
  - exact (with_fault_alike s1 s2 f A).
Qed.
End Assembly.

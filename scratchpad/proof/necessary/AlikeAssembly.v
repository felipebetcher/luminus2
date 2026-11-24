(* `alike_steps_alike` (EngineStatements.v) assembled from its cases: a
   step of a task, by its verb (`alike_steps_alike_by`, AlikeSteps.v); a
   group's own step; the barrier's step; and the fault. `SettledValue` and
   `WholeValue` take no step of a task (`barrier_reads_wait_for_a_barrier`).

   The statement assembled takes the other state reached too
   (`alike_steps_alike_given`): `Ask`'s case is false without it
   (fixpoint/findings/alike_steps_alike_ask-waits.md). Each case is taken
   in that form, which every case stated without it gives
   (`given_of_by`).

   The cases of a group's own step, the barrier's step and the fault are
   stated here and not proved. Each rests on the search's check of pairs
   of reached states (`PAIRS=1 sh search/holes.sh`, the tallies
   `alike_steps_alike (pairs of states reached) a group's own step` and
   `... the barrier's step`). A group's own step breaks there on E2
   (fixpoint/findings/alike_steps_alike-kept-marks.md): an attempt keeps
   in one state, and in the other it must first run an equation of its
   own, which writes what the first state lacks. A proof of any of the
   three needs what every case of a task needs besides its own share
   (AlikeTaskSteps.v): that alike states are free of faults alike, that
   the end of a step keeps them alike, and that a read through the layers
   of a chain answers alike; and, for a group's own step, that whether a
   group is settled reads only what `alike` compares. *)
From Stdlib Require Import List.
From Proof Require Import Engine EngineStatements EngineLayer1 necessary.AlikeSteps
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
End Assembly.

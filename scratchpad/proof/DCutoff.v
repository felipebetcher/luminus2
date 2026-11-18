(* Early cutoff over the design.

   `simulate_found` is `simulate` (DSimulate.v) where a question a rule
   answers is not run again: it is found again. Where every question the
   program asks, asked again on a related state, gives what it gave and
   leaves related states, the program gives what it gave. Nothing is
   asked of what the inner questions' rules read.

   `cutoff_is_sound` (DReuse.v): the record with cutoff, over the design. A program
   whose own steps read only items of its record, run on a state that
   agrees with the record, gives the same outcome where each question it
   asked, found again, gives what it gave: its answer, what it told and
   the cells it made, which is what agreeing states after it say. Beside
   `reuse_is_sound` (DReuse.v), which asks the inner rules' reads to be
   in the record (the record that absorbs), this asks only that each
   inner answer be found again. That no record does with less is
   `cutoff_is_forced` (Cutoff.v). *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore DSimulate.
Import ListNotations.

Section Found.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable rule : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.
Variable allowed : step -> Prop.

Local Abbreviation run := (run improve final rule declare).
Local Abbreviation asked := (asked improve final rule declare).
Local Abbreviation rounds := (rounds improve final rule declare).
Local Abbreviation checked := (checked improve final rule declare).
Local Abbreviation wake := (wake improve final rule declare).

Variable R : state -> state -> Prop.
(* What the checks kept may differ in. *)
Variable RP : pending -> pending -> Prop.
Hypothesis R_reading : forall s t q o s1,
  R s t -> allowed (SAsk q) -> reading improve final s q = Some (o, s1) -> exists t1, reading improve final t q = Some (o, t1) /\ R s1 t1.
Hypothesis R_may_tell : forall s t f v, R s t -> allowed (STell f v) -> may_tell s f = may_tell t f.
Hypothesis R_tell : forall s t f v,
  R s t -> allowed (STell f v) ->
  match tell_fact improve s (fact_code f) v, tell_fact improve t (fact_code f) v with
  | Some s1, Some t1 => R s1 t1 | None, None => True | _, _ => False end.
Hypothesis R_enter : forall s t p,
  R s t -> allowed (SPut p) ->
  match enter p s, enter p t with Some s1, Some t1 => R s1 t1 | None, None => True | _, _ => False end.
Hypothesis R_restore : forall s t s1 t1, R s t -> R s1 t1 -> R (restore s s1) (restore t t1).
Hypothesis R_back : forall s t s1 t1, R s t -> R s1 t1 -> R (back s s1) (back t t1).
Hypothesis R_undo : forall s t s1 t1, R s t -> R s1 t1 -> R (with_place s (place s1)) (with_place t (place t1)).
Hypothesis R_view : forall s t q us, R s t -> allowed (SAsk (Ruled q us)) -> view_of (scope s) us = view_of (scope t) us.
Hypothesis R_open : forall s t q us v, R s t -> allowed (SAsk (Ruled q us)) -> view_of (scope s) us = Some v ->
  find (open s) (key_of q v) = find (open t) (key_of q v).
Hypothesis R_closed : forall s t s1 t1, R s t -> R s1 t1 -> R (closed s s1) (closed t t1).
Hypothesis R_rule : forall s t q, R s t -> rule (sealed_facts final s) q = rule (sealed_facts final t) q.
Hypothesis R_keep : forall s t q us a f,
  R s t -> allowed (SCheck q us) ->
  R (keep (with_place s (advance (place s))) (Pending q a f (scope s) (forces s) (open s) us (place s)))
    (keep (with_place t (advance (place t))) (Pending q a f (scope t) (forces t) (open t) us (place t))).
Hypothesis R_kept_inside : forall s t s1 t1 k, R s t -> R s1 t1 ->
  match kept_inside k (open s) (waiting s1), kept_inside k (open t) (waiting t1) with
  | None, None => True | Some c, Some c' => RP c c' | _, _ => False
  end.
Hypothesis R_woken : forall s t f, R s t -> Forall2 RP (woken s f) (woken t f).
Hypothesis R_waiting : forall s t, R s t -> Forall2 RP (waiting s) (waiting t).
Hypothesis R_rescope : forall s t c c', R s t -> RP c c' ->
  R (rescope s c) (rescope t c') /\ of_question c' = of_question c /\ told_answer c' = told_answer c /\
  of_uses c' = of_uses c /\ allowed (SCheck (of_question c) (of_uses c)).
Hypothesis R_set_aside : forall s t, R s t -> R (set_aside s) (set_aside t).
Hypothesis R_rejoined : forall s t s1 t1, R s t -> R s1 t1 -> R (rejoined s s1) (rejoined t t1).
Hypothesis RP_on : forall c c', RP c c' -> on c' = on c.
(* A check asks its question. *)
Hypothesis check_asks : forall q us, allowed (SCheck q us) -> allowed (SAsk (Ruled q us)).

(* A question a rule answers, asked again on a related state, gives what
   it gave and leaves a related state. *)
Hypothesis found_again : forall s t q us o s1,
  R s t -> allowed (SAsk (Ruled q us)) -> asked s (Ruled q us) o s1 -> exists t1, asked t (Ruled q us) o t1 /\ R s1 t1.

Theorem simulate_found :
  forall s p o s1, run s p o s1 -> only allowed p ->
  forall t, R s t -> exists t1, run t p o t1 /\ R s1 t1.
Proof.
  apply (run_ind5 improve final rule declare
    (fun s p o s1 _ => only allowed p -> forall t, R s t -> exists t1, run t p o t1 /\ R s1 t1)
    (fun s q o s1 _ => allowed (SAsk q) -> forall t, R s t -> exists t1, asked t q o t1 /\ R s1 t1)
    (fun s q a o s1 _ => True)
    (fun s q us a o s1 _ => allowed (SCheck q us) -> forall t, R s t -> exists t1, checked t q us a o t1 /\ R s1 t1)
    (fun s cs o s1 _ => forall t cs', R s t -> Forall2 RP cs cs' -> exists t1, wake t cs' o t1 /\ R s1 t1)).
  - intros s r _ t A. exists t. split; [constructor | auto].
  - intros s q k r s1 o s2 _ IH1 _ IH2 O t A. inversion O; subst.
    destruct (IH1 ltac:(auto) t A) as [t1 [Run1 Rel1]]. destruct (IH2 ltac:(auto) t1 Rel1) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply run_ask; eauto | auto].
  - intros s q k t0 s1 _ IH O t A. inversion O; subst.
    destruct (IH ltac:(auto) t A) as [t1 [Run1 Rel1]]. exists t1. split; [eapply run_ask_stops; eauto | auto].
  - intros s f v k s1 s2 o s3 M e _ IH1 _ IH2 O t A. inversion O; subst.
    pose proof (R_may_tell s t f v A ltac:(auto)) as Mt. rewrite M in Mt.
    pose proof (R_tell s t f v A ltac:(auto)) as T. rewrite e in T.
    destruct (tell_fact improve t (fact_code f) v) as [t1|] eqn:et; [|contradiction].
    destruct (IH1 t1 _ T (R_woken _ _ (fact_code f) T)) as [t2 [Run2 Rel2]]. destruct (IH2 ltac:(auto) t2 Rel2) as [t3 [Run3 Rel3]].
    exists t3. split; [eapply run_tell; eauto | auto].
  - intros s f v k s1 d s2 M e _ IH1 O t A. inversion O; subst.
    pose proof (R_may_tell s t f v A ltac:(auto)) as Mt. rewrite M in Mt.
    pose proof (R_tell s t f v A ltac:(auto)) as T. rewrite e in T.
    destruct (tell_fact improve t (fact_code f) v) as [t1|] eqn:et; [|contradiction].
    destruct (IH1 t1 _ T (R_woken _ _ (fact_code f) T)) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply run_tell_wakes_refused; eauto | auto].
  - intros s f v k M e O t A. inversion O; subst.
    pose proof (R_may_tell s t f v A ltac:(auto)) as Mt. rewrite M in Mt.
    pose proof (R_tell s t f v A ltac:(auto)) as T. rewrite e in T.
    destruct (tell_fact improve t (fact_code f) v) as [t1|] eqn:et; [contradiction|].
    exists t. split; [eapply run_tell_refused; eauto | auto].
  - intros s f v k M O t A. inversion O; subst.
    pose proof (R_may_tell s t f v A ltac:(auto)) as Mt. rewrite M in Mt.
    exists t. split; [eapply run_tell_not_its_block; eauto | auto].
  - intros s q us a k s1 o s2 _ IH1 _ IH2 O t A. inversion O; subst.
    destruct (IH1 ltac:(auto) t A) as [t1 [Run1 Rel1]]. destruct (IH2 ltac:(auto) t1 Rel1) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply run_check; eauto | auto].
  - intros s q us a k d s1 _ IH1 O t A. inversion O; subst.
    destruct (IH1 ltac:(auto) t A) as [t1 [Run1 Rel1]].
    exists t1. split; [eapply run_check_refused; eauto | auto].
  - intros s q us a k t0 s1 _ IH O t A. inversion O; subst.
    destruct (IH ltac:(auto) t A) as [t1 [Run1 Rel1]]. exists t1. split; [eapply run_check_stops; eauto | auto].
  - intros s p body k s0 r s1 o s2 e _ IH1 _ IH2 O t A. inversion O; subst.
    pose proof (R_enter s t p A ltac:(auto)) as T. rewrite e in T.
    destruct (enter p t) as [t0|] eqn:et; [|contradiction].
    destruct (IH1 ltac:(auto) t0 T) as [t1 [Run1 Rel1]].
    destruct (IH2 ltac:(auto) _ (R_restore _ _ _ _ A Rel1)) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply run_put; eauto | auto].
  - intros s p body k s0 t0 s1 e _ IH O t A. inversion O; subst.
    pose proof (R_enter s t p A ltac:(auto)) as T. rewrite e in T.
    destruct (enter p t) as [t2|] eqn:et; [|contradiction].
    destruct (IH ltac:(auto) t2 T) as [t1 [Run1 Rel1]].
    exists (restore t t1). split; [eapply run_put_stops; eauto | apply R_restore; auto].
  - intros s p body k o s2 e _ IH O t A. inversion O; subst.
    pose proof (R_enter s t p A ltac:(auto)) as T. rewrite e in T.
    destruct (enter p t) as [t0|] eqn:et; [contradiction|].
    destruct (IH ltac:(auto) t A) as [t2 [Run2 Rel2]]. exists t2. split; [eapply run_put_refused; eauto | auto].
  - intros s body k v s1 s2 o s3 _ IH1 W _ IH2 _ IH3 O t A. inversion O; subst.
    destruct (IH1 ltac:(auto) _ (R_set_aside _ _ A)) as [t1 [Run1 Rel1]].
    pose proof (R_waiting _ _ Rel1) as Wt. rewrite W in Wt. inversion Wt as [Wt1|]; clear Wt.
    destruct (IH2 _ _ (R_rejoined _ _ _ _ A Rel1) (R_waiting _ _ A)) as [t2 [Run2 Rel2]].
    destruct (IH3 ltac:(auto) t2 Rel2) as [t3 [Run3 Rel3]].
    exists t3. split; [eapply run_attempt_ok; eauto | auto].
  - intros s body k v s1 d s2 Hb IH1 W _ IH2 O t A. inversion O; subst.
    destruct (IH1 ltac:(auto) _ (R_set_aside _ _ A)) as [t1 [Run1 Rel1]].
    pose proof (R_waiting _ _ Rel1) as Wt. rewrite W in Wt. inversion Wt as [Wt1|]; clear Wt.
    destruct (IH2 _ _ (R_rejoined _ _ _ _ A Rel1) (R_waiting _ _ A)) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply run_attempt_wakes_conflict; eauto | auto].
  - intros s body k r s1 c cs Hb IH1 W O t A. inversion O; subst.
    destruct (IH1 ltac:(auto) _ (R_set_aside _ _ A)) as [t1 [Run1 Rel1]].
    pose proof (R_waiting _ _ Rel1) as Wt. rewrite W in Wt.
    destruct (waiting t1) as [|c' cs'] eqn:Wt1; inversion Wt as [|? ? ? ? Pc]; subst.
    exists (undo t (rejoined t t1)). rewrite <- (RP_on _ _ Pc). split; [eapply run_attempt_unsettled; eauto |].
    rewrite (undo_set_aside improve final rule declare _ _ _ _ Hb), (undo_set_aside improve final rule declare _ _ _ _ Run1). apply R_undo; auto.
  - intros s body k d s1 o s2 Hb IH1 W _ IH2 O t A. inversion O; subst.
    destruct (IH1 ltac:(auto) _ (R_set_aside _ _ A)) as [t1 [Run1 Rel1]].
    pose proof (R_waiting _ _ Rel1) as Wt. rewrite W in Wt. inversion Wt as [Wt1|]; clear Wt.
    pose proof (R_undo _ _ _ _ A Rel1) as U.
    rewrite <- (undo_set_aside improve final rule declare _ _ _ _ Hb), <- (undo_set_aside improve final rule declare _ _ _ _ Run1) in U.
    destruct (IH2 ltac:(auto) _ U) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply run_attempt_refused; eauto | auto].
  - intros s body k d s1 o s2 Hb IH1 _ IH2 O t A. inversion O; subst.
    destruct (IH1 ltac:(auto) _ (R_set_aside _ _ A)) as [t1 [Run1 Rel1]].
    pose proof (R_undo _ _ _ _ A Rel1) as U.
    rewrite <- (undo_set_aside improve final rule declare _ _ _ _ Hb), <- (undo_set_aside improve final rule declare _ _ _ _ Run1) in U.
    destruct (IH2 ltac:(auto) _ U) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply run_attempt_conflict; eauto | auto].
  - intros s body k t0 s1 Hb IH Nc O t A. inversion O; subst.
    destruct (IH ltac:(auto) _ (R_set_aside _ _ A)) as [t1 [Run1 Rel1]].
    exists (undo t (rejoined t t1)). split; [eapply run_attempt_stops; eauto |].
    rewrite (undo_set_aside improve final rule declare _ _ _ _ Hb), (undo_set_aside improve final rule declare _ _ _ _ Run1). apply R_undo; auto.
  - intros s q o s1 e P t A. destruct (R_reading s t q o s1 A P e) as [t1 [e1 Rel1]].
    exists t1. split; [apply asked_here; auto | auto].
  - intros s q us v r s1 Vs n Hr _ Ks P t A.
    exact (found_again s t q us _ _ A P (asked_ruled improve final rule declare s q us v r s1 Vs n Hr Ks)).
  - intros s q us v d s1 c Vs n Hr _ Kc P t A.
    exact (found_again s t q us _ _ A P (asked_ruled_unsettled improve final rule declare s q us v d s1 c Vs n Hr Kc)).
  - intros s q us v t0 s1 Vs n Hr _ P t A.
    exact (found_again s t q us _ _ A P (asked_ruled_stops improve final rule declare s q us v t0 s1 Vs n Hr)).
  - intros s q us v a Vs e P t A. pose proof (R_view s t q us A P) as Vt. rewrite Vs in Vt. symmetry in Vt.
    exists (with_place t (advance (place t))).
    split; [eapply asked_cycle; eauto; rewrite <- (R_open s t q us v A P Vs); auto | exact (R_undo _ _ _ _ A (R_closed _ _ _ _ A A))].
  - intros s q us v Vs e P t A. pose proof (R_view s t q us A P) as Vt. rewrite Vs in Vt. symmetry in Vt.
    exists (with_place t (advance (place t))).
    split; [eapply asked_cycle_refused; eauto; rewrite <- (R_open s t q us v A P Vs); auto | exact (R_undo _ _ _ _ A (R_closed _ _ _ _ A A))].
  - intros s q us Vs P t A. pose proof (R_view s t q us A P) as Vt. rewrite Vs in Vt. symmetry in Vt.
    exists (with_place t (advance (place t))). split; [apply asked_no_view; auto | exact (R_undo _ _ _ _ A (R_closed _ _ _ _ A A))].
  - intros; exact Logic.I.
  - intros; exact Logic.I.
  - intros; exact Logic.I.
  - intros; exact Logic.I.
  - intros s q us a b s1 _ IH P t A. destruct (IH (check_asks _ _ P) t A) as [t1 [Run1 Rel1]].
    exists t1. split; [apply checked_now; auto | auto].
  - intros s q us a d s1 _ IH P t A. destruct (IH (check_asks _ _ P) t A) as [t1 [Run1 Rel1]].
    exists t1. split; [apply checked_refused; auto | auto].
  - intros s q us a f s1 _ IH P t A. destruct (IH (check_asks _ _ P) t A) as [t1 [Run1 Rel1]].
    exists (keep (with_place t (advance (place t))) (Pending q a f (scope t) (forces t) (open t) us (place t))).
    split; [eapply checked_kept; eauto | apply R_keep; auto].
  - intros s q us a d s1 _ IH P t A. destruct (IH (check_asks _ _ P) t A) as [t1 [Run1 Rel1]].
    exists t1. split; [eapply checked_conflict; eauto | auto].
  - intros s q us a s1 _ IH P t A. destruct (IH (check_asks _ _ P) t A) as [t1 [Run1 Rel1]].
    exists t1. split; [eapply checked_bounded; eauto | auto].
  - intros s t cs' A L. inversion L; subst. exists t. split; [apply wake_none | auto].
  - intros s c cs s1 o s2 _ IH1 _ IH2 t cs' A L. inversion L as [|? c' ? cs'' P Ls]; subst.
    destruct (R_rescope _ _ _ _ A P) as [A' [Q [T' [U Al]]]].
    destruct (IH1 Al _ A') as [t1 [Run1 Rel1]].
    destruct (IH2 _ _ (R_back _ _ _ _ A Rel1) Ls) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply wake_some; [rewrite Q, T', U; eauto | eauto] | auto].
  - intros s c cs d s1 o s2 _ IH1 _ IH2 t cs' A L. inversion L as [|? c' ? cs'' P Ls]; subst.
    destruct (R_rescope _ _ _ _ A P) as [A' [Q [T' [U Al]]]].
    destruct (IH1 Al _ A') as [t1 [Run1 Rel1]].
    destruct (IH2 _ _ (R_back _ _ _ _ A Rel1) Ls) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply wake_refused; [rewrite Q, T', U; eauto | eauto] | auto].
Qed.

End Found.

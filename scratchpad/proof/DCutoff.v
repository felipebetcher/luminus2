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
Hypothesis R_tell : forall s t f v,
  R s t -> allowed (STell f) ->
  match tell_fact improve s f v, tell_fact improve t f v with
  | Some s1, Some t1 => R s1 t1 | None, None => True | _, _ => False end.
Hypothesis R_enter : forall s t p,
  R s t -> allowed (SPut p) ->
  match enter p s, enter p t with Some s1, Some t1 => R s1 t1 | None, None => True | _, _ => False end.
Hypothesis R_restore : forall s t s1 t1, R s t -> R s1 t1 -> R (restore s s1) (restore t t1).
Hypothesis R_undo : forall s t s1 t1, R s t -> R s1 t1 -> R (with_cells s (cells s1)) (with_cells t (cells t1)).
Hypothesis R_open : forall s t q, R s t -> allowed (SAsk (Ruled q)) -> find (open s) q = find (open t) q.
Hypothesis R_keep : forall s t q a f,
  R s t -> allowed (SCheck q) ->
  R (keep s (Pending q a f (scope s) (forces s) (open s))) (keep t (Pending q a f (scope t) (forces t) (open t))).
Hypothesis R_woken : forall s t f, R s t -> Forall2 RP (woken s f) (woken t f).
Hypothesis R_waiting : forall s t, R s t -> Forall2 RP (waiting s) (waiting t).
Hypothesis R_rescope : forall s t c c', R s t -> RP c c' ->
  R (rescope s c) (rescope t c') /\ of_question c' = of_question c /\ told_answer c' = told_answer c /\
  allowed (SCheck (of_question c)).
Hypothesis R_set_aside : forall s t, R s t -> R (set_aside s) (set_aside t).
Hypothesis R_rejoined : forall s t s1 t1, R s t -> R s1 t1 -> R (rejoined s s1) (rejoined t t1).
Hypothesis RP_on : forall c c', RP c c' -> on c' = on c.
(* A check asks its question. *)
Hypothesis check_asks : forall q, allowed (SCheck q) -> allowed (SAsk (Ruled q)).
(* A question a rule answers, asked again on a related state, gives what
   it gave and leaves a related state. *)
Hypothesis found_again : forall s t q o s1,
  R s t -> allowed (SAsk (Ruled q)) -> asked s (Ruled q) o s1 -> exists t1, asked t (Ruled q) o t1 /\ R s1 t1.

Theorem simulate_found :
  forall s p o s1, run s p o s1 -> only allowed p ->
  forall t, R s t -> exists t1, run t p o t1 /\ R s1 t1.
Proof.
  apply (run_ind5 improve final rule declare
    (fun s p o s1 _ => only allowed p -> forall t, R s t -> exists t1, run t p o t1 /\ R s1 t1)
    (fun s q o s1 _ => allowed (SAsk q) -> forall t, R s t -> exists t1, asked t q o t1 /\ R s1 t1)
    (fun s q a o s1 _ => True)
    (fun s q a o s1 _ => allowed (SCheck q) -> forall t, R s t -> exists t1, checked t q a o t1 /\ R s1 t1)
    (fun s cs o s1 _ => forall t cs', R s t -> Forall2 RP cs cs' -> exists t1, wake t cs' o t1 /\ R s1 t1)).
  - intros s r _ t A. exists t. split; [constructor | auto].
  - intros s q k r s1 o s2 _ IH1 _ IH2 O t A. inversion O; subst.
    destruct (IH1 ltac:(auto) t A) as [t1 [Run1 Rel1]]. destruct (IH2 ltac:(auto) t1 Rel1) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply run_ask; eauto | auto].
  - intros s q k t0 s1 _ IH O t A. inversion O; subst.
    destruct (IH ltac:(auto) t A) as [t1 [Run1 Rel1]]. exists t1. split; [eapply run_ask_stops; eauto | auto].
  - intros s f v k s1 s2 o s3 e _ IH1 _ IH2 O t A. inversion O; subst.
    pose proof (R_tell s t f v A ltac:(auto)) as T. rewrite e in T.
    destruct (tell_fact improve t f v) as [t1|] eqn:et; [|contradiction].
    destruct (IH1 t1 _ T (R_woken _ _ f T)) as [t2 [Run2 Rel2]]. destruct (IH2 ltac:(auto) t2 Rel2) as [t3 [Run3 Rel3]].
    exists t3. split; [eapply run_tell; eauto | auto].
  - intros s f v k s1 r s2 o s3 e _ IH1 Rf _ IH2 O t A. inversion O; subst.
    pose proof (R_tell s t f v A ltac:(auto)) as T. rewrite e in T.
    destruct (tell_fact improve t f v) as [t1|] eqn:et; [|contradiction].
    destruct (IH1 t1 _ T (R_woken _ _ f T)) as [t2 [Run2 Rel2]]. destruct (IH2 ltac:(auto) t2 Rel2) as [t3 [Run3 Rel3]].
    exists t3. split; [eapply run_tell_wakes_refused; eauto | auto].
  - intros s f v k o s2 e _ IH O t A. inversion O; subst.
    pose proof (R_tell s t f v A ltac:(auto)) as T. rewrite e in T.
    destruct (tell_fact improve t f v) as [t1|] eqn:et; [contradiction|].
    destruct (IH ltac:(auto) t A) as [t2 [Run2 Rel2]]. exists t2. split; [eapply run_tell_refused; eauto | auto].
  - intros s q a k s1 o s2 _ IH1 _ IH2 O t A. inversion O; subst.
    destruct (IH1 ltac:(auto) t A) as [t1 [Run1 Rel1]]. destruct (IH2 ltac:(auto) t1 Rel1) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply run_check; eauto | auto].
  - intros s q a k r s1 o s2 _ IH1 Rf _ IH2 O t A. inversion O; subst.
    destruct (IH1 ltac:(auto) t A) as [t1 [Run1 Rel1]]. destruct (IH2 ltac:(auto) t1 Rel1) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply run_check_refused; eauto | auto].
  - intros s q a k t0 s1 _ IH O t A. inversion O; subst.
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
  - intros s body k v s1 d s2 o s3 _ IH1 W _ IH2 _ IH3 O t A. inversion O; subst.
    destruct (IH1 ltac:(auto) _ (R_set_aside _ _ A)) as [t1 [Run1 Rel1]].
    pose proof (R_waiting _ _ Rel1) as Wt. rewrite W in Wt. inversion Wt as [Wt1|]; clear Wt.
    destruct (IH2 _ _ (R_rejoined _ _ _ _ A Rel1) (R_waiting _ _ A)) as [t2 [Run2 Rel2]].
    destruct (IH3 ltac:(auto) t2 Rel2) as [t3 [Run3 Rel3]].
    exists t3. split; [eapply run_attempt_kept_refused; eauto | auto].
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
  - intros s body k t0 s1 Hb IH O t A. inversion O; subst.
    destruct (IH ltac:(auto) _ (R_set_aside _ _ A)) as [t1 [Run1 Rel1]].
    exists (undo t (rejoined t t1)). split; [eapply run_attempt_stops; eauto |].
    rewrite (undo_set_aside improve final rule declare _ _ _ _ Hb), (undo_set_aside improve final rule declare _ _ _ _ Run1). apply R_undo; auto.
  - intros s q o s1 e P t A. destruct (R_reading s t q o s1 A P e) as [t1 [e1 Rel1]].
    exists t1. split; [apply asked_here; auto | auto].
  - intros s q r s1 n Hr _ Ks P t A.
    exact (found_again s t q _ _ A P (asked_ruled improve final rule declare s q r s1 n Hr Ks)).
  - intros s q d s1 c n Hr _ Kc P t A.
    exact (found_again s t q _ _ A P (asked_ruled_unsettled improve final rule declare s q d s1 c n Hr Kc)).
  - intros s q t0 s1 n Hr _ P t A.
    exact (found_again s t q _ _ A P (asked_ruled_stops improve final rule declare s q t0 s1 n Hr)).
  - intros s q a e P t A. exists t. split; [apply asked_cycle; rewrite <- (R_open s t q A P); auto | auto].
  - intros s q e P t A. exists t. split; [apply asked_cycle_refused; rewrite <- (R_open s t q A P); auto | auto].
  - intros; exact Logic.I.
  - intros; exact Logic.I.
  - intros; exact Logic.I.
  - intros; exact Logic.I.
  - intros s q a b s1 _ IH P t A. destruct (IH (check_asks _ P) t A) as [t1 [Run1 Rel1]].
    exists t1. split; [apply checked_now; auto | auto].
  - intros s q a d s1 _ IH P t A. destruct (IH (check_asks _ P) t A) as [t1 [Run1 Rel1]].
    exists t1. split; [apply checked_refused; auto | auto].
  - intros s q a f s1 _ IH P t A. destruct (IH (check_asks _ P) t A) as [t1 [Run1 Rel1]].
    exists (keep t (Pending q a f (scope t) (forces t) (open t))). split; [eapply checked_kept; eauto | apply R_keep; auto].
  - intros s q a s1 _ IH P t A. destruct (IH (check_asks _ P) t A) as [t1 [Run1 Rel1]].
    exists t1. split; [eapply checked_bounded; eauto | auto].
  - intros s t cs' A L. inversion L; subst. exists t. split; [apply wake_none | auto].
  - intros s c cs s1 o s2 _ IH1 _ IH2 t cs' A L. inversion L as [|? c' ? cs'' P Ls]; subst.
    destruct (R_rescope _ _ _ _ A P) as [A' [Q [T' Al]]].
    destruct (IH1 Al _ A') as [t1 [Run1 Rel1]].
    destruct (IH2 _ _ (R_restore _ _ _ _ A Rel1) Ls) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply wake_some; [rewrite Q, T'; eauto | eauto] | auto].
  - intros s c cs d s1 o s2 _ IH1 _ IH2 t cs' A L. inversion L as [|? c' ? cs'' P Ls]; subst.
    destruct (R_rescope _ _ _ _ A P) as [A' [Q [T' Al]]].
    destruct (IH1 Al _ A') as [t1 [Run1 Rel1]].
    destruct (IH2 _ _ (R_restore _ _ _ _ A Rel1) Ls) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply wake_refused; [rewrite Q, T'; eauto | eauto] | auto].
Qed.

End Found.

(* Simulation over the design: two states related by a relation every
   allowed step keeps behave alike under every program that makes only
   allowed steps. The coverage of the readings and each reading being
   needed are instances (DCoverage.v, DExact.v). *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore.
Import ListNotations.

Inductive step := SAsk (q : question) | STell (f : nat) | SCheck (q : nat) | SPut (p : put) | SAttempt.

Inductive only (allowed : step -> Prop) : prog -> Prop :=
  | only_ret r : only allowed (Ret r)
  | only_ask q k : allowed (SAsk q) -> (forall r, only allowed (k r)) -> only allowed (Ask q k)
  | only_tell f v k : allowed (STell f) -> (forall r, only allowed (k r)) -> only allowed (Tell f v k)
  | only_check q a k : allowed (SCheck q) -> (forall r, only allowed (k r)) -> only allowed (Check q a k)
  | only_put p b k : allowed (SPut p) -> only allowed b -> (forall r, only allowed (k r)) -> only allowed (Put p b k)
  | only_attempt b k : allowed SAttempt -> only allowed b -> (forall r, only allowed (k r)) -> only allowed (Attempt b k).


Section Simulation.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable rule : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.
Variable allowed : step -> Prop.
Hypothesis rules_only : forall g q, only allowed (rule g q).
(* A rule depends on what its guard sees only through its values. *)
Hypothesis rule_ext : forall g g' q, (forall f, g f = g' f) -> rule g q = rule g' q.

Local Abbreviation run := (run improve final rule declare).
Local Abbreviation asked := (asked improve final rule declare).
Local Abbreviation rounds := (rounds improve final rule declare).
Local Abbreviation checked := (checked improve final rule declare).
Local Abbreviation wake := (wake improve final rule declare).

Variable R : state -> state -> Prop.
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
Hypothesis R_opened : forall s t q a, R s t -> R (opened q a s) (opened q a t).
Hypothesis R_closed : forall s t s1 t1, R s t -> R s1 t1 -> R (closed s s1) (closed t t1).
Hypothesis R_guard : forall s t f, R s t -> sealed_facts final s f = sealed_facts final t f.
Hypothesis R_keep : forall s t q a f,
  R s t -> allowed (SAsk (Ruled q)) -> R (keep s (Pending q a f (scope s) (forces s))) (keep t (Pending q a f (scope t) (forces t))).
Hypothesis R_wake_none : forall s t f, R s t -> woken s f = [] -> woken t f = [].
Hypothesis R_wake_pick : forall s t f c, R s t -> In c (woken s f) ->
  exists c', In c' (woken t f) /\ of_question c' = of_question c /\ told_answer c' = told_answer c /\
             R (rescope s c) (rescope t c') /\ allowed (SAsk (Ruled (of_question c))).
(* A check asks its question. *)
Hypothesis check_asks : forall q, allowed (SCheck q) -> allowed (SAsk (Ruled q)).

Theorem simulate :
  forall s p o s1, run s p o s1 -> only allowed p ->
  forall t, R s t -> exists t1, run t p o t1 /\ R s1 t1.
Proof.
  apply (run_ind5 improve final rule declare
    (fun s p o s1 _ => only allowed p -> forall t, R s t -> exists t1, run t p o t1 /\ R s1 t1)
    (fun s q o s1 _ => allowed (SAsk q) -> forall t, R s t -> exists t1, asked t q o t1 /\ R s1 t1)
    (fun s q a o s1 _ => forall t, R s t -> exists t1, rounds t q a o t1 /\ R s1 t1)
    (fun s q a o s1 _ => allowed (SAsk (Ruled q)) -> forall t, R s t -> exists t1, checked t q a o t1 /\ R s1 t1)
    (fun s f o s1 _ => forall t, R s t -> exists t1, wake t f o t1 /\ R s1 t1)).
  - intros s r _ t A. exists t. split; [constructor | auto].
  - intros s q k r s1 o s2 _ IH1 _ IH2 O t A. inversion O; subst.
    destruct (IH1 ltac:(auto) t A) as [t1 [Run1 Rel1]]. destruct (IH2 ltac:(auto) t1 Rel1) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply run_ask; eauto | auto].
  - intros s q k t0 s1 _ IH O t A. inversion O; subst.
    destruct (IH ltac:(auto) t A) as [t1 [Run1 Rel1]]. exists t1. split; [eapply run_ask_stops; eauto | auto].
  - intros s f v k s1 s2 o s3 e _ IH1 _ IH2 O t A. inversion O; subst.
    pose proof (R_tell s t f v A ltac:(auto)) as T. rewrite e in T.
    destruct (tell_fact improve t f v) as [t1|] eqn:et; [|contradiction].
    destruct (IH1 t1 T) as [t2 [Run2 Rel2]]. destruct (IH2 ltac:(auto) t2 Rel2) as [t3 [Run3 Rel3]].
    exists t3. split; [eapply run_tell; eauto | auto].
  - intros s f v k s1 r s2 o s3 e _ IH1 Rf _ IH2 O t A. inversion O; subst.
    pose proof (R_tell s t f v A ltac:(auto)) as T. rewrite e in T.
    destruct (tell_fact improve t f v) as [t1|] eqn:et; [|contradiction].
    destruct (IH1 t1 T) as [t2 [Run2 Rel2]]. destruct (IH2 ltac:(auto) t2 Rel2) as [t3 [Run3 Rel3]].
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
  - intros s body k v s1 o s2 _ IH1 _ IH2 O t A. inversion O; subst.
    destruct (IH1 ltac:(auto) t A) as [t1 [Run1 Rel1]]. destruct (IH2 ltac:(auto) t1 Rel1) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply run_attempt_ok; eauto | auto].
  - intros s body k d s1 o s2 Hb IH1 _ IH2 O t A. inversion O; subst.
    destruct (IH1 ltac:(auto) t A) as [t1 [Run1 Rel1]].
    pose proof (R_undo _ _ _ _ A Rel1) as U.
    rewrite <- (undo_restores improve final rule declare _ _ _ _ Hb), <- (undo_restores improve final rule declare _ _ _ _ Run1) in U.
    destruct (IH2 ltac:(auto) _ U) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply run_attempt_refused; eauto | auto].
  - intros s body k t0 s1 Hb IH O t A. inversion O; subst.
    destruct (IH ltac:(auto) t A) as [t1 [Run1 Rel1]].
    exists (undo t t1). split; [eapply run_attempt_stops; eauto |].
    rewrite (undo_restores improve final rule declare _ _ _ _ Hb), (undo_restores improve final rule declare _ _ _ _ Run1). apply R_undo; auto.
  - intros s q o s1 e P t A. destruct (R_reading s t q o s1 A P e) as [t1 [e1 Rel1]].
    exists t1. split; [apply asked_here; auto | auto].
  - intros s q r s1 n Hr IH P t A.
    assert (n' : find (open t) q = None) by (rewrite <- (R_open s t q A P); auto).
    destruct (IH t A) as [t1 [Run1 Rel1]].
    exists (if refused r then undo t (closed t t1) else closed t t1). split; [apply asked_ruled; auto |].
    destruct (refused r); [| apply R_closed; auto].
    rewrite (undo_closed_rounds improve final rule declare _ _ _ _ _ Hr), (undo_closed_rounds improve final rule declare _ _ _ _ _ Run1).
    apply R_undo; auto.
  - intros s q t0 s1 n Hr IH P t A.
    assert (n' : find (open t) q = None) by (rewrite <- (R_open s t q A P); auto).
    destruct (IH t A) as [t1 [Run1 Rel1]].
    exists (undo t (closed t t1)). split; [apply asked_ruled_stops; auto |].
    rewrite (undo_closed_rounds improve final rule declare _ _ _ _ _ Hr), (undo_closed_rounds improve final rule declare _ _ _ _ _ Run1).
    apply R_undo; auto.
  - intros s q a e P t A. exists t. split; [apply asked_cycle; rewrite <- (R_open s t q A P); auto | auto].
  - intros s q e P t A. exists t. split; [apply asked_cycle_refused; rewrite <- (R_open s t q A P); auto | auto].
  - intros s q a r s1 H IH M t A.
    rewrite (rule_ext (sealed_facts final s) (sealed_facts final t) q (fun f => R_guard s t f A)) in IH.
    destruct (IH (rules_only _ _) _ (R_opened _ _ q a A)) as [t1 [Run1 Rel1]].
    exists t1. split; [apply rounds_found; auto |]; auto.
  - intros s q x v s1 y o s2 H IH J N _ IH2 t A.
    rewrite (rule_ext (sealed_facts final s) (sealed_facts final t) q (fun f => R_guard s t f A)) in IH.
    destruct (IH (rules_only _ _) _ (R_opened _ _ q (Some x) A)) as [t1 [Run1 Rel1]].
    destruct (IH2 t A) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply rounds_again; eauto | auto].
  - intros s q a t0 s1 H IH t A.
    rewrite (rule_ext (sealed_facts final s) (sealed_facts final t) q (fun f => R_guard s t f A)) in IH.
    destruct (IH (rules_only _ _) _ (R_opened _ _ q a A)) as [t1 [Run1 Rel1]].
    exists t1. split; [apply rounds_stops; auto | auto].
  - intros s q a b s1 _ IH P t A. destruct (IH P t A) as [t1 [Run1 Rel1]].
    exists t1. split; [apply checked_now; auto | auto].
  - intros s q a d s1 _ IH P t A. destruct (IH P t A) as [t1 [Run1 Rel1]].
    exists t1. split; [apply checked_refused; auto | auto].
  - intros s q a f s1 _ IH P t A. destruct (IH P t A) as [t1 [Run1 Rel1]].
    exists (keep t (Pending q a f (scope t) (forces t))). split; [eapply checked_kept; eauto | apply R_keep; auto].
  - intros s q a s1 _ IH P t A. destruct (IH P t A) as [t1 [Run1 Rel1]].
    exists t1. split; [eapply checked_bounded; eauto | auto].
  - intros s f e t A. exists t. split; [apply wake_none; apply (R_wake_none s t f A e) | auto].
  - intros s f c s1 o s2 I _ IH1 _ IH2 t A.
    destruct (R_wake_pick s t f c A I) as [c' [I' [Q [T' [A' P']]]]].
    destruct (IH1 P' _ A') as [t1 [Run1 Rel1]].
    destruct (IH2 _ (R_restore _ _ _ _ A Rel1)) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply wake_some; eauto; unfold rescope in Run1; rewrite Q, T'; eauto | auto].
  - intros s f c d s1 o s2 I _ IH1 _ IH2 t A.
    destruct (R_wake_pick s t f c A I) as [c' [I' [Q [T' [A' P']]]]].
    destruct (IH1 P' _ A') as [t1 [Run1 Rel1]].
    destruct (IH2 _ (R_restore _ _ _ _ A Rel1)) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply wake_refused; eauto; unfold rescope in Run1; rewrite Q, T'; eauto | auto].
Qed.

End Simulation.

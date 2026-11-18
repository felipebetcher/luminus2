(* Simulation over the design: two states related by a relation every
   allowed step keeps behave alike under every program that makes only
   allowed steps. The coverage of the readings and each reading being
   needed are instances (DCoverage.v, DExact.v). *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore.
Import ListNotations.

Inductive step := SAsk (q : question) | STell (f : fact) (v : nat) | SCheck (q : nat) (uses : list nat) | SPut (p : put) | SAttempt.

Inductive only (allowed : step -> Prop) : prog -> Prop :=
  | only_ret r : only allowed (Ret r)
  | only_ask q k : allowed (SAsk q) -> (forall r, only allowed (k r)) -> only allowed (Ask q k)
  | only_tell f v k : allowed (STell f v) -> only allowed k -> only allowed (Tell f v k)
  | only_check q us a k : allowed (SCheck q us) -> only allowed k -> only allowed (Check q us a k)
  | only_put p b k : allowed (SPut p) -> only allowed b -> (forall r, only allowed (k r)) -> only allowed (Put p b k)
  | only_attempt b k : allowed SAttempt -> only allowed b -> (forall r, only allowed (k r)) -> only allowed (Attempt b k).


(* Two lists of checks, pairwise alike in where they were told, give the
   check kept inside a question alike. *)
Lemma kept_inside_alike (P : pending -> pending -> Prop) q o l m :
  (forall c c', P c c' -> at_open c = at_open c') -> Forall2 P l m ->
  match kept_inside q o l, kept_inside q o m with
  | None, None => True | Some c, Some c' => P c c' | _, _ => False
  end.
Proof.
  intros H. induction 1 as [|c c' l m Pc _ IH]; simpl; auto.
  replace (inside q o c) with (inside q o c') by (unfold inside; rewrite (H _ _ Pc); reflexivity).
  destruct (inside q o c'); auto.
Qed.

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
(* A question names the same view in both, and is open alike. *)
Hypothesis R_view : forall s t q us, R s t -> allowed (SAsk (Ruled q us)) -> view_of (scope s) us = view_of (scope t) us.
Hypothesis R_viewed : forall s t v, R s t -> R (viewed s v) (viewed t v).
Hypothesis R_open : forall s t q us v, R s t -> allowed (SAsk (Ruled q us)) -> view_of (scope s) us = Some v ->
  find (open s) (key_of q v) = find (open t) (key_of q v).
Hypothesis R_opened : forall s t k a, R s t -> scope s = scope t -> R (opened k a s) (opened k a t).
Hypothesis R_closed : forall s t s1 t1, R s t -> R s1 t1 -> R (closed s s1) (closed t t1).
Hypothesis R_guard : forall s t f, R s t -> sealed_facts final s f = sealed_facts final t f.
Hypothesis R_keep : forall s t q us a f,
  R s t -> allowed (SCheck q us) ->
  R (keep (with_place s (advance (place s))) (Pending q a f (scope s) (forces s) (open s) us (place s)))
    (keep (with_place t (advance (place t))) (Pending q a f (scope t) (forces t) (open t) us (place t))).
(* What a run kept inside a question is found alike. *)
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

Lemma Forall2_firstn {A B} (F : A -> B -> Prop) n l m : Forall2 F l m -> Forall2 F (firstn n l) (firstn n m).
Proof. intros H. revert n. induction H; intros [|n]; simpl; constructor; auto. Qed.

Lemma Forall2_filter_on (F : pending -> pending -> Prop) f l m :
  (forall c c', F c c' -> on c = on c') -> Forall2 F l m ->
  Forall2 F (filter (fun c => Nat.eqb (on c) f) l) (filter (fun c => Nat.eqb (on c) f) m).
Proof.
  intros O. induction 1 as [|c c' l m P _ IH]; simpl; auto. rewrite (O c c' P). destruct (Nat.eqb (on c') f); auto.
Qed.

Lemma Forall2_same {A} (l : list A) : Forall2 eq l l.
Proof. induction l; constructor; auto. Qed.

Theorem simulate :
  forall s p o s1, run s p o s1 -> only allowed p ->
  forall t, R s t -> exists t1, run t p o t1 /\ R s1 t1.
Proof.
  apply (run_ind5 improve final rule declare
    (fun s p o s1 _ => only allowed p -> forall t, R s t -> exists t1, run t p o t1 /\ R s1 t1)
    (fun s q o s1 _ => allowed (SAsk q) -> forall t, R s t -> exists t1, asked t q o t1 /\ R s1 t1)
    (fun s q a o s1 _ => forall t, R s t -> scope s = scope t -> exists t1, rounds t q a o t1 /\ R s1 t1)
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
  - intros s q us v r s1 Vs n Hr IH Ks P t A.
    pose proof (R_view s t q us A P) as Vt. rewrite Vs in Vt. symmetry in Vt.
    assert (n' : find (open t) (key_of q v) = None) by (rewrite <- (R_open s t q us v A P Vs); auto).
    destruct (IH (viewed t v) (R_viewed _ _ v A) eq_refl) as [t1 [Run1 Rel1]].
    exists (if refused r then undo t (closed t t1) else closed t t1). split.
    { eapply asked_ruled; eauto. intros Rr. pose proof (R_kept_inside _ _ _ _ (key_of q v) (R_viewed _ _ v A) Rel1) as K. simpl in K. rewrite (Ks Rr) in K.
      destruct (kept_inside (key_of q v) (open t) (waiting t1)); [contradiction | auto]. }
    destruct (refused r); [| apply R_closed; auto].
    rewrite (undo_closed_rounds improve final rule declare _ _ _ _ _ _ Hr), (undo_closed_rounds improve final rule declare _ _ _ _ _ _ Run1).
    exact (R_undo _ _ _ _ A (R_closed _ _ _ _ A Rel1)).
  - intros s q us v d s1 c Vs n Hr IH Kc P t A.
    pose proof (R_view s t q us A P) as Vt. rewrite Vs in Vt. symmetry in Vt.
    assert (n' : find (open t) (key_of q v) = None) by (rewrite <- (R_open s t q us v A P Vs); auto).
    destruct (IH (viewed t v) (R_viewed _ _ v A) eq_refl) as [t1 [Run1 Rel1]].
    pose proof (R_kept_inside _ _ _ _ (key_of q v) (R_viewed _ _ v A) Rel1) as K. simpl in K. rewrite Kc in K.
    destruct (kept_inside (key_of q v) (open t) (waiting t1)) as [c'|] eqn:Kt; [| contradiction].
    exists (undo t (closed t t1)). rewrite <- (RP_on _ _ K). split; [eapply asked_ruled_unsettled; eauto |].
    rewrite (undo_closed_rounds improve final rule declare _ _ _ _ _ _ Hr), (undo_closed_rounds improve final rule declare _ _ _ _ _ _ Run1).
    exact (R_undo _ _ _ _ A (R_closed _ _ _ _ A Rel1)).
  - intros s q us v t0 s1 Vs n Hr IH P t A.
    pose proof (R_view s t q us A P) as Vt. rewrite Vs in Vt. symmetry in Vt.
    assert (n' : find (open t) (key_of q v) = None) by (rewrite <- (R_open s t q us v A P Vs); auto).
    destruct (IH (viewed t v) (R_viewed _ _ v A) eq_refl) as [t1 [Run1 Rel1]].
    exists (undo t (closed t t1)). split; [eapply asked_ruled_stops; eauto |].
    rewrite (undo_closed_rounds improve final rule declare _ _ _ _ _ _ Hr), (undo_closed_rounds improve final rule declare _ _ _ _ _ _ Run1).
    exact (R_undo _ _ _ _ A (R_closed _ _ _ _ A Rel1)).
  - intros s q us v a Vs e P t A. pose proof (R_view s t q us A P) as Vt. rewrite Vs in Vt. symmetry in Vt.
    exists (with_place t (advance (place t))).
    split; [eapply asked_cycle; eauto; rewrite <- (R_open s t q us v A P Vs); auto | exact (R_undo _ _ _ _ A (R_closed _ _ _ _ A A))].
  - intros s q us v Vs e P t A. pose proof (R_view s t q us A P) as Vt. rewrite Vs in Vt. symmetry in Vt.
    exists (with_place t (advance (place t))).
    split; [eapply asked_cycle_refused; eauto; rewrite <- (R_open s t q us v A P Vs); auto | exact (R_undo _ _ _ _ A (R_closed _ _ _ _ A A))].
  - intros s q us Vs P t A. pose proof (R_view s t q us A P) as Vt. rewrite Vs in Vt. symmetry in Vt.
    exists (with_place t (advance (place t))). split; [apply asked_no_view; auto | exact (R_undo _ _ _ _ A (R_closed _ _ _ _ A A))].
  - intros s q a r s1 H IH M t A Sc.
    rewrite (rule_ext (sealed_facts final s) (sealed_facts final t) q (fun f => R_guard s t f A)) in IH.
    destruct (IH (rules_only _ _) _ (R_opened _ _ _ a A Sc)) as [t1 [Run1 Rel1]].
    exists t1. split; [rewrite Sc in *; apply rounds_found; auto |]; auto.
  - intros s q x v s1 y o s2 H IH J N Ks _ IH2 t A Sc.
    rewrite (rule_ext (sealed_facts final s) (sealed_facts final t) q (fun f => R_guard s t f A)) in IH.
    destruct (IH (rules_only _ _) _ (R_opened _ _ _ (Some x) A Sc)) as [t1 [Run1 Rel1]].
    pose proof (R_kept_inside _ _ _ _ (key_of q (scope s)) A Rel1) as K. rewrite Ks in K.
    destruct (kept_inside (key_of q (scope s)) (open t) (waiting t1)) eqn:Kt; [contradiction |].
    destruct (IH2 t A Sc) as [t2 [Run2 Rel2]].
    exists t2. split; [rewrite Sc in *; eapply rounds_again; eauto | auto].
  - intros s q x v s1 y c H IH J N Kc t A Sc.
    rewrite (rule_ext (sealed_facts final s) (sealed_facts final t) q (fun f => R_guard s t f A)) in IH.
    destruct (IH (rules_only _ _) _ (R_opened _ _ _ (Some x) A Sc)) as [t1 [Run1 Rel1]].
    pose proof (R_kept_inside _ _ _ _ (key_of q (scope s)) A Rel1) as K. rewrite Kc in K.
    destruct (kept_inside (key_of q (scope s)) (open t) (waiting t1)) as [c'|] eqn:Kt; [| contradiction].
    exists t1. rewrite <- (RP_on _ _ K). split; [rewrite Sc in *; eapply rounds_unsettled; eauto | auto].
  - intros s q a t0 s1 H IH t A Sc.
    rewrite (rule_ext (sealed_facts final s) (sealed_facts final t) q (fun f => R_guard s t f A)) in IH.
    destruct (IH (rules_only _ _) _ (R_opened _ _ _ a A Sc)) as [t1 [Run1 Rel1]].
    exists t1. split; [rewrite Sc in *; apply rounds_stops; auto | auto].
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

End Simulation.

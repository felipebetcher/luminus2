(* Simulation over the design: two states related by a relation every
   allowed step keeps behave alike under every program that makes only
   allowed steps. Outcomes are related by `RO`, which an instance picks:
   equality where related states stand at one place, or equality but for
   the place a conflict names (`outcome_alike`) where they stand at two.
   The coverage of the readings and each reading being needed are
   instances (DCoverage.v, DExact.v). *)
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

(* Two outcomes alike but for the place a conflict names. *)
Definition outcome_alike (o o' : outcome) : Prop :=
  match o, o' with
  | Stops (Conflict a b _), Stops (Conflict a' b' _) => a = a' /\ b = b'
  | _, _ => o = o'
  end.

(* Two lists of checks, pairwise alike in where they were told and what
   they wait on, give the check kept inside a question alike. *)
Lemma kept_inside_alike (P : pending -> pending -> Prop) st q o l m :
  (forall c c', P c c' -> at_open c = at_open c' /\ on c = on c') -> Forall2 P l m ->
  kept_inside st q o l = kept_inside st q o m.
Proof.
  intros H. induction 1 as [|c c' l m Pc _ IH]; simpl; auto.
  destruct (H _ _ Pc) as [Ho On]. rewrite On.
  replace (inside q o c) with (inside q o c') by (unfold inside; rewrite Ho; reflexivity).
  destruct (on c'); [destruct (inside q o c' && negb (made_since st n))%bool |]; auto.
Qed.

Lemma Forall2_same {A} (l : list A) : Forall2 eq l l.
Proof. induction l; constructor; auto. Qed.

Section Simulation.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
Variable allowed : step -> Prop.
Hypothesis rules_only : forall q, only allowed (rule q).

Local Abbreviation run := (run improve final cells_of rule declare).
Local Abbreviation tried := (tried improve final cells_of rule declare).
Local Abbreviation labels := (labels improve final cells_of rule declare).
Local Abbreviation asked := (asked improve final cells_of rule declare).
Local Abbreviation rounds := (rounds improve final cells_of rule declare).
Local Abbreviation checked := (checked improve final cells_of rule declare).
Local Abbreviation wake := (wake improve final cells_of rule declare).

Variable R : state -> state -> Prop.
(* What the checks kept may differ in. *)
Variable RP : pending -> pending -> Prop.
(* What the outcomes may differ in: at most the place a conflict names. *)
Variable RO : outcome -> outcome -> Prop.
Hypothesis RO_refl : forall o, RO o o.
Hypothesis RO_exact : forall o o', RO o o' -> (forall a b p, o <> Stops (Conflict a b p)) -> o' = o.
Hypothesis RO_conflict : forall a b p o', RO (Stops (Conflict a b p)) o' -> exists p', o' = Stops (Conflict a b p').
Hypothesis R_conflict : forall s t a b, R s t -> RO (Stops (Conflict a b (place s))) (Stops (Conflict a b (place t))).

Hypothesis R_reading : forall s t q o s1,
  R s t -> allowed (SAsk q) -> reading improve final s q = Some (o, s1) -> exists t1, reading improve final t q = Some (o, t1) /\ R s1 t1.
Hypothesis R_told : forall s t f v,
  R s t -> allowed (STell f v) ->
  match told improve cells_of s f v, told improve cells_of t f v with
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
Hypothesis R_keep : forall s t q us a f,
  R s t -> allowed (SCheck q us) ->
  R (keep (with_place s (advance (place s))) (Pending q a f (scope s) (forces s) (open s) us (place s)))
    (keep (with_place t (advance (place t))) (Pending q a f (scope t) (forces t) (open t) us (place t))).
(* What a run kept inside a question is found alike. *)
Hypothesis R_kept_inside : forall s t s1 t1 k, R s t -> R s1 t1 ->
  kept_inside (0 :: place s) k (open s) (waiting s1) = kept_inside (0 :: place t) k (open t) (waiting t1).
Hypothesis R_woken : forall s t f, R s t -> Forall2 RP (woken s f) (woken t f).
Hypothesis R_waiting : forall s t, R s t -> Forall2 RP (waiting s) (waiting t).
Hypothesis R_still_kept : forall s t c c', R s t -> RP c c' -> still_kept s c = still_kept t c'.
Hypothesis R_rescope : forall s t c c', R s t -> RP c c' ->
  R (rescope s c) (rescope t c') /\ of_question c' = of_question c /\ told_answer c' = told_answer c /\
  of_uses c' = of_uses c /\ allowed (SCheck (of_question c) (of_uses c)).
Hypothesis R_readied : forall s t c c', R s t -> RP c c' -> R (readied s c) (readied t c').
(* Frames and trials alike, and what a frame wakes as it ends. *)
Hypothesis R_staged : forall s t, R s t -> staged declare s = staged declare t.
Hypothesis R_framed : forall s t, R s t -> R (framed s) (framed t).
Hypothesis R_rejoined : forall s t s1 t1, R s t -> R s1 t1 -> R (rejoined s s1) (rejoined t t1).
Hypothesis R_committed : forall s t s1 t1, R s t -> R s1 t1 -> Forall2 RP (committed declare s s1) (committed declare t t1).
(* Choosing alike. *)
Hypothesis R_blocked : forall s t, R s t -> blocked declare s = blocked declare t.
Hypothesis R_waits_outside : forall s t, R s t -> waits_outside s (waiting s) = waits_outside t (waiting t).
Hypothesis R_next : forall s t, R s t ->
  match next_item declare (waiting s), next_item declare (waiting t) with
  | Some c, Some c' => RP c c' | None, None => True | _, _ => False end.
(* A check asks its question. *)
Hypothesis check_asks : forall q us, allowed (SCheck q us) -> allowed (SAsk (Ruled q us)).

Lemma Forall2_nil_iff {A B} (F : A -> B -> Prop) l m : Forall2 F l m -> (l = [] <-> m = []).
Proof. intros H. destruct H; split; intros; congruence. Qed.

Lemma RO_gives r o' : RO (Gives r) o' -> o' = Gives r.
Proof. intros H. apply RO_exact; auto. intros a b p e. discriminate. Qed.

Lemma RO_not_conflict t o' : RO (Stops t) o' -> (forall a b p, t <> Conflict a b p) -> o' = Stops t.
Proof. intros H N. apply RO_exact; auto. intros a b p e. inversion e; subst. eapply N; eauto. Qed.

(* A stop related to a stop: what it waits on is the same, a conflict
   stays a conflict. *)
Lemma RO_stops t o' : RO (Stops t) o' -> exists t', o' = Stops t' /\ RO (Stops t) (Stops t') /\
  ((forall a b p, t <> Conflict a b p) -> t' = t) /\ (forall a b p, t = Conflict a b p -> exists p', t' = Conflict a b p').
Proof.
  intros H. destruct t as [f| |a b p].
  - exists (Waits f). rewrite (RO_not_conflict _ _ H) by (intros; discriminate). repeat split; auto. intros; discriminate.
  - exists Bounded. rewrite (RO_not_conflict _ _ H) by (intros; discriminate). repeat split; auto. intros; discriminate.
  - destruct (RO_conflict _ _ _ _ H) as [p' E]. subst. exists (Conflict a b p'). repeat split; auto.
    + intros N. exfalso. eapply N; eauto.
    + intros a' b' p'' e. inversion e; subst. eauto.
Qed.

Ltac sim_gives IH :=
  let o' := fresh "o'" in let t1 := fresh "t1" in let Run1 := fresh "Run1" in let RO1 := fresh "RO1" in let Rel1 := fresh "Rel1" in
  destruct IH as [o' [t1 [Run1 [RO1 Rel1]]]]; rewrite (RO_gives _ _ RO1) in Run1.

Theorem simulate :
  forall s p o s1, run s p o s1 -> only allowed p ->
  forall t, R s t -> exists o' t1, run t p o' t1 /\ RO o o' /\ R s1 t1.
Proof.
  apply (run_induction improve final cells_of rule declare
    (fun s p o s1 _ => only allowed p -> forall t, R s t -> exists o' t1, run t p o' t1 /\ RO o o' /\ R s1 t1)
    (fun s p o s1 _ => only allowed p -> forall t, R s t -> exists o' t1, tried t p o' t1 /\ RO o o' /\ R s1 t1)
    (fun s o s1 _ => forall t, R s t -> exists o' t1, labels t o' t1 /\ RO o o' /\ R s1 t1)
    (fun s q o s1 _ => allowed (SAsk q) -> forall t, R s t -> exists o' t1, asked t q o' t1 /\ RO o o' /\ R s1 t1)
    (fun s q a o s1 _ => forall t, R s t -> scope s = scope t -> exists o' t1, rounds t q a o' t1 /\ RO o o' /\ R s1 t1)
    (fun s q us a o s1 _ => allowed (SCheck q us) -> forall t, R s t -> exists o' t1, checked t q us a o' t1 /\ RO o o' /\ R s1 t1)
    (fun s cs o s1 _ => forall t cs', R s t -> Forall2 RP cs cs' -> exists o' t1, wake t cs' o' t1 /\ RO o o' /\ R s1 t1)).
  (* run *)
  - intros s r _ t A. exists (Gives r), t. split; [constructor | auto].
  - intros s q k r s1 o s2 N _ IH1 _ IH2 O t A. inversion O; subst.
    pose proof (IH1 ltac:(auto) t A) as I1. sim_gives I1.
    destruct (IH2 ltac:(auto) t1 Rel1) as [o2 [t2 [Run2 [RO2 Rel2]]]].
    exists o2, t2. split; [eapply run_ask; eauto | auto].
  - intros s q k t0 s1 N _ IH O t A. inversion O; subst.
    destruct (IH ltac:(auto) t A) as [o1 [t1 [Run1 [RO1 Rel1]]]].
    destruct (RO_stops _ _ RO1) as [t' [E _]]. subst.
    exists (Stops t'), t1. split; [eapply run_ask_stops; eauto | auto].
  - intros s q k o s1 N _ IH O t A. inversion O; subst.
    destruct (IH ltac:(auto) (with_place t (advance (place t))) (R_undo _ _ _ _ A (R_closed _ _ _ _ A A))) as [o1 [t1 [Run1 [RO1 Rel1]]]].
    exists o1, t1. split; [eapply run_ask_not_yet; eauto | auto].
  - intros s f v k s1 s2 o s3 e _ IH1 _ IH2 O t A. inversion O; subst.
    pose proof (R_told s t f v A ltac:(auto)) as T. rewrite e in T.
    destruct (told improve cells_of t f v) as [t1|] eqn:et; [|contradiction].
    pose proof (IH1 t1 _ T (R_woken _ _ (fact_code f) T)) as I1. sim_gives I1.
    destruct (IH2 ltac:(auto) _ Rel1) as [o3 [t3 [Run3 [RO3 Rel3]]]].
    exists o3, t3. split; [eapply run_tell; eauto | auto].
  - intros s f v k s1 t0 s2 e _ IH1 O t A. inversion O; subst.
    pose proof (R_told s t f v A ltac:(auto)) as T. rewrite e in T.
    destruct (told improve cells_of t f v) as [t1|] eqn:et; [|contradiction].
    destruct (IH1 t1 _ T (R_woken _ _ (fact_code f) T)) as [o2 [t2 [Run2 [RO2 Rel2]]]].
    destruct (RO_stops _ _ RO2) as [t' [E _]]. subst.
    exists (Stops t'), t2. split; [eapply run_tell_wake_stops; eauto | auto].
  - intros s f v k e O t A. inversion O; subst.
    pose proof (R_told s t f v A ltac:(auto)) as T. rewrite e in T.
    destruct (told improve cells_of t f v) as [t1|] eqn:et; [contradiction|].
    exists (Stops (Conflict (fact_code f) v (place t))), t. split; [eapply run_tell_refused; eauto | auto].
  - intros s q us a k s1 o s2 Z _ IH1 _ IH2 O t A. inversion O; subst.
    pose proof (IH1 ltac:(auto) t A) as I1. sim_gives I1.
    destruct (IH2 ltac:(auto) t1 Rel1) as [o2 [t2 [Run2 [RO2 Rel2]]]].
    exists o2, t2. split; [eapply run_check; eauto | auto].
  - intros s q us a k t0 s1 Z _ IH O t A. inversion O; subst.
    destruct (IH ltac:(auto) t A) as [o1 [t1 [Run1 [RO1 Rel1]]]].
    destruct (RO_stops _ _ RO1) as [t' [E _]]. subst.
    exists (Stops t'), t1. split; [eapply run_check_stops; eauto | auto].
  - intros s q us a k o s1 Z _ IH O t A. inversion O; subst.
    destruct (IH ltac:(auto) _ (R_keep _ _ q us a None A ltac:(auto))) as [o1 [t1 [Run1 [RO1 Rel1]]]].
    exists o1, t1. split; [eapply run_check_later; eauto | auto].
  - intros s p body k s0 r s1 o s2 e _ IH1 _ IH2 O t A. inversion O; subst.
    pose proof (R_enter s t p A ltac:(auto)) as T. rewrite e in T.
    destruct (enter p t) as [t0|] eqn:et; [|contradiction].
    pose proof (IH1 ltac:(auto) t0 T) as I1. sim_gives I1.
    destruct (IH2 ltac:(auto) _ (R_restore _ _ _ _ A Rel1)) as [o2 [t2 [Run2 [RO2 Rel2]]]].
    exists o2, t2. split; [eapply run_put; eauto | auto].
  - intros s p body k s0 t0 s1 e _ IH O t A. inversion O; subst.
    pose proof (R_enter s t p A ltac:(auto)) as T. rewrite e in T.
    destruct (enter p t) as [t2|] eqn:et; [|contradiction].
    destruct (IH ltac:(auto) t2 T) as [o1 [t1 [Run1 [RO1 Rel1]]]].
    destruct (RO_stops _ _ RO1) as [t' [E _]]. subst.
    exists (Stops t'), (restore t t1). split; [eapply run_put_stops; eauto | split; [auto | apply R_restore; auto]].
  - intros s p body k o s2 e _ IH O t A. inversion O; subst.
    pose proof (R_enter s t p A ltac:(auto)) as T. rewrite e in T.
    destruct (enter p t) as [t0|] eqn:et; [contradiction|].
    destruct (IH ltac:(auto) t A) as [o2 [t2 [Run2 [RO2 Rel2]]]]. exists o2, t2. split; [eapply run_put_refused; eauto | auto].
  - intros s body k v s1 s2 o s3 _ IH1 _ IH2 _ IH3 O t A. inversion O; subst.
    pose proof (IH1 ltac:(auto) t A) as I1. sim_gives I1.
    pose proof (IH2 _ _ Rel1 (R_committed _ _ _ _ A Rel1)) as I2. sim_gives I2.
    destruct (IH3 ltac:(auto) _ Rel0) as [o3 [t3 [Run3 [RO3 Rel3]]]].
    exists o3, t3. split; [eapply run_attempt_ok; eauto | auto].
  - intros s body k v s1 t0 s2 _ IH1 _ IH2 O t A. inversion O; subst.
    pose proof (IH1 ltac:(auto) t A) as I1. sim_gives I1.
    destruct (IH2 _ _ Rel1 (R_committed _ _ _ _ A Rel1)) as [o2 [t2 [Run2 [RO2 Rel2]]]].
    destruct (RO_stops _ _ RO2) as [t' [E _]]. subst.
    exists (Stops t'), t2. split; [eapply run_attempt_wake_stops; eauto | auto].
  - intros s body k d s1 o s2 Hb IH1 _ IH2 O t A. inversion O; subst.
    pose proof (IH1 ltac:(auto) t A) as I1. sim_gives I1.
    pose proof (R_undo _ _ _ _ A Rel1) as U.
    rewrite <- (undo_tried improve final cells_of rule declare _ _ _ _ Hb), <- (undo_tried improve final cells_of rule declare _ _ _ _ Run1) in U.
    destruct (IH2 ltac:(auto) _ U) as [o2 [t2 [Run2 [RO2 Rel2]]]].
    exists o2, t2. split; [eapply run_attempt_refused; eauto | auto].
  - intros s body k a b p s1 o s2 Hb IH1 _ IH2 O t A. inversion O; subst.
    destruct (IH1 ltac:(auto) t A) as [o1 [t1 [Run1 [RO1 Rel1]]]].
    destruct (RO_conflict _ _ _ _ RO1) as [p' E]. subst.
    pose proof (R_undo _ _ _ _ A Rel1) as U.
    rewrite <- (undo_tried improve final cells_of rule declare _ _ _ _ Hb), <- (undo_tried improve final cells_of rule declare _ _ _ _ Run1) in U.
    destruct (IH2 ltac:(auto) _ U) as [o2 [t2 [Run2 [RO2 Rel2]]]].
    exists o2, t2. split; [eapply run_attempt_conflict; eauto | auto].
  - intros s body k t0 s1 Hb IH Nc O t A. inversion O; subst.
    destruct (IH ltac:(auto) t A) as [o1 [t1 [Run1 [RO1 Rel1]]]].
    rewrite (RO_not_conflict _ _ RO1 Nc) in Run1.
    exists (Stops t0), (undo t t1). split; [eapply run_attempt_stops; eauto | split; [auto |]].
    rewrite (undo_tried improve final cells_of rule declare _ _ _ _ Hb), (undo_tried improve final cells_of rule declare _ _ _ _ Run1). apply R_undo; auto.
  (* tried *)
  - intros s body o s1 St _ IH Nr O t A.
    destruct (IH O t A) as [o1 [t1 [Run1 [RO1 Rel1]]]].
    exists o1, t1. split; [apply tried_trial; [rewrite <- (R_staged _ _ A); auto | auto |] | auto].
    intros d e. subst. apply (Nr d). destruct o as [r|t']; [| destruct (RO_stops _ _ RO1) as [? [E _]]; discriminate].
    rewrite (RO_gives _ _ RO1) in *. congruence.
  - intros s body d s1 St _ IH W O t A.
    pose proof (IH O t A) as I1. sim_gives I1.
    exists (Gives (Refused d)), t1.
    split; [eapply tried_trial_refused; [rewrite <- (R_staged _ _ A); auto | eauto | rewrite <- (R_waits_outside _ _ Rel1); auto] |].
    split; auto.
  - intros s body d s1 f St _ IH W O t A.
    pose proof (IH O t A) as I1. sim_gives I1.
    exists (Stops (Waits f)), t1.
    split; [eapply tried_trial_unsettled; [rewrite <- (R_staged _ _ A); auto | eauto | rewrite <- (R_waits_outside _ _ Rel1); auto] |].
    split; auto.
  - intros s body v s1 o s2 St _ IH1 _ IH2 O t A.
    pose proof (IH1 O _ (R_framed _ _ A)) as I1. sim_gives I1.
    destruct (IH2 _ Rel1) as [o2 [t2 [Run2 [RO2 Rel2]]]].
    exists (match o2 with Gives _ => Gives (Ok v) | Stops t' => Stops t' end), (rejoined t t2).
    split; [eapply tried_frame; [rewrite <- (R_staged _ _ A); auto | eauto | eauto] |].
    split; [| apply R_rejoined; auto].
    destruct o as [r'|t']; [rewrite (RO_gives _ _ RO2); apply RO_refl |].
    destruct (RO_stops _ _ RO2) as [t'' [E [RO' _]]]. subst. exact RO'.
  - intros s body d s1 St _ IH W O t A.
    pose proof (IH O _ (R_framed _ _ A)) as I1. sim_gives I1.
    exists (Gives (Refused d)), (rejoined t t1).
    split; [eapply tried_frame_refused; [rewrite <- (R_staged _ _ A); auto | eauto | rewrite <- (R_waits_outside _ _ Rel1); auto] |].
    split; [auto | apply R_rejoined; auto].
  - intros s body d s1 f St _ IH W O t A.
    pose proof (IH O _ (R_framed _ _ A)) as I1. sim_gives I1.
    exists (Stops (Waits f)), (rejoined t t1).
    split; [eapply tried_frame_unsettled; [rewrite <- (R_staged _ _ A); auto | eauto | rewrite <- (R_waits_outside _ _ Rel1); auto] |].
    split; [auto | apply R_rejoined; auto].
  - intros s body t0 s1 St _ IH O t A.
    destruct (IH O _ (R_framed _ _ A)) as [o1 [t1 [Run1 [RO1 Rel1]]]].
    destruct (RO_stops _ _ RO1) as [t' [E _]]. subst.
    exists (Stops t'), (rejoined t t1). split; [apply tried_frame_stops; [rewrite <- (R_staged _ _ A); auto | eauto] | split; [auto | apply R_rejoined; auto]].
  (* labels *)
  - intros s E t A. exists (Gives (Ok 0)), t. split; [apply labels_done | auto].
    apply (Forall2_nil_iff _ _ _ (R_waiting _ _ A)). auto.
  - intros s f B t A. exists (Stops (Waits f)), t. split; [apply labels_waits; rewrite <- (R_blocked _ _ A); auto | auto].
  - intros s c s1 o s2 Wo Nx _ IH1 _ IH2 t A.
    pose proof (R_next _ _ A) as Nt. rewrite Nx in Nt.
    destruct (next_item declare (waiting t)) as [c'|] eqn:Nx'; [| contradiction].
    destruct (R_rescope _ _ _ _ A Nt) as [A' [Q [T' [U Al]]]].
    pose proof (IH1 Al _ A') as I1. sim_gives I1.
    destruct (IH2 _ (R_back _ _ _ _ A Rel1)) as [o2 [t2 [Run2 [RO2 Rel2]]]].
    exists o2, t2. split; [eapply labels_next; [rewrite <- (R_waits_outside _ _ A); eauto | eauto | rewrite Q, T', U; eauto | eauto] | auto].
  - intros s c t0 s1 Wo Nx _ IH t A.
    pose proof (R_next _ _ A) as Nt. rewrite Nx in Nt.
    destruct (next_item declare (waiting t)) as [c'|] eqn:Nx'; [| contradiction].
    destruct (R_rescope _ _ _ _ A Nt) as [A' [Q [T' [U Al]]]].
    destruct (IH Al _ A') as [o1 [t1 [Run1 [RO1 Rel1]]]].
    destruct (RO_stops _ _ RO1) as [t' [E _]]. subst.
    exists (Stops t'), (back t t1). split; [eapply labels_stops; [rewrite <- (R_waits_outside _ _ A); eauto | eauto | rewrite Q, T', U; eauto] | split; [auto | apply R_back; auto]].
  (* asked *)
  - intros s q o s1 e P t A. destruct (R_reading s t q o s1 A P e) as [t1 [e1 Rel1]].
    exists o, t1. split; [apply asked_here; auto | auto].
  - intros s q us v r s1 Vs n Hr IH Ks P t A.
    pose proof (R_view s t q us A P) as Vt. rewrite Vs in Vt. symmetry in Vt.
    assert (n' : find (open t) (key_of q v) = None) by (rewrite <- (R_open s t q us v A P Vs); auto).
    pose proof (IH (viewed t v) (R_viewed _ _ v A) eq_refl) as I1. sim_gives I1.
    exists (Gives (match r with Ok w => if passes (declare q) w then Ok w else Refused not_passed | _ => r end)),
           (if refused r then undo t (closed t t1) else closed t t1). split.
    { eapply asked_ruled; eauto. intros Rr. pose proof (R_kept_inside _ _ _ _ (key_of q v) (R_viewed _ _ v A) Rel1) as K. simpl in K. rewrite <- K. auto. }
    split; [auto |].
    destruct (refused r); [| apply R_closed; auto].
    rewrite (undo_closed_rounds improve final cells_of rule declare _ _ _ _ _ _ Hr), (undo_closed_rounds improve final cells_of rule declare _ _ _ _ _ _ Run1).
    exact (R_undo _ _ _ _ A (R_closed _ _ _ _ A Rel1)).
  - intros s q us v d s1 c Vs n Hr IH Kc P t A.
    pose proof (R_view s t q us A P) as Vt. rewrite Vs in Vt. symmetry in Vt.
    assert (n' : find (open t) (key_of q v) = None) by (rewrite <- (R_open s t q us v A P Vs); auto).
    pose proof (IH (viewed t v) (R_viewed _ _ v A) eq_refl) as I1. sim_gives I1.
    pose proof (R_kept_inside _ _ _ _ (key_of q v) (R_viewed _ _ v A) Rel1) as K. simpl in K. rewrite Kc in K.
    exists (Stops (Waits c)), (undo t (closed t t1)). split; [eapply asked_ruled_unsettled; eauto |].
    split; [auto |].
    rewrite (undo_closed_rounds improve final cells_of rule declare _ _ _ _ _ _ Hr), (undo_closed_rounds improve final cells_of rule declare _ _ _ _ _ _ Run1).
    exact (R_undo _ _ _ _ A (R_closed _ _ _ _ A Rel1)).
  - intros s q us v t0 s1 Vs n Hr IH P t A.
    pose proof (R_view s t q us A P) as Vt. rewrite Vs in Vt. symmetry in Vt.
    assert (n' : find (open t) (key_of q v) = None) by (rewrite <- (R_open s t q us v A P Vs); auto).
    destruct (IH (viewed t v) (R_viewed _ _ v A) eq_refl) as [o1 [t1 [Run1 [RO1 Rel1]]]].
    destruct (RO_stops _ _ RO1) as [t' [E _]]. subst.
    exists (Stops t'), (undo t (closed t t1)). split; [eapply asked_ruled_stops; eauto |]. split; [auto |].
    rewrite (undo_closed_rounds improve final cells_of rule declare _ _ _ _ _ _ Hr), (undo_closed_rounds improve final cells_of rule declare _ _ _ _ _ _ Run1).
    exact (R_undo _ _ _ _ A (R_closed _ _ _ _ A Rel1)).
  - intros s q us v a Vs e P t A. pose proof (R_view s t q us A P) as Vt. rewrite Vs in Vt. symmetry in Vt.
    exists (Gives (Ok a)), (with_place t (advance (place t))).
    split; [eapply asked_cycle; eauto; rewrite <- (R_open s t q us v A P Vs); auto | split; [auto | exact (R_undo _ _ _ _ A (R_closed _ _ _ _ A A))]].
  - intros s q us v Vs e P t A. pose proof (R_view s t q us A P) as Vt. rewrite Vs in Vt. symmetry in Vt.
    exists (Gives (Refused asks_itself)), (with_place t (advance (place t))).
    split; [eapply asked_cycle_refused; eauto; rewrite <- (R_open s t q us v A P Vs); auto | split; [auto | exact (R_undo _ _ _ _ A (R_closed _ _ _ _ A A))]].
  - intros s q us Vs P t A. pose proof (R_view s t q us A P) as Vt. rewrite Vs in Vt. symmetry in Vt.
    exists (Gives (Refused no_entry)), (with_place t (advance (place t))).
    split; [apply asked_no_view; auto | split; [auto | exact (R_undo _ _ _ _ A (R_closed _ _ _ _ A A))]].
  (* rounds *)
  - intros s q a r s1 H IH M t A Sc.
    pose proof (IH (rules_only _) _ (R_opened _ _ _ a A Sc)) as I1. sim_gives I1.
    exists (Gives r), t1. split; [rewrite Sc in *; apply rounds_found; auto | auto].
  - intros s q x v s1 y o s2 H IH J N Ks _ IH2 t A Sc.
    pose proof (IH (rules_only _) _ (R_opened _ _ _ (Some x) A Sc)) as I1. sim_gives I1.
    pose proof (R_kept_inside _ _ _ _ (key_of q (scope s)) A Rel1) as K. rewrite Ks in K.
    destruct (IH2 t A Sc) as [o2 [t2 [Run2 [RO2 Rel2]]]].
    exists o2, t2. split; [rewrite Sc in *; eapply rounds_again; eauto | auto].
  - intros s q x v s1 y c H IH J N Kc t A Sc.
    pose proof (IH (rules_only _) _ (R_opened _ _ _ (Some x) A Sc)) as I1. sim_gives I1.
    pose proof (R_kept_inside _ _ _ _ (key_of q (scope s)) A Rel1) as K. rewrite Kc in K.
    exists (Stops (Waits c)), t1. split; [rewrite Sc in *; eapply rounds_unsettled; eauto | auto].
  - intros s q a t0 s1 H IH t A Sc.
    destruct (IH (rules_only _) _ (R_opened _ _ _ a A Sc)) as [o1 [t1 [Run1 [RO1 Rel1]]]].
    destruct (RO_stops _ _ RO1) as [t' [E _]]. subst.
    exists (Stops t'), t1. split; [rewrite Sc in *; apply rounds_stops; auto | auto].
  (* checked *)
  - intros s q us a r s1 _ IH G P t A. pose proof (IH (check_asks _ _ P) t A) as I1. sim_gives I1.
    exists (Gives (Ok 0)), t1. split; [eapply checked_now; eauto | auto].
  - intros s q us a r s1 _ IH G P t A. pose proof (IH (check_asks _ _ P) t A) as I1. sim_gives I1.
    exists (Stops (Conflict q a (place t))), t1. split; [eapply checked_fails; eauto | auto].
  - intros s q us a f s1 _ IH P t A. destruct (IH (check_asks _ _ P) t A) as [o1 [t1 [Run1 [RO1 Rel1]]]].
    rewrite (RO_not_conflict _ _ RO1) in Run1 by (intros; discriminate).
    exists (Gives (Ok 0)), (keep (with_place t (advance (place t))) (Pending q a (Some f) (scope t) (forces t) (open t) us (place t))).
    split; [eapply checked_kept; eauto | split; [auto | apply R_keep; auto]].
  - intros s q us a t0 s1 _ IH Nw P t A. destruct (IH (check_asks _ _ P) t A) as [o1 [t1 [Run1 [RO1 Rel1]]]].
    destruct (RO_stops _ _ RO1) as [t' [E [RO' [Ex Cf]]]]. subst.
    exists (Stops t'), t1. split; [| auto]. apply checked_stops; auto.
    intros f e. subst. destruct t0 as [g| |a' b' p'].
    + eapply Nw; reflexivity.
    + discriminate (Ex ltac:(intros; discriminate)).
    + destruct (Cf a' b' p' eq_refl) as [p'' e]. discriminate.
  (* wake *)
  - intros s t cs' A L. inversion L; subst. exists (Gives (Ok 0)), t. split; [apply wake_none | auto].
  - intros s c cs o s1 Ni _ IH t cs' A L. inversion L as [|? c' ? cs'' P Ls]; subst.
    destruct (IH _ _ A Ls) as [o1 [t1 [Run1 [RO1 Rel1]]]].
    exists o1, t1. split; [apply wake_gone; [rewrite <- (R_still_kept _ _ _ _ A P); auto | auto] | auto].
  - intros s c cs o s1 I Z _ IH t cs' A L. inversion L as [|? c' ? cs'' P Ls]; subst.
    destruct (R_rescope _ _ _ _ A P) as [_ [Q _]].
    destruct (IH _ _ (R_readied _ _ _ _ A P) Ls) as [o1 [t1 [Run1 [RO1 Rel1]]]].
    exists o1, t1. split; [apply wake_ready; [rewrite <- (R_still_kept _ _ _ _ A P); auto | unfold item_stage; rewrite Q; auto | auto] | auto].
  - intros s c cs s1 o s2 I Z _ IH1 _ IH2 t cs' A L. inversion L as [|? c' ? cs'' P Ls]; subst.
    destruct (R_rescope _ _ _ _ A P) as [A' [Q [T' [U Al]]]].
    pose proof (IH1 Al _ A') as I1. sim_gives I1.
    destruct (IH2 _ _ (R_back _ _ _ _ A Rel1) Ls) as [o2 [t2 [Run2 [RO2 Rel2]]]].
    exists o2, t2. split; [eapply wake_some; [rewrite <- (R_still_kept _ _ _ _ A P); auto | unfold item_stage; rewrite Q; auto | rewrite Q, T', U; eauto | eauto] | auto].
  - intros s c cs t0 s1 I Z _ IH t cs' A L. inversion L as [|? c' ? cs'' P Ls]; subst.
    destruct (R_rescope _ _ _ _ A P) as [A' [Q [T' [U Al]]]].
    destruct (IH Al _ A') as [o1 [t1 [Run1 [RO1 Rel1]]]].
    destruct (RO_stops _ _ RO1) as [t' [E _]]. subst.
    exists (Stops t'), (back t t1). split; [eapply wake_stops; [rewrite <- (R_still_kept _ _ _ _ A P); auto | unfold item_stage; rewrite Q; auto | rewrite Q, T', U; eauto] |].
    split; [auto | apply R_back; auto].
Qed.

End Simulation.

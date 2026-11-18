(* Simulation over the design, between two languages.

   DSimulate.v relates two states under one choice of rule. Here the two
   runs may choose their rules by two maps (`rule1`, `rule2`: two
   languages), and what is asked of the steps is asked only of those the
   run under the first actually makes (`occurs_run`), not of every step
   its program could make for an answer it never receives.

   `occurs_run s p e` says the run of `p` from `s` under `rule1` makes the
   step or the choice `e`, at any depth, in a check woken, and in a run
   that does not end: a step inside a premise counts once the premises
   before it ended.

   - `simulate_two`: where the steps that occur are allowed, the relation
     between states keeps through every allowed step (the hypotheses of
     DSimulate.v), and at every choice of rule that occurs the two maps
     give one program for related states, a run under the first map is a
     run under the second, to a related state. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore DSimulate.
Import ListNotations.

Inductive event := Did (st : step) (s : state) | Chose (q : nat) (s : state).

Section Occurs.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable rule : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.

Local Abbreviation run := (run improve final rule declare).
Local Abbreviation asked := (asked improve final rule declare).
Local Abbreviation checked := (checked improve final rule declare).
Local Abbreviation wake := (wake improve final rule declare).

Inductive occurs_run : state -> prog -> event -> Prop :=
  | o_ask_step s q k : occurs_run s (Ask q k) (Did (SAsk q) s)
  | o_ask_in s q k e : occurs_asked s q e -> occurs_run s (Ask q k) e
  | o_ask_after s q k r s1 e : asked s q (Gives r) s1 -> occurs_run s1 (k r) e -> occurs_run s (Ask q k) e
  | o_tell_step s f v k : occurs_run s (Tell f v k) (Did (STell f v) s)
  | o_tell_wake s f v k s1 e :
      may_tell s f = true -> tell_fact improve s (fact_code f) v = Some s1 -> occurs_wake s1 (woken s1 (fact_code f)) e ->
      occurs_run s (Tell f v k) e
  | o_tell_after s f v k s1 s2 e :
      may_tell s f = true -> tell_fact improve s (fact_code f) v = Some s1 ->
      wake s1 (woken s1 (fact_code f)) (Gives (Ok 0)) s2 -> occurs_run s2 k e -> occurs_run s (Tell f v k) e
  | o_check_step s q us a k : occurs_run s (Check q us a k) (Did (SCheck q us) s)
  | o_check_in s q us a k e : occurs_checked s q us a e -> occurs_run s (Check q us a k) e
  | o_check_after s q us a k s1 e : checked s q us a (Gives (Ok 0)) s1 -> occurs_run s1 k e -> occurs_run s (Check q us a k) e
  | o_put_step s p b k : occurs_run s (Put p b k) (Did (SPut p) s)
  | o_put_body s p b k s0 e : enter p s = Some s0 -> occurs_run s0 b e -> occurs_run s (Put p b k) e
  | o_put_after s p b k s0 r s1 e :
      enter p s = Some s0 -> run s0 b (Gives r) s1 -> occurs_run (restore s s1) (k r) e -> occurs_run s (Put p b k) e
  | o_put_refused s p b k e : enter p s = None -> occurs_run s (k (Refused put_refused)) e -> occurs_run s (Put p b k) e
  | o_attempt_step s b k : occurs_run s (Attempt b k) (Did SAttempt s)
  | o_attempt_body s b k e : occurs_run (set_aside s) b e -> occurs_run s (Attempt b k) e
  | o_attempt_wake s b k v s1 e :
      run (set_aside s) b (Gives (Ok v)) s1 -> waiting s1 = [] -> occurs_wake (rejoined s s1) (waiting s) e -> occurs_run s (Attempt b k) e
  | o_attempt_ok s b k v s1 s2 e :
      run (set_aside s) b (Gives (Ok v)) s1 -> waiting s1 = [] -> wake (rejoined s s1) (waiting s) (Gives (Ok 0)) s2 ->
      occurs_run s2 (k (Ok v)) e -> occurs_run s (Attempt b k) e
  | o_attempt_refused s b k d s1 e :
      run (set_aside s) b (Gives (Refused d)) s1 -> waiting s1 = [] ->
      occurs_run (undo s (rejoined s s1)) (k (Refused d)) e -> occurs_run s (Attempt b k) e
  | o_attempt_conflict s b k d s1 e :
      run (set_aside s) b (Stops (Conflict d)) s1 ->
      occurs_run (undo s (rejoined s s1)) (k (Refused d)) e -> occurs_run s (Attempt b k) e
with occurs_asked : state -> question -> event -> Prop :=
  | o_asked_rounds s q us v e :
      view_of (scope s) us = Some v -> find (open s) (key_of q v) = None ->
      occurs_rounds (viewed s v) q (assumed (declare q)) e -> occurs_asked s (Ruled q us) e
with occurs_rounds : state -> nat -> option nat -> event -> Prop :=
  | o_rounds_choice s q a : occurs_rounds s q a (Chose q s)
  | o_rounds_in s q a e : occurs_run (opened (key_of q (scope s)) a s) (rule (sealed_facts final s) q) e -> occurs_rounds s q a e
  | o_rounds_again s q x v s1 y e :
      run (opened (key_of q (scope s)) (Some x) s) (rule (sealed_facts final s) q) (Gives (Ok v)) s1 ->
      join_of (declare q) x v = Some y -> y <> x -> kept_inside (key_of q (scope s)) (open s) (waiting s1) = None ->
      occurs_rounds s q (Some y) e -> occurs_rounds s q (Some x) e
with occurs_checked : state -> nat -> list nat -> nat -> event -> Prop :=
  | o_checked_step s q us a : occurs_checked s q us a (Did (SAsk (Ruled q us)) s)
  | o_checked_in s q us a e : occurs_asked s (Ruled q us) e -> occurs_checked s q us a e
with occurs_wake : state -> list pending -> event -> Prop :=
  | o_wake_in s c cs e :
      occurs_checked (rescope s c) (of_question c) (of_uses c) (told_answer c) e -> occurs_wake s (c :: cs) e
  | o_wake_after s c cs r s1 e :
      checked (rescope s c) (of_question c) (of_uses c) (told_answer c) (Gives r) s1 ->
      occurs_wake (back s s1) cs e -> occurs_wake s (c :: cs) e.

End Occurs.

Section Two.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variables rule1 rule2 : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.
Variable allowed : step -> Prop.

Local Abbreviation run1 := (run improve final rule1 declare).
Local Abbreviation run2 := (run improve final rule2 declare).
Local Abbreviation asked2 := (asked improve final rule2 declare).
Local Abbreviation rounds2 := (rounds improve final rule2 declare).
Local Abbreviation checked2 := (checked improve final rule2 declare).
Local Abbreviation wake2 := (wake improve final rule2 declare).

Variable R : state -> state -> Prop.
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
Hypothesis R_viewed : forall s t v, R s t -> R (viewed s v) (viewed t v).
Hypothesis R_open : forall s t q us v, R s t -> allowed (SAsk (Ruled q us)) -> view_of (scope s) us = Some v ->
  find (open s) (key_of q v) = find (open t) (key_of q v).
Hypothesis R_opened : forall s t k a, R s t -> scope s = scope t -> R (opened k a s) (opened k a t).
Hypothesis R_closed : forall s t s1 t1, R s t -> R s1 t1 -> R (closed s s1) (closed t t1).
Hypothesis R_keep : forall s t q us a f,
  R s t -> allowed (SAsk (Ruled q us)) ->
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
  of_uses c' = of_uses c.
Hypothesis R_set_aside : forall s t, R s t -> R (set_aside s) (set_aside t).
Hypothesis R_rejoined : forall s t s1 t1, R s t -> R s1 t1 -> R (rejoined s s1) (rejoined t t1).
Hypothesis RP_on : forall c c', RP c c' -> on c' = on c.

(* What the run under the first map must meet at each event. *)
Definition good (e : event) :=
  match e with
  | Did st _ => allowed st
  | Chose q s => forall t, R s t -> scope s = scope t -> rule1 (sealed_facts final s) q = rule2 (sealed_facts final t) q
  end.

Local Abbreviation O1 := (occurs_run improve final rule1 declare).
Local Abbreviation A1 := (occurs_asked improve final rule1 declare).
Local Abbreviation N1 := (occurs_rounds improve final rule1 declare).
Local Abbreviation C1 := (occurs_checked improve final rule1 declare).
Local Abbreviation W1 := (occurs_wake improve final rule1 declare).

Theorem simulate_two :
  forall s p o s1, run1 s p o s1 -> (forall e, O1 s p e -> good e) ->
  forall t, R s t -> exists t1, run2 t p o t1 /\ R s1 t1.
Proof.
  apply (run_ind5 improve final rule1 declare
    (fun s p o s1 _ => (forall e, O1 s p e -> good e) -> forall t, R s t -> exists t1, run2 t p o t1 /\ R s1 t1)
    (fun s q o s1 _ => (forall e, A1 s q e -> good e) -> allowed (SAsk q) -> forall t, R s t -> exists t1, asked2 t q o t1 /\ R s1 t1)
    (fun s q a o s1 _ => (forall e, N1 s q a e -> good e) -> forall t, R s t -> scope s = scope t ->
       exists t1, rounds2 t q a o t1 /\ R s1 t1)
    (fun s q us a o s1 _ => (forall e, C1 s q us a e -> good e) -> forall t, R s t -> exists t1, checked2 t q us a o t1 /\ R s1 t1)
    (fun s cs o s1 _ => (forall e, W1 s cs e -> good e) -> forall t cs', R s t -> Forall2 RP cs cs' ->
       exists t1, wake2 t cs' o t1 /\ R s1 t1)).
  (* run *)
  - intros s r G t A. exists t. split; [constructor | auto].
  - intros s q k r s1 o s2 Ha IH1 _ IH2 G t A.
    destruct (IH1 (fun e E => G e (o_ask_in _ _ _ _ _ _ _ _ E)) (G _ (o_ask_step _ _ _ _ _ _ _)) t A) as [t1 [Run1 Rel1]].
    destruct (IH2 (fun e E => G e (o_ask_after _ _ _ _ _ _ _ _ _ _ Ha E)) t1 Rel1) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply run_ask; eauto | auto].
  - intros s q k t0 s1 _ IH G t A.
    destruct (IH (fun e E => G e (o_ask_in _ _ _ _ _ _ _ _ E)) (G _ (o_ask_step _ _ _ _ _ _ _)) t A) as [t1 [Run1 Rel1]].
    exists t1. split; [eapply run_ask_stops; eauto | auto].
  - intros s f v k s1 s2 o s3 M e Hw IH1 _ IH2 G t A.
    pose proof (R_may_tell s t f v A (G _ (o_tell_step _ _ _ _ _ _ _ _))) as Mt. rewrite M in Mt.
    pose proof (R_tell s t f v A (G _ (o_tell_step _ _ _ _ _ _ _ _))) as T. rewrite e in T.
    destruct (tell_fact improve t (fact_code f) v) as [t1|] eqn:et; [|contradiction].
    destruct (IH1 (fun e' E => G e' (o_tell_wake _ _ _ _ _ _ _ _ _ _ M e E)) t1 _ T (R_woken _ _ (fact_code f) T)) as [t2 [Run2 Rel2]].
    destruct (IH2 (fun e' E => G e' (o_tell_after _ _ _ _ _ _ _ _ _ _ _ M e Hw E)) t2 Rel2) as [t3 [Run3 Rel3]].
    exists t3. split; [eapply run_tell; eauto | auto].
  - intros s f v k s1 d s2 M e Hw IH1 G t A.
    pose proof (R_may_tell s t f v A (G _ (o_tell_step _ _ _ _ _ _ _ _))) as Mt. rewrite M in Mt.
    pose proof (R_tell s t f v A (G _ (o_tell_step _ _ _ _ _ _ _ _))) as T. rewrite e in T.
    destruct (tell_fact improve t (fact_code f) v) as [t1|] eqn:et; [|contradiction].
    destruct (IH1 (fun e' E => G e' (o_tell_wake _ _ _ _ _ _ _ _ _ _ M e E)) t1 _ T (R_woken _ _ (fact_code f) T)) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply run_tell_wakes_refused; eauto | auto].
  - intros s f v k M e G t A.
    pose proof (R_may_tell s t f v A (G _ (o_tell_step _ _ _ _ _ _ _ _))) as Mt. rewrite M in Mt.
    pose proof (R_tell s t f v A (G _ (o_tell_step _ _ _ _ _ _ _ _))) as T. rewrite e in T.
    destruct (tell_fact improve t (fact_code f) v) as [t1|] eqn:et; [contradiction|].
    exists t. split; [eapply run_tell_refused; eauto | auto].
  - intros s f v k M G t A.
    pose proof (R_may_tell s t f v A (G _ (o_tell_step _ _ _ _ _ _ _ _))) as Mt. rewrite M in Mt.
    exists t. split; [eapply run_tell_not_its_block; eauto | auto].
  - intros s q us a k s1 o s2 Hc IH1 _ IH2 G t A.
    destruct (IH1 (fun e E => G e (o_check_in _ _ _ _ _ _ _ _ _ _ E)) t A) as [t1 [Run1 Rel1]].
    destruct (IH2 (fun e E => G e (o_check_after _ _ _ _ _ _ _ _ _ _ _ Hc E)) t1 Rel1) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply run_check; eauto | auto].
  - intros s q us a k d s1 _ IH1 G t A.
    destruct (IH1 (fun e E => G e (o_check_in _ _ _ _ _ _ _ _ _ _ E)) t A) as [t1 [Run1 Rel1]].
    exists t1. split; [eapply run_check_refused; eauto | auto].
  - intros s q us a k t0 s1 _ IH G t A.
    destruct (IH (fun e E => G e (o_check_in _ _ _ _ _ _ _ _ _ _ E)) t A) as [t1 [Run1 Rel1]].
    exists t1. split; [eapply run_check_stops; eauto | auto].
  - intros s p body k s0 r s1 o s2 e Hb IH1 _ IH2 G t A.
    pose proof (R_enter s t p A (G _ (o_put_step _ _ _ _ _ _ _ _))) as T. rewrite e in T.
    destruct (enter p t) as [t0|] eqn:et; [|contradiction].
    destruct (IH1 (fun e' E => G e' (o_put_body _ _ _ _ _ _ _ _ _ _ e E)) t0 T) as [t1 [Run1 Rel1]].
    destruct (IH2 (fun e' E => G e' (o_put_after _ _ _ _ _ _ _ _ _ _ _ _ e Hb E)) _ (R_restore _ _ _ _ A Rel1)) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply run_put; eauto | auto].
  - intros s p body k s0 t0 s1 e _ IH G t A.
    pose proof (R_enter s t p A (G _ (o_put_step _ _ _ _ _ _ _ _))) as T. rewrite e in T.
    destruct (enter p t) as [t2|] eqn:et; [|contradiction].
    destruct (IH (fun e' E => G e' (o_put_body _ _ _ _ _ _ _ _ _ _ e E)) t2 T) as [t1 [Run1 Rel1]].
    exists (restore t t1). split; [eapply run_put_stops; eauto | apply R_restore; auto].
  - intros s p body k o s2 e _ IH G t A.
    pose proof (R_enter s t p A (G _ (o_put_step _ _ _ _ _ _ _ _))) as T. rewrite e in T.
    destruct (enter p t) as [t0|] eqn:et; [contradiction|].
    destruct (IH (fun e' E => G e' (o_put_refused _ _ _ _ _ _ _ _ _ e E)) t A) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply run_put_refused; eauto | auto].
  - intros s body k v s1 s2 o s3 Hb IH1 W Hw IH2 _ IH3 G t A.
    destruct (IH1 (fun e E => G e (o_attempt_body _ _ _ _ _ _ _ _ E)) _ (R_set_aside _ _ A)) as [t1 [Run1 Rel1]].
    pose proof (R_waiting _ _ Rel1) as Wt. rewrite W in Wt. inversion Wt as [Wt1|]; clear Wt.
    destruct (IH2 (fun e E => G e (o_attempt_wake _ _ _ _ _ _ _ _ _ _ Hb W E)) _ _ (R_rejoined _ _ _ _ A Rel1) (R_waiting _ _ A)) as [t2 [Run2 Rel2]].
    destruct (IH3 (fun e E => G e (o_attempt_ok _ _ _ _ _ _ _ _ _ _ _ Hb W Hw E)) t2 Rel2) as [t3 [Run3 Rel3]].
    exists t3. split; [eapply run_attempt_ok; eauto | auto].
  - intros s body k v s1 d s2 Hb IH1 W Hw IH2 G t A.
    destruct (IH1 (fun e E => G e (o_attempt_body _ _ _ _ _ _ _ _ E)) _ (R_set_aside _ _ A)) as [t1 [Run1 Rel1]].
    pose proof (R_waiting _ _ Rel1) as Wt. rewrite W in Wt. inversion Wt as [Wt1|]; clear Wt.
    destruct (IH2 (fun e E => G e (o_attempt_wake _ _ _ _ _ _ _ _ _ _ Hb W E)) _ _ (R_rejoined _ _ _ _ A Rel1) (R_waiting _ _ A)) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply run_attempt_wakes_conflict; eauto | auto].
  - intros s body k r s1 c cs Hb IH1 W G t A.
    destruct (IH1 (fun e E => G e (o_attempt_body _ _ _ _ _ _ _ _ E)) _ (R_set_aside _ _ A)) as [t1 [Run1 Rel1]].
    pose proof (R_waiting _ _ Rel1) as Wt. rewrite W in Wt.
    destruct (waiting t1) as [|c' cs'] eqn:Wt1; inversion Wt as [|? ? ? ? Pc]; subst.
    exists (undo t (rejoined t t1)). rewrite <- (RP_on _ _ Pc). split; [eapply run_attempt_unsettled; eauto |].
    rewrite (undo_set_aside improve final rule1 declare _ _ _ _ Hb), (undo_set_aside improve final rule2 declare _ _ _ _ Run1). apply R_undo; auto.
  - intros s body k d s1 o s2 Hb IH1 W _ IH2 G t A.
    destruct (IH1 (fun e E => G e (o_attempt_body _ _ _ _ _ _ _ _ E)) _ (R_set_aside _ _ A)) as [t1 [Run1 Rel1]].
    pose proof (R_waiting _ _ Rel1) as Wt. rewrite W in Wt. inversion Wt as [Wt1|]; clear Wt.
    pose proof (R_undo _ _ _ _ A Rel1) as U.
    rewrite <- (undo_set_aside improve final rule1 declare _ _ _ _ Hb), <- (undo_set_aside improve final rule2 declare _ _ _ _ Run1) in U.
    destruct (IH2 (fun e E => G e (o_attempt_refused _ _ _ _ _ _ _ _ _ _ Hb W E)) _ U) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply run_attempt_refused; eauto | auto].
  - intros s body k d s1 o s2 Hb IH1 _ IH2 G t A.
    destruct (IH1 (fun e E => G e (o_attempt_body _ _ _ _ _ _ _ _ E)) _ (R_set_aside _ _ A)) as [t1 [Run1 Rel1]].
    pose proof (R_undo _ _ _ _ A Rel1) as U.
    rewrite <- (undo_set_aside improve final rule1 declare _ _ _ _ Hb), <- (undo_set_aside improve final rule2 declare _ _ _ _ Run1) in U.
    destruct (IH2 (fun e E => G e (o_attempt_conflict _ _ _ _ _ _ _ _ _ _ Hb E)) _ U) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply run_attempt_conflict; eauto | auto].
  - intros s body k t0 s1 Hb IH Nc G t A.
    destruct (IH (fun e E => G e (o_attempt_body _ _ _ _ _ _ _ _ E)) _ (R_set_aside _ _ A)) as [t1 [Run1 Rel1]].
    exists (undo t (rejoined t t1)). split; [eapply run_attempt_stops; eauto |].
    rewrite (undo_set_aside improve final rule1 declare _ _ _ _ Hb), (undo_set_aside improve final rule2 declare _ _ _ _ Run1). apply R_undo; auto.
  (* asked *)
  - intros s q o s1 e G P t A. destruct (R_reading s t q o s1 A P e) as [t1 [e1 Rel1]].
    exists t1. split; [apply asked_here; auto | auto].
  - intros s q us v r s1 Vs n Hr IH Ks G P t A.
    pose proof (R_view s t q us A P) as Vt. rewrite Vs in Vt. symmetry in Vt.
    assert (n' : find (open t) (key_of q v) = None) by (rewrite <- (R_open s t q us v A P Vs); auto).
    destruct (IH (fun e E => G e (o_asked_rounds _ _ _ _ _ _ _ _ _ Vs n E)) (viewed t v) (R_viewed _ _ v A) eq_refl) as [t1 [Run1 Rel1]].
    exists (if refused r then undo t (closed t t1) else closed t t1). split.
    { eapply asked_ruled; eauto. intros Rr. pose proof (R_kept_inside _ _ _ _ (key_of q v) (R_viewed _ _ v A) Rel1) as K. simpl in K. rewrite (Ks Rr) in K.
      destruct (kept_inside (key_of q v) (open t) (waiting t1)); [contradiction | auto]. }
    destruct (refused r); [| apply R_closed; auto].
    rewrite (undo_closed_rounds improve final rule1 declare _ _ _ _ _ _ Hr), (undo_closed_rounds improve final rule2 declare _ _ _ _ _ _ Run1).
    exact (R_undo _ _ _ _ A (R_closed _ _ _ _ A Rel1)).
  - intros s q us v d s1 c Vs n Hr IH Kc G P t A.
    pose proof (R_view s t q us A P) as Vt. rewrite Vs in Vt. symmetry in Vt.
    assert (n' : find (open t) (key_of q v) = None) by (rewrite <- (R_open s t q us v A P Vs); auto).
    destruct (IH (fun e E => G e (o_asked_rounds _ _ _ _ _ _ _ _ _ Vs n E)) (viewed t v) (R_viewed _ _ v A) eq_refl) as [t1 [Run1 Rel1]].
    pose proof (R_kept_inside _ _ _ _ (key_of q v) (R_viewed _ _ v A) Rel1) as K. simpl in K. rewrite Kc in K.
    destruct (kept_inside (key_of q v) (open t) (waiting t1)) as [c'|] eqn:Kt; [| contradiction].
    exists (undo t (closed t t1)). rewrite <- (RP_on _ _ K). split; [eapply asked_ruled_unsettled; eauto |].
    rewrite (undo_closed_rounds improve final rule1 declare _ _ _ _ _ _ Hr), (undo_closed_rounds improve final rule2 declare _ _ _ _ _ _ Run1).
    exact (R_undo _ _ _ _ A (R_closed _ _ _ _ A Rel1)).
  - intros s q us v t0 s1 Vs n Hr IH G P t A.
    pose proof (R_view s t q us A P) as Vt. rewrite Vs in Vt. symmetry in Vt.
    assert (n' : find (open t) (key_of q v) = None) by (rewrite <- (R_open s t q us v A P Vs); auto).
    destruct (IH (fun e E => G e (o_asked_rounds _ _ _ _ _ _ _ _ _ Vs n E)) (viewed t v) (R_viewed _ _ v A) eq_refl) as [t1 [Run1 Rel1]].
    exists (undo t (closed t t1)). split; [eapply asked_ruled_stops; eauto |].
    rewrite (undo_closed_rounds improve final rule1 declare _ _ _ _ _ _ Hr), (undo_closed_rounds improve final rule2 declare _ _ _ _ _ _ Run1).
    exact (R_undo _ _ _ _ A (R_closed _ _ _ _ A Rel1)).
  - intros s q us v a Vs e G P t A. pose proof (R_view s t q us A P) as Vt. rewrite Vs in Vt. symmetry in Vt.
    exists (with_place t (advance (place t))).
    split; [eapply asked_cycle; eauto; rewrite <- (R_open s t q us v A P Vs); auto | exact (R_undo _ _ _ _ A (R_closed _ _ _ _ A A))].
  - intros s q us v Vs e G P t A. pose proof (R_view s t q us A P) as Vt. rewrite Vs in Vt. symmetry in Vt.
    exists (with_place t (advance (place t))).
    split; [eapply asked_cycle_refused; eauto; rewrite <- (R_open s t q us v A P Vs); auto | exact (R_undo _ _ _ _ A (R_closed _ _ _ _ A A))].
  - intros s q us Vs G P t A. pose proof (R_view s t q us A P) as Vt. rewrite Vs in Vt. symmetry in Vt.
    exists (with_place t (advance (place t))). split; [apply asked_no_view; auto | exact (R_undo _ _ _ _ A (R_closed _ _ _ _ A A))].
  (* rounds *)
  - intros s q a r s1 H IH M G t A Sc.
    pose proof (G _ (o_rounds_choice _ _ _ _ _ _ _)) t A Sc as Eq. simpl in Eq.
    destruct (IH (fun e E => G e (o_rounds_in _ _ _ _ _ _ _ _ E)) _ (R_opened _ _ _ a A Sc)) as [t1 [Run1 Rel1]].
    rewrite Eq in Run1. exists t1. split; [rewrite Sc in *; apply rounds_found; auto | auto].
  - intros s q x v s1 y o s2 H IH J N Ks _ IH2 G t A Sc.
    pose proof (G _ (o_rounds_choice _ _ _ _ _ _ _)) t A Sc as Eq. simpl in Eq.
    destruct (IH (fun e E => G e (o_rounds_in _ _ _ _ _ _ _ _ E)) _ (R_opened _ _ _ (Some x) A Sc)) as [t1 [Run1 Rel1]].
    pose proof (R_kept_inside _ _ _ _ (key_of q (scope s)) A Rel1) as K. rewrite Ks in K.
    destruct (kept_inside (key_of q (scope s)) (open t) (waiting t1)) eqn:Kt; [contradiction |].
    destruct (IH2 (fun e E => G e (o_rounds_again _ _ _ _ _ _ _ _ _ _ _ H J N Ks E)) t A Sc) as [t2 [Run2 Rel2]].
    rewrite Eq in Run1. exists t2. split; [rewrite Sc in *; eapply rounds_again; eauto | auto].
  - intros s q x v s1 y c H IH J N Kc G t A Sc.
    pose proof (G _ (o_rounds_choice _ _ _ _ _ _ _)) t A Sc as Eq. simpl in Eq.
    destruct (IH (fun e E => G e (o_rounds_in _ _ _ _ _ _ _ _ E)) _ (R_opened _ _ _ (Some x) A Sc)) as [t1 [Run1 Rel1]].
    pose proof (R_kept_inside _ _ _ _ (key_of q (scope s)) A Rel1) as K. rewrite Kc in K.
    destruct (kept_inside (key_of q (scope s)) (open t) (waiting t1)) as [c'|] eqn:Kt; [| contradiction].
    rewrite Eq in Run1. exists t1. rewrite <- (RP_on _ _ K). split; [rewrite Sc in *; eapply rounds_unsettled; eauto | auto].
  - intros s q a t0 s1 H IH G t A Sc.
    pose proof (G _ (o_rounds_choice _ _ _ _ _ _ _)) t A Sc as Eq. simpl in Eq.
    destruct (IH (fun e E => G e (o_rounds_in _ _ _ _ _ _ _ _ E)) _ (R_opened _ _ _ a A Sc)) as [t1 [Run1 Rel1]].
    rewrite Eq in Run1. exists t1. split; [rewrite Sc in *; apply rounds_stops; auto | auto].
  (* checked *)
  - intros s q us a b s1 _ IH G t A.
    destruct (IH (fun e E => G e (o_checked_in _ _ _ _ _ _ _ _ _ E)) (G _ (o_checked_step _ _ _ _ _ _ _ _)) t A) as [t1 [Run1 Rel1]].
    exists t1. split; [apply checked_now; auto | auto].
  - intros s q us a d s1 _ IH G t A.
    destruct (IH (fun e E => G e (o_checked_in _ _ _ _ _ _ _ _ _ E)) (G _ (o_checked_step _ _ _ _ _ _ _ _)) t A) as [t1 [Run1 Rel1]].
    exists t1. split; [apply checked_refused; auto | auto].
  - intros s q us a f s1 _ IH G t A.
    destruct (IH (fun e E => G e (o_checked_in _ _ _ _ _ _ _ _ _ E)) (G _ (o_checked_step _ _ _ _ _ _ _ _)) t A) as [t1 [Run1 Rel1]].
    exists (keep (with_place t (advance (place t))) (Pending q a f (scope t) (forces t) (open t) us (place t))).
    split; [eapply checked_kept; eauto | apply R_keep; auto].
    apply (G _ (o_checked_step _ _ _ _ _ _ _ _)).
  - intros s q us a d s1 _ IH G t A.
    destruct (IH (fun e E => G e (o_checked_in _ _ _ _ _ _ _ _ _ E)) (G _ (o_checked_step _ _ _ _ _ _ _ _)) t A) as [t1 [Run1 Rel1]].
    exists t1. split; [eapply checked_conflict; eauto | auto].
  - intros s q us a s1 _ IH G t A.
    destruct (IH (fun e E => G e (o_checked_in _ _ _ _ _ _ _ _ _ E)) (G _ (o_checked_step _ _ _ _ _ _ _ _)) t A) as [t1 [Run1 Rel1]].
    exists t1. split; [eapply checked_bounded; eauto | auto].
  (* wake *)
  - intros s G t cs' A L. inversion L; subst. exists t. split; [apply wake_none | auto].
  - intros s c cs s1 o s2 Hc IH1 _ IH2 G t cs' A L. inversion L as [|? c' ? cs'' P Ls]; subst.
    destruct (R_rescope _ _ _ _ A P) as [A' [Q [T' U]]].
    destruct (IH1 (fun e E => G e (o_wake_in _ _ _ _ _ _ _ _ E)) _ A') as [t1 [Run1 Rel1]].
    destruct (IH2 (fun e E => G e (o_wake_after _ _ _ _ _ _ _ _ _ _ Hc E)) _ _ (R_back _ _ _ _ A Rel1) Ls) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply wake_some; [rewrite Q, T', U; eauto | eauto] | auto].
  - intros s c cs d s1 o s2 Hc IH1 _ IH2 G t cs' A L. inversion L as [|? c' ? cs'' P Ls]; subst.
    destruct (R_rescope _ _ _ _ A P) as [A' [Q [T' U]]].
    destruct (IH1 (fun e E => G e (o_wake_in _ _ _ _ _ _ _ _ E)) _ A') as [t1 [Run1 Rel1]].
    destruct (IH2 (fun e E => G e (o_wake_after _ _ _ _ _ _ _ _ _ _ Hc E)) _ _ (R_back _ _ _ _ A Rel1) Ls) as [t2 [Run2 Rel2]].
    exists t2. split; [eapply wake_refused; [rewrite Q, T', U; eauto | eauto] | auto].
Qed.

End Two.

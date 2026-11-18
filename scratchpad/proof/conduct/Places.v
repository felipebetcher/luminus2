(* A block's run does not depend on where the conductor stood when it asked
   the block, over the design (5d8cb4f0).

   A place is the steps taken, innermost first, then the places of the
   asks above. The outermost steps are those of whoever asked the block's
   question: the conductor's position in its order. A hole is named by
   its place inside the block (`firstn (length keys) place`), a name by
   the keys and the innermost step: neither sees the outer steps. So:

   - `moved_same_run`: two states that differ only in the steps outside
     the questions open (and, for each check kept, in the steps outside
     the questions open where it was kept) run alike: the same outcome,
     the same facts, and again states that differ only so.

   With it, a block asked by the conductor at any position does the same
   (`Ends.v`). *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore DSimulate Locality.
Import ListNotations.

Section Places.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable rule : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.
Hypothesis rule_ext : forall g g' q, (forall f, g f = g' f) -> rule g q = rule g' q.

Local Abbreviation run := (run improve final rule declare).
Local Abbreviation asked := (asked improve final rule declare).
Local Abbreviation rounds := (rounds improve final rule declare).
Local Abbreviation checked := (checked improve final rule declare).
Local Abbreviation wake := (wake improve final rule declare).

(* Two places alike inside n questions. *)
Definition inside_alike (n : nat) (p p' : list nat) := firstn n p = firstn n p' /\ length p = length p'.

Definition pending_moved (c c' : pending) :=
  of_question c' = of_question c /\ told_answer c' = told_answer c /\ on c' = on c /\
  at_scope c' = at_scope c /\ at_forces c' = at_forces c /\ at_open c' = at_open c /\ of_uses c' = of_uses c /\
  1 <= length (at_open c) /\ inside_alike (length (at_open c)) (at_place c) (at_place c').

Definition moved (s t : state) :=
  facts t = facts s /\ scope t = scope s /\ forces t = forces s /\ open t = open s /\
  1 <= length (open s) /\ inside_alike (length (open s)) (place s) (place t) /\
  Forall2 pending_moved (waiting s) (waiting t).

Ltac open_moved A := let X := fresh "X" in
  pose proof A as X; unfold moved in X; destruct X as (Mf & Ms & Mfo & Mo & Ml & Mp & Mw).

Lemma inside_alike_advance n p p' : 1 <= n -> inside_alike n p p' -> inside_alike n (advance p) (advance p').
Proof.
  intros L [F E]. destruct p as [|h t], p' as [|h' t']; simpl in *; try discriminate; [split; auto |].
  destruct n as [|n]; [lia |]. simpl in F. inversion F; subst. split; [simpl; f_equal; auto | auto].
Qed.

Lemma inside_alike_push n p p' : inside_alike n p p' -> inside_alike (S n) (0 :: p) (0 :: p').
Proof. intros [F E]. split; [simpl; f_equal; auto | simpl; auto]. Qed.

Lemma here_alike n p p' : 1 <= n -> inside_alike n p p' -> here p = here p'.
Proof.
  intros L [F E]. destruct p as [|h t], p' as [|h' t']; simpl in *; try discriminate; auto.
  destruct n as [|n]; [lia |]. simpl in F. inversion F. auto.
Qed.

Lemma mk_moved s t :
  facts t = facts s -> scope t = scope s -> forces t = forces s -> open t = open s ->
  1 <= length (open s) -> inside_alike (length (open s)) (place s) (place t) ->
  Forall2 pending_moved (waiting s) (waiting t) -> moved s t.
Proof. intros; unfold moved; auto 10. Qed.

Lemma moved_with_place s t : moved s t -> moved (with_place s (advance (place s))) (with_place t (advance (place t))).
Proof. intros A. open_moved A. apply mk_moved; simpl; auto. apply inside_alike_advance; auto. Qed.

Lemma moved_back s t s1 t1 : moved s t -> moved s1 t1 -> moved (back s s1) (back t t1).
Proof.
  intros A B. open_moved A. destruct B as (Bf & _ & _ & _ & _ & _ & Bw). apply mk_moved; simpl; auto.
Qed.

Lemma moved_viewed s t v : moved s t -> moved (viewed s v) (viewed t v).
Proof. intros A. open_moved A. apply mk_moved; simpl; auto. Qed.

Lemma moved_opened s t k a : moved s t -> moved (opened k a s) (opened k a t).
Proof.
  intros A. open_moved A. apply mk_moved; simpl; try congruence; first [lia | apply inside_alike_push; auto | auto].
Qed.

Lemma moved_closed s t s1 t1 : moved s t -> moved s1 t1 -> moved (closed s s1) (closed t t1).
Proof.
  intros A B. open_moved A. destruct B as (Bf & _ & Bfo & _ & _ & _ & Bw).
  apply mk_moved; simpl; auto. apply inside_alike_advance; auto.
Qed.

Lemma moved_set_aside s t : moved s t -> moved (set_aside s) (set_aside t).
Proof. intros A. open_moved A. apply mk_moved; simpl; auto. Qed.

Lemma moved_rejoined s t s1 t1 : moved s t -> moved s1 t1 -> moved (rejoined s s1) (rejoined t t1).
Proof.
  intros A B. open_moved A. destruct B as (Bf & Bs & Bfo & Bo & Bl & Bp & Bw). apply mk_moved; simpl; auto.
Qed.

Lemma moved_restore s t s1 t1 : moved s t -> moved s1 t1 -> open s1 = open s ->
  moved (restore s s1) (restore t t1).
Proof.
  intros A B E. open_moved A. destruct B as (Bf & Bs & Bfo & Bo & Bl & Bp & Bw).
  apply mk_moved; simpl; auto. rewrite <- E. auto.
Qed.

(* Taking back to s, at the place a run from s reached. *)
Lemma moved_undo s t s1 t1 : moved s t -> moved s1 t1 -> open s1 = open s ->
  moved (with_place s (place s1)) (with_place t (place t1)).
Proof.
  intros A B E. open_moved A. destruct B as (Bf & Bs & Bfo & Bo & Bl & Bp & Bw).
  apply mk_moved; simpl; auto. rewrite <- E. auto.
Qed.

Lemma moved_keep s t q a f us : moved s t ->
  moved (keep (with_place s (advance (place s))) (Pending q a f (scope s) (forces s) (open s) us (place s)))
        (keep (with_place t (advance (place t))) (Pending q a f (scope t) (forces t) (open t) us (place t))).
Proof.
  intros A. open_moved A. apply mk_moved; simpl; auto; [apply inside_alike_advance; auto |].
  constructor; auto. unfold pending_moved; simpl. rewrite Ms, Mfo, Mo. auto 10.
Qed.

Lemma remove_moved c c' l l' : pending_moved c c' -> Forall2 pending_moved l l' ->
  Forall2 pending_moved (remove_one c l) (remove_one c' l').
Proof.
  intros C. induction 1 as [|x x' l l' X L IH]; simpl; [constructor |].
  pose proof C as (Q & T & O & _). pose proof X as (Qx & Tx & Ox & _).
  rewrite Q, T, O, Qx, Tx, Ox. destruct (andb _ _); [auto | constructor; auto].
Qed.

Lemma moved_rescope s t c c' : moved s t -> pending_moved c c' -> moved (rescope s c) (rescope t c').
Proof.
  intros A C. open_moved A. pose proof C as (Q & T & O & Sc & Fc & Oc & U & L & P).
  apply mk_moved; simpl; auto; try (rewrite Oc; auto); apply remove_moved; auto.
Qed.

Lemma woken_moved s t f : moved s t -> Forall2 pending_moved (woken s f) (woken t f).
Proof.
  intros A. open_moved A. unfold woken. clear -Mw. induction Mw as [|x x' l l' X L IH]; simpl; [constructor |].
  pose proof X as (_ & _ & O & _). rewrite O. destruct (Nat.eqb (on x) f); auto.
Qed.

Lemma waiting_moved s t : moved s t -> Forall2 pending_moved (waiting s) (waiting t).
Proof. intros A. open_moved A. auto. Qed.

Lemma kept_inside_moved k o l l' : Forall2 pending_moved l l' ->
  match kept_inside k o l, kept_inside k o l' with
  | None, None => True | Some c, Some c' => pending_moved c c' | _, _ => False end.
Proof.
  induction 1 as [|x x' l l' X L IH]; simpl; auto.
  pose proof X as (_ & _ & _ & _ & _ & Oc & _).
  assert (I : inside k o x' = inside k o x) by (unfold inside; rewrite Oc; auto).
  rewrite I. destruct (inside k o x); auto.
Qed.

Lemma moved_reading s t q o s1 :
  moved s t -> reading improve final s q = Some (o, s1) -> exists t1, reading improve final t q = Some (o, t1) /\ moved s1 t1.
Proof.
  intros A e. pose proof A as A'. open_moved A.
  destruct q; simpl in e |- *; try discriminate; injection e as e1 e2; subst o s1; unfold entry; rewrite ?Mf, ?Ms, ?Mfo, ?Mo.
  all: try (eexists; split; [reflexivity | exact A']).
  unfold maker. rewrite ?Mo.
  assert (Nm : cell_name kind (map fst (open s)) (place t) = cell_name kind (map fst (open s)) (place s)).
  { unfold cell_name. destruct kind.
    - rewrite length_map. destruct Mp as [F _]. rewrite F. auto.
    - rewrite (here_alike _ _ _ Ml Mp). auto. }
  rewrite Nm. eexists. split; [reflexivity |]. apply moved_with_place. auto.
Qed.

Lemma moved_tell s t f v : moved s t ->
  match tell_fact improve s f v, tell_fact improve t f v with
  | Some s1, Some t1 => moved s1 t1 | None, None => True | _, _ => False end.
Proof.
  intros A. pose proof A as A'. open_moved A. unfold tell_fact. rewrite Mf.
  destruct (find (facts s) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|]; auto;
    apply mk_moved; simpl; auto; congruence.
Qed.

Lemma moved_enter s t p : moved s t ->
  match enter p s, enter p t with Some s1, Some t1 => moved s1 t1 | None, None => True | _, _ => False end.
Proof.
  intros A. pose proof A as A'. open_moved A. destruct p; simpl.
  - apply mk_moved; simpl; auto; congruence.
  - apply mk_moved; simpl; auto; congruence.
  - rewrite Ms. destruct (nth_error (scope s) level) as [[ty d [k|]]|]; auto.
    apply mk_moved; simpl; auto; congruence.
  - apply mk_moved; simpl; auto; congruence.
Qed.



Scheme run_pl := Induction for Design.run Sort Prop
  with asked_pl := Induction for Design.asked Sort Prop
  with rounds_pl := Induction for Design.rounds Sort Prop
  with checked_pl := Induction for Design.checked Sort Prop
  with wake_pl := Induction for Design.wake Sort Prop.
Combined Scheme design_pl from run_pl, asked_pl, rounds_pl, checked_pl, wake_pl.

Lemma open_after s p o s1 : run s p o s1 -> open s1 = open s.
Proof. intros H. destruct (extent improve final rule declare _ _ _ _ H) as [_ [_ e]]. auto. Qed.

Theorem moved_all :
  (forall s p o s1, run s p o s1 -> forall t, moved s t -> exists t1, run t p o t1 /\ moved s1 t1) /\
  (forall s q o s1, asked s q o s1 -> forall t, moved s t -> exists t1, asked t q o t1 /\ moved s1 t1) /\
  (forall s q a o s1, rounds s q a o s1 -> forall t, moved s t -> exists t1, rounds t q a o t1 /\ moved s1 t1) /\
  (forall s q us a o s1, checked s q us a o s1 -> forall t, moved s t -> exists t1, checked t q us a o t1 /\ moved s1 t1) /\
  (forall s cs o s1, wake s cs o s1 -> forall t cs', moved s t -> Forall2 pending_moved cs cs' ->
     exists t1, wake t cs' o t1 /\ moved s1 t1).
Proof.
  apply (design_pl improve final rule declare
    (fun s p o s1 _ => forall t, moved s t -> exists t1, run t p o t1 /\ moved s1 t1)
    (fun s q o s1 _ => forall t, moved s t -> exists t1, asked t q o t1 /\ moved s1 t1)
    (fun s q a o s1 _ => forall t, moved s t -> exists t1, rounds t q a o t1 /\ moved s1 t1)
    (fun s q us a o s1 _ => forall t, moved s t -> exists t1, checked t q us a o t1 /\ moved s1 t1)
    (fun s cs o s1 _ => forall t cs', moved s t -> Forall2 pending_moved cs cs' ->
       exists t1, wake t cs' o t1 /\ moved s1 t1)).
  (* Ret *)
  - intros s r t A. exists t. split; [constructor | auto].
  (* Ask *)
  - intros s q k r s1 o s2 Ha IHa Hr IHr t A.
    destruct (IHa t A) as [t1 [R1 G1]]. destruct (IHr t1 G1) as [t2 [R2 G2]].
    exists t2. split; [eapply run_ask; eauto | auto].
  - intros s q k t0 s1 Ha IHa t A. destruct (IHa t A) as [t1 [R1 G1]].
    exists t1. split; [eapply run_ask_stops; eauto | auto].
  (* Tell *)
  - intros s f v k s1 s2 o s3 M e Hw IHw Hr IHr t A.
    pose proof (moved_tell s t (fact_code f) v A) as T. rewrite e in T.
    destruct (tell_fact improve t (fact_code f) v) as [t1|] eqn:et; [| contradiction].
    destruct (IHw t1 _ T (woken_moved _ _ _ T)) as [t2 [R2 G2]]. destruct (IHr t2 G2) as [t3 [R3 G3]].
    assert (Mt : may_tell t f = true) by (unfold may_tell, maker in *; open_moved A; rewrite Mo; auto).
    exists t3. split; [eapply run_tell; eauto | auto].
  - intros s f v k s1 d s2 M e Hw IHw t A.
    pose proof (moved_tell s t (fact_code f) v A) as T. rewrite e in T.
    destruct (tell_fact improve t (fact_code f) v) as [t1|] eqn:et; [| contradiction].
    destruct (IHw t1 _ T (woken_moved _ _ _ T)) as [t2 [R2 G2]].
    assert (Mt : may_tell t f = true) by (unfold may_tell, maker in *; open_moved A; rewrite Mo; auto).
    exists t2. split; [eapply run_tell_wakes_refused; eauto | auto].
  - intros s f v k M e t A.
    pose proof (moved_tell s t (fact_code f) v A) as T. rewrite e in T.
    destruct (tell_fact improve t (fact_code f) v) as [t1|] eqn:et; [contradiction |].
    assert (Mt : may_tell t f = true) by (unfold may_tell, maker in *; open_moved A; rewrite Mo; auto).
    exists t. split; [eapply run_tell_refused; eauto | auto].
  - intros s f v k M t A.
    assert (Mt : may_tell t f = false) by (unfold may_tell, maker in *; open_moved A; rewrite Mo; auto).
    exists t. split; [eapply run_tell_not_its_block; eauto | auto].
  (* Check *)
  - intros s q us a k s1 o s2 Hc IHc Hr IHr t A.
    destruct (IHc t A) as [t1 [R1 G1]]. destruct (IHr t1 G1) as [t2 [R2 G2]].
    exists t2. split; [eapply run_check; eauto | auto].
  - intros s q us a k d s1 Hc IHc t A. destruct (IHc t A) as [t1 [R1 G1]].
    exists t1. split; [eapply run_check_refused; eauto | auto].
  - intros s q us a k t0 s1 Hc IHc t A. destruct (IHc t A) as [t1 [R1 G1]].
    exists t1. split; [eapply run_check_stops; eauto | auto].
  (* Put *)
  - intros s p body k s0 r s1 o s2 e Hb IHb Hr IHr t A.
    pose proof (moved_enter s t p A) as T. rewrite e in T.
    destruct (enter p t) as [t0|] eqn:et; [| contradiction].
    destruct (IHb t0 T) as [t1 [R1 G1]].
    destruct (enter_open p s s0 e) as [O0 _].
    destruct (IHr _ (moved_restore _ _ _ _ A G1 ltac:(rewrite (open_after _ _ _ _ Hb); auto))) as [t2 [R2 G2]].
    exists t2. split; [eapply run_put; eauto | auto].
  - intros s p body k s0 t0 s1 e Hb IHb t A.
    pose proof (moved_enter s t p A) as T. rewrite e in T.
    destruct (enter p t) as [t2|] eqn:et; [| contradiction].
    destruct (IHb t2 T) as [t1 [R1 G1]]. destruct (enter_open p s s0 e) as [O0 _].
    exists (restore t t1). split; [eapply run_put_stops; eauto |].
    apply moved_restore; auto. rewrite (open_after _ _ _ _ Hb). auto.
  - intros s p body k o s2 e Hr IHr t A.
    pose proof (moved_enter s t p A) as T. rewrite e in T.
    destruct (enter p t) as [t0|] eqn:et; [contradiction |].
    destruct (IHr t A) as [t2 [R2 G2]]. exists t2. split; [eapply run_put_refused; eauto | auto].
  (* Attempt *)
  - intros s body k v s1 s2 o s3 Hb IHb W Hw IHw Hr IHr t A.
    destruct (IHb _ (moved_set_aside _ _ A)) as [t1 [R1 G1]].
    assert (Wt : waiting t1 = []) by (destruct G1 as (_ & _ & _ & _ & _ & _ & Gw); rewrite W in Gw; inversion Gw; auto).
    destruct (IHw _ _ (moved_rejoined _ _ _ _ A G1) (waiting_moved _ _ A)) as [t2 [R2 G2]].
    destruct (IHr t2 G2) as [t3 [R3 G3]].
    exists t3. split; [eapply run_attempt_ok; eauto | auto].
  - intros s body k v s1 d s2 Hb IHb W Hw IHw t A.
    destruct (IHb _ (moved_set_aside _ _ A)) as [t1 [R1 G1]].
    assert (Wt : waiting t1 = []) by (destruct G1 as (_ & _ & _ & _ & _ & _ & Gw); rewrite W in Gw; inversion Gw; auto).
    destruct (IHw _ _ (moved_rejoined _ _ _ _ A G1) (waiting_moved _ _ A)) as [t2 [R2 G2]].
    exists t2. split; [eapply run_attempt_wakes_conflict; eauto | auto].
  - intros s body k r s1 c cs Hb IHb W t A.
    destruct (IHb _ (moved_set_aside _ _ A)) as [t1 [R1 G1]].
    pose proof G1 as (_ & _ & _ & _ & _ & _ & Gw). rewrite W in Gw.
    destruct (waiting t1) as [|c' cs'] eqn:Wt; inversion Gw as [|? ? ? ? Pc]; subst.
    exists (undo t (rejoined t t1)). destruct Pc as (_ & _ & Oc & _). rewrite <- Oc.
    split; [eapply run_attempt_unsettled; eauto |].
    rewrite (undo_set_aside improve final rule declare _ _ _ _ Hb), (undo_set_aside improve final rule declare _ _ _ _ R1).
    apply moved_undo; auto. rewrite (open_after _ _ _ _ Hb). auto.
  - intros s body k d s1 o s2 Hb IHb W Hr IHr t A.
    destruct (IHb _ (moved_set_aside _ _ A)) as [t1 [R1 G1]].
    assert (Wt : waiting t1 = []) by (destruct G1 as (_ & _ & _ & _ & _ & _ & Gw); rewrite W in Gw; inversion Gw; auto).
    assert (U : moved (undo s (rejoined s s1)) (undo t (rejoined t t1))).
    { rewrite (undo_set_aside improve final rule declare _ _ _ _ Hb), (undo_set_aside improve final rule declare _ _ _ _ R1).
      apply moved_undo; auto. rewrite (open_after _ _ _ _ Hb). auto. }
    destruct (IHr _ U) as [t2 [R2 G2]]. exists t2. split; [eapply run_attempt_refused; eauto | auto].
  - intros s body k d s1 o s2 Hb IHb Hr IHr t A.
    destruct (IHb _ (moved_set_aside _ _ A)) as [t1 [R1 G1]].
    assert (U : moved (undo s (rejoined s s1)) (undo t (rejoined t t1))).
    { rewrite (undo_set_aside improve final rule declare _ _ _ _ Hb), (undo_set_aside improve final rule declare _ _ _ _ R1).
      apply moved_undo; auto. rewrite (open_after _ _ _ _ Hb). auto. }
    destruct (IHr _ U) as [t2 [R2 G2]]. exists t2. split; [eapply run_attempt_conflict; eauto | auto].
  - intros s body k t0 s1 Hb IHb Nc t A.
    destruct (IHb _ (moved_set_aside _ _ A)) as [t1 [R1 G1]].
    exists (undo t (rejoined t t1)). split; [eapply run_attempt_stops; eauto |].
    rewrite (undo_set_aside improve final rule declare _ _ _ _ Hb), (undo_set_aside improve final rule declare _ _ _ _ R1).
    apply moved_undo; auto. rewrite (open_after _ _ _ _ Hb). auto.
  (* asked *)
  - intros s q o s1 e t A. destruct (moved_reading s t q o s1 A e) as [t1 [e1 G1]].
    exists t1. split; [apply asked_here; auto | auto].
  - intros s q us v r s1 Vw n Hr IHr Ks t A. pose proof A as A'. open_moved A.
    destruct (IHr _ (moved_viewed _ _ v A')) as [t1 [R1 G1]].
    exists (if refused r then undo t (closed t t1) else closed t t1). split.
    + apply asked_ruled with (v := v); [rewrite Ms; auto | rewrite Mo; auto | auto |].
      intros Rr. pose proof (kept_inside_moved (key_of q v) (open s) _ _ (waiting_moved _ _ G1)) as K.
      rewrite Mo, (Ks Rr) in *. destruct (kept_inside (key_of q v) (open s) (waiting t1)); [contradiction | auto].
    + destruct (refused r); [| apply moved_closed; auto].
      rewrite (undo_closed_rounds improve final rule declare _ _ _ _ _ _ Hr), (undo_closed_rounds improve final rule declare _ _ _ _ _ _ R1).
      apply moved_with_place. auto.
  - intros s q us v d s1 c Vw n Hr IHr Kc t A. pose proof A as A'. open_moved A.
    destruct (IHr _ (moved_viewed _ _ v A')) as [t1 [R1 G1]].
    pose proof (kept_inside_moved (key_of q v) (open s) _ _ (waiting_moved _ _ G1)) as K. rewrite Kc in K.
    destruct (kept_inside (key_of q v) (open s) (waiting t1)) as [c'|] eqn:Kt; [| contradiction].
    exists (undo t (closed t t1)). destruct K as (_ & _ & Oc & _). rewrite <- Oc. split.
    + eapply asked_ruled_unsettled with (v := v); [rewrite Ms; eauto | rewrite Mo; eauto | eauto | rewrite Mo; eauto].
    + rewrite (undo_closed_rounds improve final rule declare _ _ _ _ _ _ Hr), (undo_closed_rounds improve final rule declare _ _ _ _ _ _ R1).
      apply moved_with_place. auto.
  - intros s q us v t0 s1 Vw n Hr IHr t A. pose proof A as A'. open_moved A.
    destruct (IHr _ (moved_viewed _ _ v A')) as [t1 [R1 G1]].
    exists (undo t (closed t t1)). split; [eapply asked_ruled_stops with (v := v); [rewrite Ms; eauto | rewrite Mo; eauto | auto] |].
    rewrite (undo_closed_rounds improve final rule declare _ _ _ _ _ _ Hr), (undo_closed_rounds improve final rule declare _ _ _ _ _ _ R1).
    apply moved_with_place. auto.
  - intros s q us v a Vw e t A. pose proof A as A'. open_moved A. exists (with_place t (advance (place t))).
    split; [eapply asked_cycle; [rewrite Ms; eauto | rewrite Mo; eauto] | apply moved_with_place; auto].
  - intros s q us v Vw e t A. pose proof A as A'. open_moved A. exists (with_place t (advance (place t))).
    split; [eapply asked_cycle_refused; [rewrite Ms; eauto | rewrite Mo; eauto] | apply moved_with_place; auto].
  - intros s q us Vw t A. pose proof A as A'. open_moved A. exists (with_place t (advance (place t))).
    split; [apply asked_no_view; rewrite Ms; auto | apply moved_with_place; auto].
  (* rounds *)
  - intros s q a r s1 H IH M t A. pose proof A as A'. open_moved A.
    destruct (IH _ (moved_opened _ _ (key_of q (scope s)) a A')) as [t1 [R1 G1]].
    rewrite <- Ms, (rule_ext (sealed_facts final s) (sealed_facts final t) q) in R1
      by (intros f; unfold sealed_facts; rewrite Mf; auto).
    exists t1. split; [apply rounds_found; auto | auto].
  - intros s q x v s1 y o s2 H IH J N Ks _ IH2 t A. pose proof A as A'. open_moved A.
    destruct (IH _ (moved_opened _ _ (key_of q (scope s)) (Some x) A')) as [t1 [R1 G1]].
    rewrite <- Ms, (rule_ext (sealed_facts final s) (sealed_facts final t) q) in R1
      by (intros f; unfold sealed_facts; rewrite Mf; auto).
    destruct (IH2 t A') as [t2 [R2 G2]].
    exists t2. split; [| auto]. eapply rounds_again; eauto.
    pose proof (kept_inside_moved (key_of q (scope s)) (open s) _ _ (waiting_moved _ _ G1)) as K.
    rewrite Ks in K. rewrite Ms, Mo. destruct (kept_inside (key_of q (scope s)) (open s) (waiting t1)); [contradiction | auto].
  - intros s q x v s1 y c H IH J N Kc t A. pose proof A as A'. open_moved A.
    destruct (IH _ (moved_opened _ _ (key_of q (scope s)) (Some x) A')) as [t1 [R1 G1]].
    rewrite <- Ms, (rule_ext (sealed_facts final s) (sealed_facts final t) q) in R1
      by (intros f; unfold sealed_facts; rewrite Mf; auto).
    pose proof (kept_inside_moved (key_of q (scope s)) (open s) _ _ (waiting_moved _ _ G1)) as K. rewrite Kc in K.
    destruct (kept_inside (key_of q (scope s)) (open s) (waiting t1)) as [c'|] eqn:Kt; [| contradiction].
    exists t1. destruct K as (_ & _ & Oc & _). rewrite <- Oc. split; [| auto].
    eapply rounds_unsettled; eauto. rewrite Ms, Mo. auto.
  - intros s q a t0 s1 H IH t A. pose proof A as A'. open_moved A.
    destruct (IH _ (moved_opened _ _ (key_of q (scope s)) a A')) as [t1 [R1 G1]].
    rewrite <- Ms, (rule_ext (sealed_facts final s) (sealed_facts final t) q) in R1
      by (intros f; unfold sealed_facts; rewrite Mf; auto).
    exists t1. split; [apply rounds_stops; auto | auto].
  (* checked *)
  - intros s q us a b s1 Ha IHa t A. destruct (IHa t A) as [t1 [R1 G1]].
    exists t1. split; [apply checked_now; auto | auto].
  - intros s q us a d s1 Ha IHa t A. destruct (IHa t A) as [t1 [R1 G1]].
    exists t1. split; [apply checked_refused; auto | auto].
  - intros s q us a f s1 Ha IHa t A. destruct (IHa t A) as [t1 [R1 G1]].
    exists (keep (with_place t (advance (place t))) (Pending q a f (scope t) (forces t) (open t) us (place t))).
    split; [eapply checked_kept; eauto | apply moved_keep; auto].
  - intros s q us a d s1 Ha IHa t A. destruct (IHa t A) as [t1 [R1 G1]].
    exists t1. split; [apply checked_conflict; auto | auto].
  - intros s q us a s1 Ha IHa t A. destruct (IHa t A) as [t1 [R1 G1]].
    exists t1. split; [eapply checked_bounded; eauto | auto].
  (* wake *)
  - intros s t cs' A L. inversion L; subst. exists t. split; [constructor | auto].
  - intros s c cs s1 o s2 Hc IHc Hw IHw t cs' A L. inversion L as [|? c' ? cs'' P Ls]; subst.
    pose proof P as (Q & T & _ & _ & _ & _ & U & _).
    destruct (IHc _ (moved_rescope _ _ _ _ A P)) as [t1 [R1 G1]].
    destruct (IHw _ _ (moved_back _ _ _ _ A G1) Ls) as [t2 [R2 G2]].
    exists t2. split; [eapply wake_some; [rewrite Q, T, U; eauto | eauto] | auto].
  - intros s c cs d s1 o s2 Hc IHc Hw IHw t cs' A L. inversion L as [|? c' ? cs'' P Ls]; subst.
    pose proof P as (Q & T & _ & _ & _ & _ & U & _).
    destruct (IHc _ (moved_rescope _ _ _ _ A P)) as [t1 [R1 G1]].
    destruct (IHw _ _ (moved_back _ _ _ _ A G1) Ls) as [t2 [R2 G2]].
    exists t2. split; [eapply wake_refused; [rewrite Q, T, U; eauto | eauto] | auto].
Qed.

End Places.

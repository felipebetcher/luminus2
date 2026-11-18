(* An attempt is a question whose rule is its body, over the design:
   trying the body and asking
   a question that nothing else asks, whose rule is the body, whose answers
   all pass and which assumes nothing of itself, give the same outcome and
   leave the same state, where the body keeps no check and makes no
   cell (a question names its cells by itself, an attempt by the question
   it is part of). So `Attempt` is kept for cost: no entry, no record,
   and a body that is a closure, not data. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore DSimulate DNeeded.
Import ListNotations.

Section Attempt.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable rule : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.
Hypothesis rule_ext : forall g g' q, (forall f, g f = g' f) -> rule g q = rule g' q.
Variable q : nat.
Variable body : prog.
Hypothesis rule_is_body : forall g, rule g q = body.
Hypothesis all_pass : forall v, passes (declare q) v = true.
Hypothesis assumes_nothing : assumed (declare q) = None.

Definition never_asked (st : step) :=
  (forall x, st <> SCheck x) /\ st <> SAsk (Ruled q) /\ st <> SAsk NewCell.
Hypothesis rules_never_ask : forall g x, only never_asked (rule g x).

Definition pending_rel (c c' : pending) :=
  of_question c = of_question c' /\ told_answer c = told_answer c' /\ on c = on c' /\
  at_scope c = at_scope c' /\ at_forces c = at_forces c' /\ of_question c <> q.

Definition one_more_open (s t : state) :=
  facts s = facts t /\ scope s = scope t /\ forces s = forces t /\
  Forall2 pending_rel (waiting s) (waiting t) /\
  (forall x, x <> q -> find (open s) x = find (open t) x) /\
  (forall c, In c (waiting s) -> of_question c <> q).

Ltac om := split; [|split; [|split; [|split; [|split]]]].

Lemma rel_remove c c' l m :
  pending_rel c c' -> Forall2 pending_rel l m -> Forall2 pending_rel (remove_one c l) (remove_one c' m).
Proof.
  intros [Q [T [O _]]]. induction 1 as [|x x' l m P F IH]; simpl; auto.
  pose proof P as [Q' [T' [O' _]]]. rewrite Q, T, O, Q', T', O'. destruct (andb _ _); auto.
Qed.

Lemma rel_filter f l m : Forall2 pending_rel l m ->
  Forall2 pending_rel (filter (fun c => Nat.eqb (on c) f) l) (filter (fun c => Nat.eqb (on c) f) m).
Proof.
  induction 1 as [|c c' l m P _ IH]; simpl; auto.
  pose proof P as [_ [_ [O _]]]. rewrite O. destruct (Nat.eqb (on c') f); auto.
Qed.

Lemma only_weaken (P Q : step -> Prop) p : (forall st, P st -> Q st) -> only P p -> only Q p.
Proof. intros W. induction 1; constructor; auto. Qed.

Lemma never_asked_no_new_cell st : never_asked st -> no_new_cell st.
Proof. intros [_ [_ N]]. exact N. Qed.

Lemma makes_no_cell s p o s1 :
  run improve final rule declare s p o s1 -> only never_asked p -> cells s1 = cells s.
Proof.
  intros H O. eapply (needed_new_cell improve final rule declare); eauto.
  - intros g x. eapply only_weaken; [apply never_asked_no_new_cell | apply rules_never_ask].
  - eapply only_weaken; [apply never_asked_no_new_cell | exact O].
Qed.

Lemma in_remove c l d : In d (remove_one c l) -> In d l.
Proof. induction l as [|x l IH]; simpl; auto. destruct (andb _ _); simpl; [auto | intros [e|e]; auto]. Qed.

Lemma simulates s p o s1 t :
  run improve final rule declare s p o s1 -> only never_asked p -> one_more_open s t ->
  exists t1, run improve final rule declare t p o t1 /\ one_more_open s1 t1.
Proof.
  intros H O A. eapply (simulate improve final rule declare never_asked rules_never_ask rule_ext one_more_open pending_rel); eauto.
  - intros a b x o0 a1 [Ff [Fs [Fx [Fw [Fo Fq]]]]] P e.
    destruct x; try (unfold never_asked in P; destruct P as [_ [_ P]]; exfalso; apply P; reflexivity);
      simpl in e; try discriminate; inversion e; subst; clear e; simpl;
      unfold entry; rewrite ?Ff, ?Fs, ?Fx; eexists; (split; [reflexivity |]); unfold with_cells; om; simpl; auto.
  - intros a b f v [Ff [Fs [Fx [Fw [Fo Fq]]]]] _. unfold tell_fact. rewrite Ff.
    destruct (find (facts b) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|];
      simpl; auto; om; simpl; auto.
  - intros a b p0 [Ff [Fs [Fx [Fw [Fo Fq]]]]] _. destruct p0; simpl; rewrite ?Fs;
      [| | destruct (nth_error (scope b) level) as [[? ? []]|] |]; auto; unfold with_scope; om; simpl; auto; congruence.
  - intros a b a1 b1 [Ff [Fs [Fx [Fw [Fo Fq]]]]] [Ff' [Fs' [Fx' [Fw' [Fo' Fq']]]]]. unfold restore. om; simpl; auto.
  - intros a b x [_ [_ [_ [_ [Fo _]]]]] [_ [P _]]. apply Fo. intros e. subst. apply P. auto.
  - intros a b x a0 [Ff [Fs [Fx [Fw [Fo Fq]]]]]. unfold opened. om; simpl; auto.
    intros y N. destruct (Nat.eqb y x); auto.
  - intros a b a1 b1 [Ff [Fs [Fx [Fw [Fo Fq]]]]] [Ff' [Fs' [Fx' [Fw' [Fo' Fq']]]]]. unfold closed. om; simpl; auto.
  - intros a b f [Ff _]. unfold sealed_facts. rewrite Ff. auto.
  - intros a b x a0 f [Ff [Fs [Fx [Fw [Fo Fq]]]]] [_ [P _]]. unfold keep. rewrite Fs. om; simpl; auto.
    + constructor; auto. unfold pending_rel; simpl. repeat split; auto.
      intros e. apply P. subst. auto.
    + intros c [e|i]; [subst; simpl; intros e; apply P; subst; auto | apply Fq; auto].
  - intros a b f [_ [_ [_ [Fw _]]]]. unfold woken. apply rel_filter. auto.
  - intros a b [_ [_ [_ [Fw _]]]]. auto.
  - intros a b c c' [Ff [Fs [Fx [Fw [Fo Fq]]]]] P'. pose proof P' as [Q [T [On [Sc [Fr Nq]]]]].
    split; [| split; [auto | split; [auto |]]].
    + unfold rescope. om; simpl; auto.
      * apply rel_remove; auto.
      * intros d Id. apply Fq. eapply in_remove. eauto.
    + unfold never_asked. split; [intros y e; discriminate |]. split; [| discriminate].
      intros e. inversion e. apply Nq. auto.
  - intros a b [Ff [Fs [Fx [Fw [Fo Fq]]]]]. unfold set_aside. om; simpl; auto.
  - intros a b a1 b1 [Ff [Fs [Fx [Fw [Fo Fq]]]]] [Ff' [Fs' [Fx' [Fw' [Fo' Fq']]]]]. unfold rejoined. om; simpl; auto.
  - intros c c' [_ [_ [On _]]]. auto.
  - intros x [P1 _]. exfalso. apply (P1 x). auto.
Qed.

(* A run that keeps no check, from a state with none kept, ends with none
   kept. *)
Lemma stays_empty :
  forall s p o s1, run improve final rule declare s p o s1 -> only never_asked p -> waiting s = [] -> waiting s1 = [].
Proof.
  apply (run_ind5 improve final rule declare
    (fun s p o s1 _ => only never_asked p -> waiting s = [] -> waiting s1 = [])
    (fun s q0 o s1 _ => waiting s = [] -> waiting s1 = [])
    (fun s q0 a o s1 _ => waiting s = [] -> waiting s1 = [])
    (fun s q0 a o s1 _ => True)
    (fun s cs o s1 _ => cs = [] -> waiting s = [] -> waiting s1 = [])); intros; auto;
    try match goal with O : only _ _ |- _ => inversion O; subst end;
    try match goal with N : never_asked (SCheck ?x) |- _ => destruct N as [N _]; exfalso; apply (N x); auto end.
  all: unfold restore, closed, opened, undo, rejoined, set_aside, keep, with_cells in *; simpl in *.
  all: try (match goal with e : tell_fact _ _ _ _ = Some _ |- _ => destruct (tell_frame _ _ _ _ _ e) as [_ ?] end).
  all: try (match goal with e : enter _ _ = Some _ |- _ => destruct (enter_open _ _ _ e) as [_ [_ [_ ?]]] end).
  all: try (match goal with e : reading _ _ _ _ = Some _ |- _ => destruct q0; simpl in e; inversion e; subst; auto end).
  all: try (match goal with |- context [refused ?r] => destruct (refused r); simpl end).
  all: repeat match goal with Hw : waiting ?x = waiting ?y, Hy : waiting ?y = [] |- _ => rewrite Hy in Hw end.
  all: repeat match goal with H : ?P -> _ |- _ =>
         match P with
         | only _ _ => let X := fresh in assert (X : P) by (auto; apply rules_never_ask); specialize (H X)
         | _ = [] => let X := fresh in
             assert (X : P) by (unfold woken in *; repeat match goal with E : waiting _ = [] |- _ => rewrite E end; simpl; auto; fail);
             specialize (H X)
         end end.
  all: try congruence.
  all: try discriminate.
Qed.

Lemma attempt_and_question s k o s2 :
  find (open s) q = None -> only never_asked body -> (forall r, only never_asked (k r)) ->
  waiting s = [] ->
  run improve final rule declare s (Attempt body k) o s2 ->
  exists s2', run improve final rule declare s (Ask (Ruled q) k) o s2' /\ one_more_open s2 s2'.
Proof.
  intros N Ob Kk W H.
  assert (A0 : one_more_open (set_aside s) (opened q None s)).
  { unfold set_aside, opened, one_more_open; simpl. rewrite W.
    om; simpl; auto.
    intros x n. apply Nat.eqb_neq in n. rewrite n. auto. }
  assert (Rn : forall r t1, rounds improve final rule declare s q (assumed (declare q)) r t1 <->
                           rounds improve final rule declare s q None r t1) by (rewrite assumes_nothing; tauto).
  inversion H; subst.
  - (* kept, nothing to wake *)
    match goal with Hb : run _ _ _ _ (set_aside s) body (Gives (Ok ?v)) ?s1, Hw : wake _ _ _ _ _ (waiting s) _ _ |- _ =>
      rename Hb into Rb; rename Hw into Rw; rename s1 into b1 end.
    rewrite W in Rw. inversion Rw; subst.
    destruct (simulates _ _ _ _ _ Rb Ob A0) as [t1 [R1 A1]].
    assert (Rd : rounds improve final rule declare s q (assumed (declare q)) (Gives (Ok v)) t1)
      by (apply Rn; apply rounds_found; [rewrite rule_is_body; auto | auto]).
    pose proof (asked_ruled improve final rule declare s q (Ok v) t1 N Rd) as Q. simpl in Q. rewrite all_pass in Q.
    assert (Ac : one_more_open (rejoined s b1) (closed s t1)).
    { destruct A1 as [Ff [Fs [Fx [Fw [Fo Fq]]]]].
      destruct (extent _ _ _ _ _ _ _ _ Rb) as [_ [_ O1]]. destruct (extent _ _ _ _ _ _ _ _ R1) as [_ [X2 _]].
      pose proof (stays_empty _ _ _ _ R1 Ob ltac:(unfold opened; simpl; exact W)) as E1.
      unfold rejoined, closed, opened, set_aside, one_more_open in *; simpl in *. rewrite W, E1. om; auto.
      intros x n. rewrite O1. auto. }
    match goal with Hk : run _ _ _ _ (rejoined s b1) (k (Ok v)) o s2 |- _ =>
      destruct (simulates _ _ _ _ _ Hk (Kk _) Ac) as [t3 [R3 A3]] end.
    exists t3. split; [eapply run_ask; eauto | auto].
  - match goal with Hw : wake _ _ _ _ _ (waiting s) (Gives (Refused _)) _ |- _ =>
      rewrite W in Hw; inversion Hw end.
  - match goal with Hb : run _ _ _ _ (set_aside s) body (Gives (Ok _)) ?s1, Hs : waiting ?s1 = _ :: _ |- _ =>
      rewrite (stays_empty _ _ _ _ Hb Ob ltac:(reflexivity)) in Hs; discriminate end.
  - match goal with Hb : run _ _ _ _ (set_aside s) body (Gives (Refused ?d)) ?s1 |- _ => rename Hb into Rb; rename s1 into b1 end.
    destruct (simulates _ _ _ _ _ Rb Ob A0) as [t1 [R1 A1]].
    assert (Rd : rounds improve final rule declare s q (assumed (declare q)) (Gives (Refused d)) t1)
      by (apply Rn; apply rounds_found; [rewrite rule_is_body; auto | auto]).
    pose proof (asked_ruled improve final rule declare s q (Refused d) t1 N Rd) as Q. simpl in Q.
    rewrite (undo_closed_rounds _ _ _ _ _ _ _ _ _ Rd) in Q.
    match goal with Hk : run _ _ _ _ (undo s (rejoined s b1)) _ o s2 |- _ =>
      rewrite (undo_set_aside _ _ _ _ _ _ _ _ Rb) in Hk end.
    pose proof (makes_no_cell _ _ _ _ Rb Ob) as Cb. simpl in Cb. rewrite Cb in *.
    replace (with_cells s (cells s)) with s in * by (destruct s; auto).
    exists s2. split; [eapply run_ask; eauto |].
    match goal with Hk : run _ _ _ _ s (k _) o s2 |- _ => pose proof (stays_empty _ _ _ _ Hk (Kk _) W) as E end.
    unfold one_more_open. rewrite E. om; auto.
  - match goal with Hb : run _ _ _ _ (set_aside s) body (Stops ?x) ?s1 |- _ => rename Hb into Rb; rename s1 into b1 end.
    destruct (simulates _ _ _ _ _ Rb Ob A0) as [t1 [R1 A1]].
    assert (Rd : rounds improve final rule declare s q (assumed (declare q)) (Stops t) t1)
      by (apply Rn; apply rounds_stops; rewrite rule_is_body; auto).
    pose proof (asked_ruled_stops improve final rule declare s q t t1 N Rd) as Q.
    rewrite (undo_closed_rounds _ _ _ _ _ _ _ _ _ Rd) in Q. rewrite (undo_set_aside _ _ _ _ _ _ _ _ Rb).
    exists s. split; [apply run_ask_stops; auto |].
    unfold one_more_open, with_cells; simpl. rewrite W. om; auto.
Qed.

(* Trying the body and asking the question give the same outcome, and
   states that differ at most in the question left open. A body that
   makes cells is left out: a question names the cells its rule makes by
   itself, an attempt by the question it is part of. *)
Theorem attempt_is_an_unnamed_question s k o s2 :
  find (open s) q = None -> only never_asked body -> (forall r, only never_asked (k r)) ->
  waiting s = [] ->
  run improve final rule declare s (Attempt body k) o s2 ->
  exists s2', run improve final rule declare s (Ask (Ruled q) k) o s2' /\ one_more_open s2 s2' /\ cells s2 = cells s2'.
Proof.
  intros N Ob Kk W H. destruct (attempt_and_question s k o s2 N Ob Kk W H) as [s2' [R A]].
  exists s2'. split; [auto | split; [auto |]].
  assert (Na : never_asked SAttempt) by (split; [intros x e; discriminate | split; discriminate]).
  rewrite (makes_no_cell _ _ _ _ H ltac:(constructor; auto)).
  symmetry. eapply (needed_new_cell improve final rule declare); [| exact R |].
  - intros g x. eapply only_weaken; [apply never_asked_no_new_cell | apply rules_never_ask].
  - constructor; [discriminate | intros r]. eapply only_weaken; [apply never_asked_no_new_cell | apply Kk].
Qed.

End Attempt.

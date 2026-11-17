(* An attempt is a question whose rule is its body, over the design:
   trying the body and asking
   a question that nothing else asks, whose rule is the body, whose answers
   all pass and which assumes nothing of itself, give the same outcome and
   leave the same state. So `Attempt` is kept for cost: no entry, no
   record, and a body that is a closure, not data. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore DSimulate.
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

Definition never_asked (st : step) := st <> SAsk (Ruled q) /\ st <> SCheck q.
Hypothesis rules_never_ask : forall g x, only never_asked (rule g x).

Definition one_more_open (s t : state) :=
  facts s = facts t /\ cells s = cells t /\ scope s = scope t /\ forces s = forces t /\ waiting s = waiting t /\
  (forall x, x <> q -> find (open s) x = find (open t) x) /\
  (forall c, In c (waiting s) -> of_question c <> q).

Ltac om := split; [|split; [|split; [|split; [|split; [|split]]]]].

Lemma simulates s p o s1 t :
  run improve final rule declare s p o s1 -> only never_asked p -> one_more_open s t ->
  exists t1, run improve final rule declare t p o t1 /\ one_more_open s1 t1.
Proof.
  intros H O A. eapply (simulate improve final rule declare never_asked rules_never_ask rule_ext one_more_open); eauto.
  - intros a b x o0 a1 [Ff [Fc [Fs [Fx [Fw [Fo Fq]]]]]] P e.
    destruct x; simpl in e; try discriminate; inversion e; subst; clear e; simpl;
      unfold entry; rewrite ?Ff, ?Fc, ?Fs, ?Fx; eexists; (split; [reflexivity |]); unfold with_cells; om; simpl; auto.
  - intros a b f v [Ff [Fc [Fs [Fx [Fw [Fo Fq]]]]]] _. unfold tell_fact. rewrite Ff.
    destruct (find (facts b) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|];
      simpl; auto; om; simpl; auto.
  - intros a b p0 [Ff [Fc [Fs [Fx [Fw [Fo Fq]]]]]] _. destruct p0; simpl; rewrite ?Fs;
      [| | destruct (nth_error (scope b) level) as [[? ? []]|] |]; auto; unfold with_scope; om; simpl; auto; congruence.
  - intros a b a1 b1 [Ff [Fc [Fs [Fx [Fw [Fo Fq]]]]]] [Ff' [Fc' [Fs' [Fx' [Fw' [Fo' Fq']]]]]]. unfold restore. om; simpl; auto.
  - intros a b a1 b1 [Ff [Fc [Fs [Fx [Fw [Fo Fq]]]]]] [Ff' [Fc' [Fs' [Fx' [Fw' [Fo' Fq']]]]]]. unfold with_cells. om; simpl; auto.
  - intros a b x [_ [_ [_ [_ [_ [Fo _]]]]]] [P _]. apply Fo. intros e. subst. apply P. auto.
  - intros a b x a0 [Ff [Fc [Fs [Fx [Fw [Fo Fq]]]]]]. unfold opened. om; simpl; auto.
    intros y N. destruct (Nat.eqb y x); auto.
  - intros a b a1 b1 [Ff [Fc [Fs [Fx [Fw [Fo Fq]]]]]] [Ff' [Fc' [Fs' [Fx' [Fw' [Fo' Fq']]]]]]. unfold closed. om; simpl; auto.
  - intros a b f [Ff _]. unfold sealed_facts. rewrite Ff. auto.
  - intros a b x a0 f [Ff [Fc [Fs [Fx [Fw [Fo Fq]]]]]] [P _]. unfold keep. rewrite Fs, Fx, Fw. om; simpl; auto.
    intros c [e|i]; [subst; simpl; intros e; apply P; subst; auto | apply Fq; rewrite Fw; auto].
  - intros a b f [_ [_ [_ [_ [Fw _]]]]] E. unfold woken. rewrite <- Fw. auto.
  - intros a b f c [Ff [Fc [Fs [Fx [Fw [Fo Fq]]]]]] I. exists c.
    assert (Ic : In c (waiting a)) by (unfold woken in I; apply filter_In in I; tauto).
    split; [unfold woken in *; rewrite <- Fw; auto |]. split; [auto | split; [auto | split]].
    + unfold rescope. rewrite Fw. om; simpl; auto.
      intros d Id. apply Fq. rewrite Fw. clear - Id. induction (waiting b) as [|x l IH]; simpl in *; [contradiction |].
      destruct (andb _ _); [right; auto | destruct Id as [e|e]; [left; auto | right; auto]].
    + unfold never_asked. split; intros e; [apply (Fq c Ic); inversion e; auto | discriminate].
  - intros x [P1 P2]. unfold never_asked. split; intros e; [inversion e; subst; apply P2; auto | discriminate].
Qed.

Theorem attempt_is_an_unnamed_question s k o s2 :
  find (open s) q = None -> only never_asked body -> (forall c, In c (waiting s) -> of_question c <> q) ->
  run improve final rule declare s (Attempt body k) o s2 -> run improve final rule declare s (Ask (Ruled q) k) o s2.
Proof.
  intros N Ob W H.
  assert (A0 : one_more_open s (opened q None s)).
  { unfold opened. om; simpl; auto. intros x n. apply Nat.eqb_neq in n. rewrite n. auto. }
  assert (Same : forall s1 t1, run improve final rule declare s body (Gives (Ok 0)) s1 \/ True -> one_more_open s1 t1 ->
                 open s1 = open s -> closed s t1 = s1).
  { intros s1 t1 _ [Ff [Fc [Fs [Fx [Fw _]]]]] O. destruct s1, t1; unfold closed; simpl in *; subst; auto. }
  inversion H as [| | | | | | | | | | | | ? ? ? v s1 ? ? Hb Hk | ? ? ? d s1 ? ? Hb Hk | ? ? ? x s1 Hb]; subst.
  - destruct (simulates _ _ _ _ _ Hb Ob A0) as [t1 [R1 A1]].
    destruct (extent _ _ _ _ _ _ _ _ Hb) as [_ [_ O1]].
    assert (Rd : rounds improve final rule declare s q (assumed (declare q)) (Gives (Ok v)) t1)
      by (rewrite assumes_nothing; apply rounds_found; [rewrite rule_is_body; auto | auto]).
    pose proof (asked_ruled improve final rule declare s q (Ok v) t1 N Rd) as Q. simpl in Q. rewrite all_pass in Q.
    eapply run_ask; [exact Q |]. rewrite (Same s1 t1 (or_intror I) A1 O1). exact Hk.
  - destruct (simulates _ _ _ _ _ Hb Ob A0) as [t1 [R1 A1]].
    destruct (extent _ _ _ _ _ _ _ _ Hb) as [_ [_ O1]].
    assert (Rd : rounds improve final rule declare s q (assumed (declare q)) (Gives (Refused d)) t1)
      by (rewrite assumes_nothing; apply rounds_found; [rewrite rule_is_body; auto | auto]).
    pose proof (asked_ruled improve final rule declare s q (Refused d) t1 N Rd) as Q. simpl in Q.
    eapply run_ask; [exact Q |]. rewrite (Same s1 t1 (or_intror I) A1 O1). exact Hk.
  - destruct (simulates _ _ _ _ _ Hb Ob A0) as [t1 [R1 A1]].
    destruct (extent _ _ _ _ _ _ _ _ Hb) as [_ [_ O1]].
    rewrite <- (Same s1 t1 (or_intror I) A1 O1).
    apply run_ask_stops. apply asked_ruled_stops; auto. rewrite assumes_nothing. apply rounds_stops.
    rewrite rule_is_body. auto.
Qed.

End Attempt.

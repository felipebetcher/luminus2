(* Steps that meet within one step each end alike: tiling.

   An abstract lemma about any step relation, with no termination asked:
   where two steps from a state meet again within at most one step each,
   up to an equivalence that steps respect, two runs from a state that
   both come to a state with no step come to equivalent states. The
   induction is on the length of one run, each step tiled against the
   other run by one diamond, as in the determinism proofs of LVars (Kuper
   and Newton, FHPC 2013; Kuper, Turon, Krishnaswami and Newton, POPL
   2014, section 5). It is stated over states where an invariant holds,
   kept by every step.

   - `ends_alike_tiled`. *)
From Stdlib Require Import Relations Lia.

Section Tiling.
Variable A : Type.
Variable step : A -> A -> Prop.
Variable same : A -> A -> Prop.
Variable ok : A -> Prop.
Hypothesis same_refl : forall a, same a a.
Hypothesis same_sym : forall a b, same a b -> same b a.
Hypothesis same_trans : forall a b c, same a b -> same b c -> same a c.
Hypothesis ok_step : forall a b, ok a -> step a b -> ok b.
(* Steps respect `same`, and so does having none. *)
Hypothesis same_step : forall a a' b, ok a -> ok a' -> same a a' -> step a b -> exists b', step a' b' /\ same b b'.
(* Two steps meet within at most one step each. *)
Definition at_most_one (a b : A) := b = a \/ step a b.
Hypothesis diamond : forall a b c, ok a -> step a b -> step a c ->
  exists d e, at_most_one b d /\ at_most_one c e /\ same d e.

Definition runs := clos_refl_trans A step.
Definition ended (a : A) := forall b, ~ step a b.

(* Exactly [n] steps. *)
Inductive steps : nat -> A -> A -> Prop :=
  | steps_none a : steps 0 a a
  | steps_more n a b c : step a b -> steps n b c -> steps (S n) a c.

Lemma steps_ok n a b : ok a -> steps n a b -> ok b.
Proof. intros Ha H; induction H; eauto. Qed.

Lemma steps_runs n a b : steps n a b -> runs a b.
Proof. induction 1; [apply rt_refl | eapply rt_trans; [apply rt_step; eauto | eauto]]. Qed.

Lemma runs_steps a b : runs a b -> exists n, steps n a b.
Proof.
  intro H; apply clos_rt_rt1n in H; induction H as [| x y z Hxy _ [n Hn]].
  - exists 0; constructor.
  - exists (S n); econstructor; eauto.
Qed.

Lemma steps_app n k a b c : steps n a b -> steps k b c -> steps (n + k) a c.
Proof. induction 1; simpl; eauto using steps. Qed.

(* A run from one of two equivalent states is matched, step for step,
   from the other. *)
Lemma lift n a a' b : ok a -> ok a' -> same a a' -> steps n a b -> exists b', steps n a' b' /\ same b b'.
Proof.
  intros Ha Ha' Hs H; revert a' Ha' Hs; induction H as [a | n a x b Hax Hxb IH]; intros a' Ha' Hs.
  - exists a'; split; [constructor | assumption].
  - destruct (same_step a a' x Ha Ha' Hs Hax) as [x' [Hx' Hsx]].
    destruct (IH (ok_step _ _ Ha Hax) x' (ok_step _ _ Ha' Hx') Hsx) as [b' [Hb' Hsb]].
    exists b'; split; [econstructor; eauto | assumption].
Qed.

(* One step against a run of [n]: the step is matched by at most [n]
   steps, the run by at most one. *)
Lemma strip n a b c : ok a -> step a b -> steps n a c ->
  exists k d e, k <= n /\ steps k b d /\ at_most_one c e /\ same d e.
Proof.
  intros Ha Hab H; revert b Hab; induction H as [a | n a c1 c Hac1 Hc1c IH]; intros b Hab.
  - exists 0, b, b; split; [lia | split; [constructor | split; [right; assumption | apply same_refl]]].
  - destruct (diamond a b c1 Ha Hab Hac1) as [d1 [e1 [Hd1 [He1 Hs1]]]].
    assert (Hb : ok b) by eauto.
    assert (Hc1 : ok c1) by eauto.
    assert (Hd1ok : ok d1) by (destruct Hd1 as [Hd1 | Hd1]; [subst; assumption | eauto]).
    destruct He1 as [He1 | He1].
    + subst e1. destruct (lift n c1 d1 c Hc1 Hd1ok (same_sym _ _ Hs1) Hc1c) as [c' [Hc' Hsc]].
      destruct Hd1 as [Hd1 | Hd1].
      * subst d1. exists n, c', c; split; [lia | split; [assumption | split; [left; reflexivity | apply same_sym; assumption]]].
      * exists (S n), c', c; split; [lia | split; [econstructor; eauto | split; [left; reflexivity | apply same_sym; assumption]]].
    + destruct (IH Hc1 e1 He1) as [k [d2 [e2 [Hk [Hd2 [He2 Hs2]]]]]].
      assert (He1ok : ok e1) by eauto.
      destruct (lift k e1 d1 d2 He1ok Hd1ok (same_sym _ _ Hs1) Hd2) as [d2' [Hd2' Hs2']].
      destruct Hd1 as [Hd1 | Hd1].
      * subst d1. exists k, d2', e2; split; [lia | split; [assumption | split; [assumption | eapply same_trans; [apply same_sym; eassumption | assumption]]]].
      * exists (S k), d2', e2; split; [lia | split; [econstructor; eauto | split; [assumption |
          eapply same_trans; [apply same_sym; eassumption | assumption]]]].
Qed.

(* Two runs from one state meet again, up to [same]. *)
Lemma confluent m n a b c : ok a -> steps m a b -> steps n a c ->
  exists d e, runs b d /\ runs c e /\ same d e.
Proof.
  intros Ha Hb; revert n c; induction Hb as [a | m a b1 b Hab1 Hb1b IH]; intros n c Hc.
  - exists c, c; split; [eapply steps_runs; eauto | split; [apply rt_refl | apply same_refl]].
  - destruct (strip n a b1 c Ha Hab1 Hc) as [k [d1 [e1 [_ [Hd1 [He1 Hs1]]]]]].
    assert (Hb1 : ok b1) by eauto.
    destruct (IH Hb1 k d1 Hd1) as [d2 [e2 [Hd2 [He2 Hs2]]]].
    destruct (runs_steps _ _ He2) as [j Hj].
    assert (Hd1ok : ok d1) by eauto using steps_ok.
    assert (Hcok : ok c) by eauto using steps_ok.
    assert (He1ok : ok e1) by (destruct He1 as [He1 | He1]; [subst; assumption | eauto]).
    destruct (lift j d1 e1 e2 Hd1ok He1ok Hs1 Hj) as [e2' [He2' Hs2']].
    exists d2, e2'; split; [assumption | split; [ | eapply same_trans; eassumption]].
    destruct He1 as [He1 | He1]; [subst e1; eapply steps_runs; eauto | eapply rt_trans; [apply rt_step; eauto | eapply steps_runs; eauto]].
Qed.

Lemma runs_ended a b : ended a -> runs a b -> b = a.
Proof.
  intros He H; apply clos_rt_rt1n in H; destruct H as [| x y Hxy _]; [reflexivity | destruct (He x Hxy)].
Qed.

Theorem ends_alike_tiled a b c : ok a -> runs a b -> runs a c -> ended b -> ended c -> same b c.
Proof.
  intros Ha Hb Hc Eb Ec.
  destruct (runs_steps _ _ Hb) as [m Hm]; destruct (runs_steps _ _ Hc) as [n Hn].
  destruct (confluent m n a b c Ha Hm Hn) as [d [e [Hd [He Hs]]]].
  rewrite (runs_ended b d Eb Hd) in Hs; rewrite (runs_ended c e Ec He) in Hs; assumption.
Qed.

End Tiling.

(* A run that reaches a fault stays at one, and nothing is said of it.
   Where two steps that reach no fault meet again within at most one such
   step each, two runs that end, neither at a fault, end alike. This is
   the quasi-determinism of LVish with freezing (Kuper, Turon,
   Krishnaswami and Newton, POPL 2014, section 5), where a run either
   ends as every other run that does not fault, or faults.

   - `ends_alike_unfaulted`. *)
Section Faults.
Variable A : Type.
Variable step : A -> A -> Prop.
Variable same : A -> A -> Prop.
Variable ok : A -> Prop.
Variable fault : A -> Prop.
Hypothesis same_refl : forall a, same a a.
Hypothesis same_sym : forall a b, same a b -> same b a.
Hypothesis same_trans : forall a b c, same a b -> same b c -> same a c.
Hypothesis ok_step : forall a b, ok a -> step a b -> ok b.
Hypothesis fault_stays : forall a b, ok a -> fault a -> step a b -> fault b.
Hypothesis same_fault : forall a b, same a b -> fault b -> fault a.
Hypothesis same_step : forall a a' b, ok a -> ok a' -> same a a' -> step a b -> exists b', step a' b' /\ same b b'.

(* A step that reaches no fault. *)
Definition clean (a b : A) := step a b /\ ~ fault b.

Hypothesis diamond : forall a b c, ok a -> clean a b -> clean a c ->
  exists d e, at_most_one A clean b d /\ at_most_one A clean c e /\ same d e.

(* A run that ends at no fault passes none. *)
Lemma runs_clean a b : ok a -> runs A step a b -> ~ fault b -> runs A clean a b.
Proof.
  intros Ha H Nb. apply clos_rt_rt1n in H. induction H as [a | a x b Hax Hxb IH].
  - apply rt_refl.
  - assert (Ox : ok x) by exact (ok_step a x Ha Hax).
    assert (Nx : ~ fault x).
    { intro Fx. apply Nb. clear IH Nb Hax. induction Hxb as [| x y b Hxy _ IH']; [exact Fx |].
      exact (IH' (ok_step x y Ox Hxy) (fault_stays x y Ox Fx Hxy)). }
    apply (rt_trans _ _ _ x); [apply rt_step; split; assumption | apply IH; assumption].
Qed.

Theorem ends_alike_unfaulted a b c : ok a -> runs A step a b -> runs A step a c -> ended A step b -> ended A step c ->
  ~ fault b -> ~ fault c -> same b c.
Proof.
  intros Ha Hb Hc Eb Ec Nb Nc.
  apply (ends_alike_tiled A clean same ok same_refl same_sym same_trans) with (a := a).
  - intros x y Ox [S _]. exact (ok_step x y Ox S).
  - intros x x' y Ox Ox' Sx [S Ny]. destruct (same_step x x' y Ox Ox' Sx S) as [y' [S' Sy]].
    exists y'. split; [split; [exact S' | intro F; exact (Ny (same_fault y y' Sy F))] | exact Sy].
  - exact diamond.
  - exact Ha.
  - apply runs_clean; assumption.
  - apply runs_clean; assumption.
  - intros y [S _]. exact (Eb y S).
  - intros y [S _]. exact (Ec y S).
Qed.

End Faults.

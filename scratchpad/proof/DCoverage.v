(* Coverage over the design: the readings decide. Two states with the
   same answer for every fact, and the same cells, scope, contexts in
   force, questions open and checks kept, behave alike under every
   program, under every rule. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore DSimulate.
Import ListNotations.

Definition alike (s t : state) :=
  (forall f, find (facts s) f = find (facts t) f) /\ place s = place t /\ scope s = scope t /\
  forces s = forces t /\ open s = open t /\ waiting s = waiting t.

Lemma only_all p : only (fun _ => True) p.
Proof. induction p; constructor; auto. Qed.

Section Coverage.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable rule : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.
Hypothesis rule_ext : forall g g' q, (forall f, g f = g' f) -> rule g q = rule g' q.

Ltac alike_split := split; [|split; [|split; [|split; [|split]]]].

Theorem readings_decide s p o s1 t :
  run improve final rule declare s p o s1 -> alike s t ->
  exists t1, run improve final rule declare t p o t1 /\ alike s1 t1.
Proof.
  intros H A. eapply (simulate improve final rule declare (fun _ => True) (fun g q => only_all _) alike eq); eauto using only_all.
  - intros a b q o0 a1 [Ff [Fc [Fs [Fx [Fo Fw]]]]] _ e.
    destruct q; simpl in e; try discriminate; inversion e; subst; clear e; simpl;
      unfold entry, maker; rewrite ?Ff, ?Fc, ?Fs, ?Fx, ?Fo; eexists; (split; [reflexivity |]);
      unfold with_place; alike_split; simpl; auto.
  - intros a b f v [_ [_ [_ [_ [Fo _]]]]] _. unfold may_tell, maker. rewrite Fo. auto.
  - intros a b f0 v [Ff [Fc [Fs [Fx [Fo Fw]]]]] _. set (f := fact_code f0) in *. unfold tell_fact. rewrite Ff.
    destruct (find (facts b) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|];
      simpl; auto; alike_split; simpl; auto; intros g; destruct (Nat.eqb g f); auto.
  - intros a b p0 [Ff [Fc [Fs [Fx [Fo Fw]]]]] _. destruct p0; simpl; rewrite ?Fs;
      [| | destruct (nth_error (scope b) level) as [[? ? []]|] |]; auto;
      unfold with_scope; alike_split; simpl; auto; congruence.
  - intros a b a1 b1 [Ff [Fc [Fs [Fx [Fo Fw]]]]] [Ff' [Fc' [Fs' [Fx' [Fo' Fw']]]]].
    unfold restore. alike_split; simpl; auto.
  - intros a b a1 b1 [Ff [Fc [Fs [Fx [Fo Fw]]]]] [Ff' [Fc' [Fs' [Fx' [Fo' Fw']]]]].
    unfold back. alike_split; simpl; auto.
  - intros a b a1 b1 [Ff [Fc [Fs [Fx [Fo Fw]]]]] [Ff' [Fc' [Fs' [Fx' [Fo' Fw']]]]].
    unfold with_place. alike_split; simpl; auto.
  - intros a b q us [_ [_ [Fs _]]] _. rewrite Fs. auto.
  - intros a b v [Ff [Fc [Fs [Fx [Fo Fw]]]]]. unfold viewed. alike_split; simpl; auto.
  - intros a b q us v [_ [_ [_ [_ [Fo _]]]]] _ _. rewrite Fo. auto.
  - intros a b k x [Ff [Fc [Fs [Fx [Fo Fw]]]]] _. unfold opened. alike_split; simpl; auto; congruence.
  - intros a b a1 b1 [Ff [Fc [Fs [Fx [Fo Fw]]]]] [Ff' [Fc' [Fs' [Fx' [Fo' Fw']]]]].
    unfold closed. alike_split; simpl; auto; congruence.
  - intros a b q0 Ar. apply rule_ext. intros f. pose proof Ar as [Ff _]. unfold sealed_facts. rewrite Ff. auto.
  - intros a b q us x f [Ff [Fc [Fs [Fx [Fo Fw]]]]] _. unfold keep, with_place. rewrite Fs, Fx. alike_split; simpl; auto; congruence.
  - intros a b a1 b1 k [_ [_ [_ [_ [Fo _]]]]] [_ [_ [_ [_ [_ Fw']]]]]. rewrite Fo, Fw'.
    destruct (kept_inside k (open b) (waiting b1)); auto.
  - intros a b f [_ [_ [_ [Fx [_ Fw]]]]]. unfold woken. rewrite Fw. apply Forall2_same.
  - intros a b [_ [_ [_ [_ [_ Fw]]]]]. rewrite Fw. apply Forall2_same.
  - intros a b c c' [Ff [Fc [Fs [Fx [Fo Fw]]]]] E. subst.
    split; [| split; [auto | split; [auto | split; [auto | exact Logic.I]]]].
    unfold rescope. rewrite Fw. alike_split; simpl; auto.
  - intros a b [Ff [Fc [Fs [Fx [Fo Fw]]]]]. unfold set_aside. alike_split; simpl; auto.
  - intros a b a1 b1 [Ff [Fc [Fs [Fx [Fo Fw]]]]] [Ff' [Fc' [Fs' [Fx' [Fo' Fw']]]]]. unfold rejoined. alike_split; simpl; auto; congruence.
  - intros c c' E. subst. auto.
Qed.

End Coverage.

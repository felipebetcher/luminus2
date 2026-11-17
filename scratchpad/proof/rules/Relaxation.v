(* A relaxation only admits; a feature that only turns answers into
   refusals or refusals into answers changes no answer both admit.

   A relaxation answers where the base refuses: a sort fits a higher one
   (cumulativity), a function is equal to its expansion (eta). Here the
   two languages' rules are related step by step (`differs`): the same
   program, but that where one refuses the other may do anything. A
   relaxation's rules differ from the base's only where the base
   refuses (`relaxes`); a restriction's only where it refuses itself
   (Restriction.v); a feature may do both.

   - `relaxation_only_admits`: in a strict base, what the base answers,
     the relaxed language answers the same, to the same store.
   - `common_answers_agree`: where both languages are strict and their
     rules differ only by refusals, what both answer they answer alike,
     to the same store. So a feature that is both a restriction and a
     relaxation of one question still changes no answer, only whether
     there is one.
   - `relaxing_a_no_changes_answers`: a question whose "no" is an
     answer (`Ok 0`), not a refusal, relaxed to "yes", makes a base rule
     that goes another way on that "no" refuse a program the base
     admits. A relaxation of a yes or no question that the base branches
     on is none of the kinds: it changes answers both ways.

   Strictness is Restriction.v's: a refusal or a wait of a question a
   rule asked, of a body put in force and of a try ends the rule. *)
From Stdlib Require Import List Arith.
From Proof Require Import Model Restriction.
Import ListNotations.

Section Relaxation.
Variable join : nat -> nat -> option nat.

(* The first program is the second, but that where either refuses, the
   other may do anything. *)
Inductive differs : prog -> prog -> Prop :=
  | differs_same p : differs p p
  | differs_first_refuses p : differs (Ret Wrong) p
  | differs_second_refuses p : differs p (Ret Wrong)
  | differs_ask q k2 k1 : (forall x, differs (k2 x) (k1 x)) -> differs (Ask q k2) (Ask q k1)
  | differs_tell f v k2 k1 : (forall x, differs (k2 x) (k1 x)) -> differs (Tell f v k2) (Tell f v k1)
  | differs_put p b k2 k1 : (forall x, differs (k2 x) (k1 x)) -> differs (Put p b k2) (Put p b k1)
  | differs_attempt b k2 k1 : (forall x, differs (k2 x) (k1 x)) -> differs (Attempt b k2) (Attempt b k1).

(* The first program answers where the second refuses, and is otherwise
   the second. *)
Inductive relaxes : prog -> prog -> Prop :=
  | relaxes_same p : relaxes p p
  | relaxes_where_refused p : relaxes p (Ret Wrong)
  | relaxes_ask q k2 k1 : (forall x, relaxes (k2 x) (k1 x)) -> relaxes (Ask q k2) (Ask q k1)
  | relaxes_tell f v k2 k1 : (forall x, relaxes (k2 x) (k1 x)) -> relaxes (Tell f v k2) (Tell f v k1)
  | relaxes_put p b k2 k1 : (forall x, relaxes (k2 x) (k1 x)) -> relaxes (Put p b k2) (Put p b k1)
  | relaxes_attempt b k2 k1 : (forall x, relaxes (k2 x) (k1 x)) -> relaxes (Attempt b k2) (Attempt b k1).

Local Hint Constructors relaxes : core.

Lemma not_answered_ends k r : (k Wrong = Ret Wrong) -> (forall f, k (Waits f) = Ret (Waits f)) ->
  forall rule s r2 s2, run join rule s (k r) r2 s2 -> answered r2 -> answered r.
Proof.
  intros W F rule s r2 s2 H N. destruct r as [v| |f]; simpl; auto;
    [rewrite W in H | rewrite F in H]; inversion H; subst; simpl in N; auto.
Qed.

Section Two.
Variables base relaxed : nat -> prog.
Hypothesis strict_base : forall q, strict (base q).

(* ----------------------------------------------- a relaxation only admits *)

Section Admits.
Hypothesis relaxed_rules : forall q, relaxes (relaxed q) (base q).

Theorem relaxed_follows :
  forall s p1 r s1, run join base s p1 r s1 ->
  answered r -> strict p1 -> forall p2, relaxes p2 p1 -> run join relaxed s p2 r s1.
Proof.
  apply (run_mut join base
    (fun s p1 r s1 _ => answered r -> strict p1 -> forall p2, relaxes p2 p1 -> run join relaxed s p2 r s1)
    (fun s Q r s1 _ => (forall q, Q = Ruled q -> answered r) -> asked join relaxed s Q r s1));
    [intros s r N S p2 Rl
    |intros s Q k r s1 r2 s2 Ha IHa Hk IHk N S p2 Rl
    |intros s f v k s1 r2 s2 e Hk IHk N S p2 Rl
    |intros s f v k r2 s2 e Hk IHk N S p2 Rl
    |intros s p body k s0 r s1 r2 s2 e Hb IHb Hk IHk N S p2 Rl
    |intros s p body k r2 s2 e Hk IHk N S p2 Rl
    |intros s body k r s1 r2 s2 Hb IHb Hk IHk N S p2 Rl
    |intros s Q r s1 e W
    |intros s q r s1 n Hb IHb W
    |intros s q i W].
  - inversion Rl; subst; [constructor | simpl in N; contradiction].
  - assert (Sk : forall x, strict (k x)) by (inversion S; auto).
    assert (W : forall q, Q = Ruled q -> answered r).
    { intros q E. subst. inversion S as [|q0 k0 Wk Fk Sk0|q0 k0 Nq Sk0| | |]; subst;
        [eapply not_answered_ends; eauto | destruct (Nq q eq_refl)]. }
    inversion Rl; subst; eapply run_ask; eauto.
  - assert (Sk : forall x, strict (k x)) by (inversion S; auto).
    inversion Rl; subst; eapply run_tell; eauto.
  - assert (Sk : forall x, strict (k x)) by (inversion S; auto).
    inversion Rl; subst; eapply run_tell_refused; eauto.
  - inversion S as [| | | |p0 b0 k0 Sb Wk Fk Sk|]; subst.
    assert (Nr : answered r) by (eapply not_answered_ends; eauto).
    inversion Rl; subst; eapply run_put; eauto.
  - assert (Sk : forall x, strict (k x)) by (inversion S; auto).
    inversion Rl; subst; eapply run_put_refused; eauto.
  - inversion S as [| | | | |b0 k0 Sb Wk Fk Sk]; subst.
    assert (Nr : answered r) by (eapply not_answered_ends; eauto).
    inversion Rl; subst; (eapply run_attempt; [apply IHb; auto | apply IHk; auto]).
  - apply asked_here. auto.
  - apply asked_ruled; auto. apply IHb; auto. apply (W q eq_refl).
  - destruct (W q eq_refl).
Qed.

(* What the base answers, the relaxed language answers the same, to the
   same store. *)
Theorem relaxation_only_admits s p r s1 :
  strict p -> run join base s p r s1 -> answered r -> run join relaxed s p r s1.
Proof. intros S H N. eapply relaxed_follows; eauto. Qed.

End Admits.

(* ------------------------------------- answers that both give, alike *)

Section Both.
Hypothesis strict_relaxed : forall q, strict (relaxed q).
Hypothesis differ_rules : forall q, differs (relaxed q) (base q).

Theorem both_agree :
  forall s p1 r1 s1, run join base s p1 r1 s1 ->
  answered r1 -> strict p1 -> forall p2 r2 s2, run join relaxed s p2 r2 s2 -> answered r2 -> strict p2 ->
  differs p2 p1 -> r1 = r2 /\ s1 = s2.
Proof.
  apply (run_mut join base
    (fun s p1 r1 s1 _ => answered r1 -> strict p1 -> forall p2 r2 s2, run join relaxed s p2 r2 s2 -> answered r2 ->
       strict p2 -> differs p2 p1 -> r1 = r2 /\ s1 = s2)
    (fun s Q r1 s1 _ => (forall q, Q = Ruled q -> answered r1) -> forall r2 s2, asked join relaxed s Q r2 s2 ->
       (forall q, Q = Ruled q -> answered r2) -> r1 = r2 /\ s1 = s2));
    [intros s r N S p2 r2 s2 H2 N2 S2 D
    |intros s Q k r s1 r2 s2 Ha IHa Hk IHk N S p2 r3 s3 H2 N2 S2 D
    |intros s f v k s1 r2 s2 e Hk IHk N S p2 r3 s3 H2 N2 S2 D
    |intros s f v k r2 s2 e Hk IHk N S p2 r3 s3 H2 N2 S2 D
    |intros s p body k s0 r s1 r2 s2 e Hb IHb Hk IHk N S p2 r3 s3 H2 N2 S2 D
    |intros s p body k r2 s2 e Hk IHk N S p2 r3 s3 H2 N2 S2 D
    |intros s body k r s1 r2 s2 Hb IHb Hk IHk N S p2 r3 s3 H2 N2 S2 D
    |intros s Q r s1 e W r2 s2 H2 W2
    |intros s q r s1 n Hb IHb W r2 s2 H2 W2
    |intros s q i W r2 s2 H2 W2].
  (* The case of the base's run, against the case of the relaxed run. *)
  - inversion D; subst.
    + inversion H2; subst. auto.
    + inversion H2; subst. simpl in N2. contradiction.
    + simpl in N. contradiction.
  - assert (Sk : forall x, strict (k x)) by (inversion S; auto).
    assert (W : forall q, Q = Ruled q -> answered r).
    { intros q E. subst. inversion S as [|q0 k0 Wk Fk Sk0|q0 k0 Nq Sk0| | |]; subst;
        [eapply not_answered_ends; eauto | destruct (Nq q eq_refl)]. }
    assert (Gen : forall k2, (forall x, differs (k2 x) (k x)) -> strict (Ask Q k2) ->
                  run join relaxed s (Ask Q k2) r3 s3 -> r2 = r3 /\ s2 = s3).
    { intros k2 Dk S2' H2'. assert (Sk2 : forall x, strict (k2 x)) by (inversion S2'; auto).
      inversion H2' as [|s0 Q0 k0 x s1' r4 s4 Ha2 Hk2| | | | |]; subst.
      assert (W2 : forall q, Q = Ruled q -> answered x).
      { intros q E. subst. inversion S2' as [|q0 k0 Wk Fk Sk0|q0 k0 Nq Sk0| | |]; subst;
          [eapply not_answered_ends; eauto | destruct (Nq q eq_refl)]. }
      destruct (IHa W x s1' Ha2 W2) as [<- <-].
      eapply IHk; eauto. }
    inversion D; subst.
    + apply (Gen k); auto. intros. constructor.
    + inversion H2; subst. simpl in N2. contradiction.
    + eapply Gen; eauto.
  - assert (Sk : forall x, strict (k x)) by (inversion S; auto).
    assert (Gen : forall k2, (forall x, differs (k2 x) (k x)) -> strict (Tell f v k2) ->
                  run join relaxed s (Tell f v k2) r3 s3 -> r2 = r3 /\ s2 = s3).
    { intros k2 Dk S2' H2'. assert (Sk2 : forall x, strict (k2 x)) by (inversion S2'; auto).
      inversion H2' as [| |s0 f0 v0 k0 s1' r4 s4 e2 Hk2|s0 f0 v0 k0 r4 s4 e2 Hk2| | |]; subst; rewrite e in e2; inversion e2; subst.
      eapply IHk; eauto. }
    inversion D; subst.
    + apply (Gen k); auto. intros. constructor.
    + inversion H2; subst. simpl in N2. contradiction.
    + eapply Gen; eauto.
  - assert (Sk : forall x, strict (k x)) by (inversion S; auto).
    assert (Gen : forall k2, (forall x, differs (k2 x) (k x)) -> strict (Tell f v k2) ->
                  run join relaxed s (Tell f v k2) r3 s3 -> r2 = r3 /\ s2 = s3).
    { intros k2 Dk S2' H2'. assert (Sk2 : forall x, strict (k2 x)) by (inversion S2'; auto).
      inversion H2' as [| |s0 f0 v0 k0 s1' r4 s4 e2 Hk2|s0 f0 v0 k0 r4 s4 e2 Hk2| | |]; subst; rewrite e in e2; [discriminate |].
      eapply IHk; eauto. }
    inversion D; subst.
    + apply (Gen k); auto. intros. constructor.
    + inversion H2; subst. simpl in N2. contradiction.
    + eapply Gen; eauto.
  - inversion S as [| | | |p0 b0 k0 Sb Wk Fk Sk|]; subst.
    assert (Nr : answered r) by (eapply not_answered_ends; eauto).
    assert (Gen : forall k2, (forall x, differs (k2 x) (k x)) -> strict (Put p body k2) ->
                  run join relaxed s (Put p body k2) r3 s3 -> r2 = r3 /\ s2 = s3).
    { intros k2 Dk S2' H2'. inversion S2' as [| | | |p0 b0 k0 Sb2 Wk2 Fk2 Sk2|]; subst.
      inversion H2' as [| | | |s' p0 b0 k0 s0' x s1' r4 s4 e2 Hb2 Hk2|s' p0 b0 k0 r4 s4 e2 Hk2|]; subst;
        rewrite e in e2; inversion e2; subst.
      assert (Nx : answered x) by (eapply not_answered_ends; eauto).
      destruct (IHb Nr Sb body x s1' Hb2 Nx Sb (differs_same body)) as [<- <-].
      eapply IHk; eauto. }
    inversion D; subst.
    + apply (Gen k); auto. intros. constructor.
    + inversion H2; subst. simpl in N2. contradiction.
    + eapply Gen; eauto.
  - assert (Sk : forall x, strict (k x)) by (inversion S; auto).
    assert (Gen : forall k2, (forall x, differs (k2 x) (k x)) -> strict (Put p body k2) ->
                  run join relaxed s (Put p body k2) r3 s3 -> r2 = r3 /\ s2 = s3).
    { intros k2 Dk S2' H2'. assert (Sk2 : forall x, strict (k2 x)) by (inversion S2'; auto).
      inversion H2' as [| | | |s' p0 b0 k0 s0' x s1' r4 s4 e2 Hb2 Hk2|s' p0 b0 k0 r4 s4 e2 Hk2|]; subst;
        rewrite e in e2; [discriminate |].
      eapply IHk; eauto. }
    inversion D; subst.
    + apply (Gen k); auto. intros. constructor.
    + inversion H2; subst. simpl in N2. contradiction.
    + eapply Gen; eauto.
  - inversion S as [| | | | |b0 k0 Sb Wk Fk Sk]; subst.
    assert (Nr : answered r) by (eapply not_answered_ends; eauto).
    assert (Gen : forall k2, (forall x, differs (k2 x) (k x)) -> strict (Attempt body k2) ->
                  run join relaxed s (Attempt body k2) r3 s3 -> r2 = r3 /\ s2 = s3).
    { intros k2 Dk S2' H2'. inversion S2' as [| | | | |b0 k0 Sb2 Wk2 Fk2 Sk2]; subst.
      inversion H2' as [| | | | | |s' b0 k0 x s1' r4 s4 Hb2 Hk2]; subst.
      assert (Nx : answered x) by (eapply not_answered_ends; eauto).
      destruct (IHb Nr Sb body x s1' Hb2 Nx Sb (differs_same body)) as [<- <-].
      eapply IHk; eauto. }
    inversion D; subst.
    + apply (Gen k); auto. intros. constructor.
    + inversion H2; subst. simpl in N2. contradiction.
    + eapply Gen; eauto.
  - inversion H2 as [s' Q' r' s1' e2| |]; subst; [rewrite e in e2; inversion e2; auto | simpl in e; discriminate | simpl in e; discriminate].
  - inversion H2 as [s' Q' r' s1' e2|s' q' r' s1' n' Hb2|]; subst; [simpl in e2; discriminate | | contradiction].
    destruct (IHb (W q eq_refl) (strict_base q) (relaxed q) r2 s1' Hb2 (W2 q eq_refl) (strict_relaxed q) (differ_rules q)) as [<- <-].
    auto.
  - destruct (W q eq_refl).
Qed.

(* What both languages answer, they answer alike, to the same store. *)
Theorem common_answers_agree s p r1 s1 r2 s2 :
  strict p -> run join base s p r1 s1 -> answered r1 -> run join relaxed s p r2 s2 -> answered r2 ->
  r1 = r2 /\ s1 = s2.
Proof. intros S H1 N1 H2 N2. eapply both_agree; eauto. constructor. Qed.


End Both.
End Two.

(* --------------------------------------------- relaxing a "no" answer *)

Section No.

(* Question 1 is a yes or no question; question 2's rule goes another
   way on its "no". *)
Definition branches (yes : nat) (q : nat) : prog :=
  match q with
  | 1 => Ret (Ok yes)
  | 2 => Ask (Ruled 1) (fun r => match r with Ok 0 => Ret (Ok 7) | Ok _ => Ret Wrong | e => Ret e end)
  | _ => Ret Wrong
  end.

Definition empty_state := State [] 0 [] [] [].

Theorem relaxing_a_no_changes_answers :
  (exists s1, run join (branches 0) empty_state (Ask (Ruled 2) (fun r => Ret r)) (Ok 7) s1) /\
  (exists s1, run join (branches 1) empty_state (Ask (Ruled 2) (fun r => Ret r)) Wrong s1).
Proof.
  split; eexists; (eapply run_ask; [apply asked_ruled; [simpl; auto |] | constructor]); simpl;
    (eapply run_ask; [apply asked_ruled; [simpl; intros [E|[]]; discriminate | constructor] | constructor]).
Qed.

End No.

End Relaxation.

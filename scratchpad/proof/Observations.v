(* One read: an observation of a fact that no raise changes.

   A rule reads a fact by an observation: a function of the fact's value
   that answers or waits, and that, once it answers, answers the same of
   every value above (`stable`). `AtLeast v` and `Final` are two of them:
   the first by the join's laws (`at_least_stable`), the second by
   `final_is_kept`, which is exactly its stability (`final_is_kept_iff`).
   The rigid head of a hole in the store of equations is a third
   (Machine.v, "the holes"), with entailment for `up`; that it is stable
   is the theorem of unification that two heads apart do not unify, which
   this file does not prove.

   A stable observation reads the same in every order that answers it:
   where two runs end below a common store, what each read is the same
   (`stable_reads_alike`). These are the threshold reads of LVars (Kuper
   and Newton, "LVars: lattice-based data structures for deterministic
   parallelism", FHPC 2013): a stable observation is a threshold set of
   pairwise incompatible elements, one for each answer. A read of a set
   declared read whole is no such observation: the value itself is not
   stable where the join moves (`value_is_not_stable`), and Machine.v
   answers it by freezing at quiescence instead. *)
From Proof Require Import Design.

Section Observations.
Variable improve : nat -> nat -> nat -> option nat.
Hypothesis laws : join_laws improve.

Definition stable (f : nat) (o : nat -> option nat) :=
  forall v w r, up improve f v w -> o v = Some r -> o w = Some r.

Definition at_least_read (f v w : nat) : option nat := if at_least improve f v w then Some 0 else None.
Definition final_read (final : nat -> nat -> bool) (f w : nat) : option nat := if final f w then Some w else None.

Lemma up_trans f a b c : up improve f a b -> up improve f b c -> up improve f a c.
Proof.
  destruct laws as (_ & _ & Assoc). unfold up. intros Hab Hbc.
  pose proof (Assoc f a b c) as E. rewrite Hab, Hbc in E. rewrite <- E. reflexivity.
Qed.

Lemma at_least_stable f v : stable f (at_least_read f v).
Proof.
  intros a b r Hab. unfold at_least_read.
  destruct (at_least improve f v a) eqn:A; [| discriminate]. intro E.
  apply at_least_reads_up in A.
  assert (B : at_least improve f v b = true) by (apply at_least_reads_up, (up_trans f v a b A Hab)).
  rewrite B. exact E.
Qed.

(* A value above which the join takes nothing is read final, and only
   such a value: `final_is_kept` and the stability of `Final` are one
   law. *)
Theorem final_is_kept_iff final : final_is_kept improve final <-> forall f, stable f (final_read final f).
Proof.
  destruct laws as (Idem & _ & Assoc). split.
  - intros K f v w r Hvw. unfold final_read. destruct (final f v) eqn:F; [| discriminate].
    intro E. injection E as <-. pose proof (K f v w w F Hvw) as <-. rewrite F. reflexivity.
  - intros S f v w u F J.
    assert (Up : up improve f v u).
    { unfold up. pose proof (Assoc f v v w) as E. rewrite Idem, J in E. symmetry. exact E. }
    pose proof (S f v u v Up) as R. unfold final_read in R. rewrite F in R.
    specialize (R eq_refl). destruct (final f u); [injection R as ->; reflexivity | discriminate].
Qed.

(* What a stable observation reads in two runs whose stores are below a
   common one is the same. *)
Theorem stable_reads_alike f o v1 v2 u r1 r2 :
  stable f o -> up improve f v1 u -> up improve f v2 u -> o v1 = Some r1 -> o v2 = Some r2 -> r1 = r2.
Proof.
  intros S U1 U2 R1 R2. pose proof (S _ _ _ U1 R1) as E1. pose proof (S _ _ _ U2 R2) as E2.
  rewrite E1 in E2. injection E2 as ->. reflexivity.
Qed.

(* The value itself, read now, is no observation where the join moves. *)
Theorem value_is_not_stable f a b : up improve f a b -> a <> b -> ~ stable f Some.
Proof. intros U N S. pose proof (S a b a U eq_refl) as E. injection E as E. apply N. symmetry. exact E. Qed.

End Observations.

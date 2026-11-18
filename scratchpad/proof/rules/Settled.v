(* Restriction, relaxation and both, of the settled verdict.

   Over Wakes.v's model: the store is a semilattice whose top stands for a
   refusal, a check is a monotone function from the store to what it
   tells, and a run joins in what a check tells until no check changes the
   store; every order of steps ends at the same store (`every_order_ends_
   alike`). The settled verdict of a language from a store is that end: a
   refusal where it is the top, an answer otherwise.

   - `restriction_settles`: with a restriction, the settled verdict is
     the base's, or a refusal. A veto is a check that tells nothing of the
     base, or refuses (tells the top); the base is blind to the
     restriction: its checks give the same from a store and from its base
     part, and tell only of the base.
   - `relaxation_settles`: with a relaxation, where the base's settled
     verdict is an answer, it is the same answer. A relaxed check is the
     base's check but where that one refuses.
   - `both_settle`: two languages whose checks are the same but where one
     of them refuses settle, where both answer, at the same answer.

   A veto that waits is a check that tells nothing until its fact is told,
   a monotone function like any other: "a veto is decided when it runs"
   was asked only by the stepwise proof (DRestrict.v), not by these. What
   carries these to Design.v is that a check of the design is such a
   function (DPersists.v). *)
From Stdlib Require Import List Relations.
From Proof Require Import Wakes.
Import ListNotations.
Set Warnings "-notation-for-abbreviation".

Section Settled.
Variable store : Type.
Variable join : store -> store -> store.
Hypothesis join_comm : forall a b, join a b = join b a.
Hypothesis join_assoc : forall a b c, join (join a b) c = join a (join b c).
Hypothesis join_idem : forall a, join a a = a.
(* A refusal: above everything. *)
Variable top : store.
Hypothesis top_above : forall a, join a top = top.

Notation below := (below store join).
Let btrans := @below_trans store join join_assoc.
Let bjoin := @below_join store join join_assoc.
Let banti := @below_antisym store join join_comm.
Let least := @the_end_is_least store join join_assoc.
Let rise := @runs_rise store join join_assoc join_idem.
Let reached := @reached_below store join join_assoc.

Definition monotone (c : store -> store) := forall a b, below a b -> below (c a) (c b).

(* The settled store of a language (its checks) from a store. *)
Definition settles (checks : list (store -> store)) (s0 s1 : store) :=
  runs store join checks s0 s1 /\ quiescent store join checks s1.

Lemma below_top a : below a top.
Proof. unfold Wakes.below. apply top_above. Qed.

Lemma top_below a : below top a -> a = top.
Proof. unfold Wakes.below. intros E. rewrite <- E, join_comm, top_above. auto. Qed.

(* A run of one language stays below a store where each of its checks,
   at each store the run reaches, tells nothing more. *)
Lemma run_stays_below checks s0 s q :
  runs store join checks s0 s -> below s0 q ->
  (forall c a, In c checks -> runs store join checks s0 a -> below a q -> below (c a) q) ->
  below s q.
Proof.
  intros R. induction R as [a b S | a | a b c R1 IH1 R2 IH2]; intros B H.
  - inversion S as [c a' I N]; subst. apply bjoin; auto.
    apply H; auto. apply rt_refl.
  - auto.
  - apply IH2; [apply IH1; auto |]. intros c0 a0 I R0 B0. apply H; auto. eapply rt_trans; eauto.
Qed.

(* -------------------------------------------------------- restriction *)

Section Restriction.
(* The base part of a store. *)
Variable base : store -> store.
Hypothesis base_join : forall a b, base (join a b) = join (base a) (base b).
Hypothesis base_idem : forall a, base (base a) = base a.
Hypothesis base_below : forall a, below (base a) a.
Hypothesis base_top : base top = top.
(* Nothing of the base. *)
Variable bottom : store.
Hypothesis bottom_below : forall a, join bottom a = a.

Variables (checks vetoes : list (store -> store)).
Hypothesis checks_monotone : forall c, In c checks -> monotone c.
Hypothesis vetoes_monotone : forall c, In c vetoes -> monotone c.
(* The base is blind to the restriction, and tells only of the base. *)
Hypothesis blind : forall c a, In c checks -> c a = c (base a).
Hypothesis of_the_base : forall c a, In c checks -> base (c a) = c a.
(* A veto tells nothing of the base, or refuses. *)
Hypothesis veto : forall v a, In v vetoes -> v a = top \/ base (v a) = bottom.

Lemma base_monotone a b : below a b -> below (base a) (base b).
Proof. unfold Wakes.below. intros E. rewrite <- base_join, E. auto. Qed.

Lemma mono_of (cs : list (store -> store)) :
  (forall c, In c cs -> monotone c) -> forall c a b, In c cs -> below a b -> below (c a) (c b).
Proof. intros M c a b I. apply M. auto. Qed.

Lemma join_top a : join top a = top.
Proof. rewrite join_comm. apply top_above. Qed.

Definition top_or_under q s := s = top \/ below (base s) q.

Lemma step_keeps q a b :
  (forall c, In c checks -> below (c q) q) ->
  step store join (checks ++ vetoes) a b -> top_or_under q a -> top_or_under q b.
Proof.
  intros Q St P. inversion St as [c a' I N]; subst. clear St N.
  destruct P as [T | B]; [left; subst; apply join_top |].
  apply in_app_or in I. destruct I as [I | I].
  - right. rewrite base_join, (of_the_base c a I), (blind c a I).
    apply bjoin; auto. apply (btrans _ (c q)); [| apply Q; auto].
    apply checks_monotone; auto.
  - destruct (veto c a I) as [T | E].
    + left. rewrite T. apply top_above.
    + right. rewrite base_join, E, join_comm, bottom_below. auto.
Qed.

Lemma runs_keep q s0 s :
  (forall c, In c checks -> below (c q) q) ->
  runs store join (checks ++ vetoes) s0 s -> top_or_under q s0 -> top_or_under q s.
Proof.
  intros Q R. induction R as [a b St | a | a b c Ra IHa Rb IHb]; intros P; auto.
  eapply step_keeps; eauto.
Qed.

(* With the restriction, the settled verdict is the base's, or a
   refusal. *)
Theorem restriction_settles s0 s1 s2 :
  base s0 = s0 ->
  settles (checks ++ vetoes) s0 s1 -> settles checks s0 s2 ->
  s1 = top \/ base s1 = s2.
Proof.
  intros S0 [R1 Q1] [R2 Q2].
  destruct (runs_keep s2 s0 s1 Q2 R1) as [T | D].
  { right. rewrite S0. apply rise in R2; auto. }
  { left. auto. }
  right. apply banti; auto.
  apply (least checks (mono_of checks checks_monotone) s0); auto.
  - rewrite <- S0. apply base_monotone. apply rise in R1; auto.
  - intros c I. rewrite (blind c (base s1) I), base_idem, <- (blind c s1 I), <- (of_the_base c s1 I).
    apply base_monotone. apply Q1. apply in_or_app. auto.
Qed.

End Restriction.

(* -------------------------------------------------- pairs of checks *)

Lemma paired_left {A B} (P : A -> B -> Prop) l m x : Forall2 P l m -> In x l -> exists y, In y m /\ P x y.
Proof.
  induction 1 as [|a b l m Pab _ IH]; simpl; [contradiction |]. intros [<- | I]; [eauto |].
  destruct (IH I) as [y [Iy Py]]. eauto.
Qed.

Lemma paired_right {A B} (P : A -> B -> Prop) l m y : Forall2 P l m -> In y m -> exists x, In x l /\ P x y.
Proof.
  induction 1 as [|a b l m Pab _ IH]; simpl; [contradiction |]. intros [<- | I]; [eauto |].
  destruct (IH I) as [x [Ix Px]]. eauto.
Qed.

Lemma not_top_below a b : below a b -> b <> top -> a <> top.
Proof. intros B N E. subst. apply N. apply top_below. auto. Qed.

(* --------------------------------------------------------- relaxation *)

Section Relaxation.
Variables (checks relaxed : list (store -> store)).
Hypothesis checks_monotone : forall c, In c checks -> monotone c.
Hypothesis relaxed_monotone : forall c, In c relaxed -> monotone c.
(* Each relaxed check is the base's check but where that one refuses. *)
Definition relaxes (c c' : store -> store) := forall a, c a <> top -> c' a = c a.
Hypothesis paired : Forall2 relaxes checks relaxed.

(* With the relaxation, where the base's settled verdict is an answer,
   it is the same answer. *)
Theorem relaxation_settles s0 s1 s2 :
  settles checks s0 s2 -> s2 <> top -> settles relaxed s0 s1 -> s1 = s2.
Proof.
  intros [R2 Q2] N [R1 Q1].
  assert (D : below s1 s2).
  { apply (least relaxed (mono_of relaxed relaxed_monotone) s0); auto; [apply rise in R2; auto |].
    intros c' I'. destruct (paired_right _ _ _ _ paired I') as [c [I P]].
    rewrite P; [apply Q2; auto |]. eapply not_top_below; eauto. }
  apply banti; auto.
  apply (least checks (mono_of checks checks_monotone) s0); auto; [apply rise in R1; auto |].
  intros c I. destruct (paired_left _ _ _ _ paired I) as [c' [I' P]].
  assert (Nc : c s1 <> top).
  { apply (not_top_below _ s2); auto. apply (btrans _ (c s2)); [apply checks_monotone; auto | apply Q2; auto]. }
  rewrite <- (P s1 Nc). apply Q1. auto.
Qed.

End Relaxation.

(* --------------------------------------------------------------- both *)

Section Both.
Variables (checks others : list (store -> store)).
Hypothesis checks_monotone : forall c, In c checks -> monotone c.
Hypothesis others_monotone : forall c, In c others -> monotone c.
(* Two checks that are the same but where one of them refuses. *)
Definition agree (c c' : store -> store) := forall a, c a <> top -> c' a <> top -> c a = c' a.
Hypothesis paired : Forall2 agree checks others.

Lemma one_below_other (l m : list (store -> store)) s0 s1 s2 :
  (forall c, In c l -> monotone c) -> (forall c, In c m -> monotone c) ->
  (forall c, In c l -> exists c', In c' m /\ agree c c') ->
  settles l s0 s1 -> s1 <> top -> settles m s0 s2 -> s2 <> top -> below s1 s2.
Proof.
  intros Ml Mm Pl [R1 Q1] N1 [R2 Q2] N2.
  apply (run_stays_below l s0); auto; [apply rise in R2; auto |].
  intros c a I Ra Ba. destruct (Pl c I) as [c' [I' P]].
  assert (A1 : below a s1) by (apply (reached l (mono_of l Ml) s0); auto; apply rise in R1; auto).
  assert (Nc : c a <> top).
  { apply (not_top_below _ s1); auto. apply (btrans _ (c s1)); [apply Ml; auto | apply Q1; auto]. }
  assert (Nc' : c' a <> top).
  { apply (not_top_below _ s2); auto. apply (btrans _ (c' s2)); [apply Mm; auto | apply Q2; auto]. }
  rewrite (P a Nc Nc'). apply (btrans _ (c' s2)); [apply Mm; auto | apply Q2; auto].
Qed.

(* Where both languages settle at an answer, it is the same answer. *)
Theorem both_settle s0 s1 s2 :
  settles checks s0 s1 -> s1 <> top -> settles others s0 s2 -> s2 <> top -> s1 = s2.
Proof.
  intros S1 N1 S2 N2. apply banti.
  - apply (one_below_other checks others s0); auto. intros c I. apply (paired_left _ _ _ _ paired I).
  - apply (one_below_other others checks s0); auto. intros c' I'.
    destruct (paired_right _ _ _ _ paired I') as [c [I P]]. exists c. split; auto.
    intros a N' N. symmetry. apply P; auto.
Qed.

End Both.

End Settled.

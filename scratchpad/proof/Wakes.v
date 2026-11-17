(* Waking in any order: checks that wake checks.

   The store is a value of a semilattice: each fact joined, and a top
   that stands for a refusal. A pending check is a function from the
   store to what it tells; a check that waits on a fact tells nothing
   while the fact is not told, so a check woken that tells what another
   waits on wakes it. A step joins into the store what one check tells,
   where that changes the store; a run ends where no check would change
   it (the store is quiescent). Any order of steps is allowed.

   Assumed of checks: each is monotone (a store that says more makes it
   tell no less; a refusal is telling top). Without it the claim is false
   (`check_not_monotone_depends_on_order`, Waiting.v).

   - `every_order_ends_alike`: every run that ends, in any order, ends at
     the least quiescent store above where it began. So the order the
     engine wakes checks in changes no fact, and refused in one order is
     refused in every order.
   - `every_order_ends`: where the store has no strictly rising chain
     without end (each fact improves finitely often, and finitely many
     facts are told), every order of steps ends. That is what the
     assumption asks of a feature's join. *)
From Stdlib Require Import List Arith Relations Wellfounded.
Import ListNotations.

Section Wakes.
Variable store : Type.
Variable join : store -> store -> store.
Hypothesis join_comm : forall a b, join a b = join b a.
Hypothesis join_assoc : forall a b c, join (join a b) c = join a (join b c).
Hypothesis join_idem : forall a, join a a = a.

Definition below a b := join a b = b.

Lemma below_refl a : below a a.
Proof. apply join_idem. Qed.

Lemma below_trans a b c : below a b -> below b c -> below a c.
Proof. unfold below. intros x y. rewrite <- y, <- join_assoc, x. auto. Qed.

Lemma below_antisym a b : below a b -> below b a -> a = b.
Proof. unfold below. intros x y. rewrite <- x, join_comm. auto. Qed.

Lemma below_join a b c : below a c -> below b c -> below (join a b) c.
Proof. unfold below. intros x y. rewrite join_assoc, y, x. auto. Qed.

Lemma join_above a b : below a (join a b).
Proof. unfold below. rewrite <- join_assoc, join_idem. auto. Qed.

Variable checks : list (store -> store).
Hypothesis monotone : forall c a b, In c checks -> below a b -> below (c a) (c b).

Definition quiescent (s : store) := forall c, In c checks -> below (c s) s.

(* One step: a check whose tells change the store has them joined in. *)
Inductive step : store -> store -> Prop :=
  | step_check c s : In c checks -> join s (c s) <> s -> step s (join s (c s)).

Definition runs := clos_refl_trans store step.

(* Every store a run reaches is below every quiescent store above where
   it began. *)
Lemma reached_below s0 s q : runs s0 s -> below s0 q -> quiescent q -> below s q.
Proof.
  intros R. induction R as [a b S | a | a b c R1 IH1 R2 IH2]; intros B Q.
  - inversion S as [c a' I N]; subst. apply below_join; auto.
    apply (below_trans _ (c q)); [apply monotone | apply Q]; auto.
  - auto.
  - apply IH2; auto.
Qed.

Lemma runs_rise s0 s : runs s0 s -> below s0 s.
Proof.
  induction 1 as [a b S | a | a b c R1 IH1 R2 IH2].
  - inversion S; subst. apply join_above.
  - apply below_refl.
  - eapply below_trans; eauto.
Qed.

(* Every run that ends, in any order, ends at the same store: the least
   quiescent store above where it began. *)
Theorem every_order_ends_alike s0 s1 s2 :
  runs s0 s1 -> quiescent s1 -> runs s0 s2 -> quiescent s2 -> s1 = s2.
Proof.
  intros R1 Q1 R2 Q2. apply below_antisym.
  - apply (reached_below s0); auto. apply runs_rise. auto.
  - apply (reached_below s0); auto. apply runs_rise. auto.
Qed.

Theorem the_end_is_least s0 s1 :
  runs s0 s1 -> quiescent s1 -> forall q, below s0 q -> quiescent q -> below s1 q.
Proof. intros R Q q B Q'. apply (reached_below s0); auto. Qed.

(* Where no strictly rising chain goes on without end, no order of steps
   goes on without end. *)
Definition rises a b := below a b /\ a <> b.

Theorem every_order_ends :
  well_founded (fun b a => rises a b) -> well_founded (fun b a => step a b).
Proof.
  intros W. intros a. induction (W a) as [a _ IH]. constructor. intros b S.
  apply IH. inversion S as [c a' I N]; subst. split; [apply join_above |]. intros e. apply N. auto.
Qed.

End Wakes.

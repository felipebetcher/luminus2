(* Join and cycles: what improving facts, several rules and cycles force.

   - `order_free_iff`: telling a fact's answers in any order leaves the
     same answer exactly where the join satisfies one law: joining a then
     b to what is known gives what joining b then a gives. Any system
     whose answer is free of the order things were told in has a join
     with this law, and that law is all it needs. The same holds of
     several rules that answer one question (the law `Every`): their
     answers are told to it, in an order nothing should depend on.
   - `told_twice_iff`: telling an answer again changes nothing exactly
     where the join is idempotent on what it already holds.
   - `cycle_answer_is_least`: a question that asks itself, answered by
     starting from what it assumes and finding its answer again, joined
     with what it had, until nothing changes, ends at the least answer
     above the assumption that the rule cannot raise. Any system that
     answers cycles with that answer gives this one. *)
From Stdlib Require Import List Arith Lia Permutation.
Import ListNotations.

Section Order.
Variable value : Type.
Variable join : value -> value -> value.

Definition tell_all (x : value) (vs : list value) := fold_left join vs x.

Theorem order_free_iff :
  (forall x vs vs', Permutation vs vs' -> tell_all x vs = tell_all x vs') <->
  (forall x a b, join (join x a) b = join (join x b) a).
Proof.
  split.
  - intros P x a b. apply (P x [a; b] [b; a]). constructor.
  - intros L z vs vs' P. revert z. induction P; intros z; simpl; auto.
    + rewrite L. auto.
    + rewrite IHP1. auto.
Qed.

Theorem told_twice_iff :
  (forall x vs v, In v vs -> tell_all (tell_all x vs) [v] = tell_all x vs) <->
  (forall x v, join (join x v) v = join x v) /\
  (forall x vs v, In v vs -> join (tell_all x vs) v = tell_all x vs).
Proof.
  split.
  - intros T. split.
    + intros x v. apply (T x [v] v). left. auto.
    + intros x vs v I. apply (T x vs v I).
  - intros [_ T] x vs v I. apply T. auto.
Qed.

End Order.

(* ------------------------------------------------------------ cycles *)

Section Cycle.
(* Answers ordered by how much they say; the rule, as the cycle sees it,
   gives an answer from what it assumes, and never more than `top`. *)
Variable rule : nat -> nat.
Variable top : nat.
Hypothesis monotone : forall a b, a <= b -> rule a <= rule b.
Hypothesis bounded : forall a, rule a <= top.

(* Found again from what it had, joined with what it had. *)
Definition again (a : nat) := Nat.max a (rule a).

Fixpoint rounds (n a : nat) := match n with 0 => a | S n => rounds n (again a) end.

Lemma again_grows a : a <= again a.
Proof. unfold again. lia. Qed.

Lemma rounds_succ n a : rounds (S n) a = again (rounds n a).
Proof. revert a. induction n as [|n IH]; intros a; simpl in *; auto. Qed.

Lemma rounds_below n a y : a <= y -> rule y <= y -> rounds n a <= y.
Proof.
  revert a. induction n as [|n IH]; intros a A F; simpl; auto.
  apply IH; auto. unfold again. specialize (monotone a y A). lia.
Qed.

Lemma rounds_settle n a : a <= top -> rounds n a = rounds (S n) a \/ n + a <= rounds n a.
Proof.
  revert a. induction n as [|n IH]; intros a T; simpl.
  - unfold again. destruct (Nat.le_gt_cases (rule a) a); [left; lia | right; lia].
  - assert (T' : again a <= top) by (unfold again; specialize (bounded a); lia).
    destruct (IH (again a) T') as [E|E]; [left; auto |].
    destruct (Nat.eq_dec (again a) a) as [e|n'].
    + left. rewrite e. clear - e. revert a e. induction n; intros a e; simpl; rewrite ?e; auto.
    + right. pose proof (again_grows a). lia.
Qed.

(* After as many rounds as the answers can rise, nothing changes: the
   answer is one the rule cannot raise, and it is below every such answer
   above the assumption. *)
Theorem cycle_answer_is_least assumed :
  assumed <= top ->
  let x := rounds (S top) assumed in
  assumed <= x /\ rule x <= x /\ (forall y, assumed <= y -> rule y <= y -> x <= y).
Proof.
  intros T x. repeat split.
  - unfold x. clear. generalize assumed. induction (S top) as [|n IH]; intros a; simpl; [lia |].
    specialize (IH (again a)). pose proof (again_grows a). lia.
  - assert (B : forall n a, a <= top -> rounds n a <= top).
    { induction n as [|n IH]; intros a A; simpl; auto. apply IH. unfold again. specialize (bounded a). lia. }
    destruct (rounds_settle (S top) assumed T) as [E|E].
    + unfold x. rewrite (rounds_succ (S top)) in E. unfold again in E at 1. lia.
    + exfalso. specialize (B (S top) assumed T). lia.
  - intros y A F. apply rounds_below; auto.
Qed.

End Cycle.

(* --------------------------------------------- the rounds of a cycle *)

(* A system that answers a cycle sees the rule only by running it on an
   assumption: a solver runs the rule on an answer, and goes on from what
   it gave, or says the cycle's answer. *)
Inductive solver := Run (x : nat) (next : nat -> solver) | Say (y : nat).

Fixpoint says (s : solver) (rule : nat -> nat) : nat :=
  match s with Run x next => says (next (rule x)) rule | Say y => y end.

Fixpoint ran (s : solver) (rule : nat -> nat) : list nat :=
  match s with Run x next => x :: ran (next (rule x)) rule | Say _ => [] end.

(* A family of monotone rules: an answer stays where it is one the rule
   cannot raise (in `stays`), and rises by one elsewhere. The least answer
   above `low` is the least that stays. *)
Definition rises (stays : nat -> bool) (x : nat) := if stays x then x else S x.

Lemma rises_monotone stays a b : a <= b -> rises stays a <= rises stays b.
Proof.
  intros H. destruct (Nat.eq_dec a b) as [e|e]; [subst; lia |].
  unfold rises. destruct (stays a), (stays b); lia.
Qed.

Definition least_above (low : nat) (stays : nat -> bool) (y : nat) :=
  low <= y /\ stays y = true /\ forall x, low <= x < y -> stays x = false.

Lemma same_path s (f g : nat -> nat) :
  (forall x, In x (ran s f) -> f x = g x) -> says s g = says s f.
Proof.
  induction s as [x next IH | y]; simpl; intros A; auto.
  rewrite <- (A x (or_introl eq_refl)). apply IH. intros z H. apply A. right. auto.
Qed.

(* A solver that gives the least answer for every rule of the family
   runs the rule, on the rule whose only answer that stays is `top`, at
   every answer from `low` up to `top`. Finding the answer again from the
   assumption runs it at each of these, once: no system that sees the
   rule only by running it does fewer runs. *)
Theorem cycle_rounds_are_forced s low top :
  (forall stays, stays top = true -> low <= top -> least_above low stays (says s (rises stays))) ->
  low <= top -> forall y, low <= y < top -> In y (ran s (rises (fun x => Nat.eqb x top))).
Proof.
  intros C L y Y.
  set (one := fun x => Nat.eqb x top). set (two := fun x => orb (Nat.eqb x top) (Nat.eqb x y)).
  destruct (in_dec Nat.eq_dec y (ran s (rises one))) as [|n]; auto. exfalso.
  assert (P : says s (rises two) = says s (rises one)).
  { apply same_path. intros x H. unfold rises, one, two.
    destruct (Nat.eq_dec x y) as [e|e]; [subst; contradiction |].
    apply Nat.eqb_neq in e. rewrite e, Bool.orb_false_r. auto. }
  destruct (C one) as [_ [S1 _]]; [unfold one; apply Nat.eqb_refl | auto |].
  assert (O : says s (rises one) = top) by (unfold one in S1 |- *; apply Nat.eqb_eq in S1; auto).
  destruct (C two) as [L2 [_ M2]]; [unfold two; rewrite Nat.eqb_refl; auto | auto |].
  assert (T : says s (rises two) = top) by (rewrite P; auto).
  rewrite T in M2. specialize (M2 y ltac:(lia)). unfold two in M2.
  rewrite Nat.eqb_refl, Bool.orb_true_r in M2. discriminate.
Qed.

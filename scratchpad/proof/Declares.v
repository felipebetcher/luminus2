(* What a question declares: each item forced by a criterion, or written
   from the rest.

   - `otherwise_is_a_rule`: the answer where no rule names the subject is
     a rule that names anything, under `One`; so `otherwise` can be
     written from rules. It is a helper.
   - `answered_is_forced`: what every answer must pass, whichever rule
     gave it, cannot be written as a rule. A rule that asks a hidden
     question and checks its answer is passed over by a more precise rule
     a feature adds later, and that rule's answer is not checked; checked
     by the question, every answer passes, whatever rules are added. So a
     check of every answer is forced by two criteria together: a feature
     is an extension, and no answer breaks what its question promises.
   The rest: the law (Laws.v), `join` and `assumed` (Joins.v) are forced,
   and each is the question's own, since questions differ in how their
   answers combine and in what they assume. Whether answers are handed
   back by parts is in Parts.v. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Laws.
Import ListNotations.

(* --------------------------------------------------------- otherwise *)

Definition with_otherwise (rs : rules) (d : nat) (s : nat * nat) : option nat :=
  match naming rs s with [] => Some d | _ => one rs s end.

Lemma naming_app rs rs' s : naming (rs ++ rs') s = naming rs s ++ naming rs' s.
Proof. unfold naming. apply filter_app. Qed.

Lemma highest_app l m : highest (l ++ m) = Nat.max (highest l) (highest m).
Proof. induction l as [|r l IH]; simpl; [auto | rewrite IH; lia]. Qed.

Lemma highest_in (l : rules) : l <> [] -> (forall r, In r l -> precision (fst r) > 0) -> highest l > 0.
Proof.
  destruct l as [|r l]; [contradiction |]. intros _ P. simpl. specialize (P r (or_introl eq_refl)). lia.
Qed.

(* Where no rule names anything, the answer `otherwise` gives is the
   answer of one more rule that names anything. *)
Theorem otherwise_is_a_rule rs d s :
  (forall r, In r rs -> fst r <> Any) -> one (rs ++ [(Any, d)]) s = with_otherwise rs d s.
Proof.
  intros N. unfold one, with_otherwise, most_precise. rewrite naming_app.
  change (naming [(Any, d)] s) with [(Any, d)].
  destruct (naming rs s) as [|r l] eqn:e.
  - simpl. auto.
  - assert (P : forall x, In x (naming rs s) -> precision (fst x) > 0).
    { intros [p a] I. unfold naming in I. apply filter_In in I. destruct I as [I _].
      specialize (N _ I). simpl in *. destruct p; simpl; try lia. contradiction. }
    rewrite e in P. pose proof (highest_in (r :: l) ltac:(discriminate) P) as H.
    unfold one, most_precise. rewrite e.
    rewrite highest_app. change (highest [(Any, d)]) with 0. rewrite Nat.max_0_r, filter_app.
    change (filter (fun r0 => Nat.eqb (precision (fst r0)) (highest (r :: l))) [(Any, d)])
      with (if Nat.eqb 0 (highest (r :: l)) then [(Any, d)] else []).
    destruct (Nat.eqb 0 (highest (r :: l))) eqn:z; [apply Nat.eqb_eq in z; lia |].
    rewrite app_nil_r. auto.
Qed.

(* ---------------------------------------------------------- answered *)

Section Answered.
(* What every answer of the question must pass. *)
Variable passes : nat -> bool.

(* Checked by the question: whatever rules answer, every answer passes. *)
Definition checked (rs : rules) (s : nat * nat) : option nat :=
  match one rs s with Some a => if passes a then Some a else None | None => None end.

Theorem answered_holds rs s a : checked rs s = Some a -> passes a = true.
Proof. unfold checked. destruct (one rs s) as [b|]; [destruct (passes b) eqn:e |]; intros E; inversion E; subst; auto. Qed.

(* Checked by a rule: a rule that names anything asks a hidden question
   and checks its answer. A feature adds a rule for its own kind, more
   precise, and its answer is given unchecked. *)
Theorem answered_is_forced bad :
  passes bad = false ->
  let wrapper := (Any, 0) in
  let feature := (Left 1, bad) in
  one [wrapper; feature] (1, 0) = Some bad /\ checked [wrapper; feature] (1, 0) = None.
Proof.
  intros B. unfold checked, one, most_precise, naming, highest. simpl. rewrite B. auto.
Qed.

End Answered.

(* What any memory must keep of an answer, over every design.

   For a rule seen only through what it looks at, an answer may be given
   again on a state exactly where the state gives the same at every look
   the answer made (`record_is_forced`). So any memory that reuses soundly
   and every time it soundly can keeps, for each answer, what it looked at
   and what it found, and nothing else decides. *)
From Stdlib Require Import List Arith.
Import ListNotations.

Section Record.
(* What a rule may look at, and what it finds. *)
Variable item value : Type.
Hypothesis value_eq : forall a b : value, {a = b} + {a <> b}.

(* A rule as the engine sees it: it looks at an item and goes on from what
   it found, or answers. *)
Inductive rule := Look (i : item) (next : value -> rule) | Give (answer : nat).

Fixpoint answer (r : rule) (s : item -> value) : nat :=
  match r with Look i next => answer (next (s i)) s | Give a => a end.

(* What the rule looked at, and what it found, in order. *)
Fixpoint looks (r : rule) (s : item -> value) : list (item * value) :=
  match r with Look i next => (i, s i) :: looks (next (s i)) s | Give _ => [] end.

(* The state gives the same at every look. *)
Definition agrees (seen : list (item * value)) (t : item -> value) : Prop :=
  forall i v, In (i, v) seen -> t i = v.

(* Where an answer may be given again: every rule that looks at the same
   and finds the same on the state where it was found answers the same on
   this one. The engine sees no more of a rule than this. *)
Definition reusable (r : rule) (s t : item -> value) : Prop :=
  forall r', looks r' s = looks r s -> answer r' t = answer r' s.

Lemma agrees_answer r s t : agrees (looks r s) t -> answer r t = answer r s.
Proof.
  induction r as [i next IH | a]; simpl; intros A; auto.
  rewrite (A i (s i) (or_introl eq_refl)). apply IH. intros j v H. apply A. right. auto.
Qed.

(* A rule that looks at what was seen, in order, and answers `a` where all
   is as seen and another answer where it is not. *)
Fixpoint guard (seen : list (item * value)) (a : nat) : rule :=
  match seen with
  | [] => Give a
  | (i, v) :: rest => Look i (fun x => if value_eq x v then guard rest a else Give (S a))
  end.

Lemma guard_looks seen a s : agrees seen s -> looks (guard seen a) s = seen /\ answer (guard seen a) s = a.
Proof.
  induction seen as [|[i v] rest IH]; simpl; intros A; auto.
  rewrite (A i v (or_introl eq_refl)). destruct (value_eq v v) as [_|n]; [| contradiction].
  assert (A' : agrees rest s) by (intros j w H; apply A; right; auto).
  destruct (IH A') as [e1 e2]. rewrite e1, e2. auto.
Qed.

Lemma guard_refuses seen a t : ~ agrees seen t -> answer (guard seen a) t <> a.
Proof.
  induction seen as [|[i v] rest IH]; simpl; intros N.
  - exfalso. apply N. intros j w [].
  - destruct (value_eq (t i) v) as [e|n].
    + apply IH. intros A. apply N. intros j w [H|H]; [inversion H; subst; auto | apply A; auto].
    + simpl. intros e. apply (Nat.neq_succ_diag_l a). auto.
Qed.

Lemma looks_agree r s : agrees (looks r s) s.
Proof.
  induction r as [i next IH | a]; simpl; intros j v H; [| contradiction].
  destruct H as [H|H]; [inversion H; auto | apply (IH (s i)); auto].
Qed.

Lemma agrees_dec seen t : {agrees seen t} + {~ agrees seen t}.
Proof.
  induction seen as [|[i v] rest IH].
  - left. intros j w [].
  - destruct (value_eq (t i) v) as [e|n]; [destruct IH as [A|N] |].
    + left. intros j w [H|H]; [inversion H; subst; auto | apply A; auto].
    + right. intros A. apply N. intros j w H. apply A. right. auto.
    + right. intros A. apply n. apply A. left. auto.
Defined.

(* An answer may be given again exactly where the state gives the same at
   every look it made. *)
Theorem record_is_forced r s t : reusable r s t <-> agrees (looks r s) t.
Proof.
  split.
  - intros R. destruct (agrees_dec (looks r s) t) as [A|N]; auto. exfalso.
    destruct (guard_looks (looks r s) (answer r s) s (looks_agree r s)) as [e1 e2].
    apply (guard_refuses (looks r s) (answer r s) t N).
    rewrite <- e2 at 2. apply R. auto.
  - intros A r' e. apply agrees_answer. rewrite e. auto.
Qed.

End Record.

(* A question does not know where it stands: the variables it uses are
   numbered in the order it uses them, and its answer is translated back.

   A question mentions open variables by level. Its canonical form is its
   shape with each variable it mentions replaced by the order in which it
   first appears; what it reads of the scope is the type of each, in that
   order. A rule that answers from the canonical form and those types (it
   does not see where a variable stands) answers in canonical numbers,
   translated back to the question's own levels.

   - `translated_back`: translating the canonical numbers back gives the
     question's own levels.
   - `found_wherever_it_stands`: two questions with one canonical form,
     whose variables have the same types, get the same canonical answer,
     wherever their variables stand in the two scopes.
   - `positions_miss_it`: kept by level, the same question in a scope
     with one more variable before it is not found.
   This is the key `key_is_forced` asks for, in the model's terms: the
   kind of the question (by a name or its structure), its canonical form,
   and the types of the variables it uses, in order; no level, no handle.
   A part handed back by its question and its puts (Parts.v) is the same
   thing seen from the asker: the puts are the types of the variables the
   part has and the asker's scope has not; the asker's variables the part
   uses are read as types. So one mechanism serves both, and a whole scope
   is never kept (`absolute_scope_is_wrong`). *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.

Fixpoint index (x : nat) (l : list nat) : nat :=
  match l with [] => 0 | y :: rest => if Nat.eqb x y then 0 else S (index x rest) end.

(* The variables a question mentions, each once, in the order they first
   appear. *)
Fixpoint firsts_from (seen : list nat) (l : list nat) : list nat :=
  match l with
  | [] => seen
  | x :: rest => if existsb (Nat.eqb x) seen then firsts_from seen rest else firsts_from (seen ++ [x]) rest
  end.

Definition firsts (l : list nat) := firsts_from [] l.

Definition canonical (l : list nat) : list nat := map (fun x => index x (firsts l)) l.

Definition used_types (scope : list nat) (l : list nat) : list (option nat) := map (nth_error scope) (firsts l).

Lemma index_nth x l : In x l -> nth_error l (index x l) = Some x.
Proof.
  induction l as [|y l IH]; simpl; [tauto |]. intros [e|i].
  - subst. rewrite Nat.eqb_refl. auto.
  - destruct (Nat.eqb x y) eqn:e; [apply Nat.eqb_eq in e; subst; auto | simpl; auto].
Qed.

Lemma firsts_from_keeps seen l x : In x seen -> In x (firsts_from seen l).
Proof.
  revert seen. induction l as [|y l IH]; intros seen H; simpl; auto.
  destruct (existsb (Nat.eqb y) seen); apply IH; auto. apply in_or_app. auto.
Qed.

Lemma firsts_from_has seen l x : In x l -> In x (firsts_from seen l).
Proof.
  revert seen. induction l as [|y l IH]; intros seen H; simpl; [contradiction |].
  destruct H as [e|H]; [subst |].
  - destruct (existsb (Nat.eqb x) seen) eqn:b.
    + apply existsb_exists in b. destruct b as [z [Z E]]. apply Nat.eqb_eq in E. subst. apply firsts_from_keeps. auto.
    + apply firsts_from_keeps. apply in_or_app. right. left. auto.
  - destruct (existsb (Nat.eqb y) seen); apply IH; auto.
Qed.

Theorem translated_back l : map (fun i => nth_error (firsts l) i) (canonical l) = map Some l.
Proof.
  unfold canonical. rewrite map_map. apply map_ext_in. intros x H.
  apply index_nth. apply firsts_from_has. auto.
Qed.

Section Rules.
(* A rule that does not see where a variable stands: it answers from the
   question's shape, its canonical form and the types of what it uses. *)
Variable rule : nat -> list nat -> list (option nat) -> nat.

Definition answer_at (shape : nat) (levels : list nat) (scope : list nat) :=
  rule shape (canonical levels) (used_types scope levels).

Theorem found_wherever_it_stands shape l l' scope scope' :
  canonical l = canonical l' -> used_types scope l = used_types scope' l' ->
  answer_at shape l scope = answer_at shape l' scope'.
Proof. intros C U. unfold answer_at. rewrite C, U. auto. Qed.
End Rules.

(* The question uses the variable at level 0 of [A]; in [B; A] the same
   variable is at level 1. By level they differ; canonically, and by what
   they read, they are one. *)
Theorem positions_miss_it :
  [0] <> [1] /\ canonical [0] = canonical [1] /\ used_types [7] [0] = used_types [3; 7] [1].
Proof. repeat split; try discriminate; reflexivity. Qed.

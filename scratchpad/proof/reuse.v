(* When may an answer be used again? A rule is any deterministic function
   that learns of the store only by asking. Two things are proved: an answer
   is the same wherever what the rule asked gives the same (so reuse by what
   was read is sound); and where one thing asked gives another answer, some
   rule that asked only that answers differently (so no criterion that looks
   at less than what was read is sound for every rule). What was read is
   then exactly what an answer depends on: nothing more precise exists for a
   rule the engine cannot look inside. *)
From Stdlib Require Import List Arith.
Import ListNotations.

Definition store := list (nat * nat).

Fixpoint ask (s : store) (q : nat) : option nat :=
  match s with
  | [] => None
  | (q', a) :: rest => if Nat.eqb q q' then Some a else ask rest q
  end.

(* A rule: it answers, or asks and goes on from what it was given. *)
Inductive rule :=
  | Answer (a : nat)
  | Ask (q : nat) (next : option nat -> rule).

Fixpoint run (s : store) (r : rule) : nat :=
  match r with
  | Answer a => a
  | Ask q next => run s (next (ask s q))
  end.

(* What the rule asked while it ran on a store. *)
Fixpoint asked (s : store) (r : rule) : list nat :=
  match r with
  | Answer _ => []
  | Ask q next => q :: asked s (next (ask s q))
  end.

Theorem reuse_is_sound s t r :
  (forall q, In q (asked s r) -> ask t q = ask s q) -> run t r = run s r.
Proof.
  induction r as [a | q next IH]; simpl; intros same; auto.
  rewrite (same q (or_introl eq_refl)). apply IH.
  intros q0 read. apply same. right. exact read.
Qed.

Theorem nothing_coarser_is_sound s t q :
  ask t q <> ask s q -> exists r, asked s r = [q] /\ run t r <> run s r.
Proof.
  intros differs.
  exists (Ask q (fun given => Answer (match given with None => 0 | Some n => S n end))).
  split; [reflexivity |]. simpl. intros equal. apply differs.
  destruct (ask t q), (ask s q); congruence.
Qed.

Print Assumptions reuse_is_sound.
Print Assumptions nothing_coarser_is_sound.

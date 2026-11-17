(* It serves every case that can be written.

   A behaviour of a rule is any way of deciding, from what it has been
   given so far, what to read next, and at the end what to tell, how many
   cells to make and what to answer. Nothing bounds how many readings it
   makes or how each choice depends on what came before: it is any
   decision tree over the readings.

   - `every_behaviour_is_a_program`: every behaviour is a program of the
     verbs, which does at every state exactly what the behaviour does.
   - `what_is_out`: a change of the state is made by some program exactly
     where it keeps the guarantees (`net_effects_exact`). So the
     behaviours left out are exactly those that make another change: they
     overwrite or forget what was told, forget a cell, or leave in force
     what was put (`outside_operations_break_guarantees`).
   Trying, putting in force for an extent and asking a question a rule
   answers are ways of writing a behaviour; their outcome is again a
   result and a change of this kind (`extent`, `undo_restores`, `grows`).
   Two kinds of behaviour are out by the one assumption made of a rule,
   that it is a deterministic function of what it was given: one that
   chooses at random, and one that reads an answer still being found,
   which depends on the order the engine works in, not on the state. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Model Coverage Guarantees Exact.
Import ListNotations.

Inductive behaviour :=
  | Read (q : question) (next : result -> behaviour)
  | Finish (answer : result) (tells : list (nat * nat)) (made : nat).

(* What a behaviour reads may be anything that changes nothing. *)
Inductive pure_reads : behaviour -> Prop :=
  | pure_read q next : pure q -> (forall r, pure_reads (next r)) -> pure_reads (Read q next)
  | pure_finish a ws n : pure_reads (Finish a ws n).

(* Where the behaviour ends at a state, and what it does there. *)
Fixpoint ending (b : behaviour) (s : state) : result * list (nat * nat) * nat :=
  match b with Read q next => ending (next (answer_of s q)) s | Finish a ws n => (a, ws, n) end.

Fixpoint program (b : behaviour) : prog :=
  match b with
  | Read q next => Ask q (fun r => program (next r))
  | Finish a ws n => tell_seq ws (news n (Ret a))
  end.

Section Headline.
Variable j : nat -> nat -> nat.
Hypothesis j_comm : forall a b, j a b = j b a.
Hypothesis j_assoc : forall a b c, j (j a b) c = j a (j b c).
Hypothesis j_idem : forall a, j a a = a.
Variable rule : nat -> prog.

(* Every behaviour is a program: at every state, the program gives the
   behaviour's answer, tells what it tells and makes the cells it makes. *)
Theorem every_behaviour_is_a_program b s :
  pure_reads b ->
  let '(a, ws, n) := ending b s in
  exists s1, told_all (Guarantees.join j) s ws = Some s1 /\
    run (Guarantees.join j) rule s (program b) a (with_cells s1 (cells s1 + n)).
Proof.
  induction 1 as [q next P _ IH | a ws n]; simpl.
  - specialize (IH (answer_of s q)). destruct (ending (next (answer_of s q)) s) as [[a ws] n].
    destruct IH as [s1 [T R]]. exists s1. split; auto.
    eapply run_ask; [constructor; apply pure_reading; auto | auto].
  - destruct (told_all_find j ws s) as [s1 [T _]]. exists s1. split; auto.
    eapply tell_seq_run; eauto. apply news_run. destruct s1; constructor.
Qed.

(* A change is made by some program exactly where it keeps the
   guarantees. *)
Theorem what_is_out s s' :
  (exists p r s'', run (Guarantees.join j) rule s p r s'' /\ alike s'' s') <-> keeps j s s'.
Proof. apply net_effects_exact; auto. Qed.

End Headline.

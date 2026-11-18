(* A change between runs: what is redone, and what the conductor does.

   The questions of a run, numbered so that each asks only questions
   numbered before it (the questions a block asks, the blocks it reads).
   Each reads items (the text of the files, the inputs of a run) and the
   answers of the questions it asks. Run 1 keeps, for each question, its
   record with cutoff: what it read itself and, for each question it
   asked, that question and its answer (`Cutoff.v`). Run 2 sees other
   items. The conductor of run 2 asks the same questions again, in order
   or on demand; each is answered by its record where the record holds,
   and by its rule where not.

   - `again_is_exact`: every answer of run 2 is the one its rule gives on
     run 2's items. Nothing of run 1 is trusted where it does not hold.
   - `redone_iff_a_look_changed`: a question's rule runs again exactly
     where something its run-1 record read gives another value now.
   - `redone_is_caused`: and that is an item it read that changed, or a
     question it asked that was redone and came out different. So the
     rules run again are those reached from what changed through what
     read it, and the walk stops where an answer comes out the same.

   The conductor does nothing here that part 1 does not: it tells the
   items of the run (the inputs) and asks the blocks' questions; the
   records answer. What part 5 adds is to the store: the records are kept
   from one run to the next, and so cross frozen to the next run
   (`Frozen.v`): they hold values, never a run's handle
   (`handle_is_not_a_read`), under keys free of a run's numbering
   (`key_is_forced`).

   What is redone is bounded by what changed. What is judged is not: to
   know that a record holds, each thing it read is looked at, and no
   sound check looks at fewer (`check_reads_every_item`). Asked again
   question by question, a run where nothing changed looks at every
   record of the program. A run whose cost follows the change, not the
   program, starts from what changed: it needs, for each item, the
   answers that read it (the records turned around), and judges only
   those, going on to their readers only where an answer came out
   different. That is the index the kept checks already have (each check
   by the fact it waits on), here kept across runs. Argued; not proved
   here. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Records.
Import ListNotations.

Section Change.
(* What a question looks at: an item, or the answer of a question asked. *)
Inductive look := Item (i : nat) | Inner (c : nat).

Variable rules : nat -> rule look nat.
Variable t1 t2 : nat -> nat.   (* the items of run 1 and of run 2 *)

Definition seen (t : nat -> nat) (answers : list nat) (l : look) : nat :=
  match l with Item i => t i | Inner c => nth c answers 0 end.

(* The answers of questions 0 to q - 1, each found by its rule. *)
Fixpoint answers (t : nat -> nat) (q : nat) : list nat :=
  match q with 0 => [] | S p => answers t p ++ [answer look nat (rules p) (seen t (answers t p))] end.

(* The record run 1 keeps of question q. *)
Definition record (q : nat) := looks look nat (rules q) (seen t1 (answers t1 q)).

Definition first (q : nat) := answer look nat (rules q) (seen t1 (answers t1 q)).

Lemma look_eq (a b : nat) : {a = b} + {a <> b}.
Proof. apply Nat.eq_dec. Defined.

(* Run 2: each question answered by its record where it holds. *)
Fixpoint again (q : nat) : list nat :=
  match q with
  | 0 => []
  | S p =>
      let before := again p in
      before ++ [if agrees_dec look nat look_eq (record p) (seen t2 before)
                 then first p else answer look nat (rules p) (seen t2 before)]
  end.

Theorem again_is_exact q : again q = answers t2 q.
Proof.
  induction q as [|p IH]; simpl; auto. rewrite IH.
  destruct (agrees_dec look nat look_eq (record p) (seen t2 (answers t2 p))) as [A|N]; auto.
  unfold first. rewrite (agrees_answer look nat (rules p) _ _ A). auto.
Qed.

(* A question whose rule runs again in run 2. *)
Definition redone (q : nat) := ~ agrees look nat (record q) (seen t2 (answers t2 q)).

Lemma not_agrees (l : list (look * nat)) t : ~ agrees look nat l t -> exists x v, In (x, v) l /\ t x <> v.
Proof.
  induction l as [|[x v] l IH]; intros N.
  - exfalso. apply N. intros y w [].
  - destruct (Nat.eq_dec (t x) v) as [e|n].
    + destruct IH as [y [w [H D]]].
      * intros A. apply N. intros y w [H|H]; [inversion H; subst; auto | apply A; auto].
      * exists y, w. split; [right |]; auto.
    + exists x, v. split; [left |]; auto.
Qed.

Theorem redone_iff_a_look_changed q :
  redone q <-> exists x v, In (x, v) (record q) /\ seen t2 (answers t2 q) x <> v.
Proof.
  split; [apply not_agrees |]. intros [x [v [H D]]] A. apply D. apply A. auto.
Qed.

Lemma answers_length t q : length (answers t q) = q.
Proof. induction q; simpl; auto. rewrite length_app, IHq. simpl. lia. Qed.

(* The answer of question c, wherever it is read from: the same list
   grows only at its end. *)
Lemma answers_prefix t c q : c < q -> nth c (answers t q) 0 = nth c (answers t (S c)) 0.
Proof.
  induction q as [|q IH]; intros L; [lia |].
  destruct (Nat.eq_dec c q) as [e|n]; [subst; auto |].
  simpl. rewrite app_nth1 by (rewrite answers_length; lia). apply IH. lia.
Qed.

Lemma answers_beyond t c q : q <= c -> nth c (answers t q) 0 = 0.
Proof. intros L. apply nth_overflow. rewrite answers_length. auto. Qed.

Definition answer_of (t : nat -> nat) (c : nat) := nth c (answers t (S c)) 0.

Lemma first_answer c : answer_of t1 c = first c.
Proof.
  unfold answer_of, first. simpl. rewrite app_nth2; rewrite answers_length; [| lia].
  rewrite Nat.sub_diag. auto.
Qed.

(* A question whose answer changed was redone. *)
Lemma changed_was_redone c : answer_of t2 c <> answer_of t1 c -> redone c.
Proof.
  intros D R. apply D. rewrite first_answer. unfold answer_of. simpl.
  rewrite app_nth2; rewrite answers_length; [| lia]. rewrite Nat.sub_diag. simpl.
  unfold first. apply (agrees_answer look nat (rules c)). exact R.
Qed.

(* What a question looked at gives in a run: the item, or the answer. *)
Lemma seen_at t q x : seen t (answers t q) x =
  match x with Item i => t i | Inner c => if Nat.ltb c q then answer_of t c else 0 end.
Proof.
  destruct x as [i|c]; simpl; auto. destruct (Nat.ltb c q) eqn:L.
  - apply Nat.ltb_lt in L. apply answers_prefix. auto.
  - apply Nat.ltb_ge in L. apply answers_beyond. auto.
Qed.

Theorem redone_is_caused q :
  redone q ->
  (exists i v, In (Item i, v) (record q) /\ t2 i <> t1 i) \/
  (exists c v, In (Inner c, v) (record q) /\ redone c /\ answer_of t2 c <> answer_of t1 c).
Proof.
  intros R. destruct (not_agrees _ _ R) as [x [v [H D]]].
  pose proof (looks_agree look nat (rules q) (seen t1 (answers t1 q)) x v H) as E.
  fold (record q) in E. rewrite <- E in D.
  rewrite !seen_at in D. destruct x as [i|c].
  - left. exists i, v. auto.
  - right. destruct (Nat.ltb c q); [| contradiction].
    exists c, v. split; [auto | split; [apply changed_was_redone |]]; auto.
Qed.

End Change.

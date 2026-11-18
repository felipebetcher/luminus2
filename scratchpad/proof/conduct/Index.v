(* For a change to cost what it touches: the index of readers.

   A run after a change knows which inputs changed (the files whose text
   differs). It must decide, for each kept answer, whether its record
   still holds, and run again the rules of those that do not.

   - `judging_reads_every_entry`: a judge that is given the changed
     inputs and the records, and nothing else, reads every entry of
     every record it lets stand. An entry it did not read could name a
     changed input. So where one line changed, a judge without anything
     more reads every record of the program.
   - `index_finds_exactly_the_redone`: given for each look the questions
     whose record has it (the records turned around), the questions found
     from the looks that changed are exactly those whose rule must run
     again (`redone_iff_a_look_changed`, Change.v).
   - `redone_cannot_be_reused`: and none of those can be given again
     soundly: no scheme that sees a rule only through its looks runs
     fewer (`record_is_forced`).
   So with the index the work of a run after a change is the questions
   that read something that changed, and what follows them while an
   answer comes out different; without it, the work is the program.

   What the index is. It is written from the records, when they are
   written: each entry of a record is one entry of the index, so writing
   it costs what writing the records costs. Read where it is needed, it
   would cost the whole program again (`judging_reads_every_entry`), so
   it is held from one run to the next beside the records. In meaning it
   is cost only: the answers are the same with or without it
   (`again_is_exact`). It is the same index the kept checks have (each
   check by the fact it waits on), kept across runs. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Records Change.
Import ListNotations.

(* ------------------------------------------ judging without an index *)

Section Judge.
(* Where an entry of a record is kept, and what an entry names. *)
Variable place input : Type.
Hypothesis place_eq : forall a b : place, {a = b} + {a <> b}.
(* The places of the entries of each question's record. *)
Variable entries : nat -> list place.
(* The inputs that changed; at least one. *)
Variable changed : list input.
Variable some_change : input.
Hypothesis some_change_in : In some_change changed.

(* A judge reads one entry at a time and says which questions stand. *)
Inductive judge := Read (p : place) (next : input -> judge) | Stand (stands : nat -> bool).

Fixpoint stands (j : judge) (records : place -> input) : nat -> bool :=
  match j with Read p next => stands (next (records p)) records | Stand s => s end.

Fixpoint read (j : judge) (records : place -> input) : list place :=
  match j with Read p next => p :: read (next (records p)) records | Stand _ => [] end.

(* Sound for any records: a question stands only where no entry of its
   record names a changed input. *)
Definition sound (j : judge) := forall records q,
  stands j records q = true -> forall p, In p (entries q) -> ~ In (records p) changed.

Lemma same_reading j (r r' : place -> input) :
  (forall p, In p (read j r) -> r' p = r p) -> stands j r' = stands j r.
Proof.
  induction j as [p next IH | s]; simpl; intros A; auto.
  rewrite (A p (or_introl eq_refl)). apply IH. intros x H. apply A. auto.
Qed.

Theorem judging_reads_every_entry j records q :
  sound j -> stands j records q = true -> forall p, In p (entries q) -> In p (read j records).
Proof.
  intros S Y p E. destruct (in_dec place_eq p (read j records)) as [|N]; auto. exfalso.
  set (r := fun x => if place_eq x p then some_change else records x).
  assert (Same : stands j r = stands j records).
  { apply same_reading. intros x H. unfold r. destruct (place_eq x p); subst; [contradiction | auto]. }
  assert (St : stands j r q = true) by (rewrite Same; auto).
  apply (S r q St p E). unfold r. destruct (place_eq p p); [auto | contradiction].
Qed.

End Judge.

(* ---------------------------------------------- with the index *)

Section Index.
Variable rules : nat -> rule look nat.
Variable t1 t2 : nat -> nat.

(* The looks whose value changed: an input, or the answer of a question
   below the reader. *)
Definition look_changed (q : nat) (x : look) : Prop :=
  match x with
  | Item i => t2 i <> t1 i
  | Inner c => c < q /\ answer_of rules t2 c <> answer_of rules t1 c
  end.

(* What the index gives from the looks that changed: the questions whose
   record holds one of them. *)
Definition found (q : nat) := exists x v, In (x, v) (record rules t1 q) /\ look_changed q x.

Lemma seen_changed q x v :
  In (x, v) (record rules t1 q) -> (seen t2 (answers rules t2 q) x <> v <-> look_changed q x).
Proof.
  intros H. pose proof (looks_agree look nat (rules q) (seen t1 (answers rules t1 q)) x v H) as E.
  fold (record rules t1 q) in E. rewrite <- E. rewrite !seen_at.
  destruct x as [i|c]; simpl; [tauto |].
  destruct (Nat.ltb c q) eqn:L.
  - apply Nat.ltb_lt in L. tauto.
  - apply Nat.ltb_ge in L. split; [intros N; exfalso; auto | intros [l _]; lia].
Qed.

Theorem index_finds_exactly_the_redone q : found q <-> redone rules t1 t2 q.
Proof.
  rewrite redone_iff_a_look_changed. split.
  - intros [x [v [H C]]]. exists x, v. split; auto. apply (seen_changed q x v H). auto.
  - intros [x [v [H C]]]. exists x, v. split; auto. apply (seen_changed q x v H). auto.
Qed.

(* A question redone cannot be given again soundly: some rule that looks
   as it looked answers otherwise. *)
Theorem redone_cannot_be_reused q :
  redone rules t1 t2 q ->
  ~ reusable look nat (rules q) (seen t1 (answers rules t1 q)) (seen t2 (answers rules t2 q)).
Proof.
  intros R U. apply R. apply (proj1 (record_is_forced look nat Nat.eq_dec _ _ _)). exact U.
Qed.

End Index.

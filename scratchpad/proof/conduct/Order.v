(* Conducting a run is asking questions: the order of blocks is a policy.

   A run checks a program block by block. Checking a block is one check
   of the engine: it reads the facts other blocks tell and tells its own,
   and waits where what it reads is not told yet. A conductor is any
   sequence in which blocks are run, run again when woken, on any number
   of steps. As checks, blocks are what `Wakes.v` is about.

   - `every_conductor_ends_alike`: two conductors that run until no block
     changes the store end at the same store, and so read the same of it:
     each block's verdict, and which blocks still wait. The order of
     blocks changes no answer; a conductor holds nothing the answers
     need.

   Who notices a cycle, and what is reported. In a model where a block
   needs the facts of other blocks and tells its own once it has them:
   - `done_iff_grounded`: at the end of any run, a block is done exactly
     where it is grounded: in the program, with every block it needs
     grounded. So which blocks still wait is the same in every order, and
     nobody has to notice it while the run goes on: it is read at the end.
   - `stuck_has_stuck_need`: a block still waiting waits on a block that
     waits too, or on one the program does not have; following what it
     waits on never reaches a block that is done. Among finitely many blocks
     such a walk comes back to a block (a cycle) or leaves the program (a
     need nobody tells). The report is each block that waits and what it
     waits on: the engine's checks still kept, with the fact each is kept
     on.

   What an order buys is cost:
   - `ordered_never_waits`: where every block comes after the blocks it
     needs, no block waits, so each is run once.
   - `unordered_waits`: a block run before one it needs waits, and is run
     again when woken. With records, the second run finds again the
     answers its first run found and runs no rule for them.
   The order that never waits is read from what each block mentions,
   which the syntax gives before anything is checked. So the conductor's
   order is a policy over cost, as which records to keep is
   (`keeping_is_a_policy`). *)
From Stdlib Require Import List Arith Bool Relations.
From Proof Require Import Wakes.
Import ListNotations.

Section Order.
Variable store : Type.
Variable join : store -> store -> store.
Hypothesis join_comm : forall a b, join a b = join b a.
Hypothesis join_assoc : forall a b c, join (join a b) c = join a (join b c).
Hypothesis join_idem : forall a, join a a = a.

(* Each block as the engine sees it: from the store, what it tells. A
   block that reads a fact not told yet tells nothing more of what follows
   from it; that is its wait. *)
Variable blocks : list (store -> store).
Hypothesis monotone : forall c a b, In c blocks -> below store join a b -> below store join (c a) (c b).

(* Two conductors that run until no block changes the store end at the
   same store, and everything read of it at the end is the same. *)
Theorem every_conductor_ends_alike {A} (read : store -> A) s0 s1 s2 :
  runs store join blocks s0 s1 -> quiescent store join blocks s1 ->
  runs store join blocks s0 s2 -> quiescent store join blocks s2 ->
  s1 = s2 /\ read s1 = read s2.
Proof.
  intros R1 Q1 R2 Q2.
  assert (E : s1 = s2) by (eapply every_order_ends_alike; eauto).
  subst. auto.
Qed.

End Order.

(* ------------------------------------------------ needs, and cycles *)

Section Needs.
(* The blocks of the program, and for each block, the blocks whose facts
   it reads. *)
Variable program : list nat.
Variable needs : nat -> list nat.

(* A step: a block of the program whose needs are all done is done. *)
Inductive step : list nat -> list nat -> Prop :=
  | step_done s b : In b program -> ~ In b s -> (forall n, In n (needs b) -> In n s) -> step s (b :: s).

Definition reaches := clos_refl_trans_1n _ step.

Definition quiet s := forall b, In b program -> (forall n, In n (needs b) -> In n s) -> In b s.

Inductive grounded : nat -> Prop :=
  | ground b : In b program -> (forall n, In n (needs b) -> grounded n) -> grounded b.

Lemma reached_grounded s : reaches [] s -> forall b, In b s -> grounded b.
Proof.
  assert (G : forall a s, reaches a s -> (forall b, In b a -> grounded b) -> forall b, In b s -> grounded b).
  { intros a t R. induction R as [x | x y z S R IH]; auto.
    intros A. apply IH. inversion S as [s' b P N D]; subst.
    intros c [e|H]; [subst; constructor; auto | auto]. }
  intros R. apply (G [] s R). intros b [].
Qed.

Lemma grounded_done s : quiet s -> forall b, grounded b -> In b s.
Proof. intros Q b G. induction G as [b P _ IH]. apply Q; auto. Qed.

(* At the end of any run, a block is done exactly where it is grounded.
   Which blocks wait is therefore the same in every order. *)
Theorem done_iff_grounded s : reaches [] s -> quiet s -> forall b, In b s <-> grounded b.
Proof. intros R Q b. split; [apply reached_grounded; auto | apply grounded_done; auto]. Qed.

Definition stuck s b := In b program /\ ~ In b s.

Lemma all_or_missing (l s : list nat) : (forall n, In n l -> In n s) \/ exists n, In n l /\ ~ In n s.
Proof.
  induction l as [|x l IH]; [left; intros n [] |].
  destruct (in_dec Nat.eq_dec x s) as [I|N].
  - destruct IH as [A|[n [H M]]]; [left | right].
    + intros n [e|H]; [subst |]; auto.
    + exists n. split; [right |]; auto.
  - right. exists x. split; [left |]; auto.
Qed.

(* A block still waiting at the end waits on a need that is stuck in its
   turn or that the program does not have. Following what a stuck block
   waits on therefore never reaches a block that is done: among finitely
   many blocks it comes back to one (a cycle) or leaves the program. *)
Theorem stuck_has_stuck_need s b :
  quiet s -> stuck s b -> exists n, In n (needs b) /\ (stuck s n \/ ~ In n program).
Proof.
  intros Q [P N]. destruct (all_or_missing (needs b) s) as [A|[n [H M]]].
  - exfalso. apply N, Q; auto.
  - exists n. split; auto. destruct (in_dec Nat.eq_dec n program); [left; split | right]; auto.
Qed.

(* ------------------------------------------------- what an order buys *)

(* A conductor that runs blocks in a given order, once each: how many of
   them found a need not done, and so waited. *)
Fixpoint waited (s : list nat) (order : list nat) : nat :=
  match order with
  | [] => 0
  | b :: rest =>
      if forallb (fun n => if in_dec Nat.eq_dec n s then true else false) (needs b)
      then waited (b :: s) rest else S (waited s rest)
  end.

(* Every block comes after the blocks it needs. *)
Fixpoint needs_first (s : list nat) (order : list nat) : Prop :=
  match order with
  | [] => True
  | b :: rest => (forall n, In n (needs b) -> In n s) /\ needs_first (b :: s) rest
  end.

Lemma all_done_forallb (l s : list nat) :
  (forall n, In n l -> In n s) -> forallb (fun n => if in_dec Nat.eq_dec n s then true else false) l = true.
Proof.
  intros A. apply forallb_forall. intros n I. destruct (in_dec Nat.eq_dec n s) as [_|M]; [reflexivity | exfalso; auto].
Qed.

Theorem ordered_never_waits s order : needs_first s order -> waited s order = 0.
Proof.
  revert s. induction order as [|b rest IH]; simpl; auto.
  intros s [A F]. rewrite all_done_forallb by auto. auto.
Qed.

Theorem unordered_waits s b rest n : In n (needs b) -> ~ In n s -> 1 <= waited s (b :: rest).
Proof.
  intros I N. simpl.
  destruct (forallb _ (needs b)) eqn:F.
  - exfalso. rewrite forallb_forall in F. specialize (F n I). destruct (in_dec Nat.eq_dec n s); [auto | discriminate].
  - apply le_n_S, Nat.le_0_l.
Qed.

End Needs.

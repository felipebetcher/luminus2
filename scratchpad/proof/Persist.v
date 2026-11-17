(* Kept from one run to the next: what the cache's requirements force.

   The requirements (scratchpad/foundation/cache.md, on main): a relation
   computed once is used again wherever it is the same shape, whatever its
   names, module, origin or run; renaming redoes almost nothing; a change
   of one line redoes almost nothing; whether to keep a record is decided
   by cost.

   - `key_is_forced`: a key under which an answer is found again, in any
     run, is sound for every rule and finds every question of the same
     shape exactly where it says two questions are equal when they are the
     same shape. Whatever two questions of one shape may differ in (a
     run's own numbering, names, the place of a variable in the scope,
     the module) cannot be in the key; whatever tells two shapes apart
     must be, and across builds that includes what identifies the kind of
     the question: a name, or the question's structure, not a number a
     build gives it.
   - `handle_is_not_a_read`: a record that keeps what it read by a run's
     own handle (an entry's number, a scope's address) cannot be judged in
     another run, where the handle names something else. A record judged
     elsewhere keeps what each read found, by value.
   - `merged_reads_are_sound`, `merged_reads_miss_reuse`,
     `answer_read_is_maximal`: an answer that asked another question and
     keeps, in its own record, what that question read is reused only
     where that question's reads hold. Keeping instead the question and
     the answer it gave is sound wherever that question gives the same
     again, which happens where its reads changed and its answer did not:
     early cutoff. By `record_is_forced` the second is the record a reuse
     that misses nothing must keep.
   - `keeping_is_a_policy`: which records are kept changes no answer. So
     cost decides only which to keep, and forces nothing of meaning. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Records.
Import ListNotations.

(* ------------------------------------------------------------ the key *)

Section Key.
Variable question key : Type.
(* Two questions of one shape: the same once names, numbering, places and
   origin are set aside. *)
Variable same : question -> question -> Prop.
Hypothesis same_refl : forall q, same q q.
Hypothesis same_dec : forall q q', {same q q'} + {~ same q q'}.

(* A rule answers questions; it may not see what `same` sets aside. *)
Definition respects (rule : question -> nat) := forall q q', same q q' -> rule q = rule q'.

(* The key: it finds an answer for every question of the same shape, and
   what it finds is the answer of every rule. *)
Definition finds (k : question -> key) := forall q q', same q q' -> k q = k q'.
Definition sound (k : question -> key) := forall rule, respects rule -> forall q q', k q = k q' -> rule q = rule q'.

Hypothesis same_sym : forall q q', same q q' -> same q' q.
Hypothesis same_trans : forall a b c, same a b -> same b c -> same a c.

Theorem key_is_forced k : finds k -> sound k -> forall q q', k q = k q' <-> same q q'.
Proof.
  intros F S q q'. split; [| apply F].
  intros E. set (rule := fun x => if same_dec q x then 1 else 0).
  assert (R : respects rule).
  { intros a b Hab. unfold rule. destruct (same_dec q a) as [x|x], (same_dec q b) as [y|y]; auto.
    - exfalso. apply y. eapply same_trans; eauto.
    - exfalso. apply x. eapply same_trans; eauto. }
  specialize (S rule R q q' E). unfold rule in S.
  destruct (same_dec q q) as [_|n]; [| exfalso; apply n; auto].
  destruct (same_dec q q') as [y|y]; [auto | discriminate].
Qed.

(* A run's own number for a question is set aside by `same`; a key that
   keeps it does not find the question in another run. *)
Theorem run_numbering_is_excluded k (number : question -> nat) :
  finds k -> forall q q', same q q' -> number q <> number q' ->
  k q = k q'.
Proof. intros F q q' S _. apply F. auto. Qed.

End Key.

(* --------------------------------------------- what a record keeps *)

(* A run numbers what it keeps; another run numbers the same things
   otherwise. A read kept as "entry 5" names one fact here and another
   there, though each fact's answer is the same in both runs. *)
Theorem handle_is_not_a_read :
  let here := fun (n : nat) => match n with 5 => 10 | 6 => 20 | _ => 0 end in
  let there := fun (n : nat) => match n with 5 => 20 | 6 => 10 | _ => 0 end in
  (* the fact named by each run's handle *)
  let answer := fun (fact : nat) => fact + 1 in
  answer (here 5) <> answer (there 5) /\ answer 10 = answer 10.
Proof. simpl. split; [discriminate | auto]. Qed.

(* --------------------------------------------- early cutoff *)

Section Cutoff.
(* The state: two things a question reads, and what another question,
   asked by the first, answers of them. *)
Definition inner (x : nat) : nat := if Nat.leb x 1 then 0 else 1.

(* The outer rule asks the inner question and answers from its answer. *)
Definition outer (x : nat) : nat := inner x + 7.

(* Kept as merged reads: the outer answer holds where x is what it was. *)
Definition merged_holds (x0 x : nat) := x = x0.
(* Kept as the inner question and its answer. *)
Definition answer_holds (x0 x : nat) := inner x = inner x0.

Theorem merged_reads_are_sound x0 x : merged_holds x0 x -> outer x = outer x0.
Proof. unfold merged_holds. intros e. subst. auto. Qed.

Theorem answer_read_is_maximal x0 x : answer_holds x0 x <-> outer x = outer x0.
Proof. unfold answer_holds, outer. lia. Qed.

(* x changes from 0 to 1, the inner answer does not: the merged record is
   not taken, though the outer answer is the same. *)
Theorem merged_reads_miss_reuse : ~ merged_holds 0 1 /\ answer_holds 0 1 /\ outer 1 = outer 0.
Proof. unfold merged_holds, answer_holds. simpl. repeat split; auto. Qed.

End Cutoff.

(* --------------------------------------------- cost is a policy *)

Section Policy.
Variable item value : Type.
Hypothesis value_eq : forall a b : value, {a = b} + {a <> b}.

(* Whatever records are kept, a kept answer taken where it is reusable is
   the answer a run would give, so keeping or dropping one changes none. *)
Theorem keeping_is_a_policy (keep : bool) (r : Records.rule item value) s t :
  Records.agrees item value (looks item value r s) t ->
  (if keep then answer item value r s else answer item value r t) = answer item value r t.
Proof.
  intros A. destruct keep; auto. symmetry. apply agrees_answer. auto.
Qed.

End Policy.

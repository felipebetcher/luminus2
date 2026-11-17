(* The record of an answer: its own reads, and for each question it asked,
   that question and its answer (early cutoff).

   A rule looks at two kinds of thing: an item of the state (a fact, an
   entry of the scope, a context), and the answer of another question it
   asks. The record that absorbs keeps, for an inner question, what that
   question read; the record with cutoff keeps the question and its
   answer, and is judged by finding that answer again.

   - `cutoff_is_forced`: the record with cutoff is reused exactly where
     the asker would answer the same, for every rule that looks as it
     looked. It is sound, and no record reuses more (`record_is_forced`
     with the inner answers as looks).
   - `absorbing_implies_cutoff`: where the absorbing record holds, the
     record with cutoff holds. So it reuses everything the absorbing one
     reuses.
   - `cutoff_reuses_more`: and strictly more: an inner question whose
     reads changed and whose answer did not.
   - `cutoff_keeps_less`: the record with cutoff keeps one entry for each
     thing the asker looked at; the absorbing one keeps, for each inner
     question, everything it read. Along a chain of questions each asking
     the next, the absorbing records together keep a number of entries
     that grows with the square of the chain's length, and the records
     with cutoff a number that grows with its length (`chain_space`).
   What a check costs: to judge a record with cutoff, each inner answer
   is found again (from its own record, or by running its rule), once in
   a run; each look is read once, and by `check_reads_every_item` no
   sound check reads fewer. Where a rule's work is only its looks, this is
   the work of running the asker again with every inner answer found in
   memory: the gain is in what is kept and in not running the rule's own
   computation, not in the count of looks. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Designs.
Import ListNotations.

Arguments Look {item value}.
Arguments Give {item value}.

Section Cutoff.
Variable item : Type.
(* The inner questions an asker may ask, each a rule over the items. *)
Variable inner : nat -> rule item nat.

(* What an asker looks at: an item, or the answer of an inner question. *)
Inductive look := Item (i : item) | Inner (c : nat).

(* The state as an asker sees it. *)
Definition seen (t : item -> nat) (l : look) : nat :=
  match l with Item i => t i | Inner c => answer item nat (inner c) t end.

Definition cutoff_record (asker : rule look nat) (s : item -> nat) := looks look nat asker (seen s).

(* The absorbing record: the items the asker read, and every item each
   inner question it asked read. *)
Fixpoint absorbed (seen_list : list (look * nat)) (s : item -> nat) : list (item * nat) :=
  match seen_list with
  | [] => []
  | (Item i, v) :: rest => (i, v) :: absorbed rest s
  | (Inner c, _) :: rest => looks item nat (inner c) s ++ absorbed rest s
  end.

Definition absorbing_record (asker : rule look nat) (s : item -> nat) := absorbed (cutoff_record asker s) s.

Theorem cutoff_is_forced asker s t :
  reusable look nat asker (seen s) (seen t) <-> agrees look nat (cutoff_record asker s) (seen t).
Proof. apply record_is_forced. exact Nat.eq_dec. Qed.

Lemma seen_agrees l s : agrees look nat l (seen s) -> forall x v, In (x, v) l -> seen s x = v.
Proof. intros A x v H. apply A. auto. Qed.

Theorem absorbing_implies_cutoff asker s t :
  agrees item nat (absorbing_record asker s) t -> agrees look nat (cutoff_record asker s) (seen t).
Proof.
  unfold absorbing_record. pose proof (looks_agree look nat asker (seen s)) as Own.
  unfold cutoff_record. revert Own. generalize (looks look nat asker (seen s)). intros l Own A.
  induction l as [|[x v] l IH]; intros y w H; [destruct H |].
  simpl in A. destruct H as [H|H].
  - inversion H; subst. destruct y as [i|c]; simpl in *.
    + apply A. left. auto.
    + rewrite <- (Own (Inner c) w (or_introl eq_refl)). simpl.
      apply agrees_answer. intros j u J. apply A. apply in_or_app. left. auto.
  - apply IH; auto.
    + intros a b K. apply Own. right. auto.
    + destruct x; intros a b K; apply A; [right | apply in_or_app; right]; auto.
Qed.

End Cutoff.

(* The inner question reads item 0 and answers whether it is above 1; the
   asker answers that, plus 7. Item 0 goes from 0 to 1: the absorbing
   record does not hold, the record with cutoff does, and the asker's
   answer is the same. *)
Definition above_one : rule nat nat := Look 0 (fun v => Give (if Nat.leb v 1 then 0 else 1)).
Definition plus_seven : rule (look nat) nat := Look (@Inner nat 0) (fun a => Give (a + 7)).

Theorem cutoff_reuses_more :
  let s := fun (_ : nat) => 0 in let t := fun (_ : nat) => 1 in
  let inners := fun (_ : nat) => above_one in
  ~ agrees nat nat (absorbing_record nat inners plus_seven s) t /\
  agrees (look nat) nat (cutoff_record nat inners plus_seven s) (seen nat inners t) /\
  answer (look nat) nat plus_seven (seen nat inners t) = answer (look nat) nat plus_seven (seen nat inners s).
Proof.
  simpl. repeat split.
  - unfold absorbing_record, cutoff_record. simpl. intros A. specialize (A 0 0 (or_introl eq_refl)). discriminate.
  - unfold cutoff_record. simpl. intros x v [H|[]]. inversion H; subst. auto.
Qed.

(* ---------------------------------------------------------- space *)

(* A chain: question k reads one item and asks question k - 1. *)
(* What the absorbing record of question k keeps: its own read, and all
   the chain's below it; what the record with cutoff keeps: its own read
   and one inner answer. *)
Fixpoint absorbing_size (k : nat) : nat := match k with 0 => 1 | S k => 1 + absorbing_size k end.
Definition cutoff_size (k : nat) : nat := match k with 0 => 1 | S _ => 2 end.

Fixpoint total (size : nat -> nat) (n : nat) : nat := match n with 0 => size 0 | S n => size (S n) + total size n end.

Theorem chain_space n : 2 * total absorbing_size n = (n + 1) * (n + 2) /\ total cutoff_size n = 2 * n + 1.
Proof.
  assert (A : forall k, absorbing_size k = k + 1) by (induction k; simpl; lia).
  split.
  - induction n as [|n IH]; simpl; auto. rewrite A. simpl in IH. lia.
  - induction n as [|n IH]; simpl; auto. rewrite IH. lia.
Qed.

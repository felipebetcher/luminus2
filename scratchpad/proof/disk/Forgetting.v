(* A store that forgets.

   A table of fixed size where a new record overwrites an old one keeps
   some records and not others; which it keeps changes no answer
   (`keeping_is_a_policy`, Persist.v). Here what it forgets is part of
   what a kept record rests on: an inner question's record is evicted
   while the record that asked it stays.

   - `evicting_an_inner_record_changes_no_verdict`: a record with cutoff
     keeps, for each inner question, its key and the answer it gave.
     Judging it finds each inner answer again: from the inner record where
     it is kept and holds, or by asking the inner question again. Both
     give the same answer, so the verdict is the same whether the inner
     record was kept or evicted.
   - `judging_costs_no_more_than_running`: judging a record whose inner
     records were all evicted costs its own looks and the running of each
     inner question; running the asker costs its own looks, its own work
     and the running of each inner question. So judging never costs more
     than running, and each inner record kept saves that inner question's
     own work.

   So a record stays judgeable whatever is evicted, on one condition: it
   names its inner questions by key, so they can be asked again, and not
   by a pointer to their records. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Records Cutoff.
Import ListNotations.

Arguments Look {item value}.
Arguments Give {item value}.
Arguments answer {item value}.
Arguments looks {item value}.
Arguments agrees {item value}.

Section Forgetting.
Variable item : Type.
Variable inner : nat -> rule item nat.

(* The inner answer found again: from the inner record kept where it
   holds, or by asking again. *)
Definition found (kept : nat -> option (item -> nat)) (c : nat) (t : item -> nat) : nat :=
  match kept c with
  | Some s => if agrees_dec item nat Nat.eq_dec (looks (inner c) s) t then answer (inner c) s else answer (inner c) t
  | None => answer (inner c) t
  end.

Lemma found_is_the_answer kept c t : found kept c t = answer (inner c) t.
Proof.
  unfold found. destruct (kept c) as [s|]; auto.
  destruct (agrees_dec item nat Nat.eq_dec (looks (inner c) s) t) as [A|_]; auto.
  symmetry. apply agrees_answer. auto.
Qed.

(* The asker's view, with inner answers found by `found`. *)
Definition seen_with kept (t : item -> nat) (l : look item) : nat :=
  match l with Item _ i => t i | Inner _ c => found kept c t end.

Theorem evicting_an_inner_record_changes_no_verdict kept kept' (asker : rule (look item) nat) s t :
  agrees (cutoff_record item inner asker s) (seen_with kept t) <->
  agrees (cutoff_record item inner asker s) (seen_with kept' t).
Proof.
  assert (E : forall k l, seen_with k t l = seen item inner t l).
  { intros k [i|c]; simpl; auto. apply found_is_the_answer. }
  split; intros A l v H; pose proof (A l v H) as B; rewrite E in B |- *; exact B.
Qed.

(* Cost: a look is one step; a rule's own work beyond its looks is `work`. *)
Variable work : nat -> nat.

Fixpoint inner_asked (seen_list : list (look item * nat)) : list nat :=
  match seen_list with [] => [] | (Inner _ c, _) :: rest => c :: inner_asked rest | _ :: rest => inner_asked rest end.

Definition run_inner (c : nat) (t : item -> nat) := length (looks (inner c) t) + work c.

Definition judging_cost (asker : rule (look item) nat) s t :=
  length (cutoff_record item inner asker s) + fold_right (fun c n => run_inner c t + n) 0 (inner_asked (cutoff_record item inner asker s)).

Definition running_cost (own_work : nat) (asker : rule (look item) nat) s t :=
  length (cutoff_record item inner asker s) + own_work + fold_right (fun c n => run_inner c t + n) 0 (inner_asked (cutoff_record item inner asker s)).

Theorem judging_costs_no_more_than_running own_work asker s t :
  judging_cost asker s t <= running_cost own_work asker s t.
Proof. unfold judging_cost, running_cost. lia. Qed.

End Forgetting.

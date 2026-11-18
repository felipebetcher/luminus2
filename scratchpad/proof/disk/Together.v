(* Two runs at once on one store on disk.

   Each run adds records; the store is the records of both. A record is
   found by its question's key, and taken where its looks hold.

   - `answer_is_decided_by_looks`: a rule that looked at the same and
     found the same gives the same answer. So two records of one question
     with the same looks have one answer, whichever run wrote it.
   - `merged_in_either_order`: two stores, each of records a run of the
     question's rule wrote, merged in either order, give the same answer
     wherever either gives one, and that answer is the rule's. The order
     two processes wrote in changes nothing.
   - `unsound_record_breaks_the_order`: a record not written by a run of
     the rule its key names (another version of the rules, an answer not
     final when written, a record torn or damaged) makes the merged store
     answer by the order of writing.

   What must hold of a record for two runs to share a store: it is final
   when written (its answer is the rule's, not one found on the way); its
   key decides the rule (the version of the rules is in what it looked
   at, Trust.v); it is written whole or not at all (a transaction, which
   SQLite gives); and its looks are told apart exactly (Fingerprint.v). *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Records.
Import ListNotations.

Arguments Look {item value}.
Arguments Give {item value}.
Arguments answer {item value}.
Arguments looks {item value}.
Arguments agrees {item value}.

Section Together.
Variable item : Type.

Theorem answer_is_decided_by_looks (r : rule item nat) s t : looks r s = looks r t -> answer r s = answer r t.
Proof.
  intros e. symmetry. apply agrees_answer. rewrite e. apply looks_agree.
Qed.

(* A record: what it looked at and its answer. A store: a list. *)
Definition record := (list (item * nat) * nat)%type.

Fixpoint lookup (store : list record) (t : item -> nat) : option nat :=
  match store with
  | [] => None
  | (seen, a) :: rest => if agrees_dec item nat Nat.eq_dec seen t then Some a else lookup rest t
  end.

(* Every record is what a run of the rule wrote, on some state. *)
Definition written_by (r : rule item nat) (store : list record) :=
  forall seen a, In (seen, a) store -> exists s, seen = looks r s /\ a = answer r s.

Lemma lookup_is_the_rule r store t a : written_by r store -> lookup store t = Some a -> a = answer r t.
Proof.
  induction store as [|[seen b] rest IH]; simpl; intros W L; [discriminate |].
  destruct (agrees_dec item nat Nat.eq_dec seen t) as [A|_].
  - inversion L; subst. destruct (W seen a (or_introl eq_refl)) as [s [e1 e2]]. subst.
    symmetry. apply agrees_answer. auto.
  - apply IH; auto. intros x y H. apply W. right. auto.
Qed.

Theorem merged_in_either_order r one two t a b :
  written_by r one -> written_by r two ->
  lookup (one ++ two) t = Some a -> lookup (two ++ one) t = Some b -> a = b /\ a = answer r t.
Proof.
  intros W1 W2 L1 L2.
  assert (W12 : written_by r (one ++ two)) by (intros x y H; apply in_app_or in H as [H|H]; [apply W1 | apply W2]; auto).
  assert (W21 : written_by r (two ++ one)) by (intros x y H; apply in_app_or in H as [H|H]; [apply W2 | apply W1]; auto).
  rewrite (lookup_is_the_rule _ _ _ _ W12 L1), (lookup_is_the_rule _ _ _ _ W21 L2). auto.
Qed.

End Together.

Theorem unsound_record_breaks_the_order :
  let good : record nat := ([(0, 5)], 5) in
  let bad : record nat := ([(0, 5)], 6) in
  lookup nat [good; bad] (fun _ => 5) = Some 5 /\ lookup nat [bad; good] (fun _ => 5) = Some 6.
Proof. split; reflexivity. Qed.

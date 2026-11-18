(* A record judged by a fingerprint of what was read.

   A record keeps what its answer looked at and what it found
   (`record_is_forced`, Records.v). On disk it may keep, for each look, a
   fingerprint of the value found in place of the value.

   - `judged_by_print_is_sound` and `a_collision_is_unsound`, together
     `sound_iff_exact`: judging by fingerprints is sound, for every rule,
     exactly where the fingerprint is exact at each place: no two values
     that can be read there have one print.
   - `no_print_is_exact`: a fingerprint of bounded size over values
     without bound is never exact. So exactness is not made true by
     anyone: it is assumed, and holds with the probability the hash gives
     (for BLAKE3's 256 bits and n prints compared, a collision has
     probability below n * n / 2^257). This is the one place where "an
     answer given again is the answer computed" holds with overwhelming
     probability and not by proof.
   - `ids_are_exact`: within a run no fingerprint is needed. A value kept
     once per shape has an identity, its place in the run's table, and
     two identities are equal exactly where the values are. Across runs
     the identity means nothing (`handle_is_not_a_read`, Persist.v).

   To do without the assumption across runs: keep the value read, not its
   print, which is exact and costs the bytes of what was read; or keep
   prints and have the kernel check again what a record gives, which
   keeps by proof that no wrong block is admitted, and leaves to the hash
   only that the answers and diagnostics are the ones a run would give. *)
From Stdlib Require Import List Arith Lia FinFun.
From Proof Require Import Records.
Import ListNotations.

Arguments Look {item value}.
Arguments Give {item value}.
Arguments answer {item value}.
Arguments looks {item value}.

Section Fingerprint.
Variable item value hash : Type.
Hypothesis value_eq : forall a b : value, {a = b} + {a <> b}.
Variable print : item -> value -> hash.

Definition printed (seen : list (item * value)) : list (item * hash) := map (fun x => (fst x, print (fst x) (snd x))) seen.

Definition agrees_printed (kept : list (item * hash)) (t : item -> value) : Prop :=
  forall i h, In (i, h) kept -> print i (t i) = h.

(* Exact at every place: two values with one print are one value. *)
Definition exact : Prop := forall i a b, print i a = print i b -> a = b.

Theorem judged_by_print_is_sound :
  exact -> forall (r : rule item value) s t, agrees_printed (printed (looks r s)) t -> answer r t = answer r s.
Proof.
  intros E r s t A. apply agrees_answer. intros i v I.
  apply (E i). apply A. unfold printed. apply (in_map (fun x => (fst x, print (fst x) (snd x))) _ (i, v) I).
Qed.

Theorem a_collision_is_unsound i a b :
  a <> b -> print i a = print i b ->
  exists (r : rule item value) s t, agrees_printed (printed (looks r s)) t /\ answer r t <> answer r s.
Proof.
  intros n e.
  exists (Look i (fun x => if value_eq x a then Give 0 else Give 1)), (fun _ => a), (fun _ => b).
  simpl. destruct (value_eq a a) as [_|m]; [| contradiction]. destruct (value_eq b a) as [x|_]; [subst; contradiction |].
  simpl. split; [| discriminate].
  intros j h [H|[]]. inversion H; subst. auto.
Qed.

Theorem sound_iff_exact :
  (forall (r : rule item value) s t, agrees_printed (printed (looks r s)) t -> answer r t = answer r s) <-> exact.
Proof.
  split; [| intros E; apply judged_by_print_is_sound; auto].
  intros S i a b e. destruct (value_eq a b) as [x|n]; auto. exfalso.
  destruct (a_collision_is_unsound i a b n e) as [r [s [t [A D]]]]. apply D. apply S. auto.
Qed.

End Fingerprint.

(* A print of bounded size over values without bound is not exact. *)
Theorem no_print_is_exact (print : nat -> nat) (size : nat) :
  (forall v, print v < size) -> ~ (forall a b, print a = print b -> a = b).
Proof.
  intros B I.
  assert (D : NoDup (map print (seq 0 (S size)))) by (apply Injective_map_NoDup; [exact I | apply seq_NoDup]).
  assert (C : incl (map print (seq 0 (S size))) (seq 0 size)).
  { intros x H. apply in_map_iff in H as [v [e _]]. subst. apply in_seq. split; [lia | simpl; apply B]. }
  pose proof (NoDup_incl_length D C) as L. rewrite length_map, !length_seq in L. lia.
Qed.

(* Within a run: a value's identity is its place in the run's table. *)
Section Identity.
Variable value : Type.
Hypothesis value_eq : forall a b : value, {a = b} + {a <> b}.

Fixpoint position (v : value) (table : list value) : nat :=
  match table with [] => 0 | x :: rest => if value_eq v x then 0 else S (position v rest) end.

Lemma position_nth v table : In v table -> nth_error table (position v table) = Some v.
Proof.
  induction table as [|x rest IH]; simpl; [contradiction |]. intros [e|H].
  - subst. destruct (value_eq v v) as [_|n]; [auto | contradiction].
  - destruct (value_eq v x) as [e|_]; [subst; auto | apply IH; auto].
Qed.

Theorem ids_are_exact a b table :
  In a table -> In b table -> (position a table = position b table <-> a = b).
Proof.
  intros A B. split; [| intros e; subst; auto].
  intros e. pose proof (position_nth a table A) as Ea. pose proof (position_nth b table B) as Eb.
  rewrite e in Ea. rewrite Ea in Eb. inversion Eb. auto.
Qed.

End Identity.

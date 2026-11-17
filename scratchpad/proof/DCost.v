(* The lower bounds the criteria force on the design's costs, as
   theorems. Each is `check_reads_every_item` (Lower.v) where the items
   are what the criterion names.

   - `key_reads_every_used_variable`: a check that decides soundly whether
     an answer holds wherever its question stands, looking at the types of
     the scope's variables one at a time, looks at the type of every
     variable the question uses before it says yes. So a key that holds
     wherever the question stands costs, at least, a look at each
     variable it uses: what the canonical key costs.
   - `cutoff_finds_every_inner_answer`: a sound check of a record with
     cutoff, looking at the answers of the questions the answer asked one
     at a time, looks at each of them before it says yes. So after a
     change, each inner answer is found again: what the check with
     cutoff costs. *)
From Stdlib Require Import List Arith.
From Proof Require Import Lower.

Section Bounds.
Variable value : Type.
Variable other : value -> value.
Hypothesis other_differs : forall v, other v <> v.

(* The variables a question uses, numbered in order of use; what the
   scope gives each is its type. *)
Theorem key_reads_every_used_variable (used : list nat) (types : nat -> value) c :
  sound nat value types used c -> says nat value c types = true ->
  forall i, In i used -> In i (looked_at nat value c types).
Proof. apply (check_reads_every_item nat value Nat.eq_dec other other_differs). Qed.

(* The questions an answer asked, by key (here a number); what the store
   gives each is its answer. *)
Theorem cutoff_finds_every_inner_answer (asked : list nat) (answers : nat -> value) c :
  sound nat value answers asked c -> says nat value c answers = true ->
  forall i, In i asked -> In i (looked_at nat value c answers).
Proof. apply (check_reads_every_item nat value Nat.eq_dec other other_differs). Qed.

End Bounds.

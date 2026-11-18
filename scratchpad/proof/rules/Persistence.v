(* What a question does from a store with more facts: the statements.

   This file states what will be proved, so that it can be read and
   searched for counterexamples before the proof; the theorems are
   admitted until their proofs land, and Axioms.v does not print them.

   - `persistence` (P-mono): a question that answers from a store and
     keeps nothing it did not keep before gives the same answer from a
     store above it, which holds no fact of a cell made where the question
     runs, ending above where it ended; or there it stops in a conflict.
   - `persistence_exact` (P-exact): a block's question, asked where no
     question is open, from two stores that differ only in facts other
     blocks own and committed, final: where it answers or conflicts from
     the first, it does the same from the second, with the same tells; the
     second holds those facts beside what the first ends with.
   - `waking_order_free` (W): the checks a tell wakes, run in any order,
     end with the same facts and the same verdict: all hold, or a conflict.
     The design wakes them in one order; this says no other order an
     implementation might take changes what a frame comes to, beyond
     which conflict a refusal names.

   Who rests on them: Settled.v's theorems carried to the design (a check
   is a monotone function of the store, by `persistence`); the blocks'
   order (conduct/, `ends_alike`, by `persistence_exact`); Stages.v's
   iterate over the design (by `waking_order_free`). *)
From Stdlib Require Import List Arith Permutation.
From Stdlib Require Cantor.
From Proof Require Import Design DCore.
Import ListNotations.

Section Persistence.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
(* The joins' laws and their final answers (Design.v). *)
Hypothesis laws : join_laws improve.
Hypothesis kept : final_is_kept improve final.

Local Abbreviation run := (run improve final cells_of rule declare).
Local Abbreviation wake := (wake improve final cells_of rule declare).

(* Where a run stands, but for what is told. *)
Definition same_frame (s t : state) :=
  place s = place t /\ scope s = scope t /\ forces s = forces t /\ open s = open t /\ mark s = mark t.

(* Each fact of the first store is in the second at least as far up its
   join. *)
Definition improved_facts (s t : state) :=
  forall f v, find (facts s) f = Some v -> exists w, find (facts t) f = Some w /\ up improve f v w.

Definition above (s t : state) := improved_facts s t /\ same_frame s t /\ waiting s = waiting t.

(* A hole is made under a place where the path in its name has the place
   (inside the block) as its end. *)
Definition hole_path (n : nat) : list nat := path_of_code (snd (Cantor.of_nat n)).
Definition made_under (p : list nat) (n : nat) :=
  0 < fst (Cantor.of_nat n) /\ exists x, hole_path n = x ++ block_place p.

(* The second store holds no fact of a hole the question's rule makes
   that the first does not hold alike. *)
Definition fresh_under (p : list nat) (s t : state) :=
  forall n, made_under p n -> find (facts t) (fact_code (Made n)) = find (facts s) (fact_code (Made n)).

Definition conflict (o : outcome) := exists a b p, o = Stops (Conflict a b p).

(* (P-mono) *)
Theorem persistence s q us r s1 t o t1 :
  run s (Ask (Ruled q us) Ret) (Gives r) s1 -> waiting s1 = waiting s ->
  above s t -> fresh_under (0 :: place s) s t ->
  run t (Ask (Ruled q us) Ret) o t1 ->
  (o = Gives r /\ above s1 t1) \/ conflict o.
Admitted.

(* The second store is the first and facts other blocks own, committed:
   final, and absent from the first. `b` is the block asked. *)
Definition others_committed (b : nat) (s t : state) :=
  same_frame s t /\ waiting s = waiting t /\
  forall f, find (facts t) f = find (facts s) f \/
            (find (facts s) f = None /\
             exists b' n v, f = fact_code (Owned b' n) /\ b' <> b /\ find (facts t) f = Some v /\ final f v = true).

(* What the second store ends with: what the first ends with, and the
   others' facts it began with. *)
Definition ends_with_others (s1 t t1 : state) :=
  same_frame s1 t1 /\ waiting s1 = waiting t1 /\
  forall f, find (facts t1) f = match find (facts s1) f with Some v => Some v | None => find (facts t) f end.

(* (P-exact) *)
Theorem persistence_exact b s t o s1 o' t1 :
  open s = [] -> others_committed b s t ->
  run s (Ask (Ruled b []) Ret) o s1 ->
  (match o with Gives _ => waiting s1 = waiting s | Stops (Conflict _ _ _) => True | _ => False end) ->
  run t (Ask (Ruled b []) Ret) o' t1 ->
  o' = o /\ ends_with_others s1 t t1.
Admitted.

(* (W) *)
Theorem waking_order_free s cs cs' o s1 o' s1' :
  Permutation cs cs' ->
  wake s cs o s1 -> wake s cs' o' s1' ->
  (o = Gives (Ok 0) /\ o' = Gives (Ok 0) /\ (forall f, find (facts s1) f = find (facts s1') f)) \/
  (conflict o /\ conflict o').
Admitted.

End Persistence.

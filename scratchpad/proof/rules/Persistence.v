(* What a question does from a store with more facts: the statements.

   This file states what will be proved, so that it can be read and
   searched for counterexamples before the proof; the theorems are
   admitted until their proofs land, and Axioms.v does not print them.

   - `persistence` (P-mono): a question that answers from a store with
     no check kept, and keeps none, gives the same answer from a store
     above it that holds the same of every fact its work can tell
     (`made_by`), ending above where it ended; or there it stops in a
     conflict.
   - `persistence_exact` (P-exact): a block's question, asked where no
     question is open, from two stores that differ only in facts other
     blocks own and committed, final: where it answers from the first,
     it answers the same from the second, with the same tells; where it
     conflicts, it conflicts, though perhaps naming another conflict.
   - `waking_order_free` (W): the checks a tell wakes, run in any order,
     end with the same facts and the same verdict: all hold, or a conflict.
     The design wakes them in one order; this says no other order an
     implementation might take changes what a frame comes to, beyond
     which conflict a refusal names.

   These three are proved only for runs that keep no check (Fragment.v).
   For every program they are not needed for safety: a run that searches
   is deterministic, and the kernel, whose runs keep no check, checks
   what it produced. A route for whoever takes them up: induction on the
   first run's derivation, the second read off its own derivation, never
   run again. Inside a frame the question opens, a fact the two stores
   differ in cannot be told, so a frame that ends without waiting runs
   alike step for step. At the question's own level the second store is
   ahead, and a check the first keeps but the second already ran carries
   the second's run as evidence, to be met when the first runs it.
   Earlier forms of these statements failed on a hole made at a later
   step, on a block's own facts, on a check kept before the question, on
   a block's key, and on a conflict named differently.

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

(* What a question's work can tell from where it runs: holes of its block
   made at or after its place, and, for a block's question asked at the
   top, the block's own facts. *)
Definition made_by (s : state) (key : nat) (f : nat) : bool :=
  match fact_of_code f with
  | Made n => let (k, p) := Cantor.of_nat n in
      Nat.eqb k (S (code (outermost (key :: maker s)))) && at_or_after (path_of_code p) (block_place (0 :: place s))
  | Owned b _ => match open s with [] => Nat.eqb b key | _ => false end
  end.

(* The second store holds the same as the first of every fact the
   question's work can tell. *)
Definition fresh_for (s : state) (q : nat) (us : list nat) (t : state) :=
  forall v f, view_of (scope s) us = Some v -> made_by s (key_of q v) f = true -> find (facts t) f = find (facts s) f.

Definition conflict (o : outcome) := exists a b p, o = Stops (Conflict a b p).

(* (P-mono) *)
Theorem persistence s q us r s1 t o t1 :
  waiting s = [] -> run s (Ask (Ruled q us) Ret) (Gives r) s1 -> waiting s1 = [] ->
  above s t -> fresh_for s q us t ->
  run t (Ask (Ruled q us) Ret) o t1 ->
  (o = Gives r /\ above s1 t1) \/ conflict o.
Admitted.

(* The second store is the first and facts other blocks own, committed:
   final, and absent from the first. `b` is the block asked. *)
Definition others_committed (b : nat) (s t : state) :=
  same_frame s t /\ waiting s = waiting t /\
  forall f, find (facts t) f = find (facts s) f \/
            (find (facts s) f = None /\
             exists b' n v, f = fact_code (Owned b' n) /\ b' <> key_of b [] /\ find (facts t) f = Some v /\ final f v = true).

(* What the second store ends with: what the first ends with, and the
   others' facts it began with. *)
Definition ends_with_others (s1 t t1 : state) :=
  same_frame s1 t1 /\ waiting s1 = waiting t1 /\
  forall f, find (facts t1) f = match find (facts s1) f with Some v => Some v | None => find (facts t) f end.

(* (P-exact): the same answer and tells; a conflict stays a conflict, but
   which one is named may differ. *)
Theorem persistence_exact b s t o s1 o' t1 :
  open s = [] -> waiting s = [] -> others_committed b s t ->
  run s (Ask (Ruled b []) Ret) o s1 ->
  (match o with Gives _ => waiting s1 = [] | Stops (Conflict _ _ _) => True | _ => False end) ->
  run t (Ask (Ruled b []) Ret) o' t1 ->
  (o' = o /\ ends_with_others s1 t t1) \/ (conflict o /\ conflict o').
Admitted.

(* (W) *)
Theorem waking_order_free s cs cs' o s1 o' s1' :
  Permutation cs cs' ->
  wake s cs o s1 -> wake s cs' o' s1' ->
  (o = Gives (Ok 0) /\ o' = Gives (Ok 0) /\ (forall f, find (facts s1) f = find (facts s1') f)) \/
  (conflict o /\ conflict o').
Admitted.

End Persistence.

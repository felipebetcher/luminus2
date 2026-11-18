(* What every file of the catalogue writes its cases with, over Design.v.

   - `computes`: a run found by the evaluator of DBounds.v that does not
     run out is a run of the design (`budget_only_refuses`). The tactic
     `runs` proves a run, or its outcome and what it leaves, by computing.
   - A case runs as one block. The block's question is question 0; its
     rule is its try, an attempt of the block's work, so the block's
     facts are told in the block's own frame; the conductor asks the
     block's question in no frame (`conducted`, `in_block`). The block's
     facts are `Owned` by it; a hole's filling is `Made`.
   - Each fact has its own join and its own final answers, chosen here by
     a table from facts to laws: told once (every answer final); rising,
     a number that improves to the larger and is final once sealed; a
     collection, a set that grows by union and is final once sealed.
     Sealing is telling the final answer. A hole's filling is told once.
   - A rule reads a fact's value only where it is final (`Final`), or
     goes on once it says at least something (`AtLeast`).
   - A tell and a check give their rule no result: a tell the join
     refuses, or a check that fails, stops the run in conflict, which an
     attempt sees as a refusal.
   - Fact numbers and question numbers are kept small: a key is built by
     Cantor pairs of unary numbers, and a large one costs Rocq memory and
     stack, though it means the same. *)
From Stdlib Require Import List Arith Lia.
From Stdlib Require Cantor.
From Proof Require Import Design DBounds.
Import ListNotations.

(* ------------------------------------------------------------ running *)

Lemma computes improve final cells_of rule declare n s p o s1 :
  go improve final cells_of rule declare false n (TRun p) s = Some (o, s1) -> o <> Stops Bounded ->
  run improve final cells_of rule declare s p o s1.
Proof. intros E B. exact (budget_only_refuses improve final cells_of rule declare false eq_refl n (TRun p) s o s1 E B). Qed.

Ltac run_now := apply (computes _ _ _ _ _ 2000); [vm_compute; reflexivity | discriminate].

(* -------------------------------------------------------------- laws *)

Inductive fact_law := Once | Rising | Collection.

Definition join_once (a b : nat) := if Nat.eqb a b then Some a else None.

Definition rising (v : nat) := 2 * v.
Definition rising_final (v : nat) := 2 * v + 1.
Definition join_rising (a b : nat) :=
  let x := a / 2 in let y := b / 2 in let m := Nat.max x y in
  if orb (andb (Nat.odd a) (Nat.ltb x m)) (andb (Nat.odd b) (Nat.ltb y m)) then None
  else Some (2 * m + (if orb (Nat.odd a) (Nat.odd b) then 1 else 0)).

(* A set: member i is bit i + 1; bit 0 seals it. *)
Definition member (i : nat) := 2 ^ S i.
Definition set_of (l : list nat) := fold_right (fun i acc => Nat.lor (member i) acc) 0 l.
Definition sealed (x : nat) := Nat.lor 1 x.
Definition members (x : nat) : list nat := filter (fun i => Nat.testbit x (S i)) (seq 0 (Nat.log2 x)).
Definition join_collection (a b : nat) :=
  if andb (Nat.odd a) (Nat.odd b) then (if Nat.eqb a b then Some a else None)
  else if Nat.odd a then (if Nat.eqb (Nat.lor a b) a then Some a else None)
  else if Nat.odd b then (if Nat.eqb (Nat.lor a b) b then Some b else None)
  else Some (Nat.lor a b).

(* The engine passes a fact's key: an owned fact takes the law its number
   is given; a hole's filling is told once. *)
Definition law_of (laws : nat -> fact_law) (key : nat) : fact_law :=
  match fact_of_code key with Owned _ n => laws n | Made _ => Once end.
Definition improve_by (laws : nat -> fact_law) (f : nat) :=
  match law_of laws f with Once => join_once | Rising => join_rising | Collection => join_collection end.
Definition final_by (laws : nat -> fact_law) (f v : nat) :=
  match law_of laws f with Once => true | Rising | Collection => Nat.odd v end.

(* No value of the cases mentions a cell, but where a case says so. *)
Definition no_cells (_ : nat) : list nat := [].

(* A question with one rule, answered once, assuming nothing of itself,
   propagating (stage 0). *)
Definition plain (_ : nat) : declared := Declared One join_once (fun _ => true) None 0.

(* Questions of later stages: choices, run where the block's propagation
   is done, the least stage first, then the earliest place. *)
Definition staged_by (stage : nat -> nat) (q : nat) : declared := Declared One join_once (fun _ => true) None (stage q).

(* Two numbers as one, to tell a rule two cells' names in one fact. *)
Definition pair (a b : nat) := Cantor.to_nat (a, b).
Definition first_of_pair (n : nat) := fst (Cantor.of_nat n).
Definition second_of_pair (n : nat) := snd (Cantor.of_nat n).

(* ------------------------------------------------------------ the block *)

Definition block := 0.
Definition the_block := key_of block [].

(* The key in the store of a fact the block owns, and of a cell. *)
Definition named (n : nat) := fact_code (Owned the_block n).
Definition made (c : nat) := fact_code (Made c).

(* The block's question runs the block's work in its try; every other
   question has the case's rule. *)
Definition in_block (work : prog) (rule : nat -> prog) (q : nat) : prog :=
  if Nat.eqb q block then Attempt work Ret else rule q.

(* The conductor asks the block's question. *)
Definition conducted : prog := Ask (Ruled block []) Ret.

(* A run from s with outcome o, leaving the facts told and the checks
   kept of t. The rest of the final state (the place the run stands at,
   the scope and contexts given back) is the engine's own. *)
Definition runs_in laws declare cells rule s p o t :=
  exists s1, run (improve_by laws) (final_by laws) cells rule declare s p o s1 /\
             facts s1 = facts t /\ waiting s1 = waiting t.

(* A block whose work is `work`, conducted from s. *)
Definition block_runs laws declare cells rule work s o t :=
  runs_in laws declare cells (in_block work rule) s conducted o t.

(* The block's work as its try runs it, before the try chooses: from the
   block's frame, where its question is open and nothing is kept. Here a
   stop is seen as the work ends; the block's question sees a conflict
   as `Refused conflicted`. *)
Definition framed_block (s : state) := State (facts s) [1; 0] [] [] [(the_block, None)] [] [1; 0].
Definition body_runs laws declare cells rule work s o t :=
  runs_in laws declare cells (in_block work rule) (framed_block s) work o t.

(* What a report reads at a conflict: the fact (or the check's
   question), the value that stands in the store, the value refused, and
   its place. *)
Definition conflict_report (o : outcome) (s1 : state) : option (nat * option nat * nat * list nat) :=
  match o with Stops (Conflict f v p) => Some (f, find (facts s1) f, v, p) | _ => None end.

Lemma ends_of_run laws declare cells rule s p o t :
  run (improve_by laws) (final_by laws) cells rule declare s p o t -> runs_in laws declare cells rule s p o t.
Proof. intros H. exists t. auto. Qed.

(* Splits a conjunction of runs, and no further. *)
Ltac conj_split := repeat match goal with |- let _ := _ in _ => intro | |- _ /\ _ => split end.

(* Proves a run, or a run's outcome and facts, by computing it. *)
Ltac runs :=
  first [ run_now
        | hnf; eexists; split; [run_now | split; vm_compute; reflexivity]
        | apply ends_of_run; run_now ].

(* The state where a conductor's run starts, and one with facts told. *)
Definition empty := at_start.
Definition with_facts (l : list (nat * nat)) := State l [0] [] [] [] [] [].

(* ------------------------------------------------------------ programs *)

Definition on_ok (k : nat -> prog) (r : result) : prog :=
  match r with Ok v => k v | Refused d => Ret (Refused d) end.

Definition give v := Ret (Ok v).
Definition refuse := Ret (Refused 0).
Definition ask q (k : nat -> prog) := Ask q (on_ok k).
Definition tell f v (k : prog) := Tell (Owned the_block f) v k.
Definition tell_cell c v (k : prog) := Tell (Made c) v k.
Definition put p (body : prog) (k : nat -> prog) := Put p body (on_ok k).
Definition final_of f (k : nat -> prog) := ask (Final (Owned the_block f)) k.
Definition final_cell c (k : nat -> prog) := ask (Final (Made c)) k.
Definition at_least f v (k : prog) := ask (AtLeast (Owned the_block f) v) (fun _ => k).
Definition in_force c (k : nat -> prog) := ask (InForce c) k.

Fixpoint each {A} (l : list A) (step : A -> prog -> prog) (k : prog) : prog :=
  match l with [] => k | x :: rest => step x (each rest step k) end.

Fixpoint first_of (choices : list nat) (try : nat -> prog) : prog :=
  match choices with
  | [] => refuse
  | c :: rest => Attempt (try c) (fun r => match r with Ok v => give v | Refused _ => first_of rest try end)
  end.

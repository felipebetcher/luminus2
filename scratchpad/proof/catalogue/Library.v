(* What every file of the catalogue writes its cases with, over Design.v.

   - `computes`: a run found by the evaluator of DBounds.v that does not
     run out is a run of the design (`budget_only_refuses`). The tactic
     `runs` proves a run by computing it.
   - Each fact has its own join and its own final answers, chosen here by
     a table from facts to laws: told once (every answer final); rising,
     a number that improves to the larger and is final once sealed; a
     collection, a set that grows by union and is final once sealed.
     Sealing is telling the final answer: a rising number with its last
     bit set, a set with its seal bit and all its members. After a final
     answer the join refuses what is above it. Whoever seals must know
     the final answer, since it cannot read one that is not final: a set
     many rules add to reaches its sealer in their answers.
   - A rule reads a fact's value only where it is final (`Final`), or
     goes on once it says at least something (`AtLeast`). What is not
     final is never read: a fact that may still be told is waited on.
   - The helpers of programs pass a refusal up and go on with an answer,
     as a rule written in Rust does with `?`. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DBounds.
Import ListNotations.

(* ------------------------------------------------------------ running *)

Lemma computes improve final rule declare n s p o s1 :
  go improve final rule declare false n (TRun p) s = Some (o, s1) -> o <> Stops Bounded ->
  run improve final rule declare s p o s1.
Proof. intros E B. exact (budget_only_refuses improve final rule declare false eq_refl n (TRun p) s o s1 E B). Qed.

Ltac runs := hnf; apply (computes _ _ _ _ 2000); [vm_compute; reflexivity | discriminate].

Definition empty := State [] 0 [] [] [] [].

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

Definition improve_by (laws : nat -> fact_law) (f : nat) :=
  match laws f with Once => join_once | Rising => join_rising | Collection => join_collection end.
Definition final_by (laws : nat -> fact_law) (f v : nat) :=
  match laws f with Once => true | Rising | Collection => Nat.odd v end.

(* A question with one rule, answered once, assuming nothing of itself. *)
Definition plain (_ : nat) : declared := Declared One join_once (fun _ => true) None.

Definition runs_in laws declare rule s p o s1 := run (improve_by laws) (final_by laws) rule declare s p o s1.

(* ------------------------------------------------------------ programs *)

Definition on_ok (k : nat -> prog) (r : result) : prog :=
  match r with Ok v => k v | Refused d => Ret (Refused d) end.

Definition give v := Ret (Ok v).
Definition refuse := Ret (Refused 0).
Definition ask q (k : nat -> prog) := Ask q (on_ok k).
Definition tell f v (k : prog) := Tell f v (on_ok (fun _ => k)).
Definition put p (body : prog) (k : nat -> prog) := Put p body (on_ok k).
Definition final_of f (k : nat -> prog) := ask (Final f) k.
Definition at_least f v (k : prog) := ask (AtLeast f v) (fun _ => k).
Definition in_force c (k : nat -> prog) := ask (InForce c) k.

Fixpoint each {A} (l : list A) (step : A -> prog -> prog) (k : prog) : prog :=
  match l with [] => k | x :: rest => step x (each rest step k) end.

Fixpoint first_of (choices : list nat) (try : nat -> prog) : prog :=
  match choices with
  | [] => refuse
  | c :: rest => Attempt (try c) (fun r => match r with Ok v => give v | Refused _ => first_of rest try end)
  end.

(* A fact told once, filled where it is empty: what `make` gives is told;
   where another value is told already, the tell refuses, what was made
   is taken back, and the value told is read. *)
Definition fill_once (f : nat) (make : (nat -> prog) -> prog) (k : nat -> prog) : prog :=
  Attempt (make (fun v => tell f v (give v)))
    (fun r => match r with Ok v => k v | Refused _ => final_of f k end).

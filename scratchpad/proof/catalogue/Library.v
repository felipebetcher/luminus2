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
     as a rule written in Rust does with `?`. A tell and a check give
     their rule no result: a tell the join refuses, or a check that
     fails, stops the run in conflict, which an attempt sees as a
     refusal. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DBounds.
Import ListNotations.

(* ------------------------------------------------------------ running *)

Lemma computes improve final rule declare n s p o s1 :
  go improve final rule declare false n (TRun p) s = Some (o, s1) -> o <> Stops Bounded ->
  run improve final rule declare s p o s1.
Proof. intros E B. exact (budget_only_refuses improve final rule declare false eq_refl n (TRun p) s o s1 E B). Qed.

Ltac run_now := apply (computes _ _ _ _ 2000); [vm_compute; reflexivity | discriminate].

Definition empty := State [] [0] [] [] [] [].

(* The key in the store of a fact named by a number, and of a cell. *)
Definition named (n : nat) := fact_code (Named n).
Definition made (c : nat) := fact_code (Made c).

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

(* The engine passes a fact's key: a named fact takes the law its number
   is given; a cell is told once. *)
Definition law_of (laws : nat -> fact_law) (key : nat) : fact_law :=
  match fact_of_code key with Named n => laws n | Made _ => Once end.
Definition improve_by (laws : nat -> fact_law) (f : nat) :=
  match law_of laws f with Once => join_once | Rising => join_rising | Collection => join_collection end.
Definition final_by (laws : nat -> fact_law) (f v : nat) :=
  match law_of laws f with Once => true | Rising | Collection => Nat.odd v end.

(* A question with one rule, answered once, assuming nothing of itself. *)
Definition plain (_ : nat) : declared := Declared One join_once (fun _ => true) None.

(* A run from s ends with outcome o, the facts told and the checks kept
   of t. The rest of the final state (the place the run stands at, the
   scope and contexts given back) is the engine's own and is not
   stated. *)
Definition runs_in laws declare rule s p o t :=
  exists s1, run (improve_by laws) (final_by laws) rule declare s p o s1 /\ facts s1 = facts t /\ waiting s1 = waiting t.

Lemma ends_of_run laws declare rule s p o t :
  run (improve_by laws) (final_by laws) rule declare s p o t -> runs_in laws declare rule s p o t.
Proof. intros H. exists t. auto. Qed.

(* Splits a conjunction of runs, and no further. *)
Ltac conj_split := repeat match goal with |- let _ := _ in _ => intro | |- _ /\ _ => split end.

(* Proves a run, or a run's outcome and facts, by computing it. *)
Ltac runs :=
  first [ run_now
        | apply ends_of_run; run_now
        | hnf; eexists; split; [run_now | split; vm_compute; reflexivity] ].

(* ------------------------------------------------------------ programs *)

Definition on_ok (k : nat -> prog) (r : result) : prog :=
  match r with Ok v => k v | Refused d => Ret (Refused d) end.

Definition give v := Ret (Ok v).
Definition refuse := Ret (Refused 0).
Definition ask q (k : nat -> prog) := Ask q (on_ok k).
Definition tell f v (k : prog) := Tell (Named f) v k.
Definition tell_cell c v (k : prog) := Tell (Made c) v k.
Definition put p (body : prog) (k : nat -> prog) := Put p body (on_ok k).
Definition final_of f (k : nat -> prog) := ask (Final (Named f)) k.
Definition final_cell c (k : nat -> prog) := ask (Final (Made c)) k.
Definition at_least f v (k : prog) := ask (AtLeast (Named f) v) (fun _ => k).
Definition in_force c (k : nat -> prog) := ask (InForce c) k.

Fixpoint each {A} (l : list A) (step : A -> prog -> prog) (k : prog) : prog :=
  match l with [] => k | x :: rest => step x (each rest step k) end.

Fixpoint first_of (choices : list nat) (try : nat -> prog) : prog :=
  match choices with
  | [] => refuse
  | c :: rest => Attempt (try c) (fun r => match r with Ok v => give v | Refused _ => first_of rest try end)
  end.

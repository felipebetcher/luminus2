(* Group 5 of the catalogue: a refinement in a branch.

   A branch refines a variable for its extent (`Put (Refine level v)`),
   every question beneath reads it (`KnownAt`), and a put only adds what
   is known (`puts_exact`, DPuts.v). An answer that read the
   refinement differs outside the branch (`refinement_read`).

   - 5.1 `branch_reentered`: a check made in branch 1 waits; branch 2,
     while it is open, solves what it waits on; the engine runs the check
     again in the scope it was kept in, where branch 1's refinement
     holds, and it passes; branch 2 still sees its own, and after the
     match neither holds.
   - 5.2 `outside_unknown`: an unknown made before a branch, compared
     inside it with the refined variable, is solved to the variable, a
     term that holds outside; made inside the branch, to what the branch
     knows.

   5.3 (one write logged for undo and for the collector) is about how an
   implementation keeps its log: undo is `undo_restores`, and what a
   collector needs is outside a model of the state (8.13). *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design.
From Catalogue Require Import Library.
Import ListNotations.

Definition laws (_ : nat) := Once.
Definition Runs := runs_in laws plain.

(* ------------------------------------------------------------- 5.1 *)

Definition variable_n := 0.
Definition zero_ := 0.
Definition succ_ := 1.
Definition unknown_k := 900.
Definition passed := 901.
Definition made_in_branch_1 := 1.

Definition branch_check (_ : nat -> option nat) (q : nat) : prog :=
  if Nat.eqb q made_in_branch_1 then
    final_of unknown_k (fun _ => ask (KnownAt variable_n) (fun kn =>
      if Nat.eqb kn (S zero_) then tell passed 1 (give 0) else refuse))
  else refuse.

Definition match_n : prog :=
  Put (Bind 0)
    (put (Refine variable_n zero_) (Check made_in_branch_1 [variable_n] 0 ( give 0)) (fun _ =>
     put (Refine variable_n succ_) (tell unknown_k 1 (ask (KnownAt variable_n) give)) (fun in_branch_2 =>
     ask (KnownAt variable_n) (fun after => give (10 * in_branch_2 + after)))))
    Ret.

Theorem branch_reentered :
  Runs branch_check empty match_n (Gives (Ok 20)) (State [(named passed, 1); (named unknown_k, 1)] [0] [] [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 5.2 *)

Definition unknown_x := 910.
Definition born_x := 911.
Definition x_is_n := 2.
Definition term_zero := 1.
Definition term_n := 2.

Definition solving (_ : nat -> option nat) (q : nat) : prog :=
  if Nat.eqb q x_is_n then
    ask (KnownAt variable_n) (fun now =>
      final_of born_x (fun then_ =>
        let solution := if Nat.eqb now (S zero_) then term_zero else term_n in
        tell unknown_x (if Nat.eqb now then_ then solution else term_n) (give 0)))
  else refuse.

Definition make_x (k : prog) : prog := ask (KnownAt variable_n) (fun now => tell born_x now k).

Theorem outside_unknown :
  Runs solving empty
    (Put (Bind 0) (make_x (Put (Refine variable_n zero_) (Ask (Ruled x_is_n [variable_n]) Ret) Ret)) Ret)
    (Gives (Ok 0)) (State [(named unknown_x, term_n); (named born_x, 0)] [0] [] [] [] []) /\
  Runs solving empty
    (Put (Bind 0) (Put (Refine variable_n zero_) (make_x (Ask (Ruled x_is_n [variable_n]) Ret)) Ret) Ret)
    (Gives (Ok 0)) (State [(named unknown_x, term_zero); (named born_x, S zero_)] [0] [] [] [] []).
Proof. conj_split; runs. Qed.

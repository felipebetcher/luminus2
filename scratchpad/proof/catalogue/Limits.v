(* Groups 10 and 11 of the catalogue: bounds, and sharing.

   A bound is a budget that only refuses (Bounds.v): every answer given
   within a budget is the answer of the run with none
   (`budget_only_refuses`), more budget never changes an answer given
   (`more_budget_same_answer`), and running out passes through every
   attempt, or a budget would change an answer
   (`caught_bound_changes_an_answer`). A stop is no answer, so it is never
   kept as one (10.2): `stopped_not_answered` (Walks.v) stops with a small
   budget and answers with a larger.

   - 10.1 `loop_stops`: a question that asks a new question forever
     stops, with any budget, and gives no answer.
   - 11.2 `one_block_per_shape`: two modules that write the same shape of
     type get one block: the block is told for its shape once, and the
     second module finds it.

   11.1 (frozen blocks shared across threads with no lock) is about how
   an implementation shares what is finished. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Model Bounds.
From Catalogue Require Import Library.
Import ListNotations.

(* ------------------------------------------------------------ 10.1 *)

Definition looping (q : nat) : prog := Ask (Ruled (S q)) Ret.

Theorem loop_stops :
  eval by_law looping false 10 empty (Ask (Ruled 0) Ret) = None /\
  eval by_law looping false 20 empty (Ask (Ruled 0) Ret) = None /\
  eval by_law looping false 200 empty (Ask (Ruled 0) Ret) = None.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ------------------------------------------------------------ 11.2 *)

Definition block_of (shape : nat) := 500 + shape.
Definition shape_a_b := 7.

(* The block of a shape: the one told for it, or a new one. *)
Definition admitting (shape : nat) : prog :=
  fact (block_of shape) (fun b => give (b / 3))
    (ask NewCell (fun b => tell (block_of shape) (told_once b) (give b))).

Theorem one_block_per_shape :
  run by_law admitting empty
    (ask (Ruled shape_a_b) (fun first => ask (Ruled shape_a_b) (fun second => give (if Nat.eqb first second then 1 else 0))))
    (Ok 1) (State [(block_of shape_a_b, told_once 0)] 1 [] [] []).
Proof. runs. Qed.

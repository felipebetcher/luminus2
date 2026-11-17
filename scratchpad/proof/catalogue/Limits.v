(* Groups 10 and 11 of the catalogue: bounds, and sharing.

   A bound is a budget that only refuses (DBounds.v): whatever the
   evaluator with a budget gives that is not running out is what the
   design gives (`budget_only_refuses`), waking included. Running out is
   a stop no rule sees, so no attempt catches it and it is never kept as
   an answer (10.2): `stopped_not_answered` (Walks.v) stops with a small
   budget and answers with a larger.

   - 10.1 `loop_stops`: a question that asks a new question forever
     stops, with every budget tried, and gives no answer.
   - 11.2 `one_block_per_shape`: two modules that write the same shape of
     type get one block: the block of a shape is told once, and the
     second module's tell of another block refuses, so it reads the
     first.

   11.1 (frozen blocks shared across threads with no lock) is about how
   an implementation shares what is finished. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DBounds.
From Catalogue Require Import Library.
Import ListNotations.

Definition laws (_ : nat) := Once.
Definition Runs := runs_in laws plain.

(* ------------------------------------------------------------ 10.1 *)

Definition looping (_ : nat -> option nat) (q : nat) : prog := Ask (Ruled (S q)) Ret.

Theorem loop_stops :
  (exists s, go (improve_by laws) (final_by laws) looping plain false 10 (TRun (Ask (Ruled 0) Ret)) empty = Some (Stops Bounded, s)) /\
  (exists s, go (improve_by laws) (final_by laws) looping plain false 200 (TRun (Ask (Ruled 0) Ret)) empty = Some (Stops Bounded, s)).
Proof. split; eexists; vm_compute; reflexivity. Qed.

(* ------------------------------------------------------------ 11.2 *)

Definition block_of (shape : nat) := 500 + shape.
Definition shape_a_b := 7.

Definition admitting (_ : nat -> option nat) (shape : nat) : prog :=
  fill_once (block_of shape) (fun k => ask NewCell k) give.

Theorem one_block_per_shape :
  Runs admitting empty
    (ask (Ruled shape_a_b) (fun first => ask (Ruled shape_a_b) (fun second => give (if Nat.eqb first second then 1 else 0))))
    (Gives (Ok 1)) (State [(block_of shape_a_b, 0)] 2 [] [] [] []).
Proof. runs. Qed.

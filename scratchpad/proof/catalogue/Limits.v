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
     type get one block: the block is made by the question of its shape,
     so it has one name however often and wherever it is asked.

   - 11.1 `threads_name_cells_alike`: two threads over one frozen store
     each make a cell; a cell is named by what made it, so the cell of
     one question has one name on both threads and the cells of two
     questions have two, and either order of doing both gives the stores
     the two threads made, joined. What crosses frozen is what is final
     (`final_is_frozen`, conduct/); reading it with no lock is how an
     implementation shares what does not change. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DBounds.
From Catalogue Require Import Library.
Import ListNotations.

Definition laws (_ : nat) := Once.
Definition Runs := runs_in laws plain.

(* ------------------------------------------------------------ 10.1 *)

Definition looping (_ : nat -> option nat) (q : nat) : prog := Ask (Ruled (S q) []) Ret.

Theorem loop_stops :
  (exists s, go (improve_by laws) (final_by laws) looping plain false 10 (TRun (Ask (Ruled 0 []) Ret)) empty = Some (Stops Bounded, s)) /\
  (exists s, go (improve_by laws) (final_by laws) looping plain false 200 (TRun (Ask (Ruled 0 []) Ret)) empty = Some (Stops Bounded, s)).
Proof. split; eexists; vm_compute; reflexivity. Qed.

(* ------------------------------------------------------------ 11.2 *)

Definition block_of (shape : nat) := 500 + shape.
Definition shape_a_b := 1.

Definition admitting (_ : nat -> option nat) (shape : nat) : prog :=
  ask (NewCell Name) (fun c => tell (block_of shape) c (give c)).

Theorem one_block_per_shape :
  Runs admitting empty
    (ask (Ruled shape_a_b []) (fun first => ask (Ruled shape_a_b []) (fun second => give (if Nat.eqb first second then 1 else 0))))
    (Gives (Ok 1)) (State [(named (block_of shape_a_b), cell_name Name [key_of shape_a_b []] [0])] [0] [] [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------ 11.1 *)

(* Two threads over one frozen store, each asking a question that makes
   a cell and tells what it made. A cell is named by the path of
   questions open where it was made and its place among that rule's
   cells, so the two threads name
   the cell of one question alike, and the cells of two questions apart:
   their stores join, and the join is what one thread doing both gives. *)
Definition made_by (q : nat) := 540 + q.

Definition cell_making (_ : nat -> option nat) (q : nat) : prog :=
  ask (NewCell Name) (fun c => tell (made_by q) c (give c)).

Definition frozen := State [(named 1, 1)] [0] [] [] [] [].

Theorem threads_name_cells_alike :
  let c1 := cell_name Name [key_of 1 []] [0] in
  let c0 := cell_name Name [key_of 0 []] [0] in
  Runs cell_making frozen (Ask (Ruled 1 []) Ret) (Gives (Ok c1)) (State [(named (made_by 1), c1); (named 1, 1)] [0] [] [] [] []) /\
  Runs cell_making frozen (Ask (Ruled 0 []) Ret) (Gives (Ok c0)) (State [(named (made_by 0), c0); (named 1, 1)] [0] [] [] [] []) /\
  Runs cell_making frozen (ask (Ruled 1 []) (fun _ => Ask (Ruled 0 []) Ret)) (Gives (Ok c0))
    (State [(named (made_by 0), c0); (named (made_by 1), c1); (named 1, 1)] [0] [] [] [] []) /\
  Runs cell_making frozen (ask (Ruled 0 []) (fun _ => Ask (Ruled 1 []) Ret)) (Gives (Ok c1))
    (State [(named (made_by 1), c1); (named (made_by 0), c0); (named 1, 1)] [0] [] [] [] []) /\
  c1 <> c0.
Proof. conj_split; try runs. vm_compute. discriminate. Qed.

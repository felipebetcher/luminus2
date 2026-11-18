(* Groups 10 and 11 of the catalogue: bounds, and sharing.

   A bound is a budget that only refuses (DBounds.v): whatever the
   evaluator with a budget gives that is not running out is what the
   design gives (`budget_only_refuses`), waking included. Running out is
   a stop no rule sees, so no attempt catches it and it is never kept as
   an answer (10.2): `stopped_not_answered` (Walks.v) stops with a small
   budget and answers with a larger.

   - 10.1 `loop_stops`: a question that asks a new question forever
     stops, with every budget tried, and gives no answer.
   - 11.2 `shape_is_its_key`: two blocks that write the same shape of
     type ask one question, by its key, and get one answer: the shape is
     its key, and nothing is made. A hole would not do:
     `a_hole_is_its_blocks` says holes made under two blocks differ. A
     name made by the shape's question is the same in every block, and
     tells nothing that the question's answer does not. Something made
     once for the whole program is the conductor's: each block tells its
     own need, and the conductor, over the final list of blocks, makes it.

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
Definition Runs rule s p o t := block_runs laws plain no_cells rule p s o t.

(* ------------------------------------------------------------ 10.1 *)

Definition looping (q : nat) : prog := Ask (Ruled (S q) []) Ret.

Theorem loop_stops :
  (exists s, go (improve_by laws) (final_by laws) no_cells looping plain false 10 (TRun (Ask (Ruled 0 []) Ret)) empty = Some (Stops Bounded, s)) /\
  (exists s, go (improve_by laws) (final_by laws) no_cells looping plain false 200 (TRun (Ask (Ruled 0 []) Ret)) empty = Some (Stops Bounded, s)).
Proof. split; eexists; vm_compute; reflexivity. Qed.

(* ------------------------------------------------------------ 11.2 *)

(* A hole is its block's: holes made under two different outermost
   questions (two blocks) differ, whatever else they share. A name is
   its question's: the same in every block (`shape_is_its_key`). *)
Lemma code_injective a b : code a = code b -> a = b.
Proof. destruct a, b; simpl; congruence. Qed.

Theorem a_hole_is_its_blocks keys keys' p p' :
  outermost keys <> outermost keys' -> cell_name Hole keys p <> cell_name Hole keys' p'.
Proof.
  intros n e. apply n. unfold cell_name in e. apply (f_equal Cantor.of_nat) in e.
  rewrite !Cantor.cancel_of_to in e. inversion e. apply code_injective. auto.
Qed.

(* What 11.2 asks is identity by shape: nothing is made. The shape's
   question is one key wherever it is asked, and its answer, found again,
   is the same in every block; no fact is told. *)
Definition shape := 3.

Definition shapes (q : nat) : prog :=
  match q with
  | 3 => give 42
  | 1 | 2 => ask (Ruled shape []) give
  | _ => refuse
  end.

Theorem shape_is_its_key :
  Runs shapes empty (ask (Ruled 1 []) (fun a => ask (Ruled 2 []) (fun b => give (if Nat.eqb a b then 1 else 0))))
    (Gives (Ok 1)) empty.
Proof. runs. Qed.

(* ------------------------------------------------------------ 11.1 *)

(* Two threads over one frozen store, each asking a question that makes
   a cell and tells what it made. A cell is named by the path of
   questions open where it was made and its place among that rule's
   cells, so the two threads name
   the cell of one question alike, and the cells of two questions apart:
   their stores join, and the join is what one thread doing both gives. *)
Definition made_by (q : nat) := 40 + q.

Definition cell_making (q : nat) : prog :=
  ask (NewCell Name) (fun c => tell (made_by q) c (give c)).

Definition frozen := State [(named 1, 1)] [0] [] [] [] [] [].

Theorem threads_name_cells_alike :
  let c1 := cell_name Name [key_of 1 []; the_block] [0; 1; 0] in
  let c0 := cell_name Name [key_of 2 []; the_block] [0; 1; 0] in
  Runs cell_making frozen (Ask (Ruled 1 []) Ret) (Gives (Ok c1)) (State [(named (made_by 1), c1); (named 1, 1)] [0] [] [] [] [] []) /\
  Runs cell_making frozen (Ask (Ruled 2 []) Ret) (Gives (Ok c0)) (State [(named (made_by 2), c0); (named 1, 1)] [0] [] [] [] [] []) /\
  Runs cell_making frozen (ask (Ruled 1 []) (fun _ => Ask (Ruled 2 []) Ret)) (Gives (Ok c0))
    (State [(named (made_by 2), c0); (named (made_by 1), c1); (named 1, 1)] [0] [] [] [] [] []) /\
  Runs cell_making frozen (ask (Ruled 2 []) (fun _ => Ask (Ruled 1 []) Ret)) (Gives (Ok c1))
    (State [(named (made_by 1), c1); (named (made_by 2), c0); (named 1, 1)] [0] [] [] [] [] []) /\
  c1 <> c0.
Proof. conj_split; try runs. vm_compute. discriminate. Qed.

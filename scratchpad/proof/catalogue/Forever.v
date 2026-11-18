(* The rule where a refused question and a refused frame waited on every
   check they kept, a check on a hole made inside them included, built as
   a variant of the design: Design.v and DBounds.v with that rule
   replaced (check.sh makes it). It is the counterexample for the rule
   the design keeps.

   - `refusal_waited_for_ever`: the program of
     `refusal_settles_over_its_holes` (TakingBack.v), a rule that makes a
     hole, keeps a check on it and refuses. As a question and as a frame,
     the block is undecided, waiting on a hole nothing that goes on holds,
     so nothing can fill. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design Library.
Import ListNotations.

Definition laws (_ : nat) := Once.

Definition on_hole (q : nat) : prog :=
  if Nat.leb 10 q then final_cell (q - 10) (fun _ => give 0)
  else if Nat.eqb q 1 then ask (NewCell Hole) (fun h => Check (10 + h) [] 0 refuse)
  else refuse.
Definition hole_in_a_question : prog := ask (Ruled 1 []) give.
Definition hole_in_the_frame : prog := ask (NewCell Hole) (fun h => Check (10 + h) [] 0 refuse).

Definition Settled rule work v :=
  settled_verdict (improve_by laws) (final_by laws) no_cells (in_block work rule) plain empty block v.
Ltac settles := split; [reflexivity | do 2 eexists; split; [run_now | vm_compute; reflexivity]].

Theorem refusal_waited_for_ever :
  Settled on_hole hole_in_a_question (Undecided [made (cell_name Hole [1; the_block] [0; 1; 0])]) /\
  Settled on_hole hole_in_the_frame (Undecided [made (cell_name Hole [the_block] [1; 0])]).
Proof. split; settles. Qed.

Print Assumptions refusal_waited_for_ever.

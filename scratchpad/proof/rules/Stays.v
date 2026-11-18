(* A group that has a step keeps it under a step outside it.

   - `settled_stays`: a step of a task not inside a group that has a
     step, or of a group neither inside it nor around it, leaves it its
     step; or that step took away a group around it (a conflict failed an
     attempt around it). With `independence` and Drops.v it gives the
     cases of `local_confluence` (Confluence.v). *)
From Stdlib Require Import List Arith Permutation.
From Proof Require Import Design Machine Invariants Independence.
Import ListNotations.

Section Stays.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
Hypothesis laws : join_laws improve.
Hypothesis kept : final_is_kept improve final.

Local Abbreviation step_task := (step_task improve final cells_of rule declare).
Local Abbreviation group_step := (group_step improve final cells_of rule declare).
Local Abbreviation enabled := (enabled improve final cells_of rule declare).
Local Abbreviation settled := (settled improve final cells_of rule declare).
Local Abbreviation held := (held improve).
Local Abbreviation reached := (reached improve final cells_of rule declare).
Local Abbreviation reaches := (reaches improve final cells_of rule declare).
Local Abbreviation consistent := (consistent improve).

Local Abbreviation alike := Independence.alike.

(* A group that has a step keeps it under a step of a task not inside
   it, or of a group neither inside it nor around it; or that step took
   away a group around it (a conflict failed an attempt around it), and
   with it the group, or, where that was a trial, the group as it was in
   the trial. It is about a group with a step, not any settled one: a
   round whose rule has not answered counts as settled, has no step, and
   is seen through to its frame, whose tasks may wake it. *)
Theorem settled_stays m g m1 :
  reached m -> group_step m g <> None ->
  ((exists i t, nth_error (tasks m) i = Some t /\ within m (group_of t) g = false /\ step_task m i t = Some m1) \/
   (exists h, within m h g = false /\ within m g h = false /\ group_step m h = Some m1)) ->
  (exists a, within m g a = true /\ find_group m1 a = None) \/ group_step m1 g <> None.
Admitted.

End Stays.

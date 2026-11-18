(* A failure takes with it what lies inside what it drops.

   - `drop_absorbs`: dropping an attempt after a step whose work lies
     inside it is dropping it alone.
   - `drops_nest`: dropping an attempt and then one around it is dropping
     the outer one. *)
From Stdlib Require Import List Arith Permutation.
From Proof Require Import Design Machine Invariants Independence.
Import ListNotations.

Section Drops.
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

(* A step whose work lies inside attempt [a]: a task within it, or a
   group step of a group strictly within it. A step of [a] itself may
   take [a] away, and then no drop of it follows. *)
Definition inside_step (m : machine) (a : list nat) (m2 : machine) :=
  (exists j u, nth_error (tasks m) j = Some u /\ within m (group_of u) a = true /\ step_task m j u = Some m2) \/
  (exists h, strictly m h a = true /\ group_step m h = Some m2).

(* A failure that drops an attempt takes with it any step whose work
   lies inside that attempt: dropping it after that step is dropping it
   alone. *)
Theorem drop_absorbs m a w m2 :
  reached m -> find_group m a <> None -> a <> [] -> attempt_of m a = a -> inside_step m a m2 ->
  find_group m2 a <> None ->
  alike (drop m2 a w) (drop m a w).
Admitted.

(* Two drops, of an attempt and of one around it, come to the outer
   drop. Root is never dropped: dropping a block's group gives the block
   its verdict, which no drop of Root would. *)
Theorem drops_nest m a b w1 w2 :
  reached m -> find_group m a <> None -> within m a b = true -> b <> [] ->
  alike (drop (drop m a w1) b w2) (drop m b w2).
Admitted.

End Drops.

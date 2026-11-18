(* Steps respect what is alike.

   - `alike_equiv`: `alike` is an equivalence.
   - `alike_step`: two alike machines a conductor reaches step alike:
     a step of one is a step of the other to an alike machine. A task is
     found at its own position in each, and its step reads only what each
     group sees and what the lists hold, in any order. *)
From Stdlib Require Import List Arith Permutation.
From Proof Require Import Design Machine Invariants Independence.
Import ListNotations.

Section Alike.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
Hypothesis laws : join_laws improve.
Hypothesis kept : final_is_kept improve final.

Local Abbreviation enabled := (enabled improve final cells_of rule declare).
Local Abbreviation reached := (reached improve final cells_of rule declare).
Local Abbreviation alike := (alike improve).

Theorem alike_equiv :
  (forall m, alike m m) /\ (forall m m', alike m m' -> alike m' m) /\
  (forall m m' m'', alike m m' -> alike m' m'' -> alike m m'').
Admitted.

Theorem alike_step m m' m1 :
  reached m -> reached m' -> alike m m' -> In m1 (enabled m) ->
  exists m1', In m1' (enabled m') /\ alike m1 m1'.
Admitted.

End Alike.

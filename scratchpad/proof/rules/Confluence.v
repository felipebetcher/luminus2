(* Two steps meet again, and two runs that end, end alike.

   - `local_confluence`: two enabled steps from a reached machine meet
     within at most one step each, up to `alike`: two steps that do not
     fail by `independence` and `settled_stays` (Stays.v); a failure and a
     step inside what it drops by `drop_absorbs`, two failures by
     `drops_nest` (Drops.v).
   - `ends_alike`: two runs from a reached machine that end, end alike:
     Tiling.v's lemma, over `alike` (Alike.v). *)
From Stdlib Require Import List Arith Permutation.
From Proof Require Import Design Machine Invariants Independence.
Import ListNotations.

Section Confluence.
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

(* One step, or none. *)
Definition at_most_one (m m' : machine) := m' = m \/ In m' (enabled m).

Theorem local_confluence m m1 m2 :
  reached m -> In m1 (enabled m) -> In m2 (enabled m) ->
  exists m3 m4, at_most_one m1 m3 /\ at_most_one m2 m4 /\ alike m3 m4.
Admitted.

Theorem ends_alike m m1 m2 :
  reached m -> reaches m m1 -> reaches m m2 -> enabled m1 = [] -> enabled m2 = [] -> alike m1 m2.
Admitted.

End Confluence.

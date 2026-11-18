(* The rule that took an attempt back where a check kept before it
   refused as it ended, built as a variant of the design: Design.v and
   DBounds.v with that one rule replaced (check.sh makes it). It is the
   counterexample for the rule the design keeps.

   - `undone_follows_the_order`: the program of 6.4 (Waking.v), two
     blocks, one telling ?a := Nat and one refusing unless ?a is Bool.
     Checked reader first, the reader refuses as the teller's try ends;
     the teller's try is taken back, and the run stops in conflict on the
     teller's check. Checked teller first, it stops on the reader's.
     Two verdicts for one program and one store, by the order the blocks
     ran in. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design Library.
Import ListNotations.

Definition laws (_ : nat) := Once.

Definition unknown_a := 0.
Definition nat_type := 7.
Definition bool_type := 8.
Definition place_1 := 41.

Definition reader := 1.
Definition two_blocks (q : nat) : prog :=
  if Nat.eqb q reader then
    Attempt (final_of unknown_a (fun v => if Nat.eqb v bool_type then give 0 else Ret (Refused place_1))) Ret
  else refuse.
Definition teller : prog := tell unknown_a nat_type (give 0).

Definition reader_first : prog := Check reader [] 0 (Check block [] 0 (give 0)).
Definition teller_first : prog := Check block [] 0 (Check reader [] 0 (give 0)).

Theorem undone_follows_the_order :
  (exists t, runs_in laws plain no_cells (in_block teller two_blocks) empty reader_first (Stops (Conflict block 0 [1])) t) /\
  (exists t, runs_in laws plain no_cells (in_block teller two_blocks) empty teller_first (Stops (Conflict reader 0 [1])) t).
Proof. split; eexists; runs. Qed.

Print Assumptions undone_follows_the_order.

(* The rule that took an attempt back where a check kept before it
   refused as it ended, built as a variant of the design: Design.v and
   DBounds.v with that one rule replaced (check.sh makes it). It is the
   counterexample for the rule the design keeps.

   - `undone_follows_the_order`: the check kept before the attempt
     refuses as it ends, the attempt is taken back, and the search goes
     on to answer 141; the same check made after the attempt refuses
     there, and the run stops in conflict. Two verdicts for one program
     and one store, by the order the work ran in. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design Library.
Import ListNotations.

Definition laws (_ : nat) := Once.
Definition Runs := runs_in laws plain.

Definition unknown_a := 600.
Definition nat_type := 7.
Definition bool_type := 8.
Definition place_1 := 41.
Definition outside := 1.

Definition outside_rule (_ : nat -> option nat) (q : nat) : prog :=
  if Nat.eqb q outside then final_of unknown_a (fun v => if Nat.eqb v bool_type then give 0 else Ret (Refused place_1))
  else refuse.

Definition candidate : prog :=
  Attempt (Tell (Named unknown_a) nat_type (give 0)) (fun r => match r with Ok _ => give 1 | Refused d => give (100 + d) end).

Definition kept_before : prog := Check outside [] 0 candidate.

Definition candidate_then_check : prog :=
  Attempt (Tell (Named unknown_a) nat_type (give 0)) (fun r => match r with
    | Ok _ => Check outside [] 0 (give 1)
    | Refused d => give (100 + d) end).

Theorem undone_follows_the_order :
  Runs outside_rule empty kept_before (Gives (Ok (100 + place_1))) (State [] [0] [] [] [] [Pending outside 0 (named unknown_a) [] [] [] [] [0]]) /\
  Runs outside_rule empty candidate_then_check (Stops (Conflict place_1)) (State [(named unknown_a, nat_type)] [0] [] [] [] []).
Proof. split; runs. Qed.

Print Assumptions undone_follows_the_order.

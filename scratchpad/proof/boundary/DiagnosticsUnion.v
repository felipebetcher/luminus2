(* The variant of the design where one waking keeps every refusal it
   meets: `worse` joins the data by union (bits), not by the least. It is
   Design.v with that one substitution (check.sh makes it), and the join
   is free of order as the least was. Built apart, against the variant.

   - `waking_keeps_every_refusal`: the case of `waking_keeps_one_refusal`
     (Diagnostics.v): both places reach the tell. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design Library.
Import ListNotations.

Definition laws (_ : nat) := Once.
Definition Runs := runs_in laws plain.

Definition place := 20.
Definition unknown_a := 600.

Definition two_comparisons (_ : nat -> option nat) (q : nat) : prog :=
  match q with
  | 1 | 2 => final_of unknown_a (fun v => if Nat.eqb v 1 then give 0 else in_force place (fun p => Ret (Refused (2 ^ pred p))))
  | _ => refuse
  end.

Definition kept_at_two_places : prog :=
  Put (Context place (Some 3)) (Check 1 0 Ret) (fun _ =>
  Put (Context place (Some 5)) (Check 2 0 Ret) (fun _ =>
  Tell unknown_a 2 Ret)).

Theorem waking_keeps_every_refusal :
  Runs two_comparisons empty kept_at_two_places (Gives (Refused (2 ^ 3 + 2 ^ 5))) (State [(unknown_a, 2)] 0 [] [] [] []).
Proof. runs. Qed.

Print Assumptions waking_keeps_every_refusal.

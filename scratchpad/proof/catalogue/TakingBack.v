(* Group 4 of the catalogue: taking back.

   An attempt that fails gives back the state before it, but for the
   cells it made (`undo_restores`, Model.v): every part of the state
   comes back, because there is no state outside the five parts. What a
   failure lets out is its result alone.

   - 4.1 `attempt_over_everything`: inside an attempt a fact is told, an
     unknown solved, a comparison that waited on it woken and passed, a
     use logged and a cell made; the attempt fails. Afterwards the store
     is as before but for the count of cells, and the comparison waits
     again.
   - 4.2 `what_a_failure_leaves`: what a failed attempt read stays read
     for the answer around it (the answer differs where the fact it read
     differs); a cell made inside is never given again (`made_once` in
     Remembering.v); a diagnostic reported inside keeps the attempt,
     being an answer that carries it. The steps spent stay spent: a
     failed body's steps are counted (`counted_attempt` in Cost.v), and
     running out passes through every attempt (`budget_only_refuses`,
     `caught_bound_changes_an_answer` in Bounds.v).
   - 4.4 `trial`: a trial that filled the cell of a definition's opening
     and failed takes the cell back; asked again, the same answer is
     found. Taking back more than the answers kept is safe; it costs
     the opening done again.
   - 4.5 `backtracking`: two holes and two hypotheses; the second hole
     needs the first solved to the second hypothesis; the first choice is
     given up and the next taken.
   - 4.6 `tentative_fact`: a+1<=b is kept; b+1<=a is told in an attempt,
     refused by the check of contradiction, and nothing of it stays; the
     site is blamed and the rule goes the other way.

   4.3 (a probe that keeps a summary) is in Refusals.v. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Model.
From Catalogue Require Import Library Improving.
Import ListNotations.

(* ------------------------------------------------------------- 4.1 *)

Definition fact_a := 800.
Definition unknown_u := 801.
Definition used_x := 802.
Definition comparison := 1.
Definition nat_type := 7.

(* The comparison Equal(?u, Nat), a check. *)
Definition comparing (q : nat) : prog :=
  if Nat.eqb q comparison then
    check comparison (fact unknown_u (fun v => if Nat.eqb v (told_once nat_type) then give 0 else refuse)
                        (Ret (Waits unknown_u)))
  else refuse.

Definition parked := State [(waiters unknown_u, union (2 ^ comparison))] 0 [] [] [].

Definition everything_then_fail : prog :=
  Attempt
    (tell fact_a (told_once 1)
      (solve unknown_u (told_once nat_type)
        (tell used_x (union 1) (ask NewCell (fun _ => refuse)))))
    (fun _ => Ask (Ruled comparison) Ret).

Theorem attempt_over_everything :
  run by_law comparing empty (Ask (Ruled comparison) Ret) (Ok 0) parked /\
  run by_law comparing parked everything_then_fail (Ok 0)
    (State [(waiters unknown_u, union (2 ^ comparison))] 1 [] [] []).
Proof. repeat split; runs. Qed.

(* ------------------------------------------------------------- 4.2 *)

Definition unknown_k := 810.
Definition diagnostic := 811.
Definition reads_in_attempt := 2.

(* An attempt reads ?k, and fails where it is not told. *)
Definition leaving (q : nat) : prog :=
  if Nat.eqb q reads_in_attempt then
    Attempt (fact unknown_k (fun _ => give 1) refuse) (fun r => if ok r then Ret r else give 0)
  else refuse.

Theorem what_a_failure_leaves :
  run by_law leaving empty (Ask (Ruled reads_in_attempt) Ret) (Ok 0) empty /\
  run by_law leaving (State [(unknown_k, 0)] 0 [] [] []) (Ask (Ruled reads_in_attempt) Ret) (Ok 1)
    (State [(unknown_k, 0)] 0 [] [] []) /\
  run by_law leaving empty (Attempt (tell diagnostic (union 1) (give 9)) Ret) (Ok 9)
    (State [(diagnostic, union 1)] 0 [] [] []).
Proof. repeat split; runs. Qed.

(* ------------------------------------------------------------- 4.4 *)

Theorem trial :
  run by_law Improving.comparing empty
    (Attempt (ask (Ruled (compare name_d (number 3))) (fun _ => refuse))
       (fun _ => Ask (Ruled (compare name_d (number 3))) Ret))
    (Ok 1) (State [(opened_d, most 2); (opened_d, most 1)] 0 [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 4.5 *)

Definition hole_1 := 820.
Definition hole_2 := 821.
Definition h1 := 1.
Definition h2 := 2.

(* The second hole takes a hypothesis that fits the first's choice: only
   h2 does, and only where the first is h2. *)
Definition second_hole : prog :=
  fact hole_1 (fun c => if Nat.eqb c (told_once h2) then tell hole_2 (told_once h2) (give 0) else refuse) refuse.

Definition both_holes : prog :=
  first_of [h1; h2] (fun c => tell hole_1 (told_once c) second_hole).

Theorem backtracking :
  run by_law (fun _ => refuse) empty both_holes (Ok 0)
    (State [(hole_2, told_once h2); (hole_1, told_once h2)] 0 [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 4.6 *)

Definition a_below_b := 830.
Definition b_below_a := 831.
Definition blamed := 832.
Definition contradiction := 3.

Definition contradicting (q : nat) : prog :=
  if Nat.eqb q contradiction then
    fact a_below_b (fun _ => fact b_below_a (fun _ => refuse) (give 0)) (give 0)
  else refuse.

(* "Not one" is 0, "one" is 1. *)
Definition tentative : prog :=
  tell a_below_b (most 1)
    (Attempt (tell b_below_a (most 1) (ask (Ruled contradiction) (fun _ => give 1)))
       (fun r => if ok r then Ret r else tell blamed (told_once 5) (give 0))).

Theorem tentative_fact :
  run by_law contradicting empty tentative (Ok 0)
    (State [(blamed, told_once 5); (a_below_b, most 1)] 0 [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 4.3 *)

(* In the model as it is, what a failed attempt lets out is its result,
   and only `Waits` carries a number. A probe can carry its summary there,
   but a check takes it for a wait, and keeps itself on a fact that is no
   fact and is never told. The variant that says 4.3 is in Refusals.v. *)
Definition summary := 77.
Definition probe_check := 5.

Definition probe_as_wait : prog := tell unknown_u (told_once 1) (Ret (Waits summary)).

Theorem summary_rides_on_waits :
  run by_law (fun _ => refuse) empty
    (Attempt probe_as_wait (fun r => match r with Waits h => give h | _ => refuse end)) (Ok summary) empty /\
  run by_law (fun q => if Nat.eqb q probe_check then check probe_check probe_as_wait else refuse) empty
    (Ask (Ruled probe_check) Ret) (Ok 0) (State [(waiters summary, union (2 ^ probe_check))] 0 [] [] []).
Proof. split; runs. Qed.

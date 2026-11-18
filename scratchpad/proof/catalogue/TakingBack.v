(* Group 4 of the catalogue: taking back.

   An attempt whose body is refused gives back the state before it, but
   for the cells it made, the checks kept included (`undo_restores`,
   DCore.v). What leaves is the refusal and what it carries.

   - 4.1 `attempt_over_everything`: inside an attempt a fact is told, an
     unknown solved, a comparison kept on it woken and passed, a use
     logged and a cell made; the attempt is refused. Afterwards the store
     is as before but for the count of cells, and the comparison is kept
     again.
   - 4.2 `what_a_failure_leaves`: an attempt that waits on ?k does not
     fail: the wait passes through it, and the question around it waits
     on ?k; a diagnostic reported inside keeps the attempt, being an
     answer that carries it. A cell made inside and made again is the
     cell of the same name, made by the same question (`made_once`); a bound passes through every attempt (DBounds.v).
   - 4.3 `probe`: each constructor is tried and taken back, the head it
     gives carried out on the refusal; ?u is solved to the one that gives
     head h, and nothing of the trials remains.
   - 4.4 `trial`: a trial that filled the cell of a definition's opening
     is refused; the cell is taken back, and asked again the same answer
     is found.
   - 4.5 `backtracking`: two holes and two hypotheses; the second hole
     needs the first solved to the second hypothesis; the first choice is
     given up and the next taken.
   - 4.6 `tentative_fact`: what is known of b - a is one fact, an
     interval, joined by intersection: a+1<=b is kept; b+1<=a empties it,
     the tell conflicts, the attempt is taken back; the site is blamed and
     the rule goes the other way. The way it takes rests on what is told
     so far, not on what is final: this is a search, whose way is its
     answer, which a kernel follows and checks.
   - `hole_tried_in_either_order`: a block's hole tried by alternatives,
     a comparison telling it a value: the alternative it conflicts with
     is taken back, whichever runs first, and the block is admitted with
     the same value.
   - 14.2 `oracle_try`: a mutant walked from a state and given back, its
     verdict carried out on the refusal. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design.
From Catalogue Require Import Library Improving.
Import ListNotations.

Definition laws (_ : nat) := Once.
Definition Runs := runs_in laws plain.
Definition no_rule (_ : nat -> option nat) (_ : nat) := refuse.

(* ------------------------------------------------------------- 4.1 *)

Definition fact_a := 800.
Definition unknown_u := 801.
Definition used_x := 802.
Definition comparison := 1.
Definition nat_type := 7.

Definition comparing (_ : nat -> option nat) (q : nat) : prog :=
  if Nat.eqb q comparison then final_of unknown_u give else refuse.

Definition everything_then_fail : prog :=
  Check comparison [] nat_type (
    Attempt (tell fact_a 1 (tell unknown_u nat_type (tell used_x 1 (ask (NewCell Hole) (fun _ => refuse)))))
      (fun _ => give 0)).

Theorem attempt_over_everything :
  Runs comparing empty everything_then_fail (Gives (Ok 0))
    (State [] [0] [] [] [] [Pending comparison nat_type (named unknown_u) [] [] [] [] [0]]).
Proof. runs. Qed.

(* ------------------------------------------------------------- 4.2 *)

Definition unknown_k := 810.
Definition diagnostic := 811.
Definition reads_in_attempt := 2.

Definition leaving (_ : nat -> option nat) (q : nat) : prog :=
  if Nat.eqb q reads_in_attempt then
    Attempt (final_of unknown_k (fun _ => give 1)) (fun r => match r with Ok v => give v | Refused _ => give 0 end)
  else refuse.

Theorem what_a_failure_leaves :
  Runs leaving empty (Ask (Ruled reads_in_attempt []) Ret) (Stops (Waits (named unknown_k))) empty /\
  Runs leaving (State [(named unknown_k, 0)] [0] [] [] [] []) (Ask (Ruled reads_in_attempt []) Ret) (Gives (Ok 1))
    (State [(named unknown_k, 0)] [0] [] [] [] []) /\
  Runs leaving empty (Attempt (tell diagnostic 1 (give 9)) Ret) (Gives (Ok 9)) (State [(named diagnostic, 1)] [0] [] [] [] []).
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------- 4.3 *)

Definition head_after := 3.
Definition head_h := 1.

(* The head ?u has once solved: constructor 1 gives h, 2 and 3 others. *)
Definition heads (_ : nat -> option nat) (q : nat) : prog :=
  if Nat.eqb q head_after then final_of unknown_u give else refuse.

Definition trial_of (c : nat) : prog :=
  tell unknown_u c (ask (Ruled head_after []) (fun h => Ret (Refused (S h)))).

Fixpoint probing (cs found : list nat) : prog :=
  match cs with
  | [] => match found with [c] => tell unknown_u c (give c) | _ => refuse end
  | c :: rest =>
      Attempt (trial_of c) (fun r => match r with
        | Refused (S h) => probing rest (if Nat.eqb h head_h then c :: found else found)
        | _ => probing rest found
        end)
  end.

Theorem probe :
  Runs heads empty (probing [1; 2; 3] []) (Gives (Ok 1)) (State [(named unknown_u, 1)] [0] [] [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 4.4 *)

Theorem trial :
  Improving.Runs Improving.comparing empty
    (Attempt (ask (Ruled (compare name_d (number 3)) []) (fun _ => refuse))
       (fun _ => Ask (Ruled (compare name_d (number 3)) []) Ret))
    (Gives (Ok 1)) (State [(named opened_d, rising 2); (named opened_d, rising 1)] [0] [] [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 4.5 *)

Definition hole_1 := 820.
Definition hole_2 := 821.
Definition h1 := 1.
Definition h2 := 2.

Definition second_hole : prog :=
  final_of hole_1 (fun c => if Nat.eqb c h2 then tell hole_2 h2 (give 0) else refuse).

Definition both_holes : prog := first_of [h1; h2] (fun c => tell hole_1 c second_hole).

Theorem backtracking :
  Runs no_rule empty both_holes (Gives (Ok 0)) (State [(named hole_2, h2); (named hole_1, h2)] [0] [] [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 4.6 *)

(* b - a lies in [lo - 50, hi - 50], held as 100 * lo + hi; telling
   intersects, and an empty interval refuses. *)
Definition b_minus_a := 830.
Definition blamed := 832.
Definition interval (lo hi : nat) := 100 * lo + hi.
Definition join_interval (x y : nat) :=
  let lo := Nat.max (x / 100) (y / 100) in let hi := Nat.min (x mod 100) (y mod 100) in
  if Nat.leb lo hi then Some (interval lo hi) else None.
Definition improve_46 (f : nat) := if Nat.eqb f b_minus_a then join_interval else join_once.

(* "Not one" is 0, "one" is 1. *)
Definition tentative : prog :=
  tell b_minus_a (interval 51 99)
    (Attempt (tell b_minus_a (interval 0 49) (give 1))
       (fun r => match r with Ok v => give v | Refused _ => tell blamed 5 (give 0) end)).

Theorem tentative_fact :
  run improve_46 (fun f v => true) no_rule plain empty tentative (Gives (Ok 0))
    (State [(named blamed, 5); (named b_minus_a, interval 51 99)] [0] [] [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------ 14.2 *)

(* The oracle: a mutant is walked from the state where the original was
   first reached; the state is given back whole, and the mutant's verdict
   is carried out on the refusal. *)
Definition reached := State [(named 860, 1)] [0] [] [] [] [].

Definition mutant : prog := tell 861 2 (final_of 860 (fun v => Ret (Refused (S v)))).

Theorem oracle_try :
  Runs no_rule reached
    (Attempt mutant (fun r => match r with Refused (S verdict) => give verdict | _ => refuse end))
    (Gives (Ok 1)) reached.
Proof. runs. Qed.

(* ------------------------------------------------- a hole tried by turns *)

(* A block's hole ?m. Alternative 1 tells ?m := 3, alternative 2 tells
   ?m := 4; a comparison tells ?m := 4. Where the comparison runs after
   the choice, alternative 1 meets a conflict on the block's own cell,
   which its attempt catches, and is taken back; alternative 2 stands.
   Where the comparison runs first, alternative 1's own tell conflicts.
   Either way the block is admitted with ?m = 4. *)
Definition block := 1.
Definition comparison_of (m : nat) := 100 + m.

Definition holes (_ : nat -> option nat) (q : nat) : prog :=
  if Nat.leb 100 q then tell_cell (q - 100) 4 (give 0)
  else if Nat.eqb q block then
    ask (NewCell Hole) (fun m => first_of [3; 4] (fun v => tell_cell m v (Check (comparison_of m) [] 0 (give v))))
  else if Nat.eqb q 0 then
    ask (NewCell Hole) (fun m => Check (comparison_of m) [] 0 (first_of [3; 4] (fun v => tell_cell m v (give v))))
  else refuse.

Theorem hole_tried_in_either_order :
  let m := cell_name Hole [key_of block []] [0; 0] in
  let m' := cell_name Hole [key_of 0 []] [0; 0] in
  Runs holes empty (Ask (Ruled block []) Ret) (Gives (Ok 4)) (State [(made m, 4)] [0] [] [] [] []) /\
  Runs holes empty (Ask (Ruled 0 []) Ret) (Gives (Ok 4)) (State [(made m', 4)] [0] [] [] [] []).
Proof. intros m m'. split; runs. Qed.

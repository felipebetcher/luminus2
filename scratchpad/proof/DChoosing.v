(* What the design's two new parts and its two new relations are for,
   each shown by a program whose answer needs it.

   - `mark_is_read`: two states that differ only in `mark` (where the
     innermost frame began) are told apart: a tell of a fact the block
     owns stands in the block's own frame and is a conflict in a frame
     inside it.
   - `a_default_needs_its_stage`: a default, written as a check of a
     question of a later stage whose rule tries to tell the hole a value.
     With its stage, the frame chooses it where its propagation is done:
     where nothing else tells the hole the default fills it, and where
     propagation tells it, that value stands and the default's trial is
     taken back. Here `labels` runs the default, and `tried` runs its
     attempt as a trial of the frame, which may fill the frame's hole.
     Declared at stage 0, the same default runs where it is written, as
     propagation: its attempt is a frame of its own, which may not tell a
     hole made outside it (C1), so the hole stays open and the block
     waits on it.
   - `a_default_told_where_written_conflicts`: written instead as a plain
     tell at stage 0, the default fills the hole before the propagation
     that comes after it in the text, which then conflicts. So a default
     cannot be written without a stage, in either form. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore DBounds.
Import ListNotations.

Definition same (_ a b : nat) : option nat := if Nat.eqb a b then Some a else None.
Definition all_final (_ _ : nat) : bool := true.
Definition no_cells (_ : nat) : list nat := [].

Definition plain (q : nat) : declared := Declared One (same q) (fun _ => true) None 0.

(* Run a program by the budgeted evaluator, with budget to spare. *)
Ltac by_evaluation p :=
  apply (budget_only_refuses _ _ _ _ _ false eq_refl 200 (TRun p)); [vm_compute; reflexivity | discriminate].

(* ------------------------------------------------------------ mark *)

(* Inside block 0's rule, in the frame its rule opened at its first step,
   and in a frame inside that one. *)
Definition in_block (m : list nat) : state := State [] [0; 0] [] [] [(0, None)] [] m.

Theorem mark_is_read :
  run same all_final no_cells (fun _ => Ret (Ok 0)) plain (in_block [1; 0])
    (Tell (Owned 0 0) 1 (Ret (Ok 0))) (Gives (Ok 0))
    (State [(fact_code (Owned 0 0), 1)] [0; 0] [] [] [(0, None)] [] [1; 0]) /\
  run same all_final no_cells (fun _ => Ret (Ok 0)) plain (in_block [1; 1; 0])
    (Tell (Owned 0 0) 1 (Ret (Ok 0))) (Stops (Conflict (fact_code (Owned 0 0)) 1 [0; 0])) (in_block [1; 1; 0]).
Proof. split; by_evaluation (Tell (Owned 0 0) 1 (Ret (Ok 0))). Qed.

(* --------------------------------------------------------- choosing *)

(* Question 0 is the block. Its rule opens a frame, makes a hole h, keeps
   the default of h (question 100 + h), keeps a reader of h (question
   200 + h, which waits until h is told), and, in one program, tells h
   the value 5 itself. The default's rule is given as a trial or as a
   plain tell. *)
Definition block (tells_itself : bool) : prog :=
  Attempt (Ask (NewCell Hole) (fun r => match r with
    | Ok h => Check (100 + h) [] 0 (Check (200 + h) [] 0
                (if tells_itself then Tell (Made h) 5 (Ret (Ok h)) else Ret (Ok h)))
    | Refused d => Ret (Refused d) end)) Ret.

Definition rules (as_trial tells_itself : bool) (q : nat) : prog :=
  if Nat.eqb q 0 then block tells_itself
  else if Nat.ltb q 200 then
    (if as_trial then Attempt (Tell (Made (q - 100)) 3 (Ret (Ok 0))) (fun _ => Ret (Ok 0))
     else Tell (Made (q - 100)) 3 (Ret (Ok 0)))
  else Ask (Final (Made (q - 200))) (fun _ => Ret (Ok 0)).

(* The default declared at stage `st`; every other question at 0. *)
Definition staged_at (st q : nat) : declared :=
  Declared One (same q) (fun _ => true) None (if andb (Nat.leb 100 q) (Nat.ltb q 200) then st else 0).

(* The hole the block makes, and the fact of its filling. *)
Definition the_hole := cell_name Hole [key_of 0 []] [1; 0].
Definition filling := fact_code (Made the_hole).

Definition asked_block := Ask (Ruled 0 []) Ret.

Theorem a_default_needs_its_stage :
  run same all_final no_cells (rules true false) (staged_at 1) at_start asked_block
    (Gives (Ok the_hole)) (State [(filling, 3)] [1] [] [] [] [] []) /\
  run same all_final no_cells (rules true true) (staged_at 1) at_start asked_block
    (Gives (Ok the_hole)) (State [(filling, 5)] [1] [] [] [] [] []) /\
  run same all_final no_cells (rules true false) (staged_at 0) at_start asked_block
    (Stops (Waits filling)) (State [] [1] [] [] [] [] []).
Proof. repeat split; by_evaluation asked_block. Qed.

Theorem a_default_told_where_written_conflicts :
  run same all_final no_cells (rules false true) (staged_at 0) at_start asked_block
    (Gives (Refused conflicted)) (State [] [1] [] [] [] [] []).
Proof. by_evaluation asked_block. Qed.

(* Two defaults of one hole: question 100 + h tells 3, question 300 + h
   tells 4; the first is written first. *)
Definition two_defaults : prog :=
  Attempt (Ask (NewCell Hole) (fun r => match r with
    | Ok h => Check (100 + h) [] 0 (Check (300 + h) [] 0 (Ret (Ok h)))
    | Refused d => Ret (Refused d) end)) Ret.

Definition two_rules (q : nat) : prog :=
  if Nat.eqb q 0 then two_defaults
  else if Nat.ltb q 300 then Attempt (Tell (Made (q - 100)) 3 (Ret (Ok 0))) (fun _ => Ret (Ok 0))
  else Attempt (Tell (Made (q - 300)) 4 (Ret (Ok 0))) (fun _ => Ret (Ok 0)).

Definition two_stages (first second q : nat) : declared :=
  Declared One (same q) (fun _ => true) None
    (if Nat.eqb q 0 then 0 else if Nat.ltb q 300 then first else second).

Theorem the_stage_orders_what_the_text_does_not :
  run same all_final no_cells two_rules (two_stages 2 1) at_start asked_block
    (Gives (Ok the_hole)) (State [(filling, 4)] [1] [] [] [] [] []) /\
  run same all_final no_cells two_rules (two_stages 1 1) at_start asked_block
    (Gives (Ok the_hole)) (State [(filling, 3)] [1] [] [] [] [] []).
Proof. split; by_evaluation asked_block. Qed.

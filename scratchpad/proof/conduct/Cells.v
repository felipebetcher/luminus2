(* Cells named by what made them, over the design (aae3a179): a hole is
   named by the keys of the questions open and its place inside them; a
   kept check runs again at the place it was kept.

   - `woken_cells_are_named_by_their_maker`: two checks wait on one fact;
     each, woken, makes a hole and tells it its own value. Kept in one
     order or the other, each hole has the same name and holds the same
     value: the order the checks were told in changes nothing.
   - `top_level_cells_alias`: where no question is open a hole has no
     place inside a question, so two holes made there have one name, and
     telling them two values conflicts. A conductor makes no cell where no
     question is open: each block runs inside its own question.
   That a naming the same in every schedule must name a cell by what made
   it is `identity_is_what_made_it` (Threads.v). *)
From Stdlib Require Import List Arith.
From Proof Require Import Design Verdict.
Import ListNotations.

(* Makes a hole and tells it v. *)
Definition maker (v : nat) : prog :=
  Ask (NewCell Hole) (fun r => match r with Ok c => Tell (Made c) v (Ret (Ok 0)) | e => Ret e end).

(* Question q waits for fact 9, then makes a hole and tells it q. *)
Definition makes : (nat -> option nat) -> nat -> prog := fun _ q => Ask (Final (Named 9)) (fun _ => maker q).

(* Two checks kept on fact 9, in one order or the other; then fact 9. *)
Definition kept_1_2 := Check 1 [] 0 (Check 2 [] 0 (Tell (Named 9) 0 (Ret (Ok 0)))).
Definition kept_2_1 := Check 2 [] 0 (Check 1 [] 0 (Tell (Named 9) 0 (Ret (Ok 0)))).

(* The hole question q makes, wherever the check of q was kept. *)
Definition hole_of (q : nat) := fact_code (Made (cell_name Hole [key_of q []] [0])).

Theorem woken_cells_are_named_by_their_maker :
  exists s s',
    run once always makes plain empty kept_1_2 (Gives (Ok 0)) s /\
    run once always makes plain empty kept_2_1 (Gives (Ok 0)) s' /\
    find (facts s) (hole_of 1) = Some 1 /\ find (facts s') (hole_of 1) = Some 1 /\
    find (facts s) (hole_of 2) = Some 2 /\ find (facts s') (hole_of 2) = Some 2.
Proof.
  Ltac kept := eapply checked_kept; eapply asked_ruled_stops; [reflexivity | reflexivity |];
               apply rounds_stops; apply run_ask_stops; apply asked_here; reflexivity.
  Ltac made := apply check_holds; apply ask_ok; [reflexivity |]; apply rounds_found; [| exact I];
               eapply run_ask; [apply asked_here; reflexivity |]; simpl;
               eapply run_ask; [apply asked_here; reflexivity |]; simpl;
               eapply run_tell; [reflexivity | reflexivity | apply wake_none |]; apply run_ret.
  eexists _, _. split; [| split].
  - eapply run_check; [kept |]. eapply run_check; [kept |].
    eapply run_tell; [reflexivity | reflexivity | |].
    + eapply wake_some; [made |]. eapply wake_some; [made |]. apply wake_none.
    + apply run_ret.
  - eapply run_check; [kept |]. eapply run_check; [kept |].
    eapply run_tell; [reflexivity | reflexivity | |].
    + eapply wake_some; [made |]. eapply wake_some; [made |]. apply wake_none.
    + apply run_ret.
  - repeat split; reflexivity.
Qed.

(* Two makers, one after the other, where no question is open. *)
Definition both := Ask (NewCell Hole) (fun r => match r with Ok c => Tell (Made c) 1 (maker 2) | e => Ret e end).

Definition no_rule : (nat -> option nat) -> nat -> prog := fun _ _ => Ret (Ok 0).

Theorem top_level_cells_alias :
  exists s, run once always no_rule plain empty both (Stops (Conflict tell_refused)) s.
Proof.
  eexists. eapply run_ask; [apply asked_here; reflexivity |]. simpl.
  eapply run_tell; [reflexivity | reflexivity | apply wake_none |].
  eapply run_ask; [apply asked_here; reflexivity |]. simpl.
  apply run_tell_refused; reflexivity.
Qed.

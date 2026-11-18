(* Cells named by what made them, over the design (bb532b42): a cell is
   named by the path of questions open when it was made and its place
   among the cells the innermost rule made (`cell_name (maker s) (cells
   s)`), and a kept check runs again under the questions open when it was
   kept (`at_open`).

   - `woken_cells_are_named_by_their_maker`: two checks wait on one fact;
     each, woken, makes a cell and tells it its own value. Kept in one
     order or the other, each cell has the same name and holds the same
     value: the order the checks were told in changes nothing.
   - `cells_of_two_questions_join`: two threads over one frozen store each
     ask a question that makes a cell and tells it. The two cells have two
     names, and joining the stores refuses nothing.
   - `top_level_cells_alias`: where no question is open the path is empty
     and the name is the place alone, so two threads that each make a cell
     there make the same one, and joining their stores refuses where one
     thread does not. A conductor makes no cell where no question is open:
     each block runs inside its own question.
   That a naming the same in every schedule must name a cell by what made
   it is `identity_is_what_made_it` (Threads.v). *)
From Stdlib Require Import List Arith.
From Proof Require Import Design Verdict.
Import ListNotations.

(* Makes a cell and tells it v. *)
Definition maker (v : nat) : prog :=
  Ask NewCell (fun r => match r with Ok c => Tell c v (fun _ => Ret (Ok 0)) | e => Ret e end).

(* Question q waits for fact 9, then makes a cell and tells it q. *)
Definition makes : (nat -> option nat) -> nat -> prog := fun _ q => Ask (Final 9) (fun _ => maker q).

(* Two checks kept on fact 9, in one order or the other; then fact 9. *)
Definition kept_1_2 := Check 1 0 (fun _ => Check 2 0 (fun _ => Tell 9 0 (fun _ => Ret (Ok 0)))).
Definition kept_2_1 := Check 2 0 (fun _ => Check 1 0 (fun _ => Tell 9 0 (fun _ => Ret (Ok 0)))).

Theorem woken_cells_are_named_by_their_maker :
  exists s s',
    run once always makes plain empty kept_1_2 (Gives (Ok 0)) s /\
    run once always makes plain empty kept_2_1 (Gives (Ok 0)) s' /\
    find (facts s) (cell_name [1] 0) = Some 1 /\ find (facts s') (cell_name [1] 0) = Some 1 /\
    find (facts s) (cell_name [2] 0) = Some 2 /\ find (facts s') (cell_name [2] 0) = Some 2.
Proof.
  Ltac kept := eapply checked_kept; apply asked_ruled_stops; [reflexivity |];
               apply rounds_stops; apply run_ask_stops; apply asked_here; reflexivity.
  Ltac made := apply check_holds; apply ask_ok; [reflexivity |]; apply rounds_found; [| exact I];
               eapply run_ask; [apply asked_here; reflexivity |]; simpl;
               eapply run_ask; [apply asked_here; reflexivity |]; simpl;
               eapply run_tell; [reflexivity | apply wake_none |]; apply run_ret.
  eexists _, _. split; [| split].
  - eapply run_check; [kept |]. simpl. eapply run_check; [kept |]. simpl.
    eapply run_tell; [reflexivity | |].
    + eapply wake_some; [made |]. eapply wake_some; [made |]. apply wake_none.
    + apply run_ret.
  - eapply run_check; [kept |]. simpl. eapply run_check; [kept |]. simpl.
    eapply run_tell; [reflexivity | |].
    + eapply wake_some; [made |]. eapply wake_some; [made |]. apply wake_none.
    + apply run_ret.
  - repeat split; reflexivity.
Qed.

(* Each thread asks its own question, whose rule makes a cell and tells
   it the question's number. *)
Definition makes_now : (nat -> option nat) -> nat -> prog := fun _ q => maker q.

Theorem cells_of_two_questions_join :
  exists s1 s2 s12,
    run once always makes_now plain empty (Ask (Ruled 1) Ret) (Gives (Ok 0)) s1 /\
    run once always makes_now plain empty (Ask (Ruled 2) Ret) (Gives (Ok 0)) s2 /\
    find (facts s1) (cell_name [1] 0) = Some 1 /\ find (facts s2) (cell_name [2] 0) = Some 2 /\
    tell_fact once s1 (cell_name [2] 0) 2 = Some s12 /\
    find (facts s12) (cell_name [1] 0) = Some 1 /\ find (facts s12) (cell_name [2] 0) = Some 2.
Proof.
  Ltac asks := eapply run_ask; [apply ask_ok; [reflexivity |]; apply rounds_found; [| exact I];
                 eapply run_ask; [apply asked_here; reflexivity |]; simpl;
                 eapply run_tell; [reflexivity | apply wake_none |]; apply run_ret | apply run_ret].
  eexists _, _, _. split; [asks | split; [asks |]].
  repeat split; reflexivity.
Qed.

(* Both makers, one after the other, on one thread, where no question is
   open. *)
Definition both := Ask NewCell (fun r => match r with Ok c => Tell c 1 (fun _ => maker 2) | e => Ret e end).

Definition no_rule : (nat -> option nat) -> nat -> prog := fun _ _ => Ret (Ok 0).

Theorem top_level_cells_alias :
  exists s1 s2 s12,
    run once always no_rule plain empty (maker 1) (Gives (Ok 0)) s1 /\
    run once always no_rule plain empty (maker 2) (Gives (Ok 0)) s2 /\
    run once always no_rule plain empty both (Gives (Ok 0)) s12 /\
    find (facts s12) (cell_name [] 0) = Some 1 /\ find (facts s12) (cell_name [] 1) = Some 2 /\
    find (facts s1) (cell_name [] 0) = Some 1 /\ find (facts s2) (cell_name [] 0) = Some 2 /\
    tell_fact once s1 (cell_name [] 0) 2 = None.
Proof.
  Ltac step := first [ eapply run_ask; [apply asked_here; reflexivity |]; simpl
                     | eapply run_tell; [reflexivity | apply wake_none |]; simpl
                     | apply run_ret ].
  eexists _, _, _. split; [repeat step | split; [repeat step | split; [repeat step |]]].
  repeat split; reflexivity.
Qed.

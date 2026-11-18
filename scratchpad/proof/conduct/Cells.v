(* Numbered cells, over the design: what breaks the join of threads, and
   the guarantee that the order of waking changes nothing.

   The design's state counts the cells made, and `NewCell` answers the
   count. So the name of a cell is the order it was made in.
   - `woken_cells_depend_on_order`: two checks wait on one fact; each,
     woken, makes a cell and tells it its own value. Kept in one order,
     cell 0 holds 2; kept in the other, 1. The store at the end differs
     with the order the checks were told in, though only by a renaming of
     cells. The guarantee "the store at the end is the same in every
     order" (`every_order_ends_alike`) is proved where checks make no
     cells; over the design it holds up to a renaming of cells.
   - `numbering_on_threads_aliases`: two threads over one frozen store
     each make "the next" cell and tell it a value. Run one after the
     other on one thread, the two cells are two and nothing is refused.
     Each on its own thread, both made cell 0, and joining their stores
     refuses: the join is refused where one thread is not.
   With a cell named by its occurrence (`Threads.v`,
   `identity_is_what_made_it`), both hold literally: the two checks'
   cells are named by the checks that made them, in either order and on
   any thread. *)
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

Theorem woken_cells_depend_on_order :
  exists s s',
    run once always makes plain empty kept_1_2 (Gives (Ok 0)) s /\
    run once always makes plain empty kept_2_1 (Gives (Ok 0)) s' /\
    find (facts s) 0 = Some 2 /\ find (facts s') 0 = Some 1.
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
  - split; reflexivity.
Qed.

(* Both makers, one after the other, on one thread. *)
Definition both := Ask NewCell (fun r => match r with Ok c => Tell c 1 (fun _ => maker 2) | e => Ret e end).

Definition no_rule : (nat -> option nat) -> nat -> prog := fun _ _ => Ret (Ok 0).

Theorem numbering_on_threads_aliases :
  exists s1 s2 s12,
    run once always no_rule plain empty (maker 1) (Gives (Ok 0)) s1 /\
    run once always no_rule plain empty (maker 2) (Gives (Ok 0)) s2 /\
    run once always no_rule plain empty both (Gives (Ok 0)) s12 /\
    find (facts s12) 0 = Some 1 /\ find (facts s12) 1 = Some 2 /\
    find (facts s1) 0 = Some 1 /\ find (facts s2) 0 = Some 2 /\
    tell_fact once s1 0 2 = None.
Proof.
  Ltac step := first [ eapply run_ask; [apply asked_here; reflexivity |]; simpl
                     | eapply run_tell; [reflexivity | apply wake_none |]; simpl
                     | apply run_ret ].
  eexists _, _, _. split; [repeat step | split; [repeat step | split; [repeat step |]]].
  repeat split; reflexivity.
Qed.

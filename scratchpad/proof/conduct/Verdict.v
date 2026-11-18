(* A block's verdict, over the design: read when its question returns, it
   depends on the order of blocks; read where its checks have run, it
   does not.

   Two blocks. A tells fact 0. B checks that question 0, which reads fact
   0 and answers 7, has the answer 5: a check that fails once fact 0 is
   told.
   - `verdict_on_return_depends_on_order`: run A then B, B's check is
     refused and B receives the refusal. Run B then A, B's check waits and
     is kept, B goes on as if it held, and the refusal reaches A's tell,
     which woke it. So the block that is refused, read from what each
     block's program received, is B in one order and A in the other.
   - `attempt_end_receives_the_refusal`: the same where A is tried in an
     attempt: the design reports the refusal of a check kept before an
     attempt as that attempt ends, so A's attempt receives it. An attempt
     that settles does not change this: B's check here is not A's, it was
     kept before A's attempt began.
   - `settled_verdicts_are_order_free`: a conductor that runs each block
     as a check of a question whose rule tries the block and tells its
     verdict as a fact (`admit`) ends, in both orders, with the same
     verdict of each block: A admitted, B refused. The block that waits
     stops as a whole, is kept, and is run again as A's attempt ends;
     nothing of a block outlives its own question, and the check of a
     block never refuses: it tells the block's verdict.

   What makes the second hold:
   - the block's question does not return while a check of its own is
     kept: B asks question 0 and stops where it waits. Since 42a8a8e7 the
     design makes every attempt so: it does not end with a check of its
     own still kept (`run_attempt_unsettled`), as the prototype's
     `settled` in `engine.rs`.
   - a refusal is never delivered to another block: the conductor's check
     of a block holds whatever the block's verdict, and the verdict is a
     fact the block's own question tells. A refusal that wakes up in
     someone else's tell or attempt is reported to whoever was running. *)
From Stdlib Require Import List Arith.
From Proof Require Import Design.
Import ListNotations.

(* Facts told once; every answer final; one rule per question. *)
Definition once : nat -> nat -> nat -> option nat := fun _ a b => if Nat.eqb a b then Some a else None.
Definition always : nat -> nat -> bool := fun _ _ => true.
Definition plain : nat -> declared :=
  fun _ => Declared One (fun a b => if Nat.eqb a b then Some a else None) (fun _ => true) None.

Definition empty := State [] 0 [] [] [] [].

Lemma ask_ok rule s q v s1 :
  find (open s) q = None ->
  rounds once always rule plain s q None (Gives (Ok v)) s1 ->
  asked once always rule plain s (Ruled q) (Gives (Ok v)) (closed s s1).
Proof. intros N R. exact (asked_ruled once always rule plain s q (Ok v) s1 N R). Qed.

Lemma ask_refused rule s q d s1 :
  find (open s) q = None ->
  rounds once always rule plain s q None (Gives (Refused d)) s1 ->
  asked once always rule plain s (Ruled q) (Gives (Refused d)) (undo s (closed s s1)).
Proof. intros N R. exact (asked_ruled once always rule plain s q (Refused d) s1 N R). Qed.

Lemma check_fails rule s q a b s1 :
  asked once always rule plain s (Ruled q) (Gives (Ok b)) s1 -> Nat.eqb b a = false ->
  checked once always rule plain s q a (Gives (Refused check_failed)) s1.
Proof.
  intros A E. pose proof (checked_now once always rule plain s q a b s1 A) as C.
  simpl in C. rewrite E in C. exact C.
Qed.

Lemma check_holds rule s q a s1 :
  asked once always rule plain s (Ruled q) (Gives (Ok a)) s1 ->
  checked once always rule plain s q a (Gives (Ok 0)) s1.
Proof.
  intros A. pose proof (checked_now once always rule plain s q a a s1 A) as C.
  simpl in C. rewrite Nat.eqb_refl in C. simpl in C. rewrite Nat.eqb_refl in C. exact C.
Qed.

(* ---------------------------------------- the verdict read on return *)

(* Question 0 reads fact 0 and answers 7. *)
Definition sevens : (nat -> option nat) -> nat -> prog := fun _ _ => Ask (Final 0) (fun _ => Ret (Ok 7)).

Definition bit (r : result) := if refused r then 1 else 0.

(* Each program answers which block received a refusal: 2 for A, 1 for B. *)
Definition a_then_b := Tell 0 1 (fun ra => Check 0 5 (fun rb => Ret (Ok (2 * bit ra + bit rb)))).
Definition b_then_a := Check 0 5 (fun rb => Tell 0 1 (fun ra => Ret (Ok (2 * bit ra + bit rb)))).

Theorem verdict_on_return_depends_on_order :
  exists s1 s2,
    run once always sevens plain empty a_then_b (Gives (Ok 1)) s1 /\
    run once always sevens plain empty b_then_a (Gives (Ok 2)) s2.
Proof.
  eexists _, _. split.
  - eapply run_tell; [reflexivity | apply wake_none |]. simpl.
    eapply run_check_refused.
    + eapply checked_now. apply ask_ok; [reflexivity |].
      apply rounds_found; [| exact I].
      eapply run_ask; [apply asked_here; reflexivity |]. apply run_ret.
    + reflexivity.
    + simpl. apply run_ret.
  - eapply run_check.
    + eapply checked_kept. apply asked_ruled_stops; [reflexivity |].
      apply rounds_stops. apply run_ask_stops. apply asked_here. reflexivity.
    + simpl. eapply run_tell_wakes_refused with (r := Refused check_failed); [reflexivity | | |].
      * change (Gives (Refused check_failed)) with (worse check_failed (Gives (Ok 0))).
        eapply wake_refused.
        -- eapply check_fails with (b := 7); [apply ask_ok; [reflexivity |] | reflexivity].
           apply rounds_found; [| exact I].
           eapply run_ask; [apply asked_here; reflexivity |]. apply run_ret.
        -- apply wake_none.
      * reflexivity.
      * simpl. apply run_ret.
Qed.

(* The same with A tried in an attempt: the refusal of B's kept check is
   reported as A's attempt ends, so A receives it. *)
Definition a_tried_then_b := Attempt (Tell 0 1 Ret) (fun ra => Check 0 5 (fun rb => Ret (Ok (2 * bit ra + bit rb)))).
Definition b_then_a_tried := Check 0 5 (fun rb => Attempt (Tell 0 1 Ret) (fun ra => Ret (Ok (2 * bit ra + bit rb)))).

Theorem attempt_end_receives_the_refusal :
  exists s1 s2,
    run once always sevens plain empty a_tried_then_b (Gives (Ok 1)) s1 /\
    run once always sevens plain empty b_then_a_tried (Gives (Ok 2)) s2.
Proof.
  eexists _, _. split.
  - eapply run_attempt_ok.
    + eapply run_tell; [reflexivity | apply wake_none |]. apply run_ret.
    + reflexivity.
    + apply wake_none.
    + simpl. eapply run_check_refused.
      * eapply checked_now. apply ask_ok; [reflexivity |].
        apply rounds_found; [| exact I].
        eapply run_ask; [apply asked_here; reflexivity |]. apply run_ret.
      * reflexivity.
      * simpl. apply run_ret.
  - eapply run_check.
    + eapply checked_kept. apply asked_ruled_stops; [reflexivity |].
      apply rounds_stops. apply run_ask_stops. apply asked_here. reflexivity.
    + simpl. eapply run_attempt_kept_refused with (d := check_failed).
      * eapply run_tell; [reflexivity | apply wake_none |]. apply run_ret.
      * reflexivity.
      * change (Gives (Refused check_failed)) with (worse check_failed (Gives (Ok 0))).
        eapply wake_refused.
        -- eapply check_fails with (b := 7); [apply ask_ok; [reflexivity |] | reflexivity].
           apply rounds_found; [| exact I].
           eapply run_ask; [apply asked_here; reflexivity |]. apply run_ret.
        -- apply wake_none.
      * simpl. apply run_ret.
Qed.

(* ------------------------------------------- the verdict, settled *)

(* The verdict of a block, as the fact it is told to: 1 admitted, 2 + d
   refused with d. *)
Definition verdict (r : result) := match r with Ok _ => 1 | Refused d => 2 + d end.

(* Question 1 admits A, question 2 admits B, each by trying the block and
   telling its verdict as fact 100 + the block. B asks question 0 and
   refuses an answer other than 5: it stops where question 0 waits. *)
Definition admit : (nat -> option nat) -> nat -> prog := fun _ q =>
  match q with
  | 0 => Ask (Final 0) (fun _ => Ret (Ok 7))
  | 1 => Attempt (Tell 0 1 Ret) (fun r => Tell 101 (verdict r) (fun _ => Ret (Ok 0)))
  | _ => Attempt (Ask (Ruled 0) (fun r => match r with Ok v => if Nat.eqb v 5 then Ret (Ok 0) else Ret (Refused 3) | e => Ret e end))
                 (fun r => Tell 102 (verdict r) (fun _ => Ret (Ok 0)))
  end.

(* The conductor: one check of each block's question, in either order. *)
Definition conduct_a_b := Check 1 0 (fun _ => Check 2 0 (fun _ => Ret (Ok 0))).
Definition conduct_b_a := Check 2 0 (fun _ => Check 1 0 (fun _ => Ret (Ok 0))).

Theorem settled_verdicts_are_order_free :
  exists s1 s2,
    run once always admit plain empty conduct_a_b (Gives (Ok 0)) s1 /\
    run once always admit plain empty conduct_b_a (Gives (Ok 0)) s2 /\
    find (facts s1) 101 = Some 1 /\ find (facts s2) 101 = Some 1 /\
    find (facts s1) 102 = Some 5 /\ find (facts s2) 102 = Some 5.
Proof.
  (* B once fact 0 is told: question 0 answers 7, B is refused with 3,
     and its verdict is told. *)
  Ltac b_refused :=
    apply check_holds; apply ask_ok; [reflexivity |]; apply rounds_found; [| exact I];
    eapply run_attempt_refused;
    [ eapply run_ask;
      [ apply ask_ok; [reflexivity |]; apply rounds_found; [| exact I];
        eapply run_ask; [apply asked_here; reflexivity |]; apply run_ret
      | simpl; apply run_ret ]
    | simpl; eapply run_tell; [reflexivity | apply wake_none |]; apply run_ret ].
  eexists _, _. split; [| split].
  - eapply run_check.
    + apply check_holds. apply ask_ok; [reflexivity |]. apply rounds_found; [| exact I].
      eapply run_attempt_ok.
      * eapply run_tell; [reflexivity | apply wake_none |]. apply run_ret.
      * reflexivity.
      * apply wake_none.
      * simpl. eapply run_tell; [reflexivity | apply wake_none |]. apply run_ret.
    + simpl. eapply run_check; [b_refused | apply run_ret].
  - eapply run_check.
    + eapply checked_kept. apply asked_ruled_stops; [reflexivity |].
      apply rounds_stops. apply run_attempt_stops.
      eapply run_ask_stops. apply asked_ruled_stops; [reflexivity |].
      apply rounds_stops. apply run_ask_stops. apply asked_here. reflexivity.
    + simpl. eapply run_check; [| apply run_ret].
      apply check_holds. apply ask_ok; [reflexivity |]. apply rounds_found; [| exact I].
      eapply run_attempt_ok.
      * eapply run_tell; [reflexivity | apply wake_none |]. apply run_ret.
      * reflexivity.
      * eapply wake_some; [b_refused | apply wake_none].
      * simpl. eapply run_tell; [reflexivity | apply wake_none |]. apply run_ret.
  - repeat split; reflexivity.
Qed.

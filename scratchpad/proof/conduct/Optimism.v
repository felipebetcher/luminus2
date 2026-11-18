(* A refusal found while a check of its own is still kept, over the
   design: the order of blocks decides it, even where attempts settle.

   A check that waits is kept, and the program goes on as if it held: its
   continuation receives `Ok 0`. Where the program then refuses, the
   attempt around it is refused and taken back, and the kept check goes
   with it (`undo` restores the checks kept before). The refusal stands,
   though it was decided on a check that had not run.

   - `refusal_over_a_kept_check_depends_on_order`: block A tells fact 0;
     block B checks that question 0 (which reads fact 0 and answers 7)
     answers 5, refuses where the check holds and is admitted where it is
     refused. Run A then B, B's check runs and fails, and B is admitted.
     Run B then A, B's check is kept, B refuses, its attempt is taken back
     with the kept check, and B stands refused. Each block runs as a check
     of a question that tries it and tells its verdict, and every attempt
     settles: the settled form of `Verdict.v` and `Reports.v` is not
     enough.

   What closes it is the principle of the design, applied wherever the
   design throws a state away: a refusal, like an answer, is final only
   where no check kept since it began still waits. Where one does, the
   outcome is that check's wait. The places that throw a state away are:
   an attempt refused (`run_attempt_refused`), a question whose rule
   refuses (`asked_ruled` with a refusal), and a round found again
   (`rounds_again`, which runs again from the state before the round). *)
From Stdlib Require Import List Arith.
From Proof Require Import Design Verdict.
Import ListNotations.

(* Question 0 reads fact 0 and answers 7. Question 1 admits A, question 2
   admits B; each tells its verdict as fact 100 + the block. *)
Definition optimist : (nat -> option nat) -> nat -> prog := fun _ q =>
  match q with
  | 0 => Ask (Final 0) (fun _ => Ret (Ok 7))
  | 1 => Attempt (Tell 0 1 Ret) (fun r => Tell 101 (verdict r) (fun _ => Ret (Ok 0)))
  | _ => Attempt (Check 0 5 (fun r => if refused r then Ret (Ok 0) else Ret (Refused 1)))
                 (fun r => Tell 102 (verdict r) (fun _ => Ret (Ok 0)))
  end.

Theorem refusal_over_a_kept_check_depends_on_order :
  exists s1 s2,
    run once always optimist plain empty conduct_a_b (Gives (Ok 0)) s1 /\
    run once always optimist plain empty conduct_b_a (Gives (Ok 0)) s2 /\
    find (facts s1) 102 = Some 1 /\ find (facts s2) 102 = Some 3.
Proof.
  eexists _, _. split; [| split].
  - eapply run_check.
    + apply check_holds. apply ask_ok; [reflexivity |]. apply rounds_found; [| exact I].
      eapply run_attempt_ok.
      * eapply run_tell; [reflexivity | apply wake_none |]. apply run_ret.
      * reflexivity.
      * apply wake_none.
      * simpl. eapply run_tell; [reflexivity | apply wake_none |]. apply run_ret.
    + simpl. eapply run_check; [| apply run_ret].
      apply check_holds. apply ask_ok; [reflexivity |]. apply rounds_found; [| exact I].
      eapply run_attempt_ok.
      * eapply run_check_refused.
        -- eapply check_fails with (b := 7); [apply ask_ok; [reflexivity |] | reflexivity].
           apply rounds_found; [| exact I].
           eapply run_ask; [apply asked_here; reflexivity |]. apply run_ret.
        -- reflexivity.
        -- simpl. apply run_ret.
      * reflexivity.
      * apply wake_none.
      * simpl. eapply run_tell; [reflexivity | apply wake_none |]. apply run_ret.
  - eapply run_check.
    + apply check_holds. apply ask_ok; [reflexivity |]. apply rounds_found; [| exact I].
      eapply run_attempt_refused.
      * eapply run_check.
        -- eapply checked_kept. apply asked_ruled_stops; [reflexivity |].
           apply rounds_stops. apply run_ask_stops. apply asked_here. reflexivity.
        -- simpl. apply run_ret.
      * simpl. eapply run_tell; [reflexivity | apply wake_none |]. apply run_ret.
    + simpl. eapply run_check; [| apply run_ret].
      apply check_holds. apply ask_ok; [reflexivity |]. apply rounds_found; [| exact I].
      eapply run_attempt_ok.
      * eapply run_tell; [reflexivity | apply wake_none |]. apply run_ret.
      * reflexivity.
      * apply wake_none.
      * simpl. eapply run_tell; [reflexivity | apply wake_none |]. apply run_ret.
  - split; reflexivity.
Qed.

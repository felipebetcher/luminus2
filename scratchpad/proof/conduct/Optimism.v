(* A refusal found while a check of its own is still kept, over the
   design: it waits, and so the order of blocks does not decide it.

   A check that waits is kept, and the program goes on as if it held: its
   continuation receives `Ok 0`. Where the program then refuses, that
   refusal was decided on a check that has not run. The design settles
   it: an attempt, a question or a round that ends, whatever its result,
   with a check of its own still kept gives that check's wait instead
   (`run_attempt_unsettled`, `asked_ruled_unsettled`, `rounds_unsettled`).

   - `refusal_over_a_kept_check_waits`: block A tells fact 0; block B
     checks that question 0 (which reads fact 0 and answers 7) answers 5,
     refuses where the check holds and is admitted where it is refused.
     Run A then B, B's check runs and fails, and B is admitted. Run B then
     A, B's check is kept and B refuses, so B's attempt ends unsettled and
     B waits whole on fact 0; when A's attempt ends B is run again, its
     check runs and fails, and B is admitted. Both orders end with the
     same verdicts. Without the settling of a refusal (the design before
     bb532b42) the second order left B refused. *)
From Stdlib Require Import List Arith.
From Proof Require Import Design Verdict.
Import ListNotations.

(* Question 0 reads fact 0 and answers 7. Question 1 admits A, question 2
   admits B; each tells its verdict as fact 100 + the block. *)
Definition optimist : (nat -> option nat) -> nat -> prog := fun _ q =>
  match q with
  | 0 => Ask (Final 0) (fun _ => Ret (Ok 7))
  | 1 => Attempt (Tell 0 1 Ret) (fun r => Tell 101 (verdict_code r) (fun _ => Ret (Ok 0)))
  | _ => Attempt (Check 0 5 (fun r => if refused r then Ret (Ok 0) else Ret (Refused 1)))
                 (fun r => Tell 102 (verdict_code r) (fun _ => Ret (Ok 0)))
  end.

Theorem refusal_over_a_kept_check_waits :
  exists s1 s2,
    run once always optimist plain empty conduct_a_b (Gives (Ok 0)) s1 /\
    run once always optimist plain empty conduct_b_a (Gives (Ok 0)) s2 /\
    find (facts s1) 102 = Some 1 /\ find (facts s2) 102 = Some 1 /\
    find (facts s1) 101 = Some 1 /\ find (facts s2) 101 = Some 1.
Proof.
  (* B, once fact 0 is told: its check fails, and B is admitted. *)
  Ltac b_admitted :=
    apply check_holds; apply ask_ok; [reflexivity |]; apply rounds_found; [| exact I];
    eapply run_attempt_ok;
    [ eapply run_check_refused;
      [ eapply check_fails with (b := 7); [apply ask_ok; [reflexivity |] | reflexivity];
        apply rounds_found; [| exact I];
        eapply run_ask; [apply asked_here; reflexivity |]; apply run_ret
      | reflexivity
      | simpl; apply run_ret ]
    | reflexivity
    | apply wake_none
    | simpl; eapply run_tell; [reflexivity | apply wake_none |]; apply run_ret ].
  eexists _, _. split; [| split].
  - eapply run_check.
    + apply check_holds. apply ask_ok; [reflexivity |]. apply rounds_found; [| exact I].
      eapply run_attempt_ok.
      * eapply run_tell; [reflexivity | apply wake_none |]. apply run_ret.
      * reflexivity.
      * apply wake_none.
      * simpl. eapply run_tell; [reflexivity | apply wake_none |]. apply run_ret.
    + simpl. eapply run_check; [b_admitted | apply run_ret].
  - eapply run_check.
    + eapply checked_kept. apply asked_ruled_stops; [reflexivity |].
      apply rounds_stops. eapply run_attempt_unsettled.
      * eapply run_check.
        -- eapply checked_kept. apply asked_ruled_stops; [reflexivity |].
           apply rounds_stops. apply run_ask_stops. apply asked_here. reflexivity.
        -- simpl. apply run_ret.
      * reflexivity.
    + simpl. eapply run_check; [| apply run_ret].
      apply check_holds. apply ask_ok; [reflexivity |]. apply rounds_found; [| exact I].
      eapply run_attempt_ok.
      * eapply run_tell; [reflexivity | apply wake_none |]. apply run_ret.
      * reflexivity.
      * eapply wake_some; [b_admitted | apply wake_none].
      * simpl. eapply run_tell; [reflexivity | apply wake_none |]. apply run_ret.
  - repeat split; reflexivity.
Qed.

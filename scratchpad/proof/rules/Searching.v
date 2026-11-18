(* What an attempt sees of a conflict, over the design.

   An attempt receives the conflict of its body as a refusal and may go
   another way on it. Whether a tell conflicts follows what was told
   before it, so an attempt whose body tells a fact told outside it goes
   its way by the order of telling:

   - `attempt_answer_depends_on_store`: an attempt that tells a fact told
     once answers 1 where the fact is untold and 2 where it is told 2:
     two answers, neither a wait nor a conflict.
   - `persistence_fails`: so DPersists.v's `persistence` is false of it.
   - `waking_order_changes_the_verdict`: two checks kept on one fact,
     woken in the two orders. One check's rule tries telling 1 to a fact
     and goes on whatever happens; the other tells it 2. In one order the
     second tell conflicts and the wake is refused; in the other the
     attempt is refused, taken back, and the wake answers. So Wakes.v's
     `every_order_ends_alike` does not carry to the design without a
     condition on what an attempt's body tells.
   - `shared_reading_changes_the_verdict`: a block that reads by
     `AtLeast` a fact other blocks tell, and searches over its own, ends
     admitted from a store where no other block told that fact and in
     conflict from one where another did: what it read was not final, and
     when its check ran among its own tells followed the order of blocks. *)
From Stdlib Require Import List Arith.
From Proof Require Import Design DPersists.
Import ListNotations.

(* Facts told once; every answer final; one rule per question. *)
Definition once : nat -> nat -> nat -> option nat := fun _ a b => if Nat.eqb a b then Some a else None.
Definition always : nat -> nat -> bool := fun _ _ => true.
Definition plain : nat -> declared :=
  fun _ => Declared One (fun a b => if Nat.eqb a b then Some a else None) (fun _ => true) None.

Definition empty := State [] [] [] [] [] [].
Definition told_two := State [(0, 2)] [] [] [] [] [].

(* Try telling 1 to fact 0: 1 where it stands, 2 where it is refused. *)
Definition try_one := Attempt (Tell (Named 0) 1 (Ret (Ok 1)))
                              (fun r => match r with Ok v => Ret (Ok v) | Refused _ => Ret (Ok 2) end).

Definition no_rules : (nat -> option nat) -> nat -> prog := fun _ _ => Ret (Ok 0).

Lemma from_empty : exists s1, run once always no_rules plain empty try_one (Gives (Ok 1)) s1 /\ waiting s1 = [].
Proof.
  eexists. split. eapply run_attempt_ok.
  - eapply run_tell; [reflexivity | reflexivity | apply wake_none | apply run_ret].
  - reflexivity.
  - apply wake_none.
  - apply run_ret.
  - reflexivity.
Qed.

Theorem attempt_answer_depends_on_store :
  (exists s1, run once always no_rules plain empty try_one (Gives (Ok 1)) s1) /\
  (exists s1, run once always no_rules plain told_two try_one (Gives (Ok 2)) s1).
Proof.
  split; [destruct from_empty as [s1 [R _]]; eauto |]. eexists.
  eapply run_attempt_conflict; [apply run_tell_refused; reflexivity | apply run_ret].
Qed.

(* From the store with fact 0 told 2, the attempt answers 2 only. *)
Lemma from_told_two o s1 : run once always no_rules plain told_two try_one o s1 -> o = Gives (Ok 2).
Proof.
  intros R. inversion R; subst;
    match goal with B : run _ _ _ _ _ (Tell _ _ _) _ _ |- _ => inversion B; subst end;
    try discriminate;
    try match goal with K : run _ _ _ _ _ (Ret _) _ _ |- _ => inversion K; subst; reflexivity end;
    exfalso; match goal with N : forall d, Conflict _ <> Conflict d |- _ => eapply N; reflexivity end.
Qed.

Lemma empty_below : below once empty told_two.
Proof. repeat split; auto. intros f x E. discriminate. Qed.

Theorem persistence_fails : ~ persistence once always no_rules plain.
Proof.
  intros P. destruct from_empty as [s1 [R W]].
  destruct (P _ _ _ _ R W told_two empty_below) as [[t1 [Rt _]] | [t1 Rt]];
    apply from_told_two in Rt; discriminate.
Qed.

(* ------------------------------------------------- the order of waking *)

(* Question 1 tries telling 1 to fact 1 and answers 0 either way;
   question 2 tells it 2. Both are checked with the answer 0. *)
Definition two_tellers : (nat -> option nat) -> nat -> prog := fun _ q =>
  match q with
  | 1 => Attempt (Tell (Named 1) 1 (Ret (Ok 0))) (fun _ => Ret (Ok 0))
  | _ => Tell (Named 1) 2 (Ret (Ok 0))
  end.

Definition kept_one := Pending 1 0 0 [] [] [] [] [].
Definition kept_two := Pending 2 0 0 [] [] [] [] [].

Lemma ask_ok s q v s1 :
  view_of (scope s) [] = Some [] -> find (open s) (key_of q []) = None ->
  rounds once always two_tellers plain (viewed s []) q None (Gives (Ok v)) s1 ->
  asked once always two_tellers plain s (Ruled q []) (Gives (Ok v)) (closed s s1).
Proof.
  intros V N R. pose proof (asked_ruled once always two_tellers plain s q [] [] (Ok v) s1 V N R) as A.
  simpl in A. apply A. discriminate.
Qed.

Lemma check_holds s q s1 :
  asked once always two_tellers plain s (Ruled q []) (Gives (Ok 0)) s1 ->
  checked once always two_tellers plain s q [] 0 (Gives (Ok 0)) s1.
Proof. intros A. exact (checked_now once always two_tellers plain s q [] 0 0 s1 A). Qed.

Theorem waking_order_changes_the_verdict :
  (exists s1, wake once always two_tellers plain empty [kept_one; kept_two] (Gives (Refused tell_refused)) s1) /\
  (exists s1, wake once always two_tellers plain empty [kept_two; kept_one] (Gives (Ok 0)) s1).
Proof.
  split; eexists.
  - eapply wake_some.
    + apply check_holds. apply ask_ok; [reflexivity | reflexivity |].
      apply rounds_found; [| exact I]. eapply run_attempt_ok.
      * eapply run_tell; [reflexivity | reflexivity | apply wake_none | apply run_ret].
      * reflexivity.
      * apply wake_none.
      * apply run_ret.
    + change (Gives (Refused tell_refused)) with (worse tell_refused (Gives (Ok 0))).
      eapply wake_refused; [| apply wake_none].
      apply checked_conflict. apply asked_ruled_stops with (v := []); [reflexivity | reflexivity |].
      apply rounds_stops. apply run_tell_refused; reflexivity.
  - eapply wake_some.
    + apply check_holds. apply ask_ok; [reflexivity | reflexivity |].
      apply rounds_found; [| exact I].
      eapply run_tell; [reflexivity | reflexivity | apply wake_none | apply run_ret].
    + eapply wake_some; [| apply wake_none].
      apply check_holds. apply ask_ok; [reflexivity | reflexivity |].
      apply rounds_found; [| exact I]. eapply run_attempt_conflict.
      * apply run_tell_refused; reflexivity.
      * apply run_ret.
Qed.

(* ------------------------------------------- a shared fact read early *)

(* Fact 0 is shared: several blocks tell it, joined by the maximum, which
   never refuses. Fact 1 is the block's, told once. The block checks
   question 5, whose rule waits until fact 0 is at least 1 and then tries
   telling 1 to fact 1, answering 0 either way; then the block tells 2 to
   fact 1, and its own 1 to fact 0.
   - From a store where no other block has told fact 0, the check is
     kept, the block tells fact 1 first, and the attempt, woken by the
     block's own tell of fact 0, is taken back: the block answers, keeping
     no check.
   - From a store where another block has told fact 0, the attempt runs
     at once and stands, and the block's own tell of fact 1 conflicts.
   So a block's verdict follows the order of blocks where it reads, by
   `AtLeast`, a fact another block tells, and searches over its own. *)
Definition shared : nat -> nat -> nat -> option nat :=
  fun f a b => if Nat.eqb f 0 then Some (Nat.max a b) else if Nat.eqb a b then Some a else None.
Definition final_own : nat -> nat -> bool := fun f _ => negb (Nat.eqb f 0).

Definition reads_shared : (nat -> option nat) -> nat -> prog := fun _ _ =>
  Ask (AtLeast (Named 0) 1) (fun _ => Attempt (Tell (Named 1) 1 (Ret (Ok 0))) (fun _ => Ret (Ok 0))).

Lemma ask_shared s q v s1 :
  view_of (scope s) [] = Some [] -> find (open s) (key_of q []) = None ->
  rounds shared final_own reads_shared plain (viewed s []) q None (Gives (Ok v)) s1 ->
  asked shared final_own reads_shared plain s (Ruled q []) (Gives (Ok v)) (closed s s1).
Proof.
  intros V N R. pose proof (asked_ruled shared final_own reads_shared plain s q [] [] (Ok v) s1 V N R) as A.
  simpl in A. apply A. discriminate.
Qed.

Definition block_program := Check 5 [] 0 (Tell (Named 1) 2 (Tell (Named 0) 1 (Ret (Ok 0)))).

Definition other_told := State [(0, 1)] [] [] [] [] [].

Theorem shared_reading_changes_the_verdict :
  (exists s1, run shared final_own reads_shared plain empty block_program (Gives (Ok 0)) s1 /\ waiting s1 = []) /\
  (exists s1, run shared final_own reads_shared plain other_told block_program (Stops (Conflict tell_refused)) s1).
Proof.
  split; eexists; [split |].
  - eapply run_check.
    + eapply checked_kept. apply asked_ruled_stops with (v := []); [reflexivity | reflexivity |].
      apply rounds_stops. apply run_ask_stops. apply asked_here. reflexivity.
    + eapply run_tell; [reflexivity | reflexivity | apply wake_none |].
      eapply run_tell; [reflexivity | reflexivity | |].
      * simpl. eapply wake_some; [| apply wake_none].
        apply (checked_now shared final_own reads_shared plain _ 5 [] 0 0).
        apply ask_shared; [reflexivity | reflexivity |].
        apply rounds_found; [| exact I].
        eapply run_ask; [apply asked_here; reflexivity |].
        eapply run_attempt_conflict; [apply run_tell_refused; reflexivity | apply run_ret].
      * apply run_ret.
  - reflexivity.
  - eapply run_check.
    + apply (checked_now shared final_own reads_shared plain _ 5 [] 0 0).
      apply ask_shared; [reflexivity | reflexivity |].
      apply rounds_found; [| exact I].
      eapply run_ask; [apply asked_here; reflexivity |].
      eapply run_attempt_ok.
      * eapply run_tell; [reflexivity | reflexivity | apply wake_none | apply run_ret].
      * reflexivity.
      * apply wake_none.
      * apply run_ret.
    + apply run_tell_refused; reflexivity.
Qed.

(* A trial refused while a check it kept waits on another block's fact.

   One block's try, from two stores: `before` lacks a fact of block 9;
   `after` has it, as once block 9's try was kept. The block checks
   question 1, of stage 1: a choice. Its rule tries checking question 2
   with the answer 5, then refuses with 0; it answers 1 where the trial
   was refused with 0, and 2 otherwise. Question 2 reads block 9's fact
   and answers 7.
   - `trial_refusal_waits_on_outside`: before, question 2 waits and the
     check is kept; the trial refuses, but a check it kept waits on a
     fact from outside the frame, so the trial stops with that wait, and
     so does the block's try: it is taken up again once block 9's fact is
     told. After, question 2 answers 7, the check fails, the trial sees
     `conflicted`, question 1 answers 2, its check fails, and the block
     is refused.
   Were a refused trial taken back with the checks it kept whatever they
   wait on, the block would be admitted before and refused after: its
   verdict would follow the order of blocks. *)
From Stdlib Require Import List Arith.
From Proof Require Import Design.
Import ListNotations.

Definition once : nat -> nat -> nat -> option nat := fun _ a b => if Nat.eqb a b then Some a else None.
Definition always : nat -> nat -> bool := fun _ _ => true.
Definition no_cells : nat -> list nat := fun _ => [].
Definition declare : nat -> declared := fun q =>
  Declared One (fun a b => if Nat.eqb a b then Some a else None) (fun _ => true) None (if Nat.eqb q 1 then 1 else 0).

Definition theirs := Owned 9 0.

Definition rules (q : nat) : prog :=
  match q with
  | 1 => Attempt (Check 2 [] 5 (Ret (Refused 0)))
                 (fun r => match r with Refused 0 => Ret (Ok 1) | _ => Ret (Ok 2) end)
  | _ => Ask (Final theirs) (fun _ => Ret (Ok 7))
  end.

(* The block's try, where the conductor asked the block's question 0. *)
Definition try_block := Attempt (Check 1 [] 1 (Ret (Ok 0))) Ret.

Definition before := State [] [0; 0] [] [] [(key_of 0 [], None)] [] [].
Definition after := State [(fact_code theirs, 7)] [0; 0] [] [] [(key_of 0 [], None)] [] [].

Local Abbreviation run := (run once always no_cells rules declare).

Lemma frame_ok s body v s1 r s2 :
  staged declare s = false -> run (framed s) body (Gives (Ok v)) s1 ->
  labels once always no_cells rules declare s1 (Gives r) s2 ->
  tried once always no_cells rules declare s body (Gives (Ok v)) (rejoined s s2).
Proof. intros S R L. exact (tried_frame _ _ _ _ _ s body v s1 (Gives r) s2 S R L). Qed.

Lemma frame_stops s body v s1 t s2 :
  staged declare s = false -> run (framed s) body (Gives (Ok v)) s1 ->
  labels once always no_cells rules declare s1 (Stops t) s2 -> settles s2 (Stops t) = None ->
  tried once always no_cells rules declare s body (Stops t) (rejoined s s2).
Proof.
  intros S R L N. pose proof (tried_frame _ _ _ _ _ s body v s1 (Stops t) s2 S R L) as T.
  unfold settled in T. rewrite N in T. exact T.
Qed.

(* A refused trial with a check kept on a fact outside the frame waits. *)
Lemma trial_waits s body d s1 f :
  staged declare s = true -> run s body (Gives (Refused d)) s1 -> waits_outside s1 (waiting s1) = Some f ->
  tried once always no_cells rules declare s body (Stops (Waits f)) s1.
Proof.
  intros S R W. pose proof (tried_trial _ _ _ _ _ s body _ s1 S R) as T.
  unfold settled, settles in T. rewrite W in T. exact T.
Qed.

(* A trial's outcome, where it settles to itself. *)
Lemma trial_as_is s body o s1 :
  staged declare s = true -> run s body o s1 -> settles s1 o = None ->
  tried once always no_cells rules declare s body o s1.
Proof.
  intros S R N. pose proof (tried_trial _ _ _ _ _ s body o s1 S R) as T.
  unfold settled in T. rewrite N in T. exact T.
Qed.

Lemma ask_ok s q r s1 :
  find (open s) (key_of q []) = None ->
  rounds once always no_cells rules declare (viewed s []) q None (Gives (Ok r)) s1 ->
  asked once always no_cells rules declare s (Ruled q []) (Gives (Ok r)) (closed s s1).
Proof.
  intros N R. pose proof (asked_ruled once always no_cells rules declare s q [] [] (Ok r) s1 eq_refl N R) as A.
  simpl in A. apply A. discriminate.
Qed.

Theorem trial_refusal_waits_on_outside :
  (exists s1, run before try_block (Stops (Waits (fact_code theirs))) s1) /\
  (exists s1, run after try_block (Gives (Refused conflicted)) s1).
Proof.
  split.
  - eexists. apply run_attempt_stops; [| intros a b p; discriminate].
    eapply frame_stops; [reflexivity | | | ].
    + eapply run_check_later; [simpl; auto |]. apply run_ret.
    + eapply labels_next; [reflexivity | reflexivity | |].
      * eapply checked_kept. apply asked_ruled_stops with (v := []); [reflexivity | reflexivity |].
        apply rounds_stops. simpl rules. apply run_attempt_stops; [| intros a b p; discriminate].
        eapply trial_waits.
        -- reflexivity.
        -- eapply run_check; [reflexivity | |].
           ++ eapply checked_kept. apply asked_ruled_stops with (v := []); [reflexivity | reflexivity |].
              apply rounds_stops. apply run_ask_stops; [reflexivity |]. apply asked_here. reflexivity.
           ++ apply run_ret.
        -- reflexivity.
      * apply labels_waits. reflexivity.
    + reflexivity.
  - eexists. eapply run_attempt_conflict.
    + eapply frame_stops; [reflexivity | | | ].
      * eapply run_check_later; [simpl; auto |]. apply run_ret.
      * eapply labels_stops; [reflexivity | reflexivity |].
        eapply checked_fails with (r := Ok 2); [| reflexivity].
        apply ask_ok; [reflexivity |]. apply rounds_found; [| exact I].
        simpl rules. eapply run_attempt_conflict.
        -- eapply trial_as_is; [reflexivity | | ].
           ++ eapply run_check_stops; [reflexivity |].
              eapply checked_fails with (r := Ok 7); [| reflexivity].
              apply ask_ok; [reflexivity |]. apply rounds_found; [| exact I].
              eapply run_ask; [reflexivity | apply asked_here; reflexivity |]. apply run_ret.
           ++ reflexivity.
        -- apply run_ret.
      * reflexivity.
    + apply run_ret.
Qed.

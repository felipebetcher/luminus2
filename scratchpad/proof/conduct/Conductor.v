(* The conductor, over the design, on the smallest program that tells
   two conductors apart: block A tells a fact, block B reads it.

   - `waiting_block_stops_the_conductor`: a conductor that checks each
     block's question inside an attempt of its own stops at the first
     block that waits. Asked B then A, B's try waits on A's fact, its
     frame keeps the check, the attempt passes the stop up, and the
     conductor stops before it reaches A. By `deterministic` that run has
     no other end.
   - `both_orders_end_alike`: the conductor that checks the blocks'
     questions in no frame, each block's rule its try returning the
     verdict as a value, ends in both orders, with A's fact told and no
     check kept. Asked B first, B's check is kept on A's fact, and A's
     commit wakes it.
   - `asking_a_block_inside_a_block`: B's work asks A's question. A's
     rule then runs under B, its tell is refused (an owned fact is told
     only in its block's own try), the conflict is taken back, and B is
     handed A's verdict as refused, in both orders, though A at the top
     is admitted. One answer in every order, and not A's: a rule's
     author must not ask a block's question. *)
From Stdlib Require Import List Arith.
From Proof Require Import Design DCore Determinism Verdict.
Import ListNotations.

(* Question 1 is block A: it tells its fact 0. Question 2 is block B: it
   reads A's fact 0. *)
Definition key_a := key_of 1 [].
Definition key_b := key_of 2 [].
Definition a_fact := Owned key_a 0.
Definition b_fact := Owned key_b 0.

(* ------------------------------------------------- the old shape *)

Definition blocks_rule (q : nat) : prog :=
  match q with
  | 1 => Tell a_fact 7 (Ret (Ok 0))
  | _ => Ask (Final a_fact) (fun _ => Ret (Ok 0))
  end.

(* Each block's question, checked in an attempt of its own. *)
Definition try_block (b : nat) (next : prog) : prog := Attempt (Check b [] 0 (Ret (Ok 0))) (fun _ => next).
Definition b_then_a_tried := try_block 2 (try_block 1 (Ret (Ok 0))).

Theorem waiting_block_stops_the_conductor :
  (exists s, run once always no_cells blocks_rule plain at_start b_then_a_tried (Stops (Waits (fact_code a_fact))) s) /\
  (forall o e, run once always no_cells blocks_rule plain at_start b_then_a_tried o e -> o = Stops (Waits (fact_code a_fact))).
Proof.
  assert (Stop : exists s, run once always no_cells blocks_rule plain at_start b_then_a_tried (Stops (Waits (fact_code a_fact))) s).
  { eexists. apply run_attempt_stops; [| intros a b p e; discriminate].
    eapply tried_frame with (o := Stops (Waits (fact_code a_fact))) (v := 0); [reflexivity | | ].
    - eapply run_check; [reflexivity | | apply run_ret].
      eapply checked_kept. eapply asked_ruled_stops; [reflexivity | reflexivity |].
      apply rounds_stops. simpl. apply run_ask_stops; [reflexivity |]. apply asked_here. reflexivity.
    - apply labels_waits. reflexivity. }
  split; [exact Stop |].
  intros o e H. destruct Stop as [s S].
  destruct (deterministic once always no_cells blocks_rule plain _ _ _ _ S _ _ H) as [E _]. auto.
Qed.

(* ------------------------------------------------- the new shape *)

Definition blocks : nat -> declared := fun _ => block_declared.

Definition work (q : nat) : prog :=
  match q with
  | 1 => Tell a_fact 7 (Ret (Ok 0))
  | _ => Ask (Final a_fact) (fun _ => Ret (Ok 0))
  end.
Definition conductor_rule (q : nat) : prog := try_work (work q).

Lemma ask_block rule s b v s1 :
  find (open s) (key_of b []) = None ->
  rounds once always no_cells rule blocks (viewed s []) b None (Gives (Ok v)) s1 ->
  asked once always no_cells rule blocks s (Ruled b []) (Gives (Ok v)) (closed s s1).
Proof.
  intros N R. apply (asked_ruled once always no_cells rule blocks s b [] [] (Ok v) s1 eq_refl N R). discriminate.
Qed.

(* A block's check that completes: its try gives, nothing it kept waits,
   and its commit wakes what `W` says. *)
Ltac block_done body_run commit_wake :=
  eapply checked_now with (r := Ok 1); [| reflexivity];
  apply ask_block; [reflexivity |];
  apply rounds_found; [| exact I];
  eapply run_attempt_ok;
  [ eapply tried_frame with (o := Gives (Ok 0)) (v := 0); [reflexivity | body_run | apply labels_done; reflexivity]
  | commit_wake
  | apply run_ret ].

Ltac a_tells := eapply run_tell; [reflexivity | apply wake_none | apply run_ret].
Ltac b_reads := eapply run_ask; [reflexivity | apply asked_here; reflexivity | apply run_ret].

Theorem both_orders_end_alike :
  exists e1 e2,
    run once always no_cells conductor_rule blocks at_start (conduct [1; 2]) (Gives (Ok 0)) e1 /\
    run once always no_cells conductor_rule blocks at_start (conduct [2; 1]) (Gives (Ok 0)) e2 /\
    find (facts e1) (fact_code a_fact) = Some 7 /\ find (facts e2) (fact_code a_fact) = Some 7 /\
    waiting e1 = [] /\ waiting e2 = [].
Proof.
  eexists _, _. split; [| split].
  - simpl. eapply run_check; [reflexivity | block_done a_tells ltac:(apply wake_none) |].
    eapply run_check; [reflexivity | block_done b_reads ltac:(apply wake_none) | apply run_ret].
  - simpl. eapply run_check; [reflexivity | |].
    + eapply checked_kept. eapply asked_ruled_stops; [reflexivity | reflexivity |].
      apply rounds_stops. apply run_attempt_stops; [| intros a b p e; discriminate].
      eapply tried_back; [reflexivity | | intros v e; discriminate | reflexivity].
      apply run_ask_stops; [reflexivity |]. apply asked_here. reflexivity.
    + eapply run_check; [reflexivity | | apply run_ret].
      block_done a_tells ltac:(eapply wake_some; [reflexivity | reflexivity | block_done b_reads ltac:(apply wake_none) | apply wake_none]).
  - repeat split; reflexivity.
Qed.

(* ------------------------------------------------------- the trap *)

(* B's work asks A's question and tells its own fact what it was handed. *)
Definition asking_work (q : nat) : prog :=
  match q with
  | 1 => Tell a_fact 7 (Ret (Ok 0))
  | _ => Ask (Ruled 1 []) (fun r => match r with Ok v => Tell b_fact v (Ret (Ok 0)) | e => Ret e end)
  end.
Definition asking_rule (q : nat) : prog := try_work (asking_work q).

(* A's rule run under B: its tell is refused, the attempt takes the
   conflict back, and the rule answers A's verdict as refused. *)
Ltac a_under_b :=
  eapply run_ask; [reflexivity | |];
  [ apply ask_block; [reflexivity |]; apply rounds_found; [| exact I];
    eapply run_attempt_conflict;
    [ eapply tried_back; [reflexivity | apply run_tell_refused; reflexivity | intros v e; discriminate | reflexivity]
    | apply run_ret ]
  | eapply run_tell; [reflexivity | apply wake_none | apply run_ret] ].

Theorem asking_a_block_inside_a_block :
  exists e1 e2,
    run once always no_cells asking_rule blocks at_start (conduct [1; 2]) (Gives (Ok 0)) e1 /\
    run once always no_cells asking_rule blocks at_start (conduct [2; 1]) (Gives (Ok 0)) e2 /\
    find (facts e1) (fact_code a_fact) = Some 7 /\ find (facts e2) (fact_code a_fact) = Some 7 /\
    find (facts e1) (fact_code b_fact) = Some (verdict_code (Refused conflicted)) /\
    find (facts e2) (fact_code b_fact) = Some (verdict_code (Refused conflicted)).
Proof.
  eexists _, _. split; [| split].
  - simpl. eapply run_check; [reflexivity | block_done a_tells ltac:(apply wake_none) |].
    eapply run_check; [reflexivity | block_done a_under_b ltac:(apply wake_none) | apply run_ret].
  - simpl. eapply run_check; [reflexivity | block_done a_under_b ltac:(apply wake_none) |].
    eapply run_check; [reflexivity | block_done a_tells ltac:(apply wake_none) | apply run_ret].
  - repeat split; reflexivity.
Qed.

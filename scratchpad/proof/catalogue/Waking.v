(* Group 6 of the catalogue: waiting.

   A check (`Check q a`: q must answer a) is asked now; where it waits,
   the engine keeps it with its scope and contexts, and runs it again in
   them when the fact it waits on is told. A tell whose waking met a
   refusal is refused with the least datum met (`worse`).

   - 6.1 `wait_and_wake`: Equal(T, ?a) waits; ?a told Nat wakes it and it
     passes; told Bool, it is refused, and the work stops in conflict,
     naming the check, its answer and its place; a check waiting on
     another fact is not run; a check still stuck after waking is kept
     on the next fact. A block whose check still waits at its end stops
     on that wait.
   - 6.2 `taken_up_later`: the body of a lambda whose parameter's type is
     not known waits; the argument's type solves it; the check is taken
     up in its own scope, fills the placeholder for the lambda's term,
     and each use is logged once.
   - 6.3 `order_of_waking`: two checks woken by one fact, kept in either
     order, leave stores that give the same answer for every fact. In
     general: `every_order_ends_alike` (Wakes.v).
   - 6.4 `attempt_settles_its_own`: a block's tell reaches the other
     blocks as its try ends, not at the tell. One block tells ?a := Nat;
     another reads ?a and refuses unless it is Bool. Checked reader
     first, the reader waits, is woken as the teller's try ends, and
     refuses; checked teller first, the reader refuses at once. Either
     way the run stops in conflict on the reader's check. Under the rule
     that took the attempt back, the two orders give two verdicts
     (AttemptUndone.v).
   - 6.5 `stages`: at a statement's end the deciders run before the
     defaults; ?b's decider waits on ?a, ?a's default solves it, and ?b
     is decided.
   - 6.6 `kept_context`: a check waits under a hypothesis and a context;
     both end; what it waits on is solved deeper, under another variable;
     the check runs in its own scope and context, and sees the
     hypothesis and the context.
   - 6.7 `lean_then_settle`: in a block, x = f(1) is a late cell while
     it is not known whether f acts; a comparison on x waits on it; the
     block's end tells the acts and the cell, and the comparison passes.
   - 6.8 `reserved_slot`: a slot a block reserves and fills later is
     read at the end as final; left empty, the block stops waiting on
     that slot, and the report names the slot from the wait.
   - 6.9 `owed_to_the_end`: a token thawed in a statement is owed to its
     end: the answer of the statement's parts carries what is owed, and
     the end freezes each again; in a statement that failed nothing is
     owed. A set told by many rules cannot be sealed by its boundary,
     which cannot read it before it is final; so it travels up in the
     answers. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design.
From Catalogue Require Import Library.
Import ListNotations.

Definition laws (_ : nat) := Once.
Definition Runs rule s p o t := block_runs laws plain no_cells rule p s o t.

(* The block's work run from the block's frame, before it chooses: the
   outcome, the facts, and each check kept with the fact it waits on. *)
Definition Kept rule work o fs ks :=
  exists s1, run (improve_by laws) (final_by laws) no_cells (in_block work rule) plain (framed_block empty) work o s1 /\
             facts s1 = fs /\ map (fun c => (of_question c, on c)) (waiting s1) = ks.
Definition no_rule (_ : nat) := refuse.
Ltac kept := eexists; split; [run_now | split; vm_compute; reflexivity].

(* ------------------------------------------------------------- 6.1 *)

Definition unknown_a := 0.
Definition unknown_b := 1.
Definition nat_type := 7.
Definition bool_type := 8.
Definition place_1 := 41.

Definition checks_61 (q : nat) : prog :=
  match q with
  | 1 => final_of unknown_a (fun v => if Nat.eqb v nat_type then give 0 else Ret (Refused place_1))
  | 2 => final_of unknown_b (fun _ => give 0)
  | 3 => final_of unknown_a (fun _ => final_of unknown_b (fun _ => give 0))
  | _ => refuse
  end.

Definition kept_then_solved (q v : nat) : prog := Check q [] 0 ( Check 2 [] 0 ( Tell (Owned the_block unknown_a) v (give 0))).

Theorem wait_and_wake :
  Kept checks_61 (kept_then_solved 1 nat_type) (Gives (Ok 0)) [(named unknown_a, nat_type)] [(2, Some (named unknown_b))] /\
  Kept checks_61 (kept_then_solved 1 bool_type) (Stops (Conflict 1 0 [1; 0])) [(named unknown_a, bool_type)] [(2, Some (named unknown_b))] /\
  Kept checks_61 (kept_then_solved 3 nat_type) (Gives (Ok 0)) [(named unknown_a, nat_type)]
    [(3, Some (named unknown_b)); (2, Some (named unknown_b))] /\
  Runs checks_61 empty (kept_then_solved 1 nat_type) (Stops (Waits (named unknown_b))) empty.
Proof. conj_split; [kept | kept | kept | runs]. Qed.

(* ------------------------------------------------------------- 6.2 *)

Definition parameter_type := 10.
Definition lambda_term := 11.
Definition used_x := 12.
Definition used_rec := 13.
Definition record_type := 9.
Definition unknown_type := 2.  (* the code of the type ?T, as written in the binder *)
Definition lambda_body := 1.

Definition lambda_rule (q : nat) : prog :=
  if Nat.eqb q lambda_body then
    final_of parameter_type (fun _ => ask (TypeAt 0) (fun t => tell lambda_term t (tell used_x 1 (give 0))))
  else refuse.

Definition application : prog :=
  Put (Bind unknown_type) (Check lambda_body [0] 0 (give 0)) (fun _ =>
  tell used_rec 1 (tell parameter_type record_type (final_of lambda_term give))).

Theorem taken_up_later :
  Runs lambda_rule empty application (Gives (Ok unknown_type))
    (State [(named used_x, 1); (named lambda_term, unknown_type); (named parameter_type, record_type); (named used_rec, 1)] [0] [] [] [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 6.3 *)

Definition told_1 := 20.
Definition told_2 := 21.

Definition two_checks (q : nat) : prog :=
  match q with
  | 1 => final_of unknown_a (fun _ => tell told_1 1 (give 0))
  | 2 => final_of unknown_a (fun _ => tell told_2 2 (give 0))
  | _ => refuse
  end.

Definition kept_in_order (first second : nat) : prog :=
  Check first [] 0 ( Check second [] 0 ( Tell (Owned the_block unknown_a) 1 (give 0))).

Lemma find_swap (x y : nat * nat) l f : fst x <> fst y -> find (x :: y :: l) f = find (y :: x :: l) f.
Proof.
  destruct x as [kx vx], y as [ky vy]. simpl. intros D.
  destruct (Nat.eqb f kx) eqn:ex, (Nat.eqb f ky) eqn:ey; auto.
  apply Nat.eqb_eq in ex, ey. subst. contradiction.
Qed.

Theorem order_of_waking :
  let s1 := State [(named told_1, 1); (named told_2, 2); (named unknown_a, 1)] [0] [] [] [] [] [] in
  let s2 := State [(named told_2, 2); (named told_1, 1); (named unknown_a, 1)] [0] [] [] [] [] [] in
  Runs two_checks empty (kept_in_order 1 2) (Gives (Ok 0)) s1 /\
  Runs two_checks empty (kept_in_order 2 1) (Gives (Ok 0)) s2 /\
  facts s1 <> facts s2 /\ forall f, find (facts s1) f = find (facts s2) f.
Proof.
  conj_split; [runs | runs | vm_compute; discriminate |].
  intros f. apply find_swap. vm_compute. discriminate.
Qed.

(* ------------------------------------------------------------- 6.4 *)

(* Two blocks: the block of question 0 tells ?a := Nat in its try; the
   block of question 1 reads ?a, and refuses unless it is Bool. The
   conductor checks both, in either order. *)
Definition reader := 1.
Definition two_blocks (q : nat) : prog :=
  if Nat.eqb q reader then
    Attempt (final_of unknown_a (fun v => if Nat.eqb v bool_type then give 0 else Ret (Refused place_1))) Ret
  else refuse.
Definition teller : prog := tell unknown_a nat_type (give 0).

Definition reader_first : prog := Check reader [] 0 (Check block [] 0 (give 0)).
Definition teller_first : prog := Check block [] 0 (Check reader [] 0 (give 0)).

Theorem attempt_settles_its_own :
  (exists t, runs_in laws plain no_cells (in_block teller two_blocks) empty reader_first (Stops (Conflict reader 0 [0])) t) /\
  (exists t, runs_in laws plain no_cells (in_block teller two_blocks) empty teller_first (Stops (Conflict reader 0 [1])) t).
Proof. split; eexists; runs. Qed.

(* ------------------------------------------------------------- 6.5 *)

Definition decided_b := 40.
Definition decider_b := 1.

Definition deciding (q : nat) : prog :=
  if Nat.eqb q decider_b then
    final_of unknown_a (fun v => if Nat.eqb v 1 then tell decided_b 1 (give 0) else refuse)
  else refuse.

Definition statement_end : prog := Check decider_b [] 0 ( tell unknown_a 1 (give 0)).

Theorem stages :
  Runs deciding empty statement_end (Gives (Ok 0)) (State [(named decided_b, 1); (named unknown_a, 1)] [0] [] [] [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 6.6 *)

Definition unknown_k := 50.
Definition sees_type := 51.
Definition sees_place := 52.
Definition place := 4.
Definition h_type := 3.
Definition y_type := 5.
Definition goal := 1.

Definition goal_rule (q : nat) : prog :=
  if Nat.eqb q goal then
    final_of unknown_k (fun _ => ask (TypeAt 0) (fun t => in_force place (fun at_ =>
      tell sees_type t (tell sees_place at_ (give 0)))))
  else refuse.

Definition hypothesis_ends : prog :=
  put (Bind h_type) (Put (Context place (Some 7)) (Check goal [0] 0 (give 0)) Ret) (fun _ =>
  put (Bind y_type) (tell unknown_k 1 (give 0)) give).

Theorem kept_context :
  Runs goal_rule empty hypothesis_ends (Gives (Ok 0))
    (State [(named sees_place, 8); (named sees_type, h_type); (named unknown_k, 1)] [0] [] [] [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 6.7 *)

Definition f_acts := 60.
Definition compare_x (x : nat) := 10 + x.

(* The block's question: x = f(1) is a late cell it makes; the comparison
   x == 2 waits on it; at the block's end, whether f acts is told, and
   the cell with it. *)
Definition late_rule (q : nat) : prog :=
  if Nat.leb 10 q then final_cell (q - 10) (fun v => if Nat.eqb v 2 then give 0 else refuse) else refuse.
Definition late_block : prog :=
  ask (NewCell Hole) (fun x => Check (compare_x x) [] 0 (
    tell f_acts 1 (final_of f_acts (fun acts => tell_cell x (if Nat.eqb acts 1 then 2 else 1) (give 0))))).

Theorem lean_then_settle :
  let x := cell_name Hole [the_block] [1; 0] in
  Runs late_rule empty late_block (Gives (Ok 0)) (with_facts [(made x, 2); (named f_acts, 1)]).
Proof. intros x. runs. Qed.

(* ------------------------------------------------------------- 6.8 *)

(* A block reserves a slot; the walk that waited fills it, or does not;
   the block's end reads it as final. Left empty, the block stops waiting
   on that slot, and whoever reports reads, in the wait, the slot left
   empty. *)
Definition filled : prog := ask (NewCell Hole) (fun c => tell_cell c 4 (final_cell c give)).
Definition unfilled : prog := ask (NewCell Hole) (fun c => final_cell c give).

Theorem reserved_slot :
  let slot := cell_name Hole [the_block] [1; 0] in
  Runs no_rule empty filled (Gives (Ok 4)) (with_facts [(made slot, 4)]) /\
  Runs no_rule empty unfilled (Stops (Waits (made slot))) empty.
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------- 6.9 *)

Definition refrozen (t : nat) := 90 + t.
Definition thaw (t : nat) := 10 + t.

(* Thawing a token owes it to the statement's end: the answer carries
   what is owed, and the end freezes each again. *)
Definition thawing (q : nat) : prog := give (member (q - 10)).

Definition statement (part : prog) : prog :=
  Attempt part (fun r => match r with
    | Ok o => each (members o) (fun t next => tell (refrozen t) 1 next) (give 0)
    | Refused _ => give 0
    end).

Theorem owed_to_the_end :
  Runs thawing empty (statement (Ask (Ruled (thaw 2) []) Ret)) (Gives (Ok 0)) (State [(named (refrozen 2), 1)] [0] [] [] [] [] []) /\
  Runs thawing empty (statement (ask (Ruled (thaw 2) []) (fun _ => refuse))) (Gives (Ok 0)) empty.
Proof. conj_split; runs. Qed.

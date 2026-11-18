(* Group 6 of the catalogue: waiting.

   A check (`Check q a`: q must answer a) is asked now; where it waits,
   the engine keeps it with its scope and contexts, and runs it again in
   them when the fact it waits on is told. A tell whose waking met a
   refusal is refused with the least datum met (`worse`).

   - 6.1 `wait_and_wake`: Equal(T, ?a) waits; ?a told Nat wakes it and it
     passes; told Bool, it is refused with its own place, and the run
     stops in conflict, carrying that place; a check waiting on another fact is not run; a check still
     stuck after waking is kept on the next fact.
   - 6.2 `taken_up_later`: the body of a lambda whose parameter's type is
     not known waits; the argument's type solves it; the check is taken
     up in its own scope, fills the placeholder for the lambda's term,
     and each use is logged once.
   - 6.3 `order_of_waking`: two checks woken by one fact, kept in either
     order, leave stores that give the same answer for every fact. In
     general: `every_order_ends_alike` (Wakes.v).
   - 6.4 `outside_check_takes_the_attempt_back`: a tell inside an attempt
     wakes none of the checks kept before it; as the attempt ends they
     are taken up, and where one refuses, the attempt is taken back and
     its continuation is given the refusal. The real elaborator keeps the
     attempt and reports the refusal: here a search gives up a candidate
     that a comparison outside it refuses. See the README.
   - 6.5 `stages`: at a statement's end the deciders run before the
     defaults; ?b's decider waits on ?a, ?a's default solves it, and ?b
     is decided.
   - 6.6 `kept_context`: a check waits under a hypothesis and a context;
     both end; what it waits on is solved deeper, under another variable;
     the check runs in its own scope and context, and sees the
     hypothesis and the context.
   - 6.7 `lean_then_settle`: in the block's question, x = f(1) is a late
     cell while it is not known whether f acts; a comparison on x waits
     on it; the block's end tells the acts and the cell, and the
     comparison passes.
   - 6.8 `reserved_slot`: a slot the block's question reserves and fills
     later is read at the end as final; left empty, the block stops
     waiting on that slot, and the report names the slot from the wait.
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
Definition Runs := runs_in laws plain.

(* ------------------------------------------------------------- 6.1 *)

Definition unknown_a := 600.
Definition unknown_b := 601.
Definition nat_type := 7.
Definition bool_type := 8.
Definition place_1 := 41.

Definition checks_61 (_ : nat -> option nat) (q : nat) : prog :=
  match q with
  | 1 => final_of unknown_a (fun v => if Nat.eqb v nat_type then give 0 else Ret (Refused place_1))
  | 2 => final_of unknown_b (fun _ => give 0)
  | 3 => final_of unknown_a (fun _ => final_of unknown_b (fun _ => give 0))
  | _ => refuse
  end.

Definition kept_then_solved (q v : nat) : prog := Check q [] 0 ( Check 2 [] 0 ( Tell unknown_a v (give 0))).

Theorem wait_and_wake :
  Runs checks_61 empty (kept_then_solved 1 nat_type) (Gives (Ok 0))
    (State [(unknown_a, nat_type)] 0 [] [] [] [Pending 2 0 unknown_b [] [] [] []]) /\
  Runs checks_61 empty (kept_then_solved 1 bool_type) (Stops (Conflict place_1))
    (State [(unknown_a, bool_type)] 0 [] [] [] [Pending 2 0 unknown_b [] [] [] []]) /\
  (exists s1, Runs checks_61 empty (kept_then_solved 3 nat_type) (Gives (Ok 0)) s1 /\
     waiting s1 = [Pending 3 0 unknown_b [] [] [] []; Pending 2 0 unknown_b [] [] [] []]).
Proof. split; [runs | split; [runs | eexists; split; [runs | reflexivity]]]. Qed.

(* ------------------------------------------------------------- 6.2 *)

Definition parameter_type := 610.
Definition lambda_term := 611.
Definition used_x := 612.
Definition used_rec := 613.
Definition record_type := 9.
Definition unknown_type := 2.  (* the code of the type ?T, as written in the binder *)
Definition lambda_body := 1.

Definition lambda_rule (_ : nat -> option nat) (q : nat) : prog :=
  if Nat.eqb q lambda_body then
    final_of parameter_type (fun _ => ask (TypeAt 0) (fun t => tell lambda_term t (tell used_x 1 (give 0))))
  else refuse.

Definition application : prog :=
  Put (Bind unknown_type) (Check lambda_body [0] 0 (give 0)) (fun _ =>
  tell used_rec 1 (tell parameter_type record_type (final_of lambda_term give))).

Theorem taken_up_later :
  Runs lambda_rule empty application (Gives (Ok unknown_type))
    (State [(used_x, 1); (lambda_term, unknown_type); (parameter_type, record_type); (used_rec, 1)] 0 [] [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 6.3 *)

Definition told_1 := 620.
Definition told_2 := 621.

Definition two_checks (_ : nat -> option nat) (q : nat) : prog :=
  match q with
  | 1 => final_of unknown_a (fun _ => tell told_1 1 (give 0))
  | 2 => final_of unknown_a (fun _ => tell told_2 2 (give 0))
  | _ => refuse
  end.

Definition kept_in_order (first second : nat) : prog :=
  Check first [] 0 ( Check second [] 0 ( Tell unknown_a 1 (give 0))).

Theorem order_of_waking :
  exists s1 s2,
    Runs two_checks empty (kept_in_order 1 2) (Gives (Ok 0)) s1 /\
    Runs two_checks empty (kept_in_order 2 1) (Gives (Ok 0)) s2 /\
    facts s1 <> facts s2 /\ forall f, find (facts s1) f = find (facts s2) f.
Proof.
  do 2 eexists. split; [runs | split; [runs |]]. split; [discriminate |].
  intros f. simpl. destruct (Nat.eqb f 620) eqn:e1, (Nat.eqb f 621) eqn:e2; auto.
  apply Nat.eqb_eq in e1, e2. lia.
Qed.

(* ------------------------------------------------------------- 6.4 *)

Definition outside := 1.

Definition outside_rule (_ : nat -> option nat) (q : nat) : prog :=
  if Nat.eqb q outside then final_of unknown_a (fun v => if Nat.eqb v bool_type then give 0 else Ret (Refused place_1))
  else refuse.

Definition with_attempt : prog :=
  Check outside [] 0 (
    Attempt (Tell unknown_a nat_type (give 0)) (fun r => match r with Ok _ => give 1 | Refused d => give (100 + d) end)).

Theorem outside_check_takes_the_attempt_back :
  Runs outside_rule empty with_attempt (Gives (Ok (100 + place_1)))
    (State [] 0 [] [] [] [Pending outside 0 unknown_a [] [] [] []]).
Proof. runs. Qed.

(* ------------------------------------------------------------- 6.5 *)

Definition decided_b := 640.
Definition decider_b := 1.

Definition deciding (_ : nat -> option nat) (q : nat) : prog :=
  if Nat.eqb q decider_b then
    final_of unknown_a (fun v => if Nat.eqb v 1 then tell decided_b 1 (give 0) else refuse)
  else refuse.

Definition statement_end : prog := Check decider_b [] 0 ( tell unknown_a 1 (give 0)).

Theorem stages :
  Runs deciding empty statement_end (Gives (Ok 0)) (State [(decided_b, 1); (unknown_a, 1)] 0 [] [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 6.6 *)

Definition unknown_k := 650.
Definition sees_type := 651.
Definition sees_place := 652.
Definition place := 4.
Definition h_type := 3.
Definition y_type := 5.
Definition goal := 1.

Definition goal_rule (_ : nat -> option nat) (q : nat) : prog :=
  if Nat.eqb q goal then
    final_of unknown_k (fun _ => ask (TypeAt 0) (fun t => in_force place (fun at_ =>
      tell sees_type t (tell sees_place at_ (give 0)))))
  else refuse.

Definition hypothesis_ends : prog :=
  put (Bind h_type) (Put (Context place (Some 7)) (Check goal [0] 0 (give 0)) Ret) (fun _ =>
  put (Bind y_type) (tell unknown_k 1 (give 0)) give).

Theorem kept_context :
  Runs goal_rule empty hypothesis_ends (Gives (Ok 0))
    (State [(sees_place, 8); (sees_type, h_type); (unknown_k, 1)] 0 [] [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 6.7 *)

Definition f_acts := 660.
Definition late_block := 2.
Definition compare_x (x : nat) := 100 + x.

(* The block's question: x = f(1) is a late cell it makes; the comparison
   x == 2 waits on it; at the block's end, whether f acts is told, and
   the cell with it. *)
Definition late_rule (_ : nat -> option nat) (q : nat) : prog :=
  if Nat.leb 100 q then final_of (q - 100) (fun v => if Nat.eqb v 2 then give 0 else refuse)
  else if Nat.eqb q late_block then
    ask NewCell (fun x => Check (compare_x x) [] 0 (
      tell f_acts 1 (final_of f_acts (fun acts => tell x (if Nat.eqb acts 1 then 2 else 1) (give 0)))))
  else refuse.

Theorem lean_then_settle :
  let x := cell_name [key_of late_block []] 0 in
  Runs late_rule empty (Ask (Ruled late_block []) Ret) (Gives (Ok 0)) (State [(x, 2); (f_acts, 1)] 0 [] [] [] []).
Proof. intros x. runs. Qed.

(* ------------------------------------------------------------- 6.8 *)

Definition filled_block := 3.
Definition unfilled_block := 4.

(* A block's question reserves a slot; the walk that waited fills it, or
   does not; the block's end reads it as final. Left empty, the block
   stops waiting on that slot, and whoever reports reads, in the wait,
   the slot left empty. *)
Definition slots (_ : nat -> option nat) (q : nat) : prog :=
  if Nat.eqb q filled_block then ask NewCell (fun c => tell c 4 (final_of c give))
  else if Nat.eqb q unfilled_block then ask NewCell (fun c => final_of c give)
  else refuse.

Theorem reserved_slot :
  Runs slots empty (Ask (Ruled filled_block []) Ret) (Gives (Ok 4))
    (State [(cell_name [key_of filled_block []] 0, 4)] 0 [] [] [] []) /\
  Runs slots empty (Ask (Ruled unfilled_block []) Ret) (Stops (Waits (cell_name [key_of unfilled_block []] 0))) empty.
Proof. split; runs. Qed.

(* ------------------------------------------------------------- 6.9 *)

Definition refrozen (t : nat) := 690 + t.
Definition thaw (t : nat) := 10 + t.

(* Thawing a token owes it to the statement's end: the answer carries
   what is owed, and the end freezes each again. *)
Definition thawing (_ : nat -> option nat) (q : nat) : prog := give (member (q - 10)).

Definition statement (part : prog) : prog :=
  Attempt part (fun r => match r with
    | Ok o => each (members o) (fun t next => tell (refrozen t) 1 next) (give 0)
    | Refused _ => give 0
    end).

Theorem owed_to_the_end :
  Runs thawing empty (statement (Ask (Ruled (thaw 2) []) Ret)) (Gives (Ok 0)) (State [(refrozen 2, 1)] 0 [] [] [] []) /\
  Runs thawing empty (statement (ask (Ruled (thaw 2) []) (fun _ => refuse))) (Gives (Ok 0)) empty.
Proof. split; runs. Qed.

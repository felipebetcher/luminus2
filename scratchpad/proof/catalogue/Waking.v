(* Group 6 of the catalogue: waiting.

   Waiting is written with the library of Library.v: a check is a
   question; one that waits keeps itself in a set of checks per fact
   (`waiters`, a fact improved by union) and answers that it waits; a
   tell is followed by a wake, which asks again each check in the set.
   No part of the state is added: what Waiting.v shows any design must
   keep for each waiting check (the check, the fact it waits on, that it
   has not run) is held in facts and in the check's id, and the check's
   own answer says whether it still waits.

   - 6.1 `wait_and_wake`: Equal(T, ?a) waits; ?a told Nat wakes it and
     it passes; told Bool, it is refused at its own place; a check
     waiting on another fact is not run; a check still stuck after waking
     waits on the next fact.
   - 6.2 `taken_up_later`: the body of a lambda whose parameter's type is
     not known waits; the argument's type solves it; the check is taken
     up in its own scope, fills the placeholder for the lambda's term,
     and each use is logged once.
   - 6.3 `order_of_waking`: two checks woken by one fact, in either
     order, leave stores that give the same answer for every fact. In
     general this is `order_of_telling` (Guarantees.v) for checks whose
     tells do not depend on the order; `woken_once_depends_on_order`
     (Waiting.v) is where they do.
   - 6.4 `attempt_floor`: an attempt puts its own floor; a check made
     outside is not woken inside, so its refusal does not fail the
     attempt; the attempt is kept and leaves a check waiting; outside,
     the check made outside is woken and refused at its place.
   - 6.5 `stages`: at a statement's end the deciders run before the
     defaults; ?b's decider waits on ?a, ?a's default solves it, and ?b
     is decided.
   - 6.6 `kept_context`: a check waits under a hypothesis and a context;
     both end; what it waits on is solved deeper, under another variable;
     it is taken up where both scopes meet, with its scope and context put
     again, and sees the hypothesis and the context.
   - 6.7 `lean_then_settle`: a binding takes "not an action" while it is
     not told, and gives one value; the block's end tells that the callee
     acts, and the binding asked again gives the other.
   - 6.8 `reserved_slot`: a slot reserved now and filled later is read at
     the end; left empty, the end reports that slot's own diagnostic.
   - 6.9 `owed_to_the_end`: a token thawed in a statement is owed to its end, which
     freezes it again; in a statement that failed nothing is owed. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Model.
From Catalogue Require Import Library.
Import ListNotations.

(* ------------------------------------------------------------- 6.1 *)

Definition unknown_a := 600.
Definition unknown_b := 601.
Definition nat_type := 7.
Definition bool_type := 8.

Definition checks_61 (q : nat) : prog :=
  match q with
  | 1 => check 1 (fact unknown_a (fun v => if Nat.eqb v (told_once nat_type) then give 0 else refuse) (Ret (Waits unknown_a)))
  | 2 => check 2 (fact unknown_b (fun _ => refuse) (Ret (Waits unknown_b)))
  | 3 => check 3 (fact unknown_a (fun _ => fact unknown_b give (Ret (Waits unknown_b))) (Ret (Waits unknown_a)))
  | _ => refuse
  end.

Definition parks_then_solves (q v : nat) : prog :=
  ask (Ruled q) (fun _ => ask (Ruled 2) (fun _ => solve unknown_a (told_once v) (give 0))).

Theorem wait_and_wake :
  run by_law checks_61 empty (parks_then_solves 1 nat_type) (Ok 0)
    (State [(unknown_a, told_once nat_type); (waiters unknown_b, union 4); (waiters unknown_a, union 2)] 0 [] [] []) /\
  run by_law checks_61 empty (parks_then_solves 1 bool_type) (Ok 0)
    (State [(refused 1, told_once 1); (unknown_a, told_once bool_type); (waiters unknown_b, union 4);
            (waiters unknown_a, union 2)] 0 [] [] []) /\
  run by_law checks_61 empty (parks_then_solves 3 nat_type) (Ok 0)
    (State [(waiters unknown_b, union 12); (unknown_a, told_once nat_type); (waiters unknown_b, union 4);
            (waiters unknown_a, union 8)] 0 [] [] []).
Proof. repeat split; runs. Qed.

(* ------------------------------------------------------------- 6.2 *)

Definition parameter_type := 610.  (* ?T, the type of x *)
Definition lambda_term := 611.     (* the placeholder for the lambda's term *)
Definition used_x := 612.
Definition used_rec := 613.
Definition record_type := 9.
Definition lambda_body := 1.

(* x.f, in the lambda's scope [x : ?T]: it waits for ?T, then fills the
   placeholder and logs the use of x at its place. *)
Definition lambda_rule (q : nat) : prog :=
  if Nat.eqb q lambda_body then
    check lambda_body
      (kept_in 0 [Bind parameter_type]
        (fact parameter_type
          (fun _ => ask (TypeAt 0) (fun t =>
             tell lambda_term (told_once t) (tell used_x (union (2 ^ 3)) (give 0))))
          (Ret (Waits parameter_type))))
  else refuse.

Definition application : prog :=
  put (Bind parameter_type) (Ask (Ruled lambda_body) Ret) (fun _ =>
  tell used_rec (union (2 ^ 5))
    (solve parameter_type (told_once record_type) (fact lambda_term give refuse))).

Theorem taken_up_later :
  run by_law lambda_rule empty application (Ok (told_once parameter_type))
    (State [(used_x, union (2 ^ 3)); (lambda_term, told_once parameter_type);
            (parameter_type, told_once record_type); (used_rec, union (2 ^ 5));
            (waiters parameter_type, union (2 ^ lambda_body))] 0 [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 6.3 *)

Definition told_1 := 620.
Definition told_2 := 621.

Definition two_checks (q : nat) : prog :=
  match q with
  | 1 => check 1 (fact unknown_a (fun _ => tell told_1 (told_once 1) (give 0)) (Ret (Waits unknown_a)))
  | 2 => check 2 (fact unknown_a (fun _ => tell told_2 (told_once 2) (give 0)) (Ret (Waits unknown_a)))
  | _ => refuse
  end.

Definition woken_in (order : list nat) : prog :=
  ask (Ruled 1) (fun _ => ask (Ruled 2) (fun _ => tell unknown_a (told_once 1) (wake_all order (give 0)))).

Definition after_order (first second : nat * nat) :=
  State [second; first; (unknown_a, told_once 1); (waiters unknown_a, union 6); (waiters unknown_a, union 2)] 0 [] [] [].

Theorem order_of_waking :
  run by_law two_checks empty (woken_in [1; 2]) (Ok 0) (after_order (told_1, told_once 1) (told_2, told_once 2)) /\
  run by_law two_checks empty (woken_in [2; 1]) (Ok 0) (after_order (told_2, told_once 2) (told_1, told_once 1)) /\
  forall g, find (facts (after_order (told_1, told_once 1) (told_2, told_once 2))) g =
            find (facts (after_order (told_2, told_once 2) (told_1, told_once 1))) g.
Proof.
  split; [runs | split; [runs |]].
  intros g. unfold after_order. simpl.
  destruct (Nat.eqb g told_2) eqn:e2, (Nat.eqb g told_1) eqn:e1; auto.
  apply Nat.eqb_eq in e1, e2. unfold told_1, told_2 in *. lia.
Qed.

(* ------------------------------------------------------------- 6.4 *)

Definition passed_inside := 630.
Definition outside := 1.
Definition inside := 2.
Definition waits_on_b := 3.

Definition floored (q : nat) : prog :=
  match q with
  | 1 => check 1 (fact unknown_a (fun v => if Nat.eqb v (told_once bool_type) then give 0 else refuse) (Ret (Waits unknown_a)))
  | 2 => check 2 (fact unknown_a (fun _ => tell passed_inside (told_once 1) (give 0)) (Ret (Waits unknown_a)))
  | 3 => check 3 (fact unknown_b give (Ret (Waits unknown_b)))
  | _ => refuse
  end.

Definition with_floor : prog :=
  ask (Ruled outside) (fun _ =>
  Attempt
    (Put (Context floor (Some 1))
       (ask (Ruled inside) (fun _ => ask (Ruled waits_on_b) (fun _ => solve unknown_a (told_once nat_type) (give 0))))
       Ret)
    (fun r => if ok r then wake unknown_a (give 1) else Ret r)).

Theorem attempt_floor :
  run by_law floored empty with_floor (Ok 1)
    (State [(refused outside, told_once 1); (passed_inside, told_once 1); (unknown_a, told_once nat_type);
            (waiters_at 2 unknown_b, union (2 ^ waits_on_b)); (waiters_at 2 unknown_a, union (2 ^ inside));
            (waiters unknown_a, union (2 ^ outside))] 0 [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 6.5 *)

Definition decided_b := 640.
Definition decider_b := 1.

Definition deciding (q : nat) : prog :=
  if Nat.eqb q decider_b then
    check decider_b (fact unknown_a (fun v => if Nat.eqb v (told_once 1) then tell decided_b (told_once 1) (give 0) else refuse)
                       (Ret (Waits unknown_a)))
  else refuse.

(* The stages: every decider, then every default. ?a has no decider, ?b
   no default. *)
Definition statement_end : prog :=
  ask (Ruled decider_b) (fun _ => solve unknown_a (told_once 1) (give 0)).

Theorem stages :
  run by_law deciding empty statement_end (Ok 0)
    (State [(decided_b, told_once 1); (unknown_a, told_once 1); (waiters unknown_a, union (2 ^ decider_b))] 0 [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 6.6 *)

Definition unknown_k := 650.
Definition sees_type := 651.
Definition sees_place := 652.
Definition place := 4.
Definition h_type := 3.
Definition y_type := 5.
Definition goal := 1.

Definition goal_rule (q : nat) : prog :=
  if Nat.eqb q goal then
    check goal
      (kept_in 0 [Bind h_type; Context place (Some 7)]
        (fact unknown_k
          (fun _ => ask (TypeAt 0) (fun t => in_force place (fun at_ =>
             tell sees_type (told_once t) (tell sees_place (told_once at_) (give 0)))))
          (Ret (Waits unknown_k))))
  else refuse.

Definition hypothesis_ends : prog :=
  put (Bind h_type) (Put (Context place (Some 7)) (Ask (Ruled goal) Ret) Ret) (fun _ =>
  put (Bind y_type) (tell unknown_k (told_once 1) (give 0)) (fun _ =>
  wake unknown_k (give 0))).

Theorem kept_context :
  run by_law goal_rule empty hypothesis_ends (Ok 0)
    (State [(sees_place, told_once 8); (sees_type, told_once h_type); (unknown_k, told_once 1);
            (waiters unknown_k, union (2 ^ goal))] 0 [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 6.7 *)

Definition f_acts := 660.
Definition binding_x := 1.

Definition leaning (q : nat) : prog :=
  if Nat.eqb q binding_x then fact f_acts (fun _ => give 2) (give 1) else refuse.

Theorem lean_then_settle :
  run by_law leaning empty
    (ask (Ruled binding_x) (fun at_walk => tell f_acts (told_once 1) (ask (Ruled binding_x) (fun at_end => give (10 * at_walk + at_end)))))
    (Ok 12) (State [(f_acts, told_once 1)] 0 [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 6.8 *)

Definition empty_slot := 670.

(* The end reads the slot; left empty, it reports the slot's own
   diagnostic. *)
Definition at_the_end (slot : nat) : prog :=
  fact slot (fun v => give v) (tell empty_slot (told_once slot) (give 0)).

Theorem reserved_slot :
  run by_law (fun _ => refuse) empty (ask NewCell (fun c => tell c (told_once 4) (at_the_end c))) (Ok (told_once 4))
    (State [(0, told_once 4)] 1 [] [] []) /\
  run by_law (fun _ => refuse) empty (ask NewCell (fun c => at_the_end c)) (Ok 0)
    (State [(empty_slot, told_once 0)] 1 [] [] []).
Proof. split; runs. Qed.

(* ------------------------------------------------------------- 6.9 *)

Definition owed := 680.
Definition refrozen (t : nat) := 690 + t.

Definition statement_ends : prog :=
  fact owed (fun o => each (members (o / 3)) (fun t next => tell (refrozen t) (told_once 1) next) (give 0)) (give 0).

Theorem owed_to_the_end :
  run by_law (fun _ => refuse) empty (Attempt (tell owed (union (2 ^ 2)) (give 0)) (fun _ => statement_ends)) (Ok 0)
    (State [(refrozen 2, told_once 1); (owed, union 4)] 0 [] [] []) /\
  run by_law (fun _ => refuse) empty (Attempt (tell owed (union (2 ^ 2)) refuse) (fun _ => statement_ends)) (Ok 0) empty.
Proof. split; runs. Qed.

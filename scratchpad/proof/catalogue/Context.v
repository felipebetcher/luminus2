(* Group 1 of the catalogue: context that flows down a walk.

   What flows down is a context in force (`Put (Context slot value)`),
   read by `InForce`: it holds for the extent of a body, the innermost put
   is the one read, and it comes back on every exit (`extent`, DCore.v).

   - 1.1 `positions`: a position in force; a part made at one position
     and taken at another is refused; an erased position logs nothing,
     and a part may stand there twice; standing twice where counted is
     a conflict, by the join of a fact told once: the run stops.
   - 1.2 `modes`: the mode `solving` changes the answer of the same
     question: without it Equal(?u, 3) waits on ?u; with it ?u is solved,
     by a tell, which conflicts with a value told before: the run stops. The mode is
     restored after a refusal inside. Every mode and guard (1.2, 2.9) is
     this one mechanism.
   - 1.3 `frames`: the innermost frame of a kind is the latest context of
     its slot; a function body hides the loops around it by putting none;
     a token for one child is put for that child and hidden from others.
   - 1.4, 1.5, 1.6 `languages`: one program under two languages (two
     maps from questions to rules): the run answers a hook by a table or
     by yes; one text of a typing rule writes its node or reads the node
     there and refuses another shape; a question a language has no rule
     for is refused there. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design.
From Catalogue Require Import Library.
Import ListNotations.

Definition laws (_ : nat) := Once.
Definition Runs := runs_in laws plain.
Definition no_rule (_ : nat -> option nat) (_ : nat) := refuse.

(* ------------------------------------------------------------- 1.1 *)

Definition position := 0.
Definition counted := 1.
Definition erased := 2.
Definition made_at (part : nat) := 100 + part.
Definition stands (part : nat) := 200 + part.
Definition used (x place : nat) := 300 + 10 * x + place.

(* A part is made at the position in force; where counted, the use of
   its variable at its place is logged; where erased, nothing is. *)
Definition child (part x place : nat) (k : prog) : prog :=
  in_force position (fun at_ =>
    tell (made_at part) at_ (if Nat.eqb at_ (S counted) then tell (used x place) 1 k else k)).

(* A part is taken where it was made, or refused; taken where counted, it
   stands at one place. *)
Definition take (part place : nat) (k : prog) : prog :=
  in_force position (fun at_ =>
    final_of (made_at part) (fun m =>
      if Nat.eqb m at_ then (if Nat.eqb at_ (S erased) then k else tell (stands part) place k) else refuse)).

Definition misplaced : prog :=
  Put (Context position (Some counted)) (child 1 7 0 (give 0))
    (fun _ => Put (Context position (Some erased)) (take 1 5 (give 0)) Ret).

Definition erased_twice : prog :=
  Put (Context position (Some erased)) (child 2 7 0 (take 2 5 (take 2 6 (give 0)))) Ret.

Definition counted_twice : prog :=
  Put (Context position (Some counted)) (child 3 7 1 (take 3 5 (take 3 6 (give 0)))) Ret.

Theorem positions :
  (exists s1, Runs no_rule empty misplaced (Gives (Refused 0)) s1) /\
  Runs no_rule empty erased_twice (Gives (Ok 0)) (State [(named (made_at 2), S erased)] [0] [] [] [] []) /\
  (exists s1, Runs no_rule empty counted_twice (Stops (Conflict tell_refused)) s1).
Proof. split; [eexists | split; [| eexists]]; runs. Qed.

(* ------------------------------------------------------------- 1.2 *)

Definition solving := 1.
Definition unknown_u := 400.
Definition equal_u_3 := 1.

Definition comparing (_ : nat -> option nat) (q : nat) : prog :=
  if Nat.eqb q equal_u_3 then
    in_force solving (fun on =>
      if Nat.eqb on 0 then final_of unknown_u (fun v => if Nat.eqb v 3 then give 1 else refuse)
      else tell unknown_u 3 (give 1))
  else refuse.

Theorem modes :
  Runs comparing empty (Ask (Ruled equal_u_3 []) Ret) (Stops (Waits (named unknown_u))) empty /\
  Runs comparing empty (Put (Context solving (Some 1)) (Ask (Ruled equal_u_3 []) Ret) Ret)
    (Gives (Ok 1)) (State [(named unknown_u, 3)] [0] [] [] [] []) /\
  Runs comparing (State [(named unknown_u, 4)] [0] [] [] [] []) (Put (Context solving (Some 1)) (Ask (Ruled equal_u_3 []) Ret) Ret)
    (Stops (Conflict tell_refused)) (State [(named unknown_u, 4)] [0] [] [] [] []) /\
  Runs comparing empty
    (Attempt (Put (Context solving (Some 1)) refuse Ret) (fun _ => Ask (InForce solving) Ret)) (Gives (Ok 0)) empty.
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------- 1.3 *)

Definition loop := 2.
Definition awaits := 3.

Definition break : prog := in_force loop (fun l => if Nat.eqb l 0 then refuse else give (pred l)).

Definition function_typed (k : nat -> prog) : prog := in_force awaits (fun a => k (if Nat.eqb a 0 then 0 else 1)).

Definition declaration : prog :=
  Put (Context awaits (Some 0))
    (put (Context awaits None) (function_typed give)
       (fun in_type => function_typed (fun body => give (10 * in_type + body))))
    Ret.

Theorem frames :
  Runs no_rule empty (Put (Context loop (Some 1)) (Put (Context loop (Some 2)) break Ret) Ret) (Gives (Ok 2)) empty /\
  Runs no_rule empty (Put (Context loop (Some 1)) (Put (Context loop None) break Ret) Ret) (Gives (Refused 0)) empty /\
  Runs no_rule empty declaration (Gives (Ok 1)) empty.
Proof. conj_split; runs. Qed.

(* --------------------------------------------------- 1.4, 1.5, 1.6 *)

Definition hook := 10.
Definition find_ := 11.
Definition write_pair := 12.
Definition table := 500.
Definition node := 600.
Definition pair_shape := 1.
Definition other_shape := 2.

Definition kernel (_ : nat -> option nat) (q : nat) : prog :=
  if Nat.eqb q hook then final_of table give
  else if Nat.eqb q write_pair then final_of node (fun n => if Nat.eqb n pair_shape then give 0 else refuse)
  else refuse.

Definition elaborator (_ : nat -> option nat) (q : nat) : prog :=
  if Nat.eqb q hook then give 1
  else if Nat.eqb q write_pair then tell node pair_shape (give 0)
  else if Nat.eqb q find_ then give 7
  else refuse.

Definition type_pair : prog := ask (Ruled write_pair []) give.

Theorem languages :
  Runs kernel (State [(named table, 0)] [0] [] [] [] []) (Ask (Ruled hook []) Ret) (Gives (Ok 0)) (State [(named table, 0)] [0] [] [] [] []) /\
  Runs elaborator empty (Ask (Ruled hook []) Ret) (Gives (Ok 1)) empty /\
  Runs elaborator empty type_pair (Gives (Ok 0)) (State [(named node, pair_shape)] [0] [] [] [] []) /\
  Runs kernel (State [(named node, other_shape)] [0] [] [] [] []) type_pair (Gives (Refused 0)) (State [(named node, other_shape)] [0] [] [] [] []) /\
  Runs kernel (State [(named node, pair_shape)] [0] [] [] [] []) type_pair (Gives (Ok 0)) (State [(named node, pair_shape)] [0] [] [] [] []) /\
  Runs kernel empty (Ask (Ruled find_ []) Ret) (Gives (Refused 0)) empty /\
  Runs elaborator empty (Ask (Ruled find_ []) Ret) (Gives (Ok 7)) empty.
Proof. conj_split; runs. Qed.

(* Group 1 of the catalogue: context that flows down a walk.

   Each theorem runs the entry's smallest case as a program of the
   model's verbs and says what it gives and leaves. What flows down is a
   context in force (`Put (Context slot value)`), read by `InForce`: it
   holds for the extent of a body, the innermost put is the one read, and
   it comes back on every exit, a failure included (`extent`, Model.v).
   An answer that read a context recorded it (`IForce` in Reuse.v), and
   `record_is_minimal` says it must: so an answer found under a mode is
   never given where the mode differs.

   - 1.1 `positions`: a position in force; a part made at one position
     and taken at another is refused; an erased position logs nothing,
     and a part may stand there twice; standing twice where counted is
     refused, by the law of a fact told once.
   - 1.2 `modes`: the mode `solving` changes the answer of the same
     question, and is restored after a failure inside. The same holds of
     every mode and guard (1.2, 2.9): one mechanism.
   - 1.3 `frames`: the innermost frame of a kind is the latest context of
     its slot; a function body hides the loops around it by putting none;
     a token for one child is put for that child and hidden from the
     others.
   - 1.4, 1.5, 1.6 `languages`: one program, run under two languages
     (two maps from questions to rules), gives each language's answer:
     the run answers a hook by a table or by yes; one text of a typing
     rule writes its node or reads the node there and refuses another
     shape; a question one language has no rule for is refused there. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Model.
From Catalogue Require Import Library.
Import ListNotations.

Definition no_rule (_ : nat) := refuse.

(* ------------------------------------------------------------- 1.1 *)

Definition position := 0.
Definition counted := 1.
Definition erased := 2.
(* Facts: where a part was made; where a counted part stands (told once:
   a second place refuses); the places a variable is used at (a set). *)
Definition made (part : nat) := 100 + part.
Definition stands (part : nat) := 200 + part.
Definition used (x : nat) := 300 + x.

(* A part is made at the position in force. Where it is counted, the use
   of its variable at its place is logged; where erased, nothing is. *)
Definition child (part x place : nat) (k : prog) : prog :=
  in_force position (fun at_ =>
    tell (made part) (told_once at_)
      (if Nat.eqb at_ (S counted) then tell (used x) (union (2 ^ place)) k else k)).

(* A part is taken where it was made, or refused. Taken where counted, it
   stands at one place. *)
Definition take (part place : nat) (k : prog) : prog :=
  in_force position (fun at_ =>
    fact (made part)
      (fun m => if Nat.eqb m (told_once at_)
                then (if Nat.eqb at_ (S erased) then k else tell (stands part) (told_once (S place)) k)
                else refuse)
      refuse).

Definition misplaced : prog :=
  Put (Context position (Some counted)) (child 1 7 0 (give 0))
    (fun _ => Put (Context position (Some erased)) (take 1 5 (give 0)) Ret).

Definition erased_twice : prog :=
  Put (Context position (Some erased)) (child 2 7 0 (take 2 5 (take 2 6 (give 0)))) Ret.

Definition counted_twice : prog :=
  Put (Context position (Some counted)) (child 3 7 1 (take 3 5 (take 3 6 (give 0)))) Ret.

Theorem positions :
  (exists s1, run by_law no_rule empty misplaced Wrong s1) /\
  run by_law no_rule empty erased_twice (Ok 0) (State [(made 2, told_once (S erased))] 0 [] [] []) /\
  (exists s1, run by_law no_rule empty counted_twice Wrong s1).
Proof. repeat split; [eexists | | eexists]; runs. Qed.

(* ------------------------------------------------------------- 1.2 *)

Definition solving := 1.
Definition unknown_u := 400.
Definition equal_u_3 := 1.

(* Equal(?u, 3): with ?u told, a comparison; with it not told, stuck,
   unless solving is in force, and then ?u is solved. *)
Definition comparing (q : nat) : prog :=
  if Nat.eqb q equal_u_3 then
    fact unknown_u (fun v => if Nat.eqb v (told_once 3) then give 1 else refuse)
      (in_force solving (fun on => if Nat.eqb on 0 then Ret (Waits unknown_u)
                                    else tell unknown_u (told_once 3) (give 1)))
  else refuse.

Theorem modes :
  run by_law comparing empty (Ask (Ruled equal_u_3) Ret) (Waits unknown_u) empty /\
  run by_law comparing empty (Put (Context solving (Some 1)) (Ask (Ruled equal_u_3) Ret) Ret)
    (Ok 1) (State [(unknown_u, told_once 3)] 0 [] [] []) /\
  run by_law comparing empty
    (Attempt (Put (Context solving (Some 1)) refuse Ret) (fun _ => Ask (InForce solving) Ret)) (Ok 0) empty.
Proof. repeat split; runs. Qed.

(* ------------------------------------------------------------- 1.3 *)

Definition loop := 2.
Definition awaits := 3.

(* A break ends the innermost loop in force, or is refused. *)
Definition break : prog := in_force loop (fun l => if Nat.eqb l 0 then refuse else give (pred l)).

(* A function typed is the body where a body is awaited. *)
Definition function_typed (k : nat -> prog) : prog := in_force awaits (fun a => k (if Nat.eqb a 0 then 0 else 1)).

(* A declaration awaits its body; its declared type is walked with nothing
   awaited, so a function in it is not the body; the next one is. *)
Definition declaration : prog :=
  Put (Context awaits (Some 0))
    (put (Context awaits None) (function_typed give)
       (fun in_type => function_typed (fun body => give (10 * in_type + body))))
    Ret.

Theorem frames :
  run by_law no_rule empty (Put (Context loop (Some 1)) (Put (Context loop (Some 2)) break Ret) Ret) (Ok 2) empty /\
  run by_law no_rule empty (Put (Context loop (Some 1)) (Put (Context loop None) break Ret) Ret) Wrong empty /\
  run by_law no_rule empty declaration (Ok 1) empty.
Proof. repeat split; runs. Qed.

(* --------------------------------------------------- 1.4, 1.5, 1.6 *)

Definition hook := 10.       (* Fact(a+1 <= b), asked of the run *)
Definition find_ := 11.     (* a search, which only the elaborator has *)
Definition write_pair := 12. (* the node at hand is a pair *)
Definition table := 500.    (* the kernel's table *)
Definition node := 600.     (* the shape of the node at hand *)
Definition pair_shape := 1.
Definition other_shape := 2.

Definition kernel (q : nat) : prog :=
  if Nat.eqb q hook then fact table give refuse
  else if Nat.eqb q write_pair then
    fact node (fun n => if Nat.eqb n (told_once pair_shape) then give 0 else refuse) refuse
  else refuse.

Definition elaborator (q : nat) : prog :=
  if Nat.eqb q hook then give 1
  else if Nat.eqb q write_pair then tell node (told_once pair_shape) (give 0)
  else if Nat.eqb q find_ then give 7
  else refuse.

(* One text of the typing rule of a pair, in both languages. *)
Definition type_pair : prog := ask (Ruled write_pair) give.

Theorem languages :
  run by_law kernel (State [(table, 0)] 0 [] [] []) (Ask (Ruled hook) Ret) (Ok 0) (State [(table, 0)] 0 [] [] []) /\
  run by_law elaborator empty (Ask (Ruled hook) Ret) (Ok 1) empty /\
  run by_law elaborator empty type_pair (Ok 0) (State [(node, told_once pair_shape)] 0 [] [] []) /\
  run by_law kernel (State [(node, told_once other_shape)] 0 [] [] []) type_pair Wrong
    (State [(node, told_once other_shape)] 0 [] [] []) /\
  run by_law kernel (State [(node, told_once pair_shape)] 0 [] [] []) type_pair (Ok 0)
    (State [(node, told_once pair_shape)] 0 [] [] []) /\
  run by_law kernel empty (Ask (Ruled find_) Ret) Wrong empty /\
  run by_law elaborator empty (Ask (Ruled find_) Ret) (Ok 7) empty.
Proof. repeat split; runs. Qed.

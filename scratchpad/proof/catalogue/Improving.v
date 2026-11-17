(* Group 3 of the catalogue: improving in place.

   A fact that improves is a fact whose join raises it (`most` here), and
   a run only adds to the log (`grows`, `told_stays_told`). A reader
   records the value it found, not only that it was told (`agrees` in
   Reuse.v compares values), so a fact that rises makes every answer that
   read the lower value stale: `record_is_minimal` for a fact.

   - 3.1 `opened_by_steps`: computing is a question, and what a
     definition has been opened to is a fact that improves: as written,
     one step, its weak head. Compared with itself it is equal as written
     and nothing is opened; compared with a number it is opened step by
     step, each step told.
   - 3.2 `least_then_final`: a kind is the least the fields allow so
     far; a reader that is not told it is final waits on its being final;
     the last constructor raises it and tells it final; the reader that
     read the lower value gives another answer at the higher one; an
     undo gives back the kind and that it was not final. Waking the
     reader when it is told final is 6.1 (Waking.v).
   - 3.3 `strongest_fact`: a+1<=b, then a+3<=b replaces it, and a+2<=b
     leaves no entry; a failed attempt gives back a+1<=b.
   - 3.4 `defined_at_the_end`: the sort of a type is the largest of its
     fields, told one by one; a question about it waits until the type
     is finished, and then answers. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Model.
From Catalogue Require Import Library.
Import ListNotations.

Definition no_rule (_ : nat) := refuse.

(* ------------------------------------------------------------- 3.1 *)

Definition name_d := 1.            (* d = a + b, with a = 1 and b = 2 *)
Definition number (n : nat) := 10 + n.
Definition opened_d := 750.        (* 1: one step (a + b); 2: its weak head (3) *)
Definition compare (x y : nat) := 100 * x + y.

Definition comparing (q : nat) : prog :=
  let x := q / 100 in let y := q mod 100 in
  if Nat.eqb x y then give 1
  else if Nat.eqb x name_d then
    tell opened_d (most 1) (tell opened_d (most 2) (give (if Nat.eqb y (number 3) then 1 else 0)))
  else give 0.

Theorem opened_by_steps :
  run by_law comparing empty (Ask (Ruled (compare name_d name_d)) Ret) (Ok 1) empty /\
  run by_law comparing empty (Ask (Ruled (compare name_d (number 3))) Ret) (Ok 1)
    (State [(opened_d, most 2); (opened_d, most 1)] 0 [] [] []) /\
  run by_law comparing empty (Ask (Ruled (compare name_d (number 4))) Ret) (Ok 0)
    (State [(opened_d, most 2); (opened_d, most 1)] 0 [] [] []).
Proof. repeat split; runs. Qed.

(* ------------------------------------------------------------- 3.2 *)

Definition kind_t := 760.
Definition final_t := 761.
Definition branches := 1.

(* A rule that branches on the kind: where the kind is final it answers by
   it; where not, it waits for it to be. *)
Definition branching (q : nat) : prog :=
  if Nat.eqb q branches then
    fact final_t (fun _ => fact kind_t (fun k => give (k / 3)) refuse) (Ret (Waits final_t))
  else refuse.

(* A reader that does not wait: it answers by the kind as it is. *)
Definition reads_kind : prog := Ask (Fact kind_t) Ret.

Definition before_last := State [(kind_t, most 1)] 0 [] [] [].
Definition last_constructor : prog := tell kind_t (most 2) (tell final_t (told_once 1) (give 0)).
Definition after_last := State [(final_t, told_once 1); (kind_t, most 2); (kind_t, most 1)] 0 [] [] [].

Theorem least_then_final :
  run by_law branching before_last (Ask (Ruled branches) Ret) (Waits final_t) before_last /\
  run by_law branching before_last last_constructor (Ok 0) after_last /\
  run by_law branching after_last (Ask (Ruled branches) Ret) (Ok 2) after_last /\
  run by_law branching before_last reads_kind (Ok (most 1)) before_last /\
  run by_law branching after_last reads_kind (Ok (most 2)) after_last /\
  run by_law branching before_last (Attempt (tell kind_t (most 2) (tell final_t (told_once 1) refuse)) (fun _ => reads_kind))
    (Ok (most 1)) before_last.
Proof. repeat split; runs. Qed.

(* ------------------------------------------------------------- 3.3 *)

Definition a_below_b := 770.       (* a + n <= b, the strongest n *)

Theorem strongest_fact :
  run by_law no_rule empty (tell a_below_b (most 1) (tell a_below_b (most 3) (tell a_below_b (most 2) (give 0))))
    (Ok 0) (State [(a_below_b, most 3); (a_below_b, most 1)] 0 [] [] []) /\
  run by_law no_rule (State [(a_below_b, most 1)] 0 [] [] [])
    (Attempt (tell a_below_b (most 3) refuse) (fun _ => Ask (Fact a_below_b) Ret))
    (Ok (most 1)) (State [(a_below_b, most 1)] 0 [] [] []).
Proof. repeat split; runs. Qed.

(* ------------------------------------------------------------- 3.4 *)

Definition sort_t := 780.
Definition finished_t := 781.
Definition at_least_u := 782.
Definition t_below_u := 1.

(* T <= U: once T is finished, U is at least the sort of T. *)
Definition sorting (q : nat) : prog :=
  if Nat.eqb q t_below_u then
    fact finished_t (fun _ => fact sort_t (fun v => tell at_least_u (most (v / 3)) (give 0)) refuse)
      (Ret (Waits finished_t))
  else refuse.

Definition fields_told : prog := tell sort_t (most 0) (tell sort_t (most 1) (give 0)).

Theorem defined_at_the_end :
  run by_law sorting empty (ask (Ruled t_below_u) give) (Waits finished_t) empty /\
  run by_law sorting empty
    (put (Bind 0) fields_told (fun _ => tell finished_t (told_once 1) (ask (Ruled t_below_u) (fun _ => Ask (Fact at_least_u) Ret))))
    (Ok (most 1))
    (State [(at_least_u, most 1); (finished_t, told_once 1); (sort_t, most 1); (sort_t, most 0)] 0 [] [] []).
Proof. repeat split; runs. Qed.

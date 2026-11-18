(* Group 3 of the catalogue: improving in place.

   A fact that improves rises by its join and may be sealed, by telling
   its final answer. Its value is read only once final (`Final`); before,
   a rule may go on once it says at least something (`AtLeast`), which
   gives nothing more (`only_final_gives_values`, DExact.v). So no answer
   ever read a value that later rose: what 3.2 calls a tainted reader
   cannot be written.

   - 3.1 `opened_by_steps`: computing is a question, and how far a
     definition was opened is a fact that rises: one step, its weak head.
     Compared with itself it is equal as written and nothing is opened;
     compared with a number it is opened step by step.
   - 3.2 `least_then_final`: a kind rises with the fields; a rule that
     branches on it waits for it to be final, as a check kept by the
     engine; one that needs only "at least" goes on; the last
     constructor seals it, and the check is woken once and passes; an
     undo gives back the kind not final.
   - 3.3 `strongest_fact`: a+1<=b, then a+3<=b replaces it, a+2<=b leaves
     no entry; a rule goes on at a+3 and waits at a+4; a failed attempt
     gives back a+1<=b.
   - 3.4 `defined_at_the_end`: the sort of a type rises with its fields
     and is sealed when the type is finished; T <= U waits until then,
     and then tells U at least the sort. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design.
From Catalogue Require Import Library.
Import ListNotations.

Definition laws (_ : nat) := Rising.
Definition Runs := runs_in laws plain.
Definition no_rule (_ : nat -> option nat) (_ : nat) := refuse.

(* ------------------------------------------------------------- 3.1 *)

Definition name_d := 1.
Definition number (n : nat) := 10 + n.
Definition opened_d := 750.
Definition compare (x y : nat) := 100 * x + y.

Definition comparing (_ : nat -> option nat) (q : nat) : prog :=
  let x := q / 100 in let y := q mod 100 in
  if Nat.eqb x y then give 1
  else if Nat.eqb x name_d then
    tell opened_d (rising 1) (tell opened_d (rising 2) (give (if Nat.eqb y (number 3) then 1 else 0)))
  else give 0.

Theorem opened_by_steps :
  Runs comparing empty (Ask (Ruled (compare name_d name_d) []) Ret) (Gives (Ok 1)) empty /\
  Runs comparing empty (Ask (Ruled (compare name_d (number 3)) []) Ret) (Gives (Ok 1))
    (State [(named opened_d, rising 2); (named opened_d, rising 1)] [0] [] [] [] []) /\
  Runs comparing empty (Ask (Ruled (compare name_d (number 4)) []) Ret) (Gives (Ok 0))
    (State [(named opened_d, rising 2); (named opened_d, rising 1)] [0] [] [] [] []).
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------- 3.2 *)

Definition kind_t := 760.
Definition branches := 1.

Definition branching (_ : nat -> option nat) (q : nat) : prog :=
  if Nat.eqb q branches then final_of kind_t (fun k => give (k / 2)) else refuse.

Definition before_last := State [(named kind_t, rising 1)] [0] [] [] [] [].
Definition last_constructor : prog := tell kind_t (rising_final 2) (give 0).

Theorem least_then_final :
  Runs branching before_last (Ask (Ruled branches []) Ret) (Stops (Waits (named kind_t))) before_last /\
  Runs branching before_last (at_least kind_t (rising 1) (give 0)) (Gives (Ok 0)) before_last /\
  Runs branching before_last (Check branches [] 2 ( last_constructor)) (Gives (Ok 0))
    (State [(named kind_t, rising_final 2); (named kind_t, rising 1)] [0] [] [] [] []) /\
  Runs branching before_last (Attempt (tell kind_t (rising_final 2) refuse) (fun _ => Ask (Ruled branches []) Ret))
    (Stops (Waits (named kind_t))) before_last.
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------- 3.3 *)

Definition a_below_b := 770.

Theorem strongest_fact :
  Runs no_rule empty (tell a_below_b (rising 1) (tell a_below_b (rising 3) (tell a_below_b (rising 2)
      (at_least a_below_b (rising 3) (give 0)))))
    (Gives (Ok 0)) (State [(named a_below_b, rising 3); (named a_below_b, rising 1)] [0] [] [] [] []) /\
  Runs no_rule (State [(named a_below_b, rising 3)] [0] [] [] [] []) (at_least a_below_b (rising 4) (give 0))
    (Stops (Waits (named a_below_b))) (State [(named a_below_b, rising 3)] [0] [] [] [] []) /\
  Runs no_rule (State [(named a_below_b, rising 1)] [0] [] [] [] [])
    (Attempt (tell a_below_b (rising 3) refuse) (fun _ => at_least a_below_b (rising 3) (give 0)))
    (Stops (Waits (named a_below_b))) (State [(named a_below_b, rising 1)] [0] [] [] [] []).
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------- 3.4 *)

Definition sort_t := 780.
Definition at_least_u := 782.
Definition t_below_u := 1.

Definition sorting (_ : nat -> option nat) (q : nat) : prog :=
  if Nat.eqb q t_below_u then final_of sort_t (fun v => tell at_least_u (rising (v / 2)) (give 0)) else refuse.

Theorem defined_at_the_end :
  Runs sorting empty (tell sort_t (rising 0) (ask (Ruled t_below_u []) give)) (Stops (Waits (named sort_t)))
    (State [(named sort_t, rising 0)] [0] [] [] [] []) /\
  Runs sorting empty
    (tell sort_t (rising 0) (tell sort_t (rising 1) (tell sort_t (rising_final 1)
       (ask (Ruled t_below_u []) (fun _ => at_least at_least_u (rising 1) (give 0))))))
    (Gives (Ok 0))
    (State [(named at_least_u, rising 1); (named sort_t, rising_final 1); (named sort_t, rising 1); (named sort_t, rising 0)] [0] [] [] [] []).
Proof. conj_split; runs. Qed.

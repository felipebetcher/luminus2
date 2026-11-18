(* Group 9 of the catalogue: search and evidence.

   A search ends in a certificate, and a check reads it by lookups: each
   is a rule reading final facts, with nothing the engine adds.

   - 9.1 `certificate_checked`: a table of ranks with a=0, b=0 and the
     fact a+1<=b is refused; with b=1 it is accepted.
   - 9.2 `every_part_read`: a decided term carries three hypotheses; each
     hypothesis read answers that it was; a proof that read two of them
     is refused, carrying the one unread; one that read all three passes.
   - 9.3 `same_reading`: a reading is one question with one rule, which
     both languages share: it gives the elaborator and the kernel the
     same answer, and they differ elsewhere. A member being checked is
     read by its definition, by a context in force that excludes it.
   - 9.4 `tokens_split`: one token Access(p, 1) and two requests of ½,
     answered jointly by one rule in a stated order: the token is split
     once and each request takes a half; a third request is refused.
   - 9.5 `deciders_exchange`: congruence finds a == b+1 from
     Equal(.Some(a), .Some(b+1)); arithmetic then proves a - b == 1; they
     go round until nothing new is found, the rule's own loop. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design.
From Catalogue Require Import Library.
Import ListNotations.

Definition laws (_ : nat) := Once.
Definition Runs := runs_in laws plain.
Definition no_rule (_ : nat -> option nat) (_ : nat) := refuse.

(* ------------------------------------------------------------- 9.1 *)

Definition rank_a := 400.
Definition rank_b := 401.
Definition a_below_b := 402.

Definition check_table : prog :=
  final_of rank_a (fun ra => final_of rank_b (fun rb => final_of a_below_b (fun n =>
    if Nat.leb (ra + n) rb then give 0 else refuse))).

Theorem certificate_checked :
  Runs no_rule (State [(named a_below_b, 1); (named rank_b, 0); (named rank_a, 0)] [0] [] [] [] []) check_table (Gives (Refused 0))
    (State [(named a_below_b, 1); (named rank_b, 0); (named rank_a, 0)] [0] [] [] [] []) /\
  Runs no_rule (State [(named a_below_b, 1); (named rank_b, 1); (named rank_a, 0)] [0] [] [] [] []) check_table (Gives (Ok 0))
    (State [(named a_below_b, 1); (named rank_b, 1); (named rank_a, 0)] [0] [] [] [] []).
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------- 9.2 *)

Definition hypotheses (_ : nat -> option nat) (i : nat) : prog := give (member i).

Fixpoint proof (used : list nat) (read_so_far : nat) : prog :=
  match used with
  | [] => let unread := filter (fun i => negb (existsb (Nat.eqb i) (members read_so_far))) [1; 2; 3] in
          match unread with [] => give 0 | i :: _ => Ret (Refused i) end
  | i :: rest => ask (Ruled i []) (fun r => proof rest (Nat.lor read_so_far r))
  end.

Theorem every_part_read :
  Runs hypotheses empty (proof [1; 2] 0) (Gives (Refused 3)) empty /\
  Runs hypotheses empty (proof [1; 2; 3] 0) (Gives (Ok 0)) empty.
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------- 9.3 *)

Definition reading := 1.
Definition find_ := 2.
Definition excluded := 8.
Definition definition_m := 420.
Definition statement_m := 3.

Definition shared : prog :=
  in_force excluded (fun e => if Nat.eqb e (S statement_m) then final_of definition_m give else give 5).

Definition elaborator (_ : nat -> option nat) (q : nat) : prog :=
  if Nat.eqb q reading then shared else if Nat.eqb q find_ then give 7 else refuse.
Definition kernel (_ : nat -> option nat) (q : nat) : prog :=
  if Nat.eqb q reading then shared else refuse.

Theorem same_reading :
  Runs elaborator empty (Ask (Ruled reading []) Ret) (Gives (Ok 5)) empty /\
  Runs kernel empty (Ask (Ruled reading []) Ret) (Gives (Ok 5)) empty /\
  Runs kernel (State [(named definition_m, 6)] [0] [] [] [] [])
    (Put (Context excluded (Some statement_m)) (Ask (Ruled reading []) Ret) Ret) (Gives (Ok 6))
    (State [(named definition_m, 6)] [0] [] [] [] []) /\
  Runs kernel empty (Ask (Ruled find_ []) Ret) (Gives (Refused 0)) empty.
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------- 9.4 *)

Definition whole_token := 430.   (* Access(p, 1): 2 halves *)
Definition taken (request : nat) := 431 + request.

Definition answer_requests (n : nat) : prog :=
  final_of whole_token (fun halves =>
    if Nat.ltb halves n then refuse
    else each (seq 1 n) (fun r next => tell (taken r) 1 next) (give 0)).

Theorem tokens_split :
  Runs no_rule (State [(named whole_token, 2)] [0] [] [] [] []) (answer_requests 2) (Gives (Ok 0))
    (State [(named (taken 2), 1); (named (taken 1), 1); (named whole_token, 2)] [0] [] [] [] []) /\
  Runs no_rule (State [(named whole_token, 2)] [0] [] [] [] []) (answer_requests 3) (Gives (Refused 0))
    (State [(named whole_token, 2)] [0] [] [] [] []).
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------- 9.5 *)

Definition congruence (known : list nat) : list nat := if existsb (Nat.eqb 1) known then known else 1 :: known.
Definition arithmetic (known : list nat) : bool := existsb (Nat.eqb 1) known.

Fixpoint exchange (n : nat) (known : list nat) : prog :=
  match n with
  | 0 => refuse
  | S n => if arithmetic known then give 1
           else let more := congruence known in
                if Nat.eqb (length more) (length known) then give 0 else exchange n more
  end.

Theorem deciders_exchange : Runs no_rule empty (exchange 3 []) (Gives (Ok 1)) empty.
Proof. runs. Qed.

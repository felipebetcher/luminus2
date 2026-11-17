(* Group 9 of the catalogue: search and evidence.

   A search ends in a certificate, and a check reads it by lookups: each
   is a rule reading facts, with nothing the engine adds.

   - 9.1 `certificate_checked`: a table of ranks with a=0, b=0 and the
     fact a+1<=b is refused; with b=1 it is accepted.
   - 9.2 `every_part_read`: a decided term carries three hypotheses; a
     proof that reads two of them is refused (a part unread); one that
     reads all three passes. The check is read once the proof's walk has
     ended.
   - 9.3 `same_reading`: a reading is one question with one rule, which
     both languages share: it gives the elaborator and the kernel the
     same answer, and they differ elsewhere. A member being checked is
     read by its definition, by a context in force that excludes it.
   - 9.4 `tokens_split`: one token Access(p, 1) and two requests of ½,
     answered jointly by one rule in a stated order: the token is split
     once and each request takes a half; a third request is refused.
   - 9.5 `deciders_exchange`: congruence finds a == b+1 from
     Equal(.Some(a), .Some(b+1)); arithmetic then proves a - b == 1; they
     go round until nothing new is found. The exchange is the rule's own
     loop over what each decider found. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Model.
From Catalogue Require Import Library.
Import ListNotations.

Definition no_rule (_ : nat) := refuse.

(* ------------------------------------------------------------- 9.1 *)

Definition rank_a := 400.
Definition rank_b := 401.
Definition a_below_b := 402.     (* a + n <= b *)

Definition check_table : prog :=
  fact rank_a (fun ra => fact rank_b (fun rb => fact a_below_b (fun n =>
    if Nat.leb (ra / 3 + n / 3) (rb / 3) then give 0 else refuse) refuse) refuse) refuse.

Theorem certificate_checked :
  run by_law no_rule (State [(a_below_b, most 1); (rank_b, told_once 0); (rank_a, told_once 0)] 0 [] [] []) check_table Wrong
    (State [(a_below_b, most 1); (rank_b, told_once 0); (rank_a, told_once 0)] 0 [] [] []) /\
  run by_law no_rule (State [(a_below_b, most 1); (rank_b, told_once 1); (rank_a, told_once 0)] 0 [] [] []) check_table (Ok 0)
    (State [(a_below_b, most 1); (rank_b, told_once 1); (rank_a, told_once 0)] 0 [] [] []).
Proof. split; runs. Qed.

(* ------------------------------------------------------------- 9.2 *)

Definition hypothesis (i : nat) := i.
Definition read_ (i : nat) := 410 + i.

(* Reading a hypothesis tells that it was read. *)
Definition hypotheses (q : nat) : prog := tell (read_ q) (told_once 1) (give 0).

Definition decided (used : list nat) : prog :=
  each used (fun i next => ask (Ruled (hypothesis i)) (fun _ => next))
    (each [1; 2; 3] (fun i next => fact (read_ i) (fun _ => next) refuse) (give 0)).

Theorem every_part_read :
  (exists s1, run by_law hypotheses empty (decided [1; 2]) Wrong s1) /\
  (exists s1, run by_law hypotheses empty (decided [1; 2; 3]) (Ok 0) s1).
Proof. split; eexists; runs. Qed.

(* ------------------------------------------------------------- 9.3 *)

Definition reading := 1.
Definition find_ := 2.
Definition excluded := 8.
Definition definition_m := 420.
Definition statement_m := 3.

(* The reading of a hole: a member excluded is read by its definition,
   others by their statement. *)
Definition shared (q : nat) : prog :=
  in_force excluded (fun e => if Nat.eqb e (S statement_m) then fact definition_m give refuse else give 5).

Definition elaborator (q : nat) : prog :=
  if Nat.eqb q reading then shared q else if Nat.eqb q find_ then give 7 else refuse.
Definition kernel (q : nat) : prog :=
  if Nat.eqb q reading then shared q else refuse.

Theorem same_reading :
  run by_law elaborator empty (Ask (Ruled reading) Ret) (Ok 5) empty /\
  run by_law kernel empty (Ask (Ruled reading) Ret) (Ok 5) empty /\
  run by_law kernel (State [(definition_m, 6)] 0 [] [] [])
    (Put (Context excluded (Some statement_m)) (Ask (Ruled reading) Ret) Ret) (Ok 6) (State [(definition_m, 6)] 0 [] [] []) /\
  run by_law kernel empty (Ask (Ruled find_) Ret) Wrong empty.
Proof. repeat split; runs. Qed.

(* ------------------------------------------------------------- 9.4 *)

Definition whole_token := 430.   (* Access(p, 1): told 2 halves *)
Definition taken (request : nat) := 431 + request.

(* The requests of one call, each of a half, answered in order: the token
   is split into halves, and each request takes one while one is left. *)
Definition answer_requests (n : nat) : prog :=
  fact whole_token (fun halves =>
    if Nat.ltb (halves / 3) n then refuse
    else each (seq 1 n) (fun r next => tell (taken r) (told_once 1) next) (give 0)) refuse.

Theorem tokens_split :
  run by_law no_rule (State [(whole_token, told_once 2)] 0 [] [] []) (answer_requests 2) (Ok 0)
    (State [(taken 2, told_once 1); (taken 1, told_once 1); (whole_token, told_once 2)] 0 [] [] []) /\
  run by_law no_rule (State [(whole_token, told_once 2)] 0 [] [] []) (answer_requests 3) Wrong
    (State [(whole_token, told_once 2)] 0 [] [] []).
Proof. split; runs. Qed.

(* ------------------------------------------------------------- 9.5 *)

(* What the deciders know: a list of equations a - b = n. Congruence
   adds a == b+1 from Equal(.Some(a), .Some(b+1)); arithmetic proves the
   goal a - b == 1 from what is known. *)
Definition congruence (known : list nat) : list nat := if existsb (Nat.eqb 1) known then known else 1 :: known.
Definition arithmetic (known : list nat) : bool := existsb (Nat.eqb 1) known.

Fixpoint exchange (n : nat) (known : list nat) : prog :=
  match n with
  | 0 => refuse
  | S n => if arithmetic known then give 1
           else let more := congruence known in
                if Nat.eqb (length more) (length known) then give 0 else exchange n more
  end.

Theorem deciders_exchange :
  run by_law no_rule empty (exchange 3 []) (Ok 1) empty.
Proof. runs. Qed.

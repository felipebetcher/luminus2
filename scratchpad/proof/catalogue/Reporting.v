(* Group 12 of the catalogue: reporting.

   A refusal carries data (`Refused carried`, Design.v): the question's
   own, or the engine's reason. A diagnostic that is not a refusal is a
   fact told, keyed by its place and code.

   - 12.1 `refusal_is_data`: a comparison refuses carrying its place and
     both types; the driver reports them. The engine's own refusals carry
     their own reasons: a level past the scope, a question that asks
     itself and assumes nothing.
   - 12.2 `reported_once`: a part reached on two paths, and asked again,
     tells its diagnostic each time, and it is one entry.
   - 12.3 `blame_by_phase`: what a stuck read is blamed as reads the
     phase in force: a fault while waiting is still possible, "cannot
     infer" once finishing; a hole's failure is said in the words of what
     parked it, which its question names. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design.
From Catalogue Require Import Library.
Import ListNotations.

Definition diagnostics := 520.
Definition laws (f : nat) := if Nat.eqb f diagnostics then Collection else Once.
Definition Runs := runs_in laws plain.

(* ------------------------------------------------------------ 12.1 *)

Definition comparison := 2.
Definition reported := 850.
Definition place := 4.
Definition nat_type := 7.
Definition bool_type := 8.

Definition comparing (_ : nat -> option nat) (q : nat) : prog :=
  if Nat.eqb q comparison then Ret (Refused (100 * place + 10 * nat_type + bool_type)) else refuse.

Definition driver : prog :=
  Attempt (Ask (Ruled comparison []) Ret) (fun r => match r with
    | Refused why => tell reported why (give 0)
    | Ok _ => give 1
    end).

Theorem refusal_is_data :
  Runs comparing empty driver (Gives (Ok 0)) (State [(named reported, 478)] [0] [] [] [] []) /\
  Runs comparing empty (Ask (TypeAt 0) Ret) (Gives (Refused no_entry)) empty /\
  Runs (fun _ q => Ask (Ruled q []) Ret) empty (Ask (Ruled 5 []) Ret) (Gives (Refused asks_itself)) empty.
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------ 12.2 *)

Definition the_part := 1.

Definition reporting (_ : nat -> option nat) (q : nat) : prog :=
  if Nat.eqb q the_part then tell diagnostics (member 3) (give 0) else refuse.

Theorem reported_once :
  Runs reporting empty
    (Put (Bind 0) (Ask (Ruled the_part []) Ret) (fun _ => Put (Bind 1) (Ask (Ruled the_part []) Ret) (fun _ => Ask (Ruled the_part []) Ret)))
    (Gives (Ok 0)) (State [(named diagnostics, member 3)] [0] [] [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------ 12.3 *)

Definition phase := 3.
Definition finishing := 1.
Definition fault := 1.
Definition cannot_infer := 2.
Definition literal_code := 3.
Definition blamed := 530.

Definition blame_stuck : prog :=
  in_force phase (fun p => tell blamed (if Nat.eqb p (S finishing) then cannot_infer else fault) (give 0)).

Definition hole_fails (parked_by : nat) : prog :=
  tell blamed (if Nat.eqb parked_by literal_code then literal_code else cannot_infer) (give 0).

Theorem blame_by_phase :
  Runs (fun _ _ => refuse) empty blame_stuck (Gives (Ok 0)) (State [(named blamed, fault)] [0] [] [] [] []) /\
  Runs (fun _ _ => refuse) empty (Put (Context phase (Some finishing)) blame_stuck Ret) (Gives (Ok 0))
    (State [(named blamed, cannot_infer)] [0] [] [] [] []) /\
  Runs (fun _ _ => refuse) empty (hole_fails literal_code) (Gives (Ok 0)) (State [(named blamed, literal_code)] [0] [] [] [] []).
Proof. conj_split; runs. Qed.

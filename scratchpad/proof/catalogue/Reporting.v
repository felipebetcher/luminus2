(* Group 12 of the catalogue: reporting.

   A diagnostic is a fact told, keyed by its place and code, improved by
   union. 12.1 (a refusal carries data) is in Refusals.v.

   - 12.2 `reported_once`: a part reached on two paths, and asked again,
     tells its diagnostic each time, and it is one entry.
   - 12.3 `blame_by_phase`: what a stuck read is blamed as reads the
     phase in force: a fault while waiting is still possible, "cannot
     infer" once finishing; a hole's failure is said in the words of
     what parked it, which its check's id names. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Model.
From Catalogue Require Import Library.
Import ListNotations.

(* ------------------------------------------------------------ 12.2 *)

Definition diagnostics := 520.
Definition the_part := 1.

Definition reporting (q : nat) : prog :=
  if Nat.eqb q the_part then tell diagnostics (union (2 ^ 3)) (give 0) else refuse.

Theorem reported_once :
  run by_law reporting empty
    (Put (Bind 0) (Ask (Ruled the_part) Ret) (fun _ => Put (Bind 1) (Ask (Ruled the_part) Ret) (fun _ => Ask (Ruled the_part) Ret)))
    (Ok 0) (State [(diagnostics, union 8)] 0 [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------ 12.3 *)

Definition phase := 3.
Definition finishing := 1.
Definition fault := 1.
Definition cannot_infer := 2.
Definition literal_code := 3.
Definition blamed := 530.

Definition blame_stuck : prog :=
  in_force phase (fun p => tell blamed (told_once (if Nat.eqb p (S finishing) then cannot_infer else fault)) (give 0)).

(* A hole parked by a literal fails in the literal's words. *)
Definition hole_fails (parked_by : nat) : prog :=
  tell blamed (told_once (if Nat.eqb parked_by literal_code then literal_code else cannot_infer)) (give 0).

Theorem blame_by_phase :
  run by_law (fun _ => refuse) empty blame_stuck (Ok 0) (State [(blamed, told_once fault)] 0 [] [] []) /\
  run by_law (fun _ => refuse) empty (Put (Context phase (Some finishing)) blame_stuck Ret) (Ok 0)
    (State [(blamed, told_once cannot_infer)] 0 [] [] []) /\
  run by_law (fun _ => refuse) empty (hole_fails literal_code) (Ok 0) (State [(blamed, told_once literal_code)] 0 [] [] []).
Proof. repeat split; runs. Qed.

(* Group 12 of the catalogue: reporting.

   A refusal carries data (`Refused carried`, Design.v): the question's
   own, or the engine's reason. A conflict is a stop that carries what
   was refused. A diagnostic travels up in the answers of the parts, and
   the block tells what they gave.

   - 12.1 `refusal_is_data`: a comparison refuses carrying its place and
     both types; the driver reports them. The engine's own refusals carry
     their own reasons: a level past the scope, a question that asks
     itself and assumes nothing.
   - 12.2 `reported_once`: a part reached on two paths, and asked again,
     answers its diagnostic each time; the block joins what its parts
     gave and tells it, one entry. Asked inside an attempt, the part's
     answer leaves the attempt the same way; a part that told the
     diagnostic itself from inside the attempt would be refused, since
     the block's facts are told in its try only.
   - `conflict_names_both_tells`: two tells of one fact told once, in
     either order: the work stops in conflict, and the report reads from
     the stop the fact, the value refused and its place, and from the
     store at the stop the value that stands.
   - 12.3 `blame_by_phase`: what a stuck read is blamed as reads the
     phase in force: a fault while waiting is still possible, "cannot
     infer" once finishing; a hole's failure is said in the words of what
     parked it, which its question names. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design.
From Catalogue Require Import Library.
Import ListNotations.

Definition diagnostics := 20.
Definition laws (f : nat) := if Nat.eqb f diagnostics then Collection else Once.
Definition Runs rule s p o t := block_runs laws plain no_cells rule p s o t.

(* ------------------------------------------------------------ 12.1 *)

Definition comparison := 2.
Definition reported := 50.
Definition place := 4.
Definition nat_type := 7.
Definition bool_type := 8.

Definition comparing (q : nat) : prog :=
  if Nat.eqb q comparison then Ret (Refused (100 * place + 10 * nat_type + bool_type)) else refuse.

Definition driver : prog :=
  Attempt (Ask (Ruled comparison []) Ret) (fun r => match r with
    | Refused why => tell reported why (give 0)
    | Ok _ => give 1
    end).

Theorem refusal_is_data :
  Runs comparing empty driver (Gives (Ok 0)) (State [(named reported, 478)] [0] [] [] [] [] []) /\
  Runs comparing empty (Ask (TypeAt 0) Ret) (Gives (Refused no_entry)) empty /\
  Runs (fun q => Ask (Ruled q []) Ret) empty (Ask (Ruled 5 []) Ret) (Gives (Refused asks_itself)) empty.
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------ 12.2 *)

Definition the_part := 1.
Definition telling_part := 2.

Definition reporting (q : nat) : prog :=
  if Nat.eqb q the_part then give (member 3)
  else if Nat.eqb q telling_part then tell diagnostics (member 3) (give 0)
  else refuse.

Definition gathered : prog :=
  put (Bind 0) (ask (Ruled the_part []) give) (fun a =>
  put (Bind 1) (ask (Ruled the_part []) give) (fun b =>
  ask (Ruled the_part []) (fun c => tell diagnostics (Nat.lor a (Nat.lor b c)) (give 0)))).

Theorem reported_once :
  Runs reporting empty gathered (Gives (Ok 0)) (with_facts [(named diagnostics, member 3)]) /\
  Runs reporting empty (Attempt (ask (Ruled the_part []) give) (on_ok (fun d => tell diagnostics d (give 0))))
    (Gives (Ok 0)) (with_facts [(named diagnostics, member 3)]) /\
  Runs reporting empty (Attempt (ask (Ruled telling_part []) give) Ret) (Gives (Refused conflicted)) empty.
Proof. conj_split; runs. Qed.

(* ------------------------------------------------- what a conflict names *)

(* What the report reads at a conflict: the fact, the value that stands
   in the store, the value refused, and its place. *)
Definition report (o : outcome) (s1 : state) : option (nat * option nat * nat * list nat) :=
  match o with Stops (Conflict f v p) => Some (f, find (facts s1) f, v, p) | _ => None end.

Definition told_twice (first second : nat) : prog :=
  tell 1 first (ask (NewCell Name) (fun _ => ask (NewCell Name) (fun _ => tell 1 second (give 0)))).

Definition Reports work r :=
  exists o s1, run (improve_by laws) (final_by laws) no_cells (in_block work (fun _ => refuse)) plain (framed_block empty) work o s1 /\
               report o s1 = Some r.

Theorem conflict_names_both_tells :
  Reports (told_twice 5 6) (named 1, Some 5, 6, [3; 0]) /\
  Reports (told_twice 6 5) (named 1, Some 6, 5, [3; 0]).
Proof. split; do 2 eexists; split; [run_now | vm_compute; reflexivity | run_now | vm_compute; reflexivity]. Qed.

(* ------------------------------------------------------------ 12.3 *)

Definition phase := 3.
Definition finishing := 1.
Definition fault := 1.
Definition cannot_infer := 2.
Definition literal_code := 3.
Definition blamed := 30.

Definition blame_stuck : prog :=
  in_force phase (fun p => tell blamed (if Nat.eqb p (S finishing) then cannot_infer else fault) (give 0)).

Definition hole_fails (parked_by : nat) : prog :=
  tell blamed (if Nat.eqb parked_by literal_code then literal_code else cannot_infer) (give 0).

Theorem blame_by_phase :
  Runs (fun _ => refuse) empty blame_stuck (Gives (Ok 0)) (State [(named blamed, fault)] [0] [] [] [] [] []) /\
  Runs (fun _ => refuse) empty (Put (Context phase (Some finishing)) blame_stuck Ret) (Gives (Ok 0))
    (State [(named blamed, cannot_infer)] [0] [] [] [] [] []) /\
  Runs (fun _ => refuse) empty (hole_fails literal_code) (Gives (Ok 0)) (State [(named blamed, literal_code)] [0] [] [] [] [] []).
Proof. conj_split; runs. Qed.

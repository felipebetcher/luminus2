(* Diagnostics: what leaves when a block is refused.

   A refusal carries data (`Refused carried`). A diagnostic must be able
   to name a reason with its data, the place of the part that refused,
   a second place, and say a warning without refusing. Places are not in
   terms (Intake.v): they are in force, put by the walk.

   - `second_place`: a linear variable left unused is refused naming the
     place where the path ends and the place where the variable was bound:
     the walk puts the place of each binder in force for its extent, in a
     slot of its level, and the refusal reads both.
   - `warning_is_not_a_refusal`: a warning is part of an answer, never
     a refusal: carried in a part's answer, it reaches the block, which
     tells it. Told by the part from inside an attempt, it is refused,
     since a block's facts are told in its try only.
   - `waking_stops_at_the_first_refusal`: one tell wakes two checks kept
     at two places, and both would refuse. Waking stops at the first that
     refuses, the one kept last: the conflict names that check, its
     answer and its place, and the other is not run.
   - `conflict_names_both_tells`: two checks woken by one tell each tell
     a fact, and their values conflict. In both orders of keeping, the
     work stops in conflict naming the fact, the value refused and the
     place of its tell, and the value that stands is in the store at the
     stop: both tells are named.

   What the design gives, beyond "a refusal carries data": the place in
   force (a convention of the walk, no new part); a conflict that carries
   the data of what was refused, so that a report names both tells. What
   it does not give: a refused block's question answers the fixed
   `Refused conflicted`, and keeps none of these data (Reporting.v in
   ../catalogue, `conflict_names_both_tells`). In the typed design, a
   refusal type a question declares, rich enough for a reason, its data,
   and its places. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design Library.
Import ListNotations.

Definition laws (_ : nat) := Once.
Definition Runs rule s p o t := block_runs laws plain no_cells rule p s o t.
Definition no_rule (_ : nat) := refuse.

Definition place := 20.
Definition binder_place (level : nat) := 30 + level.
Definition unknown_a := 60.
Definition warned := 61.

(* ------------------------------------------------------- second place *)

(* At the end of a path, x at level 0 was not used: refused with the place
   where the path ends and where x was bound. *)
Definition unused_x : prog :=
  in_force place (fun here => in_force (binder_place 0) (fun bound => Ret (Refused (100 * here + bound)))).

Definition walk : prog :=
  Put (Context (binder_place 0) (Some 3)) (Put (Bind 0) (Put (Context place (Some 8)) unused_x Ret) Ret) Ret.

Theorem second_place :
  Runs no_rule empty walk (Gives (Refused (100 * S 8 + S 3))) empty.
Proof. runs. Qed.

(* ------------------------------------------------------------ warnings *)

Theorem warning_is_not_a_refusal :
  Runs no_rule empty (Attempt (give 1) (on_ok (fun w => tell warned w (give 0)))) (Gives (Ok 0)) (with_facts [(named warned, 1)]) /\
  Runs no_rule empty (Attempt (tell warned 1 (give 0)) Ret) (Gives (Refused conflicted)) empty.
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------ waking *)

(* Two comparisons kept at two places in force, both waiting on ?a; ?a
   told 2 refuses both. *)
Definition two_comparisons (q : nat) : prog :=
  match q with
  | 1 | 2 => final_of unknown_a (fun v => if Nat.eqb v 1 then give 0 else refuse)
  | _ => refuse
  end.

Definition kept_at_two_places : prog :=
  Put (Context place (Some 3)) (Check 1 [] 0 (give 0)) (fun _ =>
  Put (Context place (Some 5)) (Check 2 [] 0 (give 0)) (fun _ => tell unknown_a 2 (give 0))).

(* The block's work, run from the block's frame: what a report reads at
   the stop. *)
Definition Reports rule work r :=
  exists o s1, run (improve_by laws) (final_by laws) no_cells (in_block work rule) plain (framed_block empty) work o s1 /\
               conflict_report o s1 = Some r.
Ltac reports := do 2 eexists; split; [run_now | vm_compute; reflexivity].

Theorem waking_stops_at_the_first_refusal :
  Reports two_comparisons kept_at_two_places (2, None, 0, [2; 0]).
Proof. reports. Qed.

(* ------------------------------------------------- both tells named *)

(* Two checks, both waiting on ?a; each tells g its own number. *)
Definition g := 62.

Definition conflicting (q : nat) : prog :=
  match q with
  | 1 | 2 => final_of unknown_a (fun _ => tell g q (give 0))
  | _ => refuse
  end.

Definition kept_in_order (first second : nat) : prog :=
  Check first [] 0 (Check second [] 0 (tell unknown_a 1 (give 0))).

Theorem conflict_names_both_tells :
  Reports conflicting (kept_in_order 1 2) (named g, Some 2, 1, [0; 1; 0]) /\
  Reports conflicting (kept_in_order 2 1) (named g, Some 1, 2, [0; 1; 0]).
Proof. split; reports. Qed.

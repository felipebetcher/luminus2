(* Diagnostics: what leaves when a block is refused.

   A refusal carries data (`Refused carried`). A diagnostic must be able
   to name a reason with its data, the place of the part that refused,
   a second place, and say a warning without refusing. Places are not in
   terms (Intake.v): they are in force, put by the walk.

   - `second_place`: a linear variable left unused is refused naming the
     place where the path ends and the place where the variable was bound:
     the walk puts the place of each binder in force for its extent, in a
     slot of its level, and the refusal reads both.
   - `warning_is_not_a_refusal`: a warning told by a part that is then
     taken back is gone with it; carried in the part's answer, it reaches
     the end. A warning is part of an answer, never a refusal.
   - `waking_keeps_every_refusal`: one tell wakes two checks kept at two
     places, and both refuse; the tell is refused with the data of both,
     joined by union (`worse`), so no diagnostic is lost.

   - `blame_follows_the_order`: two checks woken by one tell each tell a
     fact, and their values conflict; whichever is told second is refused,
     with its own place. In the two orders of waking the design allows,
     the verdict is the same and the place blamed is not. A refusal of a
     tell by its join is about two tells, so a diagnostic that names one
     follows the order. `blame_naming_both_is_order_free`: one that names
     both, the place of the tell that stands (told beside the fact, keyed
     by the value told) and the place of the tell refused, is the same in
     every order; it needs nothing new of the design, only that a tell
     says where it was made beside what it tells.

   What the design owes, beyond "a refusal carries data": the place in
   force (a convention of the walk, no new part); the data of the
   refusals one waking meets joined so that none is lost (union, in the
   design); a tell that says where it was made beside what it tells, so a
   refusal by the join names both tells and the place blamed does not
   follow the order of waking (a convention of the rules); and, in the
   typed design, a refusal type a question declares, rich enough for a
   reason, its data, and its places. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design Library.
Import ListNotations.

Definition laws (_ : nat) := Once.
Definition Runs := runs_in laws plain.

Definition place := 20.
Definition binder_place (level : nat) := 30 + level.
Definition unknown_a := 600.
Definition warned := 610.

(* ------------------------------------------------------- second place *)

(* At the end of a path, x at level 0 was not used: refused with the place
   where the path ends and where x was bound. *)
Definition unused_x : prog :=
  in_force place (fun here => in_force (binder_place 0) (fun bound => Ret (Refused (100 * here + bound)))).

Definition walk : prog :=
  Put (Context (binder_place 0) (Some 3)) (Put (Bind 0) (Put (Context place (Some 8)) unused_x Ret) Ret) Ret.

Theorem second_place :
  Runs (fun _ _ => refuse) empty walk (Gives (Refused (100 * S 8 + S 3))) empty.
Proof. runs. Qed.

(* ------------------------------------------------------------ warnings *)

Definition part_warns_then_fails : prog := tell warned 1 refuse.
Definition part_warns_in_answer : prog := give 1.

Theorem warning_is_not_a_refusal :
  Runs (fun _ _ => refuse) empty (Attempt part_warns_then_fails (fun _ => give 0)) (Gives (Ok 0)) empty /\
  Runs (fun _ _ => refuse) empty (Attempt part_warns_in_answer (fun r => match r with Ok w => give w | _ => give 0 end))
    (Gives (Ok 1)) empty.
Proof. split; runs. Qed.

(* ------------------------------------------------------------ waking *)

(* Two comparisons kept at places 3 and 5, both waiting on ?a; ?a told 2
   refuses both, each with its own place, as bits: 2^3 and 2^5. *)
Definition two_comparisons (_ : nat -> option nat) (q : nat) : prog :=
  match q with
  | 1 | 2 => final_of unknown_a (fun v => if Nat.eqb v 1 then give 0 else in_force place (fun p => Ret (Refused (2 ^ pred p))))
  | _ => refuse
  end.

Definition kept_at_two_places : prog :=
  Put (Context place (Some 3)) (Check 1 0 Ret) (fun _ =>
  Put (Context place (Some 5)) (Check 2 0 Ret) (fun _ =>
  Tell unknown_a 2 Ret)).

Theorem waking_keeps_every_refusal :
  Runs two_comparisons empty kept_at_two_places (Gives (Refused (2 ^ 3 + 2 ^ 5))) (State [(unknown_a, 2)] 0 [] [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------- blame and the order *)

(* Two checks kept at places 3 and 5, each telling g a value of its own
   when ?a is told. The two values conflict: whichever is told second is
   refused, with its own place. Kept in one order or the other, which the
   design leaves free, the verdict is the same, a refusal, and the place
   it names is not. *)
Definition g := 620.

Definition conflicting (_ : nat -> option nat) (q : nat) : prog :=
  match q with
  | 1 | 2 => final_of unknown_a (fun _ =>
      Tell g q (fun r => match r with Ok _ => give 0 | Refused _ => in_force place (fun p => Ret (Refused (2 ^ pred p))) end))
  | _ => refuse
  end.

Definition kept_in_order (first second : nat * nat) : prog :=
  Put (Context place (Some (snd first))) (Check (fst first) 0 Ret) (fun _ =>
  Put (Context place (Some (snd second))) (Check (fst second) 0 Ret) (fun _ =>
  Tell unknown_a 1 Ret)).

Theorem blame_follows_the_order :
  (exists s1, Runs conflicting empty (kept_in_order (1, 3) (2, 5)) (Gives (Refused (2 ^ 3))) s1) /\
  (exists s2, Runs conflicting empty (kept_in_order (2, 5) (1, 3)) (Gives (Refused (2 ^ 5))) s2).
Proof. split; eexists; runs. Qed.

(* Naming both: each tell of g first tells its own place beside the value
   it tells (a fact keyed by that value, told once); a tell refused reads
   the value that stands and the place told beside it, and names both.
   Then the place blamed is the same in either order. *)
Definition told_at (v : nat) := 630 + v.

Definition naming_both (_ : nat -> option nat) (q : nat) : prog :=
  match q with
  | 1 | 2 => final_of unknown_a (fun _ => in_force place (fun p =>
      tell (told_at q) p (Tell g q (fun r => match r with
        | Ok _ => give 0
        | Refused _ => final_of g (fun v => final_of (told_at v) (fun p' => Ret (Refused (2 ^ pred p + 2 ^ pred p'))))
        end))))
  | _ => refuse
  end.

Theorem blame_naming_both_is_order_free :
  (exists s1, Runs naming_both empty (kept_in_order (1, 3) (2, 5)) (Gives (Refused (2 ^ 3 + 2 ^ 5))) s1) /\
  (exists s2, Runs naming_both empty (kept_in_order (2, 5) (1, 3)) (Gives (Refused (2 ^ 3 + 2 ^ 5))) s2).
Proof. split; eexists; runs. Qed.

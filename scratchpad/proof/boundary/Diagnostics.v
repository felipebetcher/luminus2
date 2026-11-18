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
     places, and both refuse; the run stops in conflict with the data of
     both, joined by union (`worse`), so no diagnostic is lost.

   - `conflict_names_one_tell_by_order`: two checks woken by one tell
     each tell a fact, and their values conflict. In both orders of waking
     the run stops in conflict with the engine's reason alone: a tell
     gives its rule no result, so no rule names the tell refused, and the
     check whose tell conflicted is taken back with what it told. What is
     left names the tell that stood (what it told beside its value), and
     which one stood follows the order. To name both, the conflict must
     carry the data of the tell refused: the engine's, since no rule can.
   - `attempted_tell_names_both`: or a rule attempts a tell that may
     disagree. The attempt is given the refusal, reads the value that
     stands and the place told beside it, both final by then, and refuses
     with both places. In either order of waking the run stops in
     conflict carrying both: the place blamed no longer follows the
     order. The convention: a tell that may disagree is attempted.

   What the design owes, beyond "a refusal carries data": the place in
   force (a convention of the walk, no new part); the data of the
   refusals one waking meets joined so that none is lost (union, in the
   design); a conflict between two tells that carries the data of the
   tell refused (the place in force where it was told), so that a report
   can name both tells and not the one the order of waking left standing;
   and, in the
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
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------ waking *)

(* Two comparisons kept at places 3 and 5, both waiting on ?a; ?a told 2
   refuses both, each with its own place, as bits: 2^3 and 2^5. *)
Definition two_comparisons (_ : nat -> option nat) (q : nat) : prog :=
  match q with
  | 1 | 2 => final_of unknown_a (fun v => if Nat.eqb v 1 then give 0 else in_force place (fun p => Ret (Refused (2 ^ pred p))))
  | _ => refuse
  end.

Definition kept_at_two_places : prog :=
  Put (Context place (Some 3)) (Check 1 [] 0 (give 0)) (fun _ =>
  Put (Context place (Some 5)) (Check 2 [] 0 (give 0)) (fun _ =>
  Tell (Named unknown_a) 2 (give 0))).

Theorem waking_keeps_every_refusal :
  Runs two_comparisons empty kept_at_two_places (Stops (Conflict (2 ^ 3 + 2 ^ 5))) (State [(named unknown_a, 2)] [0] [] [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------- blame and the order *)

(* Two checks kept at places 3 and 5. Woken by one tell, each first tells,
   beside the value it will tell g, the place it stands at, then tells g
   its value. The two values conflict: the second tell of g stops the run.
   A tell gives its rule no result, so no rule can name the tell refused;
   the conflict carries the engine's reason alone, and the check whose
   tell conflicted is taken back with what it told. What is left names
   the tell that stood, and which one stood follows the order of waking. *)
Definition g := 620.
Definition told_at (v : nat) := 630 + v.

Definition conflicting (_ : nat -> option nat) (q : nat) : prog :=
  match q with
  | 1 | 2 => final_of unknown_a (fun _ => in_force place (fun p => tell (told_at q) p (Tell (Named g) q (give 0))))
  | _ => refuse
  end.

Definition kept_in_order (first second : nat * nat) : prog :=
  Put (Context place (Some (snd first))) (Check (fst first) [] 0 (give 0)) (fun _ =>
  Put (Context place (Some (snd second))) (Check (fst second) [] 0 (give 0)) (fun _ =>
  Tell (Named unknown_a) 1 (give 0))).

Theorem conflict_names_one_tell_by_order :
  (exists s1, Runs conflicting empty (kept_in_order (1, 3) (2, 5)) (Stops (Conflict tell_refused)) s1 /\
     find (facts s1) (named (told_at 2)) = Some (S 5) /\ find (facts s1) (named (told_at 1)) = None) /\
  (exists s2, Runs conflicting empty (kept_in_order (2, 5) (1, 3)) (Stops (Conflict tell_refused)) s2 /\
     find (facts s2) (named (told_at 1)) = Some (S 3) /\ find (facts s2) (named (told_at 2)) = None).
Proof. split; (eexists; split; [runs | split; reflexivity]). Qed.

(* The least way to name both: a tell that may disagree is attempted. Each
   check tells, beside its value, the place it stands at, then attempts
   its tell of g. Where that tell conflicts, the attempt is given the
   refusal, reads the value of g that stands and the place told beside
   it, both final by then, and refuses with both places. In either order
   of waking the run stops in conflict carrying both places. *)
Definition attempting (_ : nat -> option nat) (q : nat) : prog :=
  match q with
  | 1 | 2 => final_of unknown_a (fun _ => in_force place (fun p =>
      tell (told_at q) p (Attempt (Tell (Named g) q (give 0)) (fun r => match r with
        | Ok _ => give 0
        | Refused _ => final_of g (fun v => final_of (told_at v) (fun p' => Ret (Refused (2 ^ pred p + 2 ^ pred p'))))
        end))))
  | _ => refuse
  end.

Theorem attempted_tell_names_both :
  (exists s1, Runs attempting empty (kept_in_order (1, 3) (2, 5)) (Stops (Conflict (2 ^ 3 + 2 ^ 5))) s1) /\
  (exists s2, Runs attempting empty (kept_in_order (2, 5) (1, 3)) (Stops (Conflict (2 ^ 3 + 2 ^ 5))) s2).
Proof. split; eexists; runs. Qed.

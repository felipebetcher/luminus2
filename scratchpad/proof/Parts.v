(* Handing back parts, and reading an answer's record.

   A rule that answers part by part (typing) hands back, for each part of
   its piece, what it asked of it and what it put in force before asking
   (its own binders and refinements, a list of puts), or that it asked
   nothing. A rule that rides on it (a count, an analysis) cannot look
   inside it, and may not hold a second copy of how it asks.

   - `every_part_is_handed`: what is handed back is a total function of
     the parts, so no part is left out: each is asked, or said unasked.
   - `question_is_forced`, `puts_are_forced`: two rules with the same
     answer may ask a part differently, or under different puts, and a
     rider then answers differently. So the rider must be given, for each
     part, the question and the puts.
   - `answer_is_derived`, `scope_is_derived`: the answer of the part is
     the answer of its question under the puts, so asking it again gives
     it (from memory); and the scope it was asked in is the rider's scope
     with the puts. Neither must be kept: the least handed back is the
     question and the puts.
   - `absolute_scope_is_wrong`: where an answer is given again in another
     scope, the scope it was found in, given back whole, is not the scope
     the part would be asked in now.
   - `told_is_forced`: what was told while an answer was found is not
     seen in the store: two histories leave one store and differ in it.
     So it is kept with the answer.
   Both readings, of what was asked of each part and of what was told, are
   readings of the answer's record: one record, two projections. *)
From Stdlib Require Import List Arith.
Import ListNotations.

Section Parts.
(* A question about a part, what is put in force, and how a question is
   answered in a scope: the world the rules live in. *)
Variable question binding : Type.
Variable world : question -> list binding -> nat.

Inductive handing := Asked (q : question) (puts : list binding) | Unasked.

(* What a rule of typing gives: its answer, and a handing for each part. *)
Record answered (parts : nat) := Answered { answer : nat; handed : forall i, i < parts -> handing }.

Theorem every_part_is_handed n (a : answered n) i (L : i < n) :
  (exists q puts, handed n a i L = Asked q puts) \/ handed n a i L = Unasked.
Proof. destruct (handed n a i L); eauto. Qed.

(* A rider reads a part where it was asked. *)
Definition ride (scope : list binding) (h : handing) : option nat :=
  match h with Asked q puts => Some (world q (scope ++ puts)) | Unasked => None end.

Theorem question_is_forced q q' scope puts :
  world q (scope ++ puts) <> world q' (scope ++ puts) ->
  ride scope (Asked q puts) <> ride scope (Asked q' puts).
Proof. simpl. congruence. Qed.

Theorem puts_are_forced q scope puts puts' :
  world q (scope ++ puts) <> world q (scope ++ puts') ->
  ride scope (Asked q puts) <> ride scope (Asked q puts').
Proof. simpl. congruence. Qed.

(* Given the answer and the scope too, a rider gives what it gives from
   the question and the puts alone. *)
Definition ride_given (h : handing) (answer_given : nat) (scope_given : list binding) (q' : question) :=
  match h with Asked _ _ => Some (world q' scope_given, answer_given) | Unasked => None end.

Theorem answer_is_derived q scope puts :
  ride scope (Asked q puts) = Some (world q (scope ++ puts)).
Proof. auto. Qed.

Theorem scope_is_derived q scope puts q' :
  ride_given (Asked q puts) (world q (scope ++ puts)) (scope ++ puts) q' =
  Some (world q' (scope ++ puts), world q (scope ++ puts)).
Proof. auto. Qed.

(* The answer was found in `found`; it is given again in `now`, where
   what the rule read is the same. The scope given back whole is
   `found ++ puts`; the part would be asked in `now ++ puts`. *)
Theorem absolute_scope_is_wrong q found now puts :
  world q (found ++ puts) <> world q (now ++ puts) ->
  Some (world q (found ++ puts)) <> ride now (Asked q puts).
Proof. simpl. congruence. Qed.

End Parts.

(* What an answer told, against the store. *)
Section Told.
Definition store := list (nat * nat).

(* Two histories: in one the fact is told while the answer is found; in
   the other it was told before. The store after both is the same. *)
Theorem told_is_forced :
  let told_by_answer := [(0, 1)] in
  let told_before := @nil (nat * nat) in
  (told_by_answer ++ []) = (told_before ++ [(0, 1)]) /\ told_by_answer <> told_before.
Proof. simpl. split; [auto | discriminate]. Qed.
End Told.

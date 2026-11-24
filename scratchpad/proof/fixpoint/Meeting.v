(* The tell's meeting (`equate`): an equality added to a group's layer,
   and the two classes it joins met through their canonical members, in
   the group and in each group inside that holds more of either. What it
   reads is the groups; what it adds to the tasks is the language's
   equations; and it keeps everything the state covered. *)
From Stdlib Require Import List.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.lemmas.Foundations.
Import ListNotations.

Section Meeting.
Variable L : language.

Definition meeting_reads_groups : Prop :=
  forall n s1 s2 g by_ kept by_rule a b,
    groups s1 = groups s2 ->
    let r1 := equate L n s1 g by_ kept by_rule a b in
    let r2 := equate L n s2 g by_ kept by_rule a b in
    groups r1 = groups r2 /\
    exists added, tasks r1 = added ++ tasks s1 /\ tasks r2 = added ++ tasks s2 /\
      (forall t, In t added -> joined_by t <> None) /\
      awaiting r1 = awaiting s1 /\ choices r1 = choices s1 /\ aside r1 = aside s1 /\
      verdicts r1 = verdicts s1 /\ conflicts r1 = conflicts s1 /\ faulted r1 = faulted s1.

(* A meeting by rule is of a hole the view has not decided, as
   `decided_in` asks one. *)
Definition meeting_grows : Prop :=
  forall n s g by_ kept by_rule a b j, laws L -> names_apart s ->
    (by_rule = true -> forall x v, decided_side L (Equality a b [] true) = Some (x, v) -> decision_of L s g x = None) ->
    covered L s j -> covered L (equate L n s g by_ kept by_rule a b) j.

(* Where the meeting is done, the two values are one in [g]'s view. *)
Definition meeting_joins : Prop :=
  forall s g by_ kept by_rule a b, laws L -> names_apart s -> find_group s g <> None ->
    same_class (equated L s g by_ kept by_rule a b) g a b = true.

Theorem meeting_reads_groups_holds : meeting_reads_groups.
Proof.
  intros n s1 s2 g by_ kept by_rule a b H; cbv zeta.
  destruct (proj1 (meeting_alike L n) s1 s2 g by_ kept by_rule a b H) as [G [added [J [A1 A2]]]].
  split; [exact G|]. exists added.
  destruct A1 as (T1 & W & C & X & V & K & F & _), A2 as (T2 & _).
  repeat split; assumption.
Qed.
End Meeting.

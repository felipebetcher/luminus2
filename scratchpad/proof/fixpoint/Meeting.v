(* The tell's meeting (`equate`): an equality added to a group's layer,
   and the two classes it joins met through their canonical members, in
   the group and in each group inside that holds more of either. What it
   reads is the groups; what it adds to the tasks is the language's
   equations; and it keeps everything the state covered. *)
From Stdlib Require Import List.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.lemmas.Foundations fixpoint.lemmas.Equate.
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

(* The two states run in one mode: explaining, a tell the view holds
   already is added for where it comes from, and running it is not
   (`meeting_reads_groups_fails`, fixpoint/lemmas/FoundationsCounterexamples.v). *)
Definition meeting_reads_groups_given : Prop :=
  forall n s1 s2 g by_ kept by_rule a b,
    groups s1 = groups s2 -> mode_of s1 = mode_of s2 ->
    let r1 := equate L n s1 g by_ kept by_rule a b in
    let r2 := equate L n s2 g by_ kept by_rule a b in
    groups r1 = groups r2 /\
    exists added, tasks r1 = added ++ tasks s1 /\ tasks r2 = added ++ tasks s2 /\
      (forall t, In t added -> joined_by t <> None) /\
      awaiting r1 = awaiting s1 /\ choices r1 = choices s1 /\ aside r1 = aside s1 /\
      verdicts r1 = verdicts s1 /\ conflicts r1 = conflicts s1 /\ faulted r1 = faulted s1.

Theorem meeting_reads_groups_given_holds : meeting_reads_groups_given.
Proof.
  intros n s1 s2 g by_ kept by_rule a b H Hm; cbv zeta.
  destruct (proj1 (meeting_alike L n) s1 s2 g by_ kept by_rule a b H Hm) as [G [added [J [A1 A2]]]].
  split; [exact G|]. exists added.
  destruct A1 as (T1 & W & C & X & V & K & F & _), A2 as (T2 & _).
  repeat split; assumption.
Qed.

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

(* The meeting grows every group but by equations that decide nothing,
   and by the one it tells, which decides a hole [g]'s view decides
   none (`decision_added`). *)
Theorem meeting_grows_holds : meeting_grows.
Proof.
  intros n s g by_ kept br a b j _ D Hd Hj.
  destruct (proj1 (meeting_grown L n) s g by_ kept br a b D) as [Gr|[-> Gr]].
  - apply (covered_grown L not_rule s); [exact D|exact Gr| |exact Hj].
    intros g' x w Hw. rewrite (decision_of_grown L not_rule s _ (proj1 Gr)); [exact Hw|].
    intros e N y. unfold decision_in. now rewrite N.
  - assert (D1 : names_apart (told_by_rule L s g by_ a b)) by (apply names_apart_edit; [reflexivity|exact D]).
    apply (covered_grown L not_rule (told_by_rule L s g by_ a b)); [exact D1|exact Gr| |].
    { intros g' x w Hw. rewrite (decision_of_grown L not_rule _ _ (proj1 Gr)); [exact Hw|].
      intros e N y. unfold decision_in. now rewrite N. }
    unfold told_by_rule. set (e := Equality a b (told_from (meeting L s g by_ a b)) true).
    assert (Ds : decided_side L e = decided_side L (Equality a b [] true)) by reflexivity.
    destruct (decided_side L e) as [[x v]|] eqn:E.
    + apply (covered_grown L (fun _ => True) s); [exact D|now apply add_equation_grown| |exact Hj].
      intros g' y w Hw. apply (decision_added L s g e x v); try assumption; [reflexivity|].
      apply (Hd eq_refl x v). now rewrite <- Ds.
    + apply (covered_grown L (fun e' => e' = e) s); [exact D|now apply add_equation_grown| |exact Hj].
      intros g' y w Hw. rewrite (decision_of_grown L (fun e' => e' = e) s); [exact Hw| |].
      * exact (proj1 (add_equation_grown _ s g e D eq_refl)).
      * intros e' -> y'. unfold decision_in. now rewrite E.
Qed.

(* The meeting adds [a = b] to [g]'s layer, or [g]'s view holds it
   already, and then only grows. *)
Theorem meeting_joins_holds : meeting_joins.
Proof.
  intros s g by_ kept br a b _ D F. unfold equated, meeting_depth.
  generalize (3 * S (length (universe L s [a; b])) * S (length (groups s))); intros m.
  destruct (same_class s g a b && negb br) eqn:E.
  - cbn [equate]. rewrite E. apply andb_prop in E as [E _].
    destruct (existsb _ _); [destruct (mode_of s); [exact E|exact (added_joins s g _ F)]|].
    destruct (_ || _); [exact (added_joins s g _ F)|].
    assert (D1 : names_apart (add_equation s g (Equality a b (told_from (meeting L s g by_ a b)) false)))
      by (apply names_apart_edit; [reflexivity|exact D]).
    apply (same_class_grown not_rule _ _ (proj1 ((proj1 (proj2 (meeting_grown L m))) _ g _ _ _ D1))).
    exact (added_joins s g _ F).
  - pose proof (equate_added L m (proj1 (proj2 (meeting_grown L m))) s g by_ kept br a b E D) as Gr.
    apply (same_class_grown not_rule _ _ (proj1 Gr)). exact (added_joins s g _ F).
Qed.
End Meeting.

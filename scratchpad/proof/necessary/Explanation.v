(* Layer 4, the explanation: the statements NECESSARY.md adds to those of
   EngineStatements.v. Each is a proposition, none proved. The search
   (search/holes.sh) runs each named program explaining beside running and
   checks all three.

   - `explains_every_refusal` and `explains_only_refusals` are the two
     directions of `explanation_finds_the_conflict`. They are apart
     because only the second fails today: a conflict in an attempt the
     run gives up on is a root of the explanation (A3, C3b, D9 and six
     more).
   - `sources_commute`: two steps of tasks, explaining, taken in either
     order, keep alike what each fact, equality and task comes from.
     False today: a meeting keeps the sources of the tell that came
     second (A3, S5, E2 and more). *)
From Stdlib Require Import List.
From Proof Require Import Engine EngineStatements.
Import ListNotations.

Section Explanation.
Variable L : language.

Definition explains_every_refusal : Prop :=
  forall bs given s e, laws L ->
    runs L (start L Running bs given) s -> at_end L s -> faulted s = None ->
    runs L (start L Explaining bs given) e -> at_end L e -> faulted e = None ->
    (exists b, verdict_of s b = Some (Refused taken_back)) -> roots e <> [].

Definition explains_only_refusals : Prop :=
  forall bs given s e, laws L ->
    runs L (start L Running bs given) s -> at_end L s -> faulted s = None ->
    runs L (start L Explaining bs given) e -> at_end L e -> faulted e = None ->
    (forall b, In b bs -> exists v, verdict_of s b = Some (Ok v)) -> roots e = [].

Definition sources_commute : Prop :=
  forall s i j t u s1 s2 i' j' s12 s21, laws L -> reached L s -> mode_of s = Explaining -> fault_free L s -> i <> j ->
    nth_error (tasks s) i = Some t -> nth_error (tasks s) j = Some u ->
    step_task L s i t = Some s1 -> step_task L s j u = Some s2 ->
    nth_error (tasks (step_ends L s1)) j' = Some u -> step_task L (step_ends L s1) j' u = Some s12 ->
    nth_error (tasks (step_ends L s2)) i' = Some t -> step_task L (step_ends L s2) i' t = Some s21 ->
    alike L (step_ends L s12) (step_ends L s21).

End Explanation.

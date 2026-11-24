(* Layer 2, the barrier: the statements NECESSARY.md adds to those of
   EngineStatements.v. Each is a proposition, none proved. The search
   (search/holes.sh) checks both on every state of its named programs,
   running.

   - `barrier_stays`: a barrier's decision reads an absence, so nothing
     that steps beside it may make it unready or change it. False today:
     X1, where another block's keep into Root joins a class the barrier
     froze, through a value that holds no hole.
   - `waits_on_is_enough`: a task that cannot step stays so while nothing
     it waits on changes. This is what an index of readers needs: the
     Rust wakes a task only when a target in `waits_on` changes, and the
     model, which tries every task at every step, has nothing that relies
     on it. *)
From Stdlib Require Import List.
From Proof Require Import Engine EngineStatements.
Import ListNotations.

Section Barrier.
Variable L : language.

(* The decision a settled barrier takes, where it has one and no step of
   its own comes first (`decision_steps`). *)
Definition barrier_decision (s : state) (g : list nat) : option state :=
  if same_path g [] || negb (settled L s g && ready_barrier L s g) then None else barrier_step L s g.

(* A barrier's decision stays ready, and does the same inside its group,
   whatever else steps, until the decision is taken or the group fails. *)
Definition barrier_stays : Prop :=
  forall s s2 g d, laws L -> reached L s ->
    barrier_decision s g = Some d -> step L s s2 -> s2 <> step_ends L d -> fault_free L s2 ->
    find_group s2 g <> None -> failed_at s2 g = false ->
    exists d2, barrier_decision s2 g = Some d2 /\ alike_inside g (step_ends L d) (step_ends L d2).

(* A target as a step reads it: a fact by its value in the view and
   whether its owner has left; a hole by its class, whether it is made
   around the group, and its decision; either by whether it met a
   conflict. *)
Definition target_unchanged (s s2 : state) (g : list nat) (x : target) : Prop :=
  conflicting_in L s g x = conflicting_in L s2 g x /\
  match x with
  | OnFact f => option_map holds (held L s g f) = option_map holds (held L s2 g f) /\
                gone s (owner L f) = gone s2 (owner L f)
  | OnHole y => same_set (class_of s g (of_hole L y)) (class_of s2 g (of_hole L y)) /\
                made_around s g y = made_around s2 g y /\ decision_of L s g y = decision_of L s2 g y
  end.

Definition waits_on_is_enough : Prop :=
  forall s s2 i t i2, laws L -> reached L s ->
    nth_error (tasks s) i = Some t -> step_task L s i t = None -> failed_at s (group_of t) = false ->
    step L s s2 -> nth_error (tasks s2) i2 = Some t -> failed_at s2 (group_of t) = false ->
    chain s (group_of t) = chain s2 (group_of t) ->
    (forall x, In x (waits_on L s t) -> target_unchanged s s2 (group_of t) x) ->
    step_task L s2 i2 t = None.

End Barrier.

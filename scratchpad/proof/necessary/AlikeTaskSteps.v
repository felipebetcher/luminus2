(* `alike_steps_alike` (EngineStatements.v): the cases of `AtLeast`,
   `FinalValue`, `Bound` and `Ask`, by `alike_steps_alike_by`
   (AlikeSteps.v). They are stated, not proved: each rests on the
   search's check of pairs of reached states (`PAIRS=1 sh
   search/holes.sh`, the tally `alike_steps_alike (pairs of states
   reached)`).

   Why they are not proved. `alike` reads each group's view, not its
   layer, and tasks as each held by the other, so no case is a step read
   off a state that holds the same layers (`steps_alike`,
   `step_reads_its_view`). A verb's own share is small; what every case
   of a task needs besides is the size of rules/Respect.v for Machine.v:
   that alike states are free of faults alike (`fault_now`, whose
   `TwoHeads` reads which equations still run, held by their classes);
   that the end of a step keeps them alike (`step_ends`); that a read
   through the layers of a chain answers alike (`seen`, `held`,
   `marked`), the chain being one in both; and that a task the other
   holds is found there and steps.

   `Ask`'s case takes the other state reached too
   (fixpoint/findings/alike_steps_alike_ask-waits.md): `alike` holds
   tasks as a set, so a state may hold a task twice, and where it asks a
   question that assumes something of itself, each copy opens a round of
   one name, which the groups, read as a multiset, tell apart. *)
From Stdlib Require Import List.
From Proof Require Import Engine EngineStatements necessary.AlikeSteps
  fixpoint.AtLeast fixpoint.FinalValue fixpoint.Bound fixpoint.Ask.

Section TaskSteps.
Variable L : language.

Definition alike_steps_alike_at_least : Prop := alike_steps_alike_by L is_at_least.
Definition alike_steps_alike_final_value : Prop := alike_steps_alike_by L is_final_value.
Definition alike_steps_alike_bound : Prop := alike_steps_alike_by L is_bound.
Definition alike_steps_alike_ask : Prop := alike_steps_alike_by L is_ask.

(* `Ask`'s case where the other state is reached as well. *)
Definition alike_steps_alike_ask_given : Prop :=
  forall s1 s2 i t r, laws L -> reached L s1 -> reached L s2 -> mode_of s1 = Running -> alike L s1 s2 -> fault_free L s1 ->
    nth_error (tasks s1) i = Some t -> is_ask (program t) -> step_task L s1 i t = Some r ->
    exists s2', runs L s2 s2' /\ alike L (step_ends L r) s2'.
End TaskSteps.

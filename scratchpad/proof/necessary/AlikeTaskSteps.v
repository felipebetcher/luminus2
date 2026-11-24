(* `alike_steps_alike` (EngineStatements.v) for a step of a task, by its
   verb: what the order track assembles the statement from. The cases of
   `AtLeast`, `FinalValue`, `Bound`, `Ask`, `MakeHole`, `MakeDecided`,
   `Post` and `Require` are stated here and not proved: each rests on the
   search's check of pairs (`PAIRS=1 ./holes.sh`, "alike_steps_alike
   (pairs of states reached)"), which takes every two reached states
   `alike_b` takes as one, and each step of one against every state the
   other runs to.

   Why they are not proved. `alike` reads each group's view, not its
   layer, and tasks as each held by the other, so no verb's case is a
   step read off a state that holds the same layers (`steps_alike`,
   `step_reads_its_view`). Each case is its verb's share, small, on top of
   what every case of a task needs, which is the size of rules/Respect.v
   for Machine.v: that alike states are free of faults alike
   (`fault_now`, whose `TwoHeads` reads which equations still run, held
   by their classes); that the end of a step keeps them alike
   (`step_ends`, the refutation of cycles); that a read through the
   layers of a chain answers alike (`seen`, `held`, `marked`), the chain
   being one in both; and that a task held by the other is found there
   and steps.

   The partner is reached too. `alike` holds tasks as sets, so a state
   with a task twice is alike the state with it once; where that task
   asks a question that assumes something of itself, its step opens a
   round, and two copies open two rounds of one name, which the groups,
   read as a multiset, tell apart, while one copy leaves the other
   unheld. No state a run reaches holds two tasks of one name
   (`names_owned`, `well_formed`), and the search's pairs are of reached
   states (fixpoint/findings/alike_steps_alike-waits.md). *)
From Stdlib Require Import List.
From Proof Require Import Engine EngineStatements
  fixpoint.AtLeast fixpoint.FinalValue fixpoint.Bound fixpoint.Ask fixpoint.MakeHole
  fixpoint.MakeDecided fixpoint.Post fixpoint.Require.

Section TaskSteps.
Variable L : language.

(* `alike_steps_alike` where the step is one of a task whose program [P]
   takes, from two reached states. *)
Definition task_steps_alike (P : prog -> Prop) : Prop :=
  forall s1 s2 i t s1x, laws L -> reached L s1 -> reached L s2 -> mode_of s1 = Running -> alike L s1 s2 ->
    fault_free L s1 -> nth_error (tasks s1) i = Some t -> P (program t) -> step_task L s1 i t = Some s1x ->
    exists s2', runs L s2 s2' /\ alike L (step_ends L s1x) s2'.

Definition alike_steps_alike_at_least : Prop := task_steps_alike is_at_least.
Definition alike_steps_alike_final_value : Prop := task_steps_alike is_final_value.
Definition alike_steps_alike_bound : Prop := task_steps_alike is_bound.
Definition alike_steps_alike_ask : Prop := task_steps_alike is_ask.
Definition alike_steps_alike_make_hole : Prop := task_steps_alike is_make_hole.
Definition alike_steps_alike_make_decided : Prop := task_steps_alike is_make_decided.
Definition alike_steps_alike_post : Prop := task_steps_alike is_post.
Definition alike_steps_alike_require : Prop := task_steps_alike is_require.
End TaskSteps.

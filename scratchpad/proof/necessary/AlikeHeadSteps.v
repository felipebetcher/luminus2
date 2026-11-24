(* `alike_steps_alike` (EngineStatements.v): the cases of `HeadOf`,
   `Decide`, `TellFact` and `Attempt`, by `alike_steps_alike_by`
   (AlikeSteps.v). They are stated, not proved: each rests on the
   search's check of pairs of reached states (`PAIRS=1 sh
   search/holes.sh`, the tallies `alike_steps_alike (pairs of states
   reached) HeadOf`, `Decide`, `TellFact` and `Attempt`). F12 is the
   program that reaches a tell of a fact from two states alike.

   Why they are not proved: as for the cases of AlikeTaskSteps.v, every
   case of a task needs what rules/Respect.v was for Machine.v, of
   states whose layers differ and whose views are alike. Each of these
   needs more besides. A read by head and a decision tell through the
   meeting (`equated`), which must read the views alone: its classes,
   canonical members, the equations posted around (`equation_task`
   reads them by layer, and `alike` does not compare them), and the
   holes `make_parts` makes in every group that made the hole, which it
   reads by layer. A fact told joins into its group's layer and fails
   the groups inside whose views then clash (`told_in`). An attempt
   opens a group whose kind reads its frame's kind and its task's
   `asked`, and whose view is its frame's with an empty layer. *)
From Stdlib Require Import List.
From Proof Require Import Engine EngineStatements necessary.AlikeSteps
  fixpoint.HeadOf fixpoint.Decide fixpoint.TellFact fixpoint.Attempt.

Section HeadSteps.
Variable L : language.

Definition alike_steps_alike_head_of : Prop := alike_steps_alike_by L is_head_of.
Definition alike_steps_alike_decide : Prop := alike_steps_alike_by L is_decide.
Definition alike_steps_alike_tell_fact : Prop := alike_steps_alike_by L is_tell_fact.
Definition alike_steps_alike_attempt : Prop := alike_steps_alike_by L is_attempt.
End HeadSteps.

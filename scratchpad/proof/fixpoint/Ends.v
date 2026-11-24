(* The end of every step (`step_ends`): every group whose view holds a
   cycle its group around does not is failed. What it reads is the groups;
   it changes no task; and it keeps everything the state held. *)
From Stdlib Require Import List.
From Proof Require Import Engine fixpoint.Information.
Import ListNotations.

Section Ends.
Variable L : language.

Definition ends_read_groups : Prop :=
  forall s1 s2, groups s1 = groups s2 -> conflicts s1 = conflicts s2 -> mode_of s1 = mode_of s2 ->
    groups (step_ends L s1) = groups (step_ends L s2) /\ conflicts (step_ends L s1) = conflicts (step_ends L s2) /\
    tasks (step_ends L s1) = tasks s1 /\ awaiting (step_ends L s1) = awaiting s1 /\
    choices (step_ends L s1) = choices s1 /\ aside (step_ends L s1) = aside s1 /\
    verdicts (step_ends L s1) = verdicts s1 /\ faulted (step_ends L s1) = faulted s1.

Definition ends_grow : Prop :=
  forall s j, laws L -> In j (items_of s) -> covered L (step_ends L s) j.
End Ends.

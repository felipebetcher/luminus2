(* Layer 3, trials: the statement NECESSARY.md adds to those of
   EngineStatements.v. A proposition, not proved. The search
   (search/holes.sh) checks it on every step of its named programs,
   running.

   `frame_untouched`: while a trial is open, nothing of its frame outside
   it moves by the trial's own steps (`trials_step`): no group, task or
   choice. What is told around the frame reaches it as it reaches any
   group: the frame takes it in, and a failed trial gives the frame back
   with it, since it holds whether or not the trial is kept
   (`trials/frozen_fact_wakes_outer_frame`). A barrier further out may
   open a trial around the whole frame (`trials/choice_opened_around_frame`).
   With it, `trial_given_back_or_kept`
   is the restoring `ended` does by construction, from the copy
   `opened_trial` set aside. *)
From Stdlib Require Import List Permutation.
From Proof Require Import Engine EngineStatements.
Import ListNotations.

Section Trials.
Variable L : language.

(* [g] is in the frame [c] of the trial [n], outside the trial. *)
Definition outside_trial (s : state) (c n g : list nat) : bool := within s g c && negb (within s g n).

(* [s2] is a step of the trial [n]: of a task inside it, or the decision
   of a group inside it. *)
Definition trials_step (s s2 : state) (n : list nat) : Prop :=
  fault_free L s /\
  ((exists i t r, nth_error (tasks s) i = Some t /\ within s (group_of t) n = true /\
                  step_task L s i t = Some r /\ s2 = step_ends L r) \/
   (exists g r, within s g n = true /\ group_decision L s g = Some r /\ s2 = step_ends L r)).

Definition frame_untouched : Prop :=
  forall s s2 n a, laws L -> reached L s -> kind_at s n = Trial a -> step L s s2 -> trials_step s s2 n ->
    kind_at s2 n = Trial a ->
    let c := up_of s n in
    (forall g, outside_trial s c n g = true \/ outside_trial s2 c n g = true -> find_group s2 g = find_group s g) /\
    Permutation (filter (fun t => outside_trial s c n (group_of t)) (tasks s))
                (filter (fun t => outside_trial s2 c n (group_of t)) (tasks s2)) /\
    Permutation (filter (fun e => outside_trial s c n (fst e)) (choices s))
                (filter (fun e => outside_trial s2 c n (fst e)) (choices s2)).

End Trials.

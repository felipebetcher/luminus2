(* Layer 3, trials: the statement NECESSARY.md adds to those of
   EngineStatements.v. A proposition, not proved. The search
   (search/holes.sh) checks it on every step of its named programs,
   running.

   `frame_untouched`: while a trial is open, nothing of its frame outside
   it moves: no group, task or choice. A group of the frame is read by
   what it holds, not by the group around it: a barrier further out may
   open a trial around the whole frame, which sets the frame aside as it
   is and moves it under that trial (FU1). With it, `trial_given_back_or_kept`
   is the restoring `ended` does by construction, from the copy
   `opened_trial` set aside. *)
From Stdlib Require Import List Permutation.
From Proof Require Import Engine EngineStatements.
Import ListNotations.

Section Trials.
Variable L : language.

(* [g] is in the frame [c] of the trial [n], outside the trial. *)
Definition outside_trial (s : state) (c n g : list nat) : bool := within s g c && negb (within s g n).

(* What a group holds, the group around it left out. *)
Definition contents (h : group) : group := with_up h [].

Definition frame_untouched : Prop :=
  forall s s2 n a, laws L -> reached L s -> kind_at s n = Trial a -> step L s s2 -> kind_at s2 n = Trial a ->
    let c := up_of s n in
    (forall g, outside_trial s c n g = true \/ outside_trial s2 c n g = true ->
       option_map contents (find_group s2 g) = option_map contents (find_group s g)) /\
    Permutation (filter (fun t => outside_trial s c n (group_of t)) (tasks s))
                (filter (fun t => outside_trial s2 c n (group_of t)) (tasks s2)) /\
    Permutation (filter (fun e => outside_trial s c n (fst e)) (choices s))
                (filter (fun e => outside_trial s2 c n (fst e)) (choices s2)).

End Trials.

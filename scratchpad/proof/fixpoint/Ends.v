(* The end of every step (`step_ends`): every group whose view holds a
   cycle its group around does not is failed. What it reads is the groups;
   it changes no task; and it keeps everything the state covered. *)
From Stdlib Require Import List.
From Proof Require Import Engine fixpoint.Information fixpoint.lemmas.Foundations fixpoint.lemmas.Edits.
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
  forall s j, laws L -> names_apart s -> covered L s j -> covered L (step_ends L s) j.

Theorem ends_read_groups_holds : ends_read_groups.
Proof.
  intros s1 s2 H Hc Hm. unfold step_ends; rewrite H.
  destruct (refuted_reads_groups L (S (length (groups s2))) s1 s2 H Hc Hm) as (G & C & T & W & X & A & V & F & _).
  repeat split; assumption.
Qed.
(* Each conflict the end of a step meets is an edit that keeps what is
   covered (`covered_met_conflict`). *)
Lemma refuted_keeps n s j : names_apart s -> covered L s j -> covered L (refuted L n s) j.
Proof.
  revert s. induction n as [|n IH]; intros s D C; [exact C|]. cbn [refuted].
  destruct (least _ _) as [g|]; [|exact C].
  destruct (refutation L s g) as [[x v]|]; [|exact C].
  apply IH; [now apply met_conflict_names_apart|now apply covered_met_conflict].
Qed.

Theorem ends_grow_holds : ends_grow.
Proof. intros s j _ D C. now apply refuted_keeps. Qed.
End Ends.

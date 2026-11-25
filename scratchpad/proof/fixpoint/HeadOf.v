(* The step of `HeadOf`: a hole read by its head: its own imitation, met with the class's member of that head (`read`, `make_parts`, the tell). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Stdlib Require Import List Bool.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.Ends fixpoint.lemmas.Foundations fixpoint.lemmas.Reads fixpoint.lemmas.Heads fixpoint.lemmas.Bounded.
Import ListNotations.

Section HeadOf.
Variable L : language.
Definition is_head_of (p : prog) : Prop := exists x k, p = HeadOf x k.
Definition sound_head_of : Prop := local L is_head_of.
Definition grows_head_of : Prop := grows L is_head_of.
Definition closed_head_of (s0 : state) : Prop := closed L s0 is_head_of.
Definition rises_head_of : Prop := rises L is_head_of.
Theorem sound_head_of_holds : sound_head_of.
Proof. apply local_of_beside. intros s i t s' A _ _ Hp HA TA Hs. exact (head_of_beside L s i t s' A Hp HA TA Hs). Qed.
Theorem grows_head_of_holds : grows_head_of.
Proof. generalize (ends_grow_holds L) (wf_clash_free_holds L). apply head_of_grows. Qed.
End HeadOf.

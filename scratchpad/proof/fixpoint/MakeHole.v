(* The step of `MakeHole`: a hole a maker describes, made (`made_in`). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Proof Require Import Engine fixpoint.Information fixpoint.Ends fixpoint.lemmas.Reads fixpoint.lemmas.Bounded.

Section MakeHole.
Variable L : language.
Definition is_make_hole (p : prog) : Prop := exists w k, p = MakeHole w k.
Definition sound_make_hole : Prop := local L is_make_hole.
Definition grows_make_hole : Prop := grows L is_make_hole.
Definition closed_make_hole (s0 : state) : Prop := closed L s0 is_make_hole.
Definition rises_make_hole : Prop := rises L is_make_hole.
Theorem rises_make_hole_holds : rises_make_hole.
Proof. apply rises_of_unread. intros s i t (w & k & Hp) Hf Hw Hr. taken Hp Hf. Qed.
Theorem sound_make_hole_holds : sound_make_hole.
Proof. apply local_of_alike, make_hole_alike. Qed.
Theorem grows_make_hole_holds : grows_make_hole.
Proof. generalize (ends_grow_holds L) (wf_clash_free_holds L). apply grows_of_views. intros s i t s' Hwf Ht Hp. now apply make_hole_keeps. Qed.
End MakeHole.

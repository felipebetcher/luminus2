(* The step of `MakeDecided`: a hole its rule decides, made (`made_in`). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Proof Require Import Engine fixpoint.Information fixpoint.Ends fixpoint.lemmas.Reads fixpoint.lemmas.Bounded.

Section MakeDecided.
Variable L : language.
Definition is_make_decided (p : prog) : Prop := exists w k, p = MakeDecided w k.
Definition sound_make_decided : Prop := local L is_make_decided.
Definition grows_make_decided : Prop := grows L is_make_decided.
Definition closed_make_decided (s0 : state) : Prop := closed L s0 is_make_decided.
Definition rises_make_decided : Prop := rises L is_make_decided.
Theorem rises_make_decided_holds : rises_make_decided.
Proof. apply rises_of_unread. intros s i t (w & k & Hp) Hf Hw Hr. taken Hp Hf. Qed.
Theorem sound_make_decided_holds : sound_make_decided.
Proof. apply local_of_alike, make_decided_alike. Qed.
Theorem grows_make_decided_holds : grows_make_decided.
Proof. generalize (ends_grow_holds L) (wf_clash_free_holds L). apply grows_of_views. intros s i t s' Hwf Ht Hp. now apply make_decided_keeps. Qed.
End MakeDecided.

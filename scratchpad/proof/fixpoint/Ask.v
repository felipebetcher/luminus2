(* The step of `Ask`: a question asked: its rule entered under it, or answered at once where it is open above, or a round opened where it assumes something of itself (`enter_rule`). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Proof Require Import Engine fixpoint.Information fixpoint.Ends fixpoint.lemmas.Reads.

Section Ask.
Variable L : language.
Definition is_ask (p : prog) : Prop := exists q k, p = Ask q k.
Definition sound_ask : Prop := local L is_ask.
Definition grows_ask : Prop := grows L is_ask.
Definition closed_ask (s0 : state) : Prop := closed L s0 is_ask.
Definition rises_ask : Prop := rises L is_ask.
Theorem rises_ask_holds : rises_ask.
Proof. apply rises_of_unread. intros s i t (q & k & Hp) Hf. taken Hp Hf. Qed.
Theorem sound_ask_holds : sound_ask.
Proof. apply local_of_alike, ask_alike. Qed.
Theorem grows_ask_holds : ends_grow L -> covered_refl L -> wf_clash_free L -> grows_ask.
Proof. apply grows_of_views. intros s i t s' Hwf Ht Hp. now apply ask_keeps. Qed.
End Ask.

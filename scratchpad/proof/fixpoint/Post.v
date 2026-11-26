(* The step of `Post`: an action posted: run once in its group and every group inside, or a choice listed (`posting`). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Proof Require Import Engine fixpoint.Information fixpoint.Ends fixpoint.lemmas.Reads fixpoint.lemmas.Bounded.

Section Post.
Variable L : language.
Definition is_post (p : prog) : Prop := exists a k, p = Post a k.
Definition sound_post : Prop := local L is_post.
Definition grows_post : Prop := grows L is_post.
Definition closed_post (s0 : state) : Prop := closed L s0 is_post.
Definition rises_post : Prop := rises L is_post.
Theorem rises_post_holds : rises_post.
Proof. apply rises_of_unread. intros s i t (a & k & Hp) Hf Hw Hr. taken Hp Hf. Qed.
Theorem sound_post_holds : sound_post.
Proof. apply local_of_alike, post_alike. Qed.
Theorem grows_post_holds : grows_post.
Proof. generalize (ends_grow_holds L) (wf_clash_free_holds L). apply grows_of_views. intros s i t s' Hwf Ht Hp. now apply post_keeps. Qed.
End Post.

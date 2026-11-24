(* The step of `Post`: an action posted: run once in its group and every group inside, or a choice listed (`posting`). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Proof Require Import Engine fixpoint.Information.

Section Post.
Variable L : language.
Definition is_post (p : prog) : Prop := exists a k, p = Post a k.
Definition sound_post : Prop := local L is_post.
Definition grows_post : Prop := grows L is_post.
Definition closed_post (s0 : state) : Prop := closed L s0 is_post.
Definition rises_post : Prop := rises L is_post.
End Post.

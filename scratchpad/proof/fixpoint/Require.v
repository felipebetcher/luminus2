(* The step of `Require`: an answer required: a task of its own that asks the question. Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Proof Require Import Engine fixpoint.Information.

Section Require.
Variable L : language.
Definition is_require (p : prog) : Prop := exists q a k, p = Require q a k.
Definition sound_require : Prop := local L is_require.
Definition grows_require : Prop := grows L is_require.
Definition closed_require (s0 : state) : Prop := closed L s0 is_require.
Definition rises_require : Prop := rises L is_require.
End Require.

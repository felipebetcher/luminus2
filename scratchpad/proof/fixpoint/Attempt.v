(* The step of `Attempt`: an attempt opened: a group of its own, its body a task, the attempt waiting for it (`attempted`). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Proof Require Import Engine fixpoint.Information.

Section Attempt.
Variable L : language.
Definition is_attempt (p : prog) : Prop := exists body k, p = Attempt body k.
Definition sound_attempt : Prop := local L is_attempt.
Definition grows_attempt : Prop := grows L is_attempt.
Definition closed_attempt (s0 : state) : Prop := closed L s0 is_attempt.
Definition rises_attempt : Prop := rises L is_attempt.
End Attempt.

(* The step of `Bound`: a decided hole's decision read (`decision_of`). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Proof Require Import Engine fixpoint.Information.

Section Bound.
Variable L : language.
Definition is_bound (p : prog) : Prop := exists x k, p = Bound x k.
Definition sound_bound : Prop := local L is_bound.
Definition grows_bound : Prop := grows L is_bound.
Definition closed_bound (s0 : state) : Prop := closed L s0 is_bound.
Definition rises_bound : Prop := rises L is_bound.
End Bound.

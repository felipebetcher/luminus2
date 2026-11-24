(* The step of `Ret`: the end of a run: an answer returned to its frame (`back_to`): to the asker, to a group's body, to a required answer, to an equation or an action's run. Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Proof Require Import Engine fixpoint.Information.

Section Ret.
Variable L : language.
Definition is_ret (p : prog) : Prop := exists r, p = Ret r.
Definition sound_ret : Prop := local L is_ret.
Definition grows_ret : Prop := grows L is_ret.
Definition closed_ret (s0 : state) : Prop := closed L s0 is_ret.
Definition rises_ret : Prop := rises L is_ret.
End Ret.

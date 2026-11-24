(* The step of `Tell`: a hole told a value: an equality added and the two classes met (`equate`; the meeting alone is `Meeting.v`). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Stdlib Require Import List.
From Proof Require Import Engine fixpoint.Information fixpoint.lemmas.Reads fixpoint.lemmas.TellAndRet.
Import ListNotations.

Section Tell.
Variable L : language.
Definition is_tell (p : prog) : Prop := exists x v k, p = Tell x v k.
Definition sound_tell : Prop := local L is_tell.
Definition grows_tell : Prop := grows L is_tell.
Definition closed_tell (s0 : state) : Prop := closed L s0 is_tell.
Definition rises_tell : Prop := rises L is_tell.

(* A tell reads the groups alone (`tell_alike`). *)
Theorem sound_tell_holds : sound_tell.
Proof. apply local_of_alike, tell_alike. Qed.
End Tell.

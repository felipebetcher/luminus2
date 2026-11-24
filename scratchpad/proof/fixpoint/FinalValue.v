(* The step of `FinalValue`: a fact's final value read (`read`). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Proof Require Import Engine fixpoint.Information fixpoint.Ends fixpoint.lemmas.Reads.

Section FinalValue.
Variable L : language.
Definition is_final_value (p : prog) : Prop := exists f k, p = FinalValue f k.
Definition sound_final_value : Prop := local L is_final_value.
Definition grows_final_value : Prop := grows L is_final_value.
Definition closed_final_value (s0 : state) : Prop := closed L s0 is_final_value.
Definition rises_final_value : Prop := rises L is_final_value.
Theorem grows_final_value_holds : ends_grow L -> grows_final_value.
Proof. apply grows_of_replace. intros s i t s' Hp. apply read_replaces. now right; left. Qed.
Theorem sound_final_value_holds : sound_final_value.
Proof. apply local_of_alike. eapply steps_alike_narrower; [|apply reads_alike]. intros p H; now right; left. Qed.
Theorem rises_final_value_holds : chains_nest L -> chains_rise L -> rises_final_value.
Proof. apply rises_final_value_from_chains. Qed.
End FinalValue.

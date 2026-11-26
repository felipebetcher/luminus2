(* The step of `Require`: an answer required: a task of its own that asks the question. Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Proof Require Import Engine fixpoint.Information fixpoint.Ends fixpoint.lemmas.Reads fixpoint.lemmas.Bounded.

Section Require.
Variable L : language.
Definition is_require (p : prog) : Prop := exists q a k, p = Require q a k.
Definition sound_require : Prop := local L is_require.
Definition grows_require : Prop := grows L is_require.
Definition closed_require (s0 : state) : Prop := closed L s0 is_require.
Definition rises_require : Prop := rises L is_require.
Theorem grows_require_holds : grows_require.
Proof. generalize (ends_grow_holds L) (wf_clash_free_holds L).
  apply grows_of_replace. intros s i t s' (q & a & k & Hp) Hs.
  unfold step_task in Hs. destruct (waits_for_ever _); [discriminate|]. destruct (ready_choice _ _); [discriminate|]. destruct (failed_at s (group_of t)); [discriminate|].
  rewrite Hp in Hs. injection Hs as <-. eauto.
Qed.
Theorem rises_require_holds : rises_require.
Proof. apply rises_of_unread. intros s i t (q & a & k & Hp) Hf Hw Hr. taken Hp Hf. Qed.
Theorem sound_require_holds : sound_require.
Proof. apply local_of_alike, require_alike. Qed.
End Require.

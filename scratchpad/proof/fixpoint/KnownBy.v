(* The step of `KnownBy`: a body run until a stage: its frame pushed on the
   run's task, and the body begun there. Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Proof Require Import Engine fixpoint.Information fixpoint.Ends fixpoint.lemmas.Reads fixpoint.lemmas.Bounded.

Section KnownBy.
Variable L : language.
Definition is_known_by (p : prog) : Prop := exists a body k, p = KnownBy a body k.
Definition sound_known_by : Prop := local L is_known_by.
Definition grows_known_by : Prop := grows L is_known_by.
Definition closed_known_by (s0 : state) : Prop := closed L s0 is_known_by.
Definition rises_known_by : Prop := rises L is_known_by.
Theorem grows_known_by_holds : grows_known_by.
Proof. generalize (ends_grow_holds L) (wf_clash_free_holds L).
  apply grows_of_replace. intros s i t s' (a & body & k & Hp) Hs.
  unfold step_task in Hs. destruct (waits_for_ever _); [discriminate|]. destruct (ready_choice _ _); [discriminate|]. destruct (failed_at s (group_of t)); [discriminate|].
  rewrite Hp in Hs. injection Hs as <-. eauto.
Qed.
Theorem rises_known_by_holds : rises_known_by.
Proof. apply rises_of_unread. intros s i t (a & body & k & Hp) Hf Hw Hr. taken Hp Hf. Qed.
Theorem sound_known_by_holds : sound_known_by.
Proof. apply local_of_alike, known_by_alike. Qed.
End KnownBy.

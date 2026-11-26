(* The step of `FinalValue`: a fact's final value read (`read`). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Stdlib Require Import List.
From Proof Require Import Engine fixpoint.Information fixpoint.Ends fixpoint.lemmas.Reads fixpoint.lemmas.Bounded.
Import ListNotations.

Section FinalValue.
Variable L : language.
Definition is_final_value (p : prog) : Prop := exists f k, p = FinalValue f k.
Definition sound_final_value : Prop := local L is_final_value.
Definition grows_final_value : Prop := grows L is_final_value.
Definition closed_final_value (s0 : state) : Prop := closed L s0 is_final_value.
Definition rises_final_value : Prop := rises L is_final_value.
Theorem grows_final_value_holds : grows_final_value.
Proof. generalize (ends_grow_holds L) (wf_clash_free_holds L). apply grows_of_replace. intros s i t s' Hp. apply read_replaces. now right; left. Qed.
Theorem sound_final_value_holds : sound_final_value.
Proof. apply local_of_alike. eapply steps_alike_narrower; [|apply reads_alike]. intros p H; now right; left. Qed.
Theorem rises_final_value_holds : rises_final_value.
Proof.
  intros I J t s' Hl (f & k & Hp) Hcov Hun WI WJ Hq _ Hs. pose proof (unfailed_here _ _ _ Hun) as Hf.
  pose proof Hl as ((_ & _ & _ & _ & _ & _ & _ & Hfin & _) & _).
  unfold step_task in Hs |- *. destruct (waits_for_ever _); [discriminate|]. destruct (ready_choice _ _); [discriminate|]. rewrite (failed_SJ I J t Hun).
  match type of Hs with context [failed_at ?a ?b] => destruct (failed_at a b); [discriminate Hs|] end. rewrite Hp in Hs |- *.
  unfold read in Hs |- *. rewrite Hp in Hs |- *. rewrite (conflicting_SJ L J t Hq).
  match type of Hs with context [conflicting_in ?a ?b ?c] => destruct (conflicting_in a b c); [discriminate Hs|] end.
  match type of Hs with context [seen L ?a t f] => destruct (seen L a t f) as [w|] eqn:Hw; [|discriminate Hs] end.
  destruct (is_final L f (holds w)) eqn:F; [|discriminate Hs].
  destruct (seen_rises L Hl I J t Hcov Hun WI WJ Hq f w Hw) as (R & HR & Hle).
  rewrite HR. unfold le in Hle. rewrite (Hfin f (holds w) (holds R) (holds R) F Hle), F. eexists; reflexivity.
Qed.
End FinalValue.

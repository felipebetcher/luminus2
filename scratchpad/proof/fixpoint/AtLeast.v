(* The step of `AtLeast`: a fact read at least a value (`read`). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Stdlib Require Import List.
From Proof Require Import Engine fixpoint.Information fixpoint.Ends fixpoint.lemmas.Reads fixpoint.lemmas.Bounded.
Import ListNotations.

Section AtLeast.
Variable L : language.
Definition is_at_least (p : prog) : Prop := exists f v k, p = AtLeast f v k.
Definition sound_at_least : Prop := local L is_at_least.
Definition grows_at_least : Prop := grows L is_at_least.
Definition closed_at_least (s0 : state) : Prop := closed L s0 is_at_least.
Definition rises_at_least : Prop := rises L is_at_least.
Theorem grows_at_least_holds : grows_at_least.
Proof. generalize (ends_grow_holds L) (wf_clash_free_holds L). apply grows_of_replace. intros s i t s' Hp. apply read_replaces. now left. Qed.
Theorem sound_at_least_holds : sound_at_least.
Proof. apply local_of_alike. eapply steps_alike_narrower; [|apply reads_alike]. intros p H; now left. Qed.
Theorem rises_at_least_holds : rises_at_least.
Proof.
  intros I J t s' Hl (f & v & k & Hp) Hcov Hun WI WJ Hq _ Hs. pose proof (unfailed_here _ _ _ Hun) as Hf.
  unfold step_task in Hs |- *. destruct (waits_for_ever _); [discriminate|]. destruct (ready_choice _ _); [discriminate|]. rewrite (failed_SJ I J t Hun).
  match type of Hs with context [failed_at ?a ?b] => destruct (failed_at a b); [discriminate Hs|] end. rewrite Hp in Hs |- *.
  unfold read in Hs |- *. rewrite Hp in Hs |- *. rewrite (conflicting_SJ L J t Hq).
  match type of Hs with context [conflicting_in ?a ?b ?c] => destruct (conflicting_in a b c); [discriminate Hs|] end.
  match type of Hs with context [seen L ?a t f] => destruct (seen L a t f) as [w|] eqn:Hw; [|discriminate Hs] end.
  destruct (join L f v (holds w)) as [u|] eqn:Hu; [|discriminate Hs].
  destruct (value_eqb u (holds w)) eqn:E; [|discriminate Hs]. apply value_eqb_eq in E; subst u.
  destruct (seen_rises L Hl I J t Hcov Hun WI WJ Hq f w Hw) as (R & HR & Hle).
  rewrite HR. pose proof (le_trans L Hl f v (holds w) (holds R) Hu Hle) as Hv. unfold le in Hv.
  rewrite Hv, value_eqb_same. eexists; reflexivity.
Qed.
End AtLeast.

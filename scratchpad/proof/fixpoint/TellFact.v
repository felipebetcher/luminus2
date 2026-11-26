(* The step of `TellFact`: a fact told a value, joined into its group's layer, or a conflict (`told_in`, `met_conflict`). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Stdlib Require Import List Bool.
From Proof Require Import Engine fixpoint.Information fixpoint.Ends fixpoint.lemmas.Reads fixpoint.lemmas.Heads fixpoint.lemmas.Bounded.
Import ListNotations.

Section TellFact.
Variable L : language.
Definition is_tell_fact (p : prog) : Prop := exists f v k, p = TellFact f v k.
Definition sound_tell_fact : Prop := local L is_tell_fact.
Definition grows_tell_fact : Prop := grows L is_tell_fact.
Definition closed_tell_fact (s0 : state) : Prop := closed L s0 is_tell_fact.
Definition rises_tell_fact : Prop := rises L is_tell_fact.
Theorem sound_tell_fact_holds : sound_tell_fact.
Proof. apply local_of_beside. intros s i t s' A _ Ht Hp HA TA Hs. exact (tell_fact_beside L s i t s' A Hp Ht HA TA Hs). Qed.
Theorem grows_tell_fact_holds : grows_tell_fact.
Proof. generalize (ends_grow_holds L) (wf_clash_free_holds L). apply tell_fact_grows. Qed.
Theorem rises_tell_fact_holds : rises_tell_fact.
Proof.
  intros I J t s' Hl (f & v & k & Hp) Hcov Hun WI WJ Hq _ Hs. pose proof (unfailed_here _ _ _ Hun) as Hf.
  pose proof Hl as ((_ & _ & _ & _ & _ & Hc & _) & _).
  unfold step_task in Hs |- *. destruct (waits_for_ever _); [discriminate|]. destruct (ready_choice _ _); [discriminate|]. rewrite (failed_SJ I J t Hun).
  match type of Hs with context [failed_at ?a ?b] => destruct (failed_at a b); [discriminate Hs|] end.
  rewrite Hp in Hs |- *.
  destruct (fact_told L (with_tasks (state_of I) [t]) _ _ _ f v) as [a|] eqn:EI; [|discriminate Hs].
  assert (EJ : exists b, fact_told L (with_tasks (state_of J) [t]) (group_of t) (sources_of L (with_tasks (state_of J) [t]) t)
                           (block_eqb (owner L f) (works_for t)) f v = Some b).
  { unfold fact_told in EI |- *. cbv zeta in EI |- *.
    destruct (takes_tell L (with_tasks (state_of J) [t]) (group_of t) f) eqn:TJ;
      [match goal with |- context [told_in ?a ?b ?c ?d ?e] => destruct (told_in a b c d e) end; eexists; reflexivity|].
    destruct (takes_tell L (with_tasks (state_of I) [t]) (group_of t) f) eqn:TI.
    { rewrite (takes_tell_rises L I J t Hcov Hun WI WJ f TI) in TJ. discriminate. }
    destruct (negb (block_eqb (owner L f) (works_for t))); [eexists; reflexivity|].
    match type of EI with context [held L ?a ?b f] => destruct (held L a b f) as [w|] eqn:Hw; [|discriminate EI] end.
    destruct (held_rises L Hl I J t Hcov Hun WI WJ Hq f w Hw) as (R & HR & Hle). rewrite HR.
    destruct (join L f (holds R) v) as [u'|] eqn:Ju; [|eexists; reflexivity].
    destruct (join L f (holds w) v) as [u|] eqn:Jw.
    - (* the less's view held the value told: so does the more's *)
      destruct (value_eqb u (holds w)) eqn:Eu; [|discriminate EI]. apply value_eqb_eq in Eu. subst u.
      destruct (join_above L f _ _ _ Hl Jw) as [_ Hvw].
      pose proof (le_trans L Hl f _ _ _ Hvw Hle) as HvR. unfold le in HvR. rewrite Hc, HvR in Ju. injection Ju as <-.
      rewrite value_eqb_same. eexists; reflexivity.
    - (* the less met a conflict: the more, holding more, cannot join *)
      exfalso. destruct (join_above L f _ _ _ Hl Ju) as [HRu Hvu].
      destruct (join_bound L Hl f (holds w) v u' (le_trans L Hl f _ _ _ Hle HRu) Hvu) as (x & Jx & _).
      rewrite Jw in Jx. discriminate Jx. }
  destruct EJ as (b & ->). destruct (keeping _ _); eexists; reflexivity.
Qed.
End TellFact.

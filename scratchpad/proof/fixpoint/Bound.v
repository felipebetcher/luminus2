(* The step of `Bound`: a decided hole's decision read (`decision_of`). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Stdlib Require Import List Bool.
From Proof Require Import Engine fixpoint.Information fixpoint.Ends fixpoint.lemmas.Foundations fixpoint.lemmas.Reads fixpoint.lemmas.Bounded.
From Proof Require fixpoint.lemmas.Covering.
Import ListNotations.

Section Bound.
Variable L : language.
Definition is_bound (p : prog) : Prop := exists x k, p = Bound x k.
Definition sound_bound : Prop := local L is_bound.
Definition grows_bound : Prop := grows L is_bound.
Definition closed_bound (s0 : state) : Prop := closed L s0 is_bound.
Definition rises_bound : Prop := rises L is_bound.
Theorem grows_bound_holds : grows_bound.
Proof. generalize (ends_grow_holds L) (wf_clash_free_holds L). apply grows_of_replace. intros s i t s' Hp. apply read_replaces. now right; right. Qed.
Theorem sound_bound_holds : sound_bound.
Proof. apply local_of_alike. eapply steps_alike_narrower; [|apply reads_alike]. intros p H; now right; right. Qed.
Theorem rises_bound_holds : rises_bound.
Proof.
  intros I J t s' Hl (x & k & Hp) Hcov Hun WI WJ Hq _ Hs. pose proof (unfailed_here _ _ _ Hun) as Hf.
  unfold step_task in Hs |- *. destruct (waits_for_ever _); [discriminate|]. destruct (ready_choice _ _); [discriminate|]. rewrite (failed_SJ I J t Hun).
  match type of Hs with context [failed_at ?a ?b] => destruct (failed_at a b); [discriminate Hs|] end. rewrite Hp in Hs |- *.
  unfold read in Hs |- *. rewrite Hp in Hs |- *. rewrite (conflicting_SJ L J t Hq).
  match type of Hs with context [conflicting_in ?a ?b ?c] => destruct (conflicting_in a b c); [discriminate Hs|] end.
  match type of Hs with context [decision_of L ?a ?b ?c] => destruct (decision_of L a b c) as [w|] eqn:Hw; [|discriminate Hs] end.
  set (SI := with_tasks (state_of I) [t]) in *. set (SJ := with_tasks (state_of J) [t]) in *. set (g := group_of t) in *.
  set (X := decided_hole x) in *.
  (* the less holds a decision of [X] in a layer [y] on its chain *)
  destruct (decision_layer L SI g X w Hw) as (y & e & Hy & He & Hd).
  pose proof (chains_rise_holds L I J t Hcov Hun WI WJ y Hy) as HyJ.
  (* the more covers it, by the same decision in [y]'s view *)
  destruct (Hcov _ (equality_from_items I [t] y e He) ltac:(discriminate)
              ltac:(intros g' z E Hz; injection E as <-; apply (unfailed I J t Hun);
                    rewrite (chain_groups (state_of I) SI y eq_refl) in Hz; exact (chains_nest_holds L SI g y z WI Hy Hz)))
    as [(g' & E & Fy)|Hc].
  { injection E as <-. rewrite (unfailed I J t Hun y Hy) in Fy. discriminate. }
  unfold decision_in in Hd. cbn [covered] in Hc. destruct (by_rule e); [|discriminate Hd].
  destruct (decided_side L e) as [[X' v]|]; [|discriminate Hd].
  destruct (hole_eqb X X') eqn:EX; [|discriminate Hd]. apply Covering.hole_eqb_true in EX. rewrite <- EX in Hc.
  rewrite <- (decision_of_with_tasks L (state_of J) [t]) in Hc. fold SJ in Hc.
  destruct (decision_layer L SJ y X v Hc) as (z & e' & Hz & He' & Hd').
  (* so a layer on the more's chain decides [X], and the more's view reads it *)
  assert (Hg : In g (map gid (groups SJ))).
  { pose proof (wf_tasks_in_groups L SJ WJ) as T. unfold tasks_in_groups in T. cbn in T. rewrite andb_true_r in T.
    apply existsb_exists in T as (h & Hh & Eh). apply same_path_true in Eh. unfold g. rewrite <- Eh. now apply in_map. }
  destruct (decision_somewhere L SJ g X z e' WJ Hg (failed_SJ I J t Hun) (conflicting_SJ L J t Hq g (OnHole X))
              (chains_nest_holds L SJ g y z WJ HyJ Hz) He' ltac:(rewrite Hd'; discriminate)) as (w' & Hw').
  rewrite Hw'. eexists; reflexivity.
Qed.
End Bound.

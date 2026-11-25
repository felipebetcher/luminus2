(* The step of `HeadOf`: a hole read by its head: its own imitation, met with the class's member of that head (`read`, `make_parts`, the tell). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Stdlib Require Import List Bool.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.Ends fixpoint.lemmas.Foundations fixpoint.lemmas.Reads fixpoint.lemmas.Heads fixpoint.lemmas.Bounded.
Import ListNotations.

Section HeadOf.
Variable L : language.
Definition is_head_of (p : prog) : Prop := exists x k, p = HeadOf x k.
Definition sound_head_of : Prop := local L is_head_of.
Definition grows_head_of : Prop := grows L is_head_of.
Definition closed_head_of (s0 : state) : Prop := closed L s0 is_head_of.
Definition rises_head_of : Prop := rises L is_head_of.
Theorem sound_head_of_holds : sound_head_of.
Proof. apply local_of_beside. intros s i t s' A _ _ Hp HA TA Hs. exact (head_of_beside L s i t s' A Hp HA TA Hs). Qed.
Theorem grows_head_of_holds : grows_head_of.
Proof. generalize (ends_grow_holds L) (wf_clash_free_holds L). apply head_of_grows. Qed.
Theorem rises_head_of_holds : rises_head_of.
Proof.
  intros I J t s' Hl (x & k & Hp) Hcov Hun WI WJ Hq Hone Hs. pose proof (unfailed_here _ _ _ Hun) as Hf.
  unfold step_task in Hs |- *. destruct (waits_for_ever _); [discriminate|]. rewrite (failed_SJ I J t Hun).
  match type of Hs with context [failed_at ?a ?b] => destruct (failed_at a b); [discriminate Hs|] end. rewrite Hp in Hs |- *.
  unfold read in Hs |- *. rewrite Hp in Hs |- *. rewrite (conflicting_SJ L J t Hq).
  match type of Hs with context [conflicting_in ?a ?b ?c] => destruct (conflicting_in a b c); [discriminate Hs|] end.
  set (SI := with_tasks (state_of I) [t]) in *. set (SJ := with_tasks (state_of J) [t]) in *. set (g := group_of t) in *.
  destruct (class_head L SI g x) as [[h n]|] eqn:Hh; [|discriminate Hs].
  (* the less's class holds a value of a head, and so does the more's *)
  assert (Hv : exists v h' ps, In v (class_values L SJ g x) /\ shape_of L v = HeadOver h' ps).
  { unfold class_head, the_head in Hh. rewrite heads_in_fold in Hh.
    destruct (fold_left (head_step L) (class_values L SI g x) []) as [|p rest] eqn:D; [discriminate|].
    destruct (fold_heads_member L _ [] p ltac:(rewrite D; now left)) as [[]|(v & h' & ps & Hv & S)].
    exists v, h', ps. split; [|exact S]. unfold class_values, values_in in *. apply filter_In in Hv as [Hv Hn].
    apply filter_In. split; [|exact Hn]. exact (class_rises L Hl I J t Hcov Hun WI WJ _ _ Hv). }
  destruct Hv as (v & h' & ps & Hv & S).
  assert (E : exists e, class_head L SJ g x = Some e).
  { pose proof (Hone g x Hf) as O. unfold heads_of in O. unfold class_values, class_of in O.
    rewrite (store_at_groups (state_of J) SJ g eq_refl) in O. fold (class_of SJ g (of_hole L x)) in O.
    fold (class_values L SJ g x) in O. unfold class_head, the_head. rewrite heads_in_fold in O |- *.
    pose proof (fold_heads_some L _ [] v h' ps Hv S) as N.
    destruct (fold_left (head_step L) (class_values L SJ g x) []) as [|p [|q rest]]; [contradiction|eauto|cbn in O; inversion O; inversion H0]. }
  destruct E as ([h2 n2] & E). rewrite E. cbn zeta. destruct (keeping (stack t) (KeptRead x h2 n2)); eexists; reflexivity.
Qed.
End HeadOf.

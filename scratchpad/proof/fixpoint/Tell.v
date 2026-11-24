(* The step of `Tell`: a hole told a value: an equality added and the two classes met (`equate`; the meeting alone is `Meeting.v`). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Stdlib Require Import List.
From Proof Require Import Engine fixpoint.Information fixpoint.lemmas.Foundations fixpoint.lemmas.Reads.
Import ListNotations.

Section Tell.
Variable L : language.
Definition is_tell (p : prog) : Prop := exists x v k, p = Tell x v k.
Definition sound_tell : Prop := local L is_tell.
Definition grows_tell : Prop := grows L is_tell.
Definition closed_tell (s0 : state) : Prop := closed L s0 is_tell.
Definition rises_tell : Prop := rises L is_tell.

(* A tell reads the groups alone: what it waits on, where its run's tells
   are kept, and the meeting (`equated_alike`). *)
Lemma tell_within : steps_within L is_tell.
Proof.
  intros s i t s' A Hm Ht (x & v & k & Hp) HA TA Hs.
  pose proof HA as (G & W & C & X & V & K & M).
  unfold step_task in Hs |- *. rewrite (failed_alike s A _ HA).
  destruct (failed_at s (group_of t)); [discriminate|]. rewrite Hp in Hs |- *.
  assert (Ma : forall y, made_around A (group_of t) y = made_around s (group_of t) y).
  { intros y. unfold made_around. rewrite (chain_groups A s _ (eq_sym G)).
    apply existsb_ext; intros h. unfold made_of, find_group. now rewrite G. }
  assert (Sr : sources_of L A t = sources_of L s t) by (unfold sources_of, kept_sources; now rewrite M).
  (* the tell of a run that is not an equation's *)
  assert (Other :
    forall s1, match holes_in L (S (depth L v)) v with
               | Some hs => if forallb (made_around s (group_of t)) (x :: hs)
                            then let about := match origin_of t with Equating _ _ x' => x' | _ => None end in
                                 Some (equated L (replace s i [goes_on t k]) (group_of t) (Teller (sources_of L s t) about) None false (of_hole L x) v)
                            else None
               | None => Some (with_fault s (Unmeasured v))
               end = Some s1 ->
    exists s'' new, match holes_in L (S (depth L v)) v with
               | Some hs => if forallb (made_around A (group_of t)) (x :: hs)
                            then let about := match origin_of t with Equating _ _ x' => x' | _ => None end in
                                 Some (equated L (replace A 0 [goes_on t k]) (group_of t) (Teller (sources_of L A t) about) None false (of_hole L x) v)
                            else None
               | None => Some (with_fault A (Unmeasured v))
               end = Some s'' /\ same_but_tasks s1 s'' /\ incl (tasks s1) (new ++ without i (tasks s)) /\ tasks s'' = new).
  { intros s1 H1. destruct (holes_in L (S (depth L v)) v) as [hs|].
    - replace (forallb (made_around A (group_of t)) (x :: hs)) with (forallb (made_around s (group_of t)) (x :: hs))
        by (generalize (x :: hs); intros l; induction l as [|y l IH]; cbn; [reflexivity|]; now rewrite Ma, IH).
      destruct (forallb _ _); [|discriminate].
      cbv zeta in H1. match type of H1 with Some ?X = Some _ => assert (E1 : s1 = X) by congruence end. subst s1. rewrite Sr.
      destruct (equated_alike L (replace s i [goes_on t k]) (replace A 0 [goes_on t k]) (group_of t)
                 (Teller (sources_of L s t) (match origin_of t with Equating _ _ x' => x' | _ => None end)) None false
                 (of_hole L x) v G M) as [Gr [added [_ [(T1 & W1 & C1 & X1 & V1 & K1 & _ & M1) (T2 & W2 & C2 & X2 & V2 & K2 & _ & M2)]]]].
      eexists; exists (added ++ [goes_on t k]). split; [reflexivity|]. split.
      + cbn [awaiting choices aside verdicts conflicts mode_of replace with_tasks] in W1, C1, X1, V1, K1, M1, W2, C2, X2, V2, K2, M2.
        unfold same_but_tasks; cbv zeta. repeat split; first [exact Gr|congruence].
      + rewrite T1, T2. split; [cbn; rewrite <- app_assoc; apply incl_refl|].
        now rewrite (tasks_replace_alone A t 0 _ TA eq_refl).
    - injection H1 as <-. eexists; exists []. split; [reflexivity|]. split; [|split; [intros u []|reflexivity]].
      unfold same_but_tasks, with_fault; cbn. repeat split; assumption. }
  destruct (stack t) as [|[] rest]; try exact (Other s' Hs).
  injection Hs as <-. eexists; eexists; split; [reflexivity|]. split; [now apply replace_alike|].
  split; [apply incl_refl|exact (tasks_replace_alone A t 0 _ TA eq_refl)].
Qed.

Theorem sound_tell_holds : sound_tell.
Proof. apply local_of_within, tell_within. Qed.
End Tell.

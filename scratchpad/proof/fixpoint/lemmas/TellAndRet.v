(* What the steps of `Tell` and `Ret` are proved from. A tell reads the
   groups alone: in an equation's run it keeps what it tells in its frame;
   elsewhere it reads the holes made around and meets the two classes
   (`meeting_alike`), each a function of the groups. *)
From Stdlib Require Import List.
From Proof Require Import Engine fixpoint.Information fixpoint.lemmas.Foundations fixpoint.lemmas.Reads
  fixpoint.lemmas.Assembly.
Import ListNotations.

Lemma made_around_groups s1 s2 g : groups s1 = groups s2 -> made_around s1 g = made_around s2 g.
Proof. intros H. unfold made_around, made_of, find_group. now rewrite (chain_groups _ _ _ H), H. Qed.

Section Tell.
Variable L : language.

Lemma tell_alike : steps_alike L (fun p => exists x v k, p = Tell x v k).
Proof.
  intros s i t s' A Hm Ht (x & v & k & Hp) HA TA Hs.
  assert (G := proj1 HA).
  assert (Hsrc : sources_of L A t = sources_of L s t).
  { destruct HA as (_ & _ & _ & _ & _ & _ & M). unfold sources_of, kept_sources. now rewrite M. }
  unfold step_task in Hs |- *. rewrite (failed_alike s A _ HA).
  destruct (failed_at s (group_of t)); [discriminate|]. rewrite Hp in Hs |- *. revert Hs.
  rewrite (store_at_groups A s _ (eq_sym G)), (made_around_groups A s _ (eq_sym G)), Hsrc.
  (* the tell of an equation's run, kept in its frame *)
  assert (Hkept : forall t', exists s'' new, Some (replace A 0 [t']) = Some s'' /\
            same_but_tasks (replace s i [t']) s'' /\ tasks (replace s i [t']) = new ++ without i (tasks s) /\ tasks s'' = new).
  { intros t'. eexists; eexists; split; [reflexivity|]. split; [now apply replace_alike|].
    split; [reflexivity|exact (tasks_replace_alone A t 0 _ TA eq_refl)]. }
  (* any other tell: the same meeting on the same groups *)
  assert (Hmeet : forall by_, exists s'' new,
            Some (equate L tell_fuel (replace A 0 [stays t k]) (group_of t) by_ None false (of_hole L x) v) = Some s'' /\
            same_but_tasks (equate L tell_fuel (replace s i [stays t k]) (group_of t) by_ None false (of_hole L x) v) s'' /\
            tasks (equate L tell_fuel (replace s i [stays t k]) (group_of t) by_ None false (of_hole L x) v) = new ++ without i (tasks s) /\
            tasks s'' = new).
  { intros by_.
    destruct (proj1 (meeting_alike L tell_fuel) (replace s i [stays t k]) (replace A 0 [stays t k]) (group_of t)
                by_ None false (of_hole L x) v) as [G' [added [_ [A1 A2]]]]; [exact G|].
    destruct A1 as (T1 & W1 & X1 & S1 & V1 & C1 & _ & M1), A2 as (T2 & W2 & X2 & S2 & V2 & C2 & _ & M2).
    destruct (replace_alike s A i 0 [stays t k] HA) as (_ & W & X & S & V & C & M).
    eexists; exists (added ++ [stays t k]). split; [reflexivity|].
    split; [unfold same_but_tasks; repeat split; congruence|].
    split; [rewrite T1, <- app_assoc; reflexivity|].
    rewrite T2. f_equal. exact (tasks_replace_alone A t 0 _ TA eq_refl). }
  destruct (stack t) as [|fr rest]; [|destruct fr].
  all: lazymatch goal with
       | |- Some _ = Some _ -> _ => intros Hs; apply some_eq in Hs; subst s'; apply Hkept
       | |- _ => destruct (holes_in L _ v) as [hs|]; [destruct (forallb _ _)|];
                 intros Hs; [apply some_eq in Hs; subst s'; apply Hmeet|discriminate Hs|discriminate Hs]
       end.
Qed.
End Tell.

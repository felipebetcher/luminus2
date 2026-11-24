(* The step of `Tell`: a hole told a value: an equality added and the two classes met (`equate`; the meeting alone is `Meeting.v`). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Stdlib Require Import List.
From Proof Require Import Engine fixpoint.Information fixpoint.lemmas.Foundations fixpoint.lemmas.TellAndRet.
Import ListNotations.

Section Tell.
Variable L : language.
Definition is_tell (p : prog) : Prop := exists x v k, p = Tell x v k.
Definition sound_tell : Prop := local L is_tell.
Definition grows_tell : Prop := grows L is_tell.
Definition closed_tell (s0 : state) : Prop := closed L s0 is_tell.
Definition rises_tell : Prop := rises L is_tell.

(* A tell reads the groups alone: in an equation's run it only keeps what
   it tells, and elsewhere it reads the holes made around and meets the two
   classes (`meeting_alike`), each a function of the groups, which the
   items of a well-formed state give back. *)
Theorem sound_tell_holds : sound_tell.
Proof.
  intros s i t s' Hl Hm Hwf Ht (x & v & k & Hp) Hs.
  set (S := with_tasks (state_of (items_of s)) [t]).
  assert (HG : groups S = groups s) by exact (groups_of_items L s Hwf).
  assert (HC : conflicts S = conflicts s) by exact (conflicts_of_items s).
  assert (HM : mode_of S = Running) by reflexivity.
  assert (Hf : failed_at S (group_of t) = failed_at s (group_of t)) by now apply failed_at_of_groups.
  assert (Hst : store_at S (group_of t) = store_at s (group_of t)) by now apply store_at_groups.
  assert (Hma : made_around S (group_of t) = made_around s (group_of t)) by now apply made_around_groups.
  assert (Hsrc : sources_of L S t = sources_of L s t) by (unfold sources_of, kept_sources; now rewrite Hm).
  revert Hs. unfold step_task. rewrite Hf, Hp, Hst, Hma, Hsrc.
  destruct (failed_at s (group_of t)); [discriminate|].
  (* the tell of an equation's run, kept in its frame *)
  assert (Hkept : forall t', exists s'', Some (replace S 0 [t']) = Some s'' /\
            forall j, In j (items_of (step_ends L (replace s i [t']))) -> In j (items_of s) \/ In j (items_of (step_ends L s''))).
  { intros t'. eexists; split; [reflexivity|]. apply local_of_ends; unfold replace, with_tasks; cbn [groups conflicts mode_of tasks awaiting choices aside verdicts]; try congruence.
    intros u [<-|Hu]; [right; now left|left; now apply (in_without' i)]. }
  (* any other tell: the same meeting on the same groups *)
  assert (Hmeet : forall about, exists s'', Some (equate L tell_fuel (replace S 0 [stays t k]) (group_of t)
                                                 (Teller (sources_of L s t) about) None false (of_hole L x) v) = Some s'' /\
            forall j, In j (items_of (step_ends L (equate L tell_fuel (replace s i [stays t k]) (group_of t)
                                                     (Teller (sources_of L s t) about) None false (of_hole L x) v))) ->
                      In j (items_of s) \/ In j (items_of (step_ends L s''))).
  { intros about. eexists; split; [reflexivity|].
    destruct (proj1 (meeting_alike L tell_fuel) (replace s i [stays t k]) (replace S 0 [stays t k]) (group_of t)
                (Teller (sources_of L s t) about) None false (of_hole L x) v) as [G [added [_ [A1 A2]]]];
      [unfold replace, with_tasks; cbn [groups]; congruence|].
    destruct A1 as (T1 & W1 & X1 & S1 & V1 & C1 & _ & M1), A2 as (T2 & _ & _ & _ & _ & C2 & _ & M2).
    assert (C0 : conflicts (replace s i [stays t k]) = conflicts (replace S 0 [stays t k])) by exact (eq_sym HC).
    assert (M0 : mode_of (replace s i [stays t k]) = mode_of (replace S 0 [stays t k])) by exact (eq_trans Hm (eq_sym HM)).
    apply local_of_ends; try congruence; try exact W1; try exact X1; try exact S1; try exact V1.
    intros u Hu. rewrite T1 in Hu. rewrite T2. unfold replace, with_tasks in Hu |- *; cbn [tasks app] in Hu |- *.
    apply in_app_or in Hu as [Hu|[<-|Hu]].
    - right. apply in_or_app. now left.
    - right. apply in_or_app. right. now left.
    - left. now apply (in_without' i).
    }
  destruct (stack t) as [|fr rest]; [|destruct fr].
  all: lazymatch goal with
       | |- Some _ = Some _ -> _ => intros Hs; apply some_inj in Hs; subst s'; apply Hkept
       | |- _ => destruct (holes_in L _ v) as [hs|]; [destruct (forallb _ _)|];
                 intros Hs; [apply some_inj in Hs; subst s'; apply Hmeet|discriminate Hs|discriminate Hs]
       end.
Qed.
End Tell.

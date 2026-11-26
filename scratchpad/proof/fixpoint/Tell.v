(* The step of `Tell`: a hole told a value: an equality added and the two classes met (`equate`; the meeting alone is `Meeting.v`). Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Stdlib Require Import List.
From Proof Require Import Engine fixpoint.Information fixpoint.Ends fixpoint.Meeting fixpoint.lemmas.Foundations fixpoint.lemmas.Equate
  fixpoint.lemmas.Reads fixpoint.lemmas.Heads fixpoint.lemmas.Bounded.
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
  unfold step_task in Hs |- *. destruct (waits_for_ever _); [discriminate|]. destruct (ready_choice _ _); [discriminate|]. rewrite (failed_alike s A _ HA).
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
  destruct (keeping (stack t) _); [|exact (Other s' Hs)].
  injection Hs as <-. unfold kept_step. eexists; eexists; split; [reflexivity|]. split; [now apply replace_alike|].
  split; [apply incl_refl|exact (tasks_replace_alone A t 0 _ TA eq_refl)].
Qed.

Theorem sound_tell_holds : sound_tell.
Proof. apply local_of_within, tell_within. Qed.

(* A tell that decides nothing keeps the names apart and what is covered
   (`meeting_grows`). *)
Lemma tell_grows x g by0 kept a b j : laws L -> names_apart x -> covered L x j ->
  names_apart (equated L x g by0 kept false a b) /\ covered L (equated L x g by0 kept false a b) j.
Proof.
  intros Hl D Hj. unfold equated. split.
  - destruct (proj1 (meeting_grown L (meeting_depth L x a b)) x g by0 kept false a b D) as [Gr|[E _]];
      [exact (names_apart_grown _ _ _ (proj1 Gr) D)|discriminate E].
  - apply (meeting_grows_holds L); [exact Hl|exact D|intros E; discriminate E|exact Hj].
Qed.

(* A fault ends the run: no step past it keeps anything. *)
Lemma faulted_ends x f : faulted (step_ends L (with_fault x f)) = Some f.
Proof.
  destruct (ends_read_groups_holds L (with_fault x f) (with_fault x f) eq_refl eq_refl eq_refl) as (_ & _ & _ & _ & _ & _ & _ & F).
  exact F.
Qed.

Theorem grows_tell_holds : grows_tell.
Proof. generalize (ends_grow_holds L) (wf_clash_free_holds L).
  intros Hends Hcf s i t s' Hl Hm Hwf Ht (x & v & k & Hp) Hs Hf j Hj Hne.
  pose proof (wf_names_apart L s Hwf) as D.
  unfold step_task in Hs. destruct (waits_for_ever _); [discriminate|]. destruct (ready_choice _ _); [discriminate|]. destruct (failed_at s (group_of t)); [discriminate|]. rewrite Hp in Hs.
  assert (Other : match holes_in L (S (depth L v)) v with
                  | Some hs => if forallb (made_around s (group_of t)) (x :: hs)
                               then let about := match origin_of t with Equating _ _ x' => x' | _ => None end in
                                    Some (equated L (replace s i [goes_on t k]) (group_of t) (Teller (sources_of L s t) about) None false (of_hole L x) v)
                               else None
                  | None => Some (with_fault s (Unmeasured v))
                  end = Some s' -> covered L (step_ends L s') j).
  { intros H1. destruct (holes_in L (S (depth L v)) v) as [hs|].
    - destruct (forallb _ _); [|discriminate]. cbv zeta in H1.
      match type of H1 with Some ?X = Some _ => assert (E1 : s' = X) by congruence end. subst s'.
      destruct (tell_grows (replace s i [goes_on t k]) (group_of t)
                  (Teller (sources_of L s t) (match origin_of t with Equating _ _ x' => x' | _ => None end)) None
                  (of_hole L x) v j Hl D (covered_replace L s i t _ j Hl Hwf Hm Hcf Ht Hj Hne)) as [D' C].
      now apply Hends.
    - injection H1 as <-. now rewrite faulted_ends in Hf. }
  destruct (keeping (stack t) _); [|exact (Other Hs)].
  injection Hs as <-. unfold kept_step. apply Hends; [exact Hl|exact D|]. now apply (covered_replace L s i t).
Qed.

(* A tell waits only until every hole it names is made around its group,
   which more information holds too (`made_around_rises`). *)
Theorem rises_tell_holds : rises_tell.
Proof.
  intros I J t s' Hl (x & v & k & Hp) Hcov Hun WI WJ _ _ Hs. pose proof (unfailed_here _ _ _ Hun) as Hf.
  unfold step_task in Hs |- *. destruct (waits_for_ever _); [discriminate|]. destruct (ready_choice _ _); [discriminate|].
  rewrite (failed_at_groups (with_tasks (state_of J) [t]) (state_of J) _ eq_refl), Hf.
  destruct (failed_at (with_tasks (state_of I) [t]) (group_of t)); [discriminate|]. rewrite Hp in Hs |- *.
  destruct (keeping (stack t) _); [eexists; reflexivity|];
    (destruct (holes_in L (S (depth L v)) v) as [hs|]; [|eexists; reflexivity]);
    (destruct (forallb (made_around (with_tasks (state_of I) [t]) (group_of t)) (x :: hs)) eqn:E; [|discriminate]);
    (replace (forallb (made_around (with_tasks (state_of J) [t]) (group_of t)) (x :: hs)) with true; [eexists; reflexivity|]);
    symmetry; apply forallb_forall; intros y Hy; rewrite forallb_forall in E;
    exact (made_around_rises L I J t y Hcov Hun WI WJ (E y Hy)).
Qed.
End Tell.

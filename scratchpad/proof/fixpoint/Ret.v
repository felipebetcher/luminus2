(* The step of `Ret`: the end of a run: an answer returned to its frame (`back_to`): to the asker, to a group's body, to a required answer, to an equation or an action's run. Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Stdlib Require Import List.
From Proof Require Import Engine fixpoint.Information fixpoint.lemmas.Foundations fixpoint.lemmas.Reads.
Import ListNotations.

Section Ret.
Variable L : language.
Definition is_ret (p : prog) : Prop := exists r, p = Ret r.
Definition sound_ret : Prop := local L is_ret.
Definition grows_ret : Prop := grows L is_ret.
Definition closed_ret (s0 : state) : Prop := closed L s0 is_ret.
Definition rises_ret : Prop := rises L is_ret.

(* A return steps wherever its group has not failed, but where its frame is
   a block's or another group's body: neither reads the information. *)
Theorem rises_ret_holds : rises_ret.
Proof.
  intros I J t s' _ [r Hr] _ HJ _ Hs.
  assert (Hf : failed_at (with_tasks (state_of J) [t]) (group_of t) = false)
    by (rewrite <- HJ; now apply failed_at_groups).
  revert Hs. unfold step_task. rewrite Hf, Hr.
  destruct (failed_at (with_tasks (state_of I) [t]) (group_of t)); [discriminate|].
  destruct (stack t) as [|[] ?]; try destruct (same_path (group_of t) _); try destruct l;
    intros H; try discriminate; eexists; reflexivity.
Qed.

(* A return to its frame reads the groups alone: the group whose body it
   ends, whether a required answer agrees, and an equation's acceptance,
   which tells as any tell does (`equated_alike`). A block's question
   returns by the block's own step, not by this one. *)
Lemma back_to_within s A i t r : mode_of s = Running -> same_but_tasks s A -> tasks A = [t] ->
  (forall b rest, stack t <> BlockOf b :: rest) ->
  exists new, same_but_tasks (back_to L s i t r) (back_to L A 0 t r) /\
    incl (tasks (back_to L s i t r)) (new ++ without i (tasks s)) /\ tasks (back_to L A 0 t r) = new.
Proof.
  intros Hm HA TA NB. pose proof HA as (G & W & C & X & V & K & M).
  assert (R : same_but_tasks (replace s i []) (replace A 0 [])) by now apply replace_alike.
  assert (TR : tasks (replace A 0 []) = []) by exact (tasks_replace_alone A t 0 _ TA eq_refl).
  assert (Sr : sources_of L A t = sources_of L s t) by (unfold sources_of, kept_sources; now rewrite M).
  (* a step that only replaces the task *)
  assert (Rep : forall ts, exists new, same_but_tasks (replace s i ts) (replace A 0 ts) /\
                  incl (tasks (replace s i ts)) (new ++ without i (tasks s)) /\ tasks (replace A 0 ts) = new).
  { intros ts. exists ts. split; [now apply replace_alike|]. split; [apply incl_refl|exact (tasks_replace_alone A t 0 _ TA eq_refl)]. }
  (* a conflict met where the task was *)
  assert (Met : forall g c on, exists new, same_but_tasks (met_conflict (replace s i []) g c on) (met_conflict (replace A 0 []) g c on) /\
                  incl (tasks (met_conflict (replace s i []) g c on)) (new ++ without i (tasks s)) /\
                  tasks (met_conflict (replace A 0 []) g c on) = new).
  { intros g c on. destruct (met_conflict_same _ _ g c on R) as (S & T1 & T2). exists []. split; [exact S|].
    rewrite T1, T2, TR. split; [apply incl_refl|reflexivity]. }
  unfold back_to. rewrite Sr. destruct (stack t) as [|fr rest] eqn:St; [apply Rep|].
  destruct fr as [k op nm|g|q a|a b about told|a|b]; try apply Rep.
  - replace (find_group A g) with (find_group s g) by (unfold find_group; now rewrite G).
    destruct (find_group s g) as [h|]; [|apply Rep]. destruct (is_failed h); [apply Rep|].
    exists []. split; [unfold same_but_tasks, set_group, with_groups in *; cbn in *; rewrite G; repeat split; assumption|].
    cbn. rewrite TA. split; [apply incl_refl|reflexivity].
  - destruct (agrees L q a r); [apply Rep|apply Met].
  - destruct r as [v|d|]; [|destruct about as [x|]; [|apply Met]|destruct about as [x|]; [|apply Met]].
    + unfold tell.
      pose proof (fold_alike told
                    (fun s' e => equated L s' (group_of t) (Teller (sources_of L s t) about) None false (fst e) (snd e))
                    (fun s' e => equated L s' (group_of t) (Teller (sources_of L s t) about) None false (fst e) (snd e))
                    (replace s i []) (replace A 0 []) _ _
                    (fun e b1 b2 Hb Hbm => equated_alike L b1 b2 _ _ _ _ _ _ Hb Hbm) M
                    (equated_alike L (replace s i []) (replace A 0 []) (group_of t) (Teller (sources_of L s t) None) None false a b
                       G M)) as F.
      destruct (meeting_same _ _ _ _ R F) as (added & S & T1 & T2).
      exists added. split; [exact S|]. rewrite T1, T2, TR, app_nil_r. split; [apply incl_refl|reflexivity].
    + exists []. destruct (with_fault_same _ _ (OneHoleTwoUnknowns x) R) as [S T]. split; [exact S|].
      rewrite T. split; [intros u []|reflexivity].
    + exists []. destruct (with_fault_same _ _ (OneHoleTwoUnknowns x) R) as [S T]. split; [exact S|].
      rewrite T. split; [intros u []|reflexivity].
  - exfalso. exact (NB b rest eq_refl).
Qed.

Lemma ret_within : steps_within L is_ret.
Proof.
  intros s i t s' A Hm Ht (r & Hp) HA TA Hs.
  unfold step_task in Hs |- *. rewrite (failed_alike s A _ HA).
  destruct (failed_at s (group_of t)); [discriminate|]. rewrite Hp in Hs |- *.
  assert (Go : (forall b rest, stack t <> BlockOf b :: rest) -> Some (back_to L s i t r) = Some s' ->
               exists s'' new, Some (back_to L A 0 t r) = Some s'' /\ same_but_tasks s' s'' /\
                 incl (tasks s') (new ++ without i (tasks s)) /\ tasks s'' = new).
  { intros NB E. assert (E' : s' = back_to L s i t r) by congruence. subst s'.
    destruct (back_to_within s A i t r Hm HA TA NB) as (new & S & T1 & T2). eexists; exists new.
    split; [reflexivity|]. split; [exact S|]. split; assumption. }
  destruct (stack t) as [|fr rest] eqn:St; [apply Go; [intros b rest E; discriminate E|exact Hs]|].
  destruct fr; try (apply Go; [intros b' rest' E; injection E as E; discriminate E|exact Hs]).
  - destruct (same_path (group_of t) g); [|discriminate]. apply Go; [intros b' rest' E; injection E as E; discriminate E|exact Hs].
  - discriminate.
Qed.

Theorem sound_ret_holds : sound_ret.
Proof. apply local_of_within, ret_within. Qed.
End Ret.

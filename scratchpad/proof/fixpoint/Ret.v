(* The step of `Ret`: the end of a run: an answer returned to its frame (`back_to`): to the asker, to a group's body, to a required answer, to an equation or an action's run. Its four parts of the fixed point:
   what the step reads, that it keeps what the state held, that a state at
   rest is closed under it, and that it rises with the information. *)
From Stdlib Require Import List.
From Proof Require Import Engine fixpoint.Information fixpoint.Ends fixpoint.Tell fixpoint.lemmas.Foundations fixpoint.lemmas.Equate
  fixpoint.lemmas.Reads fixpoint.lemmas.Heads.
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
  revert Hs. unfold step_task. destruct (waits_for_ever L t); [intros; discriminate|]. rewrite Hf, Hr.
  destruct (failed_at (with_tasks (state_of I) [t]) (group_of t)); [discriminate|].
  destruct (stack t) as [|[] ?]; try destruct (same_path (group_of t) _); try destruct l;
    intros H; try discriminate; eexists; reflexivity.
Qed.

(* A hole made, the parts of an imitation made, and a read by head each
   write the groups alone: from two states of one groups and mode, two
   states of one groups, adding the same equation tasks. *)
Lemma made_in_alike s1 s2 g x : groups s1 = groups s2 -> alike_meeting s1 s2 (made_in s1 g x) (made_in s2 g x).
Proof. intros H. unfold made_in. now apply edit_group_alike. Qed.

Lemma make_parts_alike s1 s2 g x h n : groups s1 = groups s2 -> mode_of s1 = mode_of s2 ->
  alike_meeting s1 s2 (make_parts s1 g x h n) (make_parts s2 g x h n).
Proof.
  intros G M. unfold make_parts.
  assert (Hk : forall k, kind_at s1 k = kind_at s2 k) by (intros k; unfold kind_at, find_group; now rewrite G).
  rewrite (chain_groups _ _ g G).
  assert (Sc : filter (fun y0 => match kind_at s1 y0 with Trial _ => true | _ => false end) (chain s2 g)
             = filter (fun y0 => match kind_at s2 y0 with Trial _ => true | _ => false end) (chain s2 g))
    by (apply filter_ext'; intros k; now rewrite Hk).
  rewrite Sc, G.
  assert (Mk : forall sc, filter (fun k => existsb (hole_eqb x) (made k) && within s1 (gid k) sc) (groups s2)
                        = filter (fun k => existsb (hole_eqb x) (made k) && within s2 (gid k) sc) (groups s2))
    by (intros sc; apply filter_ext'; intros k; now rewrite (within_groups s1 s2 _ _ G)).
  rewrite Mk.
  apply fold_alike; [|exact M|now apply alike_meeting_refl].
  intros k b1 b2 Gb Mb. apply fold_alike; [|exact Mb|now apply alike_meeting_refl].
  intros p c1 c2 Gc _. now apply made_in_alike.
Qed.

Lemma read_head_alike s1 s2 g from x h n : groups s1 = groups s2 -> mode_of s1 = mode_of s2 ->
  alike_meeting s1 s2 (read_head L s1 g from x h n) (read_head L s2 g from x h n).
Proof.
  intros G M. unfold read_head. rewrite (same_class_groups _ _ _ _ _ G).
  pose proof (edit_group_alike s1 s2 g (fun k => with_heads_read k (x :: heads_read k)) G) as E.
  destruct (same_class s2 g (of_hole L x) (imitation L x h n)); [exact E|].
  eapply alike_meeting_trans; [exact E|].
  destruct (alike_meeting_mode _ _ _ _ E) as [M1 M2].
  assert (ME : mode_of (edit_group s1 g (fun k => with_heads_read k (x :: heads_read k)))
             = mode_of (edit_group s2 g (fun k => with_heads_read k (x :: heads_read k)))) by congruence.
  pose proof (make_parts_alike _ _ g x h n (proj1 E) ME) as P.
  eapply alike_meeting_trans; [exact P|].
  destruct (alike_meeting_mode _ _ _ _ P) as [P1 P2].
  unfold tell. apply equated_alike; [exact (proj1 P)|congruence].
Qed.

(* A task returns to a group's body only where the group has no outcome
   yet, or has failed: a group's body is one task, which ends where it
   returns. `well_formed` does not hold this, and without it a return
   writes the group's outcome over the one it held (`grows_ret_fails`,
   fixpoint/lemmas/RetCounterexamples.v). *)
Definition body_unanswered (s : state) (t : task) : Prop :=
  forall g rest h, stack t = MainOf g :: rest -> find_group s g = Some h -> main h = None \/ is_failed h = true.
Definition grows_ret_given : Prop :=
  forall s i t s', laws L -> mode_of s = Running -> wf L s -> nth_error (tasks s) i = Some t -> is_ret (program t) ->
    body_unanswered s t -> step_task L s i t = Some s' -> faulted (step_ends L s') = None ->
    forall j, In j (items_of s) -> j <> ITask t -> covered L (step_ends L s') j.

(* A step that only grows the groups, and adds no equation, keeps what is
   covered and the names apart. *)
Lemma grown_covers x r j : names_apart x -> grown (fun _ => False) x r -> covered L x j -> names_apart r /\ covered L r j.
Proof.
  intros D G C. split; [exact (names_apart_grown _ _ _ (proj1 G) D)|].
  apply (covered_grown L (fun _ => False) x); [exact D|exact G| |exact C].
  intros g y w Hw. rewrite (decision_of_grown L _ _ _ (proj1 G)); [exact Hw|]. intros e [].
Qed.

End Ret.

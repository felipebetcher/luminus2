(* What the verbs `HeadOf`, `Decide`, `TellFact` and `Attempt` are proved
   from. A step of `Attempt` replaces its task and adds a group, a task
   and a waiter, so it keeps what the state held where the end of a step
   does (`ends_grow`); it is taken wherever its group has not failed and
   its run is no choice's, so it rises with any information. *)
From Stdlib Require Import List Bool PeanoNat.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.lemmas.Foundations fixpoint.Ends fixpoint.lemmas.Reads.
Import ListNotations.

(* An attempt's program. *)
Definition is_attempt_prog (p : prog) : Prop := exists body k, p = Attempt body k.

Section Heads.
Variable L : language.

(* A state that adds a task, a group and a waiter in front holds what the
   state held. *)
Lemma items_opened s u h w f m j :
  In j (items_of s) ->
  In j (items_of (State (u :: tasks s) (h :: groups s) (w :: awaiting s) (choices s) (aside s) (verdicts s) (conflicts s) f m)).
Proof.
  unfold items_of; simpl. intros Hj.
  apply in_app_or in Hj as [Hj|Hj]; [right; apply in_or_app; left; apply in_or_app; now right|].
  right. apply in_or_app; right.
  apply in_app_or in Hj as [Hj|Hj]; [now right; apply in_or_app; left|].
  right. apply in_or_app; right.
  apply in_app_or in Hj as [Hj|Hj]; [now right; apply in_or_app; left|].
  right. apply in_or_app; now right.
Qed.

(* A step of an attempt opens it, where it steps at all. *)
Lemma attempt_step s i t body k s' :
  program t = Attempt body k -> step_task L s i t = Some s' ->
  failed_at s (group_of t) = false /\ choosing L t = false /\ s' = attempted L s i t body k.
Proof.
  intros Hp Hs. unfold step_task in Hs. rewrite Hp in Hs.
  destruct (failed_at s (group_of t)); [discriminate|].
  destruct (choosing L t); [discriminate|]. now injection Hs as <-.
Qed.
Lemma same_path_sym a b : same_path a b = same_path b a.
Proof. revert b; induction a as [|x a IH]; destruct b as [|y b]; simpl; try reflexivity. now rewrite Nat.eqb_sym, IH. Qed.

(* The group an attempt opens has a name no group holds, in a well-formed
   state. *)
Lemma attempted_names_apart s i t body k : wf L s -> nth_error (tasks s) i = Some t -> program t = Attempt body k ->
  names_apart (attempted L s i t body k).
Proof.
  intros Hwf Ht Hp.
  pose proof (wf_opened_fresh L s Hwf) as Hfresh. pose proof (wf_names_apart L s Hwf) as Hnames.
  unfold opened_fresh in Hfresh. unfold names_apart in Hnames.
  rewrite forallb_forall in Hfresh. specialize (Hfresh t (nth_error_In _ _ Ht)). rewrite Hp in Hfresh.
  unfold names_apart, attempted. simpl. rewrite Hnames, andb_true_r.
  replace (existsb (same_path (advance (name t))) (map gid (groups s)))
    with (existsb (fun h => same_path (gid h) (advance (name t)) || false) (groups s)); [exact Hfresh|].
  clear. induction (groups s) as [|h gs IH]; simpl; [reflexivity|]. now rewrite IH, same_path_sym, orb_false_r.
Qed.

(* What reads the frame of a group reads the groups alone. *)
Lemma frame_kind_groups s1 s2 g : groups s1 = groups s2 -> kind_at s1 (frame_of s1 g) = kind_at s2 (frame_of s2 g).
Proof.
  intros H. unfold frame_of, through, kind_at, find_group. rewrite (chain_groups _ _ _ H). now rewrite H.
Qed.

(* An attempt steps alike in a state and in the information it holds,
   beside the attempt alone: it opens the same group, task and waiter. *)
Lemma attempt_alike : steps_alike L is_attempt_prog.
Proof.
  intros s i t s' A _ _ (body & k & Hp) HA TA Hs.
  destruct (attempt_step s i t body k s' Hp Hs) as (Hf & Hc & ->).
  exists (attempted L A 0 t body k), [Task body [MainOf (advance (name t))] (asked t) (advance (name t)) (0 :: advance (name t))
                                           (works_for t) (origin_of t) (depends t)]. split.
  - unfold step_task. rewrite (failed_alike s A _ HA), Hf, Hp, Hc. reflexivity.
  - unfold attempted. cbv zeta. rewrite (frame_kind_groups s A _ (proj1 HA)).
    destruct HA as (G & W & C & X & V & K & M).
    split; [unfold same_but_tasks; cbn; repeat split; first [f_equal; assumption | assumption]|].
    split; [cbn; reflexivity|]. cbn. rewrite TA. reflexivity.
Qed.
End Heads.

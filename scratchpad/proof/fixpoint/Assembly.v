(* The parts assembled: the four statements of every verb give them for
   every step (proved here), and soundness, completeness and the frontier
   give the end of propagation (stated, each for a session). *)
From Stdlib Require Import List Relations.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.lemmas.Assembly
  fixpoint.Ret fixpoint.Ask fixpoint.Require fixpoint.AtLeast fixpoint.FinalValue fixpoint.HeadOf fixpoint.Bound
  fixpoint.MakeHole fixpoint.MakeDecided fixpoint.Tell fixpoint.TellFact fixpoint.Decide fixpoint.Post fixpoint.Attempt
  fixpoint.AtBarrier.

Section Assembly.
Variable L : language.

(* Every program is of one verb. *)
Lemma verbs_cover p :
  is_ret p \/ is_ask p \/ is_require p \/ is_at_least p \/ is_final_value p \/ is_head_of p \/ is_bound p \/
  is_make_hole p \/ is_make_decided p \/ is_tell p \/ is_tell_fact p \/ is_decide p \/ is_post p \/ is_attempt p \/
  is_at_barrier p.
Proof.
  unfold is_ret, is_ask, is_require, is_at_least, is_final_value, is_head_of, is_bound, is_make_hole,
    is_make_decided, is_tell, is_tell_fact, is_decide, is_post, is_attempt, is_at_barrier.
  destruct p;
    repeat (first [ left; solve [ repeat eexists; reflexivity ] | right ]);
    solve [ repeat eexists; reflexivity ].
Qed.

(* Each part holds of two verbs where it holds of each, and of every step
   where it holds of every verb. The proofs name no premise but the
   verb's, so a premise added to a template leaves them as they are. *)
Ltac part_or HP HQ :=
  intros; cbn beta in *;
  match goal with H : ?P _ \/ ?Q _ |- _ => destruct H end; [eapply HP|eapply HQ]; eassumption.
Ltac part_all Hc HP := intros; eapply HP; try eassumption; apply Hc.
Lemma local_or (P Q : prog -> Prop) : local L P -> local L Q -> local L (fun p => P p \/ Q p).
Proof. intros HP HQ; unfold local; part_or HP HQ. Qed.
Lemma local_all (P : prog -> Prop) : (forall p, P p) -> local L P -> local L (fun _ => True).
Proof. intros Hc HP; unfold local; part_all Hc HP. Qed.
Lemma grows_or (P Q : prog -> Prop) : grows L P -> grows L Q -> grows L (fun p => P p \/ Q p).
Proof. intros HP HQ; unfold grows; part_or HP HQ. Qed.
Lemma grows_all (P : prog -> Prop) : (forall p, P p) -> grows L P -> grows L (fun _ => True).
Proof. intros Hc HP; unfold grows; part_all Hc HP. Qed.
Lemma closed_or s0 (P Q : prog -> Prop) : closed L s0 P -> closed L s0 Q -> closed L s0 (fun p => P p \/ Q p).
Proof. intros HP HQ; unfold closed; part_or HP HQ. Qed.
Lemma closed_all s0 (P : prog -> Prop) : (forall p, P p) -> closed L s0 P -> closed L s0 (fun _ => True).
Proof. intros Hc HP; unfold closed; part_all Hc HP. Qed.
Lemma rises_or (P Q : prog -> Prop) : rises L P -> rises L Q -> rises L (fun p => P p \/ Q p).
Proof. intros HP HQ; unfold rises; part_or HP HQ. Qed.
Lemma rises_all (P : prog -> Prop) : (forall p, P p) -> rises L P -> rises L (fun _ => True).
Proof. intros Hc HP; unfold rises; part_all Hc HP. Qed.

Theorem local_of_verbs :
  sound_ret L -> sound_ask L -> sound_require L -> sound_at_least L -> sound_final_value L -> sound_head_of L ->
  sound_bound L -> sound_make_hole L -> sound_make_decided L -> sound_tell L -> sound_tell_fact L -> sound_decide L ->
  sound_post L -> sound_attempt L -> local L (fun _ => True).
Proof.
  intros. apply (local_all _ verbs_cover).
  repeat (apply local_or; [assumption|]). apply sound_at_barrier.
Qed.

Theorem grows_of_verbs :
  grows_ret L -> grows_ask L -> grows_require L -> grows_at_least L -> grows_final_value L -> grows_head_of L ->
  grows_bound L -> grows_make_hole L -> grows_make_decided L -> grows_tell L -> grows_tell_fact L -> grows_decide L ->
  grows_post L -> grows_attempt L -> grows L (fun _ => True).
Proof.
  intros. apply (grows_all _ verbs_cover).
  repeat (apply grows_or; [assumption|]). apply grows_at_barrier.
Qed.

Theorem closed_of_verbs s0 :
  closed_ret L s0 -> closed_ask L s0 -> closed_require L s0 -> closed_at_least L s0 -> closed_final_value L s0 ->
  closed_head_of L s0 -> closed_bound L s0 -> closed_make_hole L s0 -> closed_make_decided L s0 -> closed_tell L s0 ->
  closed_tell_fact L s0 -> closed_decide L s0 -> closed_post L s0 -> closed_attempt L s0 -> closed L s0 (fun _ => True).
Proof.
  intros. apply (closed_all _ _ verbs_cover).
  repeat (apply closed_or; [assumption|]). apply closed_at_barrier.
Qed.

Theorem rises_of_verbs :
  rises_ret L -> rises_ask L -> rises_require L -> rises_at_least L -> rises_final_value L -> rises_head_of L ->
  rises_bound L -> rises_make_hole L -> rises_make_decided L -> rises_tell L -> rises_tell_fact L -> rises_decide L ->
  rises_post L -> rises_attempt L -> rises L (fun _ => True).
Proof.
  intros. apply (rises_all _ verbs_cover).
  repeat (apply rises_or; [assumption|]). apply rises_at_barrier.
Qed.

(* ------------------------------------------------------------ to be proved, each apart *)

(* A propagation step is a step. *)
Lemma propagation_is_step s s' : propagation_step L s s' -> step L s s'.
Proof. intros [[Hf Hn] Hin]. unfold step, steps. rewrite Hf, Hn, map_app. apply in_or_app. now left. Qed.

(* Soundness, by induction on the run: each step is the operator's on what
   the state holds, and keeps the state well formed. *)
Definition soundness_from_local : Prop :=
  wf_steps L -> wf_items L -> forall s0, local L (fun _ => True) -> soundness L s0.
Theorem soundness_from_local_holds : soundness_from_local.
Proof.
  intros Hsteps Hitems s0 Hloc s Hl Hm Hw Hp.
  assert (Inv : mode_of s = Running /\ wf L s /\ forall i, In i (items_of s) -> derivable L s0 i).
  { apply clos_rt_rtn1 in Hp. induction Hp as [|y z Hyz _ [Hmy [Hwy IH]]].
    - split; [exact Hm|]. split; [exact Hw|]. intros i Hi. now apply from_start.
    - destruct (propagation_step_task L y z Hyz) as (_ & i & t & s1 & Hn & Hs & ->).
      split; [now rewrite mode_step_ends, (mode_step_task L _ _ _ _ Hs)|].
      split; [exact (Hsteps y _ Hl Hwy (propagation_is_step _ _ Hyz))|].
      intros j Hj.
      destruct (Hloc y i t s1 Hl Hmy Hwy Hn I Hs) as (s'' & Hs'' & Hin).
      destruct (Hin j Hj) as [Hy|Hy]; [now apply IH|].
      apply (by_step L s0 (items_of y) t s'' j IH); [| |exact Hs''|now right].
      + unfold items_of. apply in_or_app; right. apply in_or_app; left. apply in_map. eapply nth_error_In; eassumption.
      + apply Hitems; [exact Hwy|eapply nth_error_In; eassumption]. }
  exact (proj2 (proj2 Inv)).
Qed.

(* What the start holds, a run keeps. *)
Definition start_kept_from_grows : Prop :=
  wf_steps L -> forall s0, grows L (fun _ => True) -> start_kept L s0.

(* Completeness, by induction on the fixed point: the start is kept, and a
   state at rest is closed under every step. *)
Definition completeness_from_closed : Prop :=
  forall s0, closed L s0 (fun _ => True) -> start_kept L s0 -> completeness L s0.
(* Proved where it can be decided whether a task is in a list: a task the
   start holds is either still held at rest, or a point the run passed.
   A task holds its continuation, a function, so no equality decides it;
   the premise is the excluded middle for that one question. *)
Theorem completeness_from_closed_deciding_tasks :
  (forall (t : task) (l : list task), In t l \/ ~ In t l) -> completeness_from_closed.
Proof.
  intros Hdec s0 Hcl Hkept H s Hl Hm Hw Hreach Hp Hr Hf i Hi.
  induction Hi as [i Hi|Is t s' i HI IH Ht Hwi Hs Hin].
  - destruct i;
      try (left; apply (Hkept H s Hl Hm Hw Hp (proj1 Hf) _ Hi); intros t' E; discriminate).
    destruct (Hdec t (tasks s)) as [Hin|Hout].
    + left; right; cbn beta iota. unfold holds_task. destruct (joined_by t) as [[a b]|] eqn:J.
      * right. exists t, a, b. split; [exact Hin|]. split; [exact J|]. split; [reflexivity|].
        now rewrite !same_class_same.
      * exists t. split; [exact Hin|]. repeat split; intros x Hx; exact Hx.
    + right; right. exists s0. split; [now left|]. split; [now apply task_in_items|exact Hout].
  - exact (Hcl H s Is t s' Hl Hm Hw Hreach Hp Hr Hf HI IH Ht Logic.I Hwi Hs i Hin).
Qed.

(* The frontier: a task at rest has no step on what the state holds, so,
   steps rising with information, none on what is derivable. *)
Definition frontier_from_rises : Prop :=
  forall s0, rises L (fun _ => True) -> soundness L s0 -> completeness L s0 -> rest_is_frontier L s0.

(* Two runs that rest hold the same: what each holds is derivable, it holds
   all that is derivable, and its tasks are the frontier. *)
Definition alike_from_the_fixed_point : Prop :=
  forall s0, soundness L s0 -> completeness L s0 -> rest_is_frontier L s0 -> fixed_point_alike L s0.
End Assembly.

(* What trials set aside, compared as `alike` reads it (`asides_alike`):
   the comparison reads the state only through the view of each trial's
   frame (`aside_store`), so a step that keeps each trial's frame, the
   store of that view and whether the trial failed keeps it.

   Cost: none; these are proofs. *)
From Stdlib Require Import List Bool Permutation.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.lemmas.Foundations.
Import ListNotations.

Lemma aside_store_same s r c : store_at r c = store_at s c -> forall n gs k, aside_store n r c gs k = aside_store n s c gs k.
Proof.
  intros E n. induction n as [|n IH]; intros gs k; cbn; [exact E|].
  destruct (find _ gs); [now rewrite IH|exact E].
Qed.

Lemma kept_aside_same s r c gs1 gs2 h k : store_at r c = store_at s c ->
  kept_aside_alike s c gs1 gs2 h k -> kept_aside_alike r c gs1 gs2 h k.
Proof. intros E. unfold kept_aside_alike. rewrite !(aside_store_same s r c E). tauto. Qed.

Lemma aside_alike_same s r c : store_at r c = store_at s c ->
  forall a o1 o2 b, aside_alike s c o1 o2 a b -> aside_alike r c o1 o2 a b.
Proof.
  intros E. fix IH 1. intros [x [ts gs ws cs xs]] o1 o2 b H.
  inversion H; subst. match goal with Hw : saved_alike _ _ _ _ _ _ |- _ => inversion Hw; subst end.
  constructor. constructor; try assumption.
  - match goal with Hg : alike_lists (kept_aside_alike s c _ _) _ _ |- _ => destruct Hg as (l & P & F) end.
    exists l. split; [exact P|]. revert F. apply Forall2_impl. intros h k K. exact (kept_aside_same s r c _ _ h k E K).
  - match goal with Hx : exists ys, _ /\ Forall2 (aside_alike s c _ _) xs ys |- _ => destruct Hx as (ys & Py & Fy) end.
    exists ys. split; [exact Py|].
    refine ((fix go (l : list set_aside) : forall ys, Forall2 (aside_alike s c (gs ++ o1) (_ ++ o2)) l ys ->
                                                      Forall2 (aside_alike r c (gs ++ o1) (_ ++ o2)) l ys :=
               match l with [] => fun ys F => _ | u :: l' => fun ys F => _ end) xs ys Fy).
    + inversion F. constructor.
    + inversion F; subst. constructor; [apply IH; assumption|apply go; assumption].
Qed.

(* A step that keeps what trials set aside, whether each failed, each
   trial's frame and that frame's store keeps them alike. *)
Lemma asides_alike_same s1 s2 r1 r2 : aside r1 = aside s1 -> aside r2 = aside s2 ->
  (forall e, failed_at r1 (trial_of e) = failed_at s1 (trial_of e)) ->
  (forall e, failed_at r2 (trial_of e) = failed_at s2 (trial_of e)) ->
  (forall e, In e (aside s1) -> up_of r1 (trial_of e) = up_of s1 (trial_of e) /\
                                store_at r1 (up_of s1 (trial_of e)) = store_at s1 (up_of s1 (trial_of e))) ->
  asides_alike s1 s2 -> asides_alike r1 r2.
Proof.
  intros A1 A2 F1 F2 U (l & P & G). unfold asides_alike. rewrite A1, A2.
  rewrite (filter_ext' _ _ (aside s1) (fun e => f_equal negb (F1 e))), (filter_ext' _ _ (aside s2) (fun e => f_equal negb (F2 e))).
  exists l. split; [exact P|]. clear P.
  assert (Hin : forall e, In e (filter (fun e => negb (failed_at s1 (trial_of e))) (aside s1)) -> In e (aside s1))
    by (intros e He; now apply filter_In in He).
  revert G Hin. generalize (filter (fun e => negb (failed_at s1 (trial_of e))) (aside s1)). intros l1 G Hin.
  induction G as [|e1 e2 l1' l2' H G IH]; constructor.
  - destruct (U e1 (Hin e1 (or_introl eq_refl))) as [Eu Es]. rewrite Eu. exact (aside_alike_same s1 r1 _ Es _ _ _ _ H).
  - apply IH. intros; apply Hin; now right.
Qed.

(* In a well-formed state, the group around a group is a group. *)
Lemma up_in L s y : wf L s -> In y (map gid (groups s)) -> In (up_of s y) (map gid (groups s)).
Proof.
  intros W Hy. unfold up_of. destruct (find_group s y) as [h|] eqn:F.
  - apply find_group_some in F as [Hh Eh]. pose proof (wf_parents_held L s W) as P. unfold parents_held in P.
    rewrite forallb_forall in P. specialize (P h Hh). apply orb_true_iff in P as [R|P].
    + apply same_path_eq in R. pose proof (wf_root_held L s W) as Rh. unfold root_held in Rh.
      apply existsb_exists in Rh as (r & Hr & E). apply andb_prop in E as [E1 E2]. apply same_path_eq in E1, E2.
      assert (h = r) by (apply (names_apart_one s h r (wf_names_apart L s W) Hh Hr); congruence). subst r.
      rewrite E2. rewrite <- E1. now apply in_map.
    + apply andb_prop in P as [_ P]. apply existsb_exists in P as (k & Hk & E). apply same_path_eq in E. rewrite <- E. now apply in_map.
  - exfalso. apply in_map_iff in Hy as (h & E & Hh). unfold find_group in F. apply (find_none _ _ F) in Hh.
    rewrite E, same_path_refl in Hh. discriminate.
Qed.


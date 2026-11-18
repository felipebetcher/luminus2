(* Nothing can be put in, over the design: a run changes facts only by
   improving them, and leaves the scope, the contexts and the questions
   open as they were; and every such change of the facts the program may
   tell is made by some program, on a store with no check kept.
   What the checks kept become is the engine's, `Wakes.v`. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore DHeadline.
Import ListNotations.

Section Net.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
Variable le : nat -> nat -> nat -> Prop.
Hypothesis le_refl : forall f a, le f a a.
Hypothesis le_trans : forall f a b c, le f a b -> le f b c -> le f a c.
Hypothesis improve_climbs : forall f a b c, improve f a b = Some c -> le f a c.
(* Telling what the fact already says at least changes it to that. *)
Hypothesis improve_to_above : forall f a b, le f a b -> improve f a b = Some b.

Definition keeps (s s' : state) :=
  improved le (facts s) (facts s') /\
  scope s' = scope s /\ forces s' = forces s /\ open s' = open s.

Theorem runs_keep s p o s1 : run improve final cells_of rule declare s p o s1 -> keeps s s1.
Proof.
  intros H. destruct (extent _ _ _ _ _ _ _ _ _ H) as [e1 [e2 [e3 e4]]].
  repeat split; auto. eapply told_stays_told; eauto.
Qed.

Definition target (s' : state) f := match find (facts s') f with Some w => w | None => 0 end.

(* What the engine lets a program tell of a fact from a state: the tell
   stands (`told`) where the fact was made inside the frame and the answer
   mentions no hole. *)
Definition may_tell (s : state) (f : nat) (v : nat) : bool :=
  andb (made_inside s (fact_of_code f)) (holds_no_hole cells_of (fact_of_code f) v).

Lemma made_inside_same s t f : open s = open t -> mark s = mark t -> made_inside s f = made_inside t f.
Proof. unfold made_inside, maker. intros E M. rewrite E, M. reflexivity. Qed.

Lemma may_tell_same s t f v : open s = open t -> mark s = mark t -> may_tell s f v = may_tell t f v.
Proof. intros E M. unfold may_tell. rewrite (made_inside_same s t _ E M). reflexivity. Qed.


Lemma find_some_in_keys (l : list (nat * nat)) f v : find l f = Some v -> In f (map fst l).
Proof.
  induction l as [|[g w] l IH]; simpl; [discriminate |].
  destruct (Nat.eqb f g) eqn:x; intros e; [apply Nat.eqb_eq in x; auto | right; auto].
Qed.

Lemma in_keys_some (l : list (nat * nat)) f : In f (map fst l) -> find l f <> None.
Proof.
  induction l as [|[g w] l IH]; simpl; [tauto |]. intros [x|x]; destruct (Nat.eqb f g) eqn:y; try discriminate.
  - subst. rewrite Nat.eqb_refl in y. discriminate.
  - apply IH. auto.
Qed.

Lemma find_none_not_in (l : list (nat * nat)) f : ~ In f (map fst l) -> find l f = None.
Proof.
  induction l as [|[g w] l IH]; simpl; auto. intros n.
  destruct (Nat.eqb f g) eqn:e; [apply Nat.eqb_eq in e; subst; tauto | apply IH; tauto].
Qed.

Lemma tell_keys s' l : forall cur,
  (forall f, In f l -> may_tell cur f (target s' f) = true) ->
  (forall f, In f l -> find (facts s') f <> None) ->
  (forall f v, find (facts cur) f = Some v -> exists w, find (facts s') f = Some w /\ le f v w) ->
  exists c', told_all improve cells_of cur (map (fun f => (fact_of_code f, target s' f)) l) = Some c' /\
    place c' = place cur /\ scope c' = scope cur /\ forces c' = forces cur /\ open c' = open cur /\ waiting c' = waiting cur /\ mark c' = mark cur /\
    (forall f, In f l -> find (facts c') f = find (facts s') f) /\
    (forall f, ~ In f l -> find (facts c') f = find (facts cur) f).
Proof.
  induction l as [|f0 l IH]; intros cur M K I.
  - exists cur. simpl. repeat split; auto. intros f [].
  - simpl. unfold told. pose proof (M f0 (or_introl eq_refl)) as M0. unfold may_tell in M0. rewrite M0, fact_of_code_code. unfold target at 1.
    destruct (find (facts s') f0) as [w0|] eqn:w; [| exfalso; apply (K f0); [left |]; auto].
    assert (T : exists c1, tell_fact improve cur f0 w0 = Some c1 /\
               (forall f, find (facts c1) f = if Nat.eqb f f0 then Some w0 else find (facts cur) f) /\
               place c1 = place cur /\ scope c1 = scope cur /\ forces c1 = forces cur /\ open c1 = open cur /\ waiting c1 = waiting cur /\ mark c1 = mark cur).
    { unfold tell_fact. destruct (find (facts cur) f0) as [v0|] eqn:v.
      - destruct (I f0 v0 v) as [w1 [e2 L]]. rewrite w in e2. inversion e2; subst.
        rewrite (improve_to_above _ _ _ L). destruct (Nat.eqb w1 v0) eqn:x.
        + apply Nat.eqb_eq in x. subst. eexists. split; [reflexivity |]. repeat split; auto.
          intros f. destruct (Nat.eqb f f0) eqn:y; auto. apply Nat.eqb_eq in y. subst. auto.
        + eexists. split; [reflexivity |]. repeat split; auto.
      - eexists. split; [reflexivity |]. repeat split; auto. }
    destruct T as [c1 [e1 [F1 [Cc [Cs [Cx [Co [Cw Cm]]]]]]]]. rewrite e1.
    destruct (IH c1) as [c' [e' [Ec [Es [Ex [Eo [Ew [Em [Fin Fout]]]]]]]]].
    + intros f i. rewrite (may_tell_same c1 cur) by auto. apply M. right. auto.
    + intros f i. apply K. right. auto.
    + intros f v e. rewrite F1 in e. destruct (Nat.eqb f f0) eqn:x.
      * apply Nat.eqb_eq in x. subst. inversion e; subst. exists v. split; auto.
      * apply I. auto.
    + exists c'. rewrite Cc, Cs, Cx, Co, Cw, Cm in *. repeat split; auto.
      * intros f [x|x]; [| apply Fin; auto]. subst.
        destruct (in_dec Nat.eq_dec f l) as [y|y]; [apply Fin; auto |].
        rewrite Fout, F1, Nat.eqb_refl; auto.
      * intros f x. rewrite Fout, F1; [| intros y; apply x; right; auto].
        destruct (Nat.eqb f f0) eqn:y; auto. apply Nat.eqb_eq in y. subst. exfalso. apply x. left. auto.
Qed.

(* Every change that keeps the guarantees, on a store with no check kept,
   is made by some program: tell each fact's new answer. *)
Theorem every_keeping_change_is_made s s' :
  waiting s = [] -> keeps s s' ->
  (* a change only to what the engine lets the program tell from here *)
  (forall f, may_tell s f (target s' f) = false -> find (facts s') f = find (facts s) f) ->
  exists p s1, run improve final cells_of rule declare s p (Gives (Ok 0)) s1 /\
    (forall f, find (facts s1) f = find (facts s') f) /\
    scope s1 = scope s' /\ forces s1 = forces s' /\ open s1 = open s'.
Proof.
  intros W [Kf [Ks [Kx Ko]]] Own.
  set (l := filter (fun f => may_tell s f (target s' f)) (map fst (facts s'))).
  destruct (tell_keys s' l s) as [c' [e [Ec [Es [Ex [Eo [Ew [Em [Fin Fout]]]]]]]]]; auto.
  { intros f i. apply filter_In in i. destruct i as [_ i]. exact i. }
  { intros f i. apply filter_In in i. destruct i as [i _]. apply in_keys_some. auto. }
  exists (tells (map (fun f => (fact_of_code f, target s' f)) l) (Ret (Ok 0))).
  exists c'. split.
  - eapply tells_run; eauto. constructor.
  - simpl. repeat split; try congruence; try lia.
    intros f. destruct (in_dec Nat.eq_dec f l) as [i|n]; [apply Fin; auto |].
    rewrite Fout by auto.
    destruct (may_tell s f (target s' f)) eqn:Mf; [| symmetry; apply Own; auto].
    assert (n' : ~ In f (map fst (facts s'))) by (intros i; apply n; apply filter_In; auto).
    rewrite (find_none_not_in (facts s') f n').
    destruct (find (facts s) f) as [v|] eqn:x; auto.
    destruct (Kf f v x) as [w [y _]]. exfalso. apply n'. eapply find_some_in_keys. eauto.
Qed.

End Net.

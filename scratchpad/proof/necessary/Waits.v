(* `waits_on_is_enough` (Barrier.v), proved from one premise.

   A task that cannot step reads, to find so, only what `waits_on` lists
   for it, but for a tell of a block's own fact: that reads where the
   tell is taken (`takes_tell`), which is the kinds of the groups on the
   task's chain. Those stay while the chain does, in every state a run
   reaches, and that is the premise `takes_tell_stays`. Every other verb
   is read off its step: a read by threshold reads its target as
   `target_unchanged` names it; a read by head waits while its class
   holds no one head, which is a property of the class as a set; a tell
   or a decision waits on a hole made nowhere around; the rest step
   always, or never. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Proof Require Import Engine EngineStatements EngineLayer1 fixpoint.lemmas.Classes necessary.Barrier.
From Proof Require fixpoint.lemmas.Covering.
Import ListNotations.

(* ------------------------------------------------------------ the heads of a set *)

Section Heads.
Variable L : language.

Definition head_step (acc : list (head * nat)) (v : value) : list (head * nat) :=
  match shape_of L v with
  | HeadOver h ps => let k := head_key L h in
                     if existsb (fun e => head_eqb (fst e) k && Nat.eqb (snd e) (length ps)) acc
                     then acc else acc ++ [(k, length ps)]
  | _ => acc
  end.

Lemma heads_in_fold vs : heads_in L vs = fold_left head_step vs [].
Proof. reflexivity. Qed.

Lemma head_eqb_true a b : head_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; intros H; apply Nat.eqb_eq in H; now subst. Qed.

Lemma head_eqb_refl a : head_eqb a a = true.
Proof. destruct a; apply Nat.eqb_refl. Qed.

(* A key with its number of parts, as the values of a list have them. *)
Definition heads_of_values (vs : list value) (e : head * nat) : Prop :=
  exists v h ps, In v vs /\ shape_of L v = HeadOver h ps /\ fst e = head_key L h /\ snd e = length ps.

(* What the fold holds came from the start or from a value of the list. *)
Lemma heads_fold_from vs acc e :
  In e (fold_left head_step vs acc) -> In e acc \/ heads_of_values vs e.
Proof.
  revert acc. induction vs as [|v vs IH]; intros acc H; [now left|].
  cbn in H. destruct (IH _ H) as [K|(w & h & ps & Hw & Hs & Hk & Hn)].
  - unfold head_step in K. destruct (shape_of L v) as [x|k ps| |] eqn:Hs; try now left.
    destruct (existsb _ acc); [now left|].
    apply in_app_or in K as [K|[K|[]]]; [now left|]. subst e.
    right. exists v, k, ps. repeat split; [now left|exact Hs].
  - right. exists w, h, ps. repeat split; [now right|exact Hs|exact Hk|exact Hn].
Qed.

(* Every key of the list, or of the start, is in the fold. *)
Lemma heads_fold_has vs acc e : In e acc \/ heads_of_values vs e -> In e (fold_left head_step vs acc).
Proof.
  revert acc. induction vs as [|v vs IH]; intros acc H.
  - destruct H as [H|(v & h & ps & [] & _)]. exact H.
  - cbn. apply IH. destruct H as [Hn|(w & h & ps & [<-|Hw] & Hs & Hk & Hn)].
    + left. unfold head_step. destruct (shape_of L v); try exact Hn.
      destruct (existsb _ acc); [exact Hn|apply in_or_app; now left].
    + left. unfold head_step. destruct e as [k n]. cbn [fst snd] in Hs, Hk, Hn. subst n k. rewrite Hs.
      destruct (existsb (fun e => head_eqb (fst e) (head_key L h) && Nat.eqb (snd e) (length ps)) acc) eqn:E.
      * apply existsb_exists in E as ([k m] & Hk & E). apply andb_prop in E as [E1 E2]. cbn in E1, E2.
        apply head_eqb_true in E1 as ->. apply Nat.eqb_eq in E2 as ->. exact Hk.
      * apply in_or_app. right. now left.
    + right. now exists w, h, ps.
Qed.

(* Each pair once. *)
Lemma heads_fold_apart vs acc : NoDup acc -> NoDup (fold_left head_step vs acc).
Proof.
  revert acc. induction vs as [|v vs IH]; intros acc H; [exact H|]. cbn. apply IH.
  unfold head_step. destruct (shape_of L v) as [|h ps| |]; try exact H. cbv zeta.
  destruct (existsb (fun e => head_eqb (fst e) (head_key L h) && Nat.eqb (snd e) (length ps)) acc) eqn:E; [exact H|].
  apply NoDup_app; [exact H|constructor; [intros []|constructor]|].
  intros e He [<-|[]].
  assert (existsb (fun e => head_eqb (fst e) (head_key L h) && Nat.eqb (snd e) (length ps)) acc = true)
    by (apply existsb_exists; exists (head_key L h, length ps); split; [exact He|cbn; now rewrite head_eqb_refl, Nat.eqb_refl]).
  congruence.
Qed.

Lemma heads_in_iff vs e : In e (heads_in L vs) <-> heads_of_values vs e.
Proof.
  rewrite heads_in_fold. split.
  - intros H. destruct (heads_fold_from _ _ _ H) as [[]|K]. exact K.
  - intros H. apply heads_fold_has. now right.
Qed.

Lemma heads_in_apart vs : NoDup (heads_in L vs).
Proof. rewrite heads_in_fold. apply heads_fold_apart. constructor. Qed.

(* Two lists of the same values hold the same heads. *)
Lemma heads_in_same vs ws :
  (forall v, In v vs <-> In v ws) -> forall e, In e (heads_in L vs) <-> In e (heads_in L ws).
Proof.
  intros H e. rewrite !heads_in_iff. unfold heads_of_values.
  split; intros (v & h & ps & Hv & Hs); exists v, h, ps; split; try exact Hs; apply H; exact Hv.
Qed.

Lemma heads_in_same_length vs ws :
  (forall v, In v vs <-> In v ws) -> length (heads_in L vs) = length (heads_in L ws).
Proof.
  intros H. pose proof (heads_in_same vs ws H) as I.
  apply Nat.le_antisymm; apply NoDup_incl_length; try apply heads_in_apart; intros e; apply I.
Qed.

Lemma the_head_length vs : the_head L vs = None <-> length (heads_in L vs) <> 1.
Proof.
  unfold the_head. destruct (heads_in L vs) as [|e [|e' rest]]; cbn; split; congruence || lia.
Qed.

(* Whether a list holds one head is a property of its values as a set. *)
Lemma the_head_none_same vs ws :
  (forall v, In v vs <-> In v ws) -> the_head L vs = None -> the_head L ws = None.
Proof. intros H. rewrite !the_head_length, (heads_in_same_length vs ws H). auto. Qed.

End Heads.

(* ------------------------------------------------------------ the statement *)

Section Waits.
Variable L : language.

(* Where a tell of a block's fact is taken stays, while the chain of the
   group it is told in stays, that group has not failed, and a task of it
   stays: the kinds of the groups of a chain do not change in a step, and
   a try opened is inside, never around (TakesTell.v). *)
Definition takes_tell_stays : Prop :=
  forall s s2 g f t, laws L -> reached L s -> step L s s2 ->
    In t (tasks s) -> In t (tasks s2) -> group_of t = g ->
    failed_at s g = false -> failed_at s2 g = false -> chain s g = chain s2 g ->
    takes_tell L s g f = false -> takes_tell L s2 g f = false.

Lemma holes_of_has s g x : laws L -> In (OnHole x) (map OnHole (holes_of L (class_of s g (of_hole L x)))).
Proof.
  intros ((Hhole & _) & _). apply in_map. unfold holes_of. apply in_flat_map.
  exists (of_hole L x). split; [apply class_has|]. rewrite Hhole. now left.
Qed.

Lemma values_in_same s1 s2 g v :
  same_set (class_of s1 g v) (class_of s2 g v) ->
  forall u, In u (values_in L (class_of s1 g v)) <-> In u (values_in L (class_of s2 g v)).
Proof.
  intros [H1 H2] u. unfold values_in. rewrite !filter_In. split; intros [Hu Hs]; split; auto.
Qed.

Theorem waits_on_is_enough_from_takes_tell : takes_tell_stays -> waits_on_is_enough L.
Proof.
  intros Hstays s s2 i t i2 Hl Hr Hi Hnone Hf Hstep Hi2 Hf2 Hchain Hun.
  unfold step_task in *. destruct (waits_for_ever t); [reflexivity|]. destruct (ready_choice L t); [reflexivity|]. rewrite Hf in Hnone. rewrite Hf2.
  unfold waits_on in Hun.
  destruct (program t) as [r|q k|q a k|f v k|f k|x k|x k|w k|w k|x v k|f v k|x v k|a k|body k|x k|f k|a body k] eqn:Hp;
    try discriminate Hnone; try reflexivity.
  - (* Ret *) destruct (stack t) as [|[] rest]; first [discriminate | reflexivity | idtac].
    destruct (same_path (group_of t) g); [discriminate|reflexivity].
  - (* AtLeast *)
    destruct (Hun (OnFact f) (or_introl eq_refl)) as (Hc & _ & Hheld & Hgone).
    unfold read in *. rewrite Hp in *. rewrite <- Hc.
    destruct (conflicting_in L s (group_of t) (OnFact f)); [reflexivity|].
    unfold seen in *. rewrite <- Hgone.
    destruct (block_eqb (owner L f) (works_for t) || gone s (owner L f)).
    + destruct (held L s (group_of t) f) as [w|], (held L s2 (group_of t) f) as [w2|]; cbn in Hheld; try discriminate.
      * injection Hheld as Hw. rewrite <- Hw. destruct (join L f v (holds w)); [|reflexivity].
        destruct (value_eqb v0 (holds w)); [discriminate|reflexivity].
      * reflexivity.
    + reflexivity.
  - (* FinalValue *)
    destruct (Hun (OnFact f) (or_introl eq_refl)) as (Hc & _ & Hheld & Hgone).
    unfold read in *. rewrite Hp in *. rewrite <- Hc.
    destruct (conflicting_in L s (group_of t) (OnFact f)); [reflexivity|].
    unfold seen in *. rewrite <- Hgone.
    destruct (block_eqb (owner L f) (works_for t) || gone s (owner L f)).
    + destruct (held L s (group_of t) f) as [w|], (held L s2 (group_of t) f) as [w2|]; cbn in Hheld; try discriminate.
      * injection Hheld as Hw. rewrite <- Hw. destruct (is_final L f (holds w)); [discriminate|reflexivity].
      * reflexivity.
    + reflexivity.
  - (* HeadOf: a decided hole waits on its decision, else on its class *)
    destruct (Hun (OnHole x) (holes_of_has s _ x Hl)) as (Hc & Hfz & Hsame & _ & Hdec).
    unfold frozen_read in *. try rewrite Hp in *. cbn [barrier_target] in *. rewrite <- Hfz.
    destruct (frozen_at s (group_of t) (OnHole x)) as [[y w]|].
    { cbn [barrier_answer option_map] in Hnone. rewrite Covering.hole_eqb_refl in Hnone. discriminate. }
    unfold read in *. rewrite Hp in *. rewrite <- Hc.
    destruct (conflicting_in L s (group_of t) (OnHole x)); [reflexivity|].
    unfold head_read_of in *. rewrite <- Hdec.
    unfold class_head in *. unfold class_values in *.
    destruct (the_head L (values_in L (class_of s (group_of t) (of_hole L x)))) as [[h n]|] eqn:Eh.
    + destruct (is_decided x); [|cbn in *; destruct (keeping _ _); discriminate].
      destruct (decision_of L s (group_of t) x) as [w|]; [|reflexivity].
      destruct (shape_of L w); cbn in *; try (destruct (keeping _ _)); discriminate.
    + rewrite (the_head_none_same L _ _ (values_in_same _ _ _ _ Hsame) Eh).
      destruct (is_decided x); [|reflexivity].
      destruct (decision_of L s (group_of t) x) as [w|]; [|reflexivity].
      destruct (shape_of L w); cbn in *; try discriminate; reflexivity.
  - (* Bound *)
    destruct (Hun (OnHole (decided_hole x)) (or_introl eq_refl)) as (Hc & _ & _ & _ & Hdec).
    unfold read in *. rewrite Hp in *. rewrite <- Hc, <- Hdec.
    destruct (conflicting_in L s (group_of t) (OnHole (decided_hole x))); [reflexivity|].
    destruct (decision_of L s (group_of t) (decided_hole x)); [discriminate|reflexivity].
  - (* Tell *)
    destruct (keeping (stack t) _); [discriminate|].
    all: destruct (holes_in L (S (depth L v)) v) as [hs|]; try discriminate.
    all: destruct (forallb (made_around s (group_of t)) (x :: hs)) eqn:E; try discriminate.
    all: replace (forallb (made_around s2 (group_of t)) (x :: hs)) with false; [reflexivity|].
    all: symmetry; apply not_true_iff_false; intros K; apply not_true_iff_false in E; apply E;
         apply forallb_forall; intros y Hy; apply forallb_forall with (x := y) in K; [|exact Hy];
         destruct (made_around s (group_of t) y) eqn:My; [reflexivity|];
         destruct (Hun (OnHole y)) as (_ & _ & _ & Hm & _); [apply in_map, filter_In; split; [exact Hy|now rewrite My]|congruence].
  - (* TellFact *)
    destruct (Hun (OnFact f) (or_introl eq_refl)) as (_ & _ & Hheld & _).
    destruct (fact_told L s (group_of t) _ _ f v) eqn:E1; [destruct (keeping _ _); discriminate|].
    unfold fact_told in E1 |- *. cbv zeta in E1 |- *.
    destruct (takes_tell L s (group_of t) f) eqn:Et.
    + destruct (told_in L s (group_of t) f _); discriminate.
    + rewrite (Hstays s s2 (group_of t) f t Hl Hr Hstep (nth_error_In _ _ Hi) (nth_error_In _ _ Hi2) eq_refl Hf Hf2 Hchain Et).
      destruct (negb (block_eqb (owner L f) (works_for t))); [discriminate|].
      destruct (held L s (group_of t) f) as [w|], (held L s2 (group_of t) f) as [w2|]; cbn in Hheld; try discriminate.
      * injection Hheld as Hw. rewrite <- Hw. destruct (join L f (holds w) v); [|discriminate].
        destruct (value_eqb v0 (holds w)); [discriminate|reflexivity].
      * reflexivity.
  - (* Decide *)
    destruct (Hun (OnHole (decided_hole x)) (or_introl eq_refl)) as (_ & _ & _ & Hm & _).
    destruct (keeping _ _); [discriminate|].
    rewrite <- Hm. destruct (made_around s (group_of t) (decided_hole x)); [discriminate|reflexivity].
  - (* Post *)
    destruct (keeping _ _); discriminate.
  - (* Attempt *)
    destruct (choosing L t); [reflexivity|discriminate].
  - (* SettledValue: it reads a freeze, unchanged *)
    destruct (Hun (OnHole x) (holes_of_has s _ x Hl)) as (_ & Hfz & _).
    unfold frozen_read in *. try rewrite Hp in *. cbn [barrier_target] in *. rewrite <- Hfz.
    destruct (frozen_at s (group_of t) (OnHole x)) as [[y w]|]; [|reflexivity].
    cbn [barrier_answer option_map] in Hnone. rewrite Covering.hole_eqb_refl in Hnone. discriminate.
  - (* WholeValue: the same *)
    destruct (Hun (OnFact f) (or_introl eq_refl)) as (_ & Hfz & _).
    unfold frozen_read in *. try rewrite Hp in *. cbn [barrier_target] in *. rewrite <- Hfz.
    destruct (frozen_at s (group_of t) (OnFact f)) as [[y w]|]; [|reflexivity].
    cbn [barrier_answer option_map] in Hnone. rewrite Covering.fact_eqb_refl in Hnone. discriminate.
Qed.

End Waits.

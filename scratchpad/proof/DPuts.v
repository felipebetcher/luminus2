(* What a bracket may do to the scope, over the design: inside a bracket the scope can be made into exactly the
   scopes that know more (each variable keeps its type and value and
   comes to be known only where nothing was; variables are opened after),
   and Bind, Define and Refine make every one of them. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design.
Import ListNotations.

Lemma length_set_nth {A} (l : list A) i a : length (set_nth l i a) = length l.
Proof. revert i. induction l; intros [|i]; simpl; auto. Qed.

Lemma Forall2_set {A B} (F : A -> B -> Prop) l m i a b :
  Forall2 F l m -> F a b -> Forall2 F (set_nth l i a) (set_nth m i b).
Proof. intros H. revert i. induction H; intros [|i] f; simpl; constructor; auto. Qed.

Fixpoint enter_all (ps : list put) (s : state) : option state :=
  match ps with
  | [] => Some s
  | p :: rest => match enter p s with Some s1 => enter_all rest s1 | None => None end
  end.

Definition opening (b : binding) : put :=
  match value b with None => Bind (type_ b) | Some v => Define (type_ b) v end.

Fixpoint scope_puts (level : nat) (sc : list binding) : list put :=
  match sc with
  | [] => []
  | b :: rest =>
      opening b :: (match known b with Some k => [Refine level k] | None => [] end)
        ++ scope_puts (S level) rest
  end.

Lemma enter_all_app ps qs s :
  enter_all (ps ++ qs) s = match enter_all ps s with Some s1 => enter_all qs s1 | None => None end.
Proof.
  revert s. induction ps as [|p ps IH]; simpl; intros s; auto.
  destruct (enter p s); auto.
Qed.

Lemma set_nth_last {A} (l : list A) a b : set_nth (l ++ [a]) (length l) b = l ++ [b].
Proof. induction l; simpl; auto. rewrite IHl. auto. Qed.

Lemma scope_puts_enter sc : forall pre s,
  enter_all (scope_puts (length pre) sc) (with_scope s pre) = Some (with_scope s (pre ++ sc)).
Proof.
  induction sc as [|[t v k] sc IH]; simpl; intros pre s.
  - rewrite app_nil_r. auto.
  - assert (O : enter (opening (Binding t v k)) (with_scope s pre) = Some (with_scope s (pre ++ [Binding t v None]))).
    { unfold opening. destruct v; simpl; auto. }
    rewrite O. replace (pre ++ Binding t v k :: sc) with ((pre ++ [Binding t v k]) ++ sc)
      by (rewrite <- app_assoc; auto).
    destruct k as [k|]; simpl.
    + rewrite nth_error_app2, Nat.sub_diag by lia. simpl.
      rewrite set_nth_last.
      replace (S (length pre)) with (length (pre ++ [Binding t v (Some k)])) by (rewrite length_app; simpl; lia).
      apply (IH (pre ++ [Binding t v (Some k)]) s).
    + replace (S (length pre)) with (length (pre ++ [Binding t v None])) by (rewrite length_app; simpl; lia).
      apply (IH (pre ++ [Binding t v None]) s).
Qed.

(* What a bracket may change of the scope: a variable open keeps its type
   and its value, and comes to be known where nothing was; variables are
   opened after it. A value made earlier in the extent then means the
   same later in it. *)
Definition more_known (b b' : binding) : Prop :=
  type_ b = type_ b' /\ value b = value b' /\ (known b = None \/ known b' = known b).

Definition knows_more (sc sc' : list binding) : Prop :=
  length sc <= length sc' /\ Forall2 more_known sc (firstn (length sc) sc').

Fixpoint refine_puts (level : nat) (sc sc' : list binding) : list put :=
  match sc, sc' with
  | b :: rest, b' :: rest' =>
      match known b, known b' with
      | None, Some k => [Refine level k]
      | _, _ => []
      end ++ refine_puts (S level) rest rest'
  | _, _ => []
  end.

Lemma set_nth_middle {A} (pre rest : list A) x y : set_nth (pre ++ x :: rest) (length pre) y = pre ++ y :: rest.
Proof. induction pre; simpl; auto. rewrite IHpre. auto. Qed.

Lemma refine_puts_enter s sc sc' post :
  Forall2 more_known sc sc' -> forall pre,
  enter_all (refine_puts (length pre) sc sc') (with_scope s (pre ++ sc ++ post)) = Some (with_scope s (pre ++ sc' ++ post)).
Proof.
  induction 1 as [|[t d k] [t' d' k'] sc sc' M F IH]; intros; simpl; auto.
  destruct M as [Et [Ed Ek]]; simpl in *; subst.
  assert (step : forall pre', length pre' = S (length pre) ->
    enter_all (refine_puts (S (length pre)) sc sc') (with_scope s (pre' ++ sc ++ post)) = Some (with_scope s (pre' ++ sc' ++ post)))
    by (intros pre' L; rewrite <- L; apply IH).
  destruct k as [k|], k' as [k'|]; destruct Ek as [Ek|Ek]; try discriminate; try (inversion Ek; subst); simpl.
  - replace (pre ++ Binding t' d' (Some k) :: sc ++ post) with ((pre ++ [Binding t' d' (Some k)]) ++ sc ++ post)
      by (rewrite <- app_assoc; auto).
    replace (pre ++ Binding t' d' (Some k) :: sc' ++ post) with ((pre ++ [Binding t' d' (Some k)]) ++ sc' ++ post)
      by (rewrite <- app_assoc; auto).
    apply step. rewrite length_app. simpl. lia.
  - rewrite nth_error_app2, Nat.sub_diag by lia. simpl.
    rewrite set_nth_middle.
    replace (pre ++ Binding t' d' (Some k') :: sc ++ post) with ((pre ++ [Binding t' d' (Some k')]) ++ sc ++ post)
      by (rewrite <- app_assoc; auto).
    replace (pre ++ Binding t' d' (Some k') :: sc' ++ post) with ((pre ++ [Binding t' d' (Some k')]) ++ sc' ++ post)
      by (rewrite <- app_assoc; auto).
    apply step. rewrite length_app. simpl. lia.
  - replace (pre ++ Binding t' d' None :: sc ++ post) with ((pre ++ [Binding t' d' None]) ++ sc ++ post)
      by (rewrite <- app_assoc; auto).
    replace (pre ++ Binding t' d' None :: sc' ++ post) with ((pre ++ [Binding t' d' None]) ++ sc' ++ post)
      by (rewrite <- app_assoc; auto).
    apply step. rewrite length_app. simpl. lia.
  - replace (pre ++ Binding t' d' None :: sc ++ post) with ((pre ++ [Binding t' d' None]) ++ sc ++ post)
      by (rewrite <- app_assoc; auto).
    replace (pre ++ Binding t' d' None :: sc' ++ post) with ((pre ++ [Binding t' d' None]) ++ sc' ++ post)
      by (rewrite <- app_assoc; auto).
    apply step. rewrite length_app. simpl. lia.
Qed.


Definition opens_or_refines (p : put) : Prop :=
  match p with Context _ _ => False | _ => True end.

Lemma refine_puts_only sc : forall l n, Forall opens_or_refines (refine_puts n sc l).
Proof.
  induction sc as [|b sc IH]; intros [|b' l] n; simpl; auto.
  apply Forall_app. split; auto. destruct (known b), (known b'); repeat constructor.
Qed.

Lemma scope_puts_only l : forall n, Forall opens_or_refines (scope_puts n l).
Proof.
  induction l as [|b l IH]; intros n; simpl; auto.
  constructor; [unfold opening; destruct (value b); simpl; auto |].
  apply Forall_app. split; auto. destruct (known b); repeat constructor.
Qed.

Lemma more_known_trans a b c : more_known a b -> more_known b c -> more_known a c.
Proof.
  unfold more_known. intros [x1 [y1 z1]] [x2 [y2 z2]]. split; [congruence | split; [congruence |]].
  destruct (known a), (known b), (known c); intuition congruence.
Qed.

Lemma Forall2_firstn {A B} (R : A -> B -> Prop) l m n : Forall2 R l m -> Forall2 R (firstn n l) (firstn n m).
Proof. intros H. revert n. induction H; intros [|n]; simpl; constructor; auto. Qed.

Lemma Forall2_trans (l m o : list binding) :
  Forall2 more_known l m -> Forall2 more_known m o -> Forall2 more_known l o.
Proof.
  intros H. revert o. induction H; intros o H'; inversion H'; subst; constructor; eauto using more_known_trans.
Qed.

Lemma Forall2_more_known_refl l : Forall2 more_known l l.
Proof. induction l; constructor; auto. unfold more_known. auto. Qed.

Lemma knows_more_trans a b c : knows_more a b -> knows_more b c -> knows_more a c.
Proof.
  intros [L1 F1] [L2 F2]. split; [lia |].
  apply (Forall2_trans _ _ _ F1). apply (Forall2_firstn _ _ _ (length a)) in F2.
  rewrite firstn_firstn in F2. replace (Init.Nat.min (length a) (length b)) with (length a) in F2 by lia. auto.
Qed.

Lemma set_nth_same {A} (l : list A) i x : nth_error l i = Some x -> set_nth l i x = l.
Proof. revert i. induction l; intros [|i] e; simpl in *; inversion e; subst; auto. rewrite IHl; auto. Qed.

Lemma put_knows_more p s s0 : opens_or_refines p -> enter p s = Some s0 -> knows_more (scope s) (scope s0).
Proof.
  intros P e. destruct p; simpl in P; try contradiction; simpl in e.
  - inversion e; subst. simpl. split; [rewrite length_app; lia |].
    rewrite firstn_app, Nat.sub_diag, firstn_all. simpl. rewrite app_nil_r. apply Forall2_more_known_refl.
  - inversion e; subst. simpl. split; [rewrite length_app; lia |].
    rewrite firstn_app, Nat.sub_diag, firstn_all. simpl. rewrite app_nil_r. apply Forall2_more_known_refl.
  - destruct (nth_error (scope s) level) as [[t d []]|] eqn:n; inversion e; subst. simpl.
    unfold knows_more. rewrite length_set_nth, firstn_all2 by (rewrite length_set_nth; auto). split; auto.
    rewrite <- (set_nth_same _ _ _ n) at 1. apply Forall2_set; [apply Forall2_more_known_refl |].
    unfold more_known. simpl. auto.
Qed.

Lemma enter_all_knows_more ps : forall s s1,
  Forall opens_or_refines ps -> enter_all ps s = Some s1 -> knows_more (scope s) (scope s1).
Proof.
  induction ps as [|p ps IH]; intros s s1 O E; simpl in E.
  - inversion E; subst. split; auto. rewrite firstn_all. apply Forall2_more_known_refl.
  - inversion O; subst. destruct (enter p s) as [s0|] eqn:e; [|discriminate].
    apply (knows_more_trans _ (scope s0)); [eapply put_knows_more |]; eauto.
Qed.

(* Inside a bracket the scope can be made into exactly the scopes that
   know more: Bind, Define and Refine make every one of them, and no put
   makes another. *)
Theorem puts_exact s sc' :
  knows_more (scope s) sc' <->
  exists ps, Forall opens_or_refines ps /\ enter_all ps s = Some (with_scope s sc').
Proof.
  split.
  - intros [L F].
    exists (refine_puts 0 (scope s) (firstn (length (scope s)) sc') ++ scope_puts (length (scope s)) (skipn (length (scope s)) sc')).
    split.
    + apply Forall_app. split.
      * apply refine_puts_only.
      * apply scope_puts_only.
    + rewrite enter_all_app.
      pose proof (refine_puts_enter s (scope s) (firstn (length (scope s)) sc') [] F []) as R.
      simpl in R. rewrite !app_nil_r in R.
      replace (with_scope s (scope s)) with s in R by (destruct s; auto). rewrite R.
      pose proof (scope_puts_enter (skipn (length (scope s)) sc') (firstn (length (scope s)) sc') s) as P.
      rewrite firstn_length_le in P by auto. rewrite P, firstn_skipn. auto.
  - intros [ps [O E]]. pose proof (enter_all_knows_more ps s _ O E) as K. auto.
Qed.



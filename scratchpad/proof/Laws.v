(* Laws: how several rules answer one question.

   A rule names its subject by a pattern: two kinds (the most precise),
   the left kind, the right kind, or any. A subject is two kinds; a
   subject of one kind is the left of two.

   - `one_is_order_free`, `every_is_order_free`: under either law the
     answer does not depend on the order the rules were listed in (for
     `Every`, where the join has the law of `order_free_iff`).
   - `extension_keeps_answers`: rules that do not name a subject change
     no answer about it, under either law. A feature whose rules name its
     own kinds changes nothing about the kinds it does not name.
   - `one_never_ambiguous`: no two rules have one pattern, and then for
     every subject at most one of the rules that name it is the most
     precise. The patterns that name one subject have one precision each;
     that is what `One` needs of patterns.
   - `one_refuses_contributions`: two features that each add an answer to
     one question about one kind, at one precision, are refused under
     `One`. So contributing, the work of `Every`, cannot be done by `One`.
   - `every_cannot_override`: no join that is free of order lets the more
     precise of two rules decide, for answers that may override each
     other either way. So overriding, the work of `One`, cannot be done by
     `Every`.
   Both laws are needed. That no third is needed is relative to what the
   rules must do: override (a rule for a narrower pattern decides) and
   contribute (every feature's rule must pass, or adds to the answer). *)
From Stdlib Require Import List Arith Lia Permutation.
Import ListNotations.

Inductive pattern := Both (a b : nat) | Left (a : nat) | Right (b : nat) | Any.

Definition precision (p : pattern) : nat :=
  match p with Both _ _ => 3 | Left _ => 2 | Right _ => 1 | Any => 0 end.

Definition names (p : pattern) (s : nat * nat) : bool :=
  match p with
  | Both a b => Nat.eqb a (fst s) && Nat.eqb b (snd s)
  | Left a => Nat.eqb a (fst s)
  | Right b => Nat.eqb b (snd s)
  | Any => true
  end.

Definition rules := list (pattern * nat).

Definition naming (rs : rules) (s : nat * nat) := filter (fun r => names (fst r) s) rs.

Definition highest (rs : rules) := fold_right (fun r m => Nat.max (precision (fst r)) m) 0 rs.

Definition most_precise (rs : rules) (s : nat * nat) :=
  filter (fun r => Nat.eqb (precision (fst r)) (highest (naming rs s))) (naming rs s).

(* `One`: the answer of the one most precise rule that names the subject;
   none where no rule or two name it at that precision. *)
Definition one (rs : rules) (s : nat * nat) : option nat :=
  match most_precise rs s with [r] => Some (snd r) | _ => None end.

Lemma perm_filter {A} (f : A -> bool) l l' : Permutation l l' -> Permutation (filter f l) (filter f l').
Proof.
  induction 1; simpl; auto.
  - destruct (f x); auto.
  - destruct (f x), (f y); auto. constructor.
  - eapply perm_trans; eauto.
Qed.

Lemma highest_perm rs rs' : Permutation rs rs' -> highest rs = highest rs'.
Proof. induction 1; simpl; auto; lia. Qed.

Lemma most_precise_perm rs rs' s : Permutation rs rs' -> Permutation (most_precise rs s) (most_precise rs' s).
Proof.
  intros P. unfold most_precise. pose proof (perm_filter (fun r => names (fst r) s) _ _ P) as N.
  fold (naming rs s) in N. fold (naming rs' s) in N. rewrite (highest_perm _ _ N). apply perm_filter. auto.
Qed.

Theorem one_is_order_free rs rs' s : Permutation rs rs' -> one rs s = one rs' s.
Proof.
  intros P. pose proof (most_precise_perm rs rs' s P) as M. unfold one.
  destruct (most_precise rs s) as [|r [|r' l]] eqn:e.
  - apply Permutation_nil in M. rewrite M. auto.
  - apply Permutation_length_1_inv in M. rewrite M. auto.
  - destruct (most_precise rs' s) as [|x [|y m]]; auto.
    apply Permutation_sym, Permutation_length_1_inv in M. discriminate.
Qed.

(* Rules that do not name a subject change no answer about it. *)
Theorem extension_keeps_answers rs added s :
  (forall r, In r added -> names (fst r) s = false) ->
  naming (rs ++ added) s = naming rs s.
Proof.
  intros N. unfold naming. rewrite filter_app.
  replace (filter (fun r => names (fst r) s) added) with (@nil (pattern * nat)); [apply app_nil_r |].
  induction added as [|r l IH]; simpl; auto. rewrite (N r (or_introl eq_refl)). apply IH. intros. apply N. right. auto.
Qed.

(* The patterns that name one subject have one precision each. *)
Lemma same_precision_same_pattern p q s :
  names p s = true -> names q s = true -> precision p = precision q -> p = q.
Proof.
  destruct s as [x y]; destruct p, q; simpl; intros P Q E; try discriminate; auto.
  - rewrite Bool.andb_true_iff, !Nat.eqb_eq in P, Q. destruct P, Q. subst. auto.
  - rewrite Nat.eqb_eq in P, Q. subst. auto.
  - rewrite Nat.eqb_eq in P, Q. subst. auto.
Qed.

(* Where no two rules have one pattern, the most precise rule that names
   a subject is one at most. *)
Theorem one_never_ambiguous rs s :
  NoDup (map fst rs) -> length (most_precise rs s) <= 1.
Proof.
  intros D. unfold most_precise.
  assert (K : forall r r', In r (naming rs s) -> In r' (naming rs s) ->
             precision (fst r) = precision (fst r') -> r = r').
  { intros [p a] [q b] H1 H2 E. unfold naming in *. apply filter_In in H1, H2. destruct H1 as [I1 N1], H2 as [I2 N2].
    simpl in *. pose proof (same_precision_same_pattern p q s N1 N2 E). subst q.
    clear - D I1 I2. induction rs as [|[q c] rs IH]; simpl in *; [contradiction |].
    inversion D as [|? ? n D']; subst.
    destruct I1 as [e1|I1], I2 as [e2|I2]; try congruence.
    - inversion e1; subst. exfalso. apply n. apply (in_map fst _ _ I2).
    - inversion e2; subst. exfalso. apply n. apply (in_map fst _ _ I1).
    - apply IH; auto. }
  generalize (highest (naming rs s)). intros h.
  assert (G : forall l : rules, (forall r r', In r l -> In r' l -> precision (fst r) = precision (fst r') -> r = r') ->
             NoDup l -> length (filter (fun r => Nat.eqb (precision (fst r)) h) l) <= 1).
  { induction l as [|r l IH]; intros U N; simpl; [lia |].
    inversion N as [|? ? n N']; subst.
    destruct (Nat.eqb (precision (fst r)) h) eqn:e; simpl.
    - assert (Z : filter (fun r0 => Nat.eqb (precision (fst r0)) h) l = []).
      { destruct (filter (fun r0 => Nat.eqb (precision (fst r0)) h) l) as [|r' l'] eqn:f; auto.
        assert (I : In r' (filter (fun r0 => Nat.eqb (precision (fst r0)) h) l)) by (rewrite f; left; auto).
        apply filter_In in I. destruct I as [I e'].
        apply Nat.eqb_eq in e, e'. exfalso. apply n. rewrite (U r r'); auto; [left | right | ]; auto; congruence. }
      rewrite Z. simpl. lia.
    - apply IH; auto. intros. apply U; auto; right; auto. }
  apply G; auto.
  unfold naming. apply NoDup_filter. clear K. induction rs as [|r rs IH]; simpl in *; constructor.
  - inversion D; subst. intros I. apply (in_map fst) in I. auto.
  - inversion D; subst. auto.
Qed.

(* Two features that each answer one question about one kind, at one
   precision, are refused under `One`. *)
Theorem one_refuses_contributions p x y s :
  names p s = true -> one [(p, x); (p, y)] s = None.
Proof.
  intros N. unfold one, most_precise, naming, highest. simpl. rewrite N. simpl.
  rewrite Nat.max_0_r, Nat.max_id, Nat.eqb_refl. auto.
Qed.

(* `Every`: every rule that names the subject, its answers joined. *)
Section Every.
Variable join : nat -> nat -> nat.
Definition add (acc : option nat) (x : nat) := match acc with None => Some x | Some y => Some (join y x) end.
Definition every (rs : rules) (s : nat * nat) : option nat := fold_left add (map snd (naming rs s)) None.

Theorem every_is_order_free rs rs' s :
  (forall x a b, join (join x a) b = join (join x b) a) -> (forall a b, join a b = join b a) ->
  Permutation rs rs' -> every rs s = every rs' s.
Proof.
  intros L C P. unfold every.
  assert (P' : Permutation (map snd (naming rs s)) (map snd (naming rs' s)))
    by (apply Permutation_map; apply perm_filter; auto).
  clear P. revert P'. generalize (map snd (naming rs s)) (map snd (naming rs' s)). intros l l' P'.
  generalize (@None nat). induction P'; intros acc; simpl; auto.
  - destruct acc as [z|]; simpl; f_equal; [rewrite L | rewrite C]; auto.
  - rewrite IHP'1. auto.
Qed.

(* A general rule and a narrower one, for one question, in two languages:
   in one the narrower answers b over a, in the other a over b. `One`
   gives the narrower answer in both; `Every` gives the join of the two,
   the same in both. *)
Theorem every_cannot_override a b :
  (forall x y, join x y = join y x) -> a <> b ->
  ~ (every [(Any, a); (Left 1, b)] (1, 0) = one [(Any, a); (Left 1, b)] (1, 0) /\
     every [(Any, b); (Left 1, a)] (1, 0) = one [(Any, b); (Left 1, a)] (1, 0)).
Proof.
  intros C N [E1 E2]. unfold every, one, most_precise, naming in *. simpl in *.
  inversion E1 as [E1']. inversion E2 as [E2']. rewrite C in E2'. congruence.
Qed.

End Every.

(* Facts about lists that more than one file of rules/ uses. *)
From Stdlib Require Import List Arith Lia Permutation.
Import ListNotations.

Lemma nodup_map_filter {A B} (f : A -> B) g l : NoDup (map f l) -> NoDup (map f (filter g l)).
Proof.
  induction l as [|x l IH]; simpl; auto. intros N. inversion N; subst.
  destruct (g x); simpl; auto. constructor; auto.
  intros I. apply in_map_iff in I. destruct I as [y [E I]]. apply filter_In in I.
  apply H1. rewrite <- E. apply in_map. tauto.
Qed.

Lemma filter_within {A} (f g : A -> bool) l :
  (forall x, In x l -> f x = true -> g x = true) -> filter f l = filter f (filter g l).
Proof.
  induction l as [|x l IH]; simpl; auto. intros H.
  assert (IH' := IH (fun y I => H y (or_intror I))).
  destruct (f x) eqn:e.
  - rewrite (H x (or_introl eq_refl) e). simpl. rewrite e. f_equal. auto.
  - destruct (g x); simpl; [rewrite e |]; auto.
Qed.

Lemma one_key {A B} (f : A -> B) l :
  NoDup (map f l) -> (forall x y, In x l -> In y l -> f x = f y) -> length l <= 1.
Proof.
  destruct l as [|x [|y l]]; simpl; try lia. intros N E. inversion N; subst.
  exfalso. apply H1. rewrite (E x y); simpl; auto.
Qed.

Lemma short_permutation {A} (l l' : list A) : Permutation l l' -> length l <= 1 -> l = l'.
Proof.
  intros P L. destruct l as [|x [|y l]]; simpl in L; try lia.
  - symmetry. apply Permutation_nil. auto.
  - symmetry. apply Permutation_length_1_inv. auto.
Qed.


(* Lemmas that are about no part of the engine: lists, paths, numbers and
   the like, stated over the standard library alone. A track that needs
   one looks for it first (`sh lemmas.sh word`), and writes it here and
   not in its own file where it is general, so that the next track finds
   it. This file imports nothing of the proof, so every file may import
   it. *)
From Stdlib Require Import List Bool Arith Permutation Lia.
Import ListNotations.

(* The element at [i] in front of the rest is the list reordered. *)
Lemma permutation_at {A} (l : list A) i y :
  nth_error l i = Some y -> Permutation l (y :: firstn i l ++ skipn (S i) l).
Proof.
  intros H. destruct (nth_error_split l i H) as (l1 & l2 & -> & <-).
  rewrite firstn_app, skipn_app, firstn_all, Nat.sub_diag, skipn_all2 by lia.
  replace (S (length l1) - length l1) with 1 by lia. rewrite app_nil_r. cbn.
  apply Permutation_sym, Permutation_middle.
Qed.

(* A list that holds what another holds has a member where the other does. *)
Lemma existsb_incl {A} (f : A -> bool) l1 l2 : incl l1 l2 -> existsb f l1 = true -> existsb f l2 = true.
Proof.
  intros I H. apply existsb_exists in H as (x & Hx & E). apply existsb_exists. exists x. split; [now apply I|exact E].
Qed.

Lemma flat_map_nil_on {A B} (f : A -> list B) l : (forall x, In x l -> f x = []) -> flat_map f l = [].
Proof. intros H; induction l as [|a l IH]; cbn; [reflexivity|]. rewrite H by now left. apply IH; intros; apply H; now right. Qed.

(* The first of a list joined to another: the first's, else the other's. *)
Lemma find_app {A} (p : A -> bool) l1 l2 :
  find p (l1 ++ l2) = match find p l1 with Some x => Some x | None => find p l2 end.
Proof. induction l1 as [|a l1 IH]; cbn; [reflexivity|]. now destruct (p a). Qed.

Lemma find_ext_in {A} (f g : A -> bool) l : (forall x, In x l -> f x = g x) -> find f l = find g l.
Proof. intros H; induction l as [|a l IH]; cbn; [reflexivity|]. rewrite H by now left. now rewrite IH by (intros; apply H; now right). Qed.

Lemma filter_none_in {A} (p : A -> bool) l : (forall x, In x l -> p x = false) -> filter p l = [].
Proof. intros H; induction l as [|a l IH]; cbn; [reflexivity|]. rewrite H by now left. apply IH; intros; apply H; now right. Qed.

Lemma existsb_none_in {A} (f : A -> bool) l : (forall x, In x l -> f x = false) -> existsb f l = false.
Proof. intros H; induction l as [|a l IH]; cbn; [reflexivity|]. rewrite H by now left. apply IH; intros; apply H; now right. Qed.

Lemma existsb_false_in' {A} (f : A -> bool) l x : existsb f l = false -> In x l -> f x = false.
Proof. intros H Hx. destruct (f x) eqn:E; [|reflexivity]. rewrite <- H. symmetry. apply existsb_exists. now exists x. Qed.

Lemma existsb_orb_and {A} (f : A -> bool) (c : bool) (p : A -> bool) l :
  existsb (fun z => f z || (c && p z)) l = existsb f l || (c && existsb p l).
Proof. induction l as [|a l IH]; cbn; [now rewrite andb_false_r|]. rewrite IH. destruct (f a), c, (p a), (existsb f l), (existsb p l); reflexivity. Qed.

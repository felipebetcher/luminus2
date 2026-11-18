(* Taking ready items in the order of their places sorts them, and no
   comparison of places does it with less.

   A frame takes its ready items one at a time, the least stage first,
   then the earliest place in the text. The items are kept in the order
   work happened to run, which follows the order of waking, so taking all
   r of them in place order puts them in order. The order is forced: a
   frame's verdict must not follow the order of waking (`labels`, and the
   stage theorem of `../rules/`).

   - `sorting_needs_height`: a procedure that compares two items at a
     time and from the answers alone puts n items in order (a tree of
     comparisons) has, for some input, at least log₂ n! comparisons:
     n! ≤ 2^height. The n! orders the items may come in each need their
     own answer, and a tree of height h has at most 2^h.

   So taking r items in place order costs at least log₂ r! orders, about
   log₂ r per item; a heap takes each in O(log r). The count meets the
   bound up to a constant, and it is the one count that follows what is
   around the operation (how many are ready), because the order is. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.

(* ------------------------------------------------------------ trees of comparisons *)

(* Compare the keys of items i and j and go on by the answer; or give the
   items in order. *)
Inductive tree := Leaf (out : list nat) | Cmp (i j : nat) (lt ge : tree).

Fixpoint result (t : tree) (key : nat -> nat) : list nat :=
  match t with Leaf o => o | Cmp i j a b => if key i <? key j then result a key else result b key end.

Fixpoint height (t : tree) : nat :=
  match t with Leaf _ => 0 | Cmp _ _ a b => S (Nat.max (height a) (height b)) end.

Fixpoint outputs (t : tree) : list (list nat) :=
  match t with Leaf o => [o] | Cmp _ _ a b => outputs a ++ outputs b end.

Lemma outputs_length t : length (outputs t) <= 2 ^ height t.
Proof.
  induction t as [o|i j a IHa b IHb]; simpl; [lia |]. rewrite length_app.
  assert (2 ^ height a <= 2 ^ Nat.max (height a) (height b)) by (apply Nat.pow_le_mono_r; lia).
  assert (2 ^ height b <= 2 ^ Nat.max (height a) (height b)) by (apply Nat.pow_le_mono_r; lia).
  lia.
Qed.

Lemma result_in_outputs t key : In (result t key) (outputs t).
Proof.
  induction t as [o|i j a IHa b IHb]; simpl; [auto |]. apply in_or_app. destruct (key i <? key j); auto.
Qed.

(* ------------------------------------------------------------ the orders n items can come in *)

Fixpoint insert_at (i x : nat) (p : list nat) : list nat :=
  match i, p with
  | 0, _ => x :: p
  | S i, y :: rest => y :: insert_at i x rest
  | S _, [] => [x]
  end.

Definition inserts (x : nat) (p : list nat) : list (list nat) :=
  map (fun i => insert_at i x p) (seq 0 (S (length p))).

(* Every list of 0 .. n-1, each once: the keys of n items. *)
Fixpoint perms (n : nat) : list (list nat) :=
  match n with 0 => [[]] | S n => flat_map (inserts n) (perms n) end.

Lemma length_insert_at i x p : length (insert_at i x p) = S (length p).
Proof. revert i. induction p as [|y p IH]; intros [|i]; simpl; auto. Qed.

Lemma in_insert_at i x p y : In y (insert_at i x p) <-> y = x \/ In y p.
Proof.
  revert i. induction p as [|z p IH]; intros [|i]; simpl; try (rewrite IH); intuition congruence.
Qed.

Fixpoint position (x : nat) (l : list nat) : nat :=
  match l with [] => 0 | y :: rest => if Nat.eqb x y then 0 else S (position x rest) end.

Lemma position_insert i x p : ~ In x p -> i <= length p -> position x (insert_at i x p) = i.
Proof.
  revert i. induction p as [|y p IH]; intros [|i] N L; simpl in *; try rewrite Nat.eqb_refl; auto; try lia.
  destruct (Nat.eqb x y) eqn:E; [apply Nat.eqb_eq in E; subst; exfalso; apply N; left; auto |]. f_equal. apply IH; [tauto | lia].
Qed.

Fixpoint drop (x : nat) (l : list nat) : list nat :=
  match l with [] => [] | y :: rest => if Nat.eqb x y then rest else y :: drop x rest end.

Lemma drop_insert i x p : ~ In x p -> drop x (insert_at i x p) = p.
Proof.
  revert i. induction p as [|y p IH]; intros [|i] N; simpl in *; try rewrite Nat.eqb_refl; auto.
  destruct (Nat.eqb x y) eqn:E; [apply Nat.eqb_eq in E; subst; exfalso; apply N; left; auto |]. f_equal. apply IH. tauto.
Qed.

Lemma nodup_insert_at i x p : ~ In x p -> NoDup p -> NoDup (insert_at i x p).
Proof.
  revert i. induction p as [|y p IH]; intros [|i] N D; simpl in *.
  - constructor; [auto | constructor].
  - constructor; [auto | constructor].
  - constructor; auto.
  - inversion D; subst. constructor.
    + rewrite in_insert_at. intros [E | I]; [subst; tauto | auto].
    + apply IH; auto.
Qed.

Lemma perms_shape n p : In p (perms n) -> length p = n /\ NoDup p /\ (forall y, In y p <-> y < n).
Proof.
  revert p. induction n as [|n IH]; simpl; intros p I.
  - destruct I as [<- | []]. simpl. split; [auto | split; [constructor | intros y; split; [tauto | lia]]].
  - apply in_flat_map in I. destruct I as [q [Q I]]. unfold inserts in I. apply in_map_iff in I.
    destruct I as [i [<- _]]. destruct (IH q Q) as [L [D M]].
    assert (N : ~ In n q) by (rewrite M; lia).
    split; [rewrite length_insert_at; auto |]. split; [apply nodup_insert_at; auto |].
    intros y. rewrite in_insert_at, M. lia.
Qed.

Lemma nodup_inserts x p : ~ In x p -> NoDup (inserts x p).
Proof.
  intros N. unfold inserts. apply NoDup_map_NoDup_ForallPairs; [| apply seq_NoDup].
  intros a b A B E. apply in_seq in A. apply in_seq in B.
  rewrite <- (position_insert a x p N), <- (position_insert b x p N) by lia. rewrite E. auto.
Qed.

Lemma nodup_flat_map {A B} (f : A -> list B) l :
  NoDup l -> (forall a, In a l -> NoDup (f a)) ->
  (forall a b y, In a l -> In b l -> In y (f a) -> In y (f b) -> a = b) -> NoDup (flat_map f l).
Proof.
  induction l as [|a l IH]; simpl; intros D F G; [constructor |].
  inversion D; subst. apply NoDup_app; auto.
  - apply IH; auto. intros x y z X Y P Q. apply (G x y z); auto.
  - intros y Y Z. apply in_flat_map in Z. destruct Z as [b [Hb Z]].
    assert (a = b) by (apply (G a b y); auto). subst. auto.
Qed.

Lemma perms_nodup n : NoDup (perms n).
Proof.
  induction n as [|n IH]; simpl; [repeat constructor; auto |].
  apply nodup_flat_map; auto.
  - intros p P. apply nodup_inserts. destruct (perms_shape n p P) as [_ [_ M]]. rewrite M. lia.
  - intros p q y P Q A B. unfold inserts in A, B. apply in_map_iff in A, B.
    destruct A as [i [<- _]]. destruct B as [j [E _]].
    destruct (perms_shape n p P) as [_ [_ Mp]]. destruct (perms_shape n q Q) as [_ [_ Mq]].
    rewrite <- (drop_insert i n p) by (rewrite Mp; lia). rewrite <- E. apply drop_insert. rewrite Mq. lia.
Qed.

Lemma perms_length n : length (perms n) = fact n.
Proof.
  induction n as [|n IH]; simpl; auto. rewrite length_flat_map.
  transitivity (list_sum (map (fun _ => S n) (perms n))).
  - f_equal. apply map_ext_in. intros p P. unfold inserts. rewrite length_map, length_seq.
    destruct (perms_shape n p P) as [L _]. rewrite L. auto.
  - rewrite <- IH. clear IH. induction (perms n) as [|q l IHl]; simpl; [lia |]. rewrite IHl. lia.
Qed.

(* ------------------------------------------------------------ what a sort must give *)

(* The items in order of their keys: for each key, the item that has it. *)
Definition sorted (p : list nat) : list nat := map (fun k => position k p) (seq 0 (length p)).

Lemma position_nth p i : NoDup p -> i < length p -> position (nth i p 0) p = i.
Proof.
  revert i. induction p as [|y p IH]; intros [|i] D L; simpl in *; try lia.
  - rewrite Nat.eqb_refl. auto.
  - inversion D; subst. destruct (Nat.eqb (nth i p 0) y) eqn:E.
    + apply Nat.eqb_eq in E. exfalso. apply H1. rewrite <- E. apply nth_In. lia.
    + f_equal. apply IH; auto. lia.
Qed.

Lemma nth_position p k : In k p -> nth (position k p) p 0 = k.
Proof.
  induction p as [|y p IH]; simpl; [tauto |]. intros [E | I].
  - subst. rewrite Nat.eqb_refl. auto.
  - destruct (Nat.eqb k y) eqn:E; [apply Nat.eqb_eq in E; auto | auto].
Qed.

(* Two orders the items may come in need two answers. *)
Lemma sorted_injective n p q : In p (perms n) -> In q (perms n) -> sorted p = sorted q -> p = q.
Proof.
  intros P Q E. destruct (perms_shape n p P) as [Lp [Dp Mp]]. destruct (perms_shape n q Q) as [Lq [Dq Mq]].
  apply (nth_ext p q 0 0); [lia |]. intros i I.
  set (k := nth i p 0).
  assert (K : k < n) by (apply Mp; apply nth_In; auto).
  assert (Pk : position k p = i) by (apply position_nth; auto).
  assert (Qk : position k q = position k p).
  { unfold sorted in E. rewrite Lp, Lq in E.
    pose proof (f_equal (fun l => nth k l 0) E) as F. simpl in F.
    rewrite !(nth_indep _ 0 (position k p)) in F by (rewrite length_map, length_seq; auto).
    rewrite (map_nth (fun k => position k p) (seq 0 n) k) in F.
    rewrite (nth_indep (map (fun k => position k q) (seq 0 n)) (position k p) (position k q)) in F
      by (rewrite length_map, length_seq; auto).
    rewrite (map_nth (fun k => position k q) (seq 0 n) k), seq_nth in F by auto. simpl in F. auto. }
  fold k. rewrite <- Pk, <- Qk. symmetry. apply nth_position. apply Mq. auto.
Qed.

(* A tree sorts n items where, for each order they may come in, it gives
   the items in the order of their keys. *)
Definition sorts (t : tree) (n : nat) : Prop :=
  forall p, In p (perms n) -> result t (fun i => nth i p 0) = sorted p.

(* It has a path of at least log₂ n! comparisons. *)
Theorem sorting_needs_height t n : sorts t n -> fact n <= 2 ^ height t.
Proof.
  intros S. rewrite <- perms_length. rewrite <- (length_map sorted).
  transitivity (length (outputs t)); [| apply outputs_length].
  apply NoDup_incl_length.
  - apply NoDup_map_NoDup_ForallPairs; [| apply perms_nodup].
    intros p q P Q E. apply (sorted_injective n); auto.
  - intros o O. apply in_map_iff in O. destruct O as [p [<- P]]. rewrite <- (S p P). apply result_in_outputs.
Qed.

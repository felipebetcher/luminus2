(* What any engine must do, over every design.

   - `check_reads_every_item`: any check that decides soundly whether an
     answer may be given again, looking at the state one item at a time,
     looks at every item of the record before it says yes.
   - `restoring_writes_every_change`: taking a store back to where it was
     by writing one place at a time writes at least once each place that
     changed. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.

Section Check.
(* A state seen as the value at each item; a record, a list of items. *)
Variable item value : Type.
Hypothesis item_eq : forall a b : item, {a = b} + {a <> b}.
(* Every item can take two values. *)
Variable other : value -> value.
Hypothesis other_differs : forall v, other v <> v.

(* A check: it looks at one item at a time, and at the end says whether
   the answer may be given again. *)
Inductive check := Look (i : item) (next : value -> check) | Say (b : bool).

Fixpoint says (c : check) (t : item -> value) : bool :=
  match c with Look i next => says (next (t i)) t | Say b => b end.

Fixpoint looked_at (c : check) (t : item -> value) : list item :=
  match c with Look i next => i :: looked_at (next (t i)) t | Say _ => [] end.

(* Sound: it says yes only where every item of the record is as it was. *)
Definition sound (s : item -> value) (record : list item) (c : check) :=
  forall t, says c t = true -> forall i, In i record -> t i = s i.

Lemma same_path c (t t' : item -> value) :
  (forall i, In i (looked_at c t) -> t' i = t i) -> says c t' = says c t /\ looked_at c t' = looked_at c t.
Proof.
  induction c as [i next IH | b]; simpl; intros A; auto.
  rewrite (A i (or_introl eq_refl)). destruct (IH (t i)) as [e1 e2]; [intros x H; apply A; auto |].
  rewrite e1, e2. auto.
Qed.

(* A sound check that gives an answer again where it was found looks at
   every item of its record on the way. *)
Theorem check_reads_every_item s record c :
  sound s record c -> says c s = true -> forall i, In i record -> In i (looked_at c s).
Proof.
  intros S Y i R. destruct (in_dec item_eq i (looked_at c s)) as [|n]; auto. exfalso.
  set (t := fun x => if item_eq x i then other (s x) else s x).
  destruct (same_path c s t) as [e1 _].
  - intros x H. unfold t. destruct (item_eq x i); subst; [contradiction | auto].
  - rewrite Y in e1. specialize (S t e1 i R). unfold t in S.
    destruct (item_eq i i); [apply (other_differs (s i)); auto | auto].
Qed.

End Check.

(* ------------------------------------ what any taking back must write *)

Section Restore.
Variable place value : Type.
Hypothesis place_eq : forall a b : place, {a = b} + {a <> b}.

Definition write (w : place * value) (s : place -> value) : place -> value :=
  fun x => if place_eq x (fst w) then snd w else s x.

Definition write_all (ws : list (place * value)) (s : place -> value) :=
  fold_left (fun acc w => write w acc) ws s.

Lemma keep_all (a : place) l :
  ~ In a l -> filter (fun y => if place_eq y a then false else true) l = l.
Proof.
  induction l as [|y l IH]; simpl; intros n; auto.
  destruct (place_eq y a); [subst; exfalso; apply n; left; auto |]. rewrite IH; auto.
Qed.

Lemma drop_one (a : place) l :
  NoDup l -> length l <= S (length (filter (fun y => if place_eq y a then false else true) l)).
Proof.
  induction 1 as [|x l n D IH]; simpl; [lia |].
  destruct (place_eq x a); simpl; [subst; rewrite keep_all; auto | lia].
Qed.

(* Taking a store back by writing one place at a time writes at least as
   many times as there are places that changed. *)
Theorem restoring_writes_every_change ws : forall (changed : list place) s1 s,
  NoDup changed -> (forall x, In x changed -> s1 x <> s x) ->
  (forall x, write_all ws s1 x = s x) -> length changed <= length ws.
Proof.
  induction ws as [|w ws IH]; simpl; intros changed s1 s D C E.
  - destruct changed as [|x l]; simpl; [lia |]. exfalso. apply (C x); [left |]; auto.
  - set (rest := filter (fun x => if place_eq x (fst w) then false else true) changed).
    assert (L : length changed <= S (length rest)) by (apply drop_one; auto).
    assert (R : length rest <= length ws).
    { apply (IH rest (write w s1) s).
      - unfold rest. apply NoDup_filter. auto.
      - intros x H. unfold rest in H. apply filter_In in H. destruct H as [H1 H2].
        unfold write. destruct (place_eq x (fst w)); [discriminate | apply C; auto].
      - auto. }
    lia.
Qed.

End Restore.

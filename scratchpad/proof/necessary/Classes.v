(* Layer 2, the store: `one_head_parts_one` (EngineStatements.v) with the
   premises it needs. A proposition, not proved. The search
   (search/holes.sh) checks it on every state of its named programs,
   running and explaining.

   `one_head_parts_one_given`: two values of one head in one class have
   their parts in one class, part by part, where no equation of the
   language runs; in a view that has not failed, of a class that met no
   conflict, whose values with a head have one head over one number of
   parts. A class that met a conflict, and explaining a group that
   failed, take in what is told of them and meet it no more; a read by
   head reads a class of one head
   (fixpoint/findings/one_head_parts_one-classes.md). *)
From Stdlib Require Import List.
From Proof Require Import Engine EngineStatements.
Import ListNotations.

Section Classes.
Variable L : language.

(* Every value of [v]'s class in [g]'s view with a head has head [h] over
   [n] parts. *)
Definition one_shape (s : state) (g : list nat) (v : value) (h : head) (n : nat) : Prop :=
  forall u h' us, In u (class_of s g v) -> shape_of L u = HeadOver h' us -> h' = h /\ length us = n.

Definition one_head_parts_one_given : Prop :=
  forall s g v w h ps qs i p q, laws L -> reached L s ->
    (forall t, In t (tasks s) -> match stack t with EquationOf _ _ _ _ :: _ => False | _ => True end) ->
    failed_at s g = false -> marked s g (OfValue v) = false -> one_shape s g v h (length ps) ->
    same_class s g v w = true -> shape_of L v = HeadOver h ps -> shape_of L w = HeadOver h qs ->
    nth_error ps i = Some p -> nth_error qs i = Some q ->
    same_class s g p q = true.

End Classes.

(* The renaming of places that DFresh.v asks for is the identity.

   DFresh.v asks two things of `moved` for every place: it commutes with
   beginning a rule (`moved (0 :: x) = 0 :: moved x`) and with a step on
   (`moved (advance x) = advance (moved x)`). Every place is built from
   the empty place by these two operations, so `moved` is fixed by its
   value at the empty place. The place `[1]` is both one step on from the
   empty place and one step on from `[0]`, and that forces the empty
   place to stay. So `moved` is the identity (`moved_is_identity`).

   Then `moved` cannot take the asker's step `i` to another step `j`
   (`no_step_moves`). By `r_hole`, a hole is renamed only through the key
   of its block, never through its place, so the holes made at step `i`
   are not renamed to those made at step `j`. The instance DFresh.v is
   meant for does not satisfy its hypotheses. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore DKey DFresh.
Import ListNotations.

Section Identity.
Variable moved : list nat -> list nat.
Hypothesis moved_begin : forall x, moved (0 :: x) = 0 :: moved x.
Hypothesis moved_advance : forall x, moved (advance x) = advance (moved x).

Lemma moved_empty : moved [] = [].
Proof.
  pose proof (moved_advance []) as A. pose proof (moved_advance [0]) as B.
  simpl in A, B. rewrite moved_begin in B. rewrite A in B. simpl in B.
  destruct (moved []) as [|h t] eqn:E; auto.
  simpl in B. injection B as _ T. apply (f_equal (@length nat)) in T. simpl in T. lia.
Qed.

Theorem moved_is_identity x : moved x = x.
Proof.
  induction x as [|h t IH]; [apply moved_empty |].
  induction h as [|h IHh].
  - rewrite moved_begin, IH. reflexivity.
  - change (S h :: t) with (advance (h :: t)). rewrite moved_advance, IHh. reflexivity.
Qed.

Corollary no_step_moves i j t : moved (i :: t) = j :: t -> i = j.
Proof. rewrite moved_is_identity. intros E. injection E. auto. Qed.
End Identity.

(* With `moved` the identity, `r_hole` renames a hole by its block's key
   alone: two places of one block are two holes for `r` as they are. *)
Theorem holes_keep_their_place (rename : (nat -> nat) -> nat -> nat) (r : nat -> nat) (rform : nat -> nat)
  (moved : list nat -> list nat) :
  (forall x, moved (0 :: x) = 0 :: moved x) -> (forall x, moved (advance x) = advance (moved x)) ->
  (forall keys x, r (cell_name Hole keys x) = cell_name Hole (map (rkey rename r rform) keys) (moved x)) ->
  forall keys x, r (cell_name Hole keys x) = cell_name Hole (map (rkey rename r rform) keys) x.
Proof. intros B A H keys x. rewrite H, (moved_is_identity moved B A). reflexivity. Qed.

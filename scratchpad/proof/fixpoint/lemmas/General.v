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

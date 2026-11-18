(* What a record on disk holds, and what cannot be there.

   The record forced in a run (`record_is_forced`, Records.v) keeps each
   look and what it found; the key forced across runs (`key_is_forced`,
   Persist.v) keeps the question's shape and nothing a run gives it. On
   disk, read by another run with another store, a record holds:
   - the key of its question: its kind by name or structure, its
     canonical form, the types of the variables it uses, in order
     (Canonical.v);
   - for each look, what is looked at, named by value (the key of the
     fact or question, the place of a variable in the canonical order),
     and what was found there (its value, or its print, Fingerprint.v);
   - for each inner question it asked, that question's key and the answer
     it gave (early cutoff, Cutoff.v), never a pointer to another record;
   - its answer, in the canonical numbers.

   - `each_look_is_needed`: a record that leaves out a look is judged to
     hold on a state where that look gives another value, and there a
     rule that looks as the answer looked answers otherwise. So no look
     may be left out, and with `record_is_forced` nothing more is needed.
   - `judged_through_names`: what judges a record in a run is that run's
     view of each name the record uses; two runs whose stores give the
     same value under every name judge it alike, however each numbers its
     store. A record that names a look by a run's handle (an entry's
     number, a cell) is judged against whatever that handle names in the
     other run (`handle_is_not_a_read`, Persist.v).

   What cannot be on disk at all: anything a run numbers (cells, entries,
   handles), by the above; an answer not final, since a run that finds
   it again finds more (`cycles` in the catalogue: an answer found while
   leaning on an assumption is not the answer); a check still kept, which
   is no answer but work in progress of one run, with that run's scope
   and contexts. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Records.
Import ListNotations.

Arguments Look {item value}.
Arguments Give {item value}.
Arguments answer {item value}.
Arguments looks {item value}.
Arguments agrees {item value}.

Section Needed.
Variable item value : Type.
Hypothesis item_eq : forall a b : item, {a = b} + {a <> b}.
Hypothesis value_eq : forall a b : value, {a = b} + {a <> b}.

(* A record with one look left out holds where that look gives another
   value, and the record whole does not. *)
Theorem each_look_is_needed (seen : list (item * value)) i v w s :
  In (i, v) seen -> (forall v', In (i, v') seen -> v' = v) -> w <> v -> agrees seen s ->
  let t := fun j => if item_eq j i then w else s j in
  agrees (filter (fun x => if item_eq (fst x) i then false else true) seen) t /\ ~ agrees seen t.
Proof.
  intros I U n A t. split.
  - intros j u H. apply filter_In in H as [H e]. simpl in e. unfold t.
    destruct (item_eq j i) as [x|x]; [discriminate | apply A; auto].
  - intros B. apply n. specialize (B i v I). unfold t in B. destruct (item_eq i i) as [_|x]; [auto | contradiction].
Qed.

Corollary each_look_is_needed_by_some_rule (seen_rule : rule item value) s i v w :
  In (i, v) (looks seen_rule s) -> w <> v ->
  ~ reusable item value seen_rule s (fun j => if item_eq j i then w else s j).
Proof.
  intros I n R. apply (proj1 (record_is_forced item value value_eq seen_rule s _)) in R.
  specialize (R i v I). simpl in R. destruct (item_eq i i) as [_|x]; [| contradiction].
  apply n. rewrite R. auto.
Qed.

End Needed.

(* A run's store is seen through its own numbering of names. *)
Section Names.
Variable name handle value : Type.

Definition view (store : handle -> value) (number : name -> handle) : name -> value := fun x => store (number x).

Theorem judged_through_names (r : rule name value) store number store' number' s :
  (forall x, view store' number' x = view store number x) ->
  agrees (looks r s) (view store number) -> agrees (looks r s) (view store' number').
Proof. intros E A x v H. rewrite E. apply A. auto. Qed.

End Names.

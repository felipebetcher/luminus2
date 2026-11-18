(* Labeling in stages: propagate to the fixpoint, run one item, repeat.

   Over Wakes.v's model: propagation is the checks of stage 0, monotone
   functions of the store, run in any order until none changes it.
   Labeling is the work of the stages above 0. It runs only at a fixpoint
   of propagation, one item at a time: the least stage, then the oldest
   by place, both fixed by the text. An item reads the store as it is at
   that moment, its absences included, and may try and take back; so it
   is a function of the store, not a monotone one, and that is all that is
   asked of it here (`label`). An item whose cell was told before it runs
   is dropped: `label` sees the store and does not choose it.

   - `stages_end_alike`: two staged runs from one store, each propagating
     in any order and labeling where propagation ends, end at the same
     store. Every labeling step starts from the same fixpoint in every
     order, so the only order left is that of the items, which the text
     fixes. A refusal is the top, so refused in one order is refused in
     every order.

   What carries this to the design is that an item, run at a fixpoint, is
   a function of it: its trials' propagation is stage-0 work, which ends
   alike in every order (`every_order_ends_alike`), and nothing else can
   tell the cells it fills there (C1, and no frame labels while it waits
   on another block). *)
From Stdlib Require Import List Relations.
From Proof Require Import Wakes.
Import ListNotations.

Section Stages.
Variable store : Type.
Variable join : store -> store -> store.
Hypothesis join_comm : forall a b, join a b = join b a.
Hypothesis join_assoc : forall a b c, join (join a b) c = join a (join b c).
Hypothesis join_idem : forall a, join a a = a.
Variable checks : list (store -> store).
Hypothesis monotone : forall c a b, In c checks -> below store join a b -> below store join (c a) (c b).

(* The next item at a fixpoint, run: the store it leaves, or none where
   no item is left. *)
Variable label : store -> option store.

Inductive staged : store -> store -> Prop :=
  | staged_end s s1 :
      runs store join checks s s1 -> quiescent store join checks s1 -> label s1 = None -> staged s s1
  | staged_label s s1 s2 s3 :
      runs store join checks s s1 -> quiescent store join checks s1 -> label s1 = Some s2 ->
      staged s2 s3 -> staged s s3.

Theorem stages_end_alike s a b : staged s a -> staged s b -> a = b.
Proof.
  intros A. revert b. induction A as [s s1 R Q L | s s1 s2 s3 R Q L _ IH]; intros b B;
    inversion B as [s' t1 R' Q' L' | s' t1 t2 t3 R' Q' L' B']; subst;
    pose proof (every_order_ends_alike store join join_comm join_assoc join_idem checks monotone s _ _ R Q R' Q') as E;
    subst; try congruence.
  rewrite L in L'. injection L' as <-. apply IH. auto.
Qed.

End Stages.

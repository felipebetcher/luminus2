(* What two machines alike are: the relation the order theorems close up
   to (Diamond.v, Closing.v). Two machines are alike where their lists
   hold the same things in any order (the verdicts too, so the same blocks
   have left), and each group's layer holds the same value of every fact
   a block owns, the join of what was told in it, whatever the order, and
   the same equations of the holes and the same obligations, each read as
   a multiset. The log of what
   blocks met (`said`) and the count of steps are not compared: which
   conflict is logged first follows the order the machine runs in. *)
From Stdlib Require Import List Arith Permutation.
From Proof Require Import Design Machine.
Import ListNotations.

(* A list up to the order of its elements, each related by [R]. *)
Definition up_to {A} (R : A -> A -> Prop) (l l' : list A) := exists l1, Permutation l l1 /\ Forall2 R l1 l'.

(* A layer: the latest value of each fact a block owns, and the
   equations of the holes as a multiset, whose meaning is their unifier. *)
Definition layer_alike (l l' : list (nat * nat)) :=
  (forall f, find (owned_part l) f = find (owned_part l') f) /\ Permutation (equations l) (equations l').

(* What a cleared run of a round owes: the same run, its equations and
   the holes it made as multisets. *)
Definition owed_alike (o o' : owed) :=
  owed_run o = owed_run o' /\ Permutation (owed_eqs o) (owed_eqs o') /\ Permutation (owed_dead o) (owed_dead o').

Definition group_alike (h h' : group) :=
  gid h = gid h' /\ up h = up h' /\ kind h = kind h' /\ main h = main h' /\ (ends h = ends h' /\ frozen h = frozen h') /\
  layer_alike (layer h) (layer h') /\ (forall c, In c (made h) <-> In c (made h')) /\ up_to owed_alike (owes h) (owes h').

Inductive saved_alike : saved -> saved -> Prop :=
  | saved_alike_parts ts ts' gs gs' ws ws' its its' xs xs' :
      up_to eq ts ts' -> up_to group_alike gs gs' -> up_to eq ws ws' -> up_to eq its its' ->
      up_to aside_alike xs xs' -> saved_alike (Saved ts gs ws its xs) (Saved ts' gs' ws' its' xs')
with aside_alike : set_aside -> set_aside -> Prop :=
  | aside_alike_parts x s s' : saved_alike s s' -> aside_alike (Aside x s) (Aside x s').

(* Two machines alike: the same things in any order, each group's layer
   holding the same of every fact. *)
Definition alike (m m' : machine) :=
  up_to eq (tasks m) (tasks m') /\ up_to group_alike (groups m) (groups m') /\
  up_to eq (awaiting m) (awaiting m') /\ up_to eq (items m) (items m') /\
  up_to aside_alike (aside m) (aside m') /\ up_to eq (verdicts m) (verdicts m').

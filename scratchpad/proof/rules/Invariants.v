(* What a machine a conductor's run comes to keeps true.

   `../Machine.v`'s steps keep these true of every machine reached from a
   conductor, and of no arbitrary machine: the order theorems
   (Independence.v and the files beside it) take them as what they rest
   on. They are stated here, admitted until proved, each by induction on
   the steps from the conductor; Axioms.v does not print them.

   - `tree`: the groups form a tree under Root: Root is a group, its own
     up, every other group's up is a group, and following ups from any
     group comes to Root.
   - `chain_same`: a group's chain is the same in two trees that give
     each group on it the same up; so a step that adds or takes away
     groups off that chain leaves it alone.
   - `names_once`: no two groups have one name.
   - `one_maker`: no hole is made by two groups.
   - `no_block_after_verdict`: a block's group is not open once the block
     has a verdict.
   - `trial_holds_frame`: while a trial is open, its frame holds no task
     and no group but the trial: everything was taken into it.
   - `waiter_in_parent`: the task waiting for an attempt is in the group
     around it.
   - `consistent`: what the layers from a group out to the innermost
     round hold of a fact joins; a round meets its frame only where it is
     kept, so past a round nothing is asked. *)
From Stdlib Require Import List Arith.
From Proof Require Import Design Machine.
Import ListNotations.

Section Invariants.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Local Abbreviation enabled := (enabled improve final cells_of rule declare).

(* Steps taken in any order. *)
Inductive reaches : machine -> machine -> Prop :=
  | reaches_here m : reaches m m
  | reaches_step m m1 m2 : In m1 (enabled m) -> reaches m1 m2 -> reaches m m2.

(* A machine a conductor's run comes to; a conductor asks each block
   once. *)
Definition reached (m : machine) := exists blocks given answered, reaches (conductor blocks given answered) m.

Definition tree (m : machine) :=
  find_group m [] <> None /\ up_of m [] = [] /\
  (forall h, In h (groups m) -> gid h <> [] -> find_group m (up h) <> None /\ up h <> gid h) /\
  (forall h, In h (groups m) -> In [] (chain m (gid h))).

(* The chain of [g] in a tree is read off the ups along it, whatever the
   other groups are. *)
Lemma chain_same m m' g :
  tree m -> tree m' -> find_group m g <> None ->
  (forall x, In x (chain m g) -> up_of m' x = up_of m x /\ (find_group m' x <> None)) ->
  chain m' g = chain m g.
Admitted.

Definition names_once (m : machine) := NoDup (map gid (groups m)).

Definition one_maker (m : machine) :=
  forall c h1 h2, In h1 (groups m) -> In h2 (groups m) -> In c (made h1) -> In c (made h2) -> gid h1 = gid h2.

Definition no_block_after_verdict (m : machine) :=
  forall h q, In h (groups m) -> kind h = Block q -> ~ In q (map fst (verdicts m)).

Definition trial_holds_frame (m : machine) :=
  forall h, In h (groups m) -> kind h = Trial ->
  (forall t, In t (tasks m) -> group_of t <> up h) /\
  (forall x, In x (groups m) -> up x = up h -> gid x <> up h -> gid x = gid h).

Definition waiter_in_parent (m : machine) :=
  forall g k t h, In (g, k, t) (awaiting m) -> find_group m g = Some h -> group_of t = up h.

(* What the layers along [gs] hold of [f], all joined; None where a join
   refuses. Pairwise is not enough: three values may join two by two
   and not all together. *)
Fixpoint join_all (f : nat) (vs : list nat) : option (option nat) :=
  match vs with
  | [] => Some None
  | v :: rest =>
      match join_all f rest with
      | Some None => Some (Some v)
      | Some (Some w) => match improve f w v with Some x => Some (Some x) | None => None end
      | None => None
      end
  end.
Definition on_groups (m : machine) (gs : list (list nat)) f : list nat :=
  flat_map (fun h => match find (layer_of m h) f with Some v => [v] | None => [] end) gs.

(* A tell is judged against the groups out to the innermost round, so
   no such stretch holds what its join refuses. *)
Definition consistent (m : machine) := forall g f, join_all f (on_groups m (upto_round m (chain m g)) f) <> None.

Theorem reached_invariants m :
  reached m ->
  tree m /\ names_once m /\ one_maker m /\ no_block_after_verdict m /\ trial_holds_frame m /\ waiter_in_parent m /\
  consistent m.
Admitted.

End Invariants.

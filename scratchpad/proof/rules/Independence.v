(* The order theorems over the machine: the statements.

   `../Machine.v` runs the design with nothing run again: a task blocked
   has no step, a group has its own layer of the store, and a group steps
   only where it is settled. Its order theorems follow LVars' (Kuper,
   Turon, Krishnaswami, Newton, POPL 2014, section 5): Independence, then
   two steps from one machine meet again within one step each, then any
   two runs that end, end alike. This file states them, admitted, so that
   they can be read and searched before the proof; Axioms.v does not
   print them.

   - `alike`: two machines are alike where their lists hold the same
     things in any order (the verdicts too, so the same blocks have
     left), and each group sees the same value of every fact. The log of
     what blocks met (`said`) and the count of steps are not compared:
     which conflict is logged first follows the order the machine runs
     in.
   Each is about a machine a conductor's run comes to (`reached`): what
   a step keeps true holds there, and not of every machine.
   - `independence`: a task's step from a machine is the same step from
     the machine with more told, where what more is told is what C1 lets
     some group tell, names no hole the step makes, and leaves every
     chain's join defined; or, there, the step's tell is refused and
     its conflict drops its attempt (`conflict`).
   - `settled_stays`: a group that has a step keeps it under a step
     outside it, or that step took away a group around it (a conflict
     failed an attempt around it).
   - `drop_absorbs`, `drops_nest`: a failure that drops an attempt takes
     with it any step inside that attempt, and a drop of an attempt and
     one of an attempt around it come to the outer drop. With
     `independence` and `settled_stays` they are the cases of
     `local_confluence`: two steps that do not fail meet within one step
     each; a failure and a step inside what it drops meet in one step on
     one side; two failures meet at once.
   - `local_confluence`: two steps from one machine meet again within one
     step each, up to `alike`.
   - `ends_alike`: two runs from one machine that end, end alike.
   Not stated here: that a run ends, and that a block is left waiting
   only on what nothing provides (`refuse_stuck`'s criterion), which are
   apart from the order. *)
From Stdlib Require Import List Arith Permutation.
From Proof Require Import Design Machine.
Import ListNotations.

(* A list up to the order of its elements, each related by [R]. *)
Definition up_to {A} (R : A -> A -> Prop) (l l' : list A) := exists l1, Permutation l l1 /\ Forall2 R l1 l'.

Definition layer_alike (l l' : list (nat * nat)) := forall f, find l f = find l' f.

Definition group_alike (h h' : group) :=
  gid h = gid h' /\ up h = up h' /\ kind h = kind h' /\ main h = main h' /\
  layer_alike (layer h) (layer h') /\ (forall c, In c (made h) <-> In c (made h')).

Inductive saved_alike : saved -> saved -> Prop :=
  | saved_alike_parts ts ts' gs gs' ws ws' its its' xs xs' :
      up_to eq ts ts' -> up_to group_alike gs gs' -> up_to eq ws ws' -> up_to eq its its' ->
      up_to aside_alike xs xs' -> saved_alike (Saved ts gs ws its xs) (Saved ts' gs' ws' its' xs')
with aside_alike : set_aside -> set_aside -> Prop :=
  | aside_alike_parts x s s' : saved_alike s s' -> aside_alike (Aside x s) (Aside x s').

(* A group but for its layer. *)
Definition group_shape (h h' : group) :=
  gid h = gid h' /\ up h = up h' /\ kind h = kind h' /\ main h = main h' /\ (forall c, In c (made h) <-> In c (made h')).

Section Order.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
Hypothesis laws : join_laws improve.
Hypothesis kept : final_is_kept improve final.

Local Abbreviation step_task := (step_task improve final cells_of rule declare).
Local Abbreviation group_step := (group_step improve final cells_of rule declare).
Local Abbreviation enabled := (enabled improve final cells_of rule declare).
Local Abbreviation settled := (settled improve final cells_of rule declare).
Local Abbreviation held := (held improve).

(* Every group sees the same of every fact, in which layer it is told
   being no matter: a read is the join of the layers. *)
Definition sees_alike (m m' : machine) := forall g f, held m g f = held m' g f.

(* Two machines alike: the same things in any order, each group seeing
   the same of every fact. *)
Definition alike (m m' : machine) :=
  up_to eq (tasks m) (tasks m') /\ up_to group_shape (groups m) (groups m') /\ sees_alike m m' /\
  up_to eq (awaiting m) (awaiting m') /\ up_to eq (items m) (items m') /\
  up_to aside_alike (aside m) (aside m') /\ up_to eq (verdicts m) (verdicts m').

(* The same lists in the same order, each group seeing the same. *)
Definition same_but_layers (m m' : machine) :=
  tasks m = tasks m' /\ Forall2 group_shape (groups m) (groups m') /\ sees_alike m m' /\
  awaiting m = awaiting m' /\ items m = items m' /\ aside m = aside m' /\ verdicts m = verdicts m'.

(* What the layers along [g]'s chain hold of [f], all joined; None
   where a join refuses. Pairwise is not enough: three values may join
   two by two and not all together. *)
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
Definition on_chain (m : machine) g f : list nat :=
  flat_map (fun h => match find (layer_of m h) f with Some v => [v] | None => [] end) (chain m g).

(* No chain holds what its join refuses: a tell is judged against what
   is held. *)
Definition consistent (m : machine) := forall g f, join_all f (on_chain m g f) <> None.

(* Steps taken in any order. *)
Inductive reaches : machine -> machine -> Prop :=
  | reaches_here m : reaches m m
  | reaches_step m m1 m2 : In m1 (enabled m) -> reaches m1 m2 -> reaches m m2.

(* A machine a conductor's run comes to; a conductor asks each block
   once. What a step keeps true of a machine (each group named once, no
   hole made by two groups, a trial holding what its frame held, a waiter
   in its group's parent, every chain's join defined) holds of these, and
   of no arbitrary machine. *)
Definition reached (m : machine) := exists blocks given answered, reaches (conductor blocks given answered) m.

(* More told: each fact of [d] joined into its group's layer, each block
   of [l] answered, so left. None where a join refuses. *)
Fixpoint told_more (m : machine) (d : list (list nat * nat * nat)) : option machine :=
  match d with
  | [] => Some m
  | (g, f, v) :: rest =>
      match told_more m rest with
      | None => None
      | Some m' => match join_into improve m' g [(f, v)] with inl m'' => Some m'' | inr _ => None end
      end
  end.
Definition more (m : machine) (d : list (list nat * nat * nat)) (l : list (nat * result)) : option machine :=
  option_map (fun m' => with_verdicts m' (l ++ verdicts m')) (told_more m d).

(* What more is told is what C1 lets some group tell, and names no hole
   the step of [t] makes. *)
Definition apart (m : machine) (t : task) (d : list (list nat * nat * nat)) :=
  (forall g f v, In (g, f, v) d -> made_here m g f = true) /\
  (forall g f v kd, In (g, f, v) d -> f <> fact_code (Made (cell_name kd (map fst (open_of t)) (place_of t)))).

Theorem independence m i t m' d l mp :
  reached m -> nth_error (tasks m) i = Some t -> step_task m i t = Some m' ->
  apart m t d -> more m d l = Some mp -> consistent mp ->
  (exists mp' mq, step_task mp i t = Some mp' /\ more m' d l = Some mq /\ same_but_layers mp' mq) \/
  (exists c v k, prog_of t = Tell c v k /\
                 step_task mp i t = Some (conflict mp (group_of t) (Clash (fact_code c) v))).
Admitted.

(* A group that has a step keeps it under a step of a task not inside
   it, or of a group neither inside it nor around it; or that step took
   away a group around it (a conflict failed an attempt around it), and
   with it the group, or, where that was a trial, the group as it was in
   the trial. It is about a group with a step, not any settled one: a
   round whose rule has not answered counts as settled, has no step, and
   is seen through to its frame, whose tasks may wake it. *)
Theorem settled_stays m g m1 :
  reached m -> group_step m g <> None ->
  ((exists i t, nth_error (tasks m) i = Some t /\ within m (group_of t) g = false /\ step_task m i t = Some m1) \/
   (exists h, within m h g = false /\ within m g h = false /\ group_step m h = Some m1)) ->
  (exists a, within m g a = true /\ find_group m1 a = None) \/ group_step m1 g <> None.
Admitted.

(* A step whose work lies inside attempt [a]: a task within it, or a
   group step of a group strictly within it. A step of [a] itself may
   take [a] away, and then no drop of it follows. *)
Definition inside_step (m : machine) (a : list nat) (m2 : machine) :=
  (exists j u, nth_error (tasks m) j = Some u /\ within m (group_of u) a = true /\ step_task m j u = Some m2) \/
  (exists h, strictly m h a = true /\ group_step m h = Some m2).

(* A failure that drops an attempt takes with it any step whose work
   lies inside that attempt: dropping it after that step is dropping it
   alone. *)
Theorem drop_absorbs m a w m2 :
  reached m -> find_group m a <> None -> a <> [] -> attempt_of m a = a -> inside_step m a m2 ->
  find_group m2 a <> None ->
  alike (drop m2 a w) (drop m a w).
Admitted.

(* Two drops, of an attempt and of one around it, come to the outer
   drop. *)
Theorem drops_nest m a b w1 w2 :
  reached m -> find_group m a <> None -> within m a b = true ->
  alike (drop (drop m a w1) b w2) (drop m b w2).
Admitted.

(* One step, or none. *)
Definition at_most_one (m m' : machine) := m' = m \/ In m' (enabled m).

Theorem local_confluence m m1 m2 :
  reached m -> In m1 (enabled m) -> In m2 (enabled m) ->
  exists m3 m4, at_most_one m1 m3 /\ at_most_one m2 m4 /\ alike m3 m4.
Admitted.

Theorem ends_alike m m1 m2 :
  reached m -> reaches m m1 -> reaches m m2 -> enabled m1 = [] -> enabled m2 = [] -> alike m1 m2.
Admitted.

End Order.

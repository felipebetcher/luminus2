(* The order theorems over the machine: what is alike, and Independence.

   `../Machine.v` runs the design with nothing run again: a task blocked
   has no step, a group has its own layer of the store, and a group steps
   only where it is settled. Its order theorems follow LVars' (Kuper,
   Turon, Krishnaswami, Newton, POPL 2014, section 5): Independence, then
   two steps from one machine meet again within one step each
   (Confluence.v, from this file, Stays.v and Drops.v), then any two runs
   that end, end alike (Tiling.v, Confluence.v). Each is about a machine a
   conductor's run comes to (`reached`, Invariants.v).

   - `alike`: two machines are alike where their lists hold the same
     things in any order (the verdicts too, so the same blocks have
     left), and each group's layer holds the same value of every fact:
     the join of what was told in it, whatever the order. The log of
     what blocks met (`said`) and the count of steps are not compared:
     which conflict is logged first follows the order the machine runs
     in.
   - `independence`: a task's step from a machine is the same step from
     the machine with more told, where what more is told is what C1 lets
     some group tell, names no hole the step makes, and leaves every
     chain's join defined; or, there, the step's tell is refused and
     its conflict drops its attempt (`conflict`). *)
From Stdlib Require Import List Arith Permutation.
From Proof Require Import Design Machine Invariants.
Import ListNotations.

(* A list up to the order of its elements, each related by [R]. *)
Definition up_to {A} (R : A -> A -> Prop) (l l' : list A) := exists l1, Permutation l l1 /\ Forall2 R l1 l'.

Definition layer_alike (l l' : list (nat * nat)) := forall f, find l f = find l' f.

Definition group_alike (h h' : group) :=
  gid h = gid h' /\ up h = up h' /\ kind h = kind h' /\ main h = main h' /\ ends h = ends h' /\
  layer_alike (layer h) (layer h') /\ (forall c, In c (made h) <-> In c (made h')).

Inductive saved_alike : saved -> saved -> Prop :=
  | saved_alike_parts ts ts' gs gs' ws ws' its its' xs xs' :
      up_to eq ts ts' -> up_to group_alike gs gs' -> up_to eq ws ws' -> up_to eq its its' ->
      up_to aside_alike xs xs' -> saved_alike (Saved ts gs ws its xs) (Saved ts' gs' ws' its' xs')
with aside_alike : set_aside -> set_aside -> Prop :=
  | aside_alike_parts x s s' : saved_alike s s' -> aside_alike (Aside x s) (Aside x s').

(* A group but for its layer. *)
Definition group_shape (h h' : group) :=
  gid h = gid h' /\ up h = up h' /\ kind h = kind h' /\ main h = main h' /\ ends h = ends h' /\
  (forall c, In c (made h) <-> In c (made h')).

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
Local Abbreviation reached := (reached improve final cells_of rule declare).
Local Abbreviation reaches := (reaches improve final cells_of rule declare).
Local Abbreviation consistent := (consistent improve).

(* Every group sees the same of every fact, in which layer it is told
   being no matter: a read is the join of the layers. A tell is judged
   against the layers out to the innermost round only, so what they hold
   is compared too. *)
Definition sees_alike (m m' : machine) :=
  forall g f, held m g f = held m' g f /\
              held_in improve m (upto_round m (chain m g)) f = held_in improve m' (upto_round m' (chain m' g)) f.

(* Two machines alike: the same things in any order, each group's layer
   holding the same of every fact. *)
Definition alike (m m' : machine) :=
  up_to eq (tasks m) (tasks m') /\ up_to group_alike (groups m) (groups m') /\
  up_to eq (awaiting m) (awaiting m') /\ up_to eq (items m) (items m') /\
  up_to aside_alike (aside m) (aside m') /\ up_to eq (verdicts m) (verdicts m').

(* The same lists in the same order, each group seeing the same. *)
Definition same_but_layers (m m' : machine) :=
  tasks m = tasks m' /\ Forall2 group_shape (groups m) (groups m') /\ sees_alike m m' /\
  awaiting m = awaiting m' /\ items m = items m' /\ aside m = aside m' /\ verdicts m = verdicts m'.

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

End Order.

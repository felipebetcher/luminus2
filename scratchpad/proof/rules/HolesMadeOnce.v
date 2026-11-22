(* Two tasks never make one hole, and no task makes a hole made already:
   `places_fresh` (Preserved.v), which every reached machine keeps, read
   for the step that makes a hole.

   Machine.v names a hole by its block and its place in the block
   (`cell_name`), and every ask runs its rule at a place of its own. So
   two runs of one question at once, whatever the order of their steps
   and whichever threads take them, make holes apart, and each fills only
   its own: the second run of a question beside the first is a run of
   Machine.v like any other. *)
From Stdlib Require Import List.
From Proof Require Import Design Machine Invariants Preserved.
Import ListNotations.

Section HolesMadeOnce.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable whole : nat -> option nat.
Variable cells_of : nat -> list nat.
Variable shape_of : nat -> shape.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
Hypothesis laws : join_laws improve.

(* The hole a task at `NewCell Hole` makes (Machine.v, `step_task`). *)
Definition hole_made (t : task) : nat := cell_name Hole (map fst (open_of t)) (place_of t).

(* A task about to make a hole claims its place, and the hole it makes is
   the one the discipline names there. *)
Lemma making_claims m t k :
  full improve declare m -> In t (tasks m) -> prog_of t = Ask (NewCell Hole) k ->
  task_claim from m t (place_of t) /\ hole_at t (place_of t) = hole_made t.
Proof.
  intros F In_t P.
  destruct F as (_ & (_ & Shaped & Fit & _) & _ & _).
  destruct (Shaped t (or_introl In_t)) as ((Check & Block & _) & _).
  destruct (Fit t (or_introl In_t)) as (NE & _).
  assert (NT : terminal_stack (stack t) = false).
  { destruct (stack t) as [| fr [| fr' rest]] eqn:S; [reflexivity | | reflexivity].
    destruct fr as [k' q sc fo op pl st | g | q a | b]; try reflexivity.
    - destruct (Check q a eq_refl) as [(us & E) | (r & E)]; rewrite P in E; discriminate.
    - destruct (Block b eq_refl) as [E | (r & E)]; rewrite P in E; discriminate. }
  split.
  - unfold task_claim. rewrite NT, P. left. apply from_refl, NE.
  - unfold hole_at, hole_made, hole_keys.
    destruct (open_of t) as [| o os] eqn:O; [| reflexivity].
    destruct (stack t) as [| fr [| fr' rest]] eqn:S; try reflexivity;
      destruct fr; try reflexivity; cbn in NT; discriminate.
Qed.

Lemma task_claimant m i t :
  nth_error (tasks m) i = Some t -> nth_error (claimants from m) i = Some (t, task_claim from m t).
Proof.
  intro H. unfold claimants. rewrite nth_error_app1.
  - rewrite nth_error_map, H. reflexivity.
  - rewrite length_map. apply nth_error_Some. rewrite H. discriminate.
Qed.

(* Two tasks of a reached machine, each about to make a hole: two holes,
   neither made by any group yet. *)
Theorem holes_made_once m i j ti tj ki kj :
  reached improve final whole cells_of shape_of rule declare m ->
  nth_error (tasks m) i = Some ti -> nth_error (tasks m) j = Some tj -> i <> j ->
  prog_of ti = Ask (NewCell Hole) ki -> prog_of tj = Ask (NewCell Hole) kj ->
  hole_made ti <> hole_made tj /\ forall h, In h (groups m) -> ~ In (hole_made ti) (made h).
Proof.
  intros R Hi Hj Nij Pi Pj.
  pose proof (reached_full improve final whole cells_of shape_of rule declare laws m R) as F.
  assert (Ini : In ti (tasks m)) by (eapply nth_error_In; exact Hi).
  assert (Inj : In tj (tasks m)) by (eapply nth_error_In; exact Hj).
  destruct (making_claims m ti ki F Ini Pi) as (Ci & Ei).
  destruct (making_claims m tj kj F Inj Pj) as (Cj & Ej).
  pose proof F as (_ & (PF & _) & _ & _).
  destruct PF as (Apart & _ & Unmade & Names & _).
  pose proof (task_claimant m i ti Hi) as Ai. pose proof (task_claimant m j tj Hj) as Aj.
  assert (Pl : place_of ti <> place_of tj).
  { intro E. apply (Apart i j _ _ (place_of ti) Ai Aj Nij Ci). rewrite E. exact Cj. }
  split.
  - rewrite <- Ei, <- Ej.
    apply (Names (ti, task_claim from m ti) (tj, task_claim from m tj) (place_of ti) (place_of tj));
      [eapply nth_error_In; exact Ai | eapply nth_error_In; exact Aj | exact Ci | exact Cj | exact Pl].
  - intros h Hh. rewrite <- Ei.
    exact (Unmade (ti, task_claim from m ti) (place_of ti) h (nth_error_In _ _ Ai) Ci Hh).
Qed.

End HolesMadeOnce.

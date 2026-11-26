(* Why `well_formed` (Engine.v) holds that a task returns to a group's
   body only where the group has no outcome yet (`bodies_unanswered`):
   for every language, a state that holds every other part of it can hold
   a group that has answered beside a task that returns to its body, and
   the return writes the group's outcome over the one it held, so
   `grows_ret` fails there. No run reaches it: a group's body is one
   task, and it ends where it returns. *)
From Stdlib Require Import List Bool.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.Ret.
Import ListNotations.

Section RetCounterexample.
Variable L : language.

Definition answered_frame := Group [1] [] Frame None [] [] [] [] (Some (Answered (Ok (Value 0)))) [] [] [] [] [] None.
Definition root_alone := Group [] [] Root None [] [] [] [] None [] [] [] [] [] None.
Definition returns_again := Task (Ret (Ok (Value 1))) [MainOf [1]] [] [1] [0; 1] (Block 0) (Own (Block 0)) [].
Definition answered_twice := State [returns_again] [answered_frame; root_alone] [] [] [] [] [] None Running.

(* `well_formed` but its last part. *)
Definition well_formed_but_bodies (s : state) : bool :=
  groups_apart s && ends_after_main s && opened_fresh s && root_without_cycle L s && refuted_failed L s &&
  parents_held s && chains_reach_root s && tasks_in_groups s && tasks_apart s && waiters_apart s && choices_apart s &&
  root_held s && rounds_standing s && facts_apart s && decisions_name_holes L s && decisions_agree L s && views_bounded L s &&
  names_owned s && running_keeps_none s.

Lemma answered_twice_wf : well_formed_but_bodies answered_twice = true.
Proof. reflexivity. Qed.

(* `grows_ret` as it was stated, over states well formed but for bodies. *)
Definition grows_ret_any_body : Prop :=
  forall s i t s', laws L -> mode_of s = Running -> well_formed_but_bodies s = true -> nth_error (tasks s) i = Some t ->
    is_ret (program t) -> step_task L s i t = Some s' -> faulted (step_ends L s') = None ->
    forall j, In j (items_of s) -> j <> ITask t -> covered L (step_ends L s') j.

Theorem grows_ret_fails : laws L -> ~ grows_ret_any_body.
Proof.
  intros Hl H.
  assert (Hs : step_task L answered_twice 0 returns_again =
               Some (set_group (replace answered_twice 0 []) (with_main answered_frame (Ok (Value 1)) [0; 1]))) by reflexivity.
  assert (Hf : faulted (step_ends L (set_group (replace answered_twice 0 []) (with_main answered_frame (Ok (Value 1)) [0; 1]))) = None)
    by reflexivity.
  assert (Hj : In (IMain [1] (Answered (Ok (Value 0))) []) (items_of answered_twice)) by (cbn; tauto).
  pose proof (H answered_twice 0 returns_again _ Hl eq_refl (answered_twice_wf) eq_refl (ex_intro _ _ eq_refl) Hs Hf _ Hj
                ltac:(discriminate)) as C.
  destruct C as [(g & Ig & F)|C].
  - injection Ig as <-. discriminate F.
  - cbn in C. repeat (destruct C as [C|C]; [discriminate C|]). destruct C.
Qed.
End RetCounterexample.

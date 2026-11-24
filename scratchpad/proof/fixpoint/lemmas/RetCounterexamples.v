(* Why `grows_ret` asks the group a body returns to to hold no outcome
   yet (`grows_ret_given`, Ret.v): for every language, a well-formed
   state can hold a group that has answered beside a task that returns
   to its body, and the return writes the group's outcome over the one it
   held. `well_formed` (Engine.v) does not rule that out; no run reaches
   it, for a group's body is one task, and it ends where it returns. *)
From Stdlib Require Import List Bool.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.Ret.
Import ListNotations.

Section RetCounterexample.
Variable L : language.

Definition answered_frame := Group [1] [] Frame None [] [] [] [] (Some (Answered (Ok (Value 0)))) [] [] [] [] [].
Definition root_alone := Group [] [] Root None [] [] [] [] None [] [] [] [] [].
Definition returns_again := Task (Ret (Ok (Value 1))) [MainOf [1]] [] [1] [0; 1] (Block 0) (Own (Block 0)) [].
Definition answered_twice := State [returns_again] [answered_frame; root_alone] [] [] [] [] [] None Running.

Lemma answered_twice_wf : wf L answered_twice.
Proof. reflexivity. Qed.

Theorem grows_ret_fails : laws L -> ~ grows_ret L.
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

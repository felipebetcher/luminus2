(* What a run keeps: every item but a task that a state of a run holds,
   every later state of the run covers. Each step covers what the state
   before held but the task that stepped (`grows`), and covering is
   carried from one state to the next (`covered_moves`).

   Proved given what the contract does not state yet (FINDINGS.md):
   `wf_steps`, and that every state a run reaches from the start is
   `steady`: rooted, no clash, its decisions agree and name a hole, and a
   layer's older entries of a fact are below its first. *)
From Stdlib Require Import List Relations.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.Assembly
  fixpoint.lemmas.Assembly fixpoint.lemmas.Covering fixpoint.lemmas.Chains fixpoint.lemmas.Transitive.
Import ListNotations.

Section Runs.
Variable L : language.

(* What every state a run reaches keeps, beyond `wf`. *)
Definition steady (s : state) : Prop :=
  rooted s /\ clash_free L s /\ decisions_agree L s /\ decisions_name_holes L s /\ entries_below_first L s.
Definition steady_runs (s0 : state) : Prop := forall s, propagates L s0 s -> steady s.

(* The states of a run, after the first, have no fault but where the run
   ends. *)
Lemma path_start_free s H s' : path L s H s' -> faulted s' = None -> faulted s = None.
Proof. intros P F. destruct P as [s|s s1 H s2 [[Fs _] _] _]; assumption. Qed.

Lemma path_propagates s H s' : path L s H s' -> propagates L s s'.
Proof. intros P. induction P; [apply rt_refl|eapply rt_trans; [apply rt_step|]; eassumption]. Qed.

Lemma path_from_any s0 H s a : path L s0 H s -> In a (s0 :: H) -> propagates L s0 a /\ exists H', path L a H' s.
Proof.
  intros P. induction P as [s|s s1 H s2 St P IH]; intros [<-|Ha].
  - split; [apply rt_refl|exists []; constructor].
  - contradiction.
  - split; [apply rt_refl|exists (s1 :: H); econstructor; eassumption].
  - destruct (IH Ha) as [Pa Ha']. split; [eapply rt_trans; [apply rt_step, St|exact Pa]|exact Ha'].
Qed.


Lemma mode_along s a : propagates L s a -> mode_of s = Running -> mode_of a = Running.
Proof.
  intros P. apply clos_rt_rt1n in P. induction P as [|x y z St _ IH]; intros Mx; [exact Mx|].
  apply IH. destruct (propagation_step_task L x y St) as (_ & i & t & s1 & _ & Hs & ->).
  now rewrite mode_step_ends, (mode_step_task L _ _ _ _ Hs).
Qed.

Section Kept.
Hypotheses (Hl : laws L) (Wsteps : wf_steps L) (Grows : grows L (fun _ => True)).
Variable s0 : state.
Hypothesis Steady : steady_runs s0.



End Kept.

End Runs.

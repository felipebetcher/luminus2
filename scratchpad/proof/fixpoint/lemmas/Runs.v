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

Lemma wf_along : laws L -> wf_steps L -> forall s a, propagates L s a -> wf L s -> wf L a.
Proof.
  intros Hl Ws s a P. apply clos_rt_rt1n in P. induction P as [|x y z St _ IH]; intros Wx; [exact Wx|].
  apply IH. exact (Ws x y Hl Wx (propagation_is_step L x y St)).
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

(* What a state of the run covers, but a task, every later state covers. *)
Lemma covered_along a H s j : propagates L s0 a -> wf L a -> mode_of a = Running -> path L a H s -> faulted s = None ->
  (forall t, j <> ITask t) -> covered L a j -> covered L s j.
Proof.
  intros Pa Wa Ma P. revert Pa Wa Ma. induction P as [a|a b H s St P IH]; intros Pa Wa Ma Fs Nt C; [exact C|].
  destruct (propagation_step_task L a b St) as (Fa & i & t & s1 & Hn & Hs & Eb).
  assert (Pb : propagates L s0 b) by (eapply rt_trans; [exact Pa|apply rt_step, St]).
  assert (Wb : wf L b) by exact (Wsteps a b Hl Wa (propagation_is_step L a b St)).
  assert (Mb : mode_of b = Running) by (rewrite Eb, mode_step_ends, (mode_step_task L _ _ _ _ Hs); exact Ma).
  assert (Fb : faulted b = None) by exact (path_start_free b H s P Fs).
  assert (Bb : below_but_tasks L a b).
  { intros k Hk Nk. rewrite Eb in Fb |- *. exact (Grows a i t s1 Hl Ma Wa Hn I Hs Fb k Hk (Nk t)). }
  destruct (Steady a Pa) as (Ra & _ & _ & Holes & _). destruct (Steady b Pb) as (Rb & Cb & Ab & _ & _).
  apply IH; try assumption.
  eapply covered_moves; eassumption.
Qed.

(* `run_covers`, given the run steady and `wf_steps`. *)
Theorem run_covers_given : run_covers L s0.
Proof.
  intros H s a j _ Hm Hw P _ [Fs _] Ha Hj Nt.
  destruct (path_from_any s0 H s a P Ha) as [Pa (H' & Pas)].
  pose proof (wf_along Hl Wsteps s0 a Pa Hw) as Wa.
  pose proof (mode_along s0 a Pa Hm) as Ma.
  destruct (Steady a Pa) as (_ & _ & Ag & _ & Eb).
  apply (covered_along a H' s j Pa Wa Ma Pas Fs Nt).
  exact (covered_refl_given L a j Hl Wa Ag Eb Hj).
Qed.

(* `start_kept`, given the run steady and `wf_steps`. *)
Theorem start_kept_given : start_kept L s0.
Proof.
  intros H s Hl' Hm Hw P Fs i Hi Nt.
  destruct (Steady s0 (rt_refl _ _ s0)) as (_ & _ & Ag & _ & Eb).
  apply (covered_along s0 H s i (rt_refl _ _ s0) Hw Hm P Fs Nt).
  exact (covered_refl_given L s0 i Hl Hw Ag Eb Hi).
Qed.
End Kept.

(* `start_kept_from_grows`, given `wf_steps` and every run steady. *)
Theorem start_kept_from_grows_given :
  laws L -> wf_steps L -> (forall s0, steady_runs s0) -> start_kept_from_grows L.
Proof. intros Hl Ws St s0 G. exact (start_kept_given Hl Ws G s0 (St s0)). Qed.
End Runs.

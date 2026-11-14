(** The rule of waits as a system of threads, frames and signals.

    This file states the rule of a turn that waits
    ([language/concurrency.md], Waits) over an abstract machine. A program is
    any choice of steps the rule allows, so a property of every run of this
    system holds of every program that keeps the rule.

    - A thread is a stack of frames and a list of the signals it owes.
    - A frame is one call. Its rank is what is left of its work, in a well
      founded order; every step of the frame makes it go down.
    - An activation is the frames of one loop, or of one call of a function,
      from its entry on. It names a finite list of signals at its entry, and
      has a ceiling: the rank of the frame that entered it. Every frame of
      the activation stays below the ceiling.
    - A call starts an activation. A turn of a loop is a self-call: a new
      frame of the same activation. A turn that does not wait goes below the
      rank of the frame that makes it. A turn that waits observed that one of
      the named signals is unset, at a level below every level its thread
      owes, and may take any rank below the ceiling: [wait_bound].

    [wait_bound] is a parameter. [termination.v] proves that no fair run is
    infinite where the next turn of a wait stays below the ceiling.
    [counterexample.v] gives a fair infinite run where it is free.

    A wait does not check that its signal is unset. That a thread observes a
    set signal as unset only finitely often is a premise on runs, [visible]:
    it holds with nothing to prove where every observation reads the last
    write, and it is the visibility of stores where reads may be stale. *)

From stdpp Require Import base list decidable.
From stdpp Require Import options.

Section system.
  Context {Level Rank : Type}.
  Context (level_lt : Level → Level → Prop) (rank_lt : Rank → Rank → Prop).
  (** [wait_bound r ceiling]: a waiting turn may give the next turn the rank
      [r], in an activation whose ceiling is [ceiling]. *)
  Context (wait_bound : Rank → Rank → Prop).

  Record frame := Frame {
    frame_id : nat;
    (** The ids of the frames that made this one, nearest first. *)
    frame_ancestors : list nat;
    frame_activation : nat;
    frame_rank : Rank;
  }.

  Record thread := Thread {
    thread_stack : list frame;
    thread_owed : list nat;
  }.

  Record activation := Activation {
    activation_signals : list nat;
    activation_ceiling : Rank;
  }.

  Record config := Config {
    config_threads : list thread;
    (** The level of each signal made, by its id. *)
    config_levels : list Level;
    config_set : list nat;
    config_activations : list activation;
    config_next_frame : nat;
  }.

  Inductive kind :=
    | Local
    | Call
    | SelfCall
    | Wait (signal : nat)
    | Spawn
    | Make
    | SetSignal (signal : nat)
    | Return.

  Definition with_rank (f : frame) (r : Rank) : frame :=
    Frame (frame_id f) (frame_ancestors f) (frame_activation f) r.

  (** A frame made by [f], with the next id. *)
  Definition child (c : config) (f : frame) (a : nat) (r : Rank) : frame :=
    Frame (config_next_frame c) (frame_id f :: frame_ancestors f) a r.

  Definition replace (c : config) (t : nat) (th : thread) : config :=
    Config (<[t := th]> (config_threads c)) (config_levels c) (config_set c)
      (config_activations c) (config_next_frame c).

  (** [c] with its next frame id taken. *)
  Definition taken (c : config) : config :=
    Config (config_threads c) (config_levels c) (config_set c)
      (config_activations c) (S (config_next_frame c)).

  Definition ceiling_of (c : config) (f : frame) : option Rank :=
    activation_ceiling <$> config_activations c !! frame_activation f.

  Definition signals_of (c : config) (f : frame) : list nat :=
    from_option activation_signals [] (config_activations c !! frame_activation f).

  (** The level of [s] is below the level of every signal in [owed]. *)
  Definition below (c : config) (s : nat) (owed : list nat) : Prop :=
    ∃ l, config_levels c !! s = Some l ∧
      ∀ o lo, o ∈ owed → config_levels c !! o = Some lo → level_lt l lo.

  Inductive step : config → nat → kind → config → Prop :=
    | step_local c t f fs owed r :
        config_threads c !! t = Some (Thread (f :: fs) owed) →
        rank_lt r (frame_rank f) →
        step c t Local (replace c t (Thread (with_rank f r :: fs) owed))
    | step_call c t f fs owed signals rest r :
        config_threads c !! t = Some (Thread (f :: fs) owed) →
        rank_lt rest (frame_rank f) →
        rank_lt r (frame_rank f) →
        Forall (λ s, s < length (config_levels c)) signals →
        let a := length (config_activations c) in
        step c t Call
          (Config
            (<[t := Thread (child c f a r :: with_rank f rest :: fs) owed]> (config_threads c))
            (config_levels c) (config_set c)
            (config_activations c ++ [Activation signals (frame_rank f)])
            (S (config_next_frame c)))
    | step_self_call c t f fs owed rest r :
        config_threads c !! t = Some (Thread (f :: fs) owed) →
        rank_lt rest (frame_rank f) →
        rank_lt r (frame_rank f) →
        step c t SelfCall
          (taken (replace c t
            (Thread (child c f (frame_activation f) r :: with_rank f rest :: fs) owed)))
    | step_wait c t f fs owed s ceiling rest r :
        config_threads c !! t = Some (Thread (f :: fs) owed) →
        ceiling_of c f = Some ceiling →
        s ∈ signals_of c f →
        below c s owed →
        rank_lt rest (frame_rank f) →
        wait_bound r ceiling →
        step c t (Wait s)
          (taken (replace c t
            (Thread (child c f (frame_activation f) r :: with_rank f rest :: fs) owed)))
    | step_spawn c t f fs owed given rest r :
        config_threads c !! t = Some (Thread (f :: fs) owed) →
        given ⊆ owed →
        rank_lt rest (frame_rank f) →
        rank_lt r (frame_rank f) →
        let a := length (config_activations c) in
        step c t Spawn
          (Config
            (<[t := Thread (with_rank f rest :: fs) (filter (λ o, o ∉ given) owed)]>
               (config_threads c)
             ++ [Thread [child c f a r] given])
            (config_levels c) (config_set c)
            (config_activations c ++ [Activation [] (frame_rank f)])
            (S (config_next_frame c)))
    | step_make c t f fs owed l rest :
        config_threads c !! t = Some (Thread (f :: fs) owed) →
        rank_lt rest (frame_rank f) →
        step c t Make
          (Config
            (<[t := Thread (with_rank f rest :: fs) (length (config_levels c) :: owed)]>
               (config_threads c))
            (config_levels c ++ [l]) (config_set c)
            (config_activations c) (config_next_frame c))
    | step_set c t f fs owed s rest :
        config_threads c !! t = Some (Thread (f :: fs) owed) →
        s ∈ owed →
        rank_lt rest (frame_rank f) →
        step c t (SetSignal s)
          (Config
            (<[t := Thread (with_rank f rest :: fs) (filter (λ o, o ≠ s) owed)]>
               (config_threads c))
            (config_levels c) (s :: config_set c)
            (config_activations c) (config_next_frame c))
    | step_return c t f fs owed :
        config_threads c !! t = Some (Thread (f :: fs) owed) →
        (fs = [] → owed = []) →
        step c t Return (replace c t (Thread fs owed)).

  (** One thread with one frame, owing nothing. *)
  Definition initial (ceiling rank : Rank) : config :=
    Config [Thread [Frame 0 [] 0 rank] []] [] [] [Activation [] ceiling] 1.

  (** A run that never ends: at each time, the thread [fst (label j)] takes
      a step of kind [snd (label j)]. *)
  Definition run (configs : nat → config) (labels : nat → nat * kind) : Prop :=
    ∀ j, step (configs j) (labels j).1 (labels j).2 (configs (S j)).

  Definition alive (c : config) (t : nat) : Prop :=
    ∃ f fs owed, config_threads c !! t = Some (Thread (f :: fs) owed).

  (** Weak fairness: a thread that has not ended takes a step later. A thread
      of this system can always step but at its last return while it owes, so
      a run where a thread stops there is not fair. *)
  Definition fair (configs : nat → config) (labels : nat → nat * kind) : Prop :=
    ∀ j t, alive (configs j) t → ∃ j', j ≤ j' ∧ (labels j').1 = t.

  (** Once a signal is set, waits on it stop. It is stated under a double
      negation, which is what the proof of [termination.v] uses: a run need
      only make it impossible that the waits go on. *)
  Definition visible (configs : nat → config) (labels : nat → nat * kind) : Prop :=
    ∀ s j, s ∈ config_set (configs j) →
      ¬¬ ∃ n, ∀ j', n ≤ j' → (labels j').2 ≠ Wait s.
End system.

Arguments Frame {Rank}.
Arguments Thread {Rank}.
Arguments Activation {Rank}.
Arguments Config {Level Rank}.

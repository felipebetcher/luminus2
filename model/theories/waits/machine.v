(** The machine of the rule of waits: the machine of [gpfsl/lang/lang.v],
    with the ghost state of [system.v] beside its state, and the steps of the
    ghost forms [Ghost] and [Runs] that it has not.

    - A thread is [Runs t e]: it runs [e] as thread [t] of the ghost state.
      Every ghost operation in [e] acts on thread [t].
    - A step of the machine of [lang.v] is a step here, with the ghost state
      unchanged, but a fork: a thread is made by a ghost spawn, which gives it
      its number.
    - A ghost operation is one step: the step of [system.v] it names, with
      the step of the machine that goes with it. A call and a turn take the
      step of their closure in the same step, a spawn makes the thread, and a
      set takes the step of its store.
    - [Runs t v] gives [v] once thread [t] has no frame left.

    Levels and ranks are lists of naturals, the shorter first and then in
    lexicographic order ([shortlex]): well founded, with no largest. The
    operands of a ghost operation are literals: the program computes them,
    and [counts] says how many there are of each kind.

    The state keeps the label of the last ghost step, [None] after any other
    step. A run of this machine then reads as a run of [system.v]. *)

From stdpp Require Import base list decidable sets.
From iris.program_logic Require Import language ectx_language ectxi_language.
From luminus.gpfsl.lang Require Import lang.
From luminus.waits Require Import system.
From stdpp Require Import options.
Local Open Scope nat_scope.

(** * Levels and ranks *)

Fixpoint lex_lt (a b : list nat) : Prop :=
  match a, b with
  | x :: a', y :: b' => (x < y)%nat ∨ (x = y ∧ lex_lt a' b')
  | _, _ => False
  end.

Definition shortlex (a b : list nat) : Prop :=
  (length a < length b)%nat ∨ (length a = length b ∧ lex_lt a b).

Definition lex_lt_at (n : nat) (a b : list nat) : Prop :=
  length a = n ∧ length b = n ∧ lex_lt a b.

Lemma lex_lt_wf n : well_founded (lex_lt_at n).
Proof.
  induction n as [|m IH]; intros a.
  - constructor. intros b (_ & Ha & Hlt). destruct a; [|done]. by destruct b.
  - destruct a as [|x a']; [constructor; by intros b (_ & ? & _)|].
    revert a'. induction x as [x IHx] using lt_wf_ind. intros a'.
    induction (IH a') as [a' _ IHa].
    constructor. intros [|y b'] (Hb & Ha & Hlt); [done|]. simpl in Hb, Ha, Hlt.
    injection Hb as Hb. injection Ha as Ha.
    destruct Hlt as [Hlt|[-> Hlt]].
    + by apply IHx.
    + apply IHa. by split_and!.
Qed.

Lemma shortlex_wf : well_founded shortlex.
Proof.
  intros a. remember (length a) as n eqn:Hn. revert a Hn.
  induction n as [n IHn] using lt_wf_ind. intros a Hn.
  induction (lex_lt_wf n a) as [a _ IHa].
  constructor. intros b [Hlt|[Heq Hlt]].
  - apply (IHn (length b)); [lia|done].
  - apply IHa; [split_and!; lia || done|lia].
Qed.

Lemma lex_lt_trans a b d : length a = length b → lex_lt a b → lex_lt b d → lex_lt a d.
Proof.
  revert b d. induction a as [|x a IH]; intros [|y b] [|z d] Hlen; simpl; try done.
  injection Hlen as Hlen. intros [Hxy|[-> Hab]] [Hyz|[-> Hbd]].
  - left. lia.
  - left. lia.
  - left. lia.
  - right. split; [done|]. by apply (IH b).
Qed.

Lemma shortlex_trans a b d : shortlex a b → shortlex b d → shortlex a d.
Proof.
  unfold shortlex. intros [Hab|[Hab Hlab]] [Hbd|[Hbd Hlbd]].
  - left. lia.
  - left. lia.
  - left. lia.
  - right. split; [lia|]. by apply (lex_lt_trans _ b).
Qed.

Notation wconfig := (config (Level := list nat) (Rank := list nat)).
Notation wframe := (frame (Rank := list nat)).
Notation wthread := (thread (Rank := list nat)).
(** A step of [system.v] whose turns that wait stay below the ceiling. *)
Notation wstep := (step shortlex shortlex shortlex).

(** * The ghost steps, as [system.v] states them *)

Section after.
  Context (c : wconfig) (t : nat) (f : wframe) (fs : list wframe) (owed : list nat).

  Definition after_call (signals rest r : list nat) : wconfig :=
    Config
      (<[t := Thread (child c f (length (config_activations c)) r :: with_rank f rest :: fs) owed]>
         (config_threads c))
      (config_levels c) (config_set c)
      (config_activations c ++ [Activation signals (frame_rank f)])
      (S (config_next_frame c)).

  Definition after_turn (rest r : list nat) : wconfig :=
    taken (replace c t (Thread (child c f (frame_activation f) r :: with_rank f rest :: fs) owed)).

  Definition after_spawn (given rest r : list nat) : wconfig :=
    Config
      (<[t := Thread (with_rank f rest :: fs) (filter (λ o, o ∉ given) owed)]> (config_threads c)
       ++ [Thread [child c f (length (config_activations c)) r] given])
      (config_levels c) (config_set c)
      (config_activations c ++ [Activation [] (frame_rank f)])
      (S (config_next_frame c)).

  Definition after_make (l rest : list nat) : wconfig :=
    Config
      (<[t := Thread (with_rank f rest :: fs) (length (config_levels c) :: owed)]>
         (config_threads c))
      (config_levels c ++ [l]) (config_set c)
      (config_activations c) (config_next_frame c).

  Definition after_set (s : nat) (rest : list nat) : wconfig :=
    Config
      (<[t := Thread (with_rank f rest :: fs) (filter (λ o, o ≠ s) owed)]> (config_threads c))
      (config_levels c) (s :: config_set c)
      (config_activations c) (config_next_frame c).

  Definition after_return : wconfig := replace c t (Thread fs owed).
End after.

(** * Programs of this machine

    A program of this machine applies a closure only by a ghost call or a
    ghost turn: an [App] applies a function written where it is, as [let]
    does. It makes threads only by a ghost spawn, and has no [Runs]. A
    closure is not looked into until a call runs it, which checks its body.
    Then each step but a ghost one makes [weight] go down
    ([bridge.v]). *)
Fixpoint program (e : expr) : bool :=
  match e with
  | Var _ | Lit _ | Rec _ _ _ | NdInt | FenceAcq | FenceRel | FenceSC | NewProph => true
  | App h el =>
      match h with Rec _ _ body => program body | _ => false end && forallb program el
  | UnOp _ e | Read _ e | Alloc _ e => program e
  | Fork _ | Runs _ _ => false
  | BinOp _ e1 e2 | Write _ e1 e2 | Free e1 e2 | RmwAt _ _ e1 e2 _ _ =>
      program e1 && program e2
  | Case e el => program e && forallb program el
  | CAS e0 e1 e2 _ _ _ | Wide _ _ e0 e1 e2 | Resolve e0 e1 e2 =>
      program e0 && program e1 && program e2
  | Ghost _ _ el => forallb program el
  end.

(** The steps a program can still take before a ghost step, at most: each
    node counts one, a value none, and the function an [App] writes counts
    its body. *)
Fixpoint weight (e : expr) : nat :=
  match e with
  | Var _ | Lit _ | Rec _ _ _ => 0
  | App h el =>
      S (match h with Rec _ _ body => weight body | _ => weight h end +
         sum_list (weight <$> el))
  | NdInt | FenceAcq | FenceRel | FenceSC | NewProph => 1
  | UnOp _ e | Read _ e | Alloc _ e | Fork e | Runs _ e => S (weight e)
  | BinOp _ e1 e2 | Write _ e1 e2 | Free e1 e2 | RmwAt _ _ e1 e2 _ _ =>
      S (weight e1 + weight e2)
  | Case e el => S (weight e + sum_list (weight <$> el))
  | CAS e0 e1 e2 _ _ _ | Wide _ _ e0 e1 e2 | Resolve e0 e1 e2 =>
      S (weight e0 + weight e1 + weight e2)
  | Ghost _ _ el => S (sum_list (weight <$> el))
  end.

(** * Operands *)

Definition literal (n : nat) : expr := Lit (LitInt (Z.of_nat n)).
Definition literals (ns : list nat) : list expr := literal <$> ns.

(** [Runs t] around [e], in the context [K]. *)
Definition in_thread (t : nat) (K : list ectx_item) (e : expr) : expr := Runs t (fill K e).

(** * The machine *)

Definition wstate : Type := pstate * wconfig * option (nat * kind).

Section machine.
  Implicit Types (ρ : pstate) (c : wconfig).

  Inductive machine_step :
    nopro_lang.expr → wstate → list observation → nopro_lang.expr → wstate →
      list nopro_lang.expr → Prop :=
    (** A step of the machine of [lang.v] that makes no thread. *)
    | real_step e ρ c lab κ e' ρ' :
        @language.prim_step nopro_lang e ρ κ e' ρ' [] →
        machine_step e (ρ, c, lab) κ e' (ρ', c, None) []
    (** A thread with no frame left ends. *)
    | end_step t v 𝓥 ρ c lab owed :
        config_threads c !! t = Some (Thread [] owed) →
        machine_step (mkExpr (Runs t (of_val v)) 𝓥) (ρ, c, lab) []
          (mkExpr (of_val v) 𝓥) (ρ, c, None) []
    | call_step t K 𝓥 ρ c lab f fs owed fb xl body args body' signals rest r :
        config_threads c !! t = Some (Thread (f :: fs) owed) →
        Closed (fb :b: xl +b+ []) body → program body →
        Forall (λ a, is_Some (to_val a)) args →
        subst_l (fb :: xl) (Rec fb xl body :: args) body = Some body' →
        shortlex rest (frame_rank f) → shortlex r (frame_rank f) →
        Forall (λ s, s < length (config_levels c)) signals →
        machine_step
          (mkExpr (in_thread t K (Ghost GhostCall
             [length args; length rest; length r; length signals]
             (Rec fb xl body :: args ++ literals rest ++ literals r ++ literals signals))) 𝓥)
          (ρ, c, lab) [] (mkExpr (in_thread t K body') 𝓥)
          (ρ, after_call c t f fs owed signals rest r, Some (t, Call)) []
    | self_call_step t K 𝓥 ρ c lab f fs owed fb xl body args body' rest r :
        config_threads c !! t = Some (Thread (f :: fs) owed) →
        Closed (fb :b: xl +b+ []) body → program body →
        Forall (λ a, is_Some (to_val a)) args →
        subst_l (fb :: xl) (Rec fb xl body :: args) body = Some body' →
        shortlex rest (frame_rank f) → shortlex r (frame_rank f) →
        machine_step
          (mkExpr (in_thread t K (Ghost GhostSelfCall [length args; length rest; length r]
             (Rec fb xl body :: args ++ literals rest ++ literals r))) 𝓥)
          (ρ, c, lab) [] (mkExpr (in_thread t K body') 𝓥)
          (ρ, after_turn c t f fs owed rest r, Some (t, SelfCall)) []
    | wait_step t K 𝓥 ρ c lab f fs owed fb xl body args body' s ceiling rest r :
        config_threads c !! t = Some (Thread (f :: fs) owed) →
        Closed (fb :b: xl +b+ []) body → program body →
        Forall (λ a, is_Some (to_val a)) args →
        subst_l (fb :: xl) (Rec fb xl body :: args) body = Some body' →
        ceiling_of c f = Some ceiling →
        s ∈ signals_of c f →
        below shortlex c s owed →
        shortlex rest (frame_rank f) → shortlex r ceiling →
        machine_step
          (mkExpr (in_thread t K (Ghost GhostWait [length args; length rest; length r]
             (Rec fb xl body :: args ++ literals rest ++ literals r ++ [literal s]))) 𝓥)
          (ρ, c, lab) [] (mkExpr (in_thread t K body') 𝓥)
          (ρ, after_turn c t f fs owed rest r, Some (t, Wait s)) []
    | return_step t K 𝓥 ρ c lab f fs owed v :
        config_threads c !! t = Some (Thread (f :: fs) owed) →
        (fs = [] → owed = []) →
        machine_step
          (mkExpr (in_thread t K (Ghost GhostReturn [] [of_val v])) 𝓥)
          (ρ, c, lab) [] (mkExpr (in_thread t K (of_val v)) 𝓥)
          (ρ, after_return c t fs owed, Some (t, Return)) []
    | spawn_step t K 𝓥 ρ c lab f fs owed body given rest r :
        config_threads c !! t = Some (Thread (f :: fs) owed) →
        Closed [] body → program body →
        given ⊆ owed →
        shortlex rest (frame_rank f) → shortlex r (frame_rank f) →
        machine_step
          (mkExpr (in_thread t K (Ghost GhostSpawn [length rest; length r; length given]
             (Rec BAnon [] body :: literals rest ++ literals r ++ literals given))) 𝓥)
          (ρ, c, lab) [] (mkExpr (in_thread t K (Lit LitPoison)) 𝓥)
          (ρ, after_spawn c t f fs owed given rest r, Some (t, Spawn))
          [mkExpr (Runs (length (config_threads c)) body) (nopro_lang.forkView 𝓥)]
    | make_step t K 𝓥 ρ c lab f fs owed l rest :
        config_threads c !! t = Some (Thread (f :: fs) owed) →
        shortlex rest (frame_rank f) →
        machine_step
          (mkExpr (in_thread t K (Ghost GhostMake [length rest; length l]
             (literals rest ++ literals l))) 𝓥)
          (ρ, c, lab) []
          (mkExpr (in_thread t K (literal (length (config_levels c)))) 𝓥)
          (ρ, after_make c t f fs owed l rest, Some (t, Make)) []
    | set_step t K 𝓥 𝓥' σ σ' ps xs c lab f fs owed e1 v s rest :
        config_threads c !! t = Some (Thread (f :: fs) owed) →
        s ∈ owed →
        shortlex rest (frame_rank f) →
        nopro_lang.base_step (mkExpr e1 𝓥) σ [] (mkExpr (of_val v) 𝓥') σ' [] →
        machine_step
          (mkExpr (in_thread t K (Ghost GhostSet [length rest]
             (e1 :: literal s :: literals rest))) 𝓥)
          (mkPState σ ps xs, c, lab) []
          (mkExpr (in_thread t K (of_val v)) 𝓥')
          (mkPState σ' ps xs, after_set c t f fs owed s rest, Some (t, SetSignal s)) [].

  Lemma in_thread_not_val t K e : base.to_val (in_thread t K e) = None.
  Proof. done. Qed.

  Lemma machine_val_stuck e σ κ e' σ' efs :
    machine_step e σ κ e' σ' efs → nopro_lang.to_val e = None.
  Proof.
    destruct 1; try done.
    by eapply (@language.val_stuck nopro_lang).
  Qed.

  Lemma machine_mixin :
    LanguageMixin (expr := nopro_lang.expr) (val := nopro_lang.val) (state := wstate)
      (observation := observation) nopro_lang.of_val nopro_lang.to_val machine_step.
  Proof.
    split.
    - apply nopro_lang.to_of_val.
    - apply nopro_lang.of_to_val.
    - apply machine_val_stuck.
  Qed.
End machine.

Canonical Structure waits_lang : language := Language machine_mixin.

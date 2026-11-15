(** The machine of the rule of waits: the machine of [gpfsl/lang/lang.v],
    with the ghost state of [system.v] beside its state, and the steps of the
    ghost operations [Ghost] that it has not.

    - A thread is an expression of [lang.v] and the number of its thread in
      the ghost state. Every ghost operation it runs acts on that thread.
    - A step of the machine of [lang.v] is a step here, with the ghost state
      unchanged, but a fork: a thread is made by a ghost spawn, which gives it
      its number.
    - A ghost operation is one step: the step of [system.v] it names, with
      the step of the machine that goes with it. A call and a turn take the
      step of their closure in the same step, a spawn makes the thread, and a
      set takes the step of its store.
    - An observation is a load: where it reads the value that says a signal
      is unset while the signal is unset in the ghost state, the thread gets
      one wait on it. A turn that waits spends one. So once a signal is set,
      its thread can wait on it only as often as it observed it before.

    - A signal is named by the location of its flag, a cell the program
      allocated: a make gives the signal its location and returns it, and
      every other operation names the signal by it. So every value the
      program holds is one the program without its ghost operations holds
      too.

    Levels and ranks are lists of naturals, the shorter first and then in
    lexicographic order ([shortlex]): well founded, with no largest. The
    operands of a ghost operation are literals: the program computes them,
    and [counts] says how many there are of each kind.

    The state keeps the label of the last ghost step, [None] after any other
    step. A run of this machine then reads as a run of [system.v]
    ([bridge.v]). *)

From stdpp Require Import base list decidable sets gmap.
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
    does. It makes threads only by a ghost spawn. A closure is not looked
    into until a call runs it, which checks its body.
    Then each step but a ghost one makes [weight] go down
    ([bridge.v]). *)
Fixpoint program_in (ghost : bool) (e : expr) : bool :=
  match e with
  | Var _ | Lit _ | Rec _ _ _ | NdInt | FenceAcq | FenceRel | FenceSC | NewProph => true
  | App h el =>
      match h with Rec _ _ body => program_in ghost body | _ => false end && forallb (program_in ghost) el
  | UnOp _ e | Read _ e | Alloc _ e => program_in ghost e
  | Fork _ => false
  | BinOp _ e1 e2 | Write _ e1 e2 | Free e1 e2 | RmwAt _ _ e1 e2 _ _ =>
      program_in ghost e1 && program_in ghost e2
  | Case e el => program_in ghost e && forallb (program_in ghost) el
  | CAS e0 e1 e2 _ _ _ | Wide _ _ e0 e1 e2 | Resolve e0 e1 e2 =>
      program_in ghost e0 && program_in ghost e1 && program_in ghost e2
  | Ghost _ _ el => ghost && forallb (program_in ghost) el
  end.

(** A program of this machine, and plain code: a program with no ghost
    operation outside a closure, which runs as it would on [lang.v]. *)
Notation program := (program_in true).
Notation plain := (program_in false).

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
  | UnOp _ e | Read _ e | Alloc _ e | Fork e => S (weight e)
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

(** A signal is named by the location of its flag. *)
Definition flag (l : loc) : expr := Lit (LitLoc l).
Definition flags (ls : list loc) : list expr := flag <$> ls.

(** * The machine *)

Record wexpr := WExpr { wexpr_thread : nat; wexpr_expr : nopro_lang.expr }.
Record wval := WVal { wval_thread : nat; wval_val : nopro_lang.val }.

Record wstate := WState {
  wstate_memory : pstate;
  wstate_ghost : wconfig;
  (** The signal each flag names. *)
  wstate_flags : gmap loc nat;
  (** One element [(t, s)] for each wait on [s] that thread [t] may take. *)
  wstate_observed : list (nat * nat);
  wstate_label : option (nat * kind);
}.

Definition wof_val (v : wval) : wexpr := WExpr (wval_thread v) (nopro_lang.of_val (wval_val v)).
Definition wto_val (e : wexpr) : option wval :=
  WVal (wexpr_thread e) <$> nopro_lang.to_val (wexpr_expr e).
Definition wfill_item (Ki : ectx_item) (e : wexpr) : wexpr :=
  WExpr (wexpr_thread e) (nopro_lang.fill_item Ki (wexpr_expr e)).

(** The observations after thread [t] reads a flag: where the flag names an
    unset signal and the read gave the value that says so, one more. *)
Definition observe (c : wconfig) (t : nat) (named : option nat) (unset_read : bool)
    (obs : list (nat * nat)) : list (nat * nat) :=
  match named with
  | Some s => if unset_read && bool_decide (s ∉ config_set c) then (t, s) :: obs else obs
  | None => obs
  end.

Section machine.
  Implicit Types (ρ : pstate) (c : wconfig).

  Inductive base_step :
    wexpr → wstate → list observation → wexpr → wstate → list wexpr → Prop :=
    (** A step of the machine of [lang.v] that makes no thread. *)
    | real_step t e ρ c fl obs lab κ e' ρ' :
        nopro_lang.proph_step e ρ κ e' ρ' [] →
        base_step (WExpr t e) (WState ρ c fl obs lab) κ (WExpr t e') (WState ρ' c fl obs None) []
    | call_step t 𝓥 ρ c fl obs lab f fs owed fb xl body args body' ls signals rest r :
        config_threads c !! t = Some (Thread (f :: fs) owed) →
        Closed (fb :b: xl +b+ []) body → program body →
        Forall (λ a, is_Some (to_val a)) args →
        subst_l (fb :: xl) (Rec fb xl body :: args) body = Some body' →
        shortlex rest (frame_rank f) → shortlex r (frame_rank f) →
        Forall2 (λ l s, fl !! l = Some s) ls signals →
        Forall (λ s, s < length (config_levels c)) signals →
        base_step
          (WExpr t (mkExpr (Ghost GhostCall [length args; length rest; length r; length ls]
             (Rec fb xl body :: args ++ literals rest ++ literals r ++ flags ls)) 𝓥))
          (WState ρ c fl obs lab) [] (WExpr t (mkExpr body' 𝓥))
          (WState ρ (after_call c t f fs owed signals rest r) fl obs (Some (t, Call))) []
    | self_call_step t 𝓥 ρ c fl obs lab f fs owed fb xl body args body' rest r :
        config_threads c !! t = Some (Thread (f :: fs) owed) →
        Closed (fb :b: xl +b+ []) body → program body →
        Forall (λ a, is_Some (to_val a)) args →
        subst_l (fb :: xl) (Rec fb xl body :: args) body = Some body' →
        shortlex rest (frame_rank f) → shortlex r (frame_rank f) →
        base_step
          (WExpr t (mkExpr (Ghost GhostSelfCall [length args; length rest; length r]
             (Rec fb xl body :: args ++ literals rest ++ literals r)) 𝓥))
          (WState ρ c fl obs lab) [] (WExpr t (mkExpr body' 𝓥))
          (WState ρ (after_turn c t f fs owed rest r) fl obs (Some (t, SelfCall))) []
    (** A turn that waits spends one observation of its signal. *)
    | wait_step t 𝓥 ρ c fl obs1 obs2 lab f fs owed fb xl body args body' l s ceiling rest r :
        config_threads c !! t = Some (Thread (f :: fs) owed) →
        Closed (fb :b: xl +b+ []) body → program body →
        Forall (λ a, is_Some (to_val a)) args →
        subst_l (fb :: xl) (Rec fb xl body :: args) body = Some body' →
        ceiling_of c f = Some ceiling →
        fl !! l = Some s →
        s ∈ signals_of c f →
        below shortlex c s owed →
        shortlex rest (frame_rank f) → shortlex r ceiling →
        base_step
          (WExpr t (mkExpr (Ghost GhostWait [length args; length rest; length r]
             (Rec fb xl body :: args ++ literals rest ++ literals r ++ [flag l])) 𝓥))
          (WState ρ c fl (obs1 ++ (t, s) :: obs2) lab) [] (WExpr t (mkExpr body' 𝓥))
          (WState ρ (after_turn c t f fs owed rest r) fl (obs1 ++ obs2) (Some (t, Wait s))) []
    | return_step t 𝓥 ρ c fl obs lab f fs owed v :
        config_threads c !! t = Some (Thread (f :: fs) owed) →
        (fs = [] → owed = []) →
        base_step (WExpr t (mkExpr (Ghost GhostReturn [] [of_val v]) 𝓥))
          (WState ρ c fl obs lab) [] (WExpr t (mkExpr (of_val v) 𝓥))
          (WState ρ (after_return c t fs owed) fl obs (Some (t, Return))) []
    | spawn_step t 𝓥 ρ c fl obs lab f fs owed body given rest r :
        config_threads c !! t = Some (Thread (f :: fs) owed) →
        Closed [] body → program body →
        given ⊆ owed →
        shortlex rest (frame_rank f) → shortlex r (frame_rank f) →
        base_step
          (WExpr t (mkExpr (Ghost GhostSpawn [length rest; length r; length given]
             (Rec BAnon [] body :: literals rest ++ literals r ++ literals given)) 𝓥))
          (WState ρ c fl obs lab) [] (WExpr t (mkExpr (Lit LitPoison) 𝓥))
          (WState ρ (after_spawn c t f fs owed given rest r) fl obs (Some (t, Spawn)))
          [WExpr (length (config_threads c)) (mkExpr body (nopro_lang.forkView 𝓥))]
    (** A make names the signal by a location the program holds, which it
        returns. *)
    | make_step t 𝓥 ρ c fl obs lab f fs owed lc lv rest :
        config_threads c !! t = Some (Thread (f :: fs) owed) →
        shortlex rest (frame_rank f) →
        base_step
          (WExpr t (mkExpr (Ghost GhostMake [length rest; length lv]
             (flag lc :: literals rest ++ literals lv)) 𝓥))
          (WState ρ c fl obs lab) []
          (WExpr t (mkExpr (flag lc) 𝓥))
          (WState ρ (after_make c t f fs owed lv rest)
             (<[lc := length (config_levels c)]> fl) obs (Some (t, Make))) []
    | set_step t 𝓥 𝓥' σ σ' ps xs c fl obs lab f fs owed e1 v l s rest :
        config_threads c !! t = Some (Thread (f :: fs) owed) →
        fl !! l = Some s → s ∈ owed →
        shortlex rest (frame_rank f) →
        nopro_lang.base_step (mkExpr e1 𝓥) σ [] (mkExpr (of_val v) 𝓥') σ' [] →
        base_step
          (WExpr t (mkExpr (Ghost GhostSet [length rest] (e1 :: flag l :: literals rest)) 𝓥))
          (WState (mkPState σ ps xs) c fl obs lab) []
          (WExpr t (mkExpr (of_val v) 𝓥'))
          (WState (mkPState σ' ps xs) (after_set c t f fs owed s rest) fl obs
             (Some (t, SetSignal s))) []
    (** A load that observes [s]: where it reads [u] while [s] is unset, the
        thread may wait on [s] once. It never blocks: a read of [u] after [s]
        is set gives no wait. *)
    | observe_step t 𝓥 𝓥' σ σ' ps xs c fl obs lab e1 v l u :
        nopro_lang.base_step (mkExpr e1 𝓥) σ [] (mkExpr (of_val v) 𝓥') σ' [] →
        base_step
          (WExpr t (mkExpr (Ghost GhostObserve [] [e1; flag l; Lit u]) 𝓥))
          (WState (mkPState σ ps xs) c fl obs lab) []
          (WExpr t (mkExpr (of_val v) 𝓥'))
          (WState (mkPState σ' ps xs) c fl (observe c t (fl !! l) (bool_decide (v = LitV u)) obs) None) [].

  Lemma wto_of_val v : wto_val (wof_val v) = Some v.
  Proof. destruct v as [t v]. rewrite /wto_val /wof_val /=. by rewrite nopro_lang.to_of_val. Qed.

  Lemma wof_to_val e v : wto_val e = Some v → wof_val v = e.
  Proof.
    destruct e as [t e]. rewrite /wto_val /=.
    destruct (nopro_lang.to_val e) as [v'|] eqn:He; [|done]. intros [= <-].
    rewrite /wof_val /=. by rewrite (nopro_lang.of_to_val _ _ He).
  Qed.

  Lemma ghost_not_val t g cs el 𝓥 : wto_val (WExpr t (mkExpr (Ghost g cs el) 𝓥)) = None.
  Proof. done. Qed.

  Lemma base_val_stuck e σ κ e' σ' efs : base_step e σ κ e' σ' efs → wto_val e = None.
  Proof.
    destruct 1; try done. rewrite /wto_val /=.
    by erewrite nopro_lang.proph_val_stuck.
  Qed.

  Lemma wfill_item_val Ki e : is_Some (wto_val (wfill_item Ki e)) → is_Some (wto_val e).
  Proof.
    destruct e as [t e]. rewrite /wto_val /wfill_item /=. intros ?%fmap_is_Some.
    apply fmap_is_Some. by eapply nopro_lang.fill_item_val.
  Qed.

  Global Instance wfill_item_inj Ki : Inj (=) (=) (wfill_item Ki).
  Proof.
    intros [t1 e1] [t2 e2] Heq.
    pose proof (f_equal wexpr_thread Heq) as Ht. pose proof (f_equal wexpr_expr Heq) as He.
    simpl in Ht, He. subst t2. f_equal. by apply (inj (nopro_lang.fill_item Ki)).
  Qed.

  Lemma wfill_item_no_val_inj Ki1 Ki2 e1 e2 :
    wto_val e1 = None → wto_val e2 = None → wfill_item Ki1 e1 = wfill_item Ki2 e2 → Ki1 = Ki2.
  Proof.
    destruct e1 as [t1 e1], e2 as [t2 e2]. rewrite /wto_val /wfill_item /=.
    intros H1%fmap_None H2%fmap_None Heq.
    apply (nopro_lang.fill_item_no_val_inj Ki1 Ki2 e1 e2); [done|done|].
    apply (f_equal wexpr_expr) in Heq. simpl in Heq. exact Heq.
  Qed.

  Lemma base_ctx_step_val Ki e σ κ e2 σ2 efs :
    base_step (wfill_item Ki e) σ κ e2 σ2 efs → is_Some (wto_val e).
  Proof.
    destruct e as [t [e 𝓥]]. rewrite /wfill_item /wto_val /=. intros Hstep. apply fmap_is_Some.
    destruct Ki; inversion Hstep; subst;
      by eapply (nopro_lang.proph_base_ctx_step_val _ (mkExpr e 𝓥)).
  Qed.

  Lemma waits_ectxi_mixin :
    EctxiLanguageMixin wof_val wto_val wfill_item base_step.
  Proof.
    split; eauto using wto_of_val, wof_to_val, base_val_stuck, wfill_item_val,
      wfill_item_no_val_inj, base_ctx_step_val with typeclass_instances.
  Qed.
End machine.

Canonical Structure waits_ectxi_lang := EctxiLanguage waits_ectxi_mixin.
Canonical Structure waits_ectx_lang := EctxLanguageOfEctxi waits_ectxi_lang.
Canonical Structure waits_lang := LanguageOfEctx waits_ectx_lang.

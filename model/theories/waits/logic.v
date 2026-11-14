(** The logic of the machine of the rule of waits.

    The state of [machine.v] is the state of the memory and the ghost state of
    [system.v]. Its interpretation is that of the memory in gpfsl, and ghost
    maps that hold the ghost state:

    - [t ↪[threads] th]: the frames of thread [t] and the signals it owes;
    - [s ↪□[levels] l]: signal [s] was made at level [l];
    - [s ↪[status] false], [s ↪□[status] true]: [s] is unset, set;
    - [a ↪□[activations] A]: the activation [a] names [A];
    - an observation [(t, s)]: thread [t] may wait on [s] once.

    A thread that ends gives back its thread with no frame ([fork_post]),
    which [machine_ended] of [bridge.v] reads.

    Plain code, a program with no ghost operation, runs here as on the machine
    of [lang.v]: a proof of it in gpfsl is a proof of it here
    ([wp_plain]). *)

From iris.algebra Require Import auth gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre lifting ectx_lifting.
From luminus.gpfsl.base_logic Require Import history.
From luminus.waits Require Import system runs machine bridge.
From iris.prelude Require Import options.
Local Open Scope nat_scope.

Class waitsG (Σ : gFunctors) := WaitsG {
  waits_noprolG :: noprolG Σ;
  waits_threads_inG :: ghost_mapG Σ nat wthread;
  waits_levels_inG :: ghost_mapG Σ nat (list nat);
  waits_status_inG :: ghost_mapG Σ nat bool;
  waits_activations_inG :: ghost_mapG Σ nat (activation (Rank := list nat));
  waits_observed_inG :: inG Σ (authR (gmultisetUR (nat * nat)));
  waits_threads_name : gname;
  waits_levels_name : gname;
  waits_status_name : gname;
  waits_activations_name : gname;
  waits_observed_name : gname;
}.

Section logic.
  Context `{!waitsG Σ}.

  (** Whether each signal made is set. *)
  Definition status_map (c : wconfig) : gmap nat bool :=
    map_seq 0 ((λ s, bool_decide (s ∈ config_set c)) <$> seq 0 (length (config_levels c))).

  Definition waits_interp (c : wconfig) (obs : list (nat * nat)) : iProp Σ :=
    ghost_map_auth waits_threads_name (DfracOwn 1) (map_seq 0 (config_threads c)) ∗
    ghost_map_auth waits_levels_name (DfracOwn 1) (map_seq 0 (config_levels c)) ∗
    ghost_map_auth waits_status_name (DfracOwn 1) (status_map c) ∗
    ghost_map_auth waits_activations_name (DfracOwn 1) (map_seq 0 (config_activations c)) ∗
    own waits_observed_name (● (list_to_set_disj obs)).

  Definition thread_is (t : nat) (th : wthread) : iProp Σ :=
    t ↪[waits_threads_name] th.
  Definition level_is (s : nat) (l : list nat) : iProp Σ :=
    s ↪[waits_levels_name]□ l.
  Definition unset (s : nat) : iProp Σ := s ↪[waits_status_name] false.
  Definition is_set (s : nat) : iProp Σ := s ↪[waits_status_name]□ true.
  Definition activation_is (a : nat) (A : activation (Rank := list nat)) : iProp Σ :=
    a ↪[waits_activations_name]□ A.
  Definition observation (t s : nat) : iProp Σ :=
    own waits_observed_name (◯ {[+ (t, s) +]}).



  Lemma waits_state_interp_mono (σ : wstate) ns κs nt :
    state_interp (Λ := nopro_lang) (wstate_memory σ) ns κs nt ∗
      waits_interp (wstate_ghost σ) (wstate_observed σ) ⊢
    |={∅}=> state_interp (Λ := nopro_lang) (wstate_memory σ) (S ns) κs nt ∗
      waits_interp (wstate_ghost σ) (wstate_observed σ).
  Proof. iIntros "[H $]". by iApply (state_interp_mono (Λ := nopro_lang)). Qed.

  Definition waits_irisGS : irisGS waits_lang Σ :=
    IrisG (iris_invGS (irisGS_gen := noprolG_irisG))
      (λ σ ns κs nt, state_interp (Λ := nopro_lang) (wstate_memory σ) ns κs nt ∗
         waits_interp (wstate_ghost σ) (wstate_observed σ))%I
      (* A thread ends with no frame. *)
      (λ w, ∃ owed, thread_is (wval_thread w) (Thread [] owed))%I
      (λ n, n) waits_state_interp_mono.
  Global Existing Instance waits_irisGS.

  (** * Plain code *)

  Lemma plain_not_ghost K g cs el : plain (fill K (Ghost g cs el)) → False.
  Proof. intros Hp. by destruct (fill_program false K _ Hp eq_refl) as [? _]. Qed.

  Lemma plain_redex K x : plain (fill K x) → is_rec x = false → plain x.
  Proof. intros Hp Hr. by destruct (fill_program false K _ Hp Hr). Qed.

  Lemma proph_step_not_rec x 𝓥 ρ κ e' ρ' efs :
    nopro_lang.proph_step (mkExpr x 𝓥) ρ κ e' ρ' efs → is_rec x = false.
  Proof.
    destruct x; try done. intros Hp. inversion Hp; subst.
    match goal with H : nopro_lang.base_step _ _ _ _ _ _ |- _ => inversion H; subst end;
      match goal with H : base.base_step _ _ _ _ _ _ |- _ => inversion H end.
  Qed.

  (** A step of plain code on this machine is a step on [lang.v]. *)
  Lemma plain_waits_step t x 𝓥 ρ c obs lab κ e' σ' efs :
    plain x →
    @language.prim_step waits_lang (WExpr t (mkExpr x 𝓥)) (WState ρ c obs lab) κ e' σ' efs →
    ∃ x' 𝓥' ρ', e' = WExpr t (mkExpr x' 𝓥') ∧ σ' = WState ρ' c obs None ∧ efs = [] ∧
      @language.prim_step nopro_lang (mkExpr x 𝓥) ρ κ (mkExpr x' 𝓥') ρ' [].
  Proof.
    intros Hx Hstep.
    inversion Hstep as [K [t1 [x1 𝓥1]] [t2 [x2 𝓥2]] Hfill Hfill' Hbase]; subst.
    rewrite waits_fill in Hfill. injection Hfill as -> -> <-. rewrite waits_fill.
    inversion Hbase; subst; try by destruct (plain_not_ghost _ _ _ _ Hx).
    eexists _, _, _. split; [done|]. split; [done|]. split; [done|].
    apply (Ectx_step (Λ := nopro_ectx_lang) K (mkExpr x1 𝓥) (mkExpr x2 𝓥2));
      [by rewrite nopro_ectx_fill|by rewrite nopro_ectx_fill|done].
  Qed.

  (** A step on [lang.v] of plain code makes no thread, and is a step
      here. *)
  Lemma plain_nopro_step t x 𝓥 ρ c obs lab κ e2 ρ' efs :
    plain x →
    @language.prim_step nopro_lang (mkExpr x 𝓥) ρ κ e2 ρ' efs →
    efs = [] ∧
    @language.prim_step waits_lang (WExpr t (mkExpr x 𝓥)) (WState ρ c obs lab) κ
      (WExpr t e2) (WState ρ' c obs None) [].
  Proof.
    intros Hx Hstep.
    inversion Hstep as [K [x1 𝓥1] e2' Hfill -> Hbase]; subst.
    rewrite nopro_ectx_fill in Hfill. injection Hfill as -> <-.
    pose proof (plain_redex K x1 Hx (proph_step_not_rec _ _ _ _ _ _ _ Hbase)) as Hx1.
    assert (efs = []) as ->.
    { inversion Hbase; subst; try done.
      all: match goal with H : nopro_lang.base_step _ _ _ _ _ _ |- _ => inversion H; subst end;
        try done.
      all: match goal with H : base.base_step _ _ _ _ _ _ |- _ => inversion H; subst end.
      all: try (by destruct efs).
      all: by destruct Hx1. }
    split; [done|].
    destruct e2' as [x2 𝓥2].
    apply (Ectx_step (Λ := waits_ectx_lang) K (WExpr t (mkExpr x1 𝓥)) (WExpr t (mkExpr x2 𝓥2)));
      [by rewrite waits_fill|by rewrite waits_fill nopro_ectx_fill|by constructor].
  Qed.

  Lemma plain_step_plain x 𝓥 ρ κ x' 𝓥' ρ' :
    plain x → @language.prim_step nopro_lang (mkExpr x 𝓥) ρ κ (mkExpr x' 𝓥') ρ' [] → plain x'.
  Proof.
    intros Hx Hstep.
    inversion Hstep as [K [x1 𝓥1] [x2 𝓥2] Hfill Hfill' Hbase]; subst.
    rewrite nopro_ectx_fill in Hfill. rewrite nopro_ectx_fill in Hfill'.
    injection Hfill as -> <-. injection Hfill' as -> <-.
    pose proof (proph_step_not_rec _ _ _ _ _ _ _ Hbase) as Hr.
    destruct (fill_program false K x1 Hx Hr) as (Hx1 & Hf & _).
    apply Hf. by destruct (proph_step_program false _ _ _ _ _ _ _ Hbase Hx1).
  Qed.

  (** A proof of plain code on [lang.v] is a proof of it here. *)
  Lemma wp_plain s E t x 𝓥 Φ :
    plain x →
    WP (mkExpr x 𝓥) @ s; E {{ v, Φ (WVal t v) }} ⊢ WP (WExpr t (mkExpr x 𝓥)) @ s; E {{ Φ }}.
  Proof.
    iIntros (Hx) "H". iLöb as "IH" forall (E x 𝓥 Φ Hx).
    rewrite !wp_unfold /wp_pre /=.
    destruct (nopro_lang.to_val (mkExpr x 𝓥)) as [v|] eqn:He.
    - rewrite /wto_val /= He /=. by destruct v.
    - rewrite /wto_val /= He /=.
      iIntros ([ρ c obs lab] ns κ κs nt) "[Hσ Hw]".
      iMod ("H" $! ρ ns κ κs nt with "Hσ") as "[%Hred H]". iModIntro. iSplit.
      { iPureIntro. destruct s; [|done]. destruct Hred as (κ' & e2 & ρ' & efs & Hst).
        destruct (plain_nopro_step t _ _ _ c obs lab _ _ _ _ Hx Hst) as [-> Hst'].
        by eexists _, _, _, _. }
      iIntros (e' σ' efs Hstep) "Hcred".
      destruct (plain_waits_step _ _ _ _ _ _ _ _ _ _ _ Hx Hstep)
        as (x' & 𝓥' & ρ' & -> & -> & -> & Hst).
      iMod ("H" with "[//] Hcred") as "H". iIntros "!> !>". iMod "H". iModIntro.
      iApply (step_fupdN_wand with "H"). iIntros ">($ & H & _)".
      iFrame "Hw". iModIntro. iSplitL; [|done].
      iApply ("IH" with "[] H"). iPureIntro. by eapply plain_step_plain.
  Qed.

  (** * The ghost operations *)

  Lemma proph_step_ghost g cs el 𝓥 ρ κ e' ρ' efs :
    nopro_lang.proph_step (mkExpr (Ghost g cs el) 𝓥) ρ κ e' ρ' efs → False.
  Proof.
    inversion 1; subst.
    match goal with H : nopro_lang.base_step _ _ _ _ _ _ |- _ => inversion H; subst end;
      match goal with H : base.base_step _ _ _ _ _ _ |- _ => inversion H end.
  Qed.

  Lemma thread_lookup c obs t th :
    waits_interp c obs -∗ thread_is t th -∗ ⌜config_threads c !! t = Some th⌝.
  Proof.
    iIntros "(Hth & _) Ht". iDestruct (ghost_map_lookup with "Hth Ht") as %Hlk.
    by rewrite lookup_map_seq_0 in Hlk.
  Qed.

  (** The interpretation after the frames of [t] are replaced. *)
  Lemma thread_update c obs t th th' :
    waits_interp c obs -∗ thread_is t th ==∗
    waits_interp (replace c t th') obs ∗ thread_is t th'.
  Proof.
    iIntros "Hw Ht". iDestruct (thread_lookup with "Hw Ht") as %Hlk.
    iDestruct "Hw" as "(Hth & $ & Hs & $ & $)".
    iMod (ghost_map_update th' with "Hth Ht") as "[Hth $]".
    rewrite /replace /status_map /=. iFrame "Hs".
    rewrite map_seq_insert; [|by eapply lookup_lt_Some]. done.
  Qed.

  Lemma waits_to_val t v 𝓥 :
    @language.to_val waits_lang (WExpr t (mkExpr (of_val v) 𝓥)) = Some (WVal t (mkVal v 𝓥)).
  Proof.
    change (@language.to_val waits_lang) with wto_val.
    rewrite /wto_val /nopro_lang.to_val /=. by rewrite to_of_val.
  Qed.

  (** The interpretation of the memory after a ghost step, which leaves the
      memory as it is. *)
  Lemma step_interp E ρ ns κs nt :
    state_interp (Λ := nopro_lang) ρ ns ([] ++ κs) nt ={E}=∗
    state_interp (Λ := nopro_lang) ρ (S ns) κs nt.
  Proof.
    iIntros "Hσ". iMod (fupd_mask_subseteq ∅) as "Hclose"; [set_solver|].
    iMod (state_interp_mono (Λ := nopro_lang) with "Hσ") as "$". by iMod "Hclose".
  Qed.

  Lemma wp_return s E t 𝓥 f fs owed v Φ :
    (fs = [] → owed = []) →
    thread_is t (Thread (f :: fs) owed) -∗
    ▷ (thread_is t (Thread fs owed) -∗ Φ (WVal t (mkVal v 𝓥))) -∗
    WP (WExpr t (mkExpr (Ghost GhostReturn [] [of_val v]) 𝓥)) @ s; E {{ Φ }}.
  Proof.
    iIntros (Hend) "Ht HΦ".
    iApply wp_lift_atomic_base_step_no_fork; [done|].
    iIntros ([ρ c obs lab] ns κ κs nt) "[Hσ Hw]".
    iDestruct (thread_lookup with "Hw Ht") as %Hlk.
    iModIntro. iSplit.
    { iPureIntro. eexists _, _, _, _. by eapply return_step. }
    iNext. iIntros (e2 σ2 efs Hstep) "_".
    inversion Hstep as [????????? Hp| | | | | | | | ]; subst;
      [by destruct (proph_step_ghost _ _ _ _ _ _ _ _ _ Hp)|].
    match goal with H : config_threads c !! t = Some _ |- _ =>
      rewrite Hlk in H; injection H as <- <- <- end.
    iMod (thread_update _ _ _ _ (Thread fs owed) with "Hw Ht") as "[Hw Ht]".
    iMod (step_interp with "Hσ") as "Hσ". iModIntro. iSplit; [done|]. iFrame "Hσ Hw".
    repeat match goal with H : of_val _ = of_val _ |- _ => apply (inj of_val) in H; subst end.
    rewrite waits_to_val. by iApply "HΦ".
  Qed.
End logic.

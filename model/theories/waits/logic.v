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
    ([wp_plain]).

    Each ghost operation has its rule: [wp_call], [wp_self_call], [wp_wait],
    [wp_return], [wp_spawn], [wp_make], [wp_set] and [wp_observe]. A set and
    an observation each carry one atomic instruction of memory, the write that
    sets the signal and the read that sees it unset, so that what the memory
    holds and the ghost status change in one step. *)

From iris.algebra Require Import auth gmultiset.
From iris.base_logic.lib Require Import ghost_map gen_heap.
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
  waits_flags_inG :: ghost_mapG Σ loc nat;
  waits_threads_name : gname;
  waits_levels_name : gname;
  waits_status_name : gname;
  waits_activations_name : gname;
  waits_observed_name : gname;
  waits_flags_name : gname;
}.

Local Existing Instances histGpreS_hist hist_inG.

(** The namespace of the metadata of a flag: a make spends its token. *)
Definition waitsN : namespace := nroot .@ "waits".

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
    own waits_observed_name (● (list_to_set_disj obs)) ∗
    (** A signal set was made. *)
    ⌜Forall (λ s, s < length (config_levels c)) (config_set c)⌝.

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

  (** The signal each flag names. A flag keeps the signal in its metadata,
      so no location names two signals. *)
  Definition flags_interp (fl : gmap loc nat) : iProp Σ :=
    ghost_map_auth waits_flags_name (DfracOwn 1) fl ∗
    [∗ map] l ↦ s ∈ fl, gen_heap.meta l waitsN s.
  Definition flag_is (l : loc) (s : nat) : iProp Σ := l ↪[waits_flags_name]□ s.



  Lemma waits_state_interp_mono (σ : wstate) ns κs nt :
    state_interp (Λ := nopro_lang) (wstate_memory σ) ns κs nt ∗
      waits_interp (wstate_ghost σ) (wstate_observed σ) ∗ flags_interp (wstate_flags σ) ⊢
    |={∅}=> state_interp (Λ := nopro_lang) (wstate_memory σ) (S ns) κs nt ∗
      waits_interp (wstate_ghost σ) (wstate_observed σ) ∗ flags_interp (wstate_flags σ).
  Proof. iIntros "[H $]". by iApply (state_interp_mono (Λ := nopro_lang)). Qed.

  Definition waits_irisGS : irisGS waits_lang Σ :=
    IrisG (iris_invGS (irisGS_gen := noprolG_irisG))
      (λ σ ns κs nt, state_interp (Λ := nopro_lang) (wstate_memory σ) ns κs nt ∗
         waits_interp (wstate_ghost σ) (wstate_observed σ) ∗ flags_interp (wstate_flags σ))%I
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
  Lemma plain_waits_step t x 𝓥 ρ c fl obs lab κ e' σ' efs :
    plain x →
    @language.prim_step waits_lang (WExpr t (mkExpr x 𝓥)) (WState ρ c fl obs lab) κ e' σ' efs →
    ∃ x' 𝓥' ρ', e' = WExpr t (mkExpr x' 𝓥') ∧ σ' = WState ρ' c fl obs None ∧ efs = [] ∧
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
  Lemma plain_nopro_step t x 𝓥 ρ c fl obs lab κ e2 ρ' efs :
    plain x →
    @language.prim_step nopro_lang (mkExpr x 𝓥) ρ κ e2 ρ' efs →
    efs = [] ∧
    @language.prim_step waits_lang (WExpr t (mkExpr x 𝓥)) (WState ρ c fl obs lab) κ
      (WExpr t e2) (WState ρ' c fl obs None) [].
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
      iIntros ([ρ c fl obs lab] ns κ κs nt) "(Hσ & Hw & Hf)".
      iMod ("H" $! ρ ns κ κs nt with "Hσ") as "[%Hred H]". iModIntro. iSplit.
      { iPureIntro. destruct s; [|done]. destruct Hred as (κ' & e2 & ρ' & efs & Hst).
        destruct (plain_nopro_step t _ _ _ c fl obs lab _ _ _ _ Hx Hst) as [-> Hst'].
        by eexists _, _, _, _. }
      iIntros (e' σ' efs Hstep) "Hcred".
      destruct (plain_waits_step _ _ _ _ _ _ _ _ _ _ _ _ Hx Hstep)
        as (x' & 𝓥' & ρ' & -> & -> & -> & Hst).
      iMod ("H" with "[//] Hcred") as "H". iIntros "!> !>". iMod "H". iModIntro.
      iApply (step_fupdN_wand with "H"). iIntros ">($ & H & _)".
      iFrame "Hw Hf". iModIntro. iSplitL; [|done].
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
    iDestruct "Hw" as "(Hth & $ & Hs & $ & $ & $)".
    iMod (ghost_map_update th' with "Hth Ht") as "[Hth $]".
    rewrite /replace /status_map /=. iFrame "Hs".
    rewrite map_seq_insert; [|by eapply lookup_lt_Some]. done.
  Qed.

  Lemma flag_lookup fl l sg : flags_interp fl -∗ flag_is l sg -∗ ⌜fl !! l = Some sg⌝.
  Proof. iIntros "[Hfl _] Hl". by iDestruct (ghost_map_lookup with "Hfl Hl") as %?. Qed.

  Lemma flags_lookup fl ls ss :
    flags_interp fl -∗ ([∗ list] l; sg ∈ ls; ss, flag_is l sg) -∗
    ⌜Forall2 (λ l sg, fl !! l = Some sg) ls ss⌝.
  Proof.
    iIntros "Hf Hls". iInduction ls as [|l ls] "IH" forall (ss).
    - iDestruct (big_sepL2_nil_inv_l with "Hls") as %->. by iPureIntro.
    - iDestruct (big_sepL2_cons_inv_l with "Hls") as (sg ss' ->) "[Hl Hls]".
      iDestruct (flag_lookup with "Hf Hl") as %Hl.
      iDestruct ("IH" with "Hf Hls") as %Hrest. iPureIntro. by constructor.
  Qed.

  Lemma flags_inj ls1 ls2 : flags ls1 = flags ls2 → ls1 = ls2.
  Proof.
    revert ls2. induction ls1 as [|l ls1 IH]; intros [|l' ls2]; try done.
    simpl. intros [= -> Hrest]. f_equal. by apply IH.
  Qed.

  Lemma flags_named (fl : gmap loc nat) ls ss1 ss2 :
    Forall2 (λ l sg, fl !! l = Some sg) ls ss1 →
    Forall2 (λ l sg, fl !! l = Some sg) ls ss2 → ss1 = ss2.
  Proof.
    intros H1. revert ss2.
    induction H1 as [|l s1 ls ss1 Hl _ IH]; intros ss2 H2; inversion H2; subst; [done|].
    f_equal; [congruence|by apply IH].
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
    iIntros ([ρ c fl obs lab] ns κ κs nt) "(Hσ & Hw & Hf)".
    iDestruct (thread_lookup with "Hw Ht") as %Hlk.
    iModIntro. iSplit.
    { iPureIntro. eexists _, _, _, _. by eapply return_step. }
    iNext. iIntros (e2 σ2 efs Hstep) "_".
    inversion Hstep as [?????????? Hp| | | | | | | | ]; subst;
      [by destruct (proph_step_ghost _ _ _ _ _ _ _ _ _ Hp)|].
    match goal with H : config_threads c !! t = Some _ |- _ =>
      rewrite Hlk in H; injection H as <- <- <- end.
    iMod (thread_update _ _ _ _ (Thread fs owed) with "Hw Ht") as "[Hw Ht]".
    iMod (step_interp with "Hσ") as "Hσ". iModIntro. iSplit; [done|]. iFrame "Hσ Hw Hf".
    repeat match goal with H : of_val _ = of_val _ |- _ => apply (inj of_val) in H; subst end.
    rewrite waits_to_val. by iApply "HΦ".
  Qed.

  Lemma literals_inj ns1 ns2 : literals ns1 = literals ns2 → ns1 = ns2.
  Proof.
    revert ns2. induction ns1 as [|n ns1 IH]; intros [|m ns2]; try done.
    simpl. intros [= Hnm Hrest]. f_equal; [lia|]. by apply IH.
  Qed.

  Lemma status_map_make c c' (l : list nat) :
    config_levels c' = config_levels c ++ [l] → config_set c' = config_set c →
    Forall (λ s, s < length (config_levels c)) (config_set c) →
    status_map c' = <[length (config_levels c) := false]> (status_map c).
  Proof.
    intros Hl Hs Hset. rewrite /status_map Hl Hs length_app /= Nat.add_1_r seq_S fmap_app /=.
    rewrite map_seq_snoc length_fmap length_seq /=. f_equal.
    rewrite bool_decide_false; [done|]. intros Hin.
    rewrite Forall_forall in Hset. specialize (Hset _ Hin). lia.
  Qed.

  (** A make: the flag [lc], whose metadata the program has not used, names
      a new signal at level [l]. *)
  Lemma wp_make s E t 𝓥 f fs owed lc (l rest : list nat) Φ :
    shortlex rest (frame_rank f) →
    thread_is t (Thread (f :: fs) owed) -∗ gen_heap.meta_token lc (↑waitsN) -∗
    ▷ (∀ sg, thread_is t (Thread (with_rank f rest :: fs) (sg :: owed)) -∗
       level_is sg l -∗ unset sg -∗ flag_is lc sg -∗
       Φ (WVal t (mkVal (LitV (LitLoc lc)) 𝓥))) -∗
    WP (WExpr t (mkExpr (Ghost GhostMake [length rest; length l]
      (flag lc :: literals rest ++ literals l)) 𝓥)) @ s; E {{ Φ }}.
  Proof.
    iIntros (Hrest) "Ht Hm HΦ".
    iApply wp_lift_atomic_base_step_no_fork; [done|].
    iIntros ([ρ c fl obs lab] ns κ κs nt) "(Hσ & Hw & Hf)".
    iDestruct (thread_lookup with "Hw Ht") as %Hlk.
    iModIntro. iSplit.
    { iPureIntro. eexists _, _, _, _. by eapply make_step. }
    iNext. iIntros (e2 σ2 efs Hstep) "_".
    inversion Hstep as [?????????? Hp| | | | | | | | ]; subst;
      [by destruct (proph_step_ghost _ _ _ _ _ _ _ _ _ Hp)|].
    match goal with H : config_threads c !! t = Some _ |- _ =>
      rewrite Hlk in H; injection H as <- <- <- end.
    match goal with H : literals _ ++ literals _ = literals _ ++ literals _ |- _ =>
      apply app_inj_1 in H as [Hr Hl]; [|by rewrite /literals !length_fmap; congruence] end.
    apply literals_inj in Hr, Hl. subst. simpl.
    iDestruct "Hf" as "[Hfl Hmetas]".
    destruct (fl !! lc) as [s0|] eqn:Hfresh.
    { iDestruct (big_sepM_lookup with "Hmetas") as "Hmeta"; [done|].
      by iDestruct (gen_heap.meta_meta_token_valid' lc s0 waitsN (↑waitsN)
        ltac:(done) with "Hmeta Hm") as %[]. }
    iMod (ghost_map_insert_persist lc (length (config_levels c)) with "Hfl") as "[Hfl #Hflag]";
      [done|].
    iMod (gen_heap.meta_set (↑waitsN) lc (length (config_levels c)) waitsN with "Hm") as "#Hmeta";
      [done|].
    iDestruct "Hw" as "(Hth & Hlv & Hst & Hac & Hob & %Hset)".
    iMod (ghost_map_update (Thread (with_rank f rest :: fs) (length (config_levels c) :: owed)) with "Hth Ht")
      as "[Hth Ht]".
    iMod (ghost_map_insert_persist (length (config_levels c)) l with "Hlv") as "[Hlv #Hl]".
    { rewrite lookup_map_seq_0. by apply lookup_ge_None_2. }
    iMod (ghost_map_insert (length (config_levels c)) false with "Hst") as "[Hst Hu]".
    { rewrite /status_map lookup_map_seq_0. apply lookup_ge_None_2.
      by rewrite length_fmap length_seq. }
    iMod (step_interp with "Hσ") as "Hσ". iModIntro. iSplit; [done|].
    iSplitR "HΦ Ht Hu".
    { iFrame "Hσ". iSplitR "Hfl Hmetas".
      2:{ rewrite /flags_interp big_sepM_insert; [|done]. iFrame "Hfl Hmeta Hmetas". }
      rewrite /waits_interp /=.
      rewrite (status_map_make c (after_make c t f fs owed l rest) l);
        [|reflexivity|reflexivity|exact Hset].
      rewrite /after_make /=.
      assert (t < length (config_threads c)) by (simpl in Hlk; by eapply lookup_lt_Some).
      rewrite map_seq_insert; [|done]. rewrite map_seq_snoc.
      iFrame. iPureIntro.
      eapply Forall_impl; [exact Hset|]. intros s' Hs'. rewrite length_app /=.
      simpl in Hs'. lia. }
    iApply ("HΦ" with "Ht Hl Hu Hflag").
  Unshelve. exact 0.
  Qed.

  Lemma levels_made c obs (signals : list nat) :
    waits_interp c obs -∗ ([∗ list] sg ∈ signals, ∃ l, level_is sg l) -∗
    ⌜Forall (λ sg, sg < length (config_levels c)) signals⌝.
  Proof.
    iIntros "Hw Hs". iInduction signals as [|sg signals] "IH"; [by iPureIntro|].
    iDestruct "Hs" as "[[%l Hl] Hs]". iDestruct "Hw" as "(Hth & Hlv & Hw)".
    iDestruct (ghost_map_lookup with "Hlv Hl") as %Hlk.
    rewrite lookup_map_seq_0 in Hlk.
    iDestruct ("IH" with "[$Hth $Hlv $Hw] Hs") as %Hrest.
    iPureIntro. constructor; [by eapply lookup_lt_Some|done].
  Qed.

  Lemma wp_call s E t 𝓥 f fs owed fb xl body args body' ls (signals rest r : list nat) Φ :
    Closed (fb :b: xl +b+ []) body → program body →
    Forall (λ a, is_Some (to_val a)) args →
    subst_l (fb :: xl) (Rec fb xl body :: args) body = Some body' →
    shortlex rest (frame_rank f) → shortlex r (frame_rank f) →
    thread_is t (Thread (f :: fs) owed) -∗
    ([∗ list] sg ∈ signals, ∃ l, level_is sg l) -∗
    ([∗ list] l; sg ∈ ls; signals, flag_is l sg) -∗
    ▷ (∀ a id, thread_is t (Thread (Frame id (frame_id f :: frame_ancestors f) a r
          :: with_rank f rest :: fs) owed) -∗
        activation_is a (Activation signals (frame_rank f)) -∗
        WP (WExpr t (mkExpr body' 𝓥)) @ s; E {{ Φ }}) -∗
    WP (WExpr t (mkExpr (Ghost GhostCall [length args; length rest; length r; length ls]
      (Rec fb xl body :: args ++ literals rest ++ literals r ++ flags ls)) 𝓥))
      @ s; E {{ Φ }}.
  Proof.
    iIntros (Hc Hb Hargs Hsub Hrest Hr) "Ht Hsg Hls HΦ".
    iApply wp_lift_base_step; [done|].
    iIntros ([ρ c fl obs lab] ns κ κs nt) "(Hσ & Hw & Hf)".
    iDestruct (thread_lookup with "Hw Ht") as %Hlk.
    iDestruct (levels_made with "Hw Hsg") as %Hmade.
    iDestruct (flags_lookup with "Hf Hls") as %Hnamed.
    iApply fupd_mask_intro; [set_solver|]. iIntros "Hclose". iSplit.
    { iPureIntro. eexists _, _, _, _. by eapply call_step. }
    iNext. iIntros (e2 σ2 efs Hstep) "_". iMod "Hclose" as "_".
    inversion Hstep as [?????????? Hp| | | | | | | | ]; subst;
      [by destruct (proph_step_ghost _ _ _ _ _ _ _ _ _ Hp)|].
    simpl in Hlk.
    match goal with H : config_threads c !! t = Some _ |- _ =>
      rewrite Hlk in H; injection H as <- <- <- end.
    match goal with H : _ ++ literals _ ++ literals _ ++ flags _ = _ |- _ =>
      apply app_inj_1 in H as [-> H]; [|done];
      apply app_inj_1 in H as [Hrs H]; [|by rewrite /literals !length_fmap];
      apply app_inj_1 in H as [Hrr Hls']; [|by rewrite /literals !length_fmap] end.
    apply literals_inj in Hrs, Hrr. apply flags_inj in Hls'. subst.
    match goal with H : Forall2 _ ls ?ss |- _ =>
      tryif unify ss signals then fail else
        (pose proof (flags_named _ _ _ _ H Hnamed) as ->; clear H) end.
    match goal with H : subst_l _ _ _ = Some _ |- _ => rewrite Hsub in H; injection H as <- end.
    iDestruct "Hw" as "(Hth & Hlv & Hst & Hac & Hob & %Hset)".
    iMod (ghost_map_update (Thread (child c f (length (config_activations c)) r
      :: with_rank f rest :: fs) owed) with "Hth Ht") as "[Hth Ht]".
    iMod (ghost_map_insert_persist (length (config_activations c))
      (Activation signals (frame_rank f)) with "Hac") as "[Hac #Ha]".
    { rewrite lookup_map_seq_0. by apply lookup_ge_None_2. }
    iMod (step_interp with "Hσ") as "Hσ". iModIntro.
    iSplitR "HΦ Ht"; [|iSplitL; [|done]].
    - iFrame "Hσ Hf". rewrite /waits_interp /after_call /=.
      assert (t < length (config_threads c)) by (by eapply lookup_lt_Some).
      rewrite map_seq_insert; [|done]. rewrite map_seq_snoc.
      iFrame. rewrite /status_map /=. by iFrame.
    - iApply ("HΦ" $! (length (config_activations c)) (config_next_frame c) with "Ht Ha").
  Qed.

  Lemma wp_self_call s E t 𝓥 f fs owed fb xl body args body' (rest r : list nat) Φ :
    Closed (fb :b: xl +b+ []) body → program body →
    Forall (λ a, is_Some (to_val a)) args →
    subst_l (fb :: xl) (Rec fb xl body :: args) body = Some body' →
    shortlex rest (frame_rank f) → shortlex r (frame_rank f) →
    thread_is t (Thread (f :: fs) owed) -∗
    ▷ (∀ id, thread_is t (Thread (Frame id (frame_id f :: frame_ancestors f)
          (frame_activation f) r :: with_rank f rest :: fs) owed) -∗
        WP (WExpr t (mkExpr body' 𝓥)) @ s; E {{ Φ }}) -∗
    WP (WExpr t (mkExpr (Ghost GhostSelfCall [length args; length rest; length r]
      (Rec fb xl body :: args ++ literals rest ++ literals r)) 𝓥)) @ s; E {{ Φ }}.
  Proof.
    iIntros (Hc Hb Hargs Hsub Hrest Hr) "Ht HΦ".
    iApply wp_lift_base_step; [done|].
    iIntros ([ρ c fl obs lab] ns κ κs nt) "(Hσ & Hw & Hf)".
    iDestruct (thread_lookup with "Hw Ht") as %Hlk.
    iApply fupd_mask_intro; [set_solver|]. iIntros "Hclose". iSplit.
    { iPureIntro. eexists _, _, _, _. by eapply self_call_step. }
    iNext. iIntros (e2 σ2 efs Hstep) "_". iMod "Hclose" as "_".
    inversion Hstep as [?????????? Hp| | | | | | | | ]; subst;
      [by destruct (proph_step_ghost _ _ _ _ _ _ _ _ _ Hp)|].
    simpl in Hlk.
    match goal with H : config_threads c !! t = Some _ |- _ =>
      rewrite Hlk in H; injection H as <- <- <- end.
    match goal with H : _ ++ literals _ ++ literals _ = _ |- _ =>
      apply app_inj_1 in H as [-> H]; [|done];
      apply app_inj_1 in H as [Hrs Hrr]; [|by rewrite /literals !length_fmap] end.
    apply literals_inj in Hrs, Hrr. subst.
    match goal with H : subst_l _ _ _ = Some _ |- _ => rewrite Hsub in H; injection H as <- end.
    iMod (thread_update _ _ _ _ (Thread (child c f (frame_activation f) r
      :: with_rank f rest :: fs) owed) with "Hw Ht") as "[Hw Ht]".
    iMod (step_interp with "Hσ") as "Hσ". iModIntro.
    iSplitR "HΦ Ht"; [|iSplitL; [|done]].
    - iFrame "Hσ Hf". rewrite /after_turn /taken /waits_interp /replace /status_map /=. done.
    - iApply ("HΦ" $! (config_next_frame c) with "Ht").
  Qed.

  (** * Observations *)

  Lemma observation_in c obs t sg :
    waits_interp c obs -∗ observation t sg -∗ ⌜(t, sg) ∈ obs⌝.
  Proof.
    iIntros "(_ & _ & _ & _ & Hob & _) Ho".
    iDestruct (own_valid_2 with "Hob Ho") as %[Hincl _]%auth_both_valid_discrete.
    iPureIntro. apply gmultiset_included in Hincl.
    apply elem_of_list_to_set_disj. multiset_solver.
  Qed.

  Lemma observation_spend obs1 obs2 t sg :
    own waits_observed_name (● (list_to_set_disj (obs1 ++ (t, sg) :: obs2))) -∗
    observation t sg ==∗ own waits_observed_name (● (list_to_set_disj (obs1 ++ obs2))).
  Proof.
    iIntros "Hob Ho". iMod (own_update_2 with "Hob Ho") as "$"; [|done].
    apply auth_update_dealloc. apply gmultiset_local_update.
    rewrite !list_to_set_disj_app list_to_set_disj_cons. multiset_solver.
  Qed.

  Lemma activation_lookup c obs a A :
    waits_interp c obs -∗ activation_is a A -∗ ⌜config_activations c !! a = Some A⌝.
  Proof.
    iIntros "(_ & _ & _ & Hac & _) Ha". iDestruct (ghost_map_lookup with "Hac Ha") as %Hlk.
    by rewrite lookup_map_seq_0 in Hlk.
  Qed.

  Lemma level_lookup c obs sg l :
    waits_interp c obs -∗ level_is sg l -∗ ⌜config_levels c !! sg = Some l⌝.
  Proof.
    iIntros "(_ & Hlv & _) Hl". iDestruct (ghost_map_lookup with "Hlv Hl") as %Hlk.
    by rewrite lookup_map_seq_0 in Hlk.
  Qed.

  Lemma owed_below c obs l (owed : list nat) :
    waits_interp c obs -∗ ([∗ list] o ∈ owed, ∃ lo, level_is o lo ∗ ⌜shortlex l lo⌝) -∗
    ⌜∀ o lo, o ∈ owed → config_levels c !! o = Some lo → shortlex l lo⌝.
  Proof.
    iIntros "Hw Ho". iInduction owed as [|o owed] "IH".
    { iPureIntro. intros ?? []%elem_of_nil. }
    iDestruct "Ho" as "[(%lo & Hl & %Hlt) Ho]".
    iDestruct (level_lookup with "Hw Hl") as %Hlo.
    iDestruct ("IH" with "Hw Ho") as %Hrest. iPureIntro.
    intros o' lo' [->|Hin]%elem_of_cons Hlk; [|by eapply Hrest].
    rewrite Hlo in Hlk. by injection Hlk as <-.
  Qed.

  Lemma wp_wait s E t 𝓥 f fs owed fb xl body args body' lf sg A l (rest r : list nat) Φ :
    Closed (fb :b: xl +b+ []) body → program body →
    Forall (λ a, is_Some (to_val a)) args →
    subst_l (fb :: xl) (Rec fb xl body :: args) body = Some body' →
    sg ∈ activation_signals A →
    shortlex rest (frame_rank f) → shortlex r (activation_ceiling A) →
    thread_is t (Thread (f :: fs) owed) -∗
    activation_is (frame_activation f) A -∗
    observation t sg -∗ flag_is lf sg -∗ level_is sg l -∗
    ([∗ list] o ∈ owed, ∃ lo, level_is o lo ∗ ⌜shortlex l lo⌝) -∗
    ▷ (∀ id, thread_is t (Thread (Frame id (frame_id f :: frame_ancestors f)
          (frame_activation f) r :: with_rank f rest :: fs) owed) -∗
        WP (WExpr t (mkExpr body' 𝓥)) @ s; E {{ Φ }}) -∗
    WP (WExpr t (mkExpr (Ghost GhostWait [length args; length rest; length r]
      (Rec fb xl body :: args ++ literals rest ++ literals r ++ [flag lf])) 𝓥)) @ s; E {{ Φ }}.
  Proof.
    iIntros (Hc Hb Hargs Hsub Hsg Hrest Hr) "Ht Ha Ho Hflag Hl Howed HΦ".
    iApply wp_lift_base_step; [done|].
    iIntros ([ρ c fl obs lab] ns κ κs nt) "(Hσ & Hw & Hf)".
    iDestruct (thread_lookup with "Hw Ht") as %Hlk.
    iDestruct (activation_lookup with "Hw Ha") as %HA.
    iDestruct (level_lookup with "Hw Hl") as %Hlv.
    iDestruct (owed_below with "Hw Howed") as %Hbelow.
    iDestruct (observation_in with "Hw Ho") as %Hin.
    iDestruct (flag_lookup with "Hf Hflag") as %Hfl.
    simpl in Hlk, HA, Hlv, Hbelow, Hin, Hfl.
    assert (ceiling_of c f = Some (activation_ceiling A)) as Hceil.
    { by rewrite /ceiling_of HA. }
    assert (sg ∈ signals_of c f) as Hsig by (by rewrite /signals_of HA).
    assert (below shortlex c sg owed) as Hbel by (exists l; split; [done|done]).
    iApply fupd_mask_intro; [set_solver|]. iIntros "Hclose". iSplit.
    { iPureIntro. destruct (list_elem_of_split _ _ Hin) as (obs1 & obs2 & ->).
      eexists _, _, _, _. by eapply wait_step. }
    iNext. iIntros (e2 σ2 efs Hstep) "_". iMod "Hclose" as "_".
    inversion Hstep as [?????????? Hp| | | | | | | | ]; subst;
      [by destruct (proph_step_ghost _ _ _ _ _ _ _ _ _ Hp)|].
    match goal with H : config_threads c !! t = Some _ |- _ =>
      rewrite Hlk in H; injection H as <- <- <- end.
    match goal with H : _ ++ literals _ ++ literals _ ++ [flag _] = _ |- _ =>
      apply app_inj_1 in H as [-> H]; [|done];
      apply app_inj_1 in H as [Hrs H]; [|by rewrite /literals !length_fmap];
      apply app_inj_1 in H as [Hrr Hs]; [|by rewrite /literals !length_fmap] end.
    apply literals_inj in Hrs, Hrr. injection Hs as ->. subst.
    match goal with H : fl !! lf = Some ?x |- _ =>
      tryif unify x sg then fail else (rewrite Hfl in H; injection H as <-) end.
    match goal with H : subst_l _ _ _ = Some _ |- _ => rewrite Hsub in H; injection H as <- end.
    iDestruct "Hw" as "(Hth & Hlv & Hst & Hac & Hob & %Hset)".
    iMod (ghost_map_update (Thread (child c f (frame_activation f) r
      :: with_rank f rest :: fs) owed) with "Hth Ht") as "[Hth Ht]".
    iMod (observation_spend _ _ t sg with "Hob Ho") as "Hob".
    iMod (step_interp with "Hσ") as "Hσ". iModIntro.
    iSplitR "HΦ Ht"; [|iSplitL; [|done]].
    - iFrame "Hσ Hf". rewrite /after_turn /taken /waits_interp /replace /status_map /=.
      assert (t < length (config_threads c)) by (by eapply lookup_lt_Some).
      rewrite map_seq_insert; [|done]. by iFrame.
    - iApply ("HΦ" $! (config_next_frame c) with "Ht").
  Qed.

  Lemma wp_spawn s E t 𝓥 f fs owed body (given rest r : list nat) Φ :
    Closed [] body → program body → given ⊆ owed →
    shortlex rest (frame_rank f) → shortlex r (frame_rank f) →
    thread_is t (Thread (f :: fs) owed) -∗
    (∀ t' a id, thread_is t' (Thread [Frame id (frame_id f :: frame_ancestors f) a r] given) -∗
      WP (WExpr t' (mkExpr body (nopro_lang.forkView 𝓥))) @ s; ⊤
        {{ w, ∃ owed', thread_is (wval_thread w) (Thread [] owed') }}) -∗
    ▷ (thread_is t (Thread (with_rank f rest :: fs) (filter (λ o, o ∉ given) owed)) -∗
       Φ (WVal t (mkVal (LitV LitPoison) 𝓥))) -∗
    WP (WExpr t (mkExpr (Ghost GhostSpawn [length rest; length r; length given]
      (Rec BAnon [] body :: literals rest ++ literals r ++ literals given)) 𝓥)) @ s; E {{ Φ }}.
  Proof.
    iIntros (Hc Hb Hgiven Hrest Hr) "Ht Hchild HΦ".
    iApply wp_lift_atomic_base_step; [done|].
    iIntros ([ρ c fl obs lab] ns κ κs nt) "(Hσ & Hw & Hf)".
    iDestruct (thread_lookup with "Hw Ht") as %Hlk. simpl in Hlk.
    iModIntro. iSplit.
    { iPureIntro. eexists _, _, _, _. by eapply spawn_step. }
    iNext. iIntros (e2 σ2 efs Hstep) "_".
    inversion Hstep as [?????????? Hp| | | | | | | | ]; subst;
      [by destruct (proph_step_ghost _ _ _ _ _ _ _ _ _ Hp)|].
    rewrite Hlk in H. injection H as <- <- <-.
    match goal with H : literals _ ++ _ = literals rest ++ _ |- _ =>
      apply app_inj_1 in H as [Hrs H]; [|by rewrite /literals !length_fmap];
      apply app_inj_1 in H as [Hrr Hg]; [|by rewrite /literals !length_fmap] end.
    apply literals_inj in Hrs, Hrr, Hg. subst.
    iDestruct "Hw" as "(Hth & Hlv & Hst & Hac & Hob & %Hset)".
    iMod (ghost_map_update (Thread (with_rank f rest :: fs) (filter (λ o, o ∉ given) owed))
      with "Hth Ht") as "[Hth Ht]".
    set (child_thread := Thread [child c f (length (config_activations c)) r] given : wthread).
    iMod (ghost_map_insert (length (config_threads c)) child_thread with "Hth") as "[Hth Hct]".
    { rewrite lookup_insert_ne; [|intros ->; apply lookup_lt_Some in Hlk; lia].
      rewrite lookup_map_seq_0. by apply lookup_ge_None_2. }
    iMod (ghost_map_insert_persist (length (config_activations c))
      (Activation [] (frame_rank f)) with "Hac") as "[Hac _]".
    { rewrite lookup_map_seq_0. by apply lookup_ge_None_2. }
    iMod (step_interp with "Hσ") as "Hσ". iModIntro.
    iSplitR "HΦ Ht Hct Hchild"; [|iSplitL "HΦ Ht"].
    - iFrame "Hσ Hf". rewrite /waits_interp /after_spawn /status_map /=.
      assert (t < length (config_threads c)) by (by eapply lookup_lt_Some).
      rewrite map_seq_snoc length_insert map_seq_insert; [|done]. rewrite map_seq_snoc.
      by iFrame.
    - simpl. iApply ("HΦ" with "Ht").
    - simpl. iSplitL; [|done]. iApply ("Hchild" with "Hct").
  Qed.

  (** * The ghost operations that take a step of memory *)

  Lemma atomic_instr_not_val e : atomic_instr e → to_val e = None.
  Proof. by destruct e. Qed.

  (** An instruction that is no fork takes one step of memory to a value,
      and makes no thread. *)
  Lemma instr_step e1 𝓥 ρ κ e2 ρ2 efs :
    atomic_instr e1 → (∀ e, e1 ≠ Fork e) →
    @language.prim_step nopro_lang (mkExpr e1 𝓥) ρ κ e2 ρ2 efs →
    ∃ σ σ' ps xs v 𝓥', ρ = mkPState σ ps xs ∧ ρ2 = mkPState σ' ps xs ∧ κ = [] ∧
      e2 = mkExpr (of_val v) 𝓥' ∧ efs = [] ∧
      nopro_lang.base_step (mkExpr e1 𝓥) σ [] (mkExpr (of_val v) 𝓥') σ' [].
  Proof.
    intros Hat Hnf Hstep.
    apply (base_reducible_prim_step (Λ := nopro_ectx_lang)) in Hstep; last first.
    { apply (prim_base_reducible (Λ := nopro_ectx_lang)); [by eexists _, _, _, _|].
      by apply atomic_instr_sub_redexes. }
    destruct (atomic_instr_proph_step _ _ _ _ _ _ _ Hat Hstep)
      as (σ & σ' & ps & xs & v & 𝓥' & κ0 & -> & -> & -> & -> & Hb).
    assert (efs = []) as ->.
    { inversion Hb; subst; try done.
      match goal with H : base.base_step _ _ _ _ _ _ |- _ => inversion H; subst end;
        try by destruct efs. exfalso. by eapply Hnf. }
    destruct κ0 as [|[]]. by eexists _, _, _, _, _, _.
  Qed.

  Lemma instr_prim_step e1 𝓥 σ σ' ps xs v 𝓥' :
    nopro_lang.base_step (mkExpr e1 𝓥) σ [] (mkExpr (of_val v) 𝓥') σ' [] →
    @language.prim_step nopro_lang (mkExpr e1 𝓥) (mkPState σ ps xs) []
      (mkExpr (of_val v) 𝓥') (mkPState σ' ps xs) [].
  Proof.
    intros Hb. apply (base_prim_step (Λ := nopro_ectx_lang)). by econstructor.
  Qed.

  Lemma waits_step_ghost t g cs el 𝓥 σ κ e2 σ2 efs :
    @language.prim_step waits_lang (WExpr t (mkExpr (Ghost g cs el) 𝓥)) σ κ e2 σ2 efs →
    base_step (WExpr t (mkExpr (Ghost g cs el) 𝓥)) σ κ e2 σ2 efs.
  Proof.
    intros Hstep.
    inversion Hstep as [K [t1 [x1 𝓥1]] [t2 [x2 𝓥2]] Hfill Hfill' Hbase]; subst.
    rewrite waits_fill in Hfill. injection Hfill as -> Hfill <-.
    destruct K as [|Ki K] using rev_ind.
    { simpl in Hfill. subst. by rewrite waits_fill. }
    exfalso. unfold fill in Hfill. rewrite foldl_app in Hfill. by destruct Ki.
  Qed.

  Lemma nopro_to_val v 𝓥 :
    @language.to_val nopro_lang (mkExpr (of_val v) 𝓥) = Some (mkVal v 𝓥).
  Proof.
    change (@language.to_val nopro_lang) with nopro_lang.to_val.
    rewrite /nopro_lang.to_val /=. by rewrite to_of_val.
  Qed.

  Lemma status_unset c s : status_map c !! s = Some false → s ∉ config_set c.
  Proof.
    rewrite /status_map lookup_map_seq_0 list_lookup_fmap.
    destruct (seq 0 _ !! s) as [s'|] eqn:Hs; [|done]. simpl. intros [= Hb].
    apply lookup_seq in Hs as [Hx _]. simpl in Hx. subst.
    by apply bool_decide_eq_false in Hb.
  Qed.

  Lemma observed_alloc obs t sg :
    own waits_observed_name (● (list_to_set_disj obs)) ==∗
    own waits_observed_name (● (list_to_set_disj ((t, sg) :: obs))) ∗ observation t sg.
  Proof.
    iIntros "Hob". rewrite -own_op. iApply (own_update with "Hob").
    apply auth_update_alloc. rewrite list_to_set_disj_cons.
    apply gmultiset_local_update. multiset_solver.
  Qed.

  (** An observation: an instruction whose value, where it is [u], comes with
      [sg] unset, gives a wait on [sg]. *)
  Lemma wp_observe s E t 𝓥 e1 lf sg u Φ :
    atomic_instr e1 → (∀ e, e1 ≠ Fork e) →
    flag_is lf sg -∗
    WP (mkExpr e1 𝓥) @ s; E {{ w,
      if decide (nopro_lang.val_val w = LitV u) then
        ∃ dq, sg ↪[waits_status_name]{dq} false ∗
          (sg ↪[waits_status_name]{dq} false -∗ observation t sg -∗ Φ (WVal t w))
      else Φ (WVal t w) }} -∗
    WP (WExpr t (mkExpr (Ghost GhostObserve [] [e1; flag lf; Lit u]) 𝓥)) @ s; E {{ Φ }}.
  Proof.
    iIntros (Hat Hnf) "#Hflag". rewrite !wp_unfold /wp_pre /=.
    rewrite /nopro_lang.to_val /= atomic_instr_not_val //=. iIntros "H".
    iIntros ([ρ c fl obs lab] ns κ κs nt) "(Hσ & Hw & Hf)".
    iMod ("H" $! ρ ns κ κs nt with "Hσ") as "[%Hred H]". iModIntro. iSplit.
    { iPureIntro. destruct s; [|done]. destruct Hred as (κ' & e2 & ρ2 & efs & Hst).
      destruct (instr_step _ _ _ _ _ _ _ Hat Hnf Hst)
        as (σ & σ' & ps & xs & v & 𝓥' & -> & -> & -> & -> & -> & Hb).
      eexists [], _, _, []. apply (base_prim_step (Λ := waits_ectx_lang)).
      by eapply observe_step. }
    iIntros (e2 σ2 efs Hstep) "Hcred".
    apply waits_step_ghost in Hstep.
    inversion Hstep as [?????????? Hp| | | | | | | | ]; subst;
      [by destruct (proph_step_ghost _ _ _ _ _ _ _ _ _ Hp)|].
    match goal with H : nopro_lang.base_step _ _ _ _ _ _ |- _ => rename H into Hb end.
    iMod ("H" $! _ _ _ (instr_prim_step _ _ _ _ _ _ _ _ Hb) with "Hcred") as "H".
    iIntros "!> !>". iMod "H". iModIntro.
    iApply (step_fupdN_wand with "H"). iIntros ">(Hσ & H & _)".
    iEval (rewrite wp_unfold /wp_pre nopro_to_val /=) in "H". iMod "H".
    iDestruct "Hw" as "(Hth & Hlv & Hst & Hac & Hob & %Hset)".
    rewrite wp_unfold /wp_pre waits_to_val /=.
    destruct (decide (v = LitV u)) as [Hv|Hv].
    - iDestruct "H" as (dq) "[Hu H]".
      iDestruct (ghost_map_lookup with "Hst Hu") as %Hlk.
      apply status_unset in Hlk.
      iDestruct (flag_lookup with "Hf Hflag") as %Hfl.
      rewrite /observe Hfl. subst. rewrite bool_decide_eq_true_2; [|done].
      rewrite bool_decide_eq_true_2; [|done]. simpl.
      iMod (observed_alloc with "Hob") as "[Hob Ho]".
      iModIntro. iFrame. iSplit; [done|]. iSplit; [|done].
      iModIntro. iApply ("H" with "Hu Ho").
    - rewrite /observe. rewrite bool_decide_eq_false_2; [|done].
      destruct (fl !! lf); simpl; iModIntro; iFrame; by iSplit.
  Qed.

  Lemma status_lt c s b : status_map c !! s = Some b → s < length (config_levels c).
  Proof.
    rewrite /status_map lookup_map_seq_0 list_lookup_fmap.
    destruct (seq 0 _ !! s) eqn:Hs; [|done]. intros _.
    apply lookup_seq in Hs as [_ ?]. lia.
  Qed.

  Lemma status_map_set c c' s :
    config_levels c' = config_levels c → config_set c' = s :: config_set c →
    s < length (config_levels c) →
    status_map c' = <[s := true]> (status_map c).
  Proof.
    intros Hl Hs Hlt. rewrite /status_map Hl Hs.
    rewrite -(map_seq_insert 0); [|by rewrite length_fmap length_seq]. f_equal.
    apply list_eq. intros i.
    rewrite list_lookup_insert !list_lookup_fmap length_fmap length_seq.
    case_decide as Hi.
    - destruct Hi as [<- _]. rewrite lookup_seq_lt; [|done]. simpl. f_equal.
      apply bool_decide_eq_true. rewrite elem_of_cons. by left.
    - destruct (seq 0 _ !! i) as [i'|] eqn:Hi'; [|done]. simpl.
      apply lookup_seq in Hi' as [Hx _]. simpl in Hx. subst. f_equal.
      apply bool_decide_ext. rewrite elem_of_cons. naive_solver.
  Qed.

  (** A set: an instruction, and with it [sg], which the thread owes, is
      set, and the rank of the turn goes down to [rest]. *)
  Lemma wp_set s E t 𝓥 f fs owed lf sg (rest : list nat) e1 Φ :
    atomic_instr e1 → (∀ e, e1 ≠ Fork e) →
    sg ∈ owed → shortlex rest (frame_rank f) →
    thread_is t (Thread (f :: fs) owed) -∗ flag_is lf sg -∗ unset sg -∗
    WP (mkExpr e1 𝓥) @ s; E {{ w,
      thread_is t (Thread (with_rank f rest :: fs) (filter (λ o, o ≠ sg) owed)) -∗
      is_set sg -∗ Φ (WVal t w) }} -∗
    WP (WExpr t (mkExpr (Ghost GhostSet [length rest] (e1 :: flag lf :: literals rest)) 𝓥))
      @ s; E {{ Φ }}.
  Proof.
    iIntros (Hat Hnf Howed Hrest) "Ht #Hflag Hu". rewrite !wp_unfold /wp_pre /=.
    rewrite /nopro_lang.to_val /= atomic_instr_not_val //=. iIntros "H".
    iIntros ([ρ c fl obs lab] ns κ κs nt) "(Hσ & Hw & Hf)".
    iDestruct (thread_lookup with "Hw Ht") as %Hlk.
    iDestruct (flag_lookup with "Hf Hflag") as %Hfl.
    iMod ("H" $! ρ ns κ κs nt with "Hσ") as "[%Hred H]". iModIntro. iSplit.
    { iPureIntro. destruct s; [|done]. destruct Hred as (κ' & e2 & ρ2 & efs & Hst).
      destruct (instr_step _ _ _ _ _ _ _ Hat Hnf Hst)
        as (σ & σ' & ps & xs & v & 𝓥' & -> & -> & -> & -> & -> & Hb).
      eexists [], _, _, []. apply (base_prim_step (Λ := waits_ectx_lang)).
      by eapply set_step. }
    iIntros (e2 σ2 efs Hstep) "Hcred".
    apply waits_step_ghost in Hstep.
    inversion Hstep as [?????????? Hp| | | | | | | | ]; subst;
      [by destruct (proph_step_ghost _ _ _ _ _ _ _ _ _ Hp)|].
    match goal with H : config_threads c !! t = Some _ |- _ =>
      rewrite Hlk in H; injection H as <- <- <- end.
    repeat match goal with
      | H : literals _ = literals _ |- _ => apply literals_inj in H
      end.
    subst.
    match goal with H : fl !! lf = Some ?x |- _ =>
      tryif unify x sg then fail else (rewrite Hfl in H; injection H as <-) end.
    match goal with H : nopro_lang.base_step _ _ _ _ _ _ |- _ => rename H into Hb end.
    iMod ("H" $! _ _ _ (instr_prim_step _ _ _ _ _ _ _ _ Hb) with "Hcred") as "H".
    iIntros "!> !>". iMod "H". iModIntro.
    iApply (step_fupdN_wand with "H"). iIntros ">(Hσ & H & _)".
    iEval (rewrite wp_unfold /wp_pre nopro_to_val /=) in "H". iMod "H".
    iDestruct "Hw" as "(Hth & Hlv & Hst & Hac & Hob & %Hset)".
    iDestruct (ghost_map_lookup with "Hst Hu") as %Hsg.
    iMod (ghost_map_update (Thread (with_rank f rest :: fs) (filter (λ o, o ≠ sg) owed))
      with "Hth Ht") as "[Hth Ht]".
    iMod (ghost_map_update true with "Hst Hu") as "[Hst Hu]".
    iMod (ghost_map_elem_persist with "Hu") as "#Hu".
    rewrite wp_unfold /wp_pre waits_to_val /=.
    iModIntro. iSplitR "H Ht Hu".
    { iFrame "Hσ Hf". rewrite /waits_interp /after_set /=.
      rewrite (status_map_set c (after_set c t f fs owed sg rest) sg);
        [|reflexivity|reflexivity|by eapply status_lt].
      assert (t < length (config_threads c)) by (simpl in Hlk; by eapply lookup_lt_Some).
      rewrite map_seq_insert; [|done]. iFrame. iPureIntro.
      constructor; [by eapply status_lt|done]. }
    iSplit; [|done]. iModIntro. iApply ("H" with "Ht Hu").
  Qed.
End logic.

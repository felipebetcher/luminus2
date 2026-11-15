(** The adequacy of the logic of the machine of waits.

    A program proved in [logic.v], from one thread with its frame, ending with
    no frame, is safe on [machine.v], and a thread that has ended has no frame
    left ([waits_safe]). With [bridge.v], a fair run of such a program is
    finite ([waits_end]).

    The memory and its ghost state start as in the adequacy of gpfsl
    ([gpfsl/base_logic/adequacy.v]), whose making this file repeats; the
    ghost state of the rule starts as [initial]. *)

From iris.algebra Require Import auth excl gset lib.excl_auth gmultiset.
From iris.base_logic.lib Require Import gen_heap ghost_map.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import adequacy ownp.
From luminus.gpfsl.base_logic Require Import history time adequacy.
From luminus.waits Require Import system machine bridge logic.
From iris.prelude Require Import options.
Local Open Scope nat_scope.

Local Existing Instances
  histGpreS_hist histGpreS_freeable histGpreS_read histGpreS_na_view
  histGpreS_at_write histGpreS_tview
  time_mono_nat_inG time_nat_inG
  hist_inG
  ownP_inG ownP_invG ownPPre_invG ownPPre_state_inG
  noprolG_ownpG
  noprolGpreS_ownPG noprolGpreS_histG noprolGpreS_freeable noprolGpreS_read
  noprolGpreS_na_view noprolGpreS_at_write noprolGpreS_tview noprolGpreS_time
  noprolGpreS_proph noprolGpreS_exposed.

Local Instance waits_state_inG `{!noprolGpreS Σ} :
  inG Σ (excl_authR stateO) := @ownPPre_state_inG nopro_mem_lang Σ _.

Class waitsGpreS (Σ : gFunctors) := WaitsGpreS {
  waitsGpreS_noprol :: noprolGpreS Σ;
  waitsGpreS_threads :: ghost_mapG Σ nat wthread;
  waitsGpreS_levels :: ghost_mapG Σ nat (list nat);
  waitsGpreS_status :: ghost_mapG Σ nat bool;
  waitsGpreS_activations :: ghost_mapG Σ nat (activation (Rank := list nat));
  waitsGpreS_observed :: inG Σ (authR (gmultisetUR (nat * nat)));
  waitsGpreS_flags :: ghost_mapG Σ loc nat;
}.

Definition waitsΣ : gFunctors := #[
  noprolΣ;
  ghost_mapΣ nat wthread;
  ghost_mapΣ nat (list nat);
  ghost_mapΣ nat bool;
  ghost_mapΣ nat (activation (Rank := list nat));
  GFunctor (authR (gmultisetUR (nat * nat)));
  ghost_mapΣ loc nat
].

Global Instance subG_waitsGpreS {Σ} : subG waitsΣ Σ → waitsGpreS Σ.
Proof. solve_inG. Qed.

(** The post of a thread: it ends with no frame. *)
Definition ended `{!waitsG Σ} (w : wval) : iProp Σ :=
  ∃ owed, thread_is (wval_thread w) (Thread [] owed).

Lemma ended_all `{!waitsG Σ} c obs (ws : list wval) :
  waits_interp c obs -∗ ([∗ list] w ∈ ws, ended w) -∗
  ⌜∀ w, w ∈ ws → ∃ owed, config_threads c !! wval_thread w = Some (Thread [] owed)⌝.
Proof.
  iIntros "Hw Hws". iInduction ws as [|w ws] "IH"; [iPureIntro; set_solver|].
  iDestruct "Hws" as "[[%owed Ht] Hws]".
  iDestruct (thread_lookup with "Hw Ht") as %Hlk.
  iDestruct ("IH" with "Hw Hws") as %Hrest. iPureIntro.
  intros w' [->|Hin]%elem_of_cons; [by exists owed|by apply Hrest].
Qed.

Theorem waits_safe Σ `{!waitsGpreS Σ} e0 (σ : state) ps xs 𝓥 ceiling rank n κs es2 σ2 :
  Wf σ → 𝓥 ∈ σ.(mem) → numbers_inv σ.(mem) →
  (∀ `{!waitsG Σ}, thread_is 0 (Thread [Frame 0 [] 0 rank] []) -∗
    WP (WExpr 0 (mkExpr e0 𝓥)) {{ ended }}) →
  @language.nsteps waits_lang n
    ([WExpr 0 (mkExpr e0 𝓥)], WState (mkPState σ ps xs) (initial ceiling rank) ∅ [] None)
    κs (es2, σ2) →
  (∀ e, e ∈ es2 → not_stuck e σ2) ∧
  (∀ e w, e ∈ es2 → language.to_val e = Some w →
    ∀ f fs owed, config_threads (wstate_ghost σ2) !! wval_thread w ≠ Some (Thread (f :: fs) owed)).
Proof.
  intros WFσ H𝓥 NUM Hwp Hsteps.
  eapply (wp_strong_adequacy Σ _); [|done]=> Hinv.
  (* The memory, as gpfsl makes it. *)
  set (M := mem_cut σ.(mem) σ.(na)).
  iMod (gen_heap_init (to_hist M)) as (HEAPG) "(Hist & hists & metas)".
  iMod (own_alloc (● (∅ : hist_freeableUR))) as (hist_freeable_name) "hf".
  { by apply auth_auth_valid. }
  iMod (own_alloc (● to_atr σ.(na))) as (hist_atread_name) "har".
  { by apply auth_auth_valid, to_atr_valid. }
  iMod (own_alloc (● to_atw σ.(na))) as (hist_atwrite_name) "haw".
  { by apply auth_auth_valid, to_atw_valid. }
  iMod (own_alloc (● to_nar σ.(na))) as (hist_naread_name) "hn".
  { by apply auth_auth_valid, to_nar_valid. }
  iMod (own_alloc (● to_latT σ.(sc))) as (hist_sc_name) "sc".
  { by apply auth_auth_valid. }
  iMod (own_alloc (● to_latT 𝓥.(acq) ⋅ ◯ to_latT 𝓥.(acq)))
    as (hist_gtime_name) "[hV1 hV2]".
  { by apply auth_both_valid_discrete. }
  iMod (own_alloc (●E σ ⋅ ◯E σ)) as (hist_phys_name) "[HAσ HNσ]".
  { by apply excl_auth_valid. }
  iMod (time_init ⊤) as (TIMEG) "[#TIME Htime]"; [done|].
  iMod (proph_map_init κs ps) as (PROPHG) "[Hproph _]".
  iMod (own_alloc (● xs)) as (exposed_name) "Hexp".
  { by apply auth_auth_valid. }
  set HISTPREG := {| histGpreS_hist := HEAPG |}.
  set HISTG := HistGS Σ _ hist_freeable_name
                      hist_atwrite_name hist_atread_name hist_naread_name
                      hist_sc_name hist_gtime_name.
  set OWNPG := OwnPGS nopro_mem_lang _ _ _ hist_phys_name.
  set NOPROLG := NoProLG _ _ _ _ PROPHG (ExposedGS _ _ exposed_name).
  iAssert (hist_ctx σ) with "[- hV2 HAσ HNσ TIME Htime Hproph Hexp]" as "CTX".
  { iExists _, _,_. iFrame. iPureIntro.
    split; [done|split; [done|split;[apply H𝓥|done]]]. }
  iMod (invariants.inv_alloc histN _ hist_inv_content with "[HNσ CTX]") as "#HInv";
    first by (iNext; iExists _; rewrite /ownP; iFrame).
  (* The ghost state of the rule. *)
  set (c0 := initial ceiling rank : wconfig).
  iMod (ghost_map_alloc (map_seq 0 (config_threads c0)))
    as (threads_name) "[Hth Hth0]".
  iMod (ghost_map_alloc (map_seq 0 (config_levels c0)))
    as (levels_name) "[Hlv _]".
  iMod (ghost_map_alloc (status_map c0)) as (status_name) "[Hst _]".
  iMod (ghost_map_alloc (map_seq 0 (config_activations c0)))
    as (activations_name) "[Hac _]".
  iMod (own_alloc (● (list_to_set_disj ([] : list (nat * nat)) : gmultiset (nat * nat))))
    as (observed_name) "Hob".
  { by apply auth_auth_valid. }
  iMod (ghost_map_alloc (∅ : gmap loc nat)) as (flags_name) "[Hfl _]".
  set WAITSG := WaitsG Σ NOPROLG _ _ _ _ _ _ threads_name levels_name status_name
    activations_name observed_name flags_name.
  iModIntro.
  iExists (@state_interp _ waits_lang Σ waits_irisGS), [ended], (@fork_post _ waits_lang Σ waits_irisGS),
    (@state_interp_mono _ waits_lang Σ waits_irisGS).
  simpl. iSplitL "HAσ Htime Hproph Hexp Hth Hlv Hst Hac Hob Hfl".
  { iSplitL "HAσ Htime Hproph Hexp".
    { rewrite /hist_interp /=. by iFrame "HAσ Htime HInv Hproph Hexp". }
    rewrite /waits_interp /flags_interp /=. iFrame. rewrite big_sepM_empty.
    iSplit; [|done]. iPureIntro. constructor. }
  iSplitL "Hth0".
  { iSplitL; [|done]. iApply (Hwp WAITSG). rewrite /c0 /=.
    iDestruct (big_sepM_insert with "Hth0") as "[$ _]". by rewrite lookup_empty. }
  iIntros (es' t2' -> Hlen Hns) "(_ & Hσ & _) Hposts Hforks".
  destruct es' as [|e1 [|]]; simpl in Hlen; try done.
  iDestruct "Hposts" as "[Hpost _]".
  iAssert ([∗ list] w ∈ omap language.to_val (e1 :: t2'), ended w)%I with "[Hpost Hforks]"
    as "Hall".
  { simpl. destruct (wto_val e1) as [w|]; simpl.
    - iSplitL "Hpost"; [done|]. iApply (big_sepL_impl with "Hforks"). by iIntros "!>" (???) "?".
    - iApply (big_sepL_impl with "Hforks"). by iIntros "!>" (???) "?". }
  iDestruct (ended_all with "Hσ Hall") as %Hended.
  iApply fupd_mask_intro_discard; [done|]. iPureIntro. split.
  - intros e He. by apply Hns.
  - intros e w He Hw f fs owed Hth.
    destruct (Hended w) as [owed' Hth']; [by apply list_elem_of_omap; exists e|].
    by rewrite Hth' in Hth.
Qed.

Lemma pool_step_step es σ p es' σ' :
  pool_step es σ p es' σ' → ∃ κ, @language.step waits_lang (es, σ) κ (es', σ').
Proof.
  intros (e & κ & e' & efs & Hp & Hstep & ->). exists κ.
  assert (p < length es)%nat by (by eapply lookup_lt_Some).
  rewrite (insert_take_drop es p e') //.
  rewrite -{1}(take_drop_middle es p e Hp).
  eapply step_atomic; [done| |done]. by rewrite -app_assoc.
Qed.

Lemma run_nsteps configs labels :
  machine_run configs labels →
  ∀ j, ∃ κs, @language.nsteps waits_lang j (configs 0) κs (configs j).
Proof.
  intros Hrun.
  assert (∀ j i, ∃ κs, @language.nsteps waits_lang j (configs i) κs (configs (i + j))) as Hall.
  { induction j as [|j IH]; intros i.
    - exists []. rewrite Nat.add_0_r. constructor.
    - destruct (pool_step_step _ _ _ _ _ (Hrun i)) as [κ Hstep].
      destruct (IH (S i)) as [κs Hs]. exists (κ ++ κs).
      replace (i + S j) with (S i + j) by lia.
      destruct (configs i), (configs (S i)). simpl in Hstep. by eapply language.nsteps_l. }
  intros j. destruct (Hall j 0) as [κs Hs]. by exists κs.
Qed.

(** A fair run of a program proved in the logic, from one thread with its
    frame and ending with no frame, is finite. *)
Theorem waits_end Σ `{!waitsGpreS Σ} e0 (σ : state) ps xs 𝓥 ceiling rank configs labels :
  Wf σ → 𝓥 ∈ σ.(mem) → numbers_inv σ.(mem) →
  program e0 → shortlex rank ceiling →
  (∀ `{!waitsG Σ}, thread_is 0 (Thread [Frame 0 [] 0 rank] []) -∗
    WP (WExpr 0 (mkExpr e0 𝓥)) {{ ended }}) →
  configs 0 = ([WExpr 0 (mkExpr e0 𝓥)], WState (mkPState σ ps xs) (initial ceiling rank) ∅ [] None) →
  machine_run configs labels → machine_fair configs labels → False.
Proof.
  intros WFσ H𝓥 NUM He0 Hr Hwp Hinit Hrun Hfair.
  apply (machine_no_fair_infinite_run e0 𝓥 (mkPState σ ps xs) ceiling rank configs labels);
    [done|done|done|done|done|].
  intros j p e Hp [w Hw] f fs owed Hth.
  destruct (run_nsteps configs labels Hrun j) as [κs Hs]. rewrite Hinit in Hs.
  destruct (configs j) as [es σj] eqn:Hj.
  destruct (waits_safe Σ e0 σ ps xs 𝓥 ceiling rank j κs es σj WFσ H𝓥 NUM Hwp Hs) as [_ Hended].
  unfold ghost_state in Hth. rewrite Hj in Hth, Hp. simpl in Hth, Hp.
  refine (Hended e w _ _ f fs owed _); [by eapply list_elem_of_lookup_2|done|].
  destruct e as [t ex]. rewrite /wto_val in Hw. simpl in Hw.
  destruct (nopro_lang.to_val ex); [|done]. injection Hw as <-. done.
Qed.

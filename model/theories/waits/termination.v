(** No fair run of [system.v] is infinite, where the next turn of a wait
    stays below the ceiling of its activation.

    The proof is by contradiction, and needs no axiom: every case split it
    makes is on a proposition it only needs to refute, so it is taken inside
    a double negation ([nn_cases]).

    The argument:

    - [frames_bounded]. Take a time [k0] and a relation [P] of relevant
      threads that only a relevant thread passes to a thread it spawns. If
      every signal a relevant thread waits on is waited on finitely often,
      the relevant threads take finitely many steps after [k0].

      Each frame gets a measure: the ceiling of its activation; then how many
      relevant waits its activation has left; then its rank. A call or a
      spawn starts an activation whose ceiling is the rank of the caller,
      below the caller's ceiling. A turn that does not wait goes below the
      rank of the turn that makes it. A turn that waits uses up one wait of
      its activation, which has finitely many: the signals it names are
      finitely many, and each is waited on finitely often. Every own step of
      a frame makes its rank go down. So each frame, with what it makes,
      takes finitely many relevant steps, by induction on the measure.

    - [finitely_waited_every]. By induction on the level of a signal [s]:
      if [s] were waited on infinitely often, it is never set ([visible]),
      so some thread owes it at every time after it is made. Take [P] to be
      "owes [s]". A thread that owes [s] waits only below the level of [s],
      on signals waited on finitely often by induction. So the threads that
      owe [s] take finitely many steps, but one of them owes it forever and
      steps again and again ([fair]).

    - [no_fair_infinite_run]. Every signal is waited on finitely often, so
      with [P] true of every thread, all steps are finitely many.

    The order of levels and the order of ranks are well founded, and the
    order of ranks is transitive. The proof goes by well-founded induction
    on both, and on nothing finite: no bound on levels, on nesting or on the
    number of threads. *)

From stdpp Require Import base list decidable sets.
From luminus.waits Require Import system runs.
From stdpp Require Import options.
(** A lemma of a section takes the hypotheses of the section it uses. *)
Unset Default Proof Using.

(** * Reasoning inside a double negation *)

Lemma nn_cases (E Q : Prop) : (E → ¬¬ Q) → (¬ E → ¬¬ Q) → ¬¬ Q.
Proof. intros H1 H2 Hq. apply H2; [|done]. intros e. by apply H1. Qed.

Lemma nn_bind (A Q : Prop) : ¬¬ A → (A → ¬¬ Q) → ¬¬ Q.
Proof. intros Ha H Hq. apply Ha. intros a. by apply (H a). Qed.

Lemma nn_return (A : Prop) : A → ¬¬ A.
Proof. intros a Hna. by apply Hna. Qed.

(** The least time at which a decidable property holds. *)
Lemma least (Q : nat → Prop) `{∀ n, Decision (Q n)} n :
  Q n → ∃ m, m ≤ n ∧ Q m ∧ ∀ i, i < m → ¬ Q i.
Proof.
  intros Hn.
  assert ((∃ m, m ≤ n ∧ Q m ∧ ∀ i, i < m → ¬ Q i) ∨ (∀ i, i ≤ n → ¬ Q i)) as [?|Hnone].
  { clear Hn. induction n as [|n IH].
    - destruct (decide (Q 0)) as [Hq|Hq].
      + left. exists 0. split; [lia|]. split; [done|]. intros i Hi. lia.
      + right. intros i Hi. by assert (i = 0) as -> by lia.
    - destruct IH as [(m & Hm & Hq & Hleast)|Hnone].
      + left. exists m. split; [lia|done].
      + destruct (decide (Q (S n))) as [Hq|Hq].
        * left. exists (S n). split; [done|]. split; [done|]. intros i Hi. apply Hnone. lia.
        * right. intros i Hi. destruct (decide (i = S n)) as [->|Hne]; [done|].
          apply Hnone. lia. }
  - done.
  - by destruct (Hnone n).
Qed.

Section lexicographic.
  Context {Rank : Type} (rank_lt : Rank → Rank → Prop) (rank_wf : well_founded rank_lt).

  Definition lex_lt (x y : nat * Rank) : Prop :=
    x.1 < y.1 ∨ (x.1 = y.1 ∧ rank_lt x.2 y.2).

  Lemma lex_wf : well_founded lex_lt.
  Proof.
    intros [n r]. revert r. induction n as [n IHn] using lt_wf_ind.
    intros r. induction (rank_wf r) as [r _ IHr].
    constructor. intros [n' r'] [Hlt|[Heq Hlt]]; simpl in *.
    - by apply IHn.
    - subst. by apply IHr.
  Qed.
End lexicographic.

Section termination.
  Context {Level Rank : Type}.
  Context (level_lt : Level → Level → Prop) (rank_lt : Rank → Rank → Prop).
  Context (level_wf : well_founded level_lt) (rank_wf : well_founded rank_lt).
  Context (rank_trans : ∀ a b d, rank_lt a b → rank_lt b d → rank_lt a d).

  Notation frame := (frame (Rank := Rank)).
  Notation config := (config (Level := Level) (Rank := Rank)).
  (** A turn that waits stays below the ceiling. *)
  Notation step := (step level_lt rank_lt rank_lt).

  Context (configs : nat → config) (labels : nat → nat * kind).
  Context (Hrun : run level_lt rank_lt rank_lt configs labels).
  Context (ceiling0 rank0 : Rank) (Hrank0 : rank_lt rank0 ceiling0).
  Context (Hinitial : configs 0 = initial ceiling0 rank0).

  Definition stepper (j : nat) : option frame := top (configs j) (labels j).1.

  (** The frame with id [x] takes the step at [j]. *)
  Definition own (j x : nat) : Prop := frame_id <$> stepper j = Some x.

  Definition finitely_waited (s : nat) : Prop :=
    ¬¬ ∃ n, ∀ j, n ≤ j → (labels j).2 ≠ Wait s.

  Lemma invariant_at j : invariant rank_lt (configs j).
  Proof.
    induction j as [|j IH].
    - rewrite Hinitial. by apply invariant_initial.
    - eapply (invariant_step level_lt rank_lt rank_lt); [exact rank_trans|by intros|exact IH|apply Hrun].
  Qed.

  Lemma grows_at j j' : j ≤ j' → grows (configs j) (configs j').
  Proof.
    induction 1 as [|j' _ IH]; [apply grows_refl|].
    eapply grows_trans; [exact IH|]. eapply grows_step, Hrun.
  Qed.

  Lemma frames_same_id (c : config) g1 g2 :
    invariant rank_lt c → g1 ∈ frames c → g2 ∈ frames c → frame_id g1 = frame_id g2 → g1 = g2.
  Proof.
    intros [Hunique _ _ _ _]. revert Hunique. generalize (frames c) as l.
    induction l as [|g l IH]; intros Hunique H1 H2 Heq; [by apply elem_of_nil in H1|].
    simpl in Hunique. apply list.NoDup_cons in Hunique as [Hnot Hunique].
    apply elem_of_cons in H1 as [->|H1]; apply elem_of_cons in H2 as [->|H2]; try done.
    - destruct Hnot. rewrite Heq. by apply list_elem_of_fmap_2.
    - destruct Hnot. rewrite <-Heq. by apply list_elem_of_fmap_2.
    - by apply IH.
  Qed.

  Lemma stepper_top j w :
    stepper j = Some w →
    ∃ fs owed, config_threads (configs j) !! (labels j).1 = Some (Thread (w :: fs) owed).
  Proof.
    unfold stepper, top. intros Hw.
    destruct (step_top _ _ _ _ _ _ _ (Hrun j)) as (f & fs & owed & Ht).
    rewrite Ht in Hw. simpl in Hw. injection Hw as ->. eauto.
  Qed.

  Lemma stepper_in j w : stepper j = Some w → w ∈ frames (configs j).
  Proof.
    intros Hw. destruct (stepper_top j w Hw) as (fs & owed & Ht).
    eapply frames_of_thread; [exact Ht|left].
  Qed.

  Lemma stepper_some j : ∃ w, stepper j = Some w.
  Proof.
    destruct (step_top _ _ _ _ _ _ _ (Hrun j)) as (f & fs & owed & Ht).
    exists f. unfold stepper, top. by rewrite Ht.
  Qed.

  Lemma own_stepper j w : stepper j = Some w → own j (frame_id w).
  Proof. unfold own. intros ->. done. Qed.

  Instance own_decision j x : Decision (own j x).
  Proof. unfold own. apply _. Qed.

  (** A frame whose own step does not come stays where it is. *)
  Lemma keeps_until j j' t f :
    j ≤ j' →
    (∃ th, config_threads (configs j) !! t = Some th ∧ f ∈ thread_stack th) →
    (∀ i, j ≤ i → i < j' → ¬ own i (frame_id f)) →
    ∃ th, config_threads (configs j') !! t = Some th ∧ f ∈ thread_stack th.
  Proof.
    induction 1 as [|j' Hle IH]; intros Hf Hnot; [done|].
    eapply (step_keeps level_lt rank_lt rank_lt _ _ _ _ _ _ (invariant_at j') (Hrun j')).
    - apply IH; [done|]. intros i ??. apply Hnot; lia.
    - intros f' Htop Heq. apply (Hnot j'); [lia|lia|].
      unfold own, stepper. rewrite Htop. simpl. by rewrite Heq.
  Qed.

  (** A thread that does not step keeps its stack and what it owes. *)
  Lemma thread_until j j' t :
    j ≤ j' → t < length (config_threads (configs j)) →
    (∀ i, j ≤ i → i < j' → (labels i).1 ≠ t) →
    config_threads (configs j') !! t = config_threads (configs j) !! t.
  Proof.
    induction 1 as [|j' Hle IH]; intros Hlt Hnot; [done|].
    rewrite (step_other level_lt rank_lt rank_lt _ _ _ _ t (Hrun j')).
    - apply IH; [done|]. intros i ??. apply Hnot; lia.
    - intros Heq. apply (Hnot j'); [lia|lia|done].
    - pose proof (grows_threads _ _ (grows_at j j' Hle)). lia.
  Qed.

  (** A frame id that is gone does not come back. *)
  Lemma gone_after j1 j2 x :
    j1 ≤ j2 → x < config_next_frame (configs j1) →
    (∀ g, g ∈ frames (configs j1) → frame_id g ≠ x) →
    ∀ g, g ∈ frames (configs j2) → frame_id g ≠ x.
  Proof.
    induction 1 as [|j2 Hle IH]; intros Hx Hgone; [done|].
    intros g Hg. destruct (step_frames _ _ _ _ _ _ _ g (Hrun j2) Hg)
      as [(h & Hh & Hid & _)|(f & _ & Hid & _)].
    - rewrite Hid. by apply IH.
    - rewrite Hid. pose proof (grows_next _ _ (grows_at j1 j2 Hle)). lia.
  Qed.

  (** What the own step of a frame does to it, and the frame it makes. *)
  Lemma own_step_cases j f :
    stepper j = Some f →
    ((labels j).2 = Return ∧
      config_next_frame (configs (S j)) = config_next_frame (configs j) ∧
      ∀ g, g ∈ frames (configs (S j)) → frame_id g ≠ frame_id f) ∨
    (∃ rest, rank_lt rest (frame_rank f) ∧
      (∃ th, config_threads (configs (S j)) !! (labels j).1 = Some th ∧
        with_rank f rest ∈ thread_stack th) ∧
      ((labels j).2 ≠ Return ∧
        config_next_frame (configs (S j)) = config_next_frame (configs j) ∨
       ∃ ch, ch ∈ frames (configs (S j)) ∧ frame_id ch = config_next_frame (configs j) ∧
        config_next_frame (configs (S j)) = S (config_next_frame (configs j)) ∧
        frame_ancestors ch = chain f ∧
        (ceiling_of (configs (S j)) ch = Some (frame_rank f) ∨
         ((labels j).2 = SelfCall ∧ frame_activation ch = frame_activation f ∧
           rank_lt (frame_rank ch) (frame_rank f)) ∨
         ((∃ s, (labels j).2 = Wait s) ∧ frame_activation ch = frame_activation f)))).
  Proof.
    intros Hw. pose proof (Hrun j) as Hstep. pose proof (invariant_at j) as Hinv.
    unfold stepper, top in Hw. destruct (labels j) as [t k]. simpl in *.
    set (c := configs j) in *. set (c' := configs (S j)) in *. clearbody c c'.
    inversion Hstep as
      [c0 t0 f0 fs owed r Ht Hr
      |c0 t0 f0 fs owed signals rest r Ht Hrest Hr Hsignals a
      |c0 t0 f0 fs owed rest r Ht Hrest Hr
      |c0 t0 f0 fs owed s ceiling rest r Ht Hceil Hs Hbelow Hrest Hr
      |c0 t0 f0 fs owed given rest r Ht Hgiven Hrest Hr a
      |c0 t0 f0 fs owed l rest Ht Hrest
      |c0 t0 f0 fs owed s rest Ht Hs Hrest
      |c0 t0 f0 fs owed Ht Hend]; subst.
    all: rewrite Ht in Hw; simpl in Hw; injection Hw as ->.
    all: assert (t < length (config_threads c)) as Hlen by (by eapply lookup_lt_Some).
    (* The cases that keep [with_rank f _] on top of the thread, with no
       frame made. *)
    all: try (right; eexists; split; [eassumption|]; split;
      [eexists; cbn [config_threads replace]; rewrite list_lookup_insert_eq by done;
       split; [done|left]|];
      left; split; [done|done]).
    (* The cases that make a frame. *)
    all: try (right; exists rest; split; [done|]; split;
      [eexists; cbn [config_threads replace taken];
       rewrite ?lookup_app_l by (by rewrite length_insert);
       rewrite list_lookup_insert_eq by done;
       split; [done|]; simpl; set_solver|]; right).
    all: try (left; split; [done|]; split; [done|]).
    - (* Call *)
      exists (child c f (length (config_activations c)) r).
      split; [|split; [done|split; [done|split; [done|left]]]].
      + eapply frames_of_thread; [cbn [config_threads]; by rewrite list_lookup_insert_eq|left].
      + unfold ceiling_of. simpl. by rewrite lookup_app_r, Nat.sub_diag by lia.
    - (* SelfCall *)
      exists (child c f (frame_activation f) r).
      split; [|split; [done|split; [done|split; [done|right; left; done]]]].
      eapply frames_of_thread; [cbn [config_threads taken replace];
        by rewrite list_lookup_insert_eq|left].
    - (* Wait *)
      exists (child c f (frame_activation f) r).
      split; [|split; [done|split; [done|split; [done|right; right; split; [by eexists|done]]]]].
      eapply frames_of_thread; [cbn [config_threads taken replace];
        by rewrite list_lookup_insert_eq|left].
    - (* Spawn *)
      exists (child c f (length (config_activations c)) r).
      split; [|split; [done|split; [done|split; [done|left]]]].
      + apply (frames_of_thread _ (length (config_threads c))
          (Thread [child c f (length (config_activations c)) r] given)); [|left].
        cbn [config_threads]. rewrite lookup_app_r by (by rewrite length_insert).
        by rewrite length_insert, Nat.sub_diag.
      + unfold ceiling_of. simpl. by rewrite lookup_app_r, Nat.sub_diag by lia.
    - (* Return *)
      intros g Hg Heq. pose proof Hinv as [Hunique _ _ _ _].
      rewrite (ids_rest c t _ Ht) in Hunique. simpl in Hunique.
      apply list.NoDup_cons in Hunique as [Hnot _]. apply Hnot.
      unfold frames in Hg. cbn [config_threads replace] in Hg.
      rewrite (stack_frames_insert _ t _ _ Ht) in Hg. simpl in Hg.
      rewrite <-fmap_app, <-Heq. by apply list_elem_of_fmap_2.
  Qed.

  (** Where a child in a chain was made: at an own step of its parent, which
      took the next id. *)
  Lemma made_at j w i c x :
    w ∈ frames (configs j) → chain w !! i = Some c → chain w !! S i = Some x →
    ∃ jc, jc < j ∧ own jc x ∧ config_next_frame (configs jc) = c ∧
      config_next_frame (configs (S jc)) = S c.
  Proof.
    revert w i c x. induction j as [|j IH]; intros w i c x Hw Hc Hx.
    - rewrite Hinitial in Hw. unfold frames, stack_frames in Hw. simpl in Hw.
      apply elem_of_cons in Hw as [->|Hw]; [|by apply elem_of_nil in Hw].
      by destruct i.
    - destruct (step_frames _ _ _ _ _ _ _ w (Hrun j) Hw)
        as [(h & Hh & Hid & Hanc & _)|(f & Htop & Hid & Hanc & Hnext)].
      + assert (chain w = chain h) as Heq by (unfold chain; by rewrite Hid, Hanc).
        rewrite Heq in Hc, Hx. destruct (IH h i c x Hh Hc Hx) as (jc & ? & ?).
        exists jc. split; [lia|done].
      + unfold chain in Hc, Hx. rewrite Hanc in Hc, Hx. destruct i as [|i]; simpl in Hc, Hx.
        * injection Hc as <-. exists j. split; [lia|]. split; [|split; [by rewrite Hid|]].
          { unfold own, stepper. rewrite Htop. unfold chain in Hx. simpl in Hx. injection Hx as Hx. simpl. by rewrite Hx. }
          by rewrite Hnext, Hid.
        * assert (f ∈ frames (configs j)) as Hf by (apply (stepper_in j); exact Htop).
          destruct (IH f i c x Hf Hc Hx) as (jc & ? & ?). exists jc. split; [lia|done].
  Qed.

  Lemma activation_stable j1 j2 a A1 A2 :
    config_activations (configs j1) !! a = Some A1 →
    config_activations (configs j2) !! a = Some A2 → A1 = A2.
  Proof.
    intros H1 H2. destruct (decide (j1 ≤ j2)) as [Hle|Hgt].
    - destruct (grows_activations _ _ (grows_at j1 j2 Hle)) as [extra Hext].
      rewrite Hext in H2. rewrite (lookup_app_l_Some _ _ _ _ H1) in H2. congruence.
    - destruct (grows_activations _ _ (grows_at j2 j1 ltac:(lia))) as [extra Hext].
      rewrite Hext in H1. rewrite (lookup_app_l_Some _ _ _ _ H2) in H1. congruence.
  Qed.

  Lemma next_mono j j' : j ≤ j' → config_next_frame (configs j) ≤ config_next_frame (configs j').
  Proof. intros Hle. apply (grows_next _ _ (grows_at j j' Hle)). Qed.

  Lemma chain_lt j w i c c' :
    w ∈ frames (configs j) → chain w !! i = Some c' → chain w !! S i = Some c → c < c'.
  Proof. intros Hw Hc' Hc. eapply (invariant_chain _ _ (invariant_at j) w Hw); eauto. Qed.

  Lemma chain_fresh j w i c :
    w ∈ frames (configs j) → chain w !! i = Some c → c < config_next_frame (configs j).
  Proof.
    intros Hw Hc. eapply (invariant_fresh _ _ (invariant_at j) w); [done|].
    by eapply list_elem_of_lookup_2.
  Qed.

  (** A child made at or after [j] was made at an own step of its parent at
      or after [j]. *)
  Lemma made_after j j'' w i c x :
    w ∈ frames (configs j'') → chain w !! i = Some c → chain w !! S i = Some x →
    config_next_frame (configs j) ≤ c →
    ∃ jc, j ≤ jc ∧ jc < j'' ∧ own jc x ∧ config_next_frame (configs jc) = c ∧
      config_next_frame (configs (S jc)) = S c.
  Proof.
    intros Hw Hc Hx Hle. destruct (made_at j'' w i c x Hw Hc Hx) as (jc & Hjc & Hown & Hn & HSn).
    exists jc. split; [|done]. destruct (decide (j ≤ jc)) as [|Hlt]; [done|].
    pose proof (next_mono (S jc) j ltac:(lia)). lia.
  Qed.

  (** * A relation of relevant threads *)

  Section relevant.
    Context (P : nat → nat → Prop) `{!∀ j t, Decision (P j t)} (k0 : nat).

    (** Only a relevant thread makes a thread relevant, by spawning it. *)
    Context (relevant_new : ∀ j t, k0 ≤ j → P (S j) t →
      t < length (config_threads (configs (S j))) →
      (t < length (config_threads (configs j)) ∧ P j t) ∨
      (t = length (config_threads (configs j)) ∧ (labels j).2 = Spawn ∧ P j (labels j).1)).

    (** A relevant thread waits only on signals waited on finitely often. *)
    Context (relevant_finite : ∀ j s, k0 ≤ j → (labels j).2 = Wait s →
      P j (labels j).1 → finitely_waited s).

    Definition first_new : nat := config_next_frame (configs k0).

    (** [w] is [x], or made by a child of [x] made after [k0]. *)
    Definition descends (x : nat) (w : frame) : Prop :=
      frame_id w = x ∨
      ∃ i c, chain w !! i = Some c ∧ first_new ≤ c ∧ chain w !! S i = Some x.

    (** The steps of [x] and of what it made after [k0] are relevant
        finitely often. *)
    Definition bounded (x : nat) : Prop :=
      ¬¬ ∃ T, ∀ j w, T ≤ j → stepper j = Some w → descends x w → ¬ P j (labels j).1.

    Lemma descends_chain x w :
      descends x w → x ∈ chain w.
    Proof.
      intros [<-|(i & c & _ & _ & Hx)]; [left|by eapply list_elem_of_lookup_2].
    Qed.

    (** Every frame after [k0] descends from a frame at [k0]. *)
    Lemma descends_some j w :
      k0 ≤ j → w ∈ frames (configs j) → ∃ x, x ∈ frames (configs k0) ∧ descends (frame_id x) w.
    Proof.
      induction 1 as [|j Hle IH] in w |- *; intros Hw.
      - exists w. split; [done|by left].
      - destruct (step_frames _ _ _ _ _ _ _ w (Hrun j) Hw)
          as [(h & Hh & Hid & Hanc & _)|(f & Htop & Hid & Hanc & Hnext)].
        + destruct (IH h Hh) as (x & Hx & Hdesc). exists x. split; [done|].
          unfold descends, chain in *. rewrite Hid, Hanc. done.
        + assert (f ∈ frames (configs j)) as Hf by (apply (stepper_in j); exact Htop).
          destruct (IH f Hf) as (x & Hx & Hdesc). exists x. split; [done|].
          right. unfold chain. rewrite Hanc. destruct Hdesc as [Hfx|(i & c & Hc & Hfirst & Hxi)].
          * exists 0, (frame_id w). split; [done|]. split; [|unfold chain; simpl; by rewrite Hfx].
            rewrite Hid. apply (next_mono k0 j Hle).
          * exists (S i), c. done.
    Qed.

    (** What a thread that is not relevant makes is never relevant. *)
    Lemma irrelevant_below j ch :
      k0 ≤ j → ¬ P j (labels j).1 → ch ∈ frames (configs (S j)) →
      frame_id ch = config_next_frame (configs j) →
      ∀ j'', S j ≤ j'' → ∀ w, stepper j'' = Some w → frame_id ch ∈ chain w →
        ¬ P j'' (labels j'').1.
    Proof.
      intros Hk0 Hnot Hch Hid.
      assert (∀ j'', S j ≤ j'' → ∀ t th w, config_threads (configs j'') !! t = Some th →
        w ∈ thread_stack th → frame_id ch ∈ chain w → ¬ P j'' t) as Hall.
      { induction 1 as [|j'' Hle IH].
        - intros t th w Ht Hw Hin.
          destruct (step_frames_thread _ _ _ _ _ _ _ _ _ w (Hrun j) Ht Hw)
            as [(th0 & h & Ht0 & Hh & Hchain)|(Hidw & Hwhere & f & Htop & Hanc)].
          + rewrite <-Hchain in Hin. apply list_elem_of_lookup_1 in Hin as [i Hi].
            assert (h ∈ frames (configs j)) as Hhf by (eapply frames_of_thread; eauto).
            pose proof (chain_fresh j h i _ Hhf Hi). lia.
          + intros HP. assert (t < length (config_threads (configs (S j))))
              by (by eapply lookup_lt_Some).
            destruct (relevant_new j t Hk0 HP ltac:(done)) as [[Hlt HPt]|(Heq & Hspawn & HPs)].
            * destruct Hwhere as [->|[_ ->]]; [done|lia].
            * done.
        - intros t th w Ht Hw Hin HP.
          assert (k0 ≤ j'') by lia.
          assert (t < length (config_threads (configs (S j'')))) by (by eapply lookup_lt_Some).
          destruct (step_frames_thread _ _ _ _ _ _ _ _ _ w (Hrun j'') Ht Hw)
            as [(th0 & h & Ht0 & Hh & Hchain)|(Hidw & Hwhere & f & Htop & Hanc)].
          + destruct (relevant_new j'' t ltac:(done) HP ltac:(done)) as [[Hlt HPt]|(Heq & _ & _)].
            * apply (IH t th0 h Ht0 Hh); [by rewrite Hchain|done].
            * pose proof (lookup_lt_Some _ _ _ Ht0). lia.
          + unfold chain in Hin. rewrite Hanc in Hin.
            apply elem_of_cons in Hin as [Heq|Hin].
            { pose proof (next_mono (S j) j'' Hle). rewrite <-Heq, Hidw in *.
              assert (frame_id ch < config_next_frame (configs (S j))).
              { apply (chain_fresh (S j) ch 0); [done|done]. }
              lia. }
            destruct (stepper_top j'' f Htop) as (fs & owed & Htf).
            assert (¬ P j'' (labels j'').1) as HnotP.
            { apply (IH _ _ f Htf); [left|done]. }
            destruct (relevant_new j'' t ltac:(done) HP ltac:(done)) as [[Hlt HPt]|(Heq & _ & HPs)].
            * destruct Hwhere as [->|[_ ->]]; [done|lia].
            * done. }
      intros j'' Hle w Hw Hin. destruct (stepper_top j'' w Hw) as (fs & owed & Ht).
      apply (Hall j'' Hle _ _ w Ht); [left|done].
    Qed.

    (** ** The relevant waits of an activation *)

    Definition waits_of (a j : nat) : Prop :=
      match (labels j).2, stepper j with
      | Wait _, Some f => frame_activation f = a ∧ P j (labels j).1
      | _, _ => False
      end.

    Instance waits_of_decision a j : Decision (waits_of a j).
    Proof. unfold waits_of. destruct (labels j).2, (stepper j); apply _. Qed.

    (** The relevant waits of [a] before [j], from [k0] on. *)
    Definition count (a j : nat) : nat := length (filter (waits_of a) (seq k0 (j - k0))).

    Lemma count_succ a j :
      count a (S j) = count a j + (if decide (k0 ≤ j ∧ waits_of a j) then 1 else 0).
    Proof.
      unfold count. destruct (decide (k0 ≤ j)) as [Hle|Hgt].
      - replace (S j - k0) with (S (j - k0)) by lia.
        rewrite seq_S, filter_app, length_app. replace (k0 + (j - k0)) with j by lia.
        rewrite filter_cons, filter_nil.
        destruct (decide (waits_of a j)), (decide (k0 ≤ j ∧ waits_of a j)); simpl;
          try lia; tauto.
      - replace (S j - k0) with 0 by lia. replace (j - k0) with 0 by lia. simpl.
        destruct (decide (k0 ≤ j ∧ waits_of a j)); [lia|done].
    Qed.

    Lemma count_mono a j j' : j ≤ j' → count a j ≤ count a j'.
    Proof. induction 1 as [|j' _ IH]; [done|]. rewrite count_succ. lia. Qed.

    Lemma count_wait a j : k0 ≤ j → waits_of a j → count a (S j) = S (count a j).
    Proof. intros ??. rewrite count_succ, decide_True by done. lia. Qed.

    Lemma count_bound a M : (∀ j, M ≤ j → k0 ≤ j → ¬ waits_of a j) → ∀ j, count a j ≤ M.
    Proof.
      intros Hstop j. induction j as [|j IH].
      - unfold count. simpl. lia.
      - rewrite count_succ. destruct (decide (k0 ≤ j ∧ waits_of a j)) as [[Hk Hw]|].
        + destruct (decide (M ≤ j)) as [|Hlt]; [by destruct (Hstop j)|].
          assert (count a j ≤ j - k0).
          { unfold count. etrans; [apply length_filter|]. by rewrite length_seq. }
          lia.
        + lia.
    Qed.

    (** An activation that names the signals [signals] waits relevantly
        finitely often. *)
    Lemma waits_end a (signals : list nat) :
      (∀ j, k0 ≤ j → waits_of a j → ∃ s, s ∈ signals ∧ (labels j).2 = Wait s) →
      ¬¬ ∃ M, ∀ j, M ≤ j → k0 ≤ j → ¬ waits_of a j.
    Proof.
      intros Hin.
      assert (¬¬ ∃ M, ∀ s, s ∈ signals → ∀ j, M ≤ j → k0 ≤ j → waits_of a j →
        (labels j).2 ≠ Wait s) as Hall.
      { clear Hin. induction signals as [|s signals IH].
        - apply nn_return. exists 0. intros s Hs. by apply elem_of_nil in Hs.
        - apply (nn_bind _ _ IH). intros [M1 HM1].
          apply (nn_cases (∃ j, k0 ≤ j ∧ waits_of a j ∧ (labels j).2 = Wait s)).
          + intros (j & Hk & Hw & Hs).
            assert (P j (labels j).1) as HP.
            { unfold waits_of in Hw. rewrite Hs in Hw. destruct (stepper j); [|done]. tauto. }
            apply (nn_bind _ _ (relevant_finite j s Hk Hs HP)). intros [n Hn].
            apply nn_return. exists (max M1 n). intros s' Hs' j' ??? Heq.
            apply elem_of_cons in Hs' as [->|Hs'].
            * apply (Hn j'); [lia|done].
            * apply (HM1 s' Hs' j'); [lia|done|done|done].
          + intros Hnone. apply nn_return. exists M1. intros s' Hs' j' ??? Heq.
            apply elem_of_cons in Hs' as [->|Hs'].
            * apply Hnone. eauto.
            * apply (HM1 s' Hs' j'); [lia|done|done|done]. }
      apply (nn_bind _ _ Hall). intros [M HM]. apply nn_return. exists M.
      intros j ?? Hw. destruct (Hin j ltac:(done) Hw) as (s & Hs & Heq).
      by apply (HM s Hs j).
    Qed.

    Lemma waits_of_signals a A j :
      config_activations (configs j) !! a = Some A ∨
      (∃ jr, config_activations (configs jr) !! a = Some A) →
      waits_of a j → ∃ s, s ∈ activation_signals A ∧ (labels j).2 = Wait s.
    Proof.
      intros HA Hw. unfold waits_of in Hw.
      destruct (labels j) as [t k] eqn:Hl. simpl in Hw.
      destruct k as [| | |s| | | |]; try done. destruct (stepper j) as [f|] eqn:Hf; [|done].
      destruct Hw as [Ha _]. pose proof (Hrun j) as Hstep. rewrite Hl in Hstep. simpl in Hstep.
      destruct (step_wait_facts _ _ _ _ _ _ _ Hstep) as (f' & fs & owed & Ht & Hs & _).
      unfold stepper, top in Hf. rewrite Hl in Hf. simpl in Hf. rewrite Ht in Hf.
      simpl in Hf. injection Hf as ->.
      exists s. split; [|done]. unfold signals_of in Hs.
      destruct (config_activations (configs j) !! frame_activation f) as [A'|] eqn:HA';
        [|by apply elem_of_nil in Hs].
      simpl in Hs. rewrite Ha in HA'.
      destruct HA as [HA|[jr HA]];
        [rewrite HA in HA'; by injection HA' as ->|].
      by rewrite (activation_stable jr j a A A' HA HA').
    Qed.

    Definition created (ch : frame) (jc : nat) : Prop :=
      ch ∈ frames (configs (S jc)) ∧ frame_id ch = config_next_frame (configs jc).

    (** ** The frames of one activation *)

    Section activation.
      Context (a : nat) (A : activation (Rank := Rank)).
      Context (Href : ∃ jr, config_activations (configs jr) !! a = Some A).
      Context (N : nat) (HN : ∀ j, count a j ≤ N).

      (** A call or a spawn from the activation starts one below its ceiling. *)
      Context (Hcall : ∀ ch jc, k0 ≤ jc → created ch jc →
        (∃ ceiling, ceiling_of (configs (S jc)) ch = Some ceiling ∧
          rank_lt ceiling (activation_ceiling A)) →
        bounded (frame_id ch)).

      Lemma ceiling_at j f :
        f ∈ frames (configs j) → frame_activation f = a →
        rank_lt (frame_rank f) (activation_ceiling A).
      Proof.
        intros Hf Ha. destruct (invariant_ceiling _ _ (invariant_at j) f Hf) as (cf & Hcf & Hr).
        unfold ceiling_of in Hcf. rewrite Ha in Hcf.
        destruct (config_activations (configs j) !! a) as [A'|] eqn:HA'; [|done].
        simpl in Hcf. injection Hcf as <-. destruct Href as [jr Hjr].
        by rewrite (activation_stable jr j a A A' Hjr HA').
      Qed.

      Lemma inner (cx : nat) (ρx : Rank)
        (Hself : ∀ ch jc, k0 ≤ jc → created ch jc → frame_activation ch = a →
          lex_lt rank_lt (N - count a (S jc), frame_rank ch) (N - cx, ρx) →
          bounded (frame_id ch)) :
        ∀ ρ, Acc rank_lt ρ → ∀ f j t T0, frame_rank f = ρ → k0 ≤ j →
        (∃ th, config_threads (configs j) !! t = Some th ∧ f ∈ thread_stack th) →
        frame_activation f = a →
        (ρ = ρx ∨ rank_lt ρ ρx) →
        cx ≤ count a j →
        (∀ j'' w i c, T0 ≤ j'' → stepper j'' = Some w → chain w !! i = Some c →
          first_new ≤ c → c < config_next_frame (configs j) →
          chain w !! S i = Some (frame_id f) → ¬ P j'' (labels j'').1) →
        bounded (frame_id f).
      Proof.
        intros ρ Hacc. induction Hacc as [ρ _ IH].
        intros f j t T0 Hρ Hk0 Hf Ha Hle Hcx HT0.
        assert (∀ r, rank_lt r ρ → rank_lt r ρx) as Hbelow.
        { intros r Hr. destruct Hle as [<-|Hlt]; [done|by eapply rank_trans]. }
        apply (nn_cases (∃ j', j ≤ j' ∧ own j' (frame_id f))).
        - intros (j1 & Hj1 & Hown1).
          destruct (least (λ i, j ≤ i ∧ own i (frame_id f)) j1 (conj Hj1 Hown1))
            as (j' & _ & [Hj' Hown'] & Hleast).
          assert (∀ i, j ≤ i → i < j' → ¬ own i (frame_id f)) as Hnone.
          { intros i ?? Hi. by apply (Hleast i). }
          destruct (keeps_until j j' t f Hj' Hf Hnone) as (th' & Ht' & Hf').
          assert (f ∈ frames (configs j')) as Hfin by (eapply frames_of_thread; eauto).
          unfold own in Hown'. destruct (stepper j') as [f'|] eqn:Hstep'; [|done].
          simpl in Hown'. injection Hown' as Hid'.
          assert (f' = f) as ->.
          { apply (frames_same_id (configs j')); [apply invariant_at|by apply (stepper_in j')|done|done]. }
          assert (∀ j'' w i c, w ∈ frames (configs j'') → chain w !! i = Some c →
            chain w !! S i = Some (frame_id f) → config_next_frame (configs j) ≤ c →
            ∃ jc, j' ≤ jc ∧ jc < j'' ∧ own jc (frame_id f) ∧
              config_next_frame (configs jc) = c ∧ config_next_frame (configs (S jc)) = S c)
            as Hmade.
          { intros j'' w i c Hw Hc Hx Hge.
            destruct (made_after j j'' w i c (frame_id f) Hw Hc Hx Hge)
              as (jc & Hjc & Hjc'' & Hownc & Hnc & HSnc).
            exists jc. split; [|done]. destruct (decide (j' ≤ jc)); [done|].
            by destruct (Hnone jc Hjc ltac:(lia) Hownc). }
          destruct (own_step_cases j' f Hstep') as
            [(Hret & Hnext & Hgone)
            |(rest & Hrest & Hf'' & [[Hnotret Hnext]|(ch & Hch & Hchid & Hnext & Hanc & Hkind)])].
          + (* The frame returns: it is gone, and made nothing at this step. *)
            assert (frame_id f < config_next_frame (configs (S j'))) as Hx.
            { rewrite Hnext. apply (chain_fresh j' f 0); [done|done]. }
            apply nn_return. exists (max T0 (S j')). intros j'' w Hle'' Hw Hdesc HP.
            assert (w ∈ frames (configs j'')) as Hwin by (by apply (stepper_in j'')).
            destruct Hdesc as [Hidw|(i & c & Hc & Hfirst & Hxi)].
            * exact (gone_after (S j') j'' (frame_id f) ltac:(lia) Hx Hgone w Hwin Hidw).
            * destruct (decide (config_next_frame (configs j) ≤ c)) as [Hge|Hlt].
              -- destruct (Hmade j'' w i c Hwin Hc Hxi Hge) as (jc & Hjc & Hjc'' & Hownc & Hnc & HSnc).
                 destruct (decide (jc = j')) as [->|Hne]; [rewrite Hnext in HSnc; lia|].
                 unfold own in Hownc. destruct (stepper jc) as [g|] eqn:Hg; [|done].
                 simpl in Hownc. injection Hownc as Hgid.
                 exact (gone_after (S j') jc (frame_id f) ltac:(lia) Hx Hgone g
                   (stepper_in jc g Hg) Hgid).
              -- exact (HT0 j'' w i c ltac:(lia) Hw Hc Hfirst ltac:(lia) Hxi HP).
          + (* The frame goes on, and made no frame. *)
            apply (IH rest ltac:(by rewrite <-Hρ) (with_rank f rest) (S j') (labels j').1 T0);
              [done|lia|done|done|right; apply Hbelow; by rewrite <-Hρ| |].
            { pose proof (count_mono a j (S j') ltac:(lia)). lia. }
            intros j'' w i c ? Hw Hc Hfirst Hcn Hxi. simpl in Hxi.
            assert (w ∈ frames (configs j'')) as Hwin by (by apply (stepper_in j'')).
            destruct (decide (config_next_frame (configs j) ≤ c)) as [Hge|Hlt].
            * destruct (Hmade j'' w i c Hwin Hc Hxi Hge) as (jc & Hjc & Hjc'' & Hownc & Hnc & HSnc).
              destruct (decide (jc = j')) as [->|Hne]; [rewrite Hnext in HSnc; lia|].
              pose proof (next_mono (S j') jc ltac:(lia)). lia.
            * exact (HT0 j'' w i c ltac:(lia) Hw Hc Hfirst ltac:(lia) Hxi).
          + (* The frame goes on, and made [ch]. *)
            assert (bounded (frame_id ch)) as Hbch.
            { destruct Hkind as [Hceil|[(Hsc & Hact & Hrch)|(Hwait & Hact)]].
              - apply (Hcall ch j'); [lia|split; done|].
                exists (frame_rank f). split; [done|]. apply (ceiling_at j' f Hfin Ha).
              - apply (Hself ch j'); [lia|split; done|by rewrite Hact|].
                pose proof (count_mono a j (S j') ltac:(lia)).
                destruct (decide (N - count a (S j') < N - cx)) as [|Hge]; [by left|].
                right. simpl. split; [lia|]. apply Hbelow. by rewrite <-Hρ.
              - destruct (decide (P j' (labels j').1)) as [HP|HnP].
                + apply (Hself ch j'); [lia|split; done|by rewrite Hact|].
                  assert (waits_of a j') as Hw.
                  { unfold waits_of. destruct Hwait as [s Hs]. rewrite Hs, Hstep'. by split. }
                  rewrite (count_wait a j') by (done || lia).
                  pose proof (count_mono a j j' Hj'). pose proof (HN (S j')).
                  rewrite (count_wait a j') in * by (done || lia).
                  left. simpl. lia.
                + apply nn_return. exists (S j'). intros j'' w Hle'' Hw Hdesc.
                  apply (irrelevant_below j' ch ltac:(lia) HnP Hch Hchid j'' Hle'' w Hw).
                  by apply descends_chain. }
            apply (nn_bind _ _ Hbch). intros [Tch HTch].
            apply (IH rest ltac:(by rewrite <-Hρ) (with_rank f rest) (S j') (labels j').1
              (max T0 Tch)); [done|lia|done|done|right; apply Hbelow; by rewrite <-Hρ| |].
            { pose proof (count_mono a j (S j') ltac:(lia)). lia. }
            intros j'' w i c ? Hw Hc Hfirst Hcn Hxi HP. simpl in Hxi.
            assert (w ∈ frames (configs j'')) as Hwin by (by apply (stepper_in j'')).
            destruct (decide (config_next_frame (configs j) ≤ c)) as [Hge|Hlt].
            * destruct (Hmade j'' w i c Hwin Hc Hxi Hge) as (jc & Hjc & Hjc'' & Hownc & Hnc & HSnc).
              destruct (decide (jc = j')) as [->|Hne].
              -- (* [w] descends from [ch]. *)
                 apply (HTch j'' w ltac:(lia) Hw); [|done].
                 rewrite Hchid, Hnc. destruct i as [|i].
                 ++ left. simpl in Hc. by injection Hc.
                 ++ right. destruct (chain w !! i) as [c'|] eqn:Hc'.
                    ** exists i, c'. split; [done|]. split; [|done].
                       pose proof (chain_lt j'' w i c c' Hwin Hc' Hc). lia.
                    ** apply lookup_ge_None in Hc'. apply lookup_lt_Some in Hc. lia.
              -- pose proof (next_mono (S j') jc ltac:(lia)). lia.
            * exact (HT0 j'' w i c ltac:(lia) Hw Hc Hfirst ltac:(lia) Hxi HP).
        - intros Hnone. apply nn_return. exists (max T0 j). intros j'' w Hle'' Hw Hdesc HP.
          destruct Hdesc as [Hidw|(i & c & Hc & Hfirst & Hx)].
          + apply Hnone. exists j''. split; [lia|]. unfold own. rewrite Hw. simpl. by rewrite Hidw.
          + assert (w ∈ frames (configs j'')) as Hwin by (by apply (stepper_in j'')).
            destruct (decide (config_next_frame (configs j) ≤ c)) as [Hge|Hlt].
            * destruct (made_after j j'' w i c (frame_id f) Hwin Hc Hx Hge)
                as (jc & ? & ? & Hownc & _). apply Hnone. eauto.
            * exact (HT0 j'' w i c ltac:(lia) Hw Hc Hfirst ltac:(lia) Hx HP).
      Qed.
    End activation.

    (** The frames of one activation made after [k0], by the measure of
        [inner]. *)
    Lemma activation_claim a A (Href : ∃ jr, config_activations (configs jr) !! a = Some A)
        N (HN : ∀ j, count a j ≤ N)
        (Hcall : ∀ ch jc, k0 ≤ jc → created ch jc →
          (∃ ceiling, ceiling_of (configs (S jc)) ch = Some ceiling ∧
            rank_lt ceiling (activation_ceiling A)) →
          bounded (frame_id ch)) :
      ∀ m, Acc (lex_lt rank_lt) m → ∀ ch jc, k0 ≤ jc → created ch jc →
        frame_activation ch = a → (N - count a (S jc), frame_rank ch) = m →
        bounded (frame_id ch).
    Proof.
      intros m Hacc. induction Hacc as [m _ IH]. intros ch jc Hk Hcr Ha Hm.
      pose proof Hcr as [Hch Hid].
      apply elem_of_frames in Hch as (t & th & Ht & Hin).
      assert (∀ ch' jc', k0 ≤ jc' → created ch' jc' → frame_activation ch' = a →
        lex_lt rank_lt (N - count a (S jc'), frame_rank ch') (N - count a (S jc), frame_rank ch) →
        bounded (frame_id ch')) as Hself.
      { intros ch' jc' Hk' Hcr' Ha' Hlt.
        apply (IH (N - count a (S jc'), frame_rank ch') ltac:(by rewrite <-Hm) ch' jc');
          [done|done|done|done]. }
      apply (inner a A Href N HN Hcall (count a (S jc)) (frame_rank ch) Hself
        (frame_rank ch) (rank_wf _) ch (S jc) t 0); [done|lia|eauto|done|by left|done|].
      intros j'' w i c _ Hw Hc _ Hcn Hx.
        assert (w ∈ frames (configs j'')) as Hwin by (by apply (stepper_in j'')).
        pose proof (chain_lt j'' w i _ _ Hwin Hc Hx).
        pose proof (step_next _ _ _ _ _ _ _ (Hrun jc)). lia.
    Qed.

    (** Every frame made after [k0], by the ceiling of its activation. *)
    Lemma made_claim :
      ∀ κ, Acc rank_lt κ → ∀ ch jc, k0 ≤ jc → created ch jc →
        ceiling_of (configs (S jc)) ch = Some κ → bounded (frame_id ch).
    Proof.
      intros κ Hacc. induction Hacc as [κ _ IH]. intros ch jc Hk Hcr Hceil.
      unfold ceiling_of in Hceil.
      destruct (config_activations (configs (S jc)) !! frame_activation ch) as [A|] eqn:HA;
        [|done].
      simpl in Hceil. injection Hceil as Hκ.
      set (a := frame_activation ch).
      assert (∃ jr, config_activations (configs jr) !! a = Some A) as Href by eauto.
      apply (nn_bind _ _ (waits_end a (activation_signals A)
        (λ j _ Hw, waits_of_signals a A j (or_intror Href) Hw))).
      intros [M HM].
      assert (∀ ch' jc', k0 ≤ jc' → created ch' jc' →
          (∃ ceiling, ceiling_of (configs (S jc')) ch' = Some ceiling ∧
            rank_lt ceiling (activation_ceiling A)) →
          bounded (frame_id ch')) as Hcall.
      { intros ch' jc' Hk' Hcr' (κ' & Hceil' & Hlt).
        apply (IH κ' ltac:(by rewrite <-Hκ) ch' jc'); [done|done|done]. }
      exact (activation_claim a A Href M (count_bound a M HM) Hcall
        (M - count a (S jc), frame_rank ch) (lex_wf _ rank_wf _) ch jc Hk Hcr eq_refl eq_refl).
    Qed.

    (** Every frame at [k0]. *)
    Lemma present_claim x : x ∈ frames (configs k0) → bounded (frame_id x).
    Proof.
      intros Hx.
      destruct (invariant_ceiling _ _ (invariant_at k0) x Hx) as (κ & Hceil & Hrx).
      unfold ceiling_of in Hceil.
      destruct (config_activations (configs k0) !! frame_activation x) as [A|] eqn:HA; [|done].
      simpl in Hceil. injection Hceil as Hκ.
      set (a := frame_activation x).
      assert (∃ jr, config_activations (configs jr) !! a = Some A) as Href by eauto.
      apply (nn_bind _ _ (waits_end a (activation_signals A)
        (λ j _ Hw, waits_of_signals a A j (or_intror Href) Hw))).
      intros [M HM].
      assert (∀ ch jc, k0 ≤ jc → created ch jc →
          (∃ ceiling, ceiling_of (configs (S jc)) ch = Some ceiling ∧
            rank_lt ceiling (activation_ceiling A)) →
          bounded (frame_id ch)) as Hcall.
      { intros ch jc Hk Hcr (κ' & Hceil' & _). by apply (made_claim κ' (rank_wf κ') ch jc). }
      apply elem_of_frames in Hx as (t & th & Ht & Hin).
      assert (∀ ch jc, k0 ≤ jc → created ch jc → frame_activation ch = a →
        lex_lt rank_lt (M - count a (S jc), frame_rank ch) (M - 0, frame_rank x) →
        bounded (frame_id ch)) as Hself.
      { intros ch jc Hk Hcr Ha _.
        exact (activation_claim a A Href M (count_bound a M HM) Hcall
          _ (lex_wf _ rank_wf (M - count a (S jc), frame_rank ch)) ch jc Hk Hcr Ha eq_refl). }
      apply (inner a A Href M (count_bound a M HM) Hcall 0 (frame_rank x) Hself
        (frame_rank x) (rank_wf _) x k0 t 0); [done|done|eauto|done|by left|lia|].
      intros j'' w i c _ _ _ Hfirst Hcn _. unfold first_new in Hfirst. lia.
    Qed.

    Lemma frames_bounded : ¬¬ ∃ T, ∀ j, T ≤ j → ¬ P j (labels j).1.
    Proof.
      assert (∀ L : list frame, (∀ x, x ∈ L → x ∈ frames (configs k0)) →
        ¬¬ ∃ T, ∀ x, x ∈ L → ∀ j w, T ≤ j → stepper j = Some w →
          descends (frame_id x) w → ¬ P j (labels j).1) as Hall.
      { induction L as [|x L IH]; intros HL.
        - apply nn_return. exists 0. intros x Hx. by apply elem_of_nil in Hx.
        - apply (nn_bind _ _ (IH (λ y Hy, HL y (list_elem_of_further _ _ _ Hy)))).
          intros [T1 HT1].
          apply (nn_bind _ _ (present_claim x (HL x (list_elem_of_here _ _)))).
          intros [T2 HT2]. apply nn_return. exists (max T1 T2).
          intros y Hy j w Hle Hw Hdesc.
          apply elem_of_cons in Hy as [->|Hy].
          + apply (HT2 j w); [lia|done|done].
          + apply (HT1 y Hy j w); [lia|done|done]. }
      apply (nn_bind _ _ (Hall (frames (configs k0)) (λ x Hx, Hx))). intros [T HT].
      apply nn_return. exists (max T k0). intros j Hle.
      destruct (stepper_some j) as [w Hw].
      destruct (descends_some j w ltac:(lia) (stepper_in j w Hw)) as (x & Hx & Hdesc).
      apply (HT x Hx j w); [lia|done|done].
    Qed.
  End relevant.

  Section fair.
    Context (Hfair : fair configs labels) (Hvisible : visible configs labels).

    Definition owes (s j t : nat) : Prop :=
      match config_threads (configs j) !! t with
      | Some th => s ∈ thread_owed th
      | None => False
      end.

    Instance owes_decision s j t : Decision (owes s j t).
    Proof. unfold owes. destruct (config_threads (configs j) !! t); apply _. Qed.

    Lemma levels_stable j1 j2 s l1 l2 :
      config_levels (configs j1) !! s = Some l1 →
      config_levels (configs j2) !! s = Some l2 → l1 = l2.
    Proof.
      intros H1 H2. destruct (decide (j1 ≤ j2)) as [Hle|Hgt].
      - destruct (grows_levels _ _ (grows_at j1 j2 Hle)) as [extra Hext].
        rewrite Hext, (lookup_app_l_Some _ _ _ _ H1) in H2. congruence.
      - destruct (grows_levels _ _ (grows_at j2 j1 ltac:(lia))) as [extra Hext].
        rewrite Hext, (lookup_app_l_Some _ _ _ _ H2) in H1. congruence.
    Qed.

    (** A signal is waited on finitely often, by induction on its level. *)
    Lemma finitely_waited_level :
      ∀ l, Acc level_lt l → ∀ s j, config_levels (configs j) !! s = Some l → finitely_waited s.
    Proof.
      intros l Hacc. induction Hacc as [l _ IH]. intros s j Hs Hnot.
      (* The time [s] is made. *)
      assert (s < length (config_levels (configs j))) as Hsj by (by eapply lookup_lt_Some).
      destruct (least (λ i, s < length (config_levels (configs i))) j Hsj)
        as (k0 & _ & Hk0 & Hbefore).
      assert (∀ i, k0 ≤ i → config_levels (configs i) !! s = Some l) as Hlevel.
      { intros i Hi. destruct (lookup_lt_is_Some_2 (config_levels (configs i)) s) as [l' Hl'].
        - pose proof (grows_levels _ _ (grows_at k0 i Hi)) as Hpre.
          apply prefix_length in Hpre. lia.
        - by rewrite (levels_stable i j s l' l Hl' Hs) in Hl'. }
      (* [s] is never set. *)
      assert (∀ q, s ∉ config_set (configs q)) as Hunset.
      { intros q Hq. apply (Hvisible s q Hq). intros [n Hn]. apply Hnot. by exists n. }
      apply (frames_bounded (owes s) k0).
      - intros i t Hi HP Hlt. unfold owes in HP.
        destruct (config_threads (configs (S i)) !! t) as [th'|] eqn:Ht'; [|done].
        pose proof (Hrun i) as Hstep.
        destruct (step_owed _ _ _ _ _ _ _ _ _ s Hstep Ht' HP)
          as [(th & Ht & Hin)|(Hspawn & Heq & th & Ht & Hin)].
        + apply lookup_lt_is_Some_1. by rewrite (Hlevel i Hi).
        + left. split; [by eapply lookup_lt_Some|]. unfold owes. by rewrite Ht.
        + right. split; [done|]. split; [done|]. unfold owes. by rewrite Ht.
      - intros i s' Hi Hwait HP.
        pose proof (Hrun i) as Hstep. rewrite Hwait in Hstep.
        destruct (step_wait_facts _ _ _ _ _ _ _ Hstep) as (f & fs & owed & Ht & _ & l' & Hl' & Hbelow).
        unfold owes in HP. rewrite Ht in HP.
        apply (IH l' (Hbelow s l HP (Hlevel i Hi)) s' i Hl').
      - intros [T HT].
        set (q := max T k0).
        assert (s < length (config_levels (configs q))) as Hsq
          by (apply lookup_lt_is_Some_1; rewrite Hlevel by lia; done).
        destruct (invariant_owner _ _ (invariant_at q) s Hsq (Hunset q))
          as (t & f & fs & owed & Ht & Hin).
        destruct (Hfair q t ltac:(by exists f, fs, owed)) as (j1 & Hj1 & Hlab1).
        destruct (least (λ i, q ≤ i ∧ (labels i).1 = t) j1 (conj Hj1 Hlab1))
          as (j' & _ & [Hj' Hlab'] & Hleast').
        assert (config_threads (configs j') !! t = config_threads (configs q) !! t) as Hsame.
        { apply thread_until; [done|by eapply lookup_lt_Some|].
          intros i ?? Hi. by apply (Hleast' i). }
        apply (HT j'); [lia|]. rewrite Hlab'. unfold owes. by rewrite Hsame, Ht.
    Qed.

    Lemma finitely_waited_every s : finitely_waited s.
    Proof.
      apply (nn_cases (∃ j l, config_levels (configs j) !! s = Some l)).
      - intros (j & l & Hs). by apply (finitely_waited_level l (level_wf l) s j).
      - intros Hnone. apply nn_return. exists 0. intros j _ Hwait.
        pose proof (Hrun j) as Hstep. rewrite Hwait in Hstep.
        destruct (step_wait_facts _ _ _ _ _ _ _ Hstep) as (f & fs & owed & Ht & _ & l & Hl & _).
        apply Hnone. eauto.
    Qed.
  End fair.

  Theorem no_fair_infinite_run_from :
    fair configs labels → visible configs labels → False.
  Proof.
    intros Hfair Hvisible.
    apply (frames_bounded (λ _ _, True) 0).
    - intros j t _ _ Hlt. destruct (step_length _ _ _ _ _ _ _ _ (Hrun j) Hlt)
        as [Hlt'|[Hspawn Heq]]; [by left|by right].
    - intros j s _ _ _. by apply finitely_waited_every.
    - intros [T HT]. by apply (HT T).
  Qed.
End termination.

(** The theorem: a run of the system in which a turn that waits stays below
    the ceiling of its activation, started from one thread, is finite if it
    is fair and every set signal becomes visible. *)
Theorem no_fair_infinite_run {Level Rank : Type}
    (level_lt : Level → Level → Prop) (rank_lt : Rank → Rank → Prop) :
  well_founded level_lt → well_founded rank_lt →
  (∀ a b d, rank_lt a b → rank_lt b d → rank_lt a d) →
  ∀ ceiling rank configs labels,
    rank_lt rank ceiling →
    configs 0 = initial ceiling rank →
    run level_lt rank_lt rank_lt configs labels →
    fair configs labels → visible configs labels → False.
Proof.
  intros Hlevel Hrank Htrans ceiling rank configs labels Hr Hinit Hrun.
  by apply (no_fair_infinite_run_from level_lt rank_lt Hlevel Hrank Htrans configs labels Hrun
    ceiling rank Hr Hinit).
Qed.

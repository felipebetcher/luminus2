(** What holds at every time of a run of [system.v].

    - The ids of the frames are distinct, below the next id, and fall along
      the chain of a frame and its ancestors.
    - Every frame is below the ceiling of its activation, where a waiting
      turn stays below the ceiling.
    - A signal made and not set is owed by a thread that has not ended.

    Then the facts a proof over a run reads: what only grows (levels,
    activations, set signals, the next id), and what a step of one thread
    leaves alone in another. *)

From stdpp Require Import base list decidable sets.
From luminus.waits Require Import system.
From stdpp Require Import options.

Section runs.
  Context {Level Rank : Type}.
  Context (level_lt : Level → Level → Prop) (rank_lt : Rank → Rank → Prop).
  Context (wait_bound : Rank → Rank → Prop).

  Notation frame := (frame (Rank := Rank)).
  Notation thread := (thread (Rank := Rank)).
  Notation config := (config (Level := Level) (Rank := Rank)).
  Notation step := (step level_lt rank_lt wait_bound).

  Definition stack_frames (ths : list thread) : list frame :=
    concat (map thread_stack ths).

  Definition frames (c : config) : list frame := stack_frames (config_threads c).

  Definition chain (f : frame) : list nat := frame_id f :: frame_ancestors f.

  Definition decreasing (l : list nat) : Prop :=
    ∀ i a b, l !! i = Some a → l !! S i = Some b → b < a.

  Record invariant (c : config) : Prop := {
    invariant_unique : NoDup (frame_id <$> frames c);
    invariant_fresh : ∀ f i, f ∈ frames c → i ∈ chain f → i < config_next_frame c;
    invariant_chain : ∀ f, f ∈ frames c → decreasing (chain f);
    invariant_ceiling : ∀ f, f ∈ frames c →
      ∃ ceiling, ceiling_of c f = Some ceiling ∧ rank_lt (frame_rank f) ceiling;
    invariant_owner : ∀ s, s < length (config_levels c) → s ∉ config_set c →
      ∃ t f fs owed, config_threads c !! t = Some (Thread (f :: fs) owed) ∧ s ∈ owed;
  }.

  (** * The frames of a list of threads *)

  Lemma stack_frames_app ths1 ths2 :
    stack_frames (ths1 ++ ths2) = stack_frames ths1 ++ stack_frames ths2.
  Proof. unfold stack_frames. by rewrite fmap_app, concat_app. Qed.

  Lemma stack_frames_singleton th : stack_frames [th] = thread_stack th.
  Proof. unfold stack_frames. simpl. by rewrite app_nil_r. Qed.

  Lemma stack_frames_permutation ths1 ths2 :
    ths1 ≡ₚ ths2 → stack_frames ths1 ≡ₚ stack_frames ths2.
  Proof.
    unfold stack_frames. induction 1 as [|th ths1 ths2 _ IH|th1 th2 ths|]; simpl.
    - done.
    - by rewrite IH.
    - rewrite !app_assoc. f_equiv. apply Permutation_app_comm.
    - by etrans.
  Qed.

  Lemma stack_frames_delete ths t th :
    ths !! t = Some th →
    stack_frames ths ≡ₚ thread_stack th ++ stack_frames (delete t ths).
  Proof.
    intros Ht. unfold stack_frames.
    change (stack_frames ths ≡ₚ stack_frames (th :: delete t ths)).
    apply stack_frames_permutation. by apply delete_Permutation.
  Qed.

  Lemma delete_insert_same {A} (l : list A) t x :
    t < length l → delete t (<[t := x]> l) = delete t l.
  Proof.
    intros Hlt. rewrite !delete_take_drop, take_insert_ge by lia. rewrite drop_insert_lt by lia. done.
  Qed.

  Lemma stack_frames_insert ths t th th' :
    ths !! t = Some th →
    stack_frames (<[t := th']> ths) ≡ₚ thread_stack th' ++ stack_frames (delete t ths).
  Proof.
    intros Ht. assert (t < length ths) by (by eapply lookup_lt_Some).
    rewrite (stack_frames_delete _ t th') by (by rewrite list_lookup_insert_eq).
    by rewrite delete_insert_same.
  Qed.

  Lemma elem_of_stack_frames f ths :
    f ∈ stack_frames ths ↔ ∃ t th, ths !! t = Some th ∧ f ∈ thread_stack th.
  Proof.
    unfold stack_frames. induction ths as [|th ths IH]; simpl.
    - split; [intros Hf; by apply elem_of_nil in Hf|]. by intros (? & ? & ? & _).
    - rewrite elem_of_app, IH. split.
      + intros [Hf|(t & th' & Ht & Hf)]; [by exists 0, th|by exists (S t), th'].
      + intros ([|t] & th' & Ht & Hf); simpl in Ht; [left; by simplify_eq|right; eauto].
  Qed.

  Lemma elem_of_frames f c :
    f ∈ frames c ↔ ∃ t th, config_threads c !! t = Some th ∧ f ∈ thread_stack th.
  Proof. apply elem_of_stack_frames. Qed.

  Lemma delete_subseteq ths t f :
    f ∈ stack_frames (delete t ths) → f ∈ stack_frames ths.
  Proof.
    rewrite !elem_of_stack_frames. intros (t' & th & Ht' & Hf).
    rewrite list_lookup_delete in Ht'.
    destruct (decide (t' < t)); eauto.
  Qed.

  (** * The invariant holds after every step *)

  Lemma frames_replace (c : config) t th th' :
    config_threads c !! t = Some th →
    stack_frames (<[t := th']> (config_threads c))
      ≡ₚ thread_stack th' ++ stack_frames (delete t (config_threads c)).
  Proof. apply stack_frames_insert. Qed.

  Lemma rest_subseteq (c : config) t f :
    f ∈ stack_frames (delete t (config_threads c)) → f ∈ frames c.
  Proof. apply delete_subseteq. Qed.

  Lemma frames_of_thread (c : config) t th f :
    config_threads c !! t = Some th → f ∈ thread_stack th → f ∈ frames c.
  Proof. intros. apply elem_of_frames. eauto. Qed.

  Lemma ids_rest (c : config) t th :
    config_threads c !! t = Some th →
    frame_id <$> frames c ≡ₚ
      (frame_id <$> thread_stack th) ++ (frame_id <$> stack_frames (delete t (config_threads c))).
  Proof.
    intros Ht. rewrite <-fmap_app. apply fmap_Permutation. by apply stack_frames_delete.
  Qed.

  Lemma with_rank_id (f : frame) r : frame_id (with_rank f r) = frame_id f.
  Proof. done. Qed.

  Lemma lookup_activations (c : config) a x :
    config_activations c !! a = Some x →
    ∀ extra, (config_activations c ++ extra) !! a = Some x.
  Proof. intros Ha extra. by apply lookup_app_l_Some. Qed.

  Lemma frame_id_chain (g : frame) : chain g !! 0 = Some (frame_id g).
  Proof. done. Qed.

  (** The four invariants of frames, after a step that keeps the frames of the
      other threads, keeps a part [kept] of the stack of [t] with their
      chains, and makes at most one frame, [made], a child of the top. *)
  Lemma invariant_frames (c c' : config) t f fs owed made kept :
    invariant c →
    config_threads c !! t = Some (Thread (f :: fs) owed) →
    frames c' ≡ₚ made ++ kept ++ stack_frames (delete t (config_threads c)) →
    (frame_id <$> kept) `sublist_of` (frame_id <$> f :: fs) →
    (∀ g, g ∈ kept → ∃ h, h ∈ f :: fs ∧ chain g = chain h) →
    (∀ g, g ∈ made → chain g = config_next_frame c :: chain f) →
    length made ≤ 1 →
    config_next_frame c' = config_next_frame c + length made →
    config_activations c `prefix_of` config_activations c' →
    (∀ g, g ∈ made ++ kept →
      ∃ ceiling, ceiling_of c' g = Some ceiling ∧ rank_lt (frame_rank g) ceiling) →
    NoDup (frame_id <$> frames c') ∧
    (∀ g i, g ∈ frames c' → i ∈ chain g → i < config_next_frame c') ∧
    (∀ g, g ∈ frames c' → decreasing (chain g)) ∧
    (∀ g, g ∈ frames c' →
      ∃ ceiling, ceiling_of c' g = Some ceiling ∧ rank_lt (frame_rank g) ceiling).
  Proof.
    intros [Hunique Hfresh Hchain Hceiling _] Ht Hframes Hsub Hkept Hmade Hone Hnext Hpre
      Hceil'.
    set (rest := stack_frames (delete t (config_threads c))) in *.
    assert (frames c ≡ₚ (f :: fs) ++ rest) as Hold.
    { unfold frames, rest. by apply (stack_frames_delete _ t (Thread (f :: fs) owed)). }
    assert (∀ g, g ∈ f :: fs → g ∈ frames c) as Hstack.
    { intros g Hg. rewrite Hold. apply elem_of_app. by left. }
    assert (∀ g, g ∈ rest → g ∈ frames c) as Hrest.
    { intros g Hg. rewrite Hold. apply elem_of_app. by right. }
    assert (∀ g, g ∈ frames c' → g ∈ made ∨ (∃ h, h ∈ frames c ∧ chain g = chain h))
      as Hwhere.
    { intros g Hg. rewrite Hframes, !elem_of_app in Hg.
      destruct Hg as [Hg|[Hg|Hg]]; [by left| |right; exists g; split; [by apply Hrest|done]].
      right. destruct (Hkept g Hg) as (h & Hh & Heq). exists h. split; [by apply Hstack|done]. }
    assert (∀ g, g ∈ made → frame_id g = config_next_frame c) as Hmade_id.
    { intros g Hg. pose proof (Hmade g Hg) as Hc. unfold chain in Hc. by injection Hc. }
    assert (∀ g i, g ∈ frames c → i ∈ chain g → i < config_next_frame c) as Hlt by done.
    split; [|split; [|split]].
    - rewrite Hframes, !fmap_app.
      rewrite (ids_rest c t _ Ht) in Hunique. simpl in Hunique.
      apply list.NoDup_cons in Hunique as [Hnotin Hunique].
      assert (NoDup ((frame_id <$> kept) ++ (frame_id <$> rest))) as Hkr.
      { eapply sublist_NoDup; [apply list.NoDup_cons; split; [exact Hnotin|exact Hunique]|].
        rewrite app_comm_cons. apply sublist_app; [exact Hsub|done]. }
      apply list.NoDup_app. split; [|split; [|done]].
      + destruct made as [|g [|]]; simpl in *; [constructor|..|lia].
        apply list.NoDup_cons. split; [set_solver|constructor].
      + intros i Hi Hin. apply list_elem_of_fmap_1 in Hi as (g & -> & Hg).
        rewrite Hmade_id in Hin by done.
        apply elem_of_app in Hin as [Hin|Hin]; apply list_elem_of_fmap_1 in Hin as (h & Heq & Hh).
        * destruct (Hkept h Hh) as (h' & Hh' & Hc).
          assert (frame_id h = frame_id h') as Hid by (unfold chain in Hc; by injection Hc).
          pose proof (Hlt h' (frame_id h') (Hstack h' Hh') (list_elem_of_here _ _)). lia.
        * pose proof (Hlt h (frame_id h) (Hrest h Hh) (list_elem_of_here _ _)). lia.
    - intros g i Hg Hi. rewrite Hnext. destruct (Hwhere g Hg) as [Hm|(h & Hh & Heq)].
      + assert (0 < length made) by (destruct made; [by apply elem_of_nil in Hm|simpl; lia]).
        rewrite (Hmade g Hm) in Hi. apply elem_of_cons in Hi as [->|Hi]; [lia|].
        pose proof (Hlt f i (Hstack f (list_elem_of_here _ _)) Hi). lia.
      + rewrite Heq in Hi. pose proof (Hlt h i Hh Hi). lia.
    - intros g Hg. destruct (Hwhere g Hg) as [Hm|(h & Hh & Heq)].
      + rewrite (Hmade g Hm). intros [|i] x y Hx Hy.
        * simpl in Hx, Hy. injection Hx as <-.
          apply (Hlt f y (Hstack f (list_elem_of_here _ _))).
          rewrite <-(frame_id_chain f) in Hy. by eapply list_elem_of_lookup_2.
        * simpl in Hx, Hy. by apply (Hchain f (Hstack f (list_elem_of_here _ _)) i).
      + rewrite Heq. by apply Hchain.
    - intros g Hg. rewrite Hframes, elem_of_app in Hg. destruct Hg as [Hg|Hg].
      { apply Hceil'. apply elem_of_app. by left. }
      apply elem_of_app in Hg as [Hg|Hg].
      { apply Hceil'. apply elem_of_app. by right. }
      destruct (Hceiling g (Hrest g Hg)) as (ceiling & Hc & Hr). exists ceiling. split; [|done].
      unfold ceiling_of in *. destruct (config_activations c !! frame_activation g) eqn:Ha;
        [|done].
      destruct Hpre as [extra ->]. by rewrite (lookup_app_l_Some _ _ _ _ Ha).
  Qed.

  Lemma invariant_intro (c c' : config) t f fs owed made kept :
    invariant c →
    config_threads c !! t = Some (Thread (f :: fs) owed) →
    frames c' ≡ₚ made ++ kept ++ stack_frames (delete t (config_threads c)) →
    (frame_id <$> kept) `sublist_of` (frame_id <$> f :: fs) →
    (∀ g, g ∈ kept → ∃ h, h ∈ f :: fs ∧ chain g = chain h) →
    (∀ g, g ∈ made → chain g = config_next_frame c :: chain f) →
    length made ≤ 1 →
    config_next_frame c' = config_next_frame c + length made →
    config_activations c `prefix_of` config_activations c' →
    (∀ g, g ∈ made ++ kept →
      ∃ ceiling, ceiling_of c' g = Some ceiling ∧ rank_lt (frame_rank g) ceiling) →
    (∀ s, s < length (config_levels c') → s ∉ config_set c' →
      ∃ t f fs owed, config_threads c' !! t = Some (Thread (f :: fs) owed) ∧ s ∈ owed) →
    invariant c'.
  Proof.
    intros. destruct (invariant_frames c c' t f fs owed made kept) as (? & ? & ? & ?);
      try done.
  Qed.

  (** A signal owed by a thread that has not ended, after its thread is
      replaced by one that still owes it and has not ended, or after another
      thread is replaced. *)
  Lemma owner_insert (ths : list thread) t th' s :
    (∀ f fs owed, ths !! t = Some (Thread (f :: fs) owed) → s ∈ owed →
      s ∈ thread_owed th' ∧ thread_stack th' ≠ []) →
    t < length ths →
    (∃ t'' f fs owed, ths !! t'' = Some (Thread (f :: fs) owed) ∧ s ∈ owed) →
    ∃ t'' f fs owed, <[t := th']> ths !! t'' = Some (Thread (f :: fs) owed) ∧ s ∈ owed.
  Proof.
    intros Hkeep Hlt (t'' & f & fs & owed & Ht'' & Hs).
    destruct (decide (t'' = t)) as [->|Hne].
    - destruct (Hkeep _ _ _ Ht'' Hs) as [Hs' Hne].
      destruct th' as [[|f' fs'] owed']; simpl in *; [done|].
      exists t, f', fs', owed'. by rewrite list_lookup_insert_eq.
    - exists t'', f, fs, owed. by rewrite list_lookup_insert_ne.
  Qed.

  Lemma owner_app (ths extra : list thread) s :
    (∃ t'' f fs owed, ths !! t'' = Some (Thread (f :: fs) owed) ∧ s ∈ owed) →
    ∃ t'' f fs owed, (ths ++ extra) !! t'' = Some (Thread (f :: fs) owed) ∧ s ∈ owed.
  Proof.
    intros (t'' & f & fs & owed & Ht'' & Hs). exists t'', f, fs, owed.
    split; [by apply lookup_app_l_Some|done].
  Qed.

  Lemma invariant_step (c c' : config) t k :
    (∀ a b d, rank_lt a b → rank_lt b d → rank_lt a d) →
    (∀ ceiling r, wait_bound r ceiling → rank_lt r ceiling) →
    invariant c → step c t k c' → invariant c'.
  Proof.
    intros Htrans Hbound Hinv Hstep.
    pose proof Hinv as [Hunique Hfresh Hchain Hceiling Howner].
    inversion Hstep as
      [c0 t0 f fs owed r Ht Hr
      |c0 t0 f fs owed signals rest r Ht Hrest Hr Hsignals a
      |c0 t0 f fs owed rest r Ht Hrest Hr
      |c0 t0 f fs owed s ceiling rest r Ht Hceil Hs Hbelow Hrest Hr
      |c0 t0 f fs owed given rest r Ht Hgiven Hrest Hr a
      |c0 t0 f fs owed l rest Ht Hrest
      |c0 t0 f fs owed s rest Ht Hs Hrest
      |c0 t0 f fs owed Ht Hend]; subst.
    all: assert (t < length (config_threads c)) as Hlen by (by eapply lookup_lt_Some).
    all: assert (f ∈ frames c) as Hf by (eapply frames_of_thread; [exact Ht|left]).
    all: destruct (Hceiling f Hf) as (cf & Hcf & Hrf).
    all: assert (∀ g, g ∈ fs → g ∈ frames c) as Hfs
      by (intros g Hg; eapply frames_of_thread; [exact Ht|by right]).
    all: set (rest_frames := stack_frames (delete t (config_threads c))).
    (* The cases whose frames are [with_rank f _ :: fs] and whose activations
       do not change. *)
    all: assert (∀ r', rank_lt r' (frame_rank f) → ∀ c'' : config,
        config_activations c `prefix_of` config_activations c'' →
        ∀ g, g ∈ with_rank f r' :: fs →
        ∃ ceiling, ceiling_of c'' g = Some ceiling ∧ rank_lt (frame_rank g) ceiling) as Hsame.
    all: try (intros r' Hr' c'' [extra Hacts] g Hg; unfold ceiling_of; rewrite Hacts;
      apply elem_of_cons in Hg as [->|Hg];
      [ exists cf; split; [|by eapply Htrans];
        unfold ceiling_of in Hcf; simpl;
        destruct (config_activations c !! frame_activation f) eqn:Ha; [|done];
        by rewrite (lookup_app_l_Some _ _ _ _ Ha)
      | destruct (Hceiling g (Hfs g Hg)) as (cg & Hcg & Hrg); exists cg; split; [|done];
        unfold ceiling_of in Hcg;
        destruct (config_activations c !! frame_activation g) eqn:Ha; [|done];
        by rewrite (lookup_app_l_Some _ _ _ _ Ha) ]).
    all: assert (∀ (g : Rank), (frame_id <$> with_rank f g :: fs) = frame_id <$> f :: fs)
      as Hids by done.
    all: assert (∀ r' g, g ∈ with_rank f r' :: fs → ∃ h, h ∈ f :: fs ∧ chain g = chain h)
      as Hkept by (intros r' g Hg; apply elem_of_cons in Hg as [->|Hg];
        [exists f; split; [left|done]|exists g; split; [by right|done]]).
    all: assert (∀ owed' stack', stack' ≠ [] →
      ∀ s, (s ∈ owed → s ∈ owed') → s < length (config_levels c) → s ∉ config_set c →
      ∃ t'' f'' fs'' owed'', <[t := Thread stack' owed']> (config_threads c) !! t'' =
        Some (Thread (f'' :: fs'') owed'') ∧ s ∈ owed'') as Hown.
    all: try (intros owed' stack' Hne s0 Hsub Hs0 Hunset; apply owner_insert; [|done|by apply Howner];
      intros ??? Ht' Hs'; rewrite Ht in Ht'; injection Ht' as -> -> ->; simpl; auto; fail).
    - (* Local *)
      apply (invariant_intro c _ t f fs owed [] (with_rank f r :: fs));
        [done|done| | | | | | | | | ].
      + apply (stack_frames_insert _ t _ (Thread (with_rank f r :: fs) owed) Ht).
      + rewrite Hids. reflexivity.
      + apply Hkept.
      + intros g Hg. by apply elem_of_nil in Hg.
      + simpl. lia.
      + simpl. lia.
      + reflexivity.
      + by apply (Hsame r Hr).
      + intros s Hs Hunset. apply Hown; [done|done|done|done].
    - (* Call *)
      apply (invariant_intro c _ t f fs owed [child c f a r] (with_rank f rest :: fs));
        [done|done| | | | | | | | | ].
      + unfold frames, taken, replace. cbn [config_threads].
        rewrite (stack_frames_insert _ t _ _ Ht). simpl. reflexivity.
      + rewrite Hids. reflexivity.
      + apply Hkept.
      + intros g Hg. apply list_elem_of_singleton in Hg as ->. done.
      + simpl. lia.
      + simpl. lia.
      + by exists [Activation signals (frame_rank f)].
      + intros g Hg. apply elem_of_cons in Hg as [->|Hg].
        * exists (frame_rank f). split; [|done]. unfold ceiling_of. simpl.
          by rewrite lookup_app_r, Nat.sub_diag by lia.
        * apply (Hsame rest Hrest); [|done]. by exists [Activation signals (frame_rank f)].
      + intros s Hs Hunset. apply Hown; [done|done|done|done].
    - (* SelfCall *)
      apply (invariant_intro c _ t f fs owed [child c f (frame_activation f) r]
        (with_rank f rest :: fs)); [done|done| | | | | | | | | ].
      + unfold frames, taken, replace. cbn [config_threads].
        rewrite (stack_frames_insert _ t _ _ Ht). simpl. reflexivity.
      + rewrite Hids. reflexivity.
      + apply Hkept.
      + intros g Hg. apply list_elem_of_singleton in Hg as ->. done.
      + simpl. lia.
      + simpl. lia.
      + reflexivity.
      + intros g Hg. apply elem_of_cons in Hg as [->|Hg].
        * exists cf. split; [done|by eapply Htrans].
        * by apply (Hsame rest Hrest).
      + intros s Hs Hunset. apply Hown; [done|done|done|done].
    - (* Wait *)
      apply (invariant_intro c _ t f fs owed [child c f (frame_activation f) r]
        (with_rank f rest :: fs)); [done|done| | | | | | | | | ].
      + unfold frames, taken, replace. cbn [config_threads].
        rewrite (stack_frames_insert _ t _ _ Ht). simpl. reflexivity.
      + rewrite Hids. reflexivity.
      + apply Hkept.
      + intros g Hg. apply list_elem_of_singleton in Hg as ->. done.
      + simpl. lia.
      + simpl. lia.
      + reflexivity.
      + intros g Hg. apply elem_of_cons in Hg as [->|Hg].
        * exists ceiling. split; [done|]. by apply Hbound.
        * by apply (Hsame rest Hrest).
      + intros s0 Hs0 Hunset. apply Hown; [done|done|done|done].
    - (* Spawn *)
      apply (invariant_intro c _ t f fs owed [child c f a r] (with_rank f rest :: fs));
        [done|done| | | | | | | | | ].
      + unfold frames. cbn [config_threads]. rewrite stack_frames_app.
        rewrite (stack_frames_insert _ t _ _ Ht).
        rewrite stack_frames_singleton. simpl.
        rewrite app_comm_cons. apply (Permutation_app_comm _ [_]).
      + rewrite Hids. reflexivity.
      + apply Hkept.
      + intros g Hg. apply list_elem_of_singleton in Hg as ->. done.
      + simpl. lia.
      + simpl. lia.
      + by exists [Activation [] (frame_rank f)].
      + intros g Hg. apply elem_of_cons in Hg as [->|Hg].
        * exists (frame_rank f). split; [|done]. unfold ceiling_of. simpl.
          by rewrite lookup_app_r, Nat.sub_diag by lia.
        * apply (Hsame rest Hrest); [|done]. by exists [Activation [] (frame_rank f)].
      + intros s Hs Hunset. simpl in *.
        destruct (decide (s ∈ given)) as [Hg|Hg].
        * destruct (Howner s Hs Hunset) as (t'' & f'' & fs'' & owed'' & Ht'' & Hs'').
          exists (length (config_threads c)), (child c f a r), [], given.
          rewrite lookup_app_r by (by rewrite length_insert).
          by rewrite length_insert, Nat.sub_diag.
        * apply owner_app. apply Hown; [done| |done|done].
          intros Hs'. by apply list_elem_of_filter.
    - (* Make *)
      apply (invariant_intro c _ t f fs owed [] (with_rank f rest :: fs));
        [done|done| | | | | | | | | ].
      + unfold frames. cbn [config_threads].
        apply (stack_frames_insert _ t _ (Thread (with_rank f rest :: fs) _) Ht).
      + rewrite Hids. reflexivity.
      + apply Hkept.
      + intros g Hg. by apply elem_of_nil in Hg.
      + simpl. lia.
      + simpl. lia.
      + reflexivity.
      + by apply (Hsame rest Hrest).
      + intros s Hs Hunset. simpl in *. rewrite length_app in Hs. simpl in Hs.
        destruct (decide (s = length (config_levels c))) as [->|Hne].
        * exists t, (with_rank f rest), fs, (length (config_levels c) :: owed).
          rewrite list_lookup_insert_eq by done. split; [done|left].
        * apply Hown; [done| |lia|done]. intros Hs'. by right.
    - (* SetSignal *)
      apply (invariant_intro c _ t f fs owed [] (with_rank f rest :: fs));
        [done|done| | | | | | | | | ].
      + unfold frames. cbn [config_threads].
        apply (stack_frames_insert _ t _ (Thread (with_rank f rest :: fs) _) Ht).
      + rewrite Hids. reflexivity.
      + apply Hkept.
      + intros g Hg. by apply elem_of_nil in Hg.
      + simpl. lia.
      + simpl. lia.
      + reflexivity.
      + by apply (Hsame rest Hrest).
      + intros s0 Hs0 Hunset. simpl in *. apply not_elem_of_cons in Hunset as [Hne Hunset].
        apply Hown; [done| |done|done]. intros Hs'. by apply list_elem_of_filter.
    - (* Return *)
      apply (invariant_intro c _ t f fs owed [] fs); [done|done| | | | | | | | | ].
      + unfold frames, replace. cbn [config_threads].
        apply (stack_frames_insert _ t _ (Thread fs owed) Ht).
      + simpl. by apply sublist_cons.
      + intros g Hg. exists g. split; [by right|done].
      + intros g Hg. by apply elem_of_nil in Hg.
      + simpl. lia.
      + simpl. lia.
      + reflexivity.
      + intros g Hg. by apply Hceiling, Hfs.
      + intros s Hs Hunset. apply owner_insert; [|done|by apply Howner].
        intros ??? Ht' Hs'. rewrite Ht in Ht'. injection Ht' as -> -> ->. simpl.
        split; [done|]. intros ->. specialize (Hend eq_refl). subst. by apply elem_of_nil in Hs'.
  Qed.

  Lemma invariant_initial (ceiling rank : Rank) :
    rank_lt rank ceiling → invariant (initial ceiling rank).
  Proof.
    intros Hr. constructor; unfold frames, stack_frames; simpl.
    - constructor; [set_solver|constructor].
    - intros g i Hg Hi. apply elem_of_cons in Hg as [->|Hg]; [|by apply elem_of_nil in Hg].
      unfold chain in Hi. simpl in Hi.
      apply elem_of_cons in Hi as [->|Hi]; [lia|by apply elem_of_nil in Hi].
    - intros g Hg. apply elem_of_cons in Hg as [->|Hg]; [|by apply elem_of_nil in Hg].
      intros [|i] a b Ha Hb; unfold chain in *; simpl in *; done.
    - intros g Hg. apply elem_of_cons in Hg as [->|Hg]; [|by apply elem_of_nil in Hg].
      by exists ceiling.
    - intros s Hs. simpl in Hs. lia.
  Qed.

  (** * What a step changes *)

  (** The top frame of the thread that steps. *)
  Definition top (c : config) (t : nat) : option frame :=
    config_threads c !! t ≫= λ th, head (thread_stack th).

  Lemma step_top (c c' : config) t k :
    step c t k c' → ∃ f fs owed, config_threads c !! t = Some (Thread (f :: fs) owed).
  Proof. intros Hstep. inversion Hstep; subst; eauto. Qed.

  (** What only grows. *)
  Record grows (c c' : config) : Prop := {
    grows_levels : config_levels c `prefix_of` config_levels c';
    grows_activations : config_activations c `prefix_of` config_activations c';
    grows_set : ∀ s, s ∈ config_set c → s ∈ config_set c';
    grows_next : config_next_frame c ≤ config_next_frame c';
    grows_threads : length (config_threads c) ≤ length (config_threads c');
  }.

  Lemma grows_refl c : grows c c.
  Proof. constructor; try done. Qed.

  Lemma grows_trans c1 c2 c3 : grows c1 c2 → grows c2 c3 → grows c1 c3.
  Proof.
    intros [] []. constructor; try (by etrans); auto; lia.
  Qed.

  Lemma grows_step (c c' : config) t k : step c t k c' → grows c c'.
  Proof.
    intros Hstep. inversion Hstep; subst; constructor; simpl;
      rewrite ?length_app, ?length_insert; simpl;
      try done; try lia; try (by eexists); try (intros; by right).
  Qed.

  (** A thread other than the one that steps keeps its stack and what it
      owes. *)
  Lemma step_other (c c' : config) t k t' :
    step c t k c' → t' ≠ t → t' < length (config_threads c) →
    config_threads c' !! t' = config_threads c !! t'.
  Proof.
    intros Hstep Hne Hlt. inversion Hstep; subst; simpl;
      rewrite ?lookup_app_l by (by rewrite length_insert);
      by rewrite list_lookup_insert_ne.
  Qed.

  (** Every frame after a step was there before with the same chain and
      activation, or is the one frame the step made: it has the next id and
      is a child of the top. *)
  Lemma step_frames (c c' : config) t k g :
    step c t k c' → g ∈ frames c' →
    (∃ h, h ∈ frames c ∧ frame_id g = frame_id h ∧ frame_ancestors g = frame_ancestors h ∧
      frame_activation g = frame_activation h) ∨
    (∃ f, top c t = Some f ∧ frame_id g = config_next_frame c ∧
      frame_ancestors g = chain f ∧ config_next_frame c' = S (config_next_frame c)).
  Proof.
    intros Hstep Hg.
    inversion Hstep as
      [c0 t0 f fs owed r Ht Hr
      |c0 t0 f fs owed signals rest r Ht Hrest Hr Hsignals a
      |c0 t0 f fs owed rest r Ht Hrest Hr
      |c0 t0 f fs owed s ceiling rest r Ht Hceil Hs Hbelow Hrest Hr
      |c0 t0 f fs owed given rest r Ht Hgiven Hrest Hr a
      |c0 t0 f fs owed l rest Ht Hrest
      |c0 t0 f fs owed s rest Ht Hs Hrest
      |c0 t0 f fs owed Ht Hend]; subst.
    all: assert (top c t = Some f) as Htop by (unfold top; by rewrite Ht).
    all: assert (∀ h, h ∈ f :: fs → h ∈ frames c) as Hin
      by (intros h Hh; eapply frames_of_thread; [exact Ht|done]).
    all: assert (∀ h, h ∈ stack_frames (delete t (config_threads c)) → h ∈ frames c)
      as Hrest_in by (intros h; apply delete_subseteq).
    all: unfold frames in Hg; cbn [config_threads taken replace] in Hg.
    all: try rewrite stack_frames_app, stack_frames_singleton in Hg.
    all: try (apply elem_of_app in Hg as [Hg|Hg]; [|
      apply list_elem_of_singleton in Hg as ->; right; by exists f]).
    all: rewrite (stack_frames_insert _ t _ _ Ht) in Hg; simpl in Hg.
    all: repeat match goal with
      | H : _ ∈ _ :: _ |- _ => apply elem_of_cons in H as [->|H]
      | H : _ ∈ _ ++ _ |- _ => apply elem_of_app in H as [H|H]
      end.
    all: try (right; by exists f).
    all: try (left; exists f; split; [apply Hin; left|done]).
    all: left; exists g; split; [|done].
    all: try (apply Hin; by right).
    all: by apply Hrest_in.
  Qed.

  (** A frame that is not the top of the thread that steps is there after
      the step, unchanged. *)
  Lemma step_keeps (c c' : config) t k t' g :
    invariant c → step c t k c' →
    (∃ th, config_threads c !! t' = Some th ∧ g ∈ thread_stack th) →
    (∀ f, top c t = Some f → frame_id f ≠ frame_id g) →
    ∃ th, config_threads c' !! t' = Some th ∧ g ∈ thread_stack th.
  Proof.
    intros Hinv Hstep (th & Ht' & Hg) Hnot.
    assert (t' < length (config_threads c)) by (by eapply lookup_lt_Some).
    destruct (decide (t' = t)) as [->|Hne].
    - inversion Hstep as
        [c0 t0 f fs owed r Ht Hr
        |c0 t0 f fs owed signals rest r Ht Hrest Hr Hsignals a
        |c0 t0 f fs owed rest r Ht Hrest Hr
        |c0 t0 f fs owed s ceiling rest r Ht Hceil Hs Hbelow Hrest Hr
        |c0 t0 f fs owed given rest r Ht Hgiven Hrest Hr a
        |c0 t0 f fs owed l rest Ht Hrest
        |c0 t0 f fs owed s rest Ht Hs Hrest
        |c0 t0 f fs owed Ht Hend]; subst.
      all: rewrite Ht in Ht'; injection Ht' as <-; simpl in Hg.
      all: specialize (Hnot f); unfold top in Hnot; rewrite Ht in Hnot;
        specialize (Hnot eq_refl).
      all: apply elem_of_cons in Hg as [->|Hg]; [done|].
      all: eexists; split; [cbn [config_threads taken replace];
        rewrite ?lookup_app_l by (by rewrite length_insert);
        by rewrite list_lookup_insert_eq|].
      all: simpl; set_solver.
    - exists th. split; [|done]. by rewrite (step_other c c' t k t').
  Qed.

  (** [step_frames] with the thread of each frame. *)
  Lemma step_frames_thread (c c' : config) t k t'' th' g :
    step c t k c' → config_threads c' !! t'' = Some th' → g ∈ thread_stack th' →
    (∃ th h, config_threads c !! t'' = Some th ∧ h ∈ thread_stack th ∧ chain h = chain g) ∨
    (frame_id g = config_next_frame c ∧
      (t'' = t ∨ (k = Spawn ∧ t'' = length (config_threads c))) ∧
      ∃ f, top c t = Some f ∧ frame_ancestors g = chain f).
  Proof.
    intros Hstep Ht'' Hg.
    inversion Hstep as
      [c0 t0 f fs owed r Ht Hr
      |c0 t0 f fs owed signals rest r Ht Hrest Hr Hsignals a
      |c0 t0 f fs owed rest r Ht Hrest Hr
      |c0 t0 f fs owed s ceiling rest r Ht Hceil Hs Hbelow Hrest Hr
      |c0 t0 f fs owed given rest r Ht Hgiven Hrest Hr a
      |c0 t0 f fs owed l rest Ht Hrest
      |c0 t0 f fs owed s rest Ht Hs Hrest
      |c0 t0 f fs owed Ht Hend]; subst.
    all: assert (top c t = Some f) as Htop by (unfold top; by rewrite Ht).
    all: assert (t < length (config_threads c)) as Hlen by (by eapply lookup_lt_Some).
    all: cbn [config_threads taken replace] in Ht''.
    (* Spawn: the new thread. *)
    all: try (destruct (decide (t'' < length (config_threads c))) as [Hlt|Hge];
      [rewrite lookup_app_l in Ht'' by (by rewrite length_insert)|
       rewrite lookup_app_r in Ht'' by (rewrite length_insert; lia);
       rewrite length_insert in Ht'';
       destruct (t'' - length (config_threads c)) as [|n] eqn:Hn; simpl in Ht'';
       [injection Ht'' as <-; simpl in Hg; apply list_elem_of_singleton in Hg as ->;
        right; split; [done|]; split; [right; split; [done|lia]|]; by exists f
       |by rewrite lookup_nil in Ht'']]).
    all: destruct (decide (t'' = t)) as [->|Hne];
      [rewrite list_lookup_insert_eq in Ht'' by done; injection Ht'' as <-; simpl in Hg
      |rewrite list_lookup_insert_ne in Ht'' by done;
       left; exists th', g; split; [done|split; [done|done]]].
    all: repeat match goal with
      | H : _ ∈ _ :: _ |- _ => apply elem_of_cons in H as [->|H]
      end.
    all: try (right; split; [done|]; split; [by left|]; by exists f).
    all: left; exists (Thread (f :: fs) owed).
    all: try (exists f; split; [done|split; [left|done]]).
    all: exists g; split; [done|split; [by right|done]].
  Qed.

  (** A step makes at most one frame. *)
  Lemma step_next (c c' : config) t k :
    step c t k c' → config_next_frame c' ≤ S (config_next_frame c).
  Proof. intros Hstep. inversion Hstep; subst; simpl; lia. Qed.

  (** What a wait reads. *)
  Lemma step_wait_facts (c c' : config) t s :
    step c t (Wait s) c' →
    ∃ f fs owed, config_threads c !! t = Some (Thread (f :: fs) owed) ∧
      s ∈ signals_of c f ∧ below level_lt c s owed.
  Proof. intros Hstep. inversion Hstep; subst. eauto 10. Qed.

  (** A thread owes a signal made before the step only if it owed it before,
      or was spawned by a thread that owed it. *)
  Lemma step_owed (c c' : config) t k t'' th' s :
    step c t k c' → config_threads c' !! t'' = Some th' → s ∈ thread_owed th' →
    s < length (config_levels c) →
    (∃ th, config_threads c !! t'' = Some th ∧ s ∈ thread_owed th) ∨
    (k = Spawn ∧ t'' = length (config_threads c) ∧
      ∃ th, config_threads c !! t = Some th ∧ s ∈ thread_owed th).
  Proof.
    intros Hstep Ht'' Hs Hlt.
    inversion Hstep as
      [c0 t0 f fs owed r Ht Hr
      |c0 t0 f fs owed signals rest r Ht Hrest Hr Hsignals a
      |c0 t0 f fs owed rest r Ht Hrest Hr
      |c0 t0 f fs owed s' ceiling rest r Ht Hceil Hs' Hbelow Hrest Hr
      |c0 t0 f fs owed given rest r Ht Hgiven Hrest Hr a
      |c0 t0 f fs owed l rest Ht Hrest
      |c0 t0 f fs owed s' rest Ht Hs' Hrest
      |c0 t0 f fs owed Ht Hend]; subst.
    all: assert (t < length (config_threads c)) as Hlen by (by eapply lookup_lt_Some).
    all: cbn [config_threads taken replace] in Ht''.
    all: try (destruct (decide (t'' < length (config_threads c))) as [Hlt'|Hge];
      [rewrite lookup_app_l in Ht'' by (by rewrite length_insert)|
       rewrite lookup_app_r in Ht'' by (rewrite length_insert; lia);
       rewrite length_insert in Ht'';
       destruct (t'' - length (config_threads c)) as [|n] eqn:Hn; simpl in Ht'';
       [injection Ht'' as <-; simpl in Hs; right; split; [done|]; split; [lia|];
        eexists; split; [exact Ht|]; simpl; set_solver
       |by rewrite lookup_nil in Ht'']]).
    all: destruct (decide (t'' = t)) as [->|Hne];
      [rewrite list_lookup_insert_eq in Ht'' by done; injection Ht'' as <-; simpl in Hs
      |rewrite list_lookup_insert_ne in Ht'' by done; left; by exists th'].
    all: left; eexists; split; [exact Ht|]; simpl.
    all: try done.
    all: try (by apply list_elem_of_filter in Hs as [_ Hs]).
    all: apply elem_of_cons in Hs as [->|Hs]; [lia|done].
  Qed.

  (** A thread is new after a step only where the step spawned it. *)
  Lemma step_length (c c' : config) t k t'' :
    step c t k c' → t'' < length (config_threads c') →
    t'' < length (config_threads c) ∨ (k = Spawn ∧ t'' = length (config_threads c)).
  Proof.
    intros Hstep Hlt. inversion Hstep; subst.
    all: cbn [config_threads taken replace] in Hlt.
    all: rewrite ?length_app, ?length_insert in Hlt; simpl in Hlt.
    all: destruct (decide (t'' < length (config_threads c))); [by left|].
    all: try lia.
    all: right; split; [done|lia].
  Qed.
End runs.

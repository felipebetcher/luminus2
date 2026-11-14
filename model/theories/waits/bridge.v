(** A run of the machine of [machine.v] is a run of [system.v], so a fair run
    of it is finite.

    - [weight] goes down at every step of a thread but a ghost one, so
      between two ghost steps a thread takes finitely many steps.
    - The ghost steps, in order, are a run of [system.v]: each is a step of
      [system.v] by the thread of its [Runs], and nothing else changes the
      ghost state.
    - A thread of [system.v] that has a frame is a thread of the machine that
      is not a value, so a fair run of the machine has a fair run of
      [system.v] in it, which [termination.v] refutes.

    The ghost steps are found with [constructive_indefinite_ground_description_nat]
    of Rocq's library, which needs no axiom: each is known to come by the
    fairness of the run. *)

From stdpp Require Import base list decidable sets.
From iris.program_logic Require Import language ectx_language ectxi_language.
From Stdlib Require Import Logic.ConstructiveEpsilon.
From luminus.gpfsl.lang Require Import lang.
From luminus.waits Require Import system runs termination machine.
From stdpp Require Import options.
Local Open Scope nat_scope.
(** A lemma of a section takes the hypotheses of the section it uses. *)
Unset Default Proof Using.

(** * Programs and their weight *)

Definition is_rec (e : expr) : bool := match e with Rec _ _ _ => true | _ => false end.

Lemma value_shape e v : to_val e = Some v → program e ∧ weight e = 0.
Proof. intros <-%of_to_val. by destruct v. Qed.

Lemma sum_list_le_elem (l : list nat) x : x ∈ l → x ≤ sum_list l.
Proof.
  induction l as [|y l IH]; [by intros ?%elem_of_nil|].
  intros [->|Hx]%elem_of_cons; simpl; [lia|]. specialize (IH Hx). lia.
Qed.

(** [simpl] unfolds [fmap] to its instance; this folds it back. *)
Lemma list_fmap_fmap {A B} (f : A → B) (l : list A) : list_fmap A B f l = f <$> l.
Proof. done. Qed.

Lemma sum_list_app (l k : list nat) : sum_list (l ++ k) = sum_list l + sum_list k.
Proof. induction l as [|x l IH]; simpl; [done|]. rewrite IH. lia. Qed.

(** Substituting a value keeps a program and its weight. *)
Lemma subst_program x es e :
  program es → weight es = 0 →
  program e → program (subst x es e) ∧ weight (subst x es e) = weight e.
Proof.
  intros Hp Hw. revert e. fix FIX 1.
  intros [y|f xl e|h el|l|op e|op e1 e2| |e el|e|o e|o e1 e2|e0 e1 e2 orf or ow
         | | | |a e|e1 e2|w op e1 e2 or ow|k w e0 e1 e2| |e0 e1 e2|g c el|t e];
    simpl; rewrite ?andb_True; intros Hprog; try done.
  - by case_bool_decide.
  - (* App: the function is written where it is. *)
    destruct h as [ |f xl body| | | | | | | | | | | | | | | | | | | | | ]; try (destruct Hprog as [[] _]). simpl in *.
    destruct Hprog as [Hb Hel].
    assert (program (if bool_decide (BNamed x ≠ f ∧ BNamed x ∉ xl) then subst x es body
      else body) ∧ weight (if bool_decide (BNamed x ≠ f ∧ BNamed x ∉ xl) then subst x es body
      else body) = weight body) as [Hb' ->] by (case_bool_decide; [by apply FIX|done]).
    assert (forallb program (map (subst x es) el) ∧
      sum_list (weight <$> map (subst x es) el) = sum_list (weight <$> el)) as [Hel' ->].
    { clear -FIX Hel. induction el as [|e' el IH]; [done|]. simpl in *.
      apply andb_True in Hel as [He' Hel]. destruct (FIX e' He') as [Hp' Hw'].
      destruct (IH Hel) as [Hq Hs]. split; [by apply andb_True|]. simpl. rewrite Hw'.
      f_equal. exact Hs. }
    split; [split; [exact Hb'|exact Hel']|done].
  - destruct (FIX e Hprog) as [? ->]. done.
  - destruct Hprog as [He1 He2]. destruct (FIX e1 He1) as [? ->], (FIX e2 He2) as [? ->].
    done.
  - destruct Hprog as [He Hel]. destruct (FIX e He) as [? ->].
    assert (forallb program (map (subst x es) el) ∧
      sum_list (weight <$> map (subst x es) el) = sum_list (weight <$> el)) as [? ->].
    { clear -FIX Hel. induction el as [|e' el IH]; [done|]. simpl in *.
      apply andb_True in Hel as [He' Hel]. destruct (FIX e' He') as [Hp' Hw'].
      destruct (IH Hel) as [Hq Hs]. split; [by apply andb_True|]. simpl. rewrite Hw'.
      f_equal. exact Hs. }
    done.
  - destruct (FIX e Hprog) as [? ->]. done.
  - destruct Hprog as [He1 He2]. destruct (FIX e1 He1) as [? ->], (FIX e2 He2) as [? ->].
    done.
  - destruct Hprog as [[He0 He1] He2]. destruct (FIX e0 He0) as [? ->],
      (FIX e1 He1) as [? ->], (FIX e2 He2) as [? ->]. done.
  - destruct (FIX e Hprog) as [? ->]. done.
  - destruct Hprog as [He1 He2]. destruct (FIX e1 He1) as [? ->], (FIX e2 He2) as [? ->].
    done.
  - destruct Hprog as [He1 He2]. destruct (FIX e1 He1) as [? ->], (FIX e2 He2) as [? ->].
    done.
  - destruct Hprog as [[He0 He1] He2]. destruct (FIX e0 He0) as [? ->],
      (FIX e1 He1) as [? ->], (FIX e2 He2) as [? ->]. done.
  - destruct Hprog as [[He0 He1] He2]. destruct (FIX e0 He0) as [? ->],
      (FIX e1 He1) as [? ->], (FIX e2 He2) as [? ->]. done.
  - assert (forallb program (map (subst x es) el) ∧
      sum_list (weight <$> map (subst x es) el) = sum_list (weight <$> el)) as [? ->].
    { clear -FIX Hprog. induction el as [|e' el IH]; [done|]. simpl in *.
      apply andb_True in Hprog as [He' Hprog]. destruct (FIX e' He') as [Hp' Hw'].
      destruct (IH Hprog) as [Hq Hs]. split; [by apply andb_True|]. simpl. rewrite Hw'.
      f_equal. exact Hs. }
    done.
Qed.

Lemma subst_l_program xl esl e e' :
  Forall (λ es, program es ∧ weight es = 0) esl →
  subst_l xl esl e = Some e' → program e → program e' ∧ weight e' = weight e.
Proof.
  revert esl e'. induction xl as [|x xl IH]; intros [|es esl] e' Hes Hsub He;
    simpl in Hsub; try done.
  - by injection Hsub as <-.
  - destruct (subst_l xl esl e) as [e0|] eqn:H0; [|done]. simpl in Hsub. injection Hsub as <-.
    apply Forall_cons in Hes as [[Hp Hw] Hes].
    destruct (IH esl e0 Hes H0 He) as [Hp0 Hw0].
    destruct x as [|x]; simpl; [done|].
    destruct (subst_program x es e0 Hp Hw Hp0) as [? ->]. done.
Qed.

Lemma fill_item_not_rec Ki x : is_rec (fill_item Ki x) = false.
Proof. by destruct Ki. Qed.

Lemma fill_not_rec K x : K ≠ [] → is_rec (fill K x) = false.
Proof.
  intros HK. destruct (exists_last HK) as (K' & Ki & ->).
  unfold fill. rewrite foldl_app. simpl. apply fill_item_not_rec.
Qed.

Lemma fill_item_program Ki x :
  program (fill_item Ki x) → is_rec x = false →
  program x ∧ (∀ x', program x' → program (fill_item Ki x')) ∧
  ∃ w, ∀ x', weight (fill_item Ki x') = w + weight x'.
Proof.
  intros Hp Hx. destruct Ki as [op|op e2|op v1|el|v vl el|o|o e2|o v1|orf or ow e1 e2
    |orf or ow v0 e2|orf or ow v0 v1|a|e2|v1|el|w op or ow e2|w op or ow v1|t];
    simpl in *; rewrite ?andb_True in Hp.
  - split; [done|]. split; [done|]. exists 1. intros x'. simpl. lia.
  - destruct Hp as [Hx' He2]. split; [done|]. split; [intros; by apply andb_True|].
    exists (S (weight e2)). intros x'. simpl. lia.
  - destruct Hp as [Hv Hx']. split; [done|]. split; [intros; by apply andb_True|].
    exists (S (weight (of_val v1))). intros x'. simpl. lia.
  - destruct x; simpl in *; try done; by destruct Hp as [[] _].
  - destruct v as [l|f xl body Hc]; simpl in Hp; [by destruct Hp|].
    destruct Hp as [Hb Hel]. rewrite forallb_app in Hel. simpl in Hel.
    rewrite !andb_True in Hel. destruct Hel as [Hvl [Hx' Hel]].
    split; [done|]. split.
    + intros x' Hx''. simpl. rewrite andb_True. split; [done|].
      rewrite forallb_app. simpl. rewrite !andb_True. done.
    + exists (S (weight body + sum_list (weight <$> (of_val <$> vl)) + sum_list (weight <$> el))).
      intros x'. simpl. rewrite fmap_app sum_list_app. simpl.
      rewrite ?list_fmap_fmap. lia.
  - split; [done|]. split; [done|]. exists 1. intros x'. simpl. lia.
  - destruct Hp as [Hx' He2]. split; [done|]. split; [intros; by apply andb_True|].
    exists (S (weight e2)). intros x'. simpl. lia.
  - destruct Hp as [Hv Hx']. split; [done|]. split; [intros; by apply andb_True|].
    exists (S (weight (of_val v1))). intros x'. simpl. lia.
  - destruct Hp as [[Hx' He1] He2]. split; [done|]. split; [intros; by rewrite !andb_True|].
    exists (S (weight e1 + weight e2)). intros x'. simpl. lia.
  - destruct Hp as [[Hv Hx'] He2]. split; [done|]. split; [intros; by rewrite !andb_True|].
    exists (S (weight (of_val v0) + weight e2)). intros x'. simpl. lia.
  - destruct Hp as [[Hv0 Hv1] Hx']. split; [done|]. split; [intros; by rewrite !andb_True|].
    exists (S (weight (of_val v0) + weight (of_val v1))). intros x'. simpl. lia.
  - split; [done|]. split; [done|]. exists 1. intros x'. simpl. lia.
  - destruct Hp as [Hx' He2]. split; [done|]. split; [intros; by apply andb_True|].
    exists (S (weight e2)). intros x'. simpl. lia.
  - destruct Hp as [Hv Hx']. split; [done|]. split; [intros; by apply andb_True|].
    exists (S (weight (of_val v1))). intros x'. simpl. lia.
  - destruct Hp as [Hx' Hel]. split; [done|]. split; [intros; by apply andb_True|].
    exists (S (sum_list (weight <$> el))). intros x'. simpl. lia.
  - destruct Hp as [Hx' He2]. split; [done|]. split; [intros; by apply andb_True|].
    exists (S (weight e2)). intros x'. simpl. lia.
  - destruct Hp as [Hv Hx']. split; [done|]. split; [intros; by apply andb_True|].
    exists (S (weight (of_val v1))). intros x'. simpl. lia.
  - done.
Qed.

Lemma fill_program K x :
  program (fill K x) → is_rec x = false →
  program x ∧ (∀ x', program x' → program (fill K x')) ∧
  ∃ w, ∀ x', weight (fill K x') = w + weight x'.
Proof.
  revert x. induction K as [|Ki K IH]; intros x Hp Hx.
  - split; [done|]. split; [done|]. exists 0. done.
  - change (fill (Ki :: K) x) with (fill K (fill_item Ki x)) in Hp.
    destruct (IH (fill_item Ki x) Hp (fill_item_not_rec Ki x)) as (Hpi & HK & [w1 Hw1]).
    destruct (fill_item_program Ki x Hpi Hx) as (Hpx & HKi & [w2 Hw2]).
    split; [done|]. split.
    + intros x' Hx'. change (fill (Ki :: K) x') with (fill K (fill_item Ki x')).
      by apply HK, HKi.
    + exists (w1 + w2). intros x'. change (fill (Ki :: K) x') with (fill K (fill_item Ki x')).
      rewrite Hw1 Hw2. lia.
Qed.

(** A step of the machine of [lang.v] keeps a program and makes its weight go
    down. *)
Lemma base_step_program M 𝓥 e1 evt e2 :
  base.base_step M 𝓥 e1 evt e2 [] → program e1 →
  program e2 ∧ weight e2 < weight e1.
Proof.
  intros Hstep Hp. inversion Hstep as [f xl e e' el Hel Hc Hsub| | | |i el e Hi Hlookup|
    | | | | | | | | | | |]; subst; simpl in Hp; try (split; [done|simpl; lia]).
  - rewrite andb_True in Hp. destruct Hp as [He Hel'].
    assert (Forall (λ es, program es ∧ weight es = 0) (Rec f xl e :: el)) as Hall.
    { constructor; [done|]. eapply Forall_impl; [exact Hel|].
      intros a [v Hv]. by apply (value_shape a v). }
    destruct (subst_l_program _ _ _ _ Hall Hsub He) as [? ->]. split; [done|simpl; lia].
  - rename Hp into Hel.
    pose proof (list_elem_of_lookup_2 _ _ _ Hlookup) as Hin.
    split.
    + rewrite forallb_True Forall_forall in Hel. by apply Hel.
    + assert (weight e2 ≤ sum_list (weight <$> el)); [|simpl; rewrite ?list_fmap_fmap; lia].
      apply sum_list_le_elem. by apply list_elem_of_fmap_2.
  - destruct (value_shape (of_val vr) vr (to_of_val vr)) as [? ->]. split; [done|simpl; lia].
Qed.

Lemma base_step_not_runs M 𝓥 x evt y efs :
  base.base_step M 𝓥 x evt y efs → is_rec x = false ∧ ∀ t e, x ≠ Runs t e.
Proof. by inversion 1. Qed.

Lemma proph_step_program x 𝓥 ρ κ y 𝓥' ρ' :
  nopro_lang.proph_step (mkExpr x 𝓥) ρ κ (mkExpr y 𝓥') ρ' [] → program x →
  program y ∧ weight y < weight x ∧ is_rec x = false ∧ ∀ t e, x ≠ Runs t e.
Proof.
  intros Hstep Hp. inversion Hstep as [e0 σ κ0 e0' σ' efs ps xs MemStep| | | |]; subst.
  - inversion MemStep; subst.
    all: try lazymatch goal with
      | H : base.base_step _ _ _ _ _ _ |- _ =>
          destruct (base_step_not_runs _ _ _ _ _ _ H);
          destruct (base_step_program _ _ _ _ _ H Hp); by split_and!
      end.
    + split; [done|]. simpl. split; [lia|done].
  - split; [done|]. simpl. split; [lia|done].
  - destruct (value_shape (of_val v) v (to_of_val v)) as [? ->].
    split; [done|]. simpl. split; [lia|done].
  - split; [done|]. simpl. split; [lia|done].
  - split; [done|]. simpl. split; [lia|done].
Qed.

Lemma nopro_fill K x 𝓥 :
  ectxi_language.fill (Λ := nopro_ectxi_lang) K (mkExpr x 𝓥) = mkExpr (fill K x) 𝓥.
Proof.
  revert x. induction K as [|Ki K IH]; intros x; [done|].
  change (ectxi_language.fill (Λ := nopro_ectxi_lang) (Ki :: K) (mkExpr x 𝓥))
    with (ectxi_language.fill (Λ := nopro_ectxi_lang) K (nopro_lang.fill_item Ki (mkExpr x 𝓥))).
  by rewrite /nopro_lang.fill_item /= IH.
Qed.

Lemma nopro_ectx_fill K x 𝓥 :
  @ectx_language.fill nopro_ectx_lang K (mkExpr x 𝓥) = mkExpr (fill K x) 𝓥.
Proof. exact (nopro_fill K x 𝓥). Qed.

Lemma fill_app_item K Ki x : fill (K ++ [Ki]) x = fill_item Ki (fill K x).
Proof. by rewrite /fill foldl_app. Qed.

(** A step of a thread that is no ghost step keeps it a program, at the same
    [Runs], and makes its weight go down. *)
Lemma real_step_program t e 𝓥 ρ κ e' ρ' :
  program e →
  @language.prim_step nopro_lang (mkExpr (Runs t e) 𝓥) ρ κ e' ρ' [] →
  ∃ e2 𝓥2, e' = mkExpr (Runs t e2) 𝓥2 ∧ program e2 ∧ weight e2 < weight e.
Proof.
  intros Hp Hstep. inversion Hstep as [K [x 𝓥x] [y 𝓥y] Hfill Hfill' Hbase]; subst.
  rewrite nopro_ectx_fill in Hfill. injection Hfill as Hfill <-.
  rewrite nopro_ectx_fill.
  destruct (decide (K = [])) as [->|HK].
  - simpl in Hfill. subst x. exfalso.
    inversion Hbase; subst.
    lazymatch goal with H : nopro_lang.base_step _ _ _ _ _ _ |- _ => inversion H; subst end;
      lazymatch goal with H : base.base_step _ _ _ _ _ _ |- _ => inversion H end.
  - destruct (exists_last HK) as (K' & Ki & ->).
    rewrite fill_app_item in Hfill.
    destruct Ki; simpl in Hfill; try discriminate. injection Hfill as -> Hfill.
    assert (is_rec x = false) as Hx.
    { destruct x; try done. inversion Hbase; subst.
      lazymatch goal with H : nopro_lang.base_step _ _ _ _ _ _ |- _ => inversion H; subst end;
        lazymatch goal with H : base.base_step _ _ _ _ _ _ |- _ => inversion H end. }
    rewrite Hfill in Hp.
    destruct (fill_program K' x Hp Hx) as (Hpx & Hfill_p & [w Hw]).
    destruct (proph_step_program _ _ _ _ _ _ _ Hbase Hpx) as (Hpy & Hlt & _).
    exists (fill K' y), 𝓥y. split; [by rewrite fill_app_item|].
    split; [by apply Hfill_p|]. rewrite Hfill !Hw. lia.
Qed.

(** * Each ghost step is a step of [system.v] *)

Section ghost_steps.
  Context (c : wconfig) (t : nat) (f : wframe) (fs : list wframe) (owed : list nat).
  Context (Ht : config_threads c !! t = Some (Thread (f :: fs) owed)).

  Lemma after_call_step signals rest r :
    shortlex rest (frame_rank f) → shortlex r (frame_rank f) →
    Forall (λ s, s < length (config_levels c)) signals →
    wstep c t Call (after_call c t f fs owed signals rest r).
  Proof. intros. by eapply step_call. Qed.

  Lemma after_self_call_step rest r :
    shortlex rest (frame_rank f) → shortlex r (frame_rank f) →
    wstep c t SelfCall (after_turn c t f fs owed rest r).
  Proof. intros. by eapply step_self_call. Qed.

  Lemma after_wait_step s ceiling rest r :
    ceiling_of c f = Some ceiling → s ∈ signals_of c f → below shortlex c s owed →
    shortlex rest (frame_rank f) → shortlex r ceiling →
    wstep c t (Wait s) (after_turn c t f fs owed rest r).
  Proof. intros. by eapply step_wait. Qed.

  Lemma after_return_step :
    (fs = [] → owed = []) → wstep c t Return (after_return c t fs owed).
  Proof. intros. by eapply step_return. Qed.

  Lemma after_spawn_step given rest r :
    given ⊆ owed → shortlex rest (frame_rank f) → shortlex r (frame_rank f) →
    wstep c t Spawn (after_spawn c t f fs owed given rest r).
  Proof. intros. by eapply step_spawn. Qed.

  Lemma after_make_step l rest :
    shortlex rest (frame_rank f) → wstep c t Make (after_make c t f fs owed l rest).
  Proof. intros. by eapply step_make. Qed.

  Lemma after_set_step s rest :
    s ∈ owed → shortlex rest (frame_rank f) → wstep c t (SetSignal s) (after_set c t f fs owed s rest).
  Proof. intros. by eapply step_set. Qed.
End ghost_steps.

(** * A step of a thread of the machine *)

Lemma call_body_program fb xl body args body' :
  program body → Forall (λ a, is_Some (to_val a)) args →
  subst_l (fb :: xl) (Rec fb xl body :: args) body = Some body' → program body'.
Proof.
  intros Hb Hargs Hsub.
  assert (Forall (λ es, program es ∧ weight es = 0) (Rec fb xl body :: args)) as Hall.
  { constructor; [done|]. eapply Forall_impl; [done|]. intros a [v Hv].
    by apply (value_shape a v). }
  by destruct (subst_l_program _ _ _ _ Hall Hsub Hb).
Qed.

(** A step of thread [Runs t x] either is no ghost step, keeps the ghost state
    and makes the weight go down or ends the thread, or is a step of thread
    [t] of [system.v]. *)
Lemma machine_step_cases t x 𝓥 ρ c lab κ e' ρ' c' lab' efs :
  program x →
  machine_step (mkExpr (Runs t x) 𝓥) (ρ, c, lab) κ e' (ρ', c', lab') efs →
  (lab' = None ∧ c' = c ∧ efs = [] ∧
    ((∃ x' 𝓥', e' = mkExpr (Runs t x') 𝓥' ∧ program x' ∧ weight x' < weight x) ∨
     (is_Some (nopro_lang.to_val e') ∧ ∃ owed, config_threads c !! t = Some (Thread [] owed)))) ∨
  (∃ k, lab' = Some (t, k) ∧ wstep c t k c' ∧
    (∃ x' 𝓥', e' = mkExpr (Runs t x') 𝓥' ∧ program x') ∧
    ((efs = [] ∧ k ≠ Spawn) ∨ (k = Spawn ∧ ∃ body 𝓥', program body ∧
      efs = [mkExpr (Runs (length (config_threads c)) body) 𝓥']))).
Proof.
  intros Hx Hstep.
  inversion Hstep; subst.
  - (* A step of the machine of [lang.v]. *)
    left. split; [done|]. split; [done|]. split; [done|]. left.
    by eapply real_step_program.
  - (* The thread ends. *)
    left. split; [done|]. split; [done|]. split; [done|]. right.
    split; [rewrite /nopro_lang.to_val /= to_of_val; by eexists|]. eauto.
  - (* A call. *)
    destruct (fill_program K _ Hx eq_refl) as (_ & Hfill & _).
    right. eexists. split; [done|]. split; [by eapply after_call_step|].
    split; [eexists _, _; split; [done|]; apply Hfill; by eapply call_body_program|]. left. split; [done|discriminate].
  -
    destruct (fill_program K _ Hx eq_refl) as (_ & Hfill & _).
    right. eexists. split; [done|]. split; [by eapply after_self_call_step|].
    split; [eexists _, _; split; [done|]; apply Hfill; by eapply call_body_program|]. left. split; [done|discriminate].
  -
    destruct (fill_program K _ Hx eq_refl) as (_ & Hfill & _).
    right. eexists. split; [done|]. split; [by eapply after_wait_step|].
    split; [eexists _, _; split; [done|]; apply Hfill; by eapply call_body_program|]. left. split; [done|discriminate].
  -
    destruct (fill_program K _ Hx eq_refl) as (_ & Hfill & _).
    right. eexists. split; [done|]. split; [by eapply after_return_step|].
    split; [eexists _, _; split; [done|]; apply Hfill; by destruct (value_shape (of_val v) v (to_of_val v))|]. left. split; [done|discriminate].
  -
    destruct (fill_program K _ Hx eq_refl) as (_ & Hfill & _).
    right. eexists. split; [done|]. split; [by eapply after_spawn_step|].
    split; [eexists _, _; split; [done|]; apply Hfill; done|]. right. split; [done|]. by eexists _, _.
  -
    destruct (fill_program K _ Hx eq_refl) as (_ & Hfill & _).
    right. eexists. split; [done|]. split; [by eapply after_make_step|].
    split; [eexists _, _; split; [done|]; apply Hfill; done|]. left. split; [done|discriminate].
  -
    destruct (fill_program K _ Hx eq_refl) as (_ & Hfill & _).
    right. eexists. split; [done|]. split; [by eapply after_set_step|].
    split; [eexists _, _; split; [done|]; apply Hfill; by destruct (value_shape (of_val v) v (to_of_val v))|]. left. split; [done|discriminate].
Qed.

(** * Runs of the machine *)

Lemma sum_insert_lt (l : list nat) i a b :
  l !! i = Some a → b < a → sum_list (<[i := b]> l) < sum_list l.
Proof.
  revert i. induction l as [|x l IH]; intros [|i] Hi Hlt; simpl in *; try done.
  - injection Hi as ->. lia.
  - specialize (IH i Hi Hlt). lia.
Qed.

Lemma wstep_spawn_length c t c' :
  wstep c t Spawn c' → length (config_threads c') = S (length (config_threads c)).
Proof.
  inversion 1; subst. simpl. rewrite length_app length_insert. simpl. lia.
Qed.

Lemma wstep_length c t k c' :
  wstep c t k c' → length (config_threads c) ≤ length (config_threads c').
Proof. intros Hstep. apply (grows_threads _ _ (grows_step _ _ _ _ _ _ _ Hstep)). Qed.

Lemma wstep_alive c t k c' :
  wstep c t k c' → ∃ f fs owed, config_threads c !! t = Some (Thread (f :: fs) owed).
Proof. apply step_top. Qed.

(** A step of the pool: thread [p] steps, and the threads it makes go at the
    end. *)
Definition pool_step (es : list nopro_lang.expr) (σ : wstate) (p : nat)
    (es' : list nopro_lang.expr) (σ' : wstate) : Prop :=
  ∃ e κ e' efs, es !! p = Some e ∧ machine_step e σ κ e' σ' efs ∧ es' = <[p := e']> es ++ efs.

Section machine_run.
  Context (configs : nat → list nopro_lang.expr * wstate) (labels : nat → nat).

  Definition machine_run : Prop :=
    ∀ j, pool_step (configs j).1 (configs j).2 (labels j) (configs (S j)).1 (configs (S j)).2.

  (** A thread that is not a value takes a step later. *)
  Definition machine_fair : Prop :=
    ∀ j p e, (configs j).1 !! p = Some e → nopro_lang.to_val e = None →
      ∃ j', j ≤ j' ∧ labels j' = p.

  Definition ghost_state (j : nat) : wconfig := (configs j).2.1.2.

  (** The label of the step at [j], where it is a ghost step. *)
  Definition ghost_label (j : nat) : option (nat * kind) := (configs (S j)).2.2.

  (** Once a signal is set, ghost waits on it stop. *)
  Definition machine_visible : Prop :=
    ∀ s j, s ∈ config_set (ghost_state j) →
      ∃ n, ∀ j' t, n ≤ j' → ghost_label j' ≠ Some (t, Wait s).

  Context (Hrun : machine_run).

  (** The threads of the machine and the threads of the ghost state. *)
  Record roots (es : list nopro_lang.expr) (c : wconfig) : Prop := {
    roots_shape : ∀ p e, es !! p = Some e →
      is_Some (nopro_lang.to_val e) ∨ ∃ t x 𝓥, e = mkExpr (Runs t x) 𝓥 ∧ program x;
    roots_alive : ∀ t f fs owed, config_threads c !! t = Some (Thread (f :: fs) owed) →
      ∃ p x 𝓥, es !! p = Some (mkExpr (Runs t x) 𝓥);
  }.

  Lemma lookup_pool (es efs : list nopro_lang.expr) p e' q :
    p < length es →
    (<[p := e']> es ++ efs) !! q =
      if decide (q = p) then Some e'
      else if decide (q < length es) then es !! q else efs !! (q - length es).
  Proof.
    intros Hp. destruct (decide (q = p)) as [->|Hne].
    - rewrite lookup_app_l; [|by rewrite length_insert]. by rewrite list_lookup_insert_eq.
    - destruct (decide (q < length es)).
      + rewrite lookup_app_l; [|by rewrite length_insert]. by rewrite list_lookup_insert_ne.
      + rewrite lookup_app_r; [|rewrite length_insert; lia]. by rewrite length_insert.
  Qed.

  Lemma roots_step es ρ c lab p es' ρ' c' lab' :
    roots es c → pool_step es (ρ, c, lab) p es' (ρ', c', lab') → roots es' c'.
  Proof.
    intros [Hshape Halive] (e & κ & e' & efs & Hp & Hstep & ->).
    assert (p < length es) as Hplen by (by eapply lookup_lt_Some).
    destruct (Hshape p e Hp) as [[v Hv]|(t & x & 𝓥 & -> & Hx)].
    { by rewrite (machine_val_stuck _ _ _ _ _ _ Hstep) in Hv. }
    destruct (machine_step_cases _ _ _ _ _ _ _ _ _ _ _ _ Hx Hstep)
      as [(-> & -> & -> & Hreal)|(k & -> & Hw & (x' & 𝓥' & -> & Hx') & Hefs)].
    - (* No ghost step: the ghost state stays, and thread [p] keeps its root or ends. *)
      constructor.
      + intros q e0. rewrite lookup_pool; [|done].
        destruct (decide (q = p)) as [->|Hne].
        * intros [= <-]. destruct Hreal as [(x' & 𝓥' & -> & Hx' & _)|[Hv _]]; [|by left].
          right. eauto.
        * destruct (decide (q < length es)); [by apply Hshape|by rewrite lookup_nil].
      + intros t0 f fs owed Ht0. destruct (Halive t0 f fs owed Ht0) as (p0 & x0 & 𝓥0 & Hp0).
        destruct (decide (p0 = p)) as [->|Hne].
        * rewrite Hp in Hp0. injection Hp0 as <- <- <-.
          destruct Hreal as [(x' & 𝓥' & -> & _)|[_ (owed' & Ht')]].
          -- exists p, x', 𝓥'. rewrite lookup_pool; [|done]. by rewrite decide_True.
          -- by rewrite Ht0 in Ht'.
        * exists p0, x0, 𝓥0. rewrite lookup_pool; [|done].
          rewrite decide_False; [|done]. rewrite decide_True; [done|].
          by eapply lookup_lt_Some.
    - (* A ghost step of thread [t]. *)
      constructor.
      + intros q e0. rewrite lookup_pool; [|done].
        destruct (decide (q = p)) as [->|Hne].
        * intros [= <-]. right. eauto.
        * destruct (decide (q < length es)); [by apply Hshape|].
          destruct Hefs as [[-> _]|(_ & body & 𝓥b & Hb & ->)]; [by rewrite lookup_nil|].
          destruct (q - length es) as [|]; simpl; [|by rewrite lookup_nil].
          intros [= <-]. right. eauto.
      + intros t0 f fs owed Ht0.
        destruct (decide (t0 = t)) as [->|Hne].
        { exists p, x', 𝓥'. rewrite lookup_pool; [|done]. by rewrite decide_True. }
        assert (t0 < length (config_threads c') ) as Ht0len by (by eapply lookup_lt_Some).
        destruct (step_length _ _ _ _ _ _ _ _ Hw Ht0len) as [Hold|[-> ->]].
        * rewrite (step_other _ _ _ _ _ _ _ _ Hw Hne Hold) in Ht0.
          destruct (Halive t0 f fs owed Ht0) as (p0 & x0 & 𝓥0 & Hp0).
          destruct (decide (p0 = p)) as [->|Hnep].
          { rewrite Hp in Hp0. by injection Hp0 as <- _ _. }
          exists p0, x0, 𝓥0. rewrite lookup_pool; [|done].
          rewrite decide_False; [|done]. rewrite decide_True; [done|].
          by eapply lookup_lt_Some.
        * destruct Hefs as [[_ Hns]|(_ & body & 𝓥b & Hb & ->)]; [done|].
          exists (length es), body, 𝓥b. rewrite lookup_pool; [|done].
          rewrite decide_False; [|lia]. rewrite decide_False; [|lia].
          by rewrite Nat.sub_diag.
  Qed.

  Context (Hroots : roots (configs 0).1 (ghost_state 0)).

  Lemma roots_at j : roots (configs j).1 (ghost_state j).
  Proof.
    induction j as [|j IH]; [done|].
    pose proof (Hrun j) as Hstep. unfold ghost_state in *.
    destruct (configs j) as [es [[ρ c] lab]], (configs (S j)) as [es' [[ρ' c'] lab']].
    by eapply roots_step.
  Qed.

  (** The weight of the threads of the pool. *)
  Definition pool_weight (es : list nopro_lang.expr) : nat :=
    sum_list ((λ e, weight (nopro_lang.expr_expr e)) <$> es).

  (** What the step at [j] does. *)
  Lemma step_at j :
    ∃ t x 𝓥, (configs j).1 !! labels j = Some (mkExpr (Runs t x) 𝓥) ∧ program x ∧
      (∀ q, q ≠ labels j → q < length (configs j).1 →
        (configs (S j)).1 !! q = (configs j).1 !! q) ∧
      ((ghost_label j = None ∧ ghost_state (S j) = ghost_state j ∧
        length (configs (S j)).1 = length (configs j).1 ∧
        pool_weight (configs (S j)).1 < pool_weight (configs j).1 ∧
        ((∃ x' 𝓥', (configs (S j)).1 !! labels j = Some (mkExpr (Runs t x') 𝓥') ∧
           weight x' < weight x) ∨
         (∃ owed, config_threads (ghost_state j) !! t = Some (Thread [] owed)))) ∨
       (∃ k, ghost_label j = Some (t, k) ∧ wstep (ghost_state j) t k (ghost_state (S j)))).
  Proof.
    pose proof (Hrun j) as (e & κ & e' & efs & Hp & Hstep & Hes').
    pose proof (roots_at j) as [Hshape _].
    unfold ghost_label, ghost_state in *.
    destruct (configs j) as [es [[ρ c] lab]], (configs (S j)) as [es'' [[ρ' c'] lab']].
    simpl in *. subst es''.
    assert (labels j < length es) as Hplen by (by eapply lookup_lt_Some).
    destruct (Hshape _ e Hp) as [[v Hv]|(t & x & 𝓥 & -> & Hx)].
    { by rewrite (machine_val_stuck _ _ _ _ _ _ Hstep) in Hv. }
    exists t, x, 𝓥. split; [done|]. split; [done|]. split.
    { intros q Hq Hqlen. rewrite lookup_pool; [|done].
      rewrite decide_False; [|done]. by rewrite decide_True. }
    destruct (machine_step_cases _ _ _ _ _ _ _ _ _ _ _ _ Hx Hstep)
      as [(-> & -> & -> & Hreal)|(k & -> & Hw & _)]; [left|right; by eexists].
    split; [done|]. split; [done|]. rewrite app_nil_r length_insert. split; [done|].
    assert (∀ e0, weight (nopro_lang.expr_expr e0) < weight (Runs t x) →
      pool_weight (<[labels j := e0]> es) < pool_weight es) as Hpool.
    { intros e0 Hlt. unfold pool_weight. rewrite list_fmap_insert.
      apply (sum_insert_lt _ _ (weight (Runs t x))); [|done].
      by rewrite list_lookup_fmap Hp. }
    destruct Hreal as [(x' & 𝓥' & -> & _ & Hlt)|[[v Hv] Hend]].
    - split; [apply Hpool; simpl; lia|]. left. exists x', 𝓥'.
      rewrite list_lookup_insert_eq; [|done]. split; [done|lia].
    - split; [|by right]. apply Hpool.
      apply nopro_lang.of_to_val in Hv as <-. destruct v as [v 𝓥v].
      simpl. destruct (value_shape (of_val v) v (to_of_val v)) as [_ ->]. lia.
  Qed.

  Lemma ghost_none j : ghost_label j = None → ghost_state (S j) = ghost_state j.
  Proof.
    intros Hn. destruct (step_at j) as (t & x & 𝓥 & _ & _ & _ & [(_ & -> & _)|(k & Hk & _)]);
      [done|]. by rewrite Hn in Hk.
  Qed.

  Lemma ghost_some j t k : ghost_label j = Some (t, k) →
    wstep (ghost_state j) t k (ghost_state (S j)) ∧
    ∃ x 𝓥, (configs j).1 !! labels j = Some (mkExpr (Runs t x) 𝓥).
  Proof.
    intros Hk. destruct (step_at j) as (t' & x & 𝓥 & Hp & _ & _ & [(Hn & _)|(k' & Hk' & Hw)]).
    - by rewrite Hn in Hk.
    - rewrite Hk in Hk'. injection Hk' as -> ->. eauto.
  Qed.

  Definition no_thread_alive (c : wconfig) : Prop :=
    Forall (λ th, thread_stack th = []) (config_threads c).

  Lemma some_alive j :
    ∃ t f fs owed, config_threads (ghost_state j) !! t = Some (Thread (f :: fs) owed).
  Proof.
    destruct (decide (no_thread_alive (ghost_state j))) as [Hnone|Hsome].
    - exfalso.
      assert (∀ n j, pool_weight (configs j).1 < n → no_thread_alive (ghost_state j) → False)
        as Hall; [|apply (Hall (S (pool_weight (configs j).1)) j); [lia|done]].
      clear j Hnone. induction n as [|n IH]; intros j Hlt Hnone; [lia|].
      destruct (step_at j) as (t & x & 𝓥 & _ & _ & _ &
        [(Hn & Hst & _ & Hw & _)|(k & Hk & Hstep)]).
      + apply (IH (S j)); [lia|by rewrite Hst].
      + destruct (wstep_alive _ _ _ _ Hstep) as (f & fs & owed & Ht).
        unfold no_thread_alive in Hnone. rewrite Forall_lookup in Hnone.
        by specialize (Hnone t _ Ht).
    - unfold no_thread_alive in Hsome. apply not_Forall_Exists in Hsome; [|apply _].
      apply Exists_exists in Hsome as ([[|f fs] owed] & Hin & Hne); simpl in Hne; [done|].
      apply list_elem_of_lookup in Hin as [t Ht]. by exists t, f, fs, owed.
  Qed.

  Context (Hfair : machine_fair).

  (** A stretch with no ghost step of [t] and no step of [p] leaves [p] and the
      frames of [t] as they are. *)
  Lemma quiet j j1 t p e th :
    j ≤ j1 →
    (∀ i, j ≤ i → i < j1 → labels i ≠ p ∧ ∀ k, ghost_label i ≠ Some (t, k)) →
    (configs j).1 !! p = Some e → config_threads (ghost_state j) !! t = Some th →
    (configs j1).1 !! p = Some e ∧ config_threads (ghost_state j1) !! t = Some th.
  Proof.
    induction 1 as [|j1 Hle IH]; intros Hq Hp Ht; [done|].
    destruct IH as [Hp1 Ht1]; [intros i ??; apply Hq; lia|done|done|].
    destruct (Hq j1 Hle ltac:(lia)) as [Hnp Hnt].
    destruct (step_at j1) as (t' & x & 𝓥 & Hp' & _ & Hother & [(Hn & Hst & _)|(k & Hk & Hstep)]).
    - rewrite Hst. split; [|done]. rewrite Hother; [done|done|]. by eapply lookup_lt_Some.
    - split.
      + rewrite Hother; [done|done|]. by eapply lookup_lt_Some.
      + destruct (decide (t' = t)) as [->|Hne]; [by destruct (Hnt k)|].
        rewrite (step_other _ _ _ _ _ _ _ _ Hstep (not_eq_sym Hne)); [done|].
        by eapply lookup_lt_Some.
  Qed.

  Definition labelled (t i : nat) : bool :=
    match ghost_label i with Some (t', _) => bool_decide (t' = t) | None => false end.

  (** A thread of the ghost state with a frame takes a ghost step later. *)
  Lemma eventually_steps w : ∀ j t p x 𝓥 f fs owed,
    weight x < w →
    (configs j).1 !! p = Some (mkExpr (Runs t x) 𝓥) →
    config_threads (ghost_state j) !! t = Some (Thread (f :: fs) owed) →
    ∃ j' k, j ≤ j' ∧ ghost_label j' = Some (t, k).
  Proof.
    induction w as [|w IH]; intros j t p x 𝓥 f fs owed Hw Hp Ht; [lia|].
    destruct (Hfair j p (mkExpr (Runs t x) 𝓥) Hp eq_refl) as (j1 & Hj1 & Hl1).
    destruct (least (λ i, j ≤ i ∧ labels i = p) j1 (conj Hj1 Hl1))
      as (j2 & _ & [Hj2 Hl2] & Hleast).
    destruct (decide (Exists (λ i, j ≤ i ∧ labelled t i) (seq 0 j2))) as [Hsome|Hnone].
    { apply Exists_exists in Hsome as (i & _ & Hi & Hl).
      unfold labelled in Hl. destruct (ghost_label i) as [[t' k]|] eqn:Hk; [|done].
      apply bool_decide_spec in Hl as ->. by exists i, k. }
    destruct (quiet j j2 t p (mkExpr (Runs t x) 𝓥) (Thread (f :: fs) owed) Hj2)
      as [Hp2 Ht2]; [|exact Hp|exact Ht|].
    { intros i ??. split; [intros Heq; by apply (Hleast i)|].
      intros k Hk. apply Hnone. apply Exists_exists. exists i.
      split; [apply elem_of_seq; lia|]. split; [done|].
      unfold labelled. rewrite Hk. by apply bool_decide_spec. }
    destruct (step_at j2) as (t' & x' & 𝓥' & Hp' & _ & _ & Hcase).
    rewrite Hl2 Hp2 in Hp'. injection Hp' as <- <- <-.
    destruct Hcase as [(Hn & Hst & _ & _ & [(x'' & 𝓥'' & Hp'' & Hlt)|(owed' & Ht')])|(k & Hk & _)].
    - destruct (IH (S j2) t p x'' 𝓥'' f fs owed) as (j' & k & ? & ?); [lia|by rewrite -Hl2|
        by rewrite Hst|].
      exists j', k. split; [lia|done].
    - by rewrite Ht2 in Ht'.
    - exists j2, k. split; [lia|done].
  Qed.

  (** * The ghost steps, in order *)

  Definition ghost_at (i : nat) : bool := if ghost_label i is Some _ then true else false.

  Definition first_after (j j' : nat) : Prop :=
    j ≤ j' ∧ ghost_at j' ∧ Forall (λ i, ghost_at i = false) (seq j (j' - j)).

  Lemma first_after_exists j : ∃ j', first_after j j'.
  Proof.
    destruct (some_alive j) as (t & f & fs & owed & Ht).
    destruct (roots_alive _ _ (roots_at j) t f fs owed Ht) as (p & x & 𝓥 & Hp).
    destruct (eventually_steps (S (weight x)) j t p x 𝓥 f fs owed) as (j1 & k & Hj1 & Hk);
      [lia|done|done|].
    destruct (least (λ i, j ≤ i ∧ ghost_at i) j1) as (m & _ & [Hm Hgm] & Hleast).
    { split; [done|]. unfold ghost_at. by rewrite Hk. }
    exists m. split; [done|]. split; [done|]. apply Forall_forall. intros i Hi.
    apply elem_of_seq in Hi. destruct (ghost_at i) eqn:Hg; [|done].
    exfalso. apply (Hleast i); [lia|]. split; [lia|]. by rewrite Hg.
  Qed.

  Definition first_ghost (j : nat) : {j' | first_after j j'} :=
    constructive_indefinite_ground_description_nat (first_after j) (λ _, decide _)
      (first_after_exists j).

  (** The [n]-th ghost step. *)
  Fixpoint nth_ghost (n : nat) : nat :=
    match n with
    | 0 => proj1_sig (first_ghost 0)
    | S n => proj1_sig (first_ghost (S (nth_ghost n)))
    end.

  Lemma nth_ghost_first n :
    first_after (match n with 0 => 0 | S n => S (nth_ghost n) end) (nth_ghost n).
  Proof. destruct n; simpl; apply proj2_sig. Qed.

  Lemma first_after_quiet j j' i : first_after j j' → j ≤ i → i < j' → ghost_at i = false.
  Proof.
    intros (_ & _ & Hq) ??. rewrite Forall_forall in Hq. apply Hq, elem_of_seq. lia.
  Qed.

  Lemma ghost_at_label i : ghost_at i → ∃ t k, ghost_label i = Some (t, k).
  Proof. unfold ghost_at. destruct (ghost_label i) as [[t k]|]; [eauto|done]. Qed.

  Lemma not_ghost_at_label i : ghost_at i = false → ghost_label i = None.
  Proof. unfold ghost_at. by destruct (ghost_label i). Qed.

  Lemma state_quiet j j' : (∀ i, j ≤ i → i < j' → ghost_at i = false) → j ≤ j' →
    ghost_state j' = ghost_state j.
  Proof.
    intros Hq. induction 1 as [|j' Hle IH]; [done|].
    rewrite ghost_none; [|apply not_ghost_at_label, Hq; lia]. apply IH. intros i ??. apply Hq; lia.
  Qed.

  Lemma nth_ghost_lt n : nth_ghost n < nth_ghost (S n).
  Proof. pose proof (nth_ghost_first (S n)) as [? _]. simpl in *. lia. Qed.

  Lemma nth_ghost_ge n : n ≤ nth_ghost n.
  Proof. induction n as [|n IH]; [lia|]. pose proof (nth_ghost_lt n). lia. Qed.

  (** Every ghost step after the [n]-th is one of the steps that follow it. *)
  Lemma nth_ghost_all n i : nth_ghost n ≤ i → ghost_at i → ∃ m, n ≤ m ∧ nth_ghost m = i.
  Proof.
    remember (i - nth_ghost n) as d eqn:Hd. revert n Hd.
    induction d as [d IH] using lt_wf_ind. intros n Hd Hle Hg.
    destruct (decide (i = nth_ghost n)) as [->|Hne]; [by exists n|].
    pose proof (nth_ghost_first (S n)) as Hfirst.
    destruct (decide (i < nth_ghost (S n))) as [Hlt|Hge].
    { exfalso. rewrite (first_after_quiet _ _ i Hfirst) in Hg; [done|lia|done]. }
    destruct (IH (i - nth_ghost (S n))) with (n := S n) as (m & ? & ?);
      [pose proof (nth_ghost_lt n); lia|done|lia|done|].
    exists m. split; [lia|done].
  Qed.

  (** * The run of [system.v] *)

  Definition abstract_config (n : nat) : wconfig := ghost_state (nth_ghost n).

  Definition abstract_label (n : nat) : nat * kind :=
    default (0, Local) (ghost_label (nth_ghost n)).

  Lemma abstract_label_eq n : ghost_label (nth_ghost n) = Some (abstract_label n).
  Proof.
    pose proof (nth_ghost_first n) as (_ & Hg & _).
    destruct (ghost_at_label _ Hg) as (t & k & Hk). unfold abstract_label. by rewrite Hk.
  Qed.

  Lemma abstract_run : run shortlex shortlex shortlex abstract_config abstract_label.
  Proof.
    intros n. pose proof (abstract_label_eq n) as Hl.
    destruct (abstract_label n) as [t k]. simpl.
    destruct (ghost_some _ _ _ Hl) as [Hstep _]. unfold abstract_config.
    rewrite (state_quiet (S (nth_ghost n)) (nth_ghost (S n))); [done| |].
    - intros i ??. apply (first_after_quiet _ _ i (nth_ghost_first (S n))); [done|done].
    - apply (nth_ghost_first (S n)).
  Qed.

  Lemma abstract_initial : abstract_config 0 = ghost_state 0.
  Proof.
    unfold abstract_config. apply state_quiet; [|lia].
    intros i ??. apply (first_after_quiet _ _ i (nth_ghost_first 0)); [lia|done].
  Qed.

  Lemma abstract_fair : fair abstract_config abstract_label.
  Proof.
    intros n t (f & fs & owed & Ht).
    destruct (roots_alive _ _ (roots_at (nth_ghost n)) t f fs owed Ht) as (p & x & 𝓥 & Hp).
    destruct (eventually_steps (S (weight x)) (nth_ghost n) t p x 𝓥 f fs owed)
      as (j & k & Hj & Hk); [lia|done|done|].
    destruct (nth_ghost_all n j Hj) as (m & Hm & Heq); [unfold ghost_at; by rewrite Hk|].
    exists m. split; [done|]. pose proof (abstract_label_eq m) as Hl.
    rewrite Heq Hk in Hl. injection Hl as <-. done.
  Qed.

  Lemma abstract_visible : machine_visible → visible abstract_config abstract_label.
  Proof.
    intros Hvis s n Hs. destruct (Hvis s (nth_ghost n) Hs) as [N HN].
    exists N. intros m Hm Hw. pose proof (abstract_label_eq m) as Hl.
    destruct (abstract_label m) as [t k]. simpl in Hw. subst k.
    apply (HN (nth_ghost m) t); [pose proof (nth_ghost_ge m); lia|done].
  Qed.
End machine_run.

(** The theorem: a fair run of the machine of the rule of waits, from one
    thread that runs a program, in which once a signal is set ghost waits on
    it stop, is no run: every fair run of it is finite. *)
Theorem machine_no_fair_infinite_run (e0 : expr) 𝓥0 ρ0 ceiling rank configs labels :
  program e0 → shortlex rank ceiling →
  configs 0 = ([mkExpr (Runs 0 e0) 𝓥0], (ρ0, initial ceiling rank, None)) →
  machine_run configs labels → machine_fair configs labels → machine_visible configs →
  False.
Proof.
  intros He0 Hr Hinit Hrun Hfair Hvis.
  assert (roots (configs 0).1 (ghost_state configs 0)) as Hroots.
  { unfold ghost_state. rewrite Hinit. constructor; simpl.
    - intros [|p] e; simpl; [intros [= <-]; right; eauto|by rewrite lookup_nil].
    - intros [|t] f fs owed; simpl; [|by rewrite lookup_nil].
      intros _. exists 0, e0, 𝓥0. done. }
  apply (no_fair_infinite_run shortlex shortlex shortlex_wf shortlex_wf shortlex_trans
    ceiling rank (abstract_config configs labels Hrun Hroots Hfair)
    (abstract_label configs labels Hrun Hroots Hfair)); [done| | | |].
  - rewrite (abstract_initial configs labels Hrun Hroots Hfair).
    unfold ghost_state. by rewrite Hinit.
  - apply abstract_run.
  - apply abstract_fair.
  - by apply abstract_visible.
Qed.

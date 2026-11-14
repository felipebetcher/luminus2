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
    (efs = [] ∨ (k = Spawn ∧ ∃ body 𝓥', program body ∧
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
    split; [eexists _, _; split; [done|]; apply Hfill; by eapply call_body_program|]. by left.
  -
    destruct (fill_program K _ Hx eq_refl) as (_ & Hfill & _).
    right. eexists. split; [done|]. split; [by eapply after_self_call_step|].
    split; [eexists _, _; split; [done|]; apply Hfill; by eapply call_body_program|]. by left.
  -
    destruct (fill_program K _ Hx eq_refl) as (_ & Hfill & _).
    right. eexists. split; [done|]. split; [by eapply after_wait_step|].
    split; [eexists _, _; split; [done|]; apply Hfill; by eapply call_body_program|]. by left.
  -
    destruct (fill_program K _ Hx eq_refl) as (_ & Hfill & _).
    right. eexists. split; [done|]. split; [by eapply after_return_step|].
    split; [eexists _, _; split; [done|]; apply Hfill; by destruct (value_shape (of_val v) v (to_of_val v))|]. by left.
  -
    destruct (fill_program K _ Hx eq_refl) as (_ & Hfill & _).
    right. eexists. split; [done|]. split; [by eapply after_spawn_step|].
    split; [eexists _, _; split; [done|]; apply Hfill; done|]. right. split; [done|]. by eexists _, _.
  -
    destruct (fill_program K _ Hx eq_refl) as (_ & Hfill & _).
    right. eexists. split; [done|]. split; [by eapply after_make_step|].
    split; [eexists _, _; split; [done|]; apply Hfill; done|]. by left.
  -
    destruct (fill_program K _ Hx eq_refl) as (_ & Hfill & _).
    right. eexists. split; [done|]. split; [by eapply after_set_step|].
    split; [eexists _, _; split; [done|]; apply Hfill; by destruct (value_shape (of_val v) v (to_of_val v))|]. by left.
Qed.

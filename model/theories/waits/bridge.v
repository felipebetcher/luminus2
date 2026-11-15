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

Lemma value_shape (b : bool) e v : to_val e = Some v → program_in b e ∧ weight e = 0.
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
Lemma subst_program (b : bool) x es e :
  program_in b es → weight es = 0 →
  program_in b e → program_in b (subst x es e) ∧ weight (subst x es e) = weight e.
Proof.
  intros Hp Hw. revert e. fix FIX 1.
  intros [y|f xl e|h el|l|op e|op e1 e2| |e el|e|o e|o e1 e2|e0 e1 e2 orf or ow
         | | | |a e|e1 e2|w op e1 e2 or ow|k w e0 e1 e2| |e0 e1 e2|g c el];
    simpl; rewrite ?andb_True; intros Hprog; try done.
  - by case_bool_decide.
  - (* App: the function is written where it is. *)
    destruct h as [ |f xl body| | | | | | | | | | | | | | | | | | | | ]; try (destruct Hprog as [[] _]). simpl in *.
    destruct Hprog as [Hb Hel].
    assert (program_in b (if bool_decide (BNamed x ≠ f ∧ BNamed x ∉ xl) then subst x es body
      else body) ∧ weight (if bool_decide (BNamed x ≠ f ∧ BNamed x ∉ xl) then subst x es body
      else body) = weight body) as [Hb' ->] by (case_bool_decide; [by apply FIX|done]).
    assert (forallb (program_in b) (map (subst x es) el) ∧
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
    assert (forallb (program_in b) (map (subst x es) el) ∧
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
  - destruct Hprog as [Hb Hprog].
    assert (forallb (program_in b) (map (subst x es) el) ∧
      sum_list (weight <$> map (subst x es) el) = sum_list (weight <$> el)) as [? ->].
    { clear -FIX Hprog. induction el as [|e' el IH]; [done|]. simpl in *.
      apply andb_True in Hprog as [He' Hprog]. destruct (FIX e' He') as [Hp' Hw'].
      destruct (IH Hprog) as [Hq Hs]. split; [by apply andb_True|]. simpl. rewrite Hw'.
      f_equal. exact Hs. }
    done.
Qed.

Lemma subst_l_program (b : bool) xl esl e e' :
  Forall (λ es, program_in b es ∧ weight es = 0) esl →
  subst_l xl esl e = Some e' → program_in b e → program_in b e' ∧ weight e' = weight e.
Proof.
  revert esl e'. induction xl as [|x xl IH]; intros [|es esl] e' Hes Hsub He;
    simpl in Hsub; try done.
  - by injection Hsub as <-.
  - destruct (subst_l xl esl e) as [e0|] eqn:H0; [|done]. simpl in Hsub. injection Hsub as <-.
    apply Forall_cons in Hes as [[Hp Hw] Hes].
    destruct (IH esl e0 Hes H0 He) as [Hp0 Hw0].
    destruct x as [|x]; simpl; [done|].
    destruct (subst_program _ x es e0 Hp Hw Hp0) as [? ->]. done.
Qed.

Lemma fill_item_not_rec Ki x : is_rec (fill_item Ki x) = false.
Proof. by destruct Ki. Qed.

Lemma fill_not_rec K x : K ≠ [] → is_rec (fill K x) = false.
Proof.
  intros HK. destruct (exists_last HK) as (K' & Ki & ->).
  unfold fill. rewrite foldl_app. simpl. apply fill_item_not_rec.
Qed.

Lemma fill_item_program (b : bool) Ki x :
  program_in b (fill_item Ki x) → is_rec x = false →
  program_in b x ∧ (∀ x', program_in b x' → program_in b (fill_item Ki x')) ∧
  ∃ w, ∀ x', weight (fill_item Ki x') = w + weight x'.
Proof.
  intros Hp Hx. destruct Ki as [op|op e2|op v1|el|v vl el|o|o e2|o v1|orf or ow e1 e2
    |orf or ow v0 e2|orf or ow v0 v1|a|e2|v1|el|w op or ow e2|w op or ow v1];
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
Qed.

Lemma fill_program (b : bool) K x :
  program_in b (fill K x) → is_rec x = false →
  program_in b x ∧ (∀ x', program_in b x' → program_in b (fill K x')) ∧
  ∃ w, ∀ x', weight (fill K x') = w + weight x'.
Proof.
  revert x. induction K as [|Ki K IH]; intros x Hp Hx.
  - split; [done|]. split; [done|]. exists 0. done.
  - change (fill (Ki :: K) x) with (fill K (fill_item Ki x)) in Hp.
    destruct (IH (fill_item Ki x) Hp (fill_item_not_rec Ki x)) as (Hpi & HK & [w1 Hw1]).
    destruct (fill_item_program _ Ki x Hpi Hx) as (Hpx & HKi & [w2 Hw2]).
    split; [done|]. split.
    + intros x' Hx'. change (fill (Ki :: K) x') with (fill K (fill_item Ki x')).
      by apply HK, HKi.
    + exists (w1 + w2). intros x'. change (fill (Ki :: K) x') with (fill K (fill_item Ki x')).
      rewrite Hw1 Hw2. lia.
Qed.

(** A step of the machine of [lang.v] keeps a program and makes its weight go
    down. *)
Lemma base_step_program (b : bool) M 𝓥 e1 evt e2 :
  base.base_step M 𝓥 e1 evt e2 [] → program_in b e1 →
  program_in b e2 ∧ weight e2 < weight e1.
Proof.
  intros Hstep Hp. inversion Hstep as [f xl e e' el Hel Hc Hsub| | | |i el e Hi Hlookup|
    | | | | | | | | | | |]; subst; simpl in Hp; try (split; [done|simpl; lia]).
  - rewrite andb_True in Hp. destruct Hp as [He Hel'].
    assert (Forall (λ es, program_in b es ∧ weight es = 0) (Rec f xl e :: el)) as Hall.
    { constructor; [done|]. eapply Forall_impl; [exact Hel|].
      intros a [v Hv]. by apply (value_shape _ a v). }
    destruct (subst_l_program _ _ _ _ _ Hall Hsub He) as [? ->]. split; [done|simpl; lia].
  - rename Hp into Hel.
    pose proof (list_elem_of_lookup_2 _ _ _ Hlookup) as Hin.
    split.
    + rewrite forallb_True Forall_forall in Hel. by apply Hel.
    + assert (weight e2 ≤ sum_list (weight <$> el)); [|simpl; rewrite ?list_fmap_fmap; lia].
      apply sum_list_le_elem. by apply list_elem_of_fmap_2.
  - destruct (value_shape b (of_val vr) vr (to_of_val vr)) as [? ->]. split; [done|simpl; lia].
Qed.

Lemma base_step_not_rec M 𝓥 x evt y efs : base.base_step M 𝓥 x evt y efs → is_rec x = false.
Proof. by inversion 1. Qed.

Lemma proph_step_program (b : bool) x 𝓥 ρ κ y 𝓥' ρ' :
  nopro_lang.proph_step (mkExpr x 𝓥) ρ κ (mkExpr y 𝓥') ρ' [] → program_in b x →
  program_in b y ∧ weight y < weight x ∧ is_rec x = false.
Proof.
  intros Hstep Hp. inversion Hstep as [e0 σ κ0 e0' σ' efs ps xs MemStep| | | |]; subst.
  - inversion MemStep; subst.
    all: try lazymatch goal with
      | H : base.base_step _ _ _ _ _ _ |- _ =>
          pose proof (base_step_not_rec _ _ _ _ _ _ H);
          destruct (base_step_program _ _ _ _ _ _ H Hp); by split_and!
      end.
    + split; [done|]. simpl. split; [lia|done].
  - split; [done|]. simpl. split; [lia|done].
  - destruct (value_shape b (of_val v) v (to_of_val v)) as [? ->].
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

Lemma waits_fill K t x 𝓥 :
  @ectx_language.fill waits_ectx_lang K (WExpr t (mkExpr x 𝓥)) = WExpr t (mkExpr (fill K x) 𝓥).
Proof.
  change (@ectx_language.fill waits_ectx_lang K (WExpr t (mkExpr x 𝓥)))
    with (ectxi_language.fill (Λ := waits_ectxi_lang) K (WExpr t (mkExpr x 𝓥))).
  revert x. induction K as [|Ki K IH]; intros x; [done|].
  change (ectxi_language.fill (Λ := waits_ectxi_lang) (Ki :: K) (WExpr t (mkExpr x 𝓥)))
    with (ectxi_language.fill (Λ := waits_ectxi_lang) K (wfill_item Ki (WExpr t (mkExpr x 𝓥)))).
  by rewrite /wfill_item /nopro_lang.fill_item /= IH.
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
    by apply (value_shape true a v). }
  by destruct (subst_l_program true _ _ _ _ Hall Hsub Hb).
Qed.

(** The literals of a ghost operation are values, and programs of no
    weight. *)
Lemma literal_program n : program (literal n) ∧ weight (literal n) = 0.
Proof. done. Qed.

(** How many waits on [s] are left to the threads, and whether a label is a
    wait on [s]. *)
Definition tokens (s : nat) (obs : list (nat * nat)) : nat :=
  length (filter (λ o, o.2 = s) obs).

Definition waits_on (s : nat) (lab : option (nat * kind)) : nat :=
  match lab with Some (_, Wait s') => if decide (s' = s) then 1 else 0 | _ => 0 end.

Lemma tokens_app s obs1 obs2 : tokens s (obs1 ++ obs2) = tokens s obs1 + tokens s obs2.
Proof. by rewrite /tokens filter_app length_app. Qed.

(** A step of a thread with the number [t], at a program [x], either is no
    ghost step, keeps the ghost state and makes the weight go down, or is a
    step of thread [t] of [system.v]. Neither adds a wait on a signal that is
    set, and a wait on [s] spends one. *)
Lemma machine_step_cases t x 𝓥 ρ c fl obs lab κ e' ρ' c' fl' obs' lab' efs :
  program x →
  @language.prim_step waits_lang (WExpr t (mkExpr x 𝓥)) (WState ρ c fl obs lab) κ e'
    (WState ρ' c' fl' obs' lab') efs →
  (∀ s, s ∈ config_set c → tokens s obs' + waits_on s lab' ≤ tokens s obs) ∧
  ((lab' = None ∧ c' = c ∧ efs = [] ∧
    ∃ x' 𝓥', e' = WExpr t (mkExpr x' 𝓥') ∧ program x' ∧ weight x' < weight x) ∨
   (∃ k, lab' = Some (t, k) ∧ wstep c t k c' ∧
    (∃ x' 𝓥', e' = WExpr t (mkExpr x' 𝓥') ∧ program x') ∧
    ((efs = [] ∧ k ≠ Spawn) ∨ (k = Spawn ∧ ∃ body 𝓥', program body ∧
      efs = [WExpr (length (config_threads c)) (mkExpr body 𝓥')])))).
Proof.
  intros Hx Hstep.
  inversion Hstep as [K [t1 [x1 𝓥1]] [t2 [x2 𝓥2]] Hfill Hfill' Hbase]; subst.
  rewrite waits_fill in Hfill. injection Hfill as -> Hfill <-.
  rewrite waits_fill. subst x.
  assert (∀ y, program y → program (fill K y)) as Hfill_p.
  { intros y Hy. destruct (decide (is_rec x1 = false)) as [Hr|Hr].
    - destruct (fill_program true K x1 Hx Hr) as (_ & Hf & _). by apply Hf.
    - destruct x1; try done. exfalso. inversion Hbase; subst.
      match goal with H : nopro_lang.proph_step _ _ _ _ _ _ |- _ => inversion H; subst end.
      match goal with H : nopro_lang.base_step _ _ _ _ _ _ |- _ => inversion H; subst end;
        match goal with H : base.base_step _ _ _ _ _ _ |- _ => inversion H end. }
  inversion Hbase; subst.
  - (* A step of the machine of [lang.v]. *)
    split; [intros; simpl; lia|]. left. split; [done|]. split; [done|]. split; [done|].
    match goal with H : nopro_lang.proph_step _ _ _ _ _ _ |- _ => rename H into Hp end.
    assert (is_rec x1 = false) as Hr0.
    { destruct x1; try done. inversion Hp; subst.
      match goal with H : nopro_lang.base_step _ _ _ _ _ _ |- _ => inversion H; subst end;
        match goal with H : base.base_step _ _ _ _ _ _ |- _ => inversion H end. }
    destruct (proph_step_program true _ _ _ _ _ _ _ Hp) as (Hy & Hlt & Hr).
    { by destruct (fill_program true K x1 Hx Hr0). }
    exists (fill K x2), 𝓥2. split; [done|]. split.
    + destruct (fill_program true K x1 Hx Hr) as (Hx1 & Hf & _). by apply Hf.
    + destruct (fill_program true K x1 Hx Hr) as (_ & _ & [w Hw]). rewrite !Hw. lia.
  - split; [intros; simpl; lia|]. right. eexists. split; [done|].
    split; [by eapply after_call_step|]. split; [eexists _, _; split; [done|];
      apply Hfill_p; by eapply call_body_program|]. left. split; [done|discriminate].
  - split; [intros; simpl; lia|]. right. eexists. split; [done|].
    split; [by eapply after_self_call_step|]. split; [eexists _, _; split; [done|];
      apply Hfill_p; by eapply call_body_program|]. left. split; [done|discriminate].
  - split.
    { intros s' Hs'. rewrite !tokens_app /tokens /waits_on /=.
      rewrite filter_cons /=. destruct (decide (s = s')); simpl; lia. }
    right. eexists. split; [done|].
    split; [by eapply after_wait_step|]. split; [eexists _, _; split; [done|];
      apply Hfill_p; by eapply call_body_program|]. left. split; [done|discriminate].
  - split; [intros; simpl; lia|]. right. eexists. split; [done|].
    split; [by eapply after_return_step|]. split; [eexists _, _; split; [done|];
      apply Hfill_p; by destruct (value_shape true (of_val v) v (to_of_val v))|].
    left. split; [done|discriminate].
  - split; [intros; simpl; lia|]. right. eexists. split; [done|].
    split; [by eapply after_spawn_step|]. split; [eexists _, _; split; [done|];
      by apply Hfill_p|]. right. split; [done|]. by eexists _, _.
  - split; [intros; simpl; lia|]. right. eexists. split; [done|].
    split; [by eapply after_make_step|]. split; [eexists _, _; split; [done|];
      by apply Hfill_p|]. left. split; [done|discriminate].
  - split; [intros; simpl; lia|]. right. eexists. split; [done|].
    split; [by eapply after_set_step|]. split; [eexists _, _; split; [done|];
      apply Hfill_p; by destruct (value_shape true (of_val v) v (to_of_val v))|].
    left. split; [done|discriminate].
  - (* An observation: no ghost step. *)
    split.
    { intros s' Hs'. rewrite /observe /=.
      match goal with |- context [match ?o with Some _ => _ | None => _ end] =>
        destruct o as [s|]; [|simpl; lia] end.
      destruct (bool_decide _); simpl; [|lia].
      case_bool_decide as Hd; [|simpl; lia].
      rewrite /tokens filter_cons /=. rewrite decide_False; [lia|].
      simpl. intros ->. done. }
    left. split; [done|]. split; [done|]. split; [done|].
    eexists (fill K (of_val v)), _. split; [done|].
    destruct (fill_program true K _ Hx eq_refl) as (_ & Hf & [w Hw]).
    destruct (value_shape true (of_val v) v (to_of_val v)) as [Hpv Hwv].
    split; [by apply Hf|]. rewrite !Hw Hwv. simpl. lia.
Qed.

(** * Runs of the machine *)

Lemma sum_insert_lt (l : list nat) i a b :
  l !! i = Some a → b < a → sum_list (<[i := b]> l) < sum_list l.
Proof.
  revert i. induction l as [|x l IH]; intros [|i] Hi Hlt; simpl in *; try done.
  - injection Hi as ->. lia.
  - specialize (IH i Hi Hlt). lia.
Qed.

Lemma wstep_alive c t k c' :
  wstep c t k c' → ∃ f fs owed, config_threads c !! t = Some (Thread (f :: fs) owed).
Proof. apply step_top. Qed.

(** A step of the pool: thread [p] steps, and the threads it makes go at the
    end. *)
Definition pool_step (es : list wexpr) (σ : wstate) (p : nat) (es' : list wexpr) (σ' : wstate) :
    Prop :=
  ∃ e κ e' efs, es !! p = Some e ∧ @language.prim_step waits_lang e σ κ e' σ' efs ∧
    es' = <[p := e']> es ++ efs.

Lemma lookup_pool (es efs : list wexpr) p e' q :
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

Section machine_run.
  Context (configs : nat → list wexpr * wstate) (labels : nat → nat).

  Definition machine_run : Prop :=
    ∀ j, pool_step (configs j).1 (configs j).2 (labels j) (configs (S j)).1 (configs (S j)).2.

  (** A thread that is not a value takes a step later. *)
  Definition machine_fair : Prop :=
    ∀ j p e, (configs j).1 !! p = Some e → wto_val e = None → ∃ j', j ≤ j' ∧ labels j' = p.

  Definition ghost_state (j : nat) : wconfig := wstate_ghost (configs j).2.
  Definition observed (j : nat) : list (nat * nat) := wstate_observed (configs j).2.

  (** The label of the step at [j], where it is a ghost step. *)
  Definition ghost_label (j : nat) : option (nat * kind) := wstate_label (configs (S j)).2.

  (** A thread that has ended has no frame left in the ghost state. *)
  Definition machine_ended : Prop :=
    ∀ j p e, (configs j).1 !! p = Some e → is_Some (wto_val e) →
      ∀ f fs owed, config_threads (ghost_state j) !! wexpr_thread e ≠ Some (Thread (f :: fs) owed).

  Context (Hrun : machine_run).

  (** Every thread runs a program, and a thread of the ghost state with a
      frame is a thread of the pool. *)
  Record roots (es : list wexpr) (c : wconfig) : Prop := {
    roots_program : ∀ p e, es !! p = Some e → program (nopro_lang.expr_expr (wexpr_expr e));
    roots_alive : ∀ t f fs owed, config_threads c !! t = Some (Thread (f :: fs) owed) →
      ∃ p e, es !! p = Some e ∧ wexpr_thread e = t;
  }.

  Lemma roots_step es ρ c fl obs lab p es' ρ' c' fl' obs' lab' :
    roots es c → pool_step es (WState ρ c fl obs lab) p es' (WState ρ' c' fl' obs' lab') →
    roots es' c'.
  Proof.
    intros [Hprog Halive] (e & κ & e' & efs & Hp & Hstep & ->).
    assert (p < length es) as Hplen by (by eapply lookup_lt_Some).
    destruct e as [t [x 𝓥]].
    destruct (machine_step_cases _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Hprog _ _ Hp) Hstep)
      as [_ [(-> & -> & -> & x' & 𝓥' & -> & Hx' & _)|(k & -> & Hw & (x' & 𝓥' & -> & Hx') & Hefs)]].
    - constructor.
      + intros q e0. rewrite lookup_pool; [|done].
        destruct (decide (q = p)) as [->|Hne]; [by intros [= <-]|].
        destruct (decide (q < length es)); [by apply Hprog|by rewrite lookup_nil].
      + intros t0 f fs owed Ht0. destruct (Halive t0 f fs owed Ht0) as (p0 & e0 & Hp0 & <-).
        destruct (decide (p0 = p)) as [->|Hne].
        * rewrite Hp in Hp0. injection Hp0 as <-. exists p, (WExpr t (mkExpr x' 𝓥')).
          rewrite lookup_pool; [|done]. by rewrite decide_True.
        * exists p0, e0. rewrite lookup_pool; [|done].
          rewrite decide_False; [|done]. rewrite decide_True; [done|].
          by eapply lookup_lt_Some.
    - constructor.
      + intros q e0. rewrite lookup_pool; [|done].
        destruct (decide (q = p)) as [->|Hne]; [by intros [= <-]|].
        destruct (decide (q < length es)); [by apply Hprog|].
        destruct Hefs as [[-> _]|(_ & body & 𝓥b & Hb & ->)]; [by rewrite lookup_nil|].
        destruct (q - length es) as [|]; simpl; [|by rewrite lookup_nil].
        by intros [= <-].
      + intros t0 f fs owed Ht0.
        destruct (decide (t0 = t)) as [->|Hne].
        { exists p, (WExpr t (mkExpr x' 𝓥')). rewrite lookup_pool; [|done].
          by rewrite decide_True. }
        assert (t0 < length (config_threads c')) as Ht0len by (by eapply lookup_lt_Some).
        destruct (step_length _ _ _ _ _ _ _ _ Hw Ht0len) as [Hold|[-> ->]].
        * rewrite (step_other _ _ _ _ _ _ _ _ Hw Hne Hold) in Ht0.
          destruct (Halive t0 f fs owed Ht0) as (p0 & e0 & Hp0 & <-).
          destruct (decide (p0 = p)) as [->|Hnep].
          { rewrite Hp in Hp0. by injection Hp0 as <-. }
          exists p0, e0. rewrite lookup_pool; [|done].
          rewrite decide_False; [|done]. rewrite decide_True; [done|].
          by eapply lookup_lt_Some.
        * destruct Hefs as [[_ Hns]|(_ & body & 𝓥b & Hb & ->)]; [done|].
          exists (length es), (WExpr (length (config_threads c)) (mkExpr body 𝓥b)).
          rewrite lookup_pool; [|done].
          rewrite decide_False; [|lia]. rewrite decide_False; [|lia].
          by rewrite Nat.sub_diag.
  Qed.

  Context (Hroots : roots (configs 0).1 (ghost_state 0)).

  Lemma roots_at j : roots (configs j).1 (ghost_state j).
  Proof.
    induction j as [|j IH]; [done|].
    pose proof (Hrun j) as Hstep. unfold ghost_state in *.
    destruct (configs j) as [es [ρ c fl obs lab]], (configs (S j)) as [es' [ρ' c' fl' obs' lab']].
    by eapply roots_step.
  Qed.

  (** The weight of the threads of the pool. *)
  Definition pool_weight (es : list wexpr) : nat :=
    sum_list ((λ e, weight (nopro_lang.expr_expr (wexpr_expr e))) <$> es).

  (** What the step at [j] does. *)
  Lemma step_at j :
    ∃ t x 𝓥, (configs j).1 !! labels j = Some (WExpr t (mkExpr x 𝓥)) ∧ program x ∧
      (∀ q, q ≠ labels j → q < length (configs j).1 →
        (configs (S j)).1 !! q = (configs j).1 !! q) ∧
      (∀ s, s ∈ config_set (ghost_state j) →
        tokens s (observed (S j)) + waits_on s (ghost_label j) ≤ tokens s (observed j)) ∧
      ((ghost_label j = None ∧ ghost_state (S j) = ghost_state j ∧
        pool_weight (configs (S j)).1 < pool_weight (configs j).1 ∧
        ∃ x' 𝓥', (configs (S j)).1 !! labels j = Some (WExpr t (mkExpr x' 𝓥')) ∧
           weight x' < weight x) ∨
       (∃ k, ghost_label j = Some (t, k) ∧ wstep (ghost_state j) t k (ghost_state (S j)))).
  Proof.
    pose proof (Hrun j) as (e & κ & e' & efs & Hp & Hstep & Hes').
    pose proof (roots_at j) as [Hprog _].
    unfold ghost_label, ghost_state, observed in *.
    destruct (configs j) as [es [ρ c fl obs lab]], (configs (S j)) as [es'' [ρ' c' fl' obs' lab']].
    simpl in *. subst es''.
    assert (labels j < length es) as Hplen by (by eapply lookup_lt_Some).
    destruct e as [t [x 𝓥]].
    pose proof (Hprog _ _ Hp) as Hx. simpl in Hx.
    exists t, x, 𝓥. split; [done|]. split; [done|]. split.
    { intros q Hq Hqlen. rewrite lookup_pool; [|done].
      rewrite decide_False; [|done]. by rewrite decide_True. }
    destruct (machine_step_cases _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hx Hstep)
      as [Htok [(-> & -> & -> & x' & 𝓥' & -> & _ & Hlt)|(k & -> & Hw & _)]];
      (split; [done|]); [left|right; by eexists].
    split; [done|]. split; [done|]. rewrite app_nil_r. split.
    - unfold pool_weight. rewrite list_fmap_insert.
      apply (sum_insert_lt _ _ (weight x)); [|done]. by rewrite list_lookup_fmap Hp.
    - exists x', 𝓥'. rewrite list_lookup_insert_eq; [|done]. split; [done|lia].
  Qed.

  Lemma ghost_none j : ghost_label j = None → ghost_state (S j) = ghost_state j.
  Proof.
    intros Hn. destruct (step_at j) as (t & x & 𝓥 & _ & _ & _ & _ & [(_ & -> & _)|(k & Hk & _)]);
      [done|]. by rewrite Hn in Hk.
  Qed.

  Lemma ghost_some j t k : ghost_label j = Some (t, k) →
    wstep (ghost_state j) t k (ghost_state (S j)).
  Proof.
    intros Hk. destruct (step_at j) as (t' & x & 𝓥 & _ & _ & _ & _ & [(Hn & _)|(k' & Hk' & Hw)]).
    - by rewrite Hn in Hk.
    - rewrite Hk in Hk'. by injection Hk' as -> ->.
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
      destruct (step_at j) as (t & x & 𝓥 & _ & _ & _ & _ &
        [(Hn & Hst & Hw & _)|(k & Hk & Hstep)]).
      + apply (IH (S j)); [lia|by rewrite Hst].
      + destruct (wstep_alive _ _ _ _ Hstep) as (f & fs & owed & Ht).
        unfold no_thread_alive in Hnone. rewrite Forall_lookup in Hnone.
        by specialize (Hnone t _ Ht).
    - unfold no_thread_alive in Hsome. apply not_Forall_Exists in Hsome; [|apply _].
      apply Exists_exists in Hsome as ([[|f fs] owed] & Hin & Hne); simpl in Hne; [done|].
      apply list_elem_of_lookup in Hin as [t Ht]. by exists t, f, fs, owed.
  Qed.

  (** ** Once a signal is set, waits on it stop *)

  Lemma set_grows j j' s : j ≤ j' → s ∈ config_set (ghost_state j) → s ∈ config_set (ghost_state j').
  Proof.
    induction 1 as [|j' _ IH]; [done|]. intros Hs. specialize (IH Hs).
    destruct (step_at j') as (t & x & 𝓥 & _ & _ & _ & _ & [(_ & -> & _)|(k & _ & Hw)]); [done|].
    by apply (grows_set _ _ (grows_step _ _ _ _ _ _ _ Hw)).
  Qed.

  Definition wait_at (s i : nat) : bool := bool_decide (waits_on s (ghost_label i) = 1).

  (** After [s] is set, the waits on it are no more than the observations of
      it left then. *)
  Lemma waits_after_set j s n :
    s ∈ config_set (ghost_state j) → tokens s (observed j) ≤ n →
    ¬¬ ∃ N, ∀ j' t, N ≤ j' → ghost_label j' ≠ Some (t, Wait s).
  Proof.
    revert j. induction n as [|n IH]; intros j Hs Htok.
    all: apply (nn_cases (∃ j', j ≤ j' ∧ wait_at s j')).
    2,4: intros Hnone; apply nn_return; exists j; intros j' t Hj' Hw;
      apply Hnone; exists j'; split; [done|]; unfold wait_at; rewrite Hw /waits_on;
      by rewrite decide_True.
    all: intros [j1 [Hj1 Hw1]].
    all: destruct (least (λ i, j ≤ i ∧ wait_at s i) j1 (conj Hj1 Hw1)) as (m & _ & [Hm Hwm] & Hleast).
    all: assert (∀ i, j ≤ i → i ≤ m → tokens s (observed i) ≤ tokens s (observed j)) as Hmono.
    1,3: intros i Hi Him; induction Hi as [|i Hi IHi]; [done|];
      pose proof (step_at i) as (_ & _ & _ & _ & _ & _ & Htk & _);
      specialize (Htk s (set_grows j i s Hi Hs)); specialize (IHi ltac:(lia)); lia.
    all: pose proof (step_at m) as (_ & _ & _ & _ & _ & _ & Htk & _).
    all: specialize (Htk s (set_grows j m s Hm Hs)).
    all: assert (waits_on s (ghost_label m) = 1) as Hone
      by (unfold wait_at in Hwm; by apply bool_decide_spec in Hwm).
    all: pose proof (Hmono m Hm ltac:(lia)).
    - lia.
    - apply (IH (S m)); [apply (set_grows j (S m) s); [lia|done]|lia].
  Qed.

  (** ** Every thread of the ghost state with a frame steps later *)

  Context (Hfair : machine_fair) (Hended : machine_ended).

  Lemma quiet j j1 t p e th :
    j ≤ j1 →
    (∀ i, j ≤ i → i < j1 → labels i ≠ p ∧ ∀ k, ghost_label i ≠ Some (t, k)) →
    (configs j).1 !! p = Some e → config_threads (ghost_state j) !! t = Some th →
    (configs j1).1 !! p = Some e ∧ config_threads (ghost_state j1) !! t = Some th.
  Proof.
    induction 1 as [|j1 Hle IH]; intros Hq Hp Ht; [done|].
    destruct IH as [Hp1 Ht1]; [intros i ??; apply Hq; lia|done|done|].
    destruct (Hq j1 Hle ltac:(lia)) as [Hnp Hnt].
    destruct (step_at j1) as (t' & x & 𝓥 & Hp' & _ & Hother & _ & [(Hn & Hst & _)|(k & Hk & Hstep)]).
    - rewrite Hst. split; [|done]. rewrite Hother; [done|done|]. by eapply lookup_lt_Some.
    - split.
      + rewrite Hother; [done|done|]. by eapply lookup_lt_Some.
      + destruct (decide (t' = t)) as [->|Hne]; [by destruct (Hnt k)|].
        rewrite (step_other _ _ _ _ _ _ _ _ Hstep (not_eq_sym Hne)); [done|].
        by eapply lookup_lt_Some.
  Qed.

  Definition labelled (t i : nat) : bool :=
    match ghost_label i with Some (t', _) => bool_decide (t' = t) | None => false end.

  Lemma eventually_steps w : ∀ j t p x 𝓥 f fs owed,
    weight x < w →
    (configs j).1 !! p = Some (WExpr t (mkExpr x 𝓥)) →
    config_threads (ghost_state j) !! t = Some (Thread (f :: fs) owed) →
    ∃ j' k, j ≤ j' ∧ ghost_label j' = Some (t, k).
  Proof.
    induction w as [|w IH]; intros j t p x 𝓥 f fs owed Hw Hp Ht; [lia|].
    assert (wto_val (WExpr t (mkExpr x 𝓥)) = None) as Hnv.
    { destruct (wto_val _) eqn:Hv; [|done]. exfalso.
      by apply (Hended j p _ Hp ltac:(by eexists) f fs owed). }
    destruct (Hfair j p _ Hp Hnv) as (j1 & Hj1 & Hl1).
    destruct (least (λ i, j ≤ i ∧ labels i = p) j1 (conj Hj1 Hl1))
      as (j2 & _ & [Hj2 Hl2] & Hleast).
    destruct (decide (Exists (λ i, j ≤ i ∧ labelled t i) (seq 0 j2))) as [Hsome|Hnone].
    { apply Exists_exists in Hsome as (i & _ & Hi & Hl).
      unfold labelled in Hl. destruct (ghost_label i) as [[t' k]|] eqn:Hk; [|done].
      apply bool_decide_spec in Hl as ->. by exists i, k. }
    destruct (quiet j j2 t p (WExpr t (mkExpr x 𝓥)) (Thread (f :: fs) owed) Hj2)
      as [Hp2 Ht2]; [|exact Hp|exact Ht|].
    { intros i ??. split; [intros Heq; by apply (Hleast i)|].
      intros k Hk. apply Hnone. apply Exists_exists. exists i.
      split; [apply elem_of_seq; lia|]. split; [done|].
      unfold labelled. rewrite Hk. by apply bool_decide_spec. }
    destruct (step_at j2) as (t' & x' & 𝓥' & Hp' & _ & _ & _ & Hcase).
    rewrite Hl2 Hp2 in Hp'. injection Hp' as <- <- <-.
    destruct Hcase as [(Hn & Hst & _ & x'' & 𝓥'' & Hp'' & Hlt)|(k & Hk & _)].
    - destruct (IH (S j2) t p x'' 𝓥'' f fs owed) as (j' & k & ? & ?); [lia|by rewrite -Hl2|
        by rewrite Hst|].
      exists j', k. split; [lia|done].
    - exists j2, k. split; [lia|done].
  Qed.

  Lemma first_alive_steps j t f fs owed :
    config_threads (ghost_state j) !! t = Some (Thread (f :: fs) owed) →
    ∃ j' k, j ≤ j' ∧ ghost_label j' = Some (t, k).
  Proof.
    intros Ht. destruct (roots_alive _ _ (roots_at j) t f fs owed Ht) as (p & [t' [x 𝓥]] & Hp & Ht').
    simpl in Ht'. subst t'.
    apply (eventually_steps (S (weight x)) j t p x 𝓥 f fs owed); [lia|done|done].
  Qed.

  (** * The ghost steps, in order *)

  Definition ghost_at (i : nat) : bool := if ghost_label i is Some _ then true else false.

  Definition first_after (j j' : nat) : Prop :=
    j ≤ j' ∧ ghost_at j' ∧ Forall (λ i, ghost_at i = false) (seq j (j' - j)).

  Lemma first_after_exists j : ∃ j', first_after j j'.
  Proof.
    destruct (some_alive j) as (t & f & fs & owed & Ht).
    destruct (first_alive_steps j t f fs owed Ht) as (j1 & k & Hj1 & Hk).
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
    pose proof (ghost_some _ _ _ Hl) as Hstep. unfold abstract_config.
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
    destruct (first_alive_steps (nth_ghost n) t f fs owed Ht) as (j & k & Hj & Hk).
    destruct (nth_ghost_all n j Hj) as (m & Hm & Heq); [unfold ghost_at; by rewrite Hk|].
    exists m. split; [done|]. pose proof (abstract_label_eq m) as Hl.
    rewrite Heq Hk in Hl. injection Hl as <-. done.
  Qed.

  Lemma abstract_visible : visible abstract_config abstract_label.
  Proof.
    intros s n Hs. apply (nn_bind _ _ (waits_after_set (nth_ghost n) s _ Hs (le_n _))).
    intros [N HN]. apply nn_return.
    exists N. intros m Hm Hw. pose proof (abstract_label_eq m) as Hl.
    destruct (abstract_label m) as [t k]. simpl in Hw. subst k.
    apply (HN (nth_ghost m) t); [pose proof (nth_ghost_ge m); lia|done].
  Qed.
End machine_run.

(** The theorem: a fair run of the machine of the rule of waits, from one
    thread that runs a program, in which a thread that ends has no frame left,
    is no run: every such run is finite. *)
Theorem machine_no_fair_infinite_run (e0 : expr) 𝓥0 ρ0 ceiling rank configs labels :
  program e0 → shortlex rank ceiling →
  configs 0 = ([WExpr 0 (mkExpr e0 𝓥0)], WState ρ0 (initial ceiling rank) ∅ [] None) →
  machine_run configs labels → machine_fair configs labels → machine_ended configs →
  False.
Proof.
  intros He0 Hr Hinit Hrun Hfair Hended.
  assert (roots (configs 0).1 (ghost_state configs 0)) as Hroots.
  { unfold ghost_state. rewrite Hinit. constructor; simpl.
    - intros [|p] e; simpl; [by intros [= <-]|by rewrite lookup_nil].
    - intros [|t] f fs owed; simpl; [|by rewrite lookup_nil].
      intros _. by exists 0, (WExpr 0 (mkExpr e0 𝓥0)). }
  apply (no_fair_infinite_run shortlex shortlex shortlex_wf shortlex_wf shortlex_trans
    ceiling rank (abstract_config configs labels Hrun Hroots Hfair Hended)
    (abstract_label configs labels Hrun Hroots Hfair Hended)); [done| | | |].
  - rewrite (abstract_initial configs labels Hrun Hroots Hfair Hended).
    unfold ghost_state. by rewrite Hinit.
  - apply abstract_run.
  - apply abstract_fair.
  - apply abstract_visible.
Qed.

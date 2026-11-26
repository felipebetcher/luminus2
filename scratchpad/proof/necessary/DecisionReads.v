(* What `decision_reads_kept` (BarrierStays.v) rests on.

   Whether a task can step reads its view alone: the groups on its
   group's chain, each but for the facts it cannot see, and which facts
   it sees (`step_reads_its_view`). A task sees a fact of its own block,
   or of a block that has left (`visible`). Every read of a step goes
   through the chain: a fact by `held`, a class and a decision by the
   layers' equalities, a conflict by the marks of the chain, a hole made
   by the chain's layers, and where a tell is taken by the kinds on the
   chain and the tries around the frame, which are on it too. *)
From Stdlib Require Import List Bool.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.lemmas.Foundations.
From Proof Require fixpoint.lemmas.Chains fixpoint.lemmas.Reads.
Import ListNotations.

Section StepReads.
Variable L : language.

(* [t] sees [f]: its own block's fact, or one whose block has left. *)
Definition visible (s : state) (t : task) (f : fact) : bool := block_eqb (owner L f) (works_for t) || gone s (owner L f).

(* [s2] holds the group [s] holds at [y], or none where [s] holds none,
   but for the facts [t] does not see. *)
Definition layer_same (s s2 : state) (t : task) (y : list nat) : Prop :=
  match find_group s y, find_group s2 y with
  | None, None => True
  | Some h, Some h2 => h2 = with_facts h (facts h2) /\
                       forall f, visible s t f = true -> assoc fact_eqb (facts h2) f = assoc fact_eqb (facts h) f
  | _, _ => False
  end.

(* [s2] holds [t]'s view as [s] does, and [t] sees the same facts. *)
Definition view_same (s s2 : state) (t : task) : Prop :=
  (forall y, In y (chain s (group_of t)) -> layer_same s s2 t y) /\ (forall f, visible s2 t f = visible s t f).

Lemma forallb_ext_in {A} (f g : A -> bool) l : (forall x, In x l -> f x = g x) -> forallb f l = forallb g l.
Proof. induction l as [|a l IH]; intros H; cbn; [reflexivity|]. rewrite H by now left. now rewrite IH by (intros; apply H; now right). Qed.

Lemma flat_map_ext_in {A B} (f g : A -> list B) l : (forall x, In x l -> f x = g x) -> flat_map f l = flat_map g l.
Proof. induction l as [|a l IH]; intros H; cbn; [reflexivity|]. rewrite H by now left. now rewrite IH by (intros; apply H; now right). Qed.

(* In a well-formed state a group is found by its name. *)
Lemma found_by_name s h : wf L s -> In h (groups s) -> find_group s (gid h) = Some h.
Proof.
  intros W Hh. unfold find_group. destruct (find (fun x => same_path (gid x) (gid h)) (groups s)) as [x|] eqn:F.
  - apply find_some in F as [Hx Ex]. apply same_path_eq in Ex. f_equal. exact (names_apart_one s x h (wf_names_apart L s W) Hx Hh Ex).
  - exfalso. apply (find_none _ _ F h) in Hh. rewrite Reads.same_path_refl in Hh. discriminate.
Qed.

(* A read of a group that does not read its facts. *)
Lemma layer_read {A} s s2 t y (F : group -> A) d : layer_same s s2 t y -> (forall h fs, F (with_facts h fs) = F h) ->
  match find_group s2 y with Some h => F h | None => d end = match find_group s y with Some h => F h | None => d end.
Proof.
  unfold layer_same. destruct (find_group s y) as [h|], (find_group s2 y) as [h2|]; try tauto.
  intros (E & _) HF. rewrite E, HF. reflexivity.
Qed.

Lemma layer_facts_same s s2 t y f : layer_same s s2 t y -> visible s t f = true ->
  assoc fact_eqb (layer_facts s2 y) f = assoc fact_eqb (layer_facts s y) f.
Proof.
  unfold layer_same, layer_facts. destruct (find_group s y) as [h|], (find_group s2 y) as [h2|]; try tauto.
  intros (_ & A) V. exact (A f V).
Qed.

Lemma layer_same_sym s s2 t y : (forall f, visible s2 t f = visible s t f) -> layer_same s s2 t y -> layer_same s2 s t y.
Proof.
  unfold layer_same. intros V. destruct (find_group s y) as [h|], (find_group s2 y) as [h2|]; try tauto.
  intros (E & A). split.
  - rewrite E. destruct h; reflexivity.
  - intros f Vf. rewrite V in Vf. symmetry. exact (A f Vf).
Qed.

Section Same.
Variables (s s2 : state) (t : task).
Hypothesis W : wf L s.
Hypothesis W2 : wf L s2.
Hypothesis V : view_same s s2 t.
Let g := group_of t.

(* The chain of each group on [t]'s chain is the same in both. *)
Lemma view_chains y : In y (chain s g) -> chain s2 y = chain s y.
Proof.
  intros Hy. pose proof (Reads.wf_rooted L s W) as R. unfold chain at 1 2. apply Reads.climb_same.
  - exact (Chains.chain_stops L s y W R).
  - exact (Chains.chain_stops L s2 y W2 (Reads.wf_rooted L s2 W2)).
  - intros z Hz. apply (layer_read s s2 t z up []); [|reflexivity].
    apply (proj1 V). exact (Chains.chain_suffix L s g y W R Hy z Hz).
Qed.

Lemma view_chain : chain s2 g = chain s g.
Proof. apply view_chains, chain_has. Qed.

Lemma view_failed y : In y (chain s g) -> failed_at s2 y = failed_at s y.
Proof.
  intros Hy. unfold failed_at. rewrite (view_chains y Hy). apply Reads.existsb_ext_in. intros z Hz.
  apply (layer_read s s2 t z is_failed false); [|reflexivity].
  apply (proj1 V). exact (Chains.chain_suffix L s g y W (Reads.wf_rooted L s W) Hy z Hz).
Qed.

Lemma view_store : store_at s2 g = store_at s g.
Proof.
  unfold store_at. rewrite view_chain. apply flat_map_ext_in. intros y Hy.
  exact (layer_read s s2 t y equations [] (proj1 V y Hy) (fun _ _ => eq_refl)).
Qed.

Lemma view_same_class a b : same_class s2 g a b = same_class s g a b.
Proof. unfold same_class, class_of. now rewrite view_store. Qed.

Lemma view_conflicting x : conflicting_in L s2 g x = conflicting_in L s g x.
Proof.
  unfold conflicting_in, marked, marked_as, entries_around. rewrite view_chain.
  rewrite (flat_map_ext_in _ (fun h => match find_group s h with Some k => met_here k | None => [] end));
    [|intros y Hy; exact (layer_read s s2 t y met_here [] (proj1 V y Hy) (fun _ _ => eq_refl))].
  apply Reads.existsb_ext_in. intros e _. destruct (snd e) as [y|]; [|reflexivity].
  unfold same_subject. destruct (subject_of L x), y; try reflexivity. now rewrite view_same_class.
Qed.

Lemma view_held f : visible s t f = true -> held L s2 g f = held L s g f.
Proof.
  intros Vf. unfold held. rewrite view_chain. assert (H : forall y, In y (chain s g) -> layer_same s s2 t y) by exact (proj1 V). revert H.
  generalize (chain s g) as l. induction l as [|y l IH]; intros H; cbn; [reflexivity|].
  rewrite (layer_facts_same s s2 t y f (H y (or_introl eq_refl)) Vf), IH by (intros; apply H; now right). reflexivity.
Qed.

Lemma view_seen f : seen L s2 t f = seen L s t f.
Proof.
  unfold seen. pose proof (proj2 V f) as E. unfold visible in E. rewrite E.
  destruct (block_eqb _ _ || gone s _) eqn:Vf; [|reflexivity]. now apply view_held.
Qed.

Lemma view_decision x : decision_of L s2 g x = decision_of L s g x.
Proof.
  unfold decision_of. rewrite view_chain. cbv zeta. assert (H : forall y, In y (chain s g) -> layer_same s s2 t y) by exact (proj1 V). revert H.
  generalize (chain s g) as l. induction l as [|y l IH]; intros H; cbn; [reflexivity|].
  assert (E : layer_equations s2 y = layer_equations s y)
    by exact (layer_read s s2 t y equations [] (H y (or_introl eq_refl)) (fun _ _ => eq_refl)).
  rewrite E. destruct (flat_map _ (layer_equations s y)) eqn:D; cbn; rewrite ?E, ?D; [|reflexivity].
  apply IH. intros; apply H; now right.
Qed.

Lemma view_made_around x : made_around s2 g x = made_around s g x.
Proof.
  unfold made_around. rewrite view_chain. apply Reads.existsb_ext_in. intros y Hy.
  unfold made_of. now rewrite (layer_read s s2 t y made [] (proj1 V y Hy) (fun _ _ => eq_refl)).
Qed.

Lemma view_class_head x : class_head L s2 g x = class_head L s g x.
Proof. unfold class_head, class_values, class_of. now rewrite view_store. Qed.

Lemma view_head_read x : head_read_of L s2 g x = head_read_of L s g x.
Proof. unfold head_read_of. now rewrite view_class_head, view_decision. Qed.

Lemma view_frozen_at x : frozen_at s2 g x = frozen_at s g x.
Proof.
  unfold frozen_at. rewrite view_chain.
  assert (E : forall y, In y (chain s g) ->
    match find_group s2 y with Some h => assoc target_eqb (frozen h) x | None => None end =
    match find_group s y with Some h => assoc target_eqb (frozen h) x | None => None end)
    by (intros y Hy; apply (layer_read s s2 t y (fun h => assoc target_eqb (frozen h) x) None (proj1 V y Hy)); intros h fs; destruct h; reflexivity).
  revert E. generalize (chain s g) as l. induction l as [|y l IH]; intros E; [reflexivity|]. cbn [find]. cbv beta.
  pose proof (E y (or_introl eq_refl)) as Ey. rewrite Ey.
  destruct (match find_group s y with Some h => assoc target_eqb (frozen h) x | None => None end) eqn:D; cbv beta iota.
  - rewrite ?Ey, ?D. reflexivity.
  - apply IH. intros z Hz. apply E. now right.
Qed.

Lemma frozen_at_in_chain s0 g0 x y v : frozen_at s0 g0 x = Some (y, v) -> In y (chain s0 g0).
Proof.
  unfold frozen_at. destruct (find _ (chain s0 g0)) as [z|] eqn:F; [|discriminate].
  apply find_some in F as [Hz _]. destruct (match find_group s0 z with Some h => _ | None => _ end); cbn; [|discriminate].
  intros E; injection E as <- _. exact Hz.
Qed.

Lemma view_frozen_read : frozen_read s2 t = frozen_read s t.
Proof.
  unfold frozen_read. destruct (barrier_target (program t)) as [x|]; [|reflexivity]. fold g.
  rewrite view_frozen_at. destruct (frozen_at s g x) as [[y v]|] eqn:Fz; [|reflexivity].
  pose proof (frozen_at_in_chain s g x y v Fz) as Hy.
  unfold after_conflicts, entries_around. rewrite (view_chains y Hy).
  rewrite (flat_map_ext_in _ (fun h => match find_group s h with Some k => met_here k | None => [] end)); [reflexivity|].
  intros z Hz. apply (layer_read s s2 t z met_here [] (proj1 V z (Chains.chain_suffix L s g y W (Reads.wf_rooted L s W) Hy z Hz))).
  intros; reflexivity.
Qed.

Lemma view_read : read L s2 t = read L s t.
Proof.
  unfold read. fold g. destruct (program t); try reflexivity;
    rewrite ?view_conflicting, ?view_seen, ?view_head_read, ?view_class_head, ?view_decision; reflexivity.
Qed.

Lemma view_kinds y : In y (chain s g) -> kind_at s2 y = kind_at s y.
Proof. intros Hy. exact (layer_read s s2 t y kind_of_group Root (proj1 V y Hy) (fun _ _ => eq_refl)). Qed.

Lemma view_frame : frame_of s2 g = frame_of s g.
Proof.
  unfold frame_of. rewrite view_chain. f_equal. apply filter_ext_in. intros y Hy. unfold through. now rewrite view_kinds.
Qed.
End Same.

Lemma view_same_sym s s2 t : wf L s -> wf L s2 -> view_same s s2 t -> view_same s2 s t.
Proof.
  intros W W2 V. split; [|intros f; symmetry; apply (proj2 V)].
  intros y Hy. rewrite (view_chain s s2 t W W2 V) in Hy. apply layer_same_sym; [apply V|]. exact (proj1 V y Hy).
Qed.

(* A try around the frame that takes a tell in [s] takes it in [s2]. *)
Lemma view_takes_tell_one s s2 t f : wf L s -> wf L s2 -> view_same s s2 t ->
  takes_tell L s (group_of t) f = true -> takes_tell L s2 (group_of t) f = true.
Proof.
  intros W W2 V. unfold takes_tell. rewrite (view_frame s s2 t W W2 V).
  set (g := group_of t). pose proof (Reads.frame_in s g) as Hfr. rewrite (view_kinds s s2 t V _ Hfr).
  set (fr := frame_of s g) in *.
  destruct (kind_at s fr); try (intros H; exact H); (destruct (whole L f); [|intros H; exact H]); intros H;
    apply existsb_exists in H as (h & Hh & E); apply existsb_exists;
    (destruct (kind_of_group h) eqn:Kh; try discriminate E);
    repeat rewrite andb_true_iff in E; destruct E as ((Eb & Ew) & Ef);
    (assert (Hhg : In (gid h) (chain s g))
       by (unfold within in Ew; apply existsb_exists in Ew as (z & Hz & Ez); apply same_path_eq in Ez; subst z;
           exact (Chains.chain_suffix L s g fr W (Reads.wf_rooted L s W) Hfr _ Hz)));
    pose proof (proj1 V _ Hhg) as Lh; unfold layer_same in Lh;
    rewrite (found_by_name s h W Hh) in Lh;
    (destruct (find_group s2 (gid h)) as [h2|] eqn:F2; [|contradiction]); destruct Lh as (E2 & _);
    apply find_group_some in F2 as [Hh2 G2];
    exists h2; (split; [exact Hh2|]); rewrite E2; cbn [kind_of_group with_facts gid]; rewrite Kh, Eb; cbn [andb];
    rewrite <- (view_failed s s2 t W W2 V _ Hhg) in Ef;
    unfold within; rewrite (view_chains s s2 t W W2 V fr Hfr);
    unfold within in Ew; rewrite Ew, Ef; reflexivity.
Qed.

Lemma view_takes_tell s s2 t f : wf L s -> wf L s2 -> view_same s s2 t ->
  takes_tell L s2 (group_of t) f = takes_tell L s (group_of t) f.
Proof.
  intros W W2 V. destruct (takes_tell L s (group_of t) f) eqn:T.
  - exact (view_takes_tell_one s s2 t f W W2 V T).
  - destruct (takes_tell L s2 (group_of t) f) eqn:T2; [|reflexivity].
    rewrite (view_takes_tell_one s2 s t f W2 W (view_same_sym s s2 t W W2 V) T2) in T. discriminate.
Qed.

(* Whether a task can step reads its view alone. *)
Theorem step_reads_its_view s s2 i i2 t : wf L s -> wf L s2 -> view_same s s2 t ->
  (step_task L s i t = None <-> step_task L s2 i2 t = None).
Proof.
  intros W W2 V. pose proof (view_failed s s2 t W W2 V _ (chain_has _ _)) as F.
  unfold step_task. destruct (waits_for_ever t); [tauto|]. destruct (ready_choice L t); [tauto|]. rewrite F. destruct (failed_at s (group_of t)); [tauto|].
  rewrite (view_read s s2 t W W2 V), (view_frozen_read s s2 t W W2 V).
  Ltac both := repeat (match goal with |- context [match ?x with _ => _ end] =>
                        lazymatch x with context [match _ with _ => _ end] => fail | _ => destruct x end end; cbv iota beta);
                try tauto; split; intros E; discriminate E.
  destruct (program t) eqn:P; cbv zeta; try (split; discriminate); try (split; reflexivity).
  - (* Ret *) both.
  - (* the reads *) both.
  - both.
  - (* HeadOf *) rewrite (view_head_read s s2 t W W2 V). destruct (frozen_read s t) as [[p from]|]; [split; intros E; discriminate E|]. both.
  - both.
  - (* Tell *) destruct (keeping (stack t) _); [split; discriminate|];
      (destruct (holes_in L (S (depth L v)) v) as [hs|]; [|split; discriminate]);
      rewrite (forallb_ext_in _ _ _ (fun y _ => view_made_around s s2 t W W2 V y)); both.
  - (* TellFact *) unfold fact_told. cbv zeta. rewrite (view_takes_tell s s2 t f W W2 V).
    destruct (takes_tell L s (group_of t) f); [both|].
    destruct (block_eqb (owner L f) (works_for t)) eqn:B; cbn [negb]; [|both].
    rewrite (view_held s s2 t W W2 V f) by (unfold visible; now rewrite B). both.
  - (* Decide *) rewrite (view_made_around s s2 t W W2 V). both.
  - (* Post *) both.
  - (* Attempt *) both.
  - (* SettledValue *) both.
  - (* WholeValue *) both.
Qed.
End StepReads.

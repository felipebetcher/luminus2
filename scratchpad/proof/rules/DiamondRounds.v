(* The diamond where a round is kept as its rule answers (`Kept`): what
   still runs in it goes on in its frame.

   A round kept is its answer set and the task that gave it gone
   (`answered`, a simple edit), then the round kept into the group around
   (`keep`). Its layer joins there whole (`kept_fields`), or a join refuses
   and the attempt around fails (`kept_split`), which takes the answer
   with it (`drop_answered_alike`). The six cases of the diamond with a
   round kept are at the end, each with the other step outside the round
   or inside it. A task inside the round goes on in
   the group around, or in its own group with the round gone from its
   chain, and decides as it did (`views_grow_kept`, `decide_moved`). Two
   steps that write into one group meet there: the joins give one value
   in either order, and where one order refuses and the other does not,
   the machine the other order reaches is consistent and holds both
   values, so they join. *)
From Stdlib Require Import List Arith Bool Permutation Lia Cantor.
From Proof Require Import Design Machine Invariants Independence Alike Respect Diamond Unrounded DiamondTasks DiamondGroups.
From Proof Require Preserved.
Import ListNotations.

Section DiamondRounds.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable whole : nat -> option nat.
Variable cells_of : nat -> list nat.
Variable shape_of : nat -> shape.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
Hypothesis laws : join_laws improve.
Hypothesis kept : final_is_kept improve final.

Local Abbreviation step_task := (step_task improve final cells_of shape_of rule declare).
Local Abbreviation group_step := (group_step improve final whole cells_of shape_of rule declare).
Local Abbreviation enabled := (enabled improve final whole cells_of shape_of rule declare).
Local Abbreviation does := (does improve final whole cells_of shape_of rule declare).
Local Abbreviation settled := (settled improve final cells_of shape_of rule declare).
Local Abbreviation stable := (stable improve final cells_of shape_of rule declare).
Local Abbreviation stable_in := (stable_in improve final cells_of shape_of rule declare).
Local Abbreviation can_step := (can_step improve final cells_of shape_of rule declare).
Local Abbreviation deferring := (deferring improve final cells_of shape_of rule declare).
Local Abbreviation reached := (reached improve final whole cells_of shape_of rule declare).
Local Abbreviation meet := (meet improve final whole cells_of shape_of rule declare).
Local Abbreviation keep := (keep improve shape_of).
Local Abbreviation held := (held improve).
Local Abbreviation held_whole := (held_whole improve whole).
Local Abbreviation held_whole_eq := (DiamondGroups.held_whole_eq improve whole).
Local Abbreviation decide := (decide improve final cells_of shape_of rule declare).
Local Abbreviation resolve := (resolve improve declare).
Local Abbreviation sees := (sees improve).
Local Abbreviation do_edit := (do_edit improve).
Local Abbreviation grown := (grown improve).
Local Abbreviation simple_from := (simple_from improve).
Local Abbreviation change_ok := (change_ok improve).
Local Abbreviation leave_ok := (leave_ok improve).
Local Abbreviation joins_well := (joins_well improve).
Local Abbreviation joins := (joins improve).
Local Abbreviation keepable := (keepable improve).
Local Abbreviation told_decision := (told_decision improve).
Local Abbreviation merged := (merged improve).
Local Abbreviation plan_of := (plan_of improve final whole cells_of shape_of rule declare).
Local Abbreviation do_plan := (do_plan improve whole).
Local Abbreviation ctx := (ctx improve final whole cells_of shape_of rule declare).
Local Abbreviation step_from := (step_from improve final whole cells_of shape_of rule declare).
Local Abbreviation meet_from := (meet_from improve final whole cells_of shape_of rule declare).
Local Abbreviation reached_edit := (reached_edit improve final whole cells_of shape_of rule declare).
Local Abbreviation leave_ok_of := (leave_ok_of improve).
Local Abbreviation decide_leave := (decide_leave improve final cells_of shape_of rule declare).
Local Abbreviation resolve_leave := (resolve_leave improve declare).
Local Abbreviation in_leave_tasks := (in_leave_tasks improve final whole cells_of shape_of rule declare).
Local Abbreviation leave_obs := (leave_obs improve final whole cells_of shape_of rule declare).
Local Abbreviation find_leave := (find_leave improve final whole cells_of shape_of rule declare).
Local Abbreviation chain_leave := (chain_leave improve final whole cells_of shape_of rule declare).
Local Abbreviation block_alone_iff := (block_alone_iff whole cells_of shape_of rule declare).
Local Abbreviation alike_sym' := (alike_sym' whole cells_of shape_of rule declare).
Local Abbreviation alike_trans' := (alike_trans' whole cells_of shape_of rule declare).
Local Abbreviation block_alone_drop := (block_alone_drop improve whole cells_of shape_of rule declare).
Local Abbreviation leave_drop_alike := (leave_drop_alike improve final whole cells_of shape_of rule declare).
Local Abbreviation keep_within_joined := (keep_within_joined improve final whole cells_of shape_of rule declare).
Local Abbreviation attempt_of_props := (attempt_of_props improve).
Local Abbreviation machines_alike_refl := (machines_alike_refl whole cells_of shape_of rule declare).
Local Abbreviation reached_layers_home := (reached_layers_home improve final whole cells_of shape_of rule declare).
Local Abbreviation reached_tries := (reached_tries improve final whole cells_of shape_of rule declare).
Local Abbreviation reached_gives_back_inside := (reached_gives_back_inside improve final whole cells_of shape_of rule declare).
Local Abbreviation layers_apart := (layers_apart improve).
Local Abbreviation frame_not_root := (frame_not_root improve).
Local Abbreviation sees_under := (sees_under improve).
Local Abbreviation sees_root := (sees_root improve).
Local Abbreviation wf_keepable := (wf_keepable improve).
Local Abbreviation root_after_alike := (root_after_alike whole cells_of shape_of rule declare).
Local Abbreviation keep_outside_joined := (keep_outside_joined improve final whole cells_of shape_of rule declare).
Local Abbreviation tasks_in := (tasks_in improve).
Local Abbreviation below := (Design.up improve).
Local Abbreviation kept_as := (DiamondGroups.kept_as improve).
Local Abbreviation merged_comm := (DiamondGroups.merged_comm improve laws).
Local Abbreviation kept_kept_as := (DiamondGroups.kept_kept_as improve whole cells_of shape_of rule declare laws).
Local Abbreviation kept_as_found := (DiamondGroups.kept_as_found improve).
Local Abbreviation leave_kept_as := (DiamondGroups.leave_kept_as improve final whole cells_of shape_of rule declare).
Local Abbreviation grown_kept_as := (DiamondGroups.grown_kept_as improve laws).
Local Abbreviation simple_kept_as := (DiamondGroups.simple_kept_as improve).
Local Abbreviation kept_at_name_alike := (DiamondGroups.kept_at_name_alike improve whole cells_of shape_of rule declare).
Local Abbreviation ended_absorbs_kept_as := (DiamondGroups.ended_absorbs_kept_as improve).
Local Abbreviation ended_kept_as := (DiamondGroups.ended_kept_as improve whole cells_of shape_of rule declare).
Local Abbreviation back_not_apart := (DiamondGroups.back_not_apart improve).
Local Abbreviation back_not_holder := (DiamondGroups.back_not_holder improve).
Local Abbreviation open_kept_as := (DiamondGroups.open_kept_as improve whole cells_of shape_of rule declare).
Local Abbreviation again_kept_as := (DiamondGroups.again_kept_as improve whole cells_of shape_of rule declare).
Local Abbreviation choose_kept_as := (DiamondGroups.choose_kept_as improve whole cells_of shape_of rule declare).
Local Abbreviation keep_joins_layers := (DiamondGroups.keep_joins_layers improve laws).
Local Abbreviation woken_kept_as := (DiamondGroups.woken_kept_as improve).
Local Abbreviation task_off_line := (task_off_line improve final whole cells_of shape_of rule declare).
Local Abbreviation made_inside_kept := (made_inside_kept improve).
Local Abbreviation kept_ended := (kept_ended improve).
Local Abbreviation gctx := (gctx improve final whole cells_of shape_of rule declare).
Local Abbreviation group_after := (group_after improve final whole cells_of shape_of rule declare laws kept).
Local Abbreviation task_after_plan := (task_after_plan improve final whole cells_of shape_of rule declare laws kept).
Local Abbreviation drop_absorbs_plan := (drop_absorbs_plan improve final whole cells_of shape_of rule declare laws).
Local Abbreviation drop_plan_alike := (drop_plan_alike improve final whole cells_of shape_of rule declare laws kept).
Local Abbreviation task_in_plan := (task_in_plan improve final whole cells_of shape_of rule declare laws).
Local Abbreviation grown_drop := (grown_drop improve laws).
Local Abbreviation drop_absorbs_drop := (drop_absorbs_drop improve).
Local Abbreviation drop_drop_alike := (drop_drop_alike improve).
Local Abbreviation decide_grown := (decide_grown improve final whole cells_of shape_of rule declare laws kept).
Local Abbreviation resolve_drop_grown := (resolve_drop_grown improve declare laws).
Local Abbreviation attempt_of_grown := (attempt_of_grown improve).
Local Abbreviation sees_reads := (sees_reads improve).
Local Abbreviation sees_makers := (sees_makers improve).
Local Abbreviation reached_shaped := (reached_shaped improve final whole cells_of shape_of rule declare).
Local Abbreviation resolve_same := (resolve_same improve declare).
Local Abbreviation told_decision_same := (told_decision_same improve).
Local Abbreviation resolve_simple := (resolve_simple improve final cells_of shape_of rule declare laws).
Local Abbreviation drop_absorbs_simple := (drop_absorbs_simple improve).
Local Abbreviation drop_simple_alike := (drop_simple_alike improve).
Local Abbreviation find_group_simple_old := (find_group_simple_old improve).
Local Abbreviation simple_fresh := (simple_fresh improve).

(* A layer joined whole: each of its facts joined well. *)
Lemma joins_inl_well m u hu xs m1 :
  find_group m u = Some hu -> NoDup (map fst xs) -> joins m u xs = inl m1 ->
  forall f v, In (f, v) xs -> joins_well m u hu f v.
Proof.
  intros Hu. revert m1. induction xs as [| [f v] xs IH]; intros m1 N J f' v' Hin; [destruct Hin |].
  simpl in N. inversion N as [| ? ? Nf N1]; subst.
  simpl in J. destruct (joins m u xs) as [m0 |] eqn:J0; [| discriminate].
  assert (Wx : forall f v, In (f, v) xs -> joins_well m u hu f v) by (intros f0 v0 H; exact (IH m0 N1 eq_refl f0 v0 H)).
  destruct Hin as [E | Hin]; [| apply Wx; exact Hin].
  injection E as <- <-.
  destruct (joins_spec improve m u hu xs Hu N1 Wx) as (m0' & L0 & J0' & At & Aw & Ai & Ax & Av & Al & Fg & Fl).
  rewrite J0 in J0'. injection J0' as <-.
  assert (U : forall y, up_of m0 y = up_of m y).
  { intro y. unfold up_of. rewrite Fg. destruct (same_path y u) eqn:E; [| reflexivity].
    apply same_path_true in E. subst. rewrite Hu. reflexivity. }
  assert (K : forall y, kind_of m0 y = kind_of m y).
  { intro y. unfold kind_of. rewrite Fg. destruct (same_path y u) eqn:E; [| reflexivity].
    apply same_path_true in E. subst. rewrite Hu. reflexivity. }
  assert (Nfx : find xs f = None).
  { destruct (find xs f) eqn:E2; [| reflexivity]. exfalso. apply Nf.
    clear -E2. induction xs as [| [a b] xs IH]; simpl in *; [discriminate |].
    destruct (Nat.eqb f a) eqn:E; [left; apply Nat.eqb_eq in E; congruence | right; apply IH; assumption]. }
  assert (Lf : forall y, find (layer_of m0 y) f = find (layer_of m y) f).
  { intro y. unfold layer_of. rewrite Fg. destruct (same_path y u) eqn:E; [| reflexivity].
    apply same_path_true in E. subst. rewrite Hu. simpl. rewrite Fl, Nfx. reflexivity. }
  assert (Hold : find (layer_of m0 u) f = find (layer hu) f) by (rewrite Lf; unfold layer_of; rewrite Hu; reflexivity).
  simpl in J. destruct (told_in improve shape_of m0 u f v) as [m2 |] eqn:Et; [| discriminate].
  rewrite told_in_decision in Et. unfold told_decision in Et.
  rewrite (chain_ups m m0 u Al U), (upto_round_kinds m m0 _ K), (held_in_layers improve m m0 _ f (fun y _ => Lf y)), Hold in Et.
  split.
  - destruct (held_in improve m (upto_round m (chain m u)) f) as [w |]; [| exact I].
    intro E. rewrite E in Et. discriminate.
  - destruct (find (layer hu) f) as [o |]; [| exact I]. intro E. rewrite E in Et.
    destruct (match held_in improve m (upto_round m (chain m u)) f with
              | Some w => match improve f w v with Some _ => true | None => false end | None => true end); discriminate.
Qed.

(* ------------------------------------------------------------ the answer set *)

(* A round's answer set, and the task that gave it gone: the first half of
   a round kept. *)
Definition answered (m : machine) j g r p := do_edit m j (Simple [] g (gMain r p) [] [] []).

Lemma kept_answered m j g r p v : do_edit m j (Kept g r p v) = keep (answered m j g r p) g v.
Proof. reflexivity. Qed.

Lemma find_group_answered m j g r p x : find_group (answered m j g r p) x = option_map (at_name g (gMain r p)) (find_group m x).
Proof. unfold answered. rewrite find_group_simple. reflexivity. Qed.

Lemma at_name_main_up g r p h : up (at_name g (gMain r p) h) = up h. Proof. apply at_name_up. Qed.
Lemma at_name_main_layer g r p h : layer (at_name g (gMain r p) h) = layer h.
Proof. unfold at_name. destruct (same_path _ _); reflexivity. Qed.
Lemma at_name_main_made g r p h : made (at_name g (gMain r p) h) = made h.
Proof. unfold at_name. destruct (same_path _ _); reflexivity. Qed.

Lemma up_of_answered m j g r p x : up_of (answered m j g r p) x = up_of m x.
Proof. unfold up_of. rewrite find_group_answered. destruct (find_group m x); [apply at_name_up | reflexivity]. Qed.
Lemma kind_of_answered m j g r p x : kind_of (answered m j g r p) x = kind_of m x.
Proof. unfold kind_of. rewrite find_group_answered. destruct (find_group m x); [apply at_name_kind | reflexivity]. Qed.
Lemma layer_of_answered m j g r p x : layer_of (answered m j g r p) x = layer_of m x.
Proof. unfold layer_of. rewrite find_group_answered. destruct (find_group m x); [apply at_name_main_layer | reflexivity]. Qed.
Lemma made_of_answered m j g r p x : made_of (answered m j g r p) x = made_of m x.
Proof. unfold made_of. rewrite find_group_answered. destruct (find_group m x); [apply at_name_main_made | reflexivity]. Qed.
Lemma found_answered m j g r p x : found (answered m j g r p) x <-> found m x.
Proof. unfold found. rewrite find_group_answered. destruct (find_group m x); simpl; split; congruence. Qed.

Lemma groups_answered m j g r p : groups (answered m j g r p) = map (at_name g (gMain r p)) (groups m).
Proof. unfold answered. simpl. apply edit_groups_map. Qed.

Lemma chain_answered m j g r p x : chain (answered m j g r p) x = chain m x.
Proof. apply chain_ups; [rewrite groups_answered; apply length_map | intro; apply up_of_answered]. Qed.
Lemma within_answered m j g r p x a : within (answered m j g r p) x a = within m x a.
Proof. unfold within. rewrite chain_answered. reflexivity. Qed.

Lemma tree_answered m j g r p : tree m -> tree (answered m j g r p).
Proof.
  intros (F0 & U0 & Up & Ch). split; [| split; [| split]].
  - rewrite find_group_answered. destruct (find_group m []); [discriminate | contradiction].
  - rewrite up_of_answered. exact U0.
  - intros h' Hh N. rewrite groups_answered in Hh. apply in_map_iff in Hh as (h & <- & Hh). rewrite at_name_gid in N |- *.
    rewrite at_name_up, find_group_answered. destruct (Up h Hh N) as [A B]. split; [| exact B].
    destruct (find_group m (up h)); [discriminate | contradiction].
  - intros h' Hh. rewrite groups_answered in Hh. apply in_map_iff in Hh as (h & <- & Hh). rewrite at_name_gid, chain_answered. apply Ch, Hh.
Qed.

Lemma names_answered m j g r p : names_once m -> names_once (answered m j g r p).
Proof. unfold names_once. rewrite groups_answered, map_map. intro N. erewrite map_ext; [exact N | apply at_name_gid]. Qed.

Lemma keepable_answered m j g r p : keepable m -> keepable (answered m j g r p).
Proof.
  intros (T & N & Wp & Wl & C). split; [apply tree_answered, T | split; [apply names_answered, N | split; [| split]]].
  - intros g0 k t h He E. rewrite find_group_answered in E. change (awaiting (answered m j g r p)) with (awaiting m) in He.
    destruct (find_group m g0) as [h0 |] eqn:E0; [| discriminate]. injection E as <-. rewrite at_name_up. apply (Wp g0 k t h0 He E0).
  - intros e He. change (awaiting (answered m j g r p)) with (awaiting m) in He. rewrite find_group_answered.
    pose proof (Wl e He) as W. destruct (find_group m (fst (fst e))); [discriminate | contradiction].
  - intros g0 f. unfold on_groups. rewrite chain_answered, (upto_round_kinds m (answered m j g r p) _ (kind_of_answered m j g r p)).
    erewrite flat_map_ext; [apply C |]. intro y. rewrite layer_of_answered. reflexivity.
Qed.

(* ------------------------------------------------------------ a round kept *)

(* What a task that keeps its round knows: it answers the round it is
   the body of, a round whose answer moves nothing. *)
Lemma kept_facts m j u e g r p v :
  reached m -> nth_error (tasks m) j = Some u -> decide m j u = Some e -> resolve m u e = Kept g r p v ->
  exists h q key x s, e = eMain g r p /\ group_of u = g /\ r = Ok v /\ find_group m g = Some h /\
    kind h = Round q key x s /\ join_of (declare q) x v = Some x.
Proof.
  intros R Hj D Rs. destruct e as [ts | n ts | c v0 ts | g0 r0 p0 | body k kd | why | b r0 | it ts | st rg w];
    simpl in Rs; try discriminate; try (destruct (told_decision m (group_of u) c v0) as [[] |]; discriminate).
  destruct (keeps_round declare m g0 r0 p0) as [v0 |] eqn:Kr; [| discriminate]. injection Rs as -> -> -> ->.
  unfold keeps_round in Kr. destruct r as [v0' | d]; [| discriminate].
  destruct (find_group m g) as [h |] eqn:Eh; [| discriminate].
  destruct (round_kept declare (with_main (Ok v0') p h)) eqn:Rk; [| discriminate]. injection Kr as <-.
  unfold round_kept, with_main in Rk. cbn [kind main] in Rk.
  destruct (kind h) as [| | | | | q key x s] eqn:Kh; try discriminate.
  destruct (join_of (declare q) x v0') as [y |] eqn:J; [| discriminate]. apply Nat.eqb_eq in Rk. subst y.
  pose proof (decide_main_group improve final cells_of shape_of rule declare m j u g (Ok v0') p D) as Gu.
  exists h, q, key, x, s. repeat split; assumption.
Qed.

Lemma attempt_of_answered m j g r p x : attempt_of (answered m j g r p) x = attempt_of m x.
Proof.
  unfold attempt_of. rewrite chain_answered. f_equal. apply filter_ext. intro y. rewrite kind_of_answered. reflexivity.
Qed.

(* A round kept: its layer joins whole into the group around, or a join
   refuses and the attempt around fails. *)
Lemma kept_split m j g r p v h hu :
  tree m -> find_group m g = Some h -> g <> [] -> find_group m (up h) = Some hu ->
  (~ (forall f w, find (layer h) f = Some w -> joins_well (answered m j g r p) (up h) hu f w) /\
   exists f w, do_edit m j (Kept g r p v) = drop (answered m j g r p) (attempt_of m (up h)) (Some (Clash f w))) \/
  (forall f w, find (layer h) f = Some w -> joins_well (answered m j g r p) (up h) hu f w).
Proof.
  intros T Hg Ng Hu. rewrite kept_answered. set (mA := answered m j g r p).
  assert (Ug : up_of mA g = up h) by (unfold mA; rewrite up_of_answered; unfold up_of; rewrite Hg; reflexivity).
  assert (Lg : layer_of mA g = layer h) by (unfold mA; rewrite layer_of_answered; unfold layer_of; rewrite Hg; reflexivity).
  assert (Nug : up h <> g).
  { intro E. assert (Fg : found m g) by (unfold found; rewrite Hg; discriminate).
    pose proof (up_not_within m g T Fg Ng) as Nw. unfold up_of in Nw. rewrite Hg, E, within_refl in Nw. discriminate. }
  assert (HuA : find_group mA (up h) = Some hu).
  { unfold mA. rewrite find_group_answered, Hu. cbn. unfold at_name. apply find_group_some in Hu as [_ Gu]. rewrite Gu.
    destruct (same_path (up h) g) eqn:E; [apply same_path_true in E; contradiction | reflexivity]. }
  unfold Machine.keep. rewrite Ug, Lg. change (join_into improve shape_of mA (up h) (layer h)) with (joins mA (up h) (rev (view_layer (layer h)))).
  destruct (view_layer_spec improve final whole cells_of shape_of rule declare (layer h)) as [Nv Mv]. unfold keys in Nv.
  assert (Nx : NoDup (map fst (rev (view_layer (layer h))))) by (rewrite map_rev; apply NoDup_rev; assumption).
  destruct (joins mA (up h) (rev (view_layer (layer h)))) as [m1 | [f w]] eqn:J.
  - right. intros f w Hw. apply (joins_inl_well mA (up h) hu _ m1 HuA Nx J). apply -> in_rev. apply Mv. exact Hw.
  - left. split.
    + intro All. destruct (joins_spec improve mA (up h) hu _ HuA Nx) as (m1 & L & J' & _).
      * intros f0 w0 Hin. apply All. apply Mv. apply in_rev. exact Hin.
      * rewrite J in J'. discriminate.
    + exists f, w. unfold conflict. unfold mA at 2. rewrite attempt_of_answered. reflexivity.
Qed.

(* An attempt dropped takes a round's answer inside it with it. *)
Lemma drop_answered_alike m j u g r p a why :
  asides_fresh m -> names_once m -> nth_error (tasks m) j = Some u -> within m (group_of u) a = true -> within m g a = true ->
  names_once (drop (answered m j g r p) a why) -> names_once (drop m a why) ->
  alike (drop (answered m j g r p) a why) (drop m a why).
Proof.
  intros A Nm Hj Wu Wg NA NB. set (mA := answered m j g r p).
  assert (AA : asides_fresh mA) by exact A.
  destruct (drop_fields m a why (Refused taken_back) A) as (Dt & Dg & Dw & Di & Dx & Dv).
  destruct (drop_fields mA a why (Refused taken_back) AA) as (Et & Eg & Ew & Ei & Ex & Ev).
  assert (Nt : forall x, notin mA a x = notin m a x) by (intro x; unfold notin, mA; rewrite within_answered; reflexivity).
  assert (Bk : back_of mA a = back_of m a) by reflexivity.
  assert (Gr : groups (drop mA a why) = groups (drop m a why)).
  { unfold drop. rewrite Eg, Dg, Bk. f_equal. unfold mA. rewrite groups_answered, filter_map_swap.
    rewrite map_id_in; [apply filter_ext; intro h; rewrite at_name_gid, Nt; reflexivity |].
    intros h Hh. apply filter_In in Hh as [_ Ph]. rewrite at_name_gid, Nt in Ph. unfold at_name.
    destruct (same_path (gid h) g) eqn:E; [| reflexivity]. apply same_path_true in E. unfold notin in Ph. rewrite E, Wg in Ph. discriminate. }
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - unfold drop. rewrite Et, Dt, Bk. change (awaiting mA) with (awaiting m). apply Permutation_app_head, Permutation_app_head.
    change (tasks mA) with (without j (tasks m)).
    rewrite (filter_ext (fun t => notin mA a (group_of t)) (fun t => notin m a (group_of t))) by (intro; apply Nt).
    pose proof (without_perm _ _ _ Hj) as P. apply (Permutation_filter (fun t => notin m a (group_of t))) in P. simpl in P.
    replace (notin m a (group_of u)) with false in P by (unfold notin; rewrite Wu; reflexivity). apply Permutation_sym. exact P.
  - unfold drop. rewrite Ew, Dw, Bk. change (awaiting mA) with (awaiting m). apply Permutation_refl'. unfold unwaited. f_equal. f_equal.
    apply filter_ext. intro e. rewrite Nt. reflexivity.
  - unfold drop. rewrite Ei, Di, Bk. change (items mA) with (items m). apply Permutation_refl'. f_equal. apply filter_ext. intro e. apply Nt.
  - unfold drop. rewrite Ex, Dx, Bk. change (aside mA) with (aside m).
    rewrite (filter_ext (fun e => notin mA a (trial_of e)) (fun e => notin m a (trial_of e))) by (intro; apply Nt).
    apply up_to_refl, aside_alike_refl.
  - unfold drop. rewrite Ev, Dv. unfold dropped_verdicts. unfold mA. rewrite kind_of_answered. apply Permutation_refl.
  - intro x. unfold find_group. rewrite Gr. apply opt_alike_refl.
Qed.

(* A round kept whole: what it holds goes to the group around, and the
   question that waits for it has its answer. *)
Lemma kept_fields m j g r p v h hu q key x s :
  keepable m -> find_group m g = Some h -> kind h = Round q key x s -> g <> [] -> find_group m (up h) = Some hu ->
  (forall f w, find (layer h) f = Some w -> joins_well (answered m j g r p) (up h) hu f w) ->
  let K := do_edit m j (Kept g r p v) in
  kept_as m K g h hu v None (without j (tasks m)).
Proof.
  intros Kp Hg Kh Ng Hu J K. unfold K, DiamondGroups.kept_as. rewrite kept_answered. set (mA := answered m j g r p).
  pose proof Kp as (T & _).
  assert (Gh : gid h = g) by (apply find_group_some in Hg as [_ E]; exact E).
  assert (Nug : up h <> g).
  { intro E. assert (Fg : found m g) by (unfold found; rewrite Hg; discriminate).
    pose proof (up_not_within m g T Fg Ng) as Nw. unfold up_of in Nw. rewrite Hg, E, within_refl in Nw. discriminate. }
  assert (HgA : find_group mA g = Some (with_main r p h)).
  { unfold mA. rewrite find_group_answered, Hg. cbn. unfold at_name. rewrite Gh, same_path_refl. reflexivity. }
  assert (HuA : find_group mA (up h) = Some hu).
  { unfold mA. rewrite find_group_answered, Hu. cbn. unfold at_name. apply find_group_some in Hu as [_ Gu]. rewrite Gu.
    destruct (same_path (up h) g) eqn:E; [apply same_path_true in E; contradiction | reflexivity]. }
  destruct (keep_fields_joined improve final whole cells_of shape_of rule declare mA g v (with_main r p h) hu (keepable_answered m j g r p Kp) J HgA Ng HuA)
    as (Kt & Kw & Ki & Kx & Kv & L & FL & Kf).
  cbn [up with_main layer made kind] in *.
  assert (Ka : keep_at (with_main r p h) = None) by (unfold keep_at; cbn; rewrite Kh; reflexivity).
  rewrite Ka in Kt. repeat split; try assumption.
  exists L. split; [exact FL |]. intro y. rewrite Kf. destruct (same_path y g) eqn:E1; [reflexivity |].
  destruct (same_path y (up h)); [reflexivity |]. unfold mA. rewrite find_group_answered.
  destruct (find_group m y) as [hy |] eqn:Ey; [| reflexivity]. cbn. f_equal. f_equal. unfold at_name.
  apply find_group_some in Ey as [_ Gy]. rewrite Gy, E1. reflexivity.
Qed.

Ltac split_matches H :=
  repeat match type of H with
         | context [match ?x with _ => _ end] => let E := fresh "E" in destruct x eqn:E; try discriminate H
         end.

(* A body that answers its group decides so whatever else the machine holds. *)
Lemma decide_main_after m m' j j' u g r p : decide m j u = Some (eMain g r p) -> decide m' j' u = Some (eMain g r p).
Proof.
  intro H. destruct (decide_main improve final cells_of shape_of rule declare m j u g r p H) as [rest Es].
  unfold decide in *. rewrite Es in *. unfold tell_effect, ruled_effect in H. cbv zeta in H.
  destruct (prog_of u); try (split_matches H; discriminate). exact H.
Qed.

(* A round kept as its rule answers is kept so wherever it stands as it was. *)
Lemma resolve_kept_after m m' u e g r p v h h' :
  resolve m u e = Kept g r p v -> find_group m g = Some h -> find_group m' g = Some h' -> kind h' = kind h ->
  resolve m' u e = Kept g r p v.
Proof.
  intros Rs Hg Hg' Kk. destruct e as [ts | n ts | c v0 ts | g0 r0 p0 | body k kd | why | b r0 | it ts | st rg w];
    simpl in *; try discriminate; try (destruct (told_decision m (group_of u) c v0) as [[] |]; discriminate).
  destruct (keeps_round declare m g0 r0 p0) as [v0 |] eqn:Kr; [| discriminate]. injection Rs as -> -> -> ->.
  unfold keeps_round in *. destruct r; [| discriminate]. rewrite Hg in Kr. rewrite Hg'.
  unfold round_kept, with_main in *. cbn [kind main] in *. rewrite Kk, Kr. reflexivity.
Qed.


(* A filter that drops an element anyway reads the list without it alike. *)
Lemma filter_without_out {A} (Q : A -> bool) l j u : nth_error l j = Some u -> Q u = false -> filter Q (without j l) = filter Q l.
Proof.
  unfold without. revert j. induction l as [| x l IH]; intros [| j] Hj Hq; simpl in *; try discriminate.
  - injection Hj as ->. rewrite Hq. reflexivity.
  - destruct (Q x); [f_equal |]; apply IH; assumption.
Qed.

(* An attempt dropped is the same with or without a round's answer inside
   it set. *)
Lemma drop_answered_eq m j u g r p a why :
  nth_error (tasks m) j = Some u -> within m (group_of u) a = true -> within m g a = true ->
  drop (answered m j g r p) a why = drop m a why.
Proof.
  intros Hj Wu Wg.
  assert (C : cleared (answered m j g r p) a = cleared m a).
  { unfold cleared. rewrite (filter_ext (fun t => negb (within (answered m j g r p) (group_of t) a)) (fun t => negb (within m (group_of t) a)))
      by (intro; rewrite within_answered; reflexivity).
    rewrite groups_answered, filter_map_swap.
    rewrite (filter_ext (fun h => negb (within (answered m j g r p) (gid (at_name g (gMain r p) h)) a)) (fun h => negb (within m (gid h) a)))
      by (intro; rewrite within_answered, at_name_gid; reflexivity).
    rewrite (map_id_in (at_name g (gMain r p))).
    2: { intros h Hh. apply filter_In in Hh as [_ Hh]. unfold at_name. destruct (same_path (gid h) g) eqn:E; [| reflexivity].
         apply same_path_true in E. rewrite E, Wg in Hh. discriminate. }
    change (tasks (answered m j g r p)) with (without j (tasks m)).
    rewrite (filter_without_out _ (tasks m) j u Hj) by (rewrite Wu; reflexivity).
    change (awaiting (answered m j g r p)) with (awaiting m). change (items (answered m j g r p)) with (items m).
    change (aside (answered m j g r p)) with (aside m).
    change (verdicts (answered m j g r p)) with (verdicts m). change (said (answered m j g r p)) with (said m).
    change (steps (answered m j g r p)) with (steps m).
    f_equal; apply filter_ext; intro; rewrite within_answered; reflexivity. }
  unfold drop, Machine.ended. rewrite C, kind_of_answered. reflexivity.
Qed.

Lemma held_upto_answered m j g r p u f :
  held_in improve (answered m j g r p) (upto_round (answered m j g r p) (chain (answered m j g r p) u)) f =
  held_in improve m (upto_round m (chain m u)) f.
Proof.
  rewrite chain_answered, (upto_round_kinds m (answered m j g r p) _ (kind_of_answered m j g r p)).
  apply held_in_layers. intros y _. rewrite layer_of_answered. reflexivity.
Qed.

Lemma joins_well_eq m m' u hu hu' f w :
  held_in improve m' (upto_round m' (chain m' u)) f = held_in improve m (upto_round m (chain m u)) f ->
  find (layer hu') f = find (layer hu) f -> joins_well m' u hu' f w <-> joins_well m u hu f w.
Proof. intros E1 E2. unfold DiamondGroups.joins_well. rewrite E1, E2. reflexivity. Qed.

(* A block's question that leaves, as it did, wherever the block is alone
   and in its own group. *)
Lemma decide_leave_any m m' i i' t b r :
  decide m i t = Some (eLeave b r) ->
  (block_alone m i (group_of t) = true -> up_of m (group_of t) = [] ->
   block_alone m' i' (group_of t) = true /\ up_of m' (group_of t) = []) ->
  decide m' i' t = Some (eLeave b r).
Proof.
  intros D B. destruct (decide_leave m i t b r D) as (rest & St & _).
  unfold decide in D |- *. destruct (prog_of t) eqn:Ep.
  1: { rewrite St in D |- *. destruct rest as [| fr rest'].
       - destruct (block_alone m i (group_of t) && same_path (up_of m (group_of t)) []) eqn:E; [| discriminate].
         apply andb_prop in E as [E1 E2]. apply same_path_true in E2. destruct (B E1 E2) as [B1 B2]. rewrite B1, B2, same_path_refl. exact D.
       - exact D. }
  all: unfold tell_effect, ruled_effect in D; cbv zeta in D; split_matches D; inversion D.
Qed.


(* A block that leaves changes what is held along a way out of it only at
   its own facts. *)
Lemma leave_reads_same m i t b r f l :
  leave_ok m i t -> find (layer_of m (group_of t)) f = None -> (forall y, In y l -> y <> group_of t) ->
  held_in improve (do_edit m i (Leave (group_of t) b r)) (upto_round (do_edit m i (Leave (group_of t) b r)) l) f =
  held_in improve m (upto_round m l) f.
Proof.
  intros Lt Nf Hl. pose proof Lt as (P & N & T & C & Wp & Wl & Hi & Nt & Ft & Ut & Bt).
  destruct (leave_obs m i t b r P N T C Wp Wl Hi Nt Ft Ut Bt) as (L & hr & Er & EL & _ & Eg & _).
  assert (Kd : forall y, In y l -> kind_of (do_edit m i (Leave (group_of t) b r)) y = kind_of m y).
  { intros y Hy. unfold kind_of. rewrite Eg. destruct (same_path y (group_of t)) eqn:E1; [apply same_path_true in E1; exfalso; exact (Hl y Hy E1) |].
    destruct (same_path y []) eqn:E2; [apply same_path_true in E2; subst y; rewrite Er; reflexivity | reflexivity]. }
  rewrite (upto_round_kinds_in m _ l Kd). apply held_in_layers. intros y Hy. apply upto_round_within in Hy.
  unfold layer_of. rewrite Eg. destruct (same_path y (group_of t)) eqn:E1; [apply same_path_true in E1; exfalso; exact (Hl y Hy E1) |].
  destruct (same_path y []) eqn:E2; [| reflexivity]. apply same_path_true in E2. subst y. rewrite Er. cbn.
  rewrite EL. unfold root_joined. rewrite Nf. unfold layer_of. rewrite Er. reflexivity.
Qed.


(* Kept whole, a round leaves the way out of every other group as it was
   but for the round itself. *)
Lemma kept_within m j g r p v h hu q key x s a y :
  keepable m -> find_group m g = Some h -> kind h = Round q key x s -> g <> [] -> find_group m (up h) = Some hu ->
  (forall f w, find (layer h) f = Some w -> joins_well (answered m j g r p) (up h) hu f w) ->
  tree (do_edit m j (Kept g r p v)) -> found m a -> a <> g -> found m y -> y <> g ->
  within (do_edit m j (Kept g r p v)) y a = within m y a.
Proof.
  intros Kp Hg Kh Ng Hu J TK Fa Na Fy Ny. pose proof Kp as (T & _).
  assert (Gh : gid h = g) by (apply find_group_some in Hg as [_ E]; exact E).
  assert (Nug : up h <> g).
  { intro E. assert (Fg : found m g) by (unfold found; rewrite Hg; discriminate).
    pose proof (up_not_within m g T Fg Ng) as Nw. unfold up_of in Nw. rewrite Hg, E, within_refl in Nw. discriminate. }
  assert (HgA : find_group (answered m j g r p) g = Some (with_main r p h)).
  { rewrite find_group_answered, Hg. cbn. unfold at_name. rewrite Gh, same_path_refl. reflexivity. }
  assert (HuA : find_group (answered m j g r p) (up h) = Some hu).
  { rewrite find_group_answered, Hu. cbn. unfold at_name. apply find_group_some in Hu as [_ Gu]. rewrite Gu.
    destruct (same_path (up h) g) eqn:E; [apply same_path_true in E; contradiction | reflexivity]. }
  rewrite kept_answered in TK |- *.
  rewrite (keep_within_joined (answered m j g r p) g v (with_main r p h) hu a (keepable_answered m j g r p Kp) J TK HgA Ng HuA
             (proj2 (found_answered m j g r p a) Fa) Na y (proj2 (found_answered m j g r p y) Fy) Ny).
  apply within_answered.
Qed.


(* Kept whole, a round leaves every group outside it as it was, but the
   group around, and every way out of them. *)
Lemma kept_outside m j g r p v h hu q key x s :
  keepable m -> find_group m g = Some h -> kind h = Round q key x s -> g <> [] -> find_group m (up h) = Some hu ->
  (forall f w, find (layer h) f = Some w -> joins_well (answered m j g r p) (up h) hu f w) ->
  tree (do_edit m j (Kept g r p v)) ->
  (forall y, found m y -> within m y g = false -> y <> up h -> find_group (do_edit m j (Kept g r p v)) y = find_group m y) /\
  (forall y, found m y -> within m y g = false -> chain (do_edit m j (Kept g r p v)) y = chain m y) /\
  (forall y, found m y -> within m y g = false -> kind_of (do_edit m j (Kept g r p v)) y = kind_of m y).
Proof.
  intros Kp Hg Kh Ng Hu J TK. pose proof Kp as (T & _).
  assert (Gh : gid h = g) by (apply find_group_some in Hg as [_ E]; exact E).
  assert (Nug : up h <> g).
  { intro E. assert (Fg : found m g) by (unfold found; rewrite Hg; discriminate).
    pose proof (up_not_within m g T Fg Ng) as Nw. unfold up_of in Nw. rewrite Hg, E, within_refl in Nw. discriminate. }
  assert (HgA : find_group (answered m j g r p) g = Some (with_main r p h)).
  { rewrite find_group_answered, Hg. cbn. unfold at_name. rewrite Gh, same_path_refl. reflexivity. }
  assert (HuA : find_group (answered m j g r p) (up h) = Some hu).
  { rewrite find_group_answered, Hu. cbn. unfold at_name. apply find_group_some in Hu as [_ Gu]. rewrite Gu.
    destruct (same_path (up h) g) eqn:E; [apply same_path_true in E; contradiction | reflexivity]. }
  rewrite kept_answered in TK |- *.
  destruct (keep_outside_joined (answered m j g r p) g v (with_main r p h) hu (keepable_answered m j g r p Kp) J TK HgA Ng HuA)
    as (Sm & Ch & Kd).
  split; [| split].
  - intros y Fy Oy Ny. rewrite Sm; [| apply found_answered, Fy | rewrite within_answered; exact Oy | exact Ny].
    rewrite find_group_answered. destruct (find_group m y) as [hy |] eqn:Ey; [| reflexivity]. cbn. f_equal. unfold at_name.
    apply find_group_some in Ey as [_ Gy]. rewrite Gy.
    destruct (same_path y g) eqn:E; [apply same_path_true in E; rewrite E, within_refl in Oy; discriminate | reflexivity].
  - intros y Fy Oy. rewrite Ch; [apply chain_answered | apply found_answered, Fy | rewrite within_answered; exact Oy].
  - intros y Fy Oy. rewrite Kd; [apply kind_of_answered | apply found_answered, Fy | rewrite within_answered; exact Oy].
Qed.

(* Kept whole, a round only grows what a group outside it reads. *)
Lemma grown_kept m j g r p v h hu q key x s y0 :
  wf improve m -> tries m -> inner_makers_on_way m -> reads_join improve m ->
  reads_join improve (do_edit m j (Kept g r p v)) -> tree (do_edit m j (Kept g r p v)) ->
  find_group m g = Some h -> kind h = Round q key x s -> g <> [] -> find_group m (up h) = Some hu ->
  (forall f w, find (layer h) f = Some w -> joins_well (answered m j g r p) (up h) hu f w) ->
  found m y0 -> within m y0 g = false -> grown m (do_edit m j (Kept g r p v)) y0.
Proof.
  intros W Tr Im J J1 T1 Ek Kh Nk Eu' AW Fx Ox. pose proof (wf_keepable m W) as Kp.
  destruct (kept_outside m j g r p v h hu q key x s Kp Ek Kh Nk Eu' AW T1) as (Sm & Ch & Kd).
  apply (grown_kept_as m _ g h hu v None _ y0 W Tr Im J J1 Ek Nk Eu' (kept_fields m j g r p v h hu q key x s Kp Ek Kh Nk Eu' AW) Sm Ch Kd);
    [intros c w w' E E'; pose proof (proj2 (AW c w' E')) as Jw; rewrite E in Jw; exact Jw | exact Fx | exact Ox].
Qed.

(* A drop of an attempt beside a round kept whole, which gives back
   nothing into the round, in either order. *)
Lemma ended_kept_alike m c w r j u j1 k p v hk hu q key xa s :
  let mE := ended m c w r in let mK := do_edit m j (Kept k (Ok v) p v) in
  wf improve m -> wf improve mE -> wf improve mK -> gives_back_inside m ->
  (forall e, In e (items m) -> fst (fst e) = group_of (snd e)) ->
  find_group m k = Some hk -> kind hk = Round q key xa s -> k <> [] -> find_group m (up hk) = Some hu ->
  nth_error (tasks m) j = Some u -> group_of u = k -> nth_error (tasks mE) j1 = Some u ->
  (forall f w0, find (layer hk) f = Some w0 -> joins_well (answered m j k (Ok v) p) (up hk) hu f w0) ->
  (forall f w0, find (layer hk) f = Some w0 -> joins_well (answered mE j1 k (Ok v) p) (up hk) hu f w0) ->
  names_once (do_edit mE j1 (Kept k (Ok v) p v)) -> names_once (ended mK c w r) ->
  found m c -> c <> [] -> within m k c = false ->
  (back_of m c <> Saved [] [] [] [] [] -> forall x, found mE x -> within mE x (up_of m c) = true -> x <> k) ->
  alike (do_edit mE j1 (Kept k (Ok v) p v)) (ended mK c w r).
Proof.
  intros mE mK W WE WK I Sh Hk Kh Nk Hu Hj Gu Hj1 AW AWE NA NB Fc Nc Okc Bo.
  pose proof W as (T & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A & _). pose proof WE as (TE & NmE & _). pose proof WK as (TK & _).
  pose proof (wf_keepable m W) as Kp. pose proof (wf_keepable mE WE) as KpE.
  assert (Fk : found m k) by (unfold found; rewrite Hk; discriminate).
  assert (Fu : found m (up hk)) by (unfold found; rewrite Hu; discriminate).
  assert (Ouc : within m (up hk) c = false).
  { destruct (within m (up hk) c) eqn:E; [| reflexivity].
    rewrite (within_step m k c T Fk Nk) in Okc. unfold up_of in Okc. rewrite Hk, E, orb_true_r in Okc. discriminate. }
  assert (Ck : c <> k) by (intro E; rewrite E, within_refl in Okc; discriminate).
  assert (HkE : find_group mE k = Some hk) by (unfold mE; rewrite find_group_drop; [exact Hk | exact A | exact NmE | exact Fk | exact Okc]).
  assert (HuE : find_group mE (up hk) = Some hu) by (unfold mE; rewrite find_group_drop; [exact Hu | exact A | exact NmE | exact Fu | exact Ouc]).
  assert (Qu : notin m c (group_of u) = true) by (unfold notin; rewrite Gu, Okc; reflexivity).
  assert (Pts : Permutation (without j1 (tasks mE))
                  (woken (awaiting m) c r None ++ back_tasks (back_of m c) ++ filter (fun x0 => notin m c (group_of x0)) (without j (tasks m)))).
  { apply (without_of_perm _ _ j1 u Hj1). unfold mE. rewrite (proj1 (drop_fields m c w r A)).
    pose proof (filter_without (fun x0 => notin m c (group_of x0)) (tasks m) j u Hj Qu) as Pf.
    eapply Permutation_trans; [apply Permutation_app_head, Permutation_app_head, Pf |].
    rewrite !app_assoc. apply Permutation_sym, Permutation_middle. }
  apply (ended_kept_as m c w r mK (do_edit mE j1 (Kept k (Ok v) p v)) k hk hu v None (without j (tasks m)) (without j1 (tasks mE)) W WE WK I Sh Hk Nk Hu
           (kept_fields m j k (Ok v) p v hk hu q key xa s Kp Hk Kh Nk Hu AW) (kept_fields mE j1 k (Ok v) p v hk hu q key xa s KpE HkE Kh Nk HuE AWE));
    [intros x0 Fx Nx; apply (kept_within m j k (Ok v) p v hk hu q key xa s c x0 Kp Hk Kh Nk Hu AW TK Fc Ck Fx Nx) |
     intros x0 Hx; apply (tasks_in m x0 W); eapply in_without_in; exact Hx | exact Pts | exact NA | exact NB | exact Fc | exact Nc | exact Okc |
     exact Bo].
Qed.


(* A drop of an attempt around a round kept whole takes the keep with it. *)
Lemma ended_absorbs_kept m j u k p v hk hu q key xa s c w r :
  let K := do_edit m j (Kept k (Ok v) p v) in
  wf improve m -> wf improve K -> (forall e, In e (items m) -> fst (fst e) = group_of (snd e)) ->
  find_group m k = Some hk -> kind hk = Round q key xa s -> k <> [] ->
  find_group m (up hk) = Some hu -> nth_error (tasks m) j = Some u -> group_of u = k ->
  (forall f w0, find (layer hk) f = Some w0 -> joins_well (answered m j k (Ok v) p) (up hk) hu f w0) ->
  found m c -> c <> [] -> within m k c = true -> k <> c ->
  names_once (ended K c w r) -> names_once (ended m c w r) ->
  alike (ended K c w r) (ended m c w r).
Proof.
  intros K W WK Sh Hk Kh Nk Hu Hj Gu AW Fc Nc0 Wkc Nkc NA NB.
  pose proof W as (T & _). pose proof WK as (TK & _). pose proof (wf_keepable m W) as Kp.
  assert (Ngk : notin m c k = false) by (unfold notin; rewrite Wkc; reflexivity).
  apply (ended_absorbs_kept_as m K k hk hu v None (without j (tasks m)) c w r W WK Sh Hk Nk Hu
           (kept_fields m j k (Ok v) p v hk hu q key xa s Kp Hk Kh Nk Hu AW));
    [intros y Fy Ny; apply (kept_within m j k (Ok v) p v hk hu q key xa s c y Kp Hk Kh Nk Hu AW TK Fc (fun E => Nkc (eq_sym E)) Fy Ny) |
     intros x0 Hx; apply (tasks_in m x0 W); eapply in_without_in; exact Hx |
     apply (filter_without_out _ (tasks m) j u Hj); rewrite Gu; exact Ngk |
     exact Fc | exact Nc0 | exact Wkc | exact Nkc | exact NA | exact NB].
Qed.


(* A simple step of a task in a group other than a round, and the round kept whole. *)
Lemma simple_kept_alike m j u ts gn kc gn' kc' ng nw ni jk uk k p v hk hu q key xa s jk1 j2 :
  let mS := do_edit m j (Simple ts gn kc ng nw ni) in let mK := do_edit m jk (Kept k (Ok v) p v) in
  wf improve m -> wf improve mS -> wf improve mK ->
  nth_error (tasks m) j = Some u -> simple_from m u ts gn kc ng nw ni ->
  find_group m k = Some hk -> kind hk = Round q key xa s -> k <> [] -> find_group m (up hk) = Some hu -> group_of u <> k ->
  j <> jk -> nth_error (tasks m) jk = Some uk -> group_of uk = k -> nth_error (tasks mS) jk1 = Some uk ->
  (forall f w0, find (layer hk) f = Some w0 -> joins_well (answered m jk k (Ok v) p) (up hk) hu f w0) ->
  (forall f w0, find (layer hk) f = Some w0 -> joins_well (answered mS jk1 k (Ok v) p) (up hk) (at_name gn kc hu) f w0) ->
  (forall h0, gid h0 <> up hk -> at_name gn' kc' h0 = at_name gn kc h0) ->
  (forall LA L, (forall f, find LA f = merged f (find (layer (at_name gn kc hu)) f) (find (layer hk) f)) ->
                (forall f, find L f = merged f (find (layer hu) f) (find (layer hk) f)) ->
     opt_alike (Some (Group (gid (at_name gn kc hu)) (up (at_name gn kc hu)) (kind (at_name gn kc hu)) LA (made hk ++ made (at_name gn kc hu))
                            (main (at_name gn kc hu)) (ends (at_name gn kc hu)) (frozen (at_name gn kc hu))))
               (Some (at_name gn' kc' (Group (gid hu) (up hu) (kind hu) L (made hk ++ made hu) (main hu) (ends hu) (frozen hu))))) ->
  names_once (do_edit mS jk1 (Kept k (Ok v) p v)) -> names_once (do_edit mK j2 (Simple ts gn' kc' ng nw ni)) -> nth_error (tasks mK) j2 = Some u ->
  alike (do_edit mS jk1 (Kept k (Ok v) p v)) (do_edit mK j2 (Simple ts gn' kc' ng nw ni)).
Proof.
  intros mS mK W WS WK Hj Sf Hk Kh Nk Hu Nuk Njk Hjk Guk Hjk1 AW AWS Hoth Hu0 NA NB Hj2.
  pose proof W as (T & _). pose proof WS as (TS & _).
  pose proof (simple_fresh m u ts gn kc ng nw ni Sf) as Fr.
  pose proof Sf as (_ & _ & _ & Sk & _).
  pose proof Hk as Hk'. apply find_group_some in Hk' as [Hink Gk].
  assert (Fk : found m k) by (unfold found; congruence).
  assert (Gk' : gn = group_of u \/ kc = gNone) by (destruct Sk as [E | E]; [right; exact E | left; exact E]).
  assert (HkS : find_group mS k = Some hk).
  { unfold mS. rewrite (find_group_simple_old m j ts gn kc ng nw ni k Fr Fk), Hk. cbn. unfold at_name.
    destruct (same_path (gid hk) gn) eqn:E; [| reflexivity]. apply same_path_true in E. rewrite Gk in E.
    destruct Gk' as [Eg | Ek]; [subst gn; exfalso; apply Nuk; symmetry; exact E | subst kc; reflexivity]. }
  assert (Fu' : found m (up hk)) by (unfold found; congruence).
  assert (HuS : find_group mS (up hk) = Some (at_name gn kc hu))
    by (unfold mS; rewrite (find_group_simple_old m j ts gn kc ng nw ni (up hk) Fr Fu'), Hu; reflexivity).
  pose proof (wf_keepable m W) as Kp. pose proof (wf_keepable mS WS) as KpS.
  pose proof (kept_fields m jk k (Ok v) p v hk hu q key xa s Kp Hk Kh Nk Hu AW) as KA. fold mK in KA.
  assert (Huk : In uk (without j (tasks m))) by (apply (in_without (tasks m) j jk); [congruence | exact Hjk]).
  apply In_nth_error in Huk as [jk' Hjk'].
  set (Rest := without jk' (without j (tasks m))).
  assert (Pa : Permutation (without jk1 (tasks mS)) (ts ++ Rest)).
  { apply (without_of_perm _ _ jk1 uk Hjk1). change (tasks mS) with (ts ++ without j (tasks m)).
    eapply Permutation_trans; [apply Permutation_app_head, (without_perm _ jk' uk Hjk') | apply Permutation_sym, Permutation_middle]. }
  assert (Pj : Permutation (without jk (tasks m)) (u :: Rest)).
  { apply (without_of_perm _ _ jk uk Hjk). eapply Permutation_trans; [apply (without_perm _ j u Hj) |].
    eapply Permutation_trans; [apply perm_skip, (without_perm _ jk' uk Hjk') | apply perm_swap]. }
  assert (Pb : Permutation (without j2 (tasks mK)) (woken (awaiting m) k (Ok v) None ++ map (rehome_task k (up hk)) Rest)).
  { apply (without_of_perm _ _ j2 u Hj2). rewrite (proj1 KA).
    eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, Pj |]. cbn [map].
    rewrite (rehome_task_same k (up hk) u Nuk). apply Permutation_sym, Permutation_middle. }
  apply (simple_kept_as m j u ts gn kc gn' kc' ng nw ni mK (do_edit mS jk1 (Kept k (Ok v) p v)) k hk hu v None (without jk (tasks m)) (without jk1 (tasks mS)) j2 Rest
           W WS Hj Sf Hk Nk Hu Nuk KA (kept_fields mS jk1 k (Ok v) p v hk (at_name gn kc hu) q key xa s KpS HkS Kh Nk HuS AWS) Pa Pb Hoth Hu0 NA NB).
Qed.


(* ------------------------------------------------------------ what a tell meets *)

(* One value of a fact below another, where the first is there. *)
Definition opt_up f (a b : option nat) := match a with None => True | Some x => exists y, b = Some y /\ below f x y end.

Lemma opt_up_refl f a : opt_up f a a.
Proof. destruct a as [x |]; cbn; [exists x; split; [reflexivity | apply (up_refl improve laws)] | exact I]. Qed.

Lemma opt_up_trans f a b c : opt_up f a b -> opt_up f b c -> opt_up f a c.
Proof.
  destruct a as [x |]; cbn; [| intros; exact I]. intros (y & -> & U1) (z & -> & U2). exists z. split; [reflexivity |].
  apply (up_trans improve laws f x y z U1 U2).
Qed.

(* The least value above two. *)
Lemma opt_up_join f a x v z : improve f a v = Some x -> below f a z -> below f v z -> below f x z.
Proof. intros E U1 U2. destruct (join_least improve laws f a v z U1 U2) as (x' & E' & U). congruence. Qed.

(* What a layer on a chain holds is below what the chain holds. *)
Lemma judged_above m g f y a :
  consistent improve m -> In y (upto_round m (chain m g)) -> find (layer_of m y) f = Some a ->
  exists w, judged improve m g f = Some w /\ below f a w.
Proof.
  intros C Hy E. pose proof (judged_join improve m g f C) as J.
  assert (Ia : In a (on_groups m (upto_round m (chain m g)) f)) by (apply in_on_groups; exists y; split; assumption).
  destruct (judged improve m g f) as [w |] eqn:Ew.
  - exists w. split; [reflexivity | apply (join_all_upper improve laws f _ w J a Ia)].
  - exfalso. revert J Ia. generalize (on_groups m (upto_round m (chain m g)) f). clear. intros l J Ia.
    destruct l as [| b l]; [contradiction |]. cbn in J. destruct (join_all improve f l) as [[w |] |]; [destruct (improve f w b) | |]; discriminate.
Qed.


(* A tell refused is one its chain cannot join. *)
Lemma told_refused m g c v :
  consistent improve m -> told_decision m g c v = None -> exists w, judged improve m g c = Some w /\ improve c w v = None.
Proof.
  intros C D. unfold Respect.told_decision in D.
  change (held_in improve m (upto_round m (chain m g)) c) with (judged improve m g c) in D.
  destruct (judged improve m g c) as [w |] eqn:Ew.
  - exists w. split; [reflexivity |]. destruct (improve c w v) eqn:Ej; [| reflexivity]. exfalso. cbn in D.
    destruct (find (layer_of m g) c) as [o |] eqn:Eo; [| discriminate].
    destruct (improve c o v) eqn:Eov; [discriminate |].
    destruct (judged_above m g c g o C (upto_round_head m g) Eo) as (w' & Ew' & U). rewrite Ew in Ew'. injection Ew' as <-.
    rewrite (join_none_up improve laws c o v w Eov U) in Ej. discriminate.
  - exfalso. cbn in D. destruct (find (layer_of m g) c) as [o |] eqn:Eo; [| discriminate].
    destruct (judged_above m g c g o C (upto_round_head m g) Eo) as (w' & Ew' & _). congruence.
Qed.

(* A layer that does not join is one its chain cannot join. *)
Lemma joins_refused m u hu f w :
  consistent improve m -> find_group m u = Some hu -> ~ joins_well m u hu f w ->
  exists z, judged improve m u f = Some z /\ improve f z w = None.
Proof.
  intros C Hu N. unfold DiamondGroups.joins_well in N.
  change (held_in improve m (upto_round m (chain m u)) f) with (judged improve m u f) in N.
  assert (Lo : forall o, find (layer hu) f = Some o -> exists z, judged improve m u f = Some z /\ below f o z).
  { intros o Eo. apply (judged_above m u f u o C (upto_round_head m u)). unfold layer_of. rewrite Hu. exact Eo. }
  destruct (judged improve m u f) as [z |] eqn:Ez.
  - exists z. split; [reflexivity |]. destruct (improve f z w) eqn:E; [| reflexivity]. exfalso. apply N. split; [cbn; discriminate |].
    destruct (find (layer hu) f) as [o |] eqn:Eo; [| exact I].
    destruct (Lo o eq_refl) as (z' & Ez' & U). injection Ez' as <-.
    intro N2. rewrite (join_none_up improve laws f o w z N2 U) in E. discriminate.
  - exfalso. apply N. split; [exact I |]. destruct (find (layer hu) f) as [o |] eqn:Eo; [| exact I].
    destruct (Lo o eq_refl) as (z' & Ez' & _). discriminate.
Qed.

(* What a chain holds grows where each layer on it grows. *)
Lemma judged_up m m' g f :
  consistent improve m -> consistent improve m' -> upto_round m' (chain m' g) = upto_round m (chain m g) ->
  (forall y, In y (upto_round m (chain m g)) -> opt_up f (find (layer_of m y) f) (find (layer_of m' y) f)) ->
  opt_up f (judged improve m g f) (judged improve m' g f).
Proof.
  intros C C' E G. destruct (judged improve m g f) as [w |] eqn:Ew; cbn; [| exact I].
  apply (judged_grows improve laws m m' g f w C C' E); [| exact Ew].
  intros x v0 Hx Hv. specialize (G x Hx). rewrite Hv in G. exact G.
Qed.

(* A tell raises its own group's layer at the fact to the least value
   above what it held and what it tells, and nothing else. *)
Lemma tell_layers m i t c v ts0 ts gn k ng nw ni :
  resolve m t (eTell c v ts0) = Simple ts gn k ng nw ni -> found m (group_of t) ->
  let mX := do_edit m i (Simple ts gn k ng nw ni) in
  ng = [] /\
  (forall y f, found m y -> opt_up f (find (layer_of m y) f) (find (layer_of mX y) f)) /\
  opt_up c (Some v) (find (layer_of mX (group_of t)) c) /\
  (forall y f o, found m y -> opt_up f (find (layer_of m y) f) o -> (y = group_of t -> f = c -> opt_up f (Some v) o) ->
                 opt_up f (find (layer_of mX y) f) o).
Proof.
  intros R Ft mX. cbn in R. unfold mX.
  destruct (told_decision m (group_of t) c v) as [[x |] |] eqn:D; [| | discriminate]; injection R as <- <- <- <- <- <-.
  all: unfold Respect.told_decision in D; destruct (match held_in improve m (upto_round m (chain m (group_of t))) c with
                                                   | Some w => match improve c w v with Some _ => true | None => false end
                                                   | None => true end); cbn in D; [| discriminate].
  - (* the layer takes the value *)
    assert (Hx : forall y f, found m y -> find (layer_of (do_edit m i (Simple ts0 (group_of t) (gTold c x) [] [] [])) y) f =
                 if same_path y (group_of t) && Nat.eqb f c then Some x else find (layer_of m y) f).
    { intros y f Fy. rewrite (layer_of_simple improve m i ts0 (group_of t) (gTold c x) [] [] [] y) by first [exact Fy | intros h0 []]. unfold layer_of. destruct (find_group m y) as [h |] eqn:Eh; [| exfalso; apply Fy; exact Eh].
      apply find_group_some in Eh as [_ Gh]. unfold at_name. rewrite Gh. destruct (same_path y (group_of t)); cbn; [| reflexivity].
      destruct (Nat.eqb f c); reflexivity. }
    assert (Ux : opt_up c (find (layer_of m (group_of t)) c) (Some x) /\ below c v x /\
                 forall z, opt_up c (find (layer_of m (group_of t)) c) (Some z) -> below c v z -> below c x z).
    { destruct (find (layer_of m (group_of t)) c) as [o |] eqn:Eo.
      - destruct (improve c o v) as [x0 |] eqn:Ej; [| discriminate]. destruct (Nat.eqb x0 o); [discriminate | injection D as <-].
        destruct (join_upper improve laws c o v x0 Ej) as [U1 U2]. split; [exists x0; split; [reflexivity | exact U1] | split; [exact U2 |]].
        intros z (z' & Ez & Uo) Uv. injection Ez as <-. apply (opt_up_join c o x0 v z Ej Uo Uv).
      - injection D as <-. split; [exact I | split; [apply (up_refl improve laws) |]]. intros z _ U. exact U. }
    destruct Ux as (U1 & U2 & U3).
    split; [reflexivity | split; [| split]].
    + intros y f Fy. rewrite (Hx y f Fy). destruct (same_path y (group_of t) && Nat.eqb f c) eqn:E; [| apply opt_up_refl].
      apply andb_prop in E as [E1 E2]. apply same_path_true in E1. apply Nat.eqb_eq in E2. subst y f. exact U1.
    + rewrite (Hx _ c Ft), same_path_refl, Nat.eqb_refl. exists x. split; [reflexivity | exact U2].
    + intros y f o Fy Uo Uv. rewrite (Hx y f Fy). destruct (same_path y (group_of t) && Nat.eqb f c) eqn:E; [| exact Uo].
      apply andb_prop in E as [E1 E2]. apply same_path_true in E1. apply Nat.eqb_eq in E2. subst y f.
      destruct (Uv eq_refl eq_refl) as (z & -> & Uz). exists z. split; [reflexivity |]. apply U3; [exact Uo | exact Uz].
  - (* nothing new: the layer held a value above the tell *)
    assert (Hx : forall y f, found m y -> find (layer_of (do_edit m i (Simple ts0 [] gNone [] [] [])) y) f = find (layer_of m y) f).
    { intros y f Fy. rewrite (layer_of_simple improve m i ts0 [] gNone [] [] [] y) by first [exact Fy | intros h0 []]. unfold layer_of. destruct (find_group m y) as [h |]; [rewrite at_name_none; reflexivity | reflexivity]. }
    split; [reflexivity | split; [| split]].
    + intros y f Fy. rewrite (Hx y f Fy). apply opt_up_refl.
    + rewrite (Hx _ c Ft). destruct (find (layer_of m (group_of t)) c) as [o |]; [| discriminate].
      destruct (improve c o v) as [x0 |] eqn:Ej; [| discriminate]. destruct (Nat.eqb x0 o) eqn:Eq; [| discriminate].
      apply Nat.eqb_eq in Eq. subst x0. exists o. split; [reflexivity | apply (join_upper improve laws c o v o Ej)].
    + intros y f o Fy Uo _. rewrite (Hx y f Fy). exact Uo.
Qed.


(* A round kept raises the layer around it to the least value above what
   it held and what the round held, and changes no other layer but the
   round's, which goes. *)
Lemma kept_layers m j g r p v h hu q key x s :
  keepable m -> find_group m g = Some h -> kind h = Round q key x s -> g <> [] -> find_group m (up h) = Some hu ->
  (forall f w, find (layer h) f = Some w -> joins_well (answered m j g r p) (up h) hu f w) ->
  let K := do_edit m j (Kept g r p v) in
  (forall y f, y <> g -> opt_up f (find (layer_of m y) f) (find (layer_of K y) f)) /\
  (forall f, opt_up f (find (layer h) f) (find (layer_of K (up h)) f)) /\
  (forall y f o, y <> g -> opt_up f (find (layer_of m y) f) o -> (y = up h -> opt_up f (find (layer h) f) o) ->
                 opt_up f (find (layer_of K y) f) o).
Proof.
  intros Kp Hg Kh Ng Hu AW K.
  destruct (kept_fields m j g r p v h hu q key x s Kp Hg Kh Ng Hu AW) as (_ & _ & _ & _ & _ & L & FL & Kf). fold K in Kf.
  assert (Nug : up h <> g).
  { intro E. pose proof Kp as (T & _). assert (Fg : found m g) by (unfold found; rewrite Hg; discriminate).
    pose proof (up_not_within m g T Fg Ng) as Nw. unfold up_of in Nw. rewrite Hg, E, within_refl in Nw. discriminate. }
  assert (Mf : forall f, find L f = merged f (find (layer hu) f) (find (layer h) f) /\
                         (forall w0 o, find (layer h) f = Some w0 -> find (layer hu) f = Some o -> improve f o w0 <> None)).
  { intro f. split; [apply FL |]. intros w0 o Ew Eo. pose proof (proj2 (AW f w0 Ew)) as J. rewrite Eo in J. exact J. }
  assert (Lu : layer_of K (up h) = L) by (unfold layer_of; rewrite Kf, (same_path_ne _ _ Nug), same_path_refl; reflexivity).
  assert (Lo : forall y, y <> g -> y <> up h -> layer_of K y = layer_of m y).
  { intros y N1 N2. unfold layer_of. rewrite Kf, (same_path_ne _ _ N1), (same_path_ne _ _ N2).
    destruct (find_group m y); reflexivity. }
  assert (Mu : layer_of m (up h) = layer hu) by (unfold layer_of; rewrite Hu; reflexivity).
  split; [| split].
  - intros y f Ny. destruct (list_eq_dec Nat.eq_dec y (up h)) as [-> | N2]; [| rewrite (Lo y Ny N2); apply opt_up_refl].
    rewrite Lu, Mu. destruct (Mf f) as [E J]. rewrite E. unfold DiamondGroups.merged.
    destruct (find (layer h) f) as [w0 |]; [| apply opt_up_refl]. destruct (find (layer hu) f) as [o |] eqn:Eo; [| exact I].
    specialize (J w0 o eq_refl eq_refl). destruct (improve f o w0) as [z |] eqn:Ez; [| contradiction].
    exists z. split; [reflexivity | apply (join_upper improve laws f o w0 z Ez)].
  - intro f. rewrite Lu. destruct (Mf f) as [E J]. rewrite E. unfold DiamondGroups.merged.
    destruct (find (layer h) f) as [w0 |]; [| exact I]. destruct (find (layer hu) f) as [o |] eqn:Eo; [| apply opt_up_refl].
    specialize (J w0 o eq_refl eq_refl). destruct (improve f o w0) as [z |] eqn:Ez; [| contradiction].
    exists z. split; [reflexivity | apply (join_upper improve laws f o w0 z Ez)].
  - intros y f o0 Ny Uo Uh. destruct (list_eq_dec Nat.eq_dec y (up h)) as [-> | N2]; [| rewrite (Lo y Ny N2); exact Uo].
    specialize (Uh eq_refl). rewrite Lu. rewrite Mu in Uo. destruct (Mf f) as [E J]. rewrite E. unfold DiamondGroups.merged.
    destruct (find (layer h) f) as [w0 |]; [| exact Uo]. destruct (find (layer hu) f) as [o |] eqn:Eo; [| exact Uh].
    specialize (J w0 o eq_refl eq_refl). destruct (improve f o w0) as [z |] eqn:Ez; [| contradiction].
    destruct Uo as (z1 & -> & U1). destruct Uh as (z2 & E2 & U2). injection E2 as <-.
    exists z1. split; [reflexivity | apply (opt_up_join f o z w0 z1 Ez U1 U2)].
Qed.


(* A tell that goes through is decided by its own group's layer alone. *)
Lemma told_decision_tail m g c v :
  told_decision m g c v <> None ->
  told_decision m g c v = match find (layer_of m g) c with
                          | None => Some (Some v)
                          | Some o => match improve c o v with Some x => Some (if Nat.eqb x o then None else Some x) | None => None end
                          end.
Proof.
  unfold Respect.told_decision. cbv zeta.
  match goal with |- context [if negb ?b then _ else _] => destruct b end; cbn; intro N; [reflexivity | exfalso; apply N; reflexivity].
Qed.

Lemma told_decision_some m m' g c v :
  told_decision m g c v <> None -> told_decision m' g c v <> None ->
  find (layer_of m' g) c = find (layer_of m g) c -> told_decision m' g c v = told_decision m g c v.
Proof. intros N N' E. rewrite (told_decision_tail m g c v N), (told_decision_tail m' g c v N'), E. reflexivity. Qed.


Lemma opt_up_antisym f a b : opt_up f a b -> opt_up f b a -> a = b.
Proof.
  destruct a as [x |], b as [y |]; cbn; try (intros; reflexivity).
  - intros (y' & E1 & U1) (x' & E2 & U2). injection E1 as <-. injection E2 as <-. unfold Design.up in U1, U2.
    rewrite (proj1 (proj2 laws)) in U2. congruence.
  - intros (y' & E & _). discriminate.
  - intros _ (x' & E & _). discriminate.
Qed.

(* A join that goes through where the values are greater goes through
   where they are less. *)
Lemma joins_well_down m m' u hu hu' f w :
  consistent improve m -> consistent improve m' -> upto_round m' (chain m' u) = upto_round m (chain m u) ->
  (forall y, In y (upto_round m (chain m u)) -> opt_up f (find (layer_of m y) f) (find (layer_of m' y) f)) ->
  opt_up f (find (layer hu) f) (find (layer hu') f) ->
  joins_well m' u hu' f w -> joins_well m u hu f w.
Proof.
  intros C C' E Gr Gu [J1 J2]. split.
  - change (held_in improve m (upto_round m (chain m u)) f) with (judged improve m u f).
    change (held_in improve m' (upto_round m' (chain m' u)) f) with (judged improve m' u f) in J1.
    pose proof (judged_up m m' u f C C' E Gr) as U.
    destruct (judged improve m u f) as [z |]; [| exact I]. destruct U as (z' & Ez' & Uz). rewrite Ez' in J1.
    intro N. apply J1. apply (join_none_up improve laws f z w z' N Uz).
  - destruct (find (layer hu) f) as [o |]; [| exact I]. destruct Gu as (o' & Eo' & Uo). rewrite Eo' in J2.
    intro N. apply J2. apply (join_none_up improve laws f o w o' N Uo).
Qed.

Lemma joins_well_answered m j g r p u hu f w : joins_well (answered m j g r p) u hu f w <-> joins_well m u hu f w.
Proof. apply joins_well_eq; [apply held_upto_answered | reflexivity]. Qed.

(* A simple step raises layers only where it tells, and there to the
   least value above what was held and what it tells. *)
Lemma step_layers m i t e ts gn k ng nw ni :
  resolve m t e = Simple ts gn k ng nw ni -> fresh m ng -> found m (group_of t) ->
  let mX := do_edit m i (Simple ts gn k ng nw ni) in
  (forall y f, found m y -> opt_up f (find (layer_of m y) f) (find (layer_of mX y) f)) /\
  (forall c v ts0, e = eTell c v ts0 -> opt_up c (Some v) (find (layer_of mX (group_of t)) c)) /\
  (forall y f o, found m y -> opt_up f (find (layer_of m y) f) o ->
                 (forall c v ts0, e = eTell c v ts0 -> y = group_of t -> f = c -> opt_up f (Some v) o) ->
                 opt_up f (find (layer_of mX y) f) o).
Proof.
  intros R Fr Ft mX. destruct e as [ts1 | n ts1 | c v ts1 | g0 r0 p0 | body k0 kd | why | b r0 | it ts1 | st rg w0].
  3: { destruct (tell_layers m i t c v ts1 ts gn k ng nw ni R Ft) as (_ & L1 & L2 & L3). split; [exact L1 | split].
       - intros c' v' ts' E. injection E as <- <- _. exact L2.
       - intros y f o Fy Uo Uv. apply L3; [exact Fy | exact Uo | intros E1 E2; exact (Uv c v ts1 eq_refl E1 E2)]. }
  all: assert (Same : forall y f, found m y -> find (layer_of mX y) f = find (layer_of m y) f) by
         (intros y f Fy; unfold mX; rewrite (layer_of_simple improve m i ts gn k ng nw ni y Fr Fy); unfold layer_of;
          destruct (find_group m y) as [h |]; [| reflexivity]; apply find_layer_at_name; intros x Ek; subst k;
          destruct (DiamondTasks.resolve_told improve declare m t _ ts gn f x ng nw ni R) as (v' & ts' & E' & _); discriminate).
  all: split; [intros y f Fy; rewrite (Same y f Fy); apply opt_up_refl |
               split; [intros c v ts0 E; discriminate | intros y f o Fy Uo _; rewrite (Same y f Fy); exact Uo]].
Qed.


(* A tell that goes through changes its own group's layer at the fact
   alone, to the join of what it held and what it tells. *)
Lemma tell_at_name m t c v ts0 ts gn k ng nw ni h0 :
  resolve m t (eTell c v ts0) = Simple ts gn k ng nw ni ->
  (gid h0 <> group_of t -> at_name gn k h0 = h0) /\
  (gid h0 = group_of t -> find (layer_of m (group_of t)) c = find (layer h0) c ->
   exists l, at_name gn k h0 = Group (gid h0) (up h0) (kind h0) l (made h0) (main h0) (ends h0) (frozen h0) /\
             (forall f, find l f = if Nat.eqb f c then merged c (find (layer h0) c) (Some v) else find (layer h0) f) /\
             (forall o', find (layer h0) c = Some o' -> improve c o' v <> None)).
Proof.
  intro R. cbn in R. destruct (told_decision m (group_of t) c v) as [d |] eqn:D; [| discriminate].
  assert (Nn : told_decision m (group_of t) c v <> None) by (rewrite D; discriminate).
  pose proof (told_decision_tail m (group_of t) c v Nn) as Tl. rewrite D in Tl.
  destruct d as [x |]; injection R as <- <- <- <- <- <-.
  - split.
    + intro N. unfold at_name. rewrite (same_path_ne _ _ N). reflexivity.
    + intros Gh E. rewrite E in Tl. exists ((c, x) :: layer h0).
      assert (Sp : same_path (gid h0) (group_of t) = true) by (rewrite Gh; apply same_path_refl). unfold at_name. rewrite Sp. split; [reflexivity | split].
      * intro f. cbn. destruct (Nat.eqb f c) eqn:Ef; [| reflexivity]. unfold DiamondGroups.merged.
        destruct (find (layer h0) c) as [o |]; [| injection Tl as ->; reflexivity].
        destruct (improve c o v) as [y |]; [| discriminate]. destruct (Nat.eqb y o); [discriminate | injection Tl as ->; reflexivity].
      * intros o' Eo. rewrite Eo in Tl. destruct (improve c o' v); discriminate.
  - rewrite at_name_none. split; [reflexivity |]. intros Gh E. rewrite E in Tl. exists (layer h0). split; [destruct h0; reflexivity | split].
    + intro f. destruct (Nat.eqb f c) eqn:Ef; [| reflexivity]. apply Nat.eqb_eq in Ef. subst f. unfold DiamondGroups.merged.
      destruct (find (layer h0) c) as [o |]; [| discriminate].
      destruct (improve c o v) as [y |] eqn:Ey; [| discriminate]. destruct (Nat.eqb y o) eqn:Eq; [| discriminate].
      apply Nat.eqb_eq in Eq. subst y. reflexivity.
    + intros o' Eo. rewrite Eo in Tl. destruct (improve c o' v); discriminate.
Qed.


Lemma joins_well_dec m u hu f w : joins_well m u hu f w \/ ~ joins_well m u hu f w.
Proof.
  unfold DiamondGroups.joins_well.
  assert (D : forall a : option nat, (match a with Some z => improve f z w <> None | None => True end) \/
                                     ~ (match a with Some z => improve f z w <> None | None => True end)).
  { intros [z |]; [destruct (improve f z w); [left; discriminate | right; intro N; apply N; reflexivity] | left; exact I]. }
  destruct (D (held_in improve m (upto_round m (chain m u)) f)) as [A | A]; destruct (D (find (layer hu) f)) as [B | B];
    [left; split; assumption | right; intros [_ J]; contradiction | right; intros [J _]; contradiction | right; intros [J _]; contradiction].
Qed.


Lemma resolve_tell m t c v ts :
  resolve m t (eTell c v ts) = match told_decision m (group_of t) c v with
                               | None => Drop (attempt_of m (group_of t)) (Clash c v)
                               | Some None => Simple ts [] gNone [] [] []
                               | Some (Some x) => Simple ts (group_of t) (gTold c x) [] [] []
                               end.
Proof. reflexivity. Qed.



(* Two rounds apart kept, each as its rule answers. *)
Lemma kept_kept_alike m i t j u k1 p1 v1 hk1 hu1 q1 key1 x1 s1 k2 p2 v2 hk2 hu2 q2 key2 x2 s2 j1 i2 :
  let K1 := do_edit m i (Kept k1 (Ok v1) p1 v1) in let K2 := do_edit m j (Kept k2 (Ok v2) p2 v2) in
  wf improve m -> wf improve K1 -> wf improve K2 ->
  i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u -> group_of t = k1 -> group_of u = k2 ->
  find_group m k1 = Some hk1 -> kind hk1 = Round q1 key1 x1 s1 -> k1 <> [] -> find_group m (up hk1) = Some hu1 ->
  find_group m k2 = Some hk2 -> kind hk2 = Round q2 key2 x2 s2 -> k2 <> [] -> find_group m (up hk2) = Some hu2 ->
  within m k1 k2 = false -> within m k2 k1 = false ->
  nth_error (tasks K1) j1 = Some u -> nth_error (tasks K2) i2 = Some t ->
  (forall f w, find (layer hk1) f = Some w -> joins_well (answered m i k1 (Ok v1) p1) (up hk1) hu1 f w) ->
  (forall f w, find (layer hk2) f = Some w -> joins_well (answered m j k2 (Ok v2) p2) (up hk2) hu2 f w) ->
  (forall hb f w, find_group K2 (up hk1) = Some hb -> find (layer hk1) f = Some w -> joins_well (answered K2 i2 k1 (Ok v1) p1) (up hk1) hb f w) ->
  (forall hb f w, find_group K1 (up hk2) = Some hb -> find (layer hk2) f = Some w -> joins_well (answered K1 j1 k2 (Ok v2) p2) (up hk2) hb f w) ->
  names_once (do_edit K2 i2 (Kept k1 (Ok v1) p1 v1)) -> names_once (do_edit K1 j1 (Kept k2 (Ok v2) p2 v2)) ->
  alike (do_edit K2 i2 (Kept k1 (Ok v1) p1 v1)) (do_edit K1 j1 (Kept k2 (Ok v2) p2 v2)).
Proof.
  intros K1 K2 W W1 W2 Nij Hi Hj Gt Gu H1 Kh1 N1 Hu1 H2 Kh2 N2 Hu2 O12 O21 Hj1 Hi2 AW1 AW2 AW1b AW2b NA NB.
  pose proof W as (T & _ & _ & _ & _ & Wp & _).
  pose proof (wf_keepable m W) as Kp. pose proof (wf_keepable K1 W1) as Kp1. pose proof (wf_keepable K2 W2) as Kp2.
  assert (F1 : found m k1) by (unfold found; rewrite H1; discriminate). assert (F2 : found m k2) by (unfold found; rewrite H2; discriminate).
  assert (E1 : up_of m k1 = up hk1) by (unfold up_of; rewrite H1; reflexivity).
  assert (E2 : up_of m k2 = up hk2) by (unfold up_of; rewrite H2; reflexivity).
  assert (N12 : k1 <> k2) by (intro E; rewrite E, within_refl in O21; discriminate).
  assert (U12 : up hk1 <> k2) by (intro E; rewrite (within_step m k1 k2 T F1 N1), E1, E, within_refl, orb_true_r in O12; discriminate).
  assert (U21 : up hk2 <> k1) by (intro E; rewrite (within_step m k2 k1 T F2 N2), E2, E, within_refl, orb_true_r in O21; discriminate).
  pose proof (kept_fields m i k1 (Ok v1) p1 v1 hk1 hu1 q1 key1 x1 s1 Kp H1 Kh1 N1 Hu1 AW1) as KA1. fold K1 in KA1.
  pose proof (kept_fields m j k2 (Ok v2) p2 v2 hk2 hu2 q2 key2 x2 s2 Kp H2 Kh2 N2 Hu2 AW2) as KA2. fold K2 in KA2.
  pose proof (kept_as_found m K2 k2 hk2 hu2 v2 _ _ k1 hk1 KA2 H1 N12 (fun E => U21 (eq_sym E)) U12) as H1b.
  pose proof (kept_as_found m K1 k1 hk1 hu1 v1 _ _ k2 hk2 KA1 H2 (fun E => N12 (eq_sym E)) (fun E => U12 (eq_sym E)) U21) as H2b.
  (* the tasks that stay each side: all but the two bodies *)
  assert (Hu' : In u (without i (tasks m))) by (apply (in_without (tasks m) i j); [exact Nij | exact Hj]).
  apply In_nth_error in Hu' as [a Ha].
  set (Rest := without a (without i (tasks m))).
  assert (Pi : Permutation (without i (tasks m)) (u :: Rest)) by (apply without_perm; exact Ha).
  assert (Pj : Permutation (without j (tasks m)) (t :: Rest)).
  { apply (without_of_perm _ _ j u Hj). eapply Permutation_trans; [apply (without_perm _ i t Hi) |].
    eapply Permutation_trans; [apply perm_skip, Pi | apply perm_swap]. }
  assert (Rt1 : rehome_task k2 (up hk2) t = t) by (apply rehome_task_same; rewrite Gt; exact N12).
  assert (Ru2 : rehome_task k1 (up hk1) u = u) by (apply rehome_task_same; rewrite Gu; intro E; apply N12; symmetry; exact E).
  assert (PA : Permutation (without i2 (tasks K2)) (woken (awaiting m) k2 (Ok v2) None ++ map (rehome_task k2 (up hk2)) Rest)).
  { apply (without_of_perm _ _ i2 t Hi2). rewrite (proj1 KA2).
    eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, Pj |]. cbn [map]. rewrite Rt1. apply Permutation_sym, Permutation_middle. }
  assert (PB : Permutation (without j1 (tasks K1)) (woken (awaiting m) k1 (Ok v1) None ++ map (rehome_task k1 (up hk1)) Rest)).
  { apply (without_of_perm _ _ j1 u Hj1). rewrite (proj1 KA1).
    eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, Pi |]. cbn [map]. rewrite Ru2. apply Permutation_sym, Permutation_middle. }
  apply (kept_kept_as m K1 K2 (do_edit K2 i2 (Kept k1 (Ok v1) p1 v1)) (do_edit K1 j1 (Kept k2 (Ok v2) p2 v2)) k1 hk1 hu1 v1 None (without i (tasks m)) (without i2 (tasks K2))
           k2 hk2 hu2 v2 None (without j (tasks m)) (without j1 (tasks K1)) Rest T Wp H1 N1 Hu1 H2 N2 Hu2 O12 O21 KA1 KA2);
    [intros hb Hb; apply (kept_fields K2 i2 k1 (Ok v1) p1 v1 hk1 hb q1 key1 x1 s1 Kp2 H1b Kh1 N1 Hb (fun f w => AW1b hb f w Hb)) |
     intros hb Hb; apply (kept_fields K1 j1 k2 (Ok v2) p2 v2 hk2 hb q2 key2 x2 s2 Kp1 H2b Kh2 N2 Hb (fun f w => AW2b hb f w Hb)) |
     exact PA | exact PB | | | exact NA | exact NB];
    intros f o a0 Eo Ea; first [pose proof (proj2 (AW1 f a0 Ea)) as J | pose proof (proj2 (AW2 f a0 Ea)) as J]; rewrite Eo in J; exact J.
Qed.


(* A round apart from an attempt that fails stands as it was, and so do
   the joins of its keep. *)
Lemma dropped_round m A w r g h hu j j1 v p :
  let mD := ended m A w r in
  wf improve m -> names_once mD -> tree mD -> find_group m g = Some h -> find_group m (up h) = Some hu -> g <> [] ->
  within m g A = false ->
  find_group mD g = Some h /\ find_group mD (up h) = Some hu /\ attempt_of mD (up h) = attempt_of m (up h) /\
  (forall a, within mD g a = within m g a) /\
  (forall f w0, joins_well (answered mD j1 g (Ok v) p) (up h) hu f w0 <-> joins_well (answered m j g (Ok v) p) (up h) hu f w0).
Proof.
  intros mD W NmD TD Hg Hu Ng Og.
  pose proof W as (T & Nm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A0 & _).
  assert (Fg : found m g) by (unfold found; rewrite Hg; discriminate).
  assert (Fu : found m (up h)) by (unfold found; rewrite Hu; discriminate).
  assert (Eu : up_of m g = up h) by (unfold up_of; rewrite Hg; reflexivity).
  assert (Ou : within m (up h) A = false) by (rewrite <- Eu; apply up_outside; assumption).
  assert (OnU : forall y, In y (chain m (up h)) -> found m y /\ within m y A = false).
  { intros y Hy. assert (Fy : found m y) by (apply (chain_found m (up h) y T Fu Hy)). split; [exact Fy |].
    destruct (within m y A) eqn:E; [| reflexivity]. rewrite (within_trans m (up h) y A T Fu (proj2 (within_iff m (up h) y) Hy) E) in Ou. discriminate. }
  assert (FD : forall y, found m y -> within m y A = false -> find_group mD y = find_group m y)
    by (intros y Fy Oy; apply find_group_drop; assumption).
  assert (ChD : forall y, found m y -> within m y A = false -> chain mD y = chain m y)
    by (intros y Fy Oy; apply chain_drop; assumption).
  split; [rewrite FD; assumption | split; [rewrite FD; assumption | split; [| split]]].
  - unfold attempt_of. rewrite (ChD _ Fu Ou). f_equal. apply filter_ext_in. intros y Hy. destruct (OnU y Hy) as [Fy Oy].
    unfold kind_of. rewrite (FD y Fy Oy). reflexivity.
  - intro a. unfold within. rewrite (ChD g Fg Og). reflexivity.
  - intros f w0. apply joins_well_eq; [| reflexivity]. rewrite !held_upto_answered, (ChD _ Fu Ou).
    rewrite (upto_round_kinds_in m mD (chain m (up h))).
    + apply held_in_layers. intros y Hy. apply upto_round_within in Hy. destruct (OnU y Hy) as [Fy Oy].
      unfold layer_of. rewrite (FD y Fy Oy). reflexivity.
    + intros y Hy. destruct (OnU y Hy) as [Fy Oy]. unfold kind_of. rewrite (FD y Fy Oy). reflexivity.
Qed.

(* A round apart from another round kept stands as it was. *)
Lemma kept_round m j' g' r' p' v' h' hu' q' key' x' s' g h :
  keepable m -> find_group m g' = Some h' -> kind h' = Round q' key' x' s' -> g' <> [] -> find_group m (up h') = Some hu' ->
  (forall f w, find (layer h') f = Some w -> joins_well (answered m j' g' r' p') (up h') hu' f w) ->
  tree (do_edit m j' (Kept g' r' p' v')) ->
  find_group m g = Some h -> g <> [] -> within m g g' = false -> within m g' g = false ->
  let K := do_edit m j' (Kept g' r' p' v') in
  find_group K g = Some h /\ attempt_of K (up h) = attempt_of m (up h) /\ (forall a, within K g a = within m g a) /\
  (forall y, In y (chain m (up h)) -> found m y /\ within m y g' = false).
Proof.
  intros Kp Hg' Kh' Ng' Hu' AW TK Hg Ng O1 O2 K. pose proof Kp as (T & _).
  destruct (kept_outside m j' g' r' p' v' h' hu' q' key' x' s' Kp Hg' Kh' Ng' Hu' AW TK) as (Sm & Ch & Kd). fold K in Sm, Ch, Kd.
  assert (Fg : found m g) by (unfold found; rewrite Hg; discriminate).
  assert (Fg' : found m g') by (unfold found; rewrite Hg'; discriminate).
  assert (Fu : found m (up h)) by (replace (up h) with (up_of m g) by (unfold up_of; rewrite Hg; reflexivity); apply found_up; assumption).
  assert (Ou : within m (up h) g' = false) by (replace (up h) with (up_of m g) by (unfold up_of; rewrite Hg; reflexivity); apply up_outside; assumption).
  assert (OnU : forall y, In y (chain m (up h)) -> found m y /\ within m y g' = false).
  { intros y Hy. assert (Fy : found m y) by (apply (chain_found m (up h) y T Fu Hy)). split; [exact Fy |].
    destruct (within m y g') eqn:E; [| reflexivity]. rewrite (within_trans m (up h) y g' T Fu (proj2 (within_iff m (up h) y) Hy) E) in Ou. discriminate. }
  assert (Ngu : g <> up h').
  { intro E. assert (W : within m g' g = true) by (rewrite (within_step m g' g T Fg' Ng'); unfold up_of; rewrite Hg', <- E, within_refl, orb_true_r; reflexivity).
    rewrite W in O2. discriminate. }
  split; [rewrite (Sm g Fg O1 Ngu); exact Hg | split; [| split; [| exact OnU]]].
  - unfold attempt_of. rewrite (Ch _ Fu Ou). f_equal. apply filter_ext_in. intros y Hy. destruct (OnU y Hy) as [Fy Oy].
    rewrite (Kd y Fy Oy). reflexivity.
  - intro a. unfold within. rewrite (Ch g Fg O1). reflexivity.
Qed.


Lemma nodup_map_filter {A B} (f : A -> B) (p : A -> bool) l : NoDup (map f l) -> NoDup (map f (filter p l)).
Proof.
  induction l as [| x l IH]; intro N; cbn; [constructor |]. inversion N as [| ? ? Nx N1]; subst.
  destruct (p x); cbn; [constructor; [| apply IH, N1] | apply IH, N1].
  intro H. apply Nx. apply in_map_iff in H as (y & Ey & Hy). apply filter_In in Hy as [Hy _]. rewrite <- Ey. apply in_map, Hy.
Qed.

Lemma nodup_app_apart {A} (l1 l2 : list A) a : NoDup (l1 ++ l2) -> In a l1 -> In a l2 -> False.
Proof.
  induction l1 as [| x l1 IH]; intros N H1 H2; [destruct H1 |]. inversion N as [| ? ? Nx N1]; subst.
  destruct H1 as [<- | H1]; [apply Nx, in_or_app; right; exact H2 | exact (IH N1 H1 H2)].
Qed.

(* After a drop, names stay unique where they did after the drop of the
   same group in a machine that holds every group the first holds outside
   it, the same way, and sets aside the same. *)
Lemma names_ended_from m K c w r w' r' :
  asides_fresh m -> asides_fresh K -> names_once m -> back_of K c = back_of m c ->
  (forall x, found m x -> within m x c = false -> found K x /\ within K x c = false) ->
  names_once (ended K c w' r') -> names_once (ended m c w r).
Proof.
  intros A AK Nm Bk Inc NK. unfold names_once in *.
  rewrite (proj1 (proj2 (drop_fields K c w' r' AK))), Bk, map_app in NK.
  rewrite (proj1 (proj2 (drop_fields m c w r A))), map_app.
  apply NoDup_app; [apply (NoDup_app_remove_r _ _ NK) | apply nodup_map_filter, Nm |].
  intros a Ha Hb. apply in_map_iff in Hb as (h & Eh & Hh). apply filter_In in Hh as [Hh Ph]. unfold notin in Ph.
  assert (Fh : found m (gid h)) by (apply (group_found m h Nm Hh)).
  destruct (Inc (gid h) Fh ltac:(destruct (within m (gid h) c); [discriminate | reflexivity])) as [FK OK].
  apply (nodup_app_apart _ _ a NK Ha). rewrite <- Eh.
  destruct (find_group K (gid h)) as [h' |] eqn:E'; [| contradiction].
  pose proof E' as E''. apply find_group_some in E'' as [Hh' Gh'].
  rewrite <- Gh'. apply in_map, filter_In. split; [exact Hh' |]. unfold notin. rewrite Gh', OK. reflexivity.
Qed.


Local Abbreviation unique_kind := DiamondGroups.unique_kind.

(* No fact a group holds matters to a frame outside which the group
   stands: its facts were made on its way out (`layers_on_way`), a fact
   of a block stays in the block's try while the try is open
   (`owned_in_try`), and a hole has one maker. *)
Lemma layer_irrelevant m h f v F :
  wf improve m -> tries m -> layers_on_way m -> owned_in_try m ->
  In h (groups m) -> gid h <> [] -> find (layer h) f = Some v -> within m (gid h) F = false -> relevant m F f = false.
Proof.
  intros W Tr Lw Ot Hin Nh Ef Out.
  pose proof W as (T & Nm & One & Nbv & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & OT & _).
  destruct Tr as (Th & Tg & Tb).
  assert (Fh : found m (gid h)) by (apply (group_found m h Nm Hin)).
  assert (Inx : forall y, within m y F = true -> within m (gid h) y = true -> False).
  { intros y Hy Hxy. rewrite (within_trans m (gid h) y F T Fh Hxy Hy) in Out. discriminate. }
  pose proof (Lw h f v Hin Nh Ef) as M. apply existsb_exists in M as [y [Hy My]].
  destruct (find_group m y) as [hy |] eqn:Ehy; [| discriminate].
  pose proof Ehy as Ehy'. apply find_group_some in Ehy' as [Iny Gy].
  assert (Wy : within m (gid h) (gid hy) = true) by (rewrite Gy; apply within_iff, to_frame_chain, Hy).
  unfold relevant, made_inside, has_left, untold. unfold makes in My.
  destruct (fact_of_code f) as [b n | c'] eqn:Ec.
  - (* the block's block: made by its block or its try *)
    assert (Gone : gone m b = false).
    { destruct (kind hy) as [| q0 | b' | | | ] eqn:Ky; try discriminate; apply Nat.eqb_eq in My; subst b.
      - unfold gone. apply not_true_iff_false. intro E. apply existsb_exists in E as [e [He Ee]]. apply Nat.eqb_eq in Ee.
        apply key_of_inj in Ee. apply (Nbv hy q0 Iny Ky). rewrite <- Ee. apply in_map, He.
      - apply (Tg hy b' Iny Ky). }
    rewrite Gone, orb_false_r, orb_false_r. apply not_true_iff_false. intro E. apply existsb_exists in E as [x [Hx Px]].
    destruct (kind x) as [| q | b'' | | | ] eqn:Kx; try discriminate; apply andb_true_iff in Px as [Eb Wx]; apply Nat.eqb_eq in Eb.
    + (* a block inside the frame: the block of the fact, which holds the group *)
      apply (Inx (gid x) Wx). subst b.
      destruct (kind hy) as [| q0 | b' | | | ] eqn:Ky; try discriminate; apply Nat.eqb_eq in My.
      * apply key_of_inj in My. subst q0.
        assert (E : x = hy) by (apply (unique_kind (groups m) (fun h => match kind h with Block q => [q] | _ => [] end) q);
                                 [apply OT | exact Hx | exact Iny | rewrite Kx; reflexivity | rewrite Ky; reflexivity]).
        subst x. exact Wy.
      * destruct (Tb hy b' Iny Ky) as (hb & q' & Inb & Kb & Eq' & Wyb). rewrite <- My in Eq'. apply key_of_inj in Eq'. subst q'.
        assert (E : hb = x) by (apply (unique_kind (groups m) (fun h => match kind h with Block q => [q] | _ => [] end) q);
                                 [apply OT | exact Inb | exact Hx | rewrite Kb; reflexivity | rewrite Kx; reflexivity]).
        subst hb. apply (within_trans m (gid h) (gid hy) (gid x) T Fh Wy Wyb).
    + (* the block's try inside the frame, which holds every layer with the fact *)
      subst b''. apply (Inx (gid x) Wx). apply (Ot x b h f v n Hx Kx Hin Ef Ec).
  - (* a hole: one maker *)
    apply existsb_eqb_in in My. rewrite (Th hy c' Iny My). cbn. rewrite !orb_false_r.
    apply not_true_iff_false. intro E. apply existsb_exists in E as [x [Hx Px]].
    apply andb_true_iff in Px as [Wx Cx]. apply existsb_eqb_in in Cx.
    pose proof (One c' x hy Hx Iny Cx My) as Eg. rewrite Eg in Wx. exact (Inx (gid hy) Wx Wy).
Qed.

(* A round kept apart from a settled group leaves what the group reads as
   it was: the round stands outside the group's home, so none of its
   facts matters there (`layer_irrelevant`). *)
Lemma kept_kept_for m j u c v pp h hu q key x s g :
  let K := do_edit m j (Kept c (Ok v) pp v) in
  wf improve m -> wf improve K -> still_beside_trials improve final whole cells_of shape_of rule declare m -> tries m -> tries K ->
  layers_on_way m -> owned_in_try m -> (forall e, In e (items m) -> fst (fst e) = group_of (snd e)) ->
  nth_error (tasks m) j = Some u -> step_task m j u <> None -> group_of u = c ->
  find_group m c = Some h -> kind h = Round q key x s -> c <> [] -> find_group m (up h) = Some hu ->
  (forall f w, find (layer h) f = Some w -> joins_well (answered m j c (Ok v) pp) (up h) hu f w) ->
  found m g -> within m c g = false -> within m g c = false ->
  kept_for m K g.
Proof.
  intros K W WK Sb Tr TrK Lw Ot Sh Hj St Gu Hc Kh Nc Hu AW Fg Ocg Ogc.
  pose proof W as (T & Nm & One & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _).
  pose proof WK as (TK & NmK & _).
  pose proof (wf_keepable m W) as Kp.
  destruct (kept_fields m j c (Ok v) pp v h hu q key x s Kp Hc Kh Nc Hu AW) as (Kt & Kw & Ki & Kx & Kv & L & FL & Kf). fold K in Kt, Kw, Ki, Kx, Kv, Kf.
  destruct (kept_outside m j c (Ok v) pp v h hu q key x s Kp Hc Kh Nc Hu AW TK) as (Sm & Ch & _). fold K in Sm, Ch.
  pose proof Hc as Hc'. apply find_group_some in Hc' as [Inc Gc].
  assert (Fc : found m c) by (unfold found; rewrite Hc; discriminate).
  set (u0 := up h) in *.
  assert (Eu : up_of m c = u0) by (unfold up_of; rewrite Hc; reflexivity).
  assert (Fu : found m u0) by (unfold found; rewrite Hu; discriminate).
  assert (Wi : forall y a, found m y -> y <> c -> found m a -> a <> c -> within K y a = within m y a)
    by (intros y a Fy Ny Fa Na; apply (kept_within m j c (Ok v) pp v h hu q key x s a y Kp Hc Kh Nc Hu AW TK Fa Na Fy Ny)).
  set (F := home m g).
  assert (OutF : within m c F = false) by (rewrite <- Gu; apply (task_off_line m g j u W Sb Fg Hj St); rewrite Gu; exact Ocg).
  assert (gF : within m g F = true) by (apply within_iff; apply home_in).
  assert (HF : In F (chain m g)) by (apply home_in).
  assert (FF : found m F) by (apply (chain_found m g F T Fg HF)).
  assert (Ngc : g <> c) by (intro E; rewrite E, within_refl in Ogc; discriminate).
  assert (NFc : F <> c) by (intro E; rewrite E, within_refl in OutF; discriminate).
  assert (Wuc : within m c u0 = true) by (rewrite (within_step m c u0 T Fc Nc), Eu, within_refl, orb_true_r; reflexivity).
  assert (Ou0g : within m u0 g = false).
  { destruct (within m u0 g) eqn:E; [| reflexivity]. rewrite (within_trans m c u0 g T Fc Wuc E) in Ocg. discriminate. }
  assert (Ou0F : within m u0 F = false).
  { destruct (within m u0 F) eqn:E; [| reflexivity]. rewrite (within_trans m c u0 F T Fc Wuc E) in OutF. discriminate. }
  assert (Nu0c : u0 <> c) by (intro E; rewrite <- Eu in E; pose proof (up_not_within m c T Fc Nc) as Nw; rewrite E, within_refl in Nw; discriminate).
  (* what is within [g] or on its chain is apart from the round *)
  assert (Apart : forall y, found m y -> within m y g = true -> within m y c = false).
  { intros y Fy Wy. destruct (within m y c) eqn:E; [| reflexivity]. exfalso.
    destruct (comparable_within m y g c T Fy Wy E) as [E' | E']; [rewrite E' in Ogc | rewrite E' in Ocg]; discriminate. }
  assert (ApartF : forall y, found m y -> within m y F = true -> within m y c = false /\ y <> u0).
  { intros y Fy Wy. split.
    - destruct (within m y c) eqn:E; [| reflexivity]. exfalso.
      destruct (comparable_within m y F c T Fy Wy E) as [E' | E']; [| rewrite E' in OutF; discriminate].
      rewrite (within_trans m g F c T Fg gF E') in Ogc. discriminate.
    - intro E. rewrite E, Ou0F in Wy. discriminate. }
  assert (OnG : forall y, In y (chain m g) -> found m y /\ y <> c /\ within m y c = false).
  { intros y Hy. assert (Fy : found m y) by (apply (chain_found m g y T Fg Hy)). split; [exact Fy |].
    assert (Oy : within m y c = false).
    { destruct (within m y c) eqn:E; [| reflexivity]. rewrite (within_trans m g y c T Fg (proj2 (within_iff m g y) Hy) E) in Ogc. discriminate. }
    split; [intro E; rewrite E, within_refl in Oy; discriminate | exact Oy]. }
  assert (FK : forall y, found m y -> y <> c -> found K y).
  { intros y Fy Ny. unfold found. rewrite Kf, (same_path_ne y c Ny). destruct (same_path y u0); [discriminate |].
    destruct (find_group m y) eqn:E; [discriminate | exfalso; apply Fy; exact E]. }
  assert (Hu0K : find_group K u0 = Some (Group (gid hu) (up hu) (kind hu) L (made h ++ made hu) (main hu) (ends hu) (frozen hu)))
    by (rewrite Kf, (same_path_ne u0 c Nu0c), same_path_refl; reflexivity).
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]]]]].
  - intros y Fy Wy. apply Sm; [exact Fy | apply Apart; assumption |]. intro E. rewrite E, Ou0g in Wy. discriminate.
  - intros y FyK Wy. unfold found in FyK. rewrite Kf in FyK. destruct (same_path y c) eqn:E1; [contradiction |].
    assert (Ny : y <> c) by (intro E; rewrite E, same_path_refl in E1; discriminate).
    assert (Fy : found m y).
    { destruct (same_path y u0) eqn:E2; [apply same_path_true in E2; rewrite E2; exact Fu |].
      destruct (find_group m y) eqn:E; [unfold found; rewrite E; discriminate | contradiction]. }
    split; [exact Fy |]. rewrite <- (Wi y g Fy Ny Fg Ngc). exact Wy.
  - intros y Hy. destruct (OnG y Hy) as (Fy & Ny & Oy). split; [| split; [| apply FK; assumption]].
    + destruct (list_eq_dec Nat.eq_dec y u0) as [-> | Nu]; [unfold up_of; rewrite Hu0K, Hu; reflexivity |].
      unfold up_of. rewrite (Sm y Fy Oy Nu). reflexivity.
    + destruct (list_eq_dec Nat.eq_dec y u0) as [-> | Nu]; [unfold kind_of; rewrite Hu0K, Hu; reflexivity |].
      unfold kind_of. rewrite (Sm y Fy Oy Nu). reflexivity.
  - rewrite Kt, filter_app.
    rewrite (filter_none_in _ (woken _ _ _ _)).
    2: { intros t0 Ht0. rewrite (woken_group m c (Ok v) None t0 Wp Ht0 Fc), Eu, (Wi u0 g Fu Nu0c Fg Ngc). exact Ou0g. }
    cbn [app]. rewrite filter_map_swap.
    rewrite (filter_ext_in (fun t0 => within K (group_of (rehome_task c u0 t0)) g) (fun t0 => within m (group_of t0) g)).
    2: { intros t0 Ht0. unfold rehome_task. cbn [group_of moved]. unfold into.
         assert (Ft0 : found m (group_of t0)) by (apply (tasks_in m t0 W); eapply in_without_in; exact Ht0).
         destruct (same_path (group_of t0) c) eqn:E.
         - apply same_path_true in E. rewrite E, (Wi u0 g Fu Nu0c Fg Ngc), Ou0g, Ocg. reflexivity.
         - apply Wi; [exact Ft0 | intro E'; rewrite E', same_path_refl in E; discriminate | exact Fg | exact Ngc]. }
    rewrite (filter_without_out _ (tasks m) j u Hj) by (rewrite Gu; exact Ocg).
    rewrite map_id_in; [apply Permutation_refl |].
    intros t0 Ht0. apply filter_In in Ht0 as [_ Ht0]. apply rehome_task_same. intro E. rewrite E, Ocg in Ht0. discriminate.
  - rewrite Ki, filter_map_swap.
    rewrite (filter_ext_in (fun e => within K (fst (fst (rehome_item c u0 e))) g) (fun e => within m (fst (fst e)) g)).
    2: { intros [[a0 s0] t0] He. unfold rehome_item, into. cbn [fst].
         assert (Fa : found m a0) by (destruct G as [_ Gi]; apply (proj1 (Gi _ He))).
         destruct (same_path a0 c) eqn:E.
         - apply same_path_true in E. rewrite E, (Wi u0 g Fu Nu0c Fg Ngc), Ou0g, Ocg. reflexivity.
         - apply Wi; [exact Fa | intro E'; rewrite E', same_path_refl in E; discriminate | exact Fg | exact Ngc]. }
    rewrite map_id_in; [apply Permutation_refl |].
    intros [[a0 s0] t0] He. apply filter_In in He as [He Pe]. cbn [fst] in Pe. unfold rehome_item, into.
    assert (Na : a0 <> c) by (intro E; rewrite E, Ocg in Pe; discriminate).
    rewrite (same_path_ne a0 c Na), rehome_task_same; [reflexivity |]. pose proof (Sh _ He) as E2. cbn in E2. rewrite <- E2. exact Na.
  - intros y f Hy Rf. change (home m g) with F in Rf. destruct (OnG y Hy) as (Fy & Ny & Oy).
    destruct (list_eq_dec Nat.eq_dec y u0) as [-> | Nu]; [| unfold layer_of; rewrite (Sm y Fy Oy Nu); reflexivity].
    unfold layer_of. rewrite Hu0K, Hu. cbn [layer]. rewrite FL. unfold DiamondGroups.merged.
    destruct (find (layer h) f) as [w |] eqn:Ef; [| reflexivity]. exfalso.
    rewrite (layer_irrelevant m h f w F W Tr Lw Ot Inc ltac:(rewrite Gc; exact Nc) Ef ltac:(rewrite Gc; exact OutF)) in Rf. discriminate.
  - intros y f c' Hy Ec Mi. change (home m g) with F in Mi. destruct (OnG y Hy) as (Fy & Ny & Oy).
    destruct (list_eq_dec Nat.eq_dec y u0) as [-> | Nu]; [| unfold made_of; rewrite (Sm y Fy Oy Nu); reflexivity].
    unfold made_of. rewrite Hu0K, Hu. cbn [made]. rewrite in_app_iff. split; [intros [Hm | Hm]; [| exact Hm] | intro Hm; right; exact Hm].
    exfalso. unfold made_inside in Mi. rewrite Ec in Mi. apply existsb_exists in Mi as [h2 [Hin2 Hp2]].
    apply andb_true_iff in Hp2 as [Wh2 C2]. apply existsb_eqb_in in C2.
    pose proof (One c' h h2 Inc Hin2 Hm C2) as Eq. rewrite <- Eq, Gc, OutF in Wh2. discriminate.
  - intros b E. unfold gone in *. rewrite Kv. exact E.
  - intros f b n _ _. unfold gone. rewrite Kv. reflexivity.
  - rewrite Kw. unfold unwaited. rewrite filter_filter_and, filter_map_swap.
    rewrite (filter_ext_in (fun e => negb (same_path (fst (fst (rehome_waiter c u0 e))) c) && strictly K (fst (fst (rehome_waiter c u0 e))) g)
                           (fun e => strictly m (fst (fst e)) g)).
    2: { intros [[a0 k0] t0] He. cbn [rehome_waiter fst].
         assert (Fa : found m a0) by (apply (Wl _ He)).
         destruct (same_path a0 c) eqn:E; cbn [negb andb].
         - apply same_path_true in E. subst a0. unfold strictly. rewrite Ocg. reflexivity.
         - unfold strictly. rewrite Wi; [reflexivity | exact Fa | intro E'; rewrite E', same_path_refl in E; discriminate | exact Fg | exact Ngc]. }
    rewrite map_id_in; [apply Permutation_refl |].
    intros [[a0 k0] t0] He. apply filter_In in He as [He Pe]. cbn [fst] in Pe. unfold rehome_waiter. rewrite rehome_task_same; [reflexivity |].
    assert (Fa : found m a0) by (apply (Wl _ He)).
    destruct (find_group m a0) as [ha |] eqn:Ea; [| contradiction].
    rewrite (Wp a0 k0 t0 ha He Ea). intro E. unfold strictly in Pe. apply andb_true_iff in Pe as [Pa _].
    assert (Wac : within m a0 c = true).
    { pose proof Ea as Ea'. apply find_group_some in Ea' as [_ Ga].
      destruct (list_eq_dec Nat.eq_dec a0 []) as [-> | Na0].
      - exfalso. pose proof T as (_ & Ru & _). unfold up_of in Ru. rewrite Ea in Ru. rewrite Ru in E. apply Nc. symmetry. exact E.
      - rewrite (within_step m a0 c T Fa Na0). unfold up_of. rewrite Ea, E, within_refl, orb_true_r. reflexivity. }
    rewrite (Apart a0 Fa Pa) in Wac. discriminate.
  - rewrite Kx, filter_filter_and.
    rewrite (filter_ext_in (fun e => negb (same_path (trial_of e) c) && strictly K (trial_of e) g) (fun e => strictly m (trial_of e) g));
      [apply Permutation_refl |].
    intros e He. destruct (proj1 Al e He) as (ht & Eh & _). assert (Fe : found m (trial_of e)) by (unfold found; rewrite Eh; discriminate).
    destruct (same_path (trial_of e) c) eqn:E; cbn [negb andb].
    + apply same_path_true in E. unfold strictly. rewrite E, Ocg. reflexivity.
    + unfold strictly. rewrite Wi; [reflexivity | exact Fe | intro E'; rewrite E', same_path_refl in E; discriminate | exact Fg | exact Ngc].
  - intros r f Hr Rf. apply (made_inside_kept m K g F r f W WK Tr TrK ltac:(intros b E; unfold gone in *; rewrite Kv; exact E) Fg HF Hr); [| | | exact Rf].
    + intros h0 Hin0 Hw0. assert (Fh0 : found m (gid h0)) by (apply (group_found m h0 Nm Hin0)).
      destruct (ApartF (gid h0) Fh0 Hw0) as [O0 N0].
      pose proof (Sm (gid h0) Fh0 O0 N0) as E. rewrite (find_group_in m h0 Nm Hin0) in E.
      apply find_group_some in E as [E _]. exact E.
    + intros h0 Hin0 Hw0. assert (FK0 : find_group K (gid h0) = Some h0) by (apply (find_group_in K h0 NmK Hin0)).
      rewrite Kf in FK0. destruct (same_path (gid h0) c) eqn:E1; [discriminate |].
      assert (N1 : gid h0 <> c) by (intro E; rewrite E, same_path_refl in E1; discriminate).
      destruct (same_path (gid h0) u0) eqn:E2.
      * exfalso. apply same_path_true in E2. rewrite E2, (Wi u0 F Fu Nu0c FF NFc), Ou0F in Hw0. discriminate.
      * destruct (find_group m (gid h0)) as [h1 |] eqn:E3; [| discriminate]. cbn in FK0. injection FK0 as Eh.
        assert (Fh1 : found m (gid h0)) by (unfold found; rewrite E3; discriminate).
        rewrite (Wi (gid h0) F Fh1 N1 FF NFc) in Hw0.
        destruct (ApartF (gid h0) Fh1 Hw0) as [O1 _].
        pose proof E3 as E3'. apply find_group_some in E3' as [In1 G1].
        rewrite reup_same in Eh.
        2: { intro Eup. assert (W1 : within m (gid h1) c = true).
             { destruct (list_eq_dec Nat.eq_dec (gid h1) []) as [E0 | N0].
               - exfalso. pose proof T as (_ & Ru & _). unfold up_of in Ru. rewrite <- E0, (find_group_in m h1 Nm In1) in Ru.
                 rewrite Ru, E0 in Eup. apply Nc. symmetry. exact Eup.
               - assert (Fh : found m (gid h1)) by (apply (group_found m h1 Nm In1)).
                 rewrite (within_step m (gid h1) c T Fh N0). unfold up_of. rewrite (find_group_in m h1 Nm In1), Eup, within_refl, orb_true_r. reflexivity. }
             rewrite G1, O1 in W1. discriminate. }
        subst h0. split; [exact In1 | exact Hw0].
    + intros y a Fy Wy. destruct (ApartF y Fy Wy) as [Oy _]. unfold within. rewrite (Ch y Fy Oy). reflexivity.
Qed.



(* Joins read only the groups. *)
Lemma joins_same_groups m m' u hu f w : groups m' = groups m -> (joins_well m' u hu f w <-> joins_well m u hu f w).
Proof.
  intro G. destruct (same_groups_reads m m' G) as [F Ch]. apply joins_well_eq; [| reflexivity].
  rewrite Ch. rewrite (upto_round_kinds_in m m' (chain m u)) by (intros y _; unfold kind_of; rewrite F; reflexivity).
  apply held_in_layers. intros y _. unfold layer_of. rewrite F. reflexivity.
Qed.

Local Abbreviation chose := DiamondGroups.chose.

(* An item chosen beside a round kept as its rule answers. *)
Lemma choose_kept_alike m j0 (e : item) j1 i u k p v hk hu q key x s i' :
  let K := do_edit m i (Kept k (Ok v) p v) in
  keepable m -> find_group m k = Some hk -> kind hk = Round q key x s -> k <> [] -> find_group m (up hk) = Some hu ->
  (forall f w, find (layer hk) f = Some w -> joins_well (answered m i k (Ok v) p) (up hk) hu f w) ->
  nth_error (tasks m) i = Some u -> nth_error (tasks (chose m j0 e)) i' = Some u -> group_of u = k ->
  names_once (chose K j1 e) -> names_once (do_edit (chose m j0 e) i' (Kept k (Ok v) p v)) ->
  nth_error (items m) j0 = Some e -> nth_error (items K) j1 = Some e ->
  fst (fst e) <> k -> group_of (snd e) <> k ->
  alike (chose K j1 e) (do_edit (chose m j0 e) i' (Kept k (Ok v) p v)).
Proof.
  intros K Kp Hk Kh Nk Hu AW Hi Hi' Gu N1 N2 Hj0 Hj1 E1 E2.
  assert (AWc : forall f w, find (layer hk) f = Some w -> joins_well (answered (chose m j0 e) i' k (Ok v) p) (up hk) hu f w).
  { intros f w H. rewrite joins_well_answered. pose proof (AW f w H) as J. rewrite joins_well_answered in J.
    apply (proj2 (joins_same_groups m (chose m j0 e) (up hk) hu f w eq_refl)), J. }
  assert (P : Permutation (without i' (tasks (chose m j0 e))) (snd e :: without i (tasks m))).
  { apply (without_of_perm _ _ i' u Hi'). cbn [chose tasks with_items with_tasks].
    eapply Permutation_trans; [apply perm_skip, (without_perm _ i u Hi) | apply perm_swap]. }
  apply (choose_kept_as m j0 e j1 K _ k hk hu v None _ _ (kept_fields m i k (Ok v) p v hk hu q key x s Kp Hk Kh Nk Hu AW)
           (kept_fields (chose m j0 e) i' k (Ok v) p v hk hu q key x s (keepable_chose improve m j0 e Kp) Hk Kh Nk Hu AWc)
           P N1 N2 Hj0 Hj1 E1 E2).
Qed.

(* Joins read only the chain and the groups on it. *)
Lemma joins_same_chain m m' u hu f w :
  chain m' u = chain m u -> (forall y, In y (chain m u) -> find_group m' y = find_group m y) ->
  (joins_well m' u hu f w <-> joins_well m u hu f w).
Proof.
  intros Ch F. apply joins_well_eq; [| reflexivity].
  rewrite Ch. rewrite (upto_round_kinds_in m m' (chain m u)) by (intros y Hy; unfold kind_of; rewrite (F y Hy); reflexivity).
  apply held_in_layers. intros y Hy. apply upto_round_within in Hy. unfold layer_of. rewrite (F y Hy). reflexivity.
Qed.

(* A round started again beside a round kept as its rule answers, the
   kept round not inside it. *)
Lemma again_kept_alike m k q key y st i u g p v hg hu qg keyg xg sg i' :
  let mA := again m k q key y st in let mK := do_edit m i (Kept g (Ok v) p v) in
  wf improve m -> wf improve mA -> wf improve mK -> k <> [] -> found m k ->
  nth_error (tasks m) i = Some u -> group_of u = g -> nth_error (tasks mA) i' = Some u ->
  find_group m g = Some hg -> kind hg = Round qg keyg xg sg -> g <> [] -> find_group m (up hg) = Some hu ->
  (forall f w, find (layer hg) f = Some w -> joins_well (answered m i g (Ok v) p) (up hg) hu f w) ->
  within m g k = false -> k <> g ->
  names_once (again mK k q key y st) -> names_once (do_edit mA i' (Kept g (Ok v) p v)) ->
  alike (again mK k q key y st) (do_edit mA i' (Kept g (Ok v) p v)).
Proof.
  intros mA mK W WA WK Nk Fk Hi Gu Hi' Hg Kh Ng Hu AW Ogk Nkg NL NR.
  pose proof W as (T & _). pose proof WA as (TA & _). pose proof WK as (TK & _).
  pose proof (wf_keepable m W) as Kp. pose proof (wf_keepable mA WA) as KpA.
  set (u0 := up hg) in *.
  assert (Fg : found m g) by (unfold found; rewrite Hg; discriminate).
  assert (Eu : up_of m g = u0) by (unfold up_of; rewrite Hg; reflexivity).
  assert (Fu : found m u0) by (unfold found; rewrite Hu; discriminate).
  assert (Ouk : within m u0 k = false) by (rewrite <- Eu; apply up_outside; assumption).
  destruct (again_outside m k q key y st T TA Nk) as (Sm & Ch). fold mA in Sm, Ch.
  assert (HgA : find_group mA g = Some hg) by (rewrite Sm; assumption).
  assert (HuA : find_group mA u0 = Some hu) by (rewrite Sm; assumption).
  assert (AWA : forall f w, find (layer hg) f = Some w -> joins_well (answered mA i' g (Ok v) p) u0 hu f w).
  { intros f w H. rewrite joins_well_answered. pose proof (AW f w H) as J. rewrite joins_well_answered in J.
    assert (Fy : forall z, In z (chain m u0) -> find_group mA z = find_group m z).
    { intros z Hz. assert (Fz : found m z) by (apply (chain_found m u0 z T Fu Hz)). apply Sm; [exact Fz |].
      destruct (within m z k) eqn:E; [| reflexivity]. rewrite (within_trans m u0 z k T Fu (proj2 (within_iff m u0 z) Hz) E) in Ouk. discriminate. }
    apply (proj2 (joins_same_chain m mA u0 hu f w (Ch u0 Fu Ouk) Fy)), J. }
  set (P := fun x0 => notin m k (group_of x0)).
  assert (Pu : P u = true) by (unfold P, notin; rewrite Gu, Ogk; reflexivity).
  assert (PT : Permutation (filter P (tasks m)) (u :: filter P (without i (tasks m)))).
  { pose proof (Permutation_filter P _ _ (without_perm (tasks m) i u Hi)) as E. cbn in E. rewrite Pu in E. exact E. }
  assert (PA : Permutation (without i' (tasks mA)) (begun_task k key y st :: filter P (without i (tasks m)))).
  { apply (without_of_perm _ _ i' u Hi'). unfold mA. rewrite (proj1 (again_fields m k q key y st)). fold P.
    eapply Permutation_trans; [apply perm_skip, PT | apply perm_swap]. }
  apply (again_kept_as m k q key y st mK (do_edit mA i' (Kept g (Ok v) p v)) g hg hu v None (without i (tasks m)) (without i' (tasks mA))
           W TA Nk Fk Hg Ng Hu Ogk Nkg (kept_fields m i g (Ok v) p v hg hu qg keyg xg sg Kp Hg Kh Ng Hu AW)
           (kept_fields mA i' g (Ok v) p v hg hu qg keyg xg sg KpA HgA Kh Ng HuA AWA));
    [intros x0 Fx Nx; apply (kept_within m i g (Ok v) p v hg hu qg keyg xg sg k x0 Kp Hg Kh Ng Hu AW TK Fk Nkg Fx Nx) |
     intros x0 Hx; apply (tasks_in m x0 W); eapply in_without_in; exact Hx | exact PA | exact NL | exact NR].
Qed.

Local Abbreviation keep_fields := (DiamondGroups.keep_fields improve final whole cells_of shape_of rule declare laws).
Local Abbreviation woken_keep := (DiamondGroups.woken_keep improve final whole cells_of shape_of rule declare laws).
Local Abbreviation saved_kept := (DiamondGroups.saved_kept improve final whole cells_of shape_of rule declare laws kept).
Local Abbreviation kept_for_inside := (DiamondGroups.kept_for_inside improve final whole cells_of shape_of rule declare laws kept).

(* A trial opened beside a round kept as its rule answers, the round not
   inside the trial's group. *)
Lemma open_kept_alike m i t b kk i1 j u c p v hc hu qc keyc xc sc jO :
  let mK := do_edit m j (Kept c (Ok v) p v) in let mO := attempted m i t b kk Trial in
  wf improve m -> wf improve mK -> wf improve mO -> kind_of m [] = Root ->
  nth_error (tasks m) j = Some u -> group_of u = c -> nth_error (tasks mO) jO = Some u ->
  find_group m c = Some hc -> kind hc = Round qc keyc xc sc -> c <> [] -> find_group m (up hc) = Some hu ->
  (forall f w, find (layer hc) f = Some w -> joins_well (answered m j c (Ok v) p) (up hc) hu f w) ->
  names_once (attempted mK i1 t b kk Trial) -> names_once (do_edit mO jO (Kept c (Ok v) p v)) ->
  nth_error (tasks m) i = Some t -> nth_error (tasks mK) i1 = Some t ->
  found m (group_of t) -> group_of t <> [] -> within m c (group_of t) = false ->
  inside_kept m mK (group_of t) ->
  alike (attempted mK i1 t b kk Trial) (do_edit mO jO (Kept c (Ok v) p v)).
Proof.
  intros mK mO W WK WO Rt Hj Gu HjO Hc Kh Nc Hu AW NA NB Hi Hi1 Fg Ng Okg K0.
  pose proof W as (T & _). pose proof WO as (TO & NmO & _).
  pose proof (wf_keepable m W) as Kp. pose proof (wf_keepable mO WO) as KpO.
  set (g := group_of t) in *. set (n := advance (place_of t)).
  destruct (open_outside m i t b kk T TO NmO Fg Ng) as (Sm & ChO & _). fold mO g n in Sm, ChO.
  assert (Fc : found m c) by (unfold found; rewrite Hc; discriminate).
  set (u0 := up hc) in *.
  assert (Eu : up_of m c = u0) by (unfold up_of; rewrite Hc; reflexivity).
  assert (Fu : found m u0) by (unfold found; rewrite Hu; discriminate).
  assert (Nkg : c <> g) by (intro E; rewrite E, within_refl in Okg; discriminate).
  assert (Ouk : within m u0 g = false).
  { destruct (within m u0 g) eqn:E; [| reflexivity]. rewrite (within_step m c g T Fc Nc), Eu, E, orb_true_r in Okg. discriminate. }
  assert (HkO : find_group mO c = Some hc) by (rewrite (Sm c Fc Okg); exact Hc).
  assert (HuO : find_group mO u0 = Some hu) by (rewrite (Sm u0 Fu Ouk); exact Hu).
  assert (AWO : forall f w, find (layer hc) f = Some w -> joins_well (answered mO jO c (Ok v) p) u0 hu f w).
  { intros f w H. rewrite joins_well_answered. pose proof (AW f w H) as J. rewrite joins_well_answered in J.
    assert (Fy : forall z, In z (chain m u0) -> find_group mO z = find_group m z).
    { intros z Hz. assert (Fz : found m z) by (apply (chain_found m u0 z T Fu Hz)). apply Sm; [exact Fz |].
      destruct (within m z g) eqn:E; [| reflexivity]. rewrite (within_trans m u0 z g T Fu (proj2 (within_iff m u0 z) Hz) E) in Ouk. discriminate. }
    apply (proj2 (joins_same_chain m mO u0 hu f w (ChO u0 Fu (or_intror Ouk)) Fy)), J. }
  pose proof (kept_fields m j c (Ok v) p v hc hu qc keyc xc sc Kp Hc Kh Nc Hu AW) as KA. fold mK u0 in KA.
  assert (Rt_k : rehome_task c u0 t = t) by (apply rehome_task_same; exact (fun E => Nkg (eq_sym E))).
  assert (Ru_g : rehome_task g n u = u) by (apply rehome_task_same; rewrite Gu; exact Nkg).
  assert (Nij : i <> j) by (intro E; subst j; rewrite Hi in Hj; injection Hj as <-; apply Nkg; rewrite <- Gu; reflexivity).
  assert (Hu' : In u (without i (tasks m))) by (apply (in_without (tasks m) i j); [exact Nij | exact Hj]).
  apply In_nth_error in Hu' as [a Ha].
  set (Rest := without a (without i (tasks m))).
  assert (Pi : Permutation (without i (tasks m)) (u :: Rest)) by (apply without_perm; exact Ha).
  assert (Pj : Permutation (without j (tasks m)) (t :: Rest)).
  { apply (without_of_perm _ _ j u Hj). eapply Permutation_trans; [apply (without_perm _ i t Hi) |].
    eapply Permutation_trans; [apply perm_skip, Pi | apply perm_swap]. }
  apply (open_kept_as m i t b kk i1 mK (do_edit mO jO (Kept c (Ok v) p v)) c hc hu v None (without j (tasks m)) (without jO (tasks mO)) Rest
           W WK WO Rt Hc Nc Hu KA (kept_fields mO jO c (Ok v) p v hc hu qc keyc xc sc KpO HkO Kh Nc HuO AWO)); try assumption.
  - apply (without_of_perm _ _ i1 t Hi1). rewrite (proj1 KA).
    eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, Pj |]. cbn [map]. rewrite (rehome_task_same c (up hc) t (fun E => Nkg (eq_sym E))).
    apply Permutation_sym, Permutation_middle.
  - apply (without_of_perm _ _ jO u HjO). unfold mO. rewrite (proj1 (open_fields m i t b kk)). fold g n.
    eapply Permutation_trans; [apply perm_skip, Permutation_map, Pi |]. cbn [map]. rewrite Ru_g. apply perm_swap.
Qed.

(* A group that is no round holds no fact a round apart from its home
   holds: its facts were made inside its home (`layers_home`), the
   round's are of no matter there (`layer_irrelevant`). *)
Lemma round_apart_layers m g hg hc f :
  wf improve m -> tries m -> layers_on_way m -> owned_in_try m -> layers_home m -> kind_of m [] = Root ->
  find_group m g = Some hg -> no_round (kind hg) -> g <> [] ->
  In hc (groups m) -> gid hc <> [] -> within m (gid hc) (home m g) = false ->
  find (layer hg) f <> None -> find (layer hc) f = None.
Proof.
  intros W Tr Lw Ot Lh Rt Hg U Ng Inc Nc Out Ef. pose proof W as (T & _).
  destruct (find (layer hc) f) as [w |] eqn:Ec; [exfalso | reflexivity].
  pose proof (layer_irrelevant m hc f w (home m g) W Tr Lw Ot Inc Nc Ec Out) as Ir.
  destruct (find (layer hg) f) as [a |] eqn:Ea; [| contradiction].
  pose proof Hg as Hg'. apply find_group_some in Hg' as [Ing Gg].
  pose proof (Lh hg f a Ing ltac:(rewrite Gg; exact Ng) Ea) as Mi. rewrite Gg in Mi.
  assert (Fg : found m g) by (unfold found; rewrite Hg; discriminate).
  assert (Thr : through m [] = false) by (unfold through; rewrite Rt; reflexivity).
  rewrite (home_frame m g ltac:(unfold kind_of; rewrite Hg; exact U) T Thr Fg) in Ir.
  unfold relevant in Ir. rewrite Mi in Ir. discriminate.
Qed.

(* A group kept as its plan, beside a round apart from it kept as its
   rule answers: their layers are apart, so the joins meet in either
   order. *)
Lemma keep_kept_alike m g v hg hu i u c p vc hc huc qc keyc xc sc i' :
  let mG := keep m g v in let mK := do_edit m i (Kept c (Ok vc) p vc) in
  wf improve m -> wf improve mG -> wf improve mK ->
  no_round (kind hg) -> find_group m g = Some hg -> g <> [] -> find_group m (up hg) = Some hu ->
  nth_error (tasks m) i = Some u -> group_of u = c -> nth_error (tasks mG) i' = Some u ->
  find_group m c = Some hc -> kind hc = Round qc keyc xc sc -> c <> [] -> find_group m (up hc) = Some huc ->
  within m g c = false -> within m c g = false ->
  (forall f w, find (layer hc) f = Some w -> joins_well (answered m i c (Ok vc) p) (up hc) huc f w) ->
  (forall hb f w, find_group mG (up hc) = Some hb -> find (layer hc) f = Some w -> joins_well (answered mG i' c (Ok vc) p) (up hc) hb f w) ->
  names_once (keep mK g v) -> names_once (do_edit mG i' (Kept c (Ok vc) p vc)) ->
  alike (keep mK g v) (do_edit mG i' (Kept c (Ok vc) p vc)).
Proof.
  intros mG mK W WG WK U Hg Ng Hu Hi Gu Hi' Hc Khc Nc Huc Ogc Ocg AWc AWb NA NB.
  pose proof W as (T & _ & _ & _ & _ & Wp & _).
  pose proof (wf_keepable m W) as Kp. pose proof (wf_keepable mG WG) as KpG. pose proof (wf_keepable mK WK) as KpK.
  assert (Fg : found m g) by (unfold found; rewrite Hg; discriminate). assert (Fc : found m c) by (unfold found; rewrite Hc; discriminate).
  assert (Eg : up_of m g = up hg) by (unfold up_of; rewrite Hg; reflexivity).
  assert (Ec : up_of m c = up hc) by (unfold up_of; rewrite Hc; reflexivity).
  assert (Ngc : g <> c) by (intro E; rewrite E, within_refl in Ocg; discriminate).
  assert (Ugc : up hg <> c) by (intro E; rewrite (within_step m g c T Fg Ng), Eg, E, within_refl, orb_true_r in Ogc; discriminate).
  assert (Ucg : up hc <> g) by (intro E; rewrite (within_step m c g T Fc Nc), Ec, E, within_refl, orb_true_r in Ocg; discriminate).
  pose proof (keep_fields m g v hg hu Kp U Hg Ng Hu) as KA1. fold mG in KA1.
  pose proof (kept_fields m i c (Ok vc) p vc hc huc qc keyc xc sc Kp Hc Khc Nc Huc AWc) as KA2. fold mK in KA2.
  pose proof (kept_as_found m mK c hc huc vc _ _ g hg KA2 Hg Ngc (fun E => Ucg (eq_sym E)) Ugc) as H1b.
  pose proof (kept_as_found m mG g hg hu v _ _ c hc KA1 Hc (fun E => Ngc (eq_sym E)) (fun E => Ugc (eq_sym E)) Ucg) as H2b.
  assert (Rg : rehome_task g (up hg) u = u) by (apply rehome_task_same; rewrite Gu; exact (fun E => Ngc (eq_sym E))).
  assert (PB : Permutation (without i' (tasks mG)) (woken (awaiting m) g (Ok v) (keep_at hg) ++ map (rehome_task g (up hg)) (without i (tasks m)))).
  { apply (without_of_perm _ _ i' u Hi'). rewrite (proj1 KA1).
    eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, (without_perm _ i u Hi) |]. cbn [map]. rewrite Rg.
    apply Permutation_sym, Permutation_middle. }
  apply (kept_kept_as m mG mK (keep mK g v) (do_edit mG i' (Kept c (Ok vc) p vc)) g hg hu v (keep_at hg) (tasks m) (tasks mK)
           c hc huc vc None (without i (tasks m)) (without i' (tasks mG)) (without i (tasks m)) T Wp Hg Ng Hu Hc Nc Huc Ogc Ocg KA1 KA2);
    [intros hb Hb; apply (keep_fields mK g v hg hb KpK U H1b Ng Hb) |
     intros hb Hb; apply (kept_fields mG i' c (Ok vc) p vc hc hb qc keyc xc sc KpG H2b Khc Nc Hb (fun f w => AWb hb f w Hb)) |
     rewrite (proj1 KA2); apply Permutation_refl | exact PB |
     intros f o a; apply (keep_joins_layers m g hg hu f o a Kp U Hg Ng Hu) |
     intros f o a Eo Ea; pose proof (proj2 (AWc f a Ea)) as J; rewrite Eo in J; exact J | exact NA | exact NB].
Qed.


(* A round kept the same where only what was said differs. *)
Lemma kept_unsaid y s0 j g v p hg hu q key x s :
  keepable y -> find_group y g = Some hg -> kind hg = Round q key x s -> g <> [] -> find_group y (up hg) = Some hu ->
  (forall f w, find (layer hg) f = Some w -> joins_well (answered y j g (Ok v) p) (up hg) hu f w) ->
  names_once (do_edit (with_said y s0) j (Kept g (Ok v) p v)) -> names_once (do_edit y j (Kept g (Ok v) p v)) ->
  alike (do_edit (with_said y s0) j (Kept g (Ok v) p v)) (do_edit y j (Kept g (Ok v) p v)).
Proof.
  intros Kp Hg Kh Ng Hu AW NA NB.
  assert (Kp' : keepable (with_said y s0)) by (apply (keepable_same improve y); [reflexivity | reflexivity | exact Kp]).
  assert (AW' : forall f w, find (layer hg) f = Some w -> joins_well (answered (with_said y s0) j g (Ok v) p) (up hg) hu f w).
  { intros f w H. rewrite joins_well_answered. pose proof (AW f w H) as J. rewrite joins_well_answered in J.
    apply (proj2 (joins_same_groups y (with_said y s0) (up hg) hu f w eq_refl)), J. }
  destruct (kept_fields y j g (Ok v) p v hg hu q key x s Kp Hg Kh Ng Hu AW) as (Kt & Kw & Ki & Kx & Kv & L & FL & Kf).
  destruct (kept_fields (with_said y s0) j g (Ok v) p v hg hu q key x s Kp' Hg Kh Ng Hu AW') as (Ct & Cw & Ci & Cx & Cv & L' & FL' & Cf).
  apply alike_by_find; [exact NA | exact NB | rewrite Ct, Kt; apply Permutation_refl | rewrite Cw, Kw; apply Permutation_refl |
                        rewrite Ci, Ki; apply Permutation_refl | rewrite Cx, Kx; apply up_to_refl, aside_alike_refl | rewrite Cv, Kv; apply Permutation_refl |].
  intro z. rewrite Cf, Kf. destruct (same_path z g); [exact Logic.I |]. destruct (same_path z (up hg)).
  - cbn. unfold group_alike, layer_alike. cbn. repeat split; try reflexivity; try tauto. intro f. rewrite FL, FL'. reflexivity.
  - apply opt_alike_refl.
Qed.

(* A round's joins, after a group apart from it is kept, at the facts the
   group does not hold. *)
Lemma joins_after_keep m g v hg hu c j j' r p f w u0 huc hb :
  keepable m -> no_round (kind hg) -> find_group m g = Some hg -> g <> [] -> find_group m (up hg) = Some hu ->
  tree (keep m g v) -> found m u0 -> within m u0 g = false -> find_group m u0 = Some huc ->
  find_group (keep m g v) u0 = Some hb -> find (layer hg) f = None ->
  (joins_well (answered (keep m g v) j' c r p) u0 hb f w <-> joins_well (answered m j c r p) u0 huc f w).
Proof.
  intros Kp U Hg Ng Hu TK Fu Ou Huc Hb Ef. pose proof Kp as (T & _). rewrite !joins_well_answered.
  destruct (keep_fields m g v hg hu Kp U Hg Ng Hu) as (_ & _ & _ & _ & _ & L & FL & Kf).
  destruct (DiamondGroups.keep_outside improve final whole cells_of shape_of rule declare laws m g v hg hu Kp U TK Hg Ng Hu) as (_ & Ch & Kd).
  assert (Lay : forall y, found m y -> within m y g = false -> find (layer_of (keep m g v) y) f = find (layer_of m y) f).
  { intros y Fy Oy. assert (Nyg : y <> g) by (intro E; rewrite E, within_refl in Oy; discriminate).
    unfold layer_of. rewrite Kf, (same_path_ne y g Nyg). destruct (same_path y (up hg)) eqn:E.
    - apply same_path_true in E. subst y. rewrite Hu. cbn. rewrite FL. unfold DiamondGroups.merged. rewrite Ef. reflexivity.
    - destruct (find_group m y); reflexivity. }
  assert (OnU : forall y, In y (chain m u0) -> found m y /\ within m y g = false).
  { intros y Hy. assert (Fy : found m y) by (apply (chain_found m u0 y T Fu Hy)). split; [exact Fy |].
    destruct (within m y g) eqn:E; [| reflexivity]. rewrite (within_trans m u0 y g T Fu (proj2 (within_iff m u0 y) Hy) E) in Ou. discriminate. }
  apply joins_well_eq.
  - rewrite (Ch u0 Fu Ou). rewrite (upto_round_kinds_in m (keep m g v) (chain m u0)) by (intros y Hy; destruct (OnU y Hy) as [Fy Oy]; apply Kd; assumption).
    apply held_in_layers. intros y Hy. apply upto_round_within in Hy. destruct (OnU y Hy) as [Fy Oy]. apply Lay; assumption.
  - pose proof (Lay u0 Fu Ou) as E. unfold layer_of in E. rewrite Hb, Huc in E. exact E.
Qed.


(* Nothing a keep reads is what was said: a keep that joins carries it
   along unchanged. *)
Lemma tell_in_said m s g f x : tell_in (with_said m s) g f x = with_said (tell_in m g f x) s.
Proof. unfold tell_in. change (find_group (with_said m s) g) with (find_group m g). destruct (find_group m g); reflexivity. Qed.

Lemma told_in_said m s g f v : told_in improve shape_of (with_said m s) g f v = option_map (fun y => with_said y s) (told_in improve shape_of m g f v).
Proof.
  assert (Eh : held_in improve (with_said m s) (upto_round (with_said m s) (chain (with_said m s) g)) f =
               held_in improve m (upto_round m (chain m g)) f).
  { rewrite (said_chain m s g), (upto_round_kinds_in m (with_said m s)) by reflexivity. apply held_in_layers. intros; reflexivity. }
  unfold Machine.told_in. cbv zeta. rewrite Eh.
  change (layer_of (with_said m s) g) with (layer_of m g).
  destruct (negb _); [reflexivity |]. destruct (find (layer_of m g) f) as [o |]; cbn; [| rewrite tell_in_said; reflexivity].
  destruct (improve f o v) as [y |]; cbn; [| reflexivity]. destruct (Nat.eqb y o); [reflexivity | rewrite tell_in_said; reflexivity].
Qed.

Lemma join_into_said m s u l :
  join_into improve shape_of (with_said m s) u l = match join_into improve shape_of m u l with inl y => inl (with_said y s) | inr e => inr e end.
Proof.
  unfold Machine.join_into. induction (rev (view_layer l)) as [| [f v] xs IH]; cbn; [reflexivity |].
  rewrite IH. destruct (fold_right _ (inl m) xs) as [y | e]; [| reflexivity].
  rewrite told_in_said. destruct (told_in improve shape_of y u f v); reflexivity.
Qed.

Lemma kept_said y s0 j g r p v :
  (exists y1, join_into improve shape_of (answered y j g r p) (up_of y g) (layer_of y g) = inl y1) ->
  do_edit (with_said y s0) j (Kept g r p v) = with_said (do_edit y j (Kept g r p v)) s0.
Proof.
  intros (y1 & J). rewrite !kept_answered.
  change (answered (with_said y s0) j g r p) with (with_said (answered y j g r p) s0).
  set (a := answered y j g r p) in *. unfold Machine.keep.
  change (up_of (with_said a s0) g) with (up_of a g). change (layer_of (with_said a s0) g) with (layer_of a g).
  assert (Ua : up_of a g = up_of y g) by (unfold a, up_of; rewrite find_group_answered; destruct (find_group y g) as [h |]; [cbn; unfold at_name; destruct (same_path (gid h) g) |]; reflexivity).
  assert (La : layer_of a g = layer_of y g).
  { unfold a, layer_of. rewrite find_group_answered. destruct (find_group y g) as [h |] eqn:E; [| reflexivity]. cbn. unfold at_name.
    destruct (same_path (gid h) g); reflexivity. }
  rewrite Ua, La, join_into_said, J. cbv zeta.
  change (find_group (with_said y1 s0) (up_of y g)) with (find_group y1 (up_of y g)).
  change (made_of (with_said a s0) g) with (made_of a g). change (kind_of (with_said a s0) g) with (kind_of a g).
  change (ends_of (with_said a s0) g) with (ends_of a g).
  destruct (find_group y1 (up_of y g)) as [h |]; unfold resume; cbn; destruct (List.find _ _) as [[[a0 k0] t0] |]; reflexivity.
Qed.

Local Abbreviation gctx_rounds := (gctx_rounds improve final whole cells_of shape_of rule declare).
Local Abbreviation plan_facts := (DiamondGroups.plan_facts improve final whole cells_of shape_of rule declare).
Local Abbreviation keep_outside := (DiamondGroups.keep_outside improve final whole cells_of shape_of rule declare laws).

(* A step that changes neither a round nor any group on its way out, nor
   that way: the round is found as it was, its keep joins as it did, and
   the attempt around it is the same. *)
Lemma round_after_step m P c hc hu :
  tree m -> find_group m c = Some hc -> c <> [] -> find_group m (up hc) = Some hu ->
  (forall y, y = c \/ In y (chain m (up hc)) -> find_group P y = find_group m y) ->
  (forall y, y = c \/ In y (chain m (up hc)) -> chain P y = chain m y) ->
  find_group P c = Some hc /\
  (exists hb, find_group P (up hc) = Some hb /\
     forall j j' v pp f w, find (layer hc) f = Some w ->
       (joins_well (answered P j' c (Ok v) pp) (up hc) hb f w <-> joins_well (answered m j c (Ok v) pp) (up hc) hu f w)) /\
  attempt_of P (up hc) = attempt_of m (up hc) /\ (forall a0, within P c a0 = within m c a0).
Proof.
  intros T Hc Nc Hu Sm Ch.
  set (u0 := up hc) in *.
  assert (Hu0 : In u0 (chain m u0)) by (destruct (chain_hd m u0) as [r E]; rewrite E; left; reflexivity).
  assert (Fy : forall y, In y (chain m u0) -> find_group P y = find_group m y) by (intros y Hy; apply Sm; right; exact Hy).
  split; [rewrite Sm; [exact Hc | left; reflexivity] | split; [| split]].
  - exists hu. split; [rewrite Sm; [exact Hu | right; exact Hu0] |].
    intros j j' v pp f w _. rewrite !joins_well_answered. apply (joins_same_chain m P u0 hu f w (Ch u0 (or_intror Hu0)) Fy).
  - apply attempt_of_same; [apply Ch; right; exact Hu0 |]. intros y Hy. unfold kind_of. rewrite (Fy y Hy). reflexivity.
  - intro a0. unfold within. rewrite (Ch c (or_introl eq_refl)). reflexivity.
Qed.

(* A round not inside a group, after the group's step: found as it was,
   its chain out as it was, and its keep joining as it did. *)
Lemma planned_round m g h p c hc hu :
  let P := do_plan m g p in
  reached m -> reached P -> find_group m g = Some h -> g <> [] -> plan_of m g h = Some p ->
  find_group m c = Some hc -> c <> [] -> find_group m (up hc) = Some hu ->
  within m c g = false ->
  (forall v, p = pKeep v -> (c <> up h /\ ~ In (up h) (chain m (up hc))) \/ (within m g c = false /\ within m c (home m g) = false)) ->
  find_group P c = Some hc /\
  (exists hb, find_group P (up hc) = Some hb /\
     forall j j' v pp f w, find (layer hc) f = Some w ->
       (joins_well (answered P j' c (Ok v) pp) (up hc) hb f w <-> joins_well (answered m j c (Ok v) pp) (up hc) hu f w)) /\
  attempt_of P (up hc) = attempt_of m (up hc) /\
  (forall a, within P c a = within m c a).
Proof.
  intros P R R2 Hg Ng Pl Hc Nc Hu Ocg Hk.
  destruct (gctx m R) as (W & Ps & X & L & Tr & I & Rt & Sh). destruct (gctx_rounds m R) as (Sb & _ & Lw).
  pose proof (reached_owned_in_try improve final whole cells_of shape_of rule declare m R) as Ot.
  destruct (gctx P R2) as (W2 & _). pose proof W as (T & Nm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A & _).
  pose proof W2 as (T2 & Nm2 & _).
  assert (Fg : found m g) by (unfold found; rewrite Hg; discriminate).
  assert (Fc : found m c) by (unfold found; rewrite Hc; discriminate).
  set (u0 := up hc) in *.
  assert (Eu : up_of m c = u0) by (unfold up_of; rewrite Hc; reflexivity).
  assert (Fu : found m u0) by (unfold found; rewrite Hu; discriminate).
  assert (Wcu : within m c u0 = true) by (rewrite (within_step m c u0 T Fc Nc), Eu, within_refl, orb_true_r; reflexivity).
  (* what is apart from [g] and holds the round *)
  assert (Out : forall y a, found m y -> within m c y = true -> within m a g = true -> within m y a = false).
  { intros y a Fy Wy Wa. destruct (within m y a) eqn:E; [| reflexivity].
    rewrite (within_trans m c y g T Fc Wy (within_trans m y a g T Fy E Wa)) in Ocg. discriminate. }
  assert (OnU : forall a, within m a g = true -> forall y, In y (chain m u0) -> found m y /\ within m y a = false).
  { intros a Wa y Hy. assert (Fy : found m y) by (apply (chain_found m u0 y T Fu Hy)). split; [exact Fy |].
    apply (Out y a Fy); [| exact Wa]. apply (within_trans m c u0 y T Fc Wcu). apply within_iff. exact Hy. }
  assert (Fu0 : forall a, within m a g = true -> within m u0 a = false) by (intros a Wa; apply (Out u0 a Fu Wcu Wa)).
  assert (Fc0 : forall a, within m a g = true -> within m c a = false) by (intros a Wa; apply (Out c a Fc (within_refl m c) Wa)).
  pose proof (plan_facts m g h p T Fg Pl) as Pf.
  (* a step that changes nothing found on the round's way out *)
  assert (Gen : forall a, within m a g = true ->
            (forall y, found m y -> within m y a = false -> find_group P y = find_group m y) ->
            (forall y, found m y -> within m y a = false -> chain P y = chain m y) ->
            find_group P c = Some hc /\
            (exists hb, find_group P u0 = Some hb /\
               forall j j' v pp f w, find (layer hc) f = Some w ->
                 (joins_well (answered P j' c (Ok v) pp) u0 hb f w <-> joins_well (answered m j c (Ok v) pp) u0 hu f w)) /\
            attempt_of P u0 = attempt_of m u0 /\ (forall a0, within P c a0 = within m c a0)).
  { intros a Wa Sm Ch.
    assert (Off : forall y, y = c \/ In y (chain m u0) -> found m y /\ within m y a = false).
    { intros y [-> | Hy]; [split; [exact Fc | apply Fc0, Wa] | exact (OnU a Wa y Hy)]. }
    apply (round_after_step m P c hc hu T Hc Nc Hu);
      intros y Hy; destruct (Off y Hy) as [Fy Oy]; [apply Sm | apply Ch]; assumption. }
  unfold P in *. destruct p as [i t b kk | j0 t | sa c' w r | v | q key y st | cf]; cbn [do_plan] in *.
  - (* a trial opened inside [g] *)
    destruct Pf as (Hi & _ & Gt & _).
    assert (Ft : found m (group_of t)) by (apply (tasks_in m t W); eapply nth_error_In; eassumption).
    assert (Wt : within m (group_of t) g = true) by (rewrite <- Gt; apply attempt_of_within).
    assert (Nt : group_of t <> []) by (apply X; eapply nth_error_In; eassumption).
    destruct (open_outside m i t b kk T T2 Nm2 Ft Nt) as (Sm & Ch & _).
    apply (Gen (group_of t) Wt Sm). intros y Fy Oy. apply Ch; [exact Fy | right; exact Oy].
  - (* an item chosen: the groups as they were *)
    apply (Gen g (within_refl m g)); intros y0 _ _; [reflexivity |].
    apply (proj2 (same_groups_reads m (with_items (with_tasks m (t :: tasks m)) (without j0 (items m))) eq_refl)).
  - (* a group inside [g] ended *)
    destruct Pf as [Cg Fc'].
    set (E := ended m c' w r).
    destruct (said_ended m sa c' w r A) as (_ & Eg & _). fold E in Eg.
    assert (EP : ended (with_said m sa) c' w r = with_said E (said (ended (with_said m sa) c' w r))) by (apply ended_said_eq; exact A).
    assert (EE : E = with_said (ended (with_said m sa) c' w r) (said E)) by (rewrite EP, with_said_back; reflexivity).
    assert (NE : names_once E) by (unfold names_once; rewrite <- Eg; exact Nm2).
    assert (TE : tree E) by (rewrite EE; apply said_tree; exact T2).
    assert (Nc' : c' <> []) by (apply (within_root_found m g c' T Fg Ng Cg)).
    assert (Occ : within m c c' = false) by (apply Fc0, Cg).
    destruct (dropped_round m c' w r c hc hu 0 0 0 [] W NE TE Hc Hu Nc Occ) as (Hcd & Hud & Ad & Wd & _). fold E in Hcd, Hud, Ad, Wd. fold u0 in Hud, Ad.
    destruct (same_groups_reads E (ended (with_said m sa) c' w r) Eg) as [FE ChE].
    split; [rewrite FE; exact Hcd | split; [| split]].
    + exists hu. split; [rewrite FE; exact Hud |]. intros j j' v pp f w0 Hf.
      destruct (dropped_round m c' w r c hc hu j j' v pp W NE TE Hc Hu Nc Occ) as (_ & _ & _ & _ & Jd). fold E u0 in Jd.
      pose proof (Jd f w0) as J. rewrite !joins_well_answered in J |- *.
      rewrite (joins_same_groups E (ended (with_said m sa) c' w r) u0 hu f w0 Eg). exact J.
    + rewrite <- Ad. apply attempt_of_same; [apply ChE |]. intros x0 _. unfold kind_of. rewrite FE. reflexivity.
    + intro a0. rewrite <- Wd. unfold within. rewrite ChE. reflexivity.
  - (* [g] kept: into a group off the round's way, or its facts are none of the round's *)
    pose proof Hg as Hg'. apply find_group_some in Hg' as [Ing Gg].
    assert (Fug : found m (up h)) by (destruct T as (_ & _ & Tu & _); apply (Tu h Ing); rewrite Gg; exact Ng).
    destruct (find_group m (up h)) as [hg' |] eqn:Hug; [| contradiction].
    pose proof (wf_keepable m W) as Kp.
    destruct (keep_outside m g v h hg' Kp Pf T2 Hg Ng Hug) as (Sm & Ch & Kd).
    destruct (Hk v eq_refl) as [[Ncu Nuh] | [Ogc OcH]].
    + apply (round_after_step m (keep m g v) c hc hu T Hc Nc Hu); intros y Hy.
      * assert (Oy : found m y /\ within m y g = false) by (destruct Hy as [-> | Hy]; [split; [exact Fc | apply Fc0, within_refl] | exact (OnU g (within_refl m g) y Hy)]).
        apply Sm; [apply Oy | apply Oy |]. intro E. subst y. destruct Hy as [E | Hy]; [exact (Ncu (eq_sym E)) | exact (Nuh Hy)].
      * assert (Oy : found m y /\ within m y g = false) by (destruct Hy as [-> | Hy]; [split; [exact Fc | apply Fc0, within_refl] | exact (OnU g (within_refl m g) y Hy)]).
        apply Ch; apply Oy.
    + destruct (keep_fields m g v h hg' Kp Pf Hg Ng Hug) as (_ & _ & _ & _ & _ & L1 & FL1 & K1f).
      assert (Ncu : c <> up h).
      { intro E. assert (W' : within m g c = true) by (rewrite (within_step m g c T Fg Ng); unfold up_of; rewrite Hg, <- E, within_refl, orb_true_r; reflexivity).
        rewrite W' in Ogc. discriminate. }
      assert (Ou0g : within m u0 g = false) by (apply Fu0, within_refl).
      assert (Ocg' : within m c g = false) by exact Ocg.
      split; [rewrite Sm; [exact Hc | exact Fc | exact Ocg' | exact Ncu] | split; [| split]].
      * assert (Nu0g : u0 <> g) by (intro E; rewrite E, within_refl in Ou0g; discriminate).
        destruct (find_group (keep m g v) u0) as [hb |] eqn:Hb.
        2: { exfalso. rewrite K1f, (same_path_ne u0 g Nu0g) in Hb. destruct (same_path u0 (up h)); [discriminate |]. rewrite Hu in Hb. discriminate. }
        exists hb. split; [reflexivity |]. intros j j' v0 pp f w0 Hf.
        apply (joins_after_keep m g v h hg' c j j' (Ok v0) pp f w0 u0 hu hb Kp Pf Hg Ng Hug T2 Fu Ou0g Hu Hb).
        destruct (find (layer h) f) as [a |] eqn:Ea; [exfalso | reflexivity].
        pose proof Hc as Hc'. apply find_group_some in Hc' as [Inc Gc].
        rewrite (round_apart_layers m g h hc f W Tr Lw Ot L Rt Hg Pf Ng Inc ltac:(rewrite Gc; exact Nc) ltac:(rewrite Gc; exact OcH)
                   ltac:(rewrite Ea; discriminate)) in Hf. discriminate.
      * apply attempt_of_same; [apply Ch; [exact Fu | apply Fu0, within_refl] |]. intros y0 Hy.
        destruct (OnU g (within_refl m g) y0 Hy) as [Fy Oy]. apply Kd; assumption.
      * intro a0. unfold within. rewrite (Ch c Fc Ocg'). reflexivity.
  - (* the round [g] started again *)
    destruct (again_outside m g q key y st T T2 Ng) as (Sm & Ch).
    apply (Gen g (within_refl m g) Sm Ch).
  - (* a fact frozen in [g]: its frozen facts and the tasks inside it *)
    apply (Gen g (within_refl m g)); intros y0 Fy Oy.
    + apply (freeze_other improve whole). intro E. subst y0. rewrite within_refl in Oy. discriminate.
    + apply (freeze_chain improve), Nm.
Qed.

(* ------------------------------------------------------------ a task moved out of a round *)

Local Abbreviation tell_effect := (DiamondTasks.tell_effect improve cells_of).
Local Abbreviation held_grows_dominated := (DiamondTasks.held_grows_dominated improve laws).

(* An effect whose tasks, items and groups made in [g] are moved to [n]. *)
Definition rehome_effect g n (e : effect) : effect :=
  match e with
  | eRep ts => eRep (map (rehome_task g n) ts)
  | eHole k ts => eHole k (map (rehome_task g n) ts)
  | eTell c v ts => eTell c v (map (rehome_task g n) ts)
  | eMain g0 r p => eMain g0 r p
  | eOpen b k kd => eOpen b k kd
  | eFail w => eFail w
  | eLeave b r => eLeave b r
  | eItem it ts => eItem (rehome_item g n it) (map (rehome_task g n) ts)
  | eRound st rg w => eRound st (reup g n rg) (rehome_waiter g n w)
  end.

(* What a task reads where it stands, grown where it stands after: every
   layer it sees is below one seen there, and the frame around is the
   same. *)
Definition views_grow (m m' : machine) (g g' : list nat) :=
  reads_join improve m /\ reads_join improve m' /\ dominates improve m m' g g' /\
  (forall f, made_here m' g' f = made_here m g f) /\
  (forall f, made_around m g f = true -> made_around m' g' f = true) /\
  is_block m' (frame_of m' g') = is_block m (frame_of m g) /\
  (forall b, gone m b = true -> gone m' b = true).

Lemma seen_moved m m' t g' f w :
  views_grow m m' (group_of t) g' -> seen improve m t f = Some w ->
  exists w', seen improve m' (moved t g') f = Some w' /\ below f w w'.
Proof.
  intros (J & J' & Dm & _ & _ & _ & Gv) H. unfold seen in *. cbn [group_of moved]. change (block_of (moved t g')) with (block_of t).
  destruct (fact_of_code f) as [b n | n].
  - destruct (Nat.eqb b (block_of t) || gone m b) eqn:E; [| discriminate].
    assert (E' : Nat.eqb b (block_of t) || gone m' b = true).
    { apply orb_true_iff in E as [E | E]; apply orb_true_iff; [left | right; apply Gv]; assumption. }
    rewrite E'. apply (held_grows_dominated m m' (group_of t) g' f w J J' Dm H).
  - apply (held_grows_dominated m m' (group_of t) g' f w J J' Dm H).
Qed.

Lemma into_own g n : into g n g = n.
Proof. unfold into. rewrite same_path_refl. reflexivity. Qed.

Ltac moved_tasks := cbn [rehome_effect map]; unfold rehome_task, rehome_item, rehome_waiter, reup, into; cbn; rewrite ?same_path_refl; reflexivity.

Lemma tell_effect_moved m m' t g' f v k e :
  views_grow m m' (group_of t) g' -> tell_effect m t f v k = Some e ->
  tell_effect m' (moved t g') f v k = Some (rehome_effect (group_of t) g' e).
Proof.
  intros G H. pose proof G as (J & J' & Dm & Mh & Ma & Ib & _). unfold tell_effect in *. cbn [group_of moved] in *.
  destruct (negb (holds_no_hole cells_of f v)); [injection H as <-; reflexivity |].
  rewrite Ib, Mh. change (block_of (moved t g')) with (block_of t).
  destruct (made_here m (group_of t) (fact_code f)) eqn:E; [injection H as <-; moved_tasks |].
  destruct (negb _ || _); [injection H as <-; reflexivity |].
  destruct (made_around m (group_of t) (fact_code f)) eqn:Ea; [| discriminate].
  rewrite (Ma _ Ea).
  destruct (held m (group_of t) (fact_code f)) as [w |] eqn:Hw; [| discriminate].
  destruct (held_grows_dominated m m' (group_of t) g' (fact_code f) w J J' Dm Hw) as [w' [Hw' U]]. rewrite Hw'.
  destruct (improve (fact_code f) w v) as [u |] eqn:Eu.
  - destruct (Nat.eqb u w) eqn:Euw; [| discriminate]. apply Nat.eqb_eq in Euw. subst u. injection H as <-.
    assert (Uv : below (fact_code f) v w) by (unfold Design.up; rewrite (proj1 (proj2 laws)); assumption).
    assert (Uv' : below (fact_code f) v w') by (apply (up_trans improve laws) with w; assumption).
    unfold Design.up in Uv'. rewrite (proj1 (proj2 laws)) in Uv'. rewrite Uv', Nat.eqb_refl. moved_tasks.
  - injection H as <-. rewrite (join_none_up improve laws _ w v w' Eu U). reflexivity.
Qed.

Lemma ruled_effect_moved t g' q us k :
  ruled_effect rule declare (moved t g') q us k = rehome_effect (group_of t) g' (ruled_effect rule declare t q us k).
Proof.
  unfold ruled_effect. cbn [scope_of open_of moved forces_of place_of stage_of stack group_of].
  destruct (view_of (scope_of t) us) as [v |]; [| moved_tasks].
  destruct (find (open_of t) (key_of q v)) as [[a |] |]; [moved_tasks | moved_tasks |].
  destruct (assumed (declare q)); [| moved_tasks]. cbn [rehome_effect]. f_equal.
  - unfold reup, into. cbn [gid up kind layer made main ends]. rewrite same_path_refl. reflexivity.
  - unfold rehome_waiter, rehome_task, into. cbn [group_of moved]. rewrite same_path_refl. reflexivity.
Qed.

(* A task moved to a group where everything it reads only grew decides as
   it did, its effect moved with it. A block left is not among what it
   decides, and a task that answers a group's body stays where it is. *)
Lemma decide_moved m m' i i' t g' e :
  views_grow m m' (group_of t) g' ->
  (forall b r, e <> eLeave b r) -> (forall g0 r p, e = eMain g0 r p -> g' = group_of t) ->
  decide m i t = Some e -> decide m' i' (moved t g') = Some (rehome_effect (group_of t) g' e).
Proof.
  intros G Nb Nm H. pose proof G as (_ & _ & _ & _ & _ & Ib & _). unfold DiamondTasks.decide in *. cbn [prog_of stack group_of moved] in *.
  destruct (prog_of t) as [r | q k | f v k | q us a k | p body k | body k].
  - destruct (stack t) as [| [k0 q0 sc fo op pl st | g0 | q0 a0 | b] rest] eqn:Es.
    + injection H as <-. reflexivity.
    + injection H as <-. destruct q0; moved_tasks.
    + destruct (same_path (group_of t) g0) eqn:E; [| discriminate]. injection H as <-.
      rewrite (Nm g0 r (place_of t) eq_refl), E. reflexivity.
    + injection H as <-. destruct (agrees declare q0 a0 r); reflexivity.
    + destruct rest; [| injection H as <-; reflexivity].
      destruct (_ && _); [injection H as <-; exfalso; exact (Nb b r eq_refl) | discriminate].
  - destruct q as [f v | f | q us | | l | l | l | c | kd].
    + destruct (seen improve m t (fact_code f)) as [w |] eqn:E; [| discriminate].
      destruct (seen_moved m m' t g' _ w G E) as [w' [E' U]]. rewrite E'.
      destruct (at_least improve (fact_code f) v w) eqn:A; [| discriminate].
      apply at_least_reads_up in A. assert (A' : at_least improve (fact_code f) v w' = true) by (apply at_least_reads_up; apply (up_trans improve laws) with w; assumption).
      rewrite A'. injection H as <-. moved_tasks.
    + destruct (seen improve m t (fact_code f)) as [w |] eqn:E; [| discriminate].
      destruct (seen_moved m m' t g' _ w G E) as [w' [E' U]]. rewrite E'.
      destruct (final (fact_code f) w) eqn:Fw; [| discriminate].
      rewrite (kept (fact_code f) w w' w' Fw U), Fw. injection H as <-. moved_tasks.
    + injection H as <-. destruct (Nat.ltb 0 (stage (declare q)) && negb _); [moved_tasks |]. f_equal. apply ruled_effect_moved.
    + injection H as <-. moved_tasks.
    + injection H as <-. moved_tasks.
    + injection H as <-. moved_tasks.
    + injection H as <-. moved_tasks.
    + injection H as <-. moved_tasks.
    + destruct kd; injection H as <-; moved_tasks.
  - apply (tell_effect_moved m m' t g' f v k e G H).
  - injection H as <-. destruct (Nat.eqb (stage (declare q)) 0); [moved_tasks |].
    cbn [rehome_effect map]. unfold rehome_item, rehome_task, into. cbn. rewrite !same_path_refl. reflexivity.
  - injection H as <-. replace (entered_put (moved t g') p) with (entered_put t p) by reflexivity.
    destruct (entered_put t p) as [[sc' fo'] |]; moved_tasks.
  - rewrite Ib. cbn [stage_of moved open_of place_of]. change (block_of (moved t g')) with (block_of t).
    destruct (Nat.ltb 0 (stage_of t)); [discriminate |]. injection H as <-. reflexivity.
Qed.

(* A round kept: the chain of every other group loses the round, and the
   kinds and finds on it are as they were. *)
Lemma chain_kept m j c r p v h hu q key x s y :
  keepable m -> find_group m c = Some h -> kind h = Round q key x s -> c <> [] -> find_group m (up h) = Some hu ->
  (forall f w, find (layer h) f = Some w -> joins_well (answered m j c r p) (up h) hu f w) ->
  tree (do_edit m j (Kept c r p v)) -> found m y -> y <> c ->
  chain (do_edit m j (Kept c r p v)) y = filter (fun z => negb (same_path z c)) (chain m y).
Proof.
  intros Kp Hc Kh Nc Hu AW TK. pose proof Kp as (T & _). set (K := do_edit m j (Kept c r p v)).
  destruct (kept_fields m j c r p v h hu q key x s Kp Hc Kh Nc Hu AW) as (_ & _ & _ & _ & _ & L & _ & Kf). fold K in Kf.
  destruct (kept_outside m j c r p v h hu q key x s Kp Hc Kh Nc Hu AW TK) as (_ & Ch & _). fold K in Ch.
  assert (Fc : found m c) by (unfold found; rewrite Hc; discriminate).
  assert (Eu : up_of m c = up h) by (unfold up_of; rewrite Hc; reflexivity).
  assert (Fu : found m (up h)) by (unfold found; rewrite Hu; discriminate).
  assert (Ouc : within m (up h) c = false) by (rewrite <- Eu; apply up_not_within; assumption).
  assert (Nuc : up h <> c) by (intro E; rewrite E, within_refl in Ouc; discriminate).
  assert (OffU : forall z, In z (chain m (up h)) -> z <> c).
  { intros z Hz E. subst z. pose proof (proj2 (within_iff m (up h) c) Hz) as W. rewrite W in Ouc. discriminate. }
  assert (FU : filter (fun z => negb (same_path z c)) (chain m (up h)) = chain m (up h))
    by (apply filter_none_true; intros z Hz; rewrite (same_path_ne z c (OffU z Hz)); reflexivity).
  apply (tree_ind m (fun y => y <> c -> chain K y = filter (fun z => negb (same_path z c)) (chain m y)) T).
  - intros _. assert (FK0 : found K []) by (pose proof TK as (Rk & _); exact Rk).
    rewrite (chain_root K TK), (chain_root m T). cbn [filter]. rewrite (same_path_ne [] c (fun E => Nc (eq_sym E))). reflexivity.
  - intros y0 Fy Ny IH Nyc.
    assert (FKy : found K y0).
    { unfold found. rewrite Kf, (same_path_ne y0 c Nyc). destruct (same_path y0 (up h)); [discriminate |].
      destruct (find_group m y0) eqn:E; [discriminate | contradiction]. }
    rewrite (chain_cons K y0 TK FKy Ny), (chain_cons m y0 T Fy Ny). cbn [filter]. rewrite (same_path_ne y0 c Nyc). cbn [negb]. f_equal.
    assert (UK : up_of K y0 = into c (up h) (up_of m y0)).
    { unfold up_of at 1. rewrite Kf, (same_path_ne y0 c Nyc). destruct (same_path y0 (up h)) eqn:E2.
      - apply same_path_true in E2. subst y0. cbn. unfold up_of. rewrite Hu. unfold into.
        rewrite (same_path_ne (up hu) c); [reflexivity |]. intro E. 
        pose proof (up_not_within m (up h) T Fu) as Nw.
        destruct (list_eq_dec Nat.eq_dec (up h) []) as [E0 | N0]; [pose proof T as (_ & Ru & _); unfold up_of in Ru; rewrite <- E0, Hu in Ru; rewrite Ru, E0 in E; exact (Nc (eq_sym E)) |].
        specialize (Nw N0). unfold up_of in Nw. rewrite Hu, E in Nw. rewrite (within_step m c (up h) T Fc Nc), Eu, within_refl, orb_true_r in Nw. discriminate.
      - unfold up_of. destruct (find_group m y0) eqn:E; [reflexivity | contradiction]. }
    rewrite UK. unfold into. destruct (same_path (up_of m y0) c) eqn:E.
    + apply same_path_true in E. rewrite E, (chain_cons m c T Fc Nc), Eu. cbn [filter]. rewrite same_path_refl. cbn [negb].
      rewrite FU, (Ch (up h) Fu Ouc). reflexivity.
    + apply IH. intro E'. rewrite E', same_path_refl in E. discriminate.
Qed.

(* ------------------------------------------------------------ a task inside a round kept *)

Lemma find_first_app {A} (p : A -> bool) l1 l2 :
  List.find p (l1 ++ l2) = match List.find p l1 with Some x => Some x | None => List.find p l2 end.
Proof. induction l1 as [| a l1 IH]; cbn; [reflexivity |]. destruct (p a); [reflexivity | exact IH]. Qed.

(* A group inside a round climbs through groups inside it, the round,
   and the round's way out; kept, the round is gone from its way. *)
Lemma chain_kept_inside m j c r p v h hu q key x s y l :
  keepable m -> find_group m c = Some h -> kind h = Round q key x s -> c <> [] -> find_group m (up h) = Some hu ->
  (forall f w, find (layer h) f = Some w -> joins_well (answered m j c r p) (up h) hu f w) ->
  tree (do_edit m j (Kept c r p v)) -> found m y -> chain m y = l ++ chain m c -> ~ In c l ->
  chain (do_edit m j (Kept c r p v)) (into c (up h) y) = l ++ chain m (up h).
Proof.
  intros Kp Hc Kh Nc Hu AW TK Fy El Nl. pose proof Kp as (T & _).
  assert (Fc : found m c) by (unfold found; rewrite Hc; discriminate).
  assert (Eu : up_of m c = up h) by (unfold up_of; rewrite Hc; reflexivity).
  assert (Fu : found m (up h)) by (unfold found; rewrite Hu; discriminate).
  assert (Ouc : within m (up h) c = false) by (rewrite <- Eu; apply up_not_within; assumption).
  assert (Cc : chain m c = c :: chain m (up h)) by (rewrite (chain_cons m c T Fc Nc), Eu; reflexivity).
  destruct (kept_outside m j c r p v h hu q key x s Kp Hc Kh Nc Hu AW TK) as (_ & Ch & _).
  unfold into. destruct (same_path y c) eqn:E.
  - apply same_path_true in E. subst y. rewrite Cc in El. change (c :: chain m (up h)) with ([] ++ c :: chain m (up h)) in El at 1.
    apply app_inv_tail in El. subst l. apply (Ch (up h) Fu Ouc).
  - assert (Nyc : y <> c) by (intro E'; rewrite E', same_path_refl in E; discriminate).
    rewrite (chain_kept m j c r p v h hu q key x s y Kp Hc Kh Nc Hu AW TK Fy Nyc), El, Cc, filter_app. cbn [filter].
    rewrite same_path_refl. cbn [negb]. f_equal; apply filter_none_true; intros z Hz.
    + rewrite (same_path_ne z c); [reflexivity | intro E'; subst z; exact (Nl Hz)].
    + rewrite (same_path_ne z c); [reflexivity |]. intro E'. subst z. apply (proj2 (within_iff m (up h) c)) in Hz. congruence.
Qed.

(* What a tell is judged against only grew where every layer of the first
   stretch is below a layer of the second. *)
Lemma judged_dominated m m' g g' f w :
  consistent improve m -> consistent improve m' ->
  (forall x v, In x (upto_round m (chain m g)) -> find (layer_of m x) f = Some v ->
               exists x' v', In x' (upto_round m' (chain m' g')) /\ find (layer_of m' x') f = Some v' /\ below f v v') ->
  judged improve m g f = Some w -> exists w', judged improve m' g' f = Some w' /\ below f w w'.
Proof.
  intros C C' G H. pose proof (judged_join improve m g f C) as J. rewrite H in J.
  destruct (on_groups m (upto_round m (chain m g)) f) as [| v0 l0] eqn:El; [cbn in J; discriminate |].
  assert (Hv0 : In v0 (on_groups m (upto_round m (chain m g)) f)) by (rewrite El; left; reflexivity).
  apply in_on_groups in Hv0 as [x0 [Hx0 F0]]. destruct (G x0 v0 Hx0 F0) as (x0' & v0' & Hx0' & F0' & _).
  destruct (judged_above m' g' f x0' v0' C' Hx0' F0') as (w' & Ew' & _). exists w'. split; [exact Ew' |].
  rewrite <- El in J. apply (join_all_least improve laws f _ w w' J). intros v1 Hv. apply in_on_groups in Hv as [x1 [Hx F]].
  destruct (G x1 v1 Hx F) as (x' & v' & Hx' & F' & U). destruct (judged_above m' g' f x' v' C' Hx' F') as (w2 & Ew2 & U2).
  rewrite Ew' in Ew2. injection Ew2 as <-. apply (up_trans improve laws f v1 v' w' U U2).
Qed.

(* A round kept whole: every other group keeps its kind. *)
Lemma kind_kept m j c r p v h hu q key x s z :
  keepable m -> find_group m c = Some h -> kind h = Round q key x s -> c <> [] -> find_group m (up h) = Some hu ->
  (forall f w, find (layer h) f = Some w -> joins_well (answered m j c r p) (up h) hu f w) ->
  z <> c -> kind_of (do_edit m j (Kept c r p v)) z = kind_of m z.
Proof.
  intros Kp Hc Kh Nc Hu AW Nz. pose proof (kept_fields m j c r p v h hu q key x s Kp Hc Kh Nc Hu AW) as KA. cbv zeta in KA.
  destruct KA as (_ & _ & _ & _ & _ & L & _ & Kf). unfold kind_of. rewrite Kf, (same_path_ne z c Nz).
  destruct (same_path z (up h)) eqn:E; [apply same_path_true in E; subst z; rewrite Hu; reflexivity |].
  destruct (find_group m z); reflexivity.
Qed.

(* A round kept whole: each layer holds at least what it held, the
   round's in the group around. *)
Lemma layer_kept m j c r p v h hu q key x s z f w :
  keepable m -> find_group m c = Some h -> kind h = Round q key x s -> c <> [] -> find_group m (up h) = Some hu ->
  (forall f w, find (layer h) f = Some w -> joins_well (answered m j c r p) (up h) hu f w) ->
  find (layer_of m z) f = Some w ->
  exists w', find (layer_of (do_edit m j (Kept c r p v)) (into c (up h) z)) f = Some w' /\ below f w w'.
Proof.
  intros Kp Hc Kh Nc Hu AW Ew. pose proof Kp as (T & _).
  pose proof (kept_fields m j c r p v h hu q key x s Kp Hc Kh Nc Hu AW) as KA. cbv zeta in KA.
  destruct KA as (_ & _ & _ & _ & _ & L & FL & Kf).
  assert (Fc : found m c) by (unfold found; rewrite Hc; discriminate).
  assert (Ouc : within m (up h) c = false).
  { assert (Eu : up_of m c = up h) by (unfold up_of; rewrite Hc; reflexivity). rewrite <- Eu. apply up_not_within; assumption. }
  assert (Nuc : up h <> c) by (intro E; rewrite E, within_refl in Ouc; discriminate).
  assert (GU : find_group (do_edit m j (Kept c r p v)) (up h) = Some (Group (gid hu) (up hu) (kind hu) L (made h ++ made hu) (main hu) (ends hu) (frozen hu)))
    by (rewrite Kf, (same_path_ne (up h) c Nuc), same_path_refl; reflexivity).
  destruct (list_eq_dec Nat.eq_dec z c) as [-> | Nzc].
  - unfold into. rewrite same_path_refl. unfold layer_of in Ew |- *. rewrite Hc in Ew. rewrite GU. cbn. rewrite FL, Ew.
    unfold DiamondGroups.merged. pose proof (proj2 (AW f w Ew)) as Jw.
    destruct (find (layer hu) f) as [o |]; [| exists w; split; [reflexivity | apply (up_refl improve laws)]].
    destruct (improve f o w) as [z0 |] eqn:Ez; [| contradiction]. exists z0. split; [reflexivity | apply (proj2 (join_upper improve laws f o w z0 Ez))].
  - unfold into. rewrite (same_path_ne z c Nzc). destruct (list_eq_dec Nat.eq_dec z (up h)) as [-> | Nzu].
    + unfold layer_of in Ew |- *. rewrite Hu in Ew. rewrite GU. cbn. rewrite FL, Ew. unfold DiamondGroups.merged.
      destruct (find (layer h) f) as [w' |] eqn:Ew'; [| exists w; split; [reflexivity | apply (up_refl improve laws)]].
      pose proof (proj2 (AW f w' Ew')) as Jw. rewrite Ew in Jw.
      destruct (improve f w w') as [z0 |] eqn:Ez; [| contradiction]. exists z0. split; [reflexivity | apply (proj1 (join_upper improve laws f w w' z0 Ez))].
    + exists w. split; [| apply (up_refl improve laws)]. unfold layer_of in Ew |- *.
      rewrite Kf, (same_path_ne z c Nzc), (same_path_ne z (up h) Nzu). destruct (find_group m z); [exact Ew | discriminate].
Qed.

(* The way out of a group inside a round: groups inside it, the round,
   and the round's way out, each once. *)
Lemma chain_inside m c h y :
  tree m -> find_group m c = Some h -> c <> [] -> found m y -> within m y c = true ->
  exists l, chain m y = l ++ chain m c /\ chain m c = c :: chain m (up h) /\ ~ In c l /\ (forall z, In z l -> ~ In z (chain m (up h))).
Proof.
  intros T Hc Nc Fy Wy.
  assert (Fc : found m c) by (unfold found; rewrite Hc; discriminate).
  assert (Cc : chain m c = c :: chain m (up h)) by (rewrite (chain_cons m c T Fc Nc); unfold up_of; rewrite Hc; reflexivity).
  destruct (chain_suffix m y c T Fy (proj1 (within_iff m y c) Wy)) as [l El]. exists l.
  pose proof (Preserved.chain_nodup m y T) as Dy. rewrite El, Cc in Dy.
  split; [exact El | split; [exact Cc |]]. split.
  - intro H. apply (nodup_app_apart l (c :: chain m (up h)) c Dy H). left. reflexivity.
  - intros z Hz Hz'. apply (nodup_app_apart l (c :: chain m (up h)) z Dy Hz). right. exact Hz'.
Qed.

(* Kept whole, a round only grows what a task inside it reads, where the
   task stands after: the group around, for a task of the round itself. *)
Lemma views_grow_kept m j c r p v h hu q key x s y :
  keepable m -> kind_of m [] = Root -> reads_join improve m -> reads_join improve (do_edit m j (Kept c r p v)) ->
  tree (do_edit m j (Kept c r p v)) ->
  find_group m c = Some h -> kind h = Round q key x s -> c <> [] -> find_group m (up h) = Some hu ->
  (forall f w, find (layer h) f = Some w -> joins_well (answered m j c r p) (up h) hu f w) ->
  found m y -> within m y c = true ->
  views_grow m (do_edit m j (Kept c r p v)) y (into c (up h) y).
Proof.
  intros Kp Rt J J1 TK Hc Kh Nc Hu AW Fy Wy. pose proof Kp as (T & Nm & _).
  pose proof (kept_fields m j c r p v h hu q key x s Kp Hc Kh Nc Hu AW) as KA. cbv zeta in KA.
  destruct KA as (_ & _ & _ & _ & Kv & L & _ & Kf).
  destruct (kept_outside m j c r p v h hu q key x s Kp Hc Kh Nc Hu AW TK) as (_ & Ch & _).
  set (K := do_edit m j (Kept c r p v)) in *.
  assert (ChK : forall z, found m z -> z <> c -> chain K z = filter (fun w => negb (same_path w c)) (chain m z))
    by (intros z Fz Nz; apply (chain_kept m j c r p v h hu q key x s z Kp Hc Kh Nc Hu AW TK Fz Nz)).
  assert (Fc : found m c) by (unfold found; rewrite Hc; discriminate).
  assert (Eu : up_of m c = up h) by (unfold up_of; rewrite Hc; reflexivity).
  assert (Fu : found m (up h)) by (unfold found; rewrite Hu; discriminate).
  assert (Ouc : within m (up h) c = false) by (rewrite <- Eu; apply up_not_within; assumption).
  assert (Nuc : up h <> c) by (intro E; rewrite E, within_refl in Ouc; discriminate).
  assert (Cc : chain m c = c :: chain m (up h)) by (rewrite (chain_cons m c T Fc Nc), Eu; reflexivity).
  pose proof Hc as Hc'. apply find_group_some in Hc' as [Inh _].
  pose proof Hu as Hu'. apply find_group_some in Hu' as [Inhu _].
  set (R := chain m (up h)) in *.
  assert (OutR : forall z, In z R -> within m z c = false).
  { intros z Hz. destruct (within m z c) eqn:E; [| reflexivity]. exfalso.
    rewrite (within_trans m (up h) z c T Fu (proj2 (within_iff m (up h) z) Hz) E) in Ouc. discriminate. }
  assert (OffR : forall z, In z R -> z <> c) by (intros z Hz E; subst z; pose proof (OutR c Hz) as W; rewrite within_refl in W; discriminate).
  assert (FR : forall z, In z R -> found m z) by (intros z Hz; apply (chain_found m (up h) z T Fu Hz)).
  destruct (chain_hd m (up h)) as [R1 ER]. fold R in ER.
  pose proof (Preserved.chain_nodup m (up h) T) as DR. fold R in DR. rewrite ER in DR. apply NoDup_cons_iff in DR as [NuR1 _].
  (* the groups of K, the round gone *)
  assert (GK : forall z, z <> c -> z <> up h -> find_group K z = option_map (reup c (up h)) (find_group m z))
    by (intros z N1 N2; rewrite Kf, (same_path_ne z c N1), (same_path_ne z (up h) N2); reflexivity).
  assert (GU : find_group K (up h) = Some (Group (gid hu) (up hu) (kind hu) L (made h ++ made hu) (main hu) (ends hu) (frozen hu)))
    by (rewrite Kf, (same_path_ne (up h) c Nuc), same_path_refl; reflexivity).
  assert (KdK : forall z, z <> c -> kind_of K z = kind_of m z) by (intros z N; apply (kind_kept m j c r p v h hu q key x s z Kp Hc Kh Nc Hu AW N)).
  assert (MdK : forall z, z <> c -> z <> up h -> made_of K z = made_of m z)
    by (intros z N1 N2; unfold made_of; rewrite (GK z N1 N2); destruct (find_group m z); reflexivity).
  assert (MdU : made_of K (up h) = made_of m c ++ made_of m (up h)) by (unfold made_of; rewrite GU, Hc, Hu; reflexivity).
  assert (ThK : forall z, z <> c -> through K z = through m z) by (intros z N; unfold through; rewrite (KdK z N); reflexivity).
  assert (RoK : forall z, z <> c -> is_round K z = is_round m z) by (intros z N; unfold is_round; rewrite (KdK z N); reflexivity).
  assert (ThC : through m c = true) by (unfold through, kind_of; rewrite Hc, Kh; reflexivity).
  assert (RoC : is_round m c = true) by (unfold is_round, kind_of; rewrite Hc, Kh; reflexivity).
  assert (WiK : forall z a, found m z -> z <> c -> a <> c -> within K z a = within m z a).
  { intros z a Fz Nz Na. unfold within. rewrite (ChK z Fz Nz).
    induction (chain m z) as [| w l IH]; [reflexivity |]. cbn. destruct (same_path w c) eqn:E; cbn.
    - apply same_path_true in E. subst w. rewrite (same_path_ne a c Na). exact IH.
    - rewrite IH. reflexivity. }
  (* what is made inside a group around the round, or inside the round, is made inside the group in K *)
  assert (MiK : forall a f, found m a -> a <> c -> (made_inside m a f = true \/ (made_inside m c f = true /\ within m c a = true)) ->
                            made_inside K a f = true).
  { intros a f Fa Na H.
    assert (Hm : exists z, In z (groups m) /\ within m (gid z) a = true /\ makes z f = true).
    { destruct H as [H | [H Wca]]; [apply (made_inside_maker m a f H) |].
      destruct (made_inside_maker m c f H) as (z & Hz & Wz & Mz). exists z. split; [exact Hz | split; [| exact Mz]].
      apply (within_trans m (gid z) c a T); [unfold found; rewrite (find_group_in m z Nm Hz); discriminate | exact Wz | exact Wca]. }
    destruct Hm as (z & Hz & Wz & Mz).
    assert (Ez : find_group m (gid z) = Some z) by (apply find_group_in; assumption).
    assert (Fz : found m (gid z)) by (unfold found; rewrite Ez; discriminate).
    assert (Wua : within m c a = true -> within m (up h) a = true).
    { intro W. rewrite (within_step m c a T Fc Nc), (same_path_ne a c Na), Eu in W. exact W. }
    destruct (list_eq_dec Nat.eq_dec (gid z) c) as [Ezc | Nzc].
    - assert (z = h) by (apply (names_in_eq m z h Nm Hz Inh); congruence). subst z.
      apply (made_inside_of_maker K a (up h) _ f GU).
      + rewrite (WiK (up h) a Fu Nuc Na). apply Wua. rewrite <- Ezc. exact Wz.
      + unfold makes in *. cbn. rewrite Kh in Mz. destruct (fact_of_code f); [discriminate |].
        unfold made_of in MdU. rewrite existsb_app, Mz. reflexivity.
    - destruct (list_eq_dec Nat.eq_dec (gid z) (up h)) as [Ezu | Nzu].
      + assert (z = hu) by (apply (names_in_eq m z hu Nm Hz Inhu); congruence). subst z.
        apply (made_inside_of_maker K a (up h) _ f GU).
        * rewrite (WiK (up h) a Fu Nuc Na), <- Ezu. exact Wz.
        * unfold makes in *. cbn. destruct (fact_of_code f); [exact Mz |]. rewrite existsb_app, Mz, orb_true_r. reflexivity.
      + apply (made_inside_of_maker K a (gid z) (reup c (up h) z) f).
        * rewrite (GK _ Nzc Nzu), Ez. reflexivity.
        * rewrite (WiK _ a Fz Nzc Na). exact Wz.
        * exact Mz. }
  (* past every group inside the round, a read sees in K what it saw in the round *)
  assert (Past : forall f, made_inside m c f = true ->
                 match List.find (is_round K) R with Some r1 => made_inside K r1 f | None => true end = true).
  { intros f Mc. rewrite (find_ext_in (is_round K) (is_round m) R) by (intros z Hz; apply RoK, OffR, Hz).
    destruct (List.find (is_round m) R) as [r1 |] eqn:E1; [| reflexivity]. apply find_some in E1 as [Hr1 _].
    apply MiK; [apply FR, Hr1 | apply OffR, Hr1 | right; split; [exact Mc |]].
    apply within_iff. rewrite Cc. right. exact Hr1. }
  (* each group on the way of [y], and where it stands in K *)
  destruct (chain_inside m c h y T Hc Nc Fy Wy) as (l & El & _ & Nl & NlR0).
  assert (NlR : forall z, In z l -> ~ In z (c :: R)) by (intros z Hz [E | H]; [subst z; exact (Nl Hz) | exact (NlR0 z Hz H)]).
  pose proof (chain_kept_inside m j c r p v h hu q key x s y l Kp Hc Kh Nc Hu AW TK Fy El Nl) as CKy. fold K R in CKy.
  set (y' := into c (up h) y) in *.
  assert (Into : forall z, z <> c -> into c (up h) z = z) by (intros z N; unfold into; rewrite (same_path_ne z c N); reflexivity).
  assert (Lc : forall z, In z l -> z <> c /\ z <> up h).
  { intros z Hz. split; [intro E; subst z; exact (Nl Hz) | intro E; subst z; apply (NlR (up h) Hz); right; rewrite ER; left; reflexivity]. }
  (* what a group on the way sees, it sees where it stands in K *)
  assert (VisIn : forall z f, In z (chain m y) ->
                  match round_around m z with Some r0 => made_inside m r0 f | None => true end = true ->
                  In (into c (up h) z) (l ++ R) /\
                  match round_around K (into c (up h) z) with Some r0 => made_inside K r0 f | None => true end = true).
  { intros z f Hz Vz. rewrite El, Cc in Hz. apply in_app_or in Hz as [Hz | [<- | Hz]].
    - destruct (Lc z Hz) as [Nzc _]. rewrite (Into z Nzc). split; [apply in_or_app; left; exact Hz |].
      destruct (Preserved.chain_before m y c l z T El Hz) as (l' & El' & Il').
      assert (Nl' : ~ In c l') by (intro H; apply Nl, Il', H).
      assert (Fz : found m z) by (apply (chain_found m y z T Fy); rewrite El; apply in_or_app; left; exact Hz).
      pose proof (chain_kept_inside m j c r p v h hu q key x s z l' Kp Hc Kh Nc Hu AW TK Fz El' Nl') as CKz.
      fold K R in CKz. rewrite (Into z Nzc) in CKz.
      unfold round_around in Vz |- *. rewrite CKz. rewrite El', Cc in Vz. rewrite find_first_app in Vz |- *.
      rewrite (find_ext_in (is_round K) (is_round m) l') by (intros w Hw; apply RoK; intro E; subst w; exact (Nl' Hw)).
      destruct (List.find (is_round m) l') as [r0 |] eqn:E0.
      + apply find_some in E0 as [Hr0 _]. apply MiK; [| intro E; subst r0; exact (Nl' Hr0) | left; exact Vz].
        apply (chain_found m z r0 T Fz). rewrite El'. apply in_or_app. left. exact Hr0.
      + cbn in Vz. rewrite RoC in Vz. apply Past, Vz.
    - unfold into. rewrite same_path_refl. split; [apply in_or_app; right; rewrite ER; left; reflexivity |].
      unfold round_around in Vz |- *. rewrite (Ch (up h) Fu Ouc). fold R. rewrite Cc in Vz. cbn in Vz. rewrite RoC in Vz. apply Past, Vz.
    - rewrite (Into z (OffR z Hz)). split; [apply in_or_app; right; exact Hz |].
      unfold round_around in Vz |- *. rewrite (Ch z (FR z Hz) (OutR z Hz)).
      rewrite (find_ext_in (is_round K) (is_round m) (chain m z)).
      2: { intros w Hw. apply RoK. intro E. subst w. apply (proj2 (within_iff m z c)) in Hw. rewrite (OutR z Hz) in Hw. discriminate. }
      destruct (List.find (is_round m) (chain m z)) as [r0 |] eqn:E0; [| reflexivity].
      apply find_some in E0 as [Hr0 _]. apply MiK; [apply (chain_found m z r0 T (FR z Hz) Hr0) | | left; exact Vz].
      intro E. subst r0. apply (proj2 (within_iff m z c)) in Hr0. rewrite (OutR z Hz) in Hr0. discriminate. }
  assert (LyK : forall z f w, find (layer_of m z) f = Some w ->
                exists w', find (layer_of K (into c (up h) z)) f = Some w' /\ below f w w')
    by (intros z f w Ew; apply (layer_kept m j c r p v h hu q key x s z f w Kp Hc Kh Nc Hu AW Ew)).
  (* the frame, the same group *)
  assert (NtE : filter (fun z => negb (through K z)) (l ++ R) = filter (fun z => negb (through m z)) (chain m y)).
  { rewrite El, Cc, !filter_app. cbn [filter]. rewrite ThC. cbn [negb]. f_equal; apply filter_ext_in; intros z Hz.
    - rewrite (ThK z (proj1 (Lc z Hz))). reflexivity.
    - rewrite (ThK z (OffR z Hz)). reflexivity. }
  destruct (filter (fun z => negb (through m z)) (chain m y)) as [| a X] eqn:EF.
  { exfalso. assert (H0 : In [] (filter (fun z => negb (through m z)) (chain m y))).
    { apply filter_In. split; [apply (root_in_chain m y T Fy) | unfold through; rewrite Rt; reflexivity]. }
    rewrite EF in H0. exact H0. }
  assert (Fa : frame_of m y = a) by (unfold frame_of; rewrite EF; reflexivity).
  assert (FaK : frame_of K y' = a) by (unfold frame_of; rewrite CKy, NtE; reflexivity).
  assert (Nac : a <> c).
  { intro E. assert (H0 : In a (filter (fun z => negb (through m z)) (chain m y))) by (rewrite EF; left; reflexivity).
    apply filter_In in H0 as [_ H0]. rewrite E, ThC in H0. discriminate. }
  (* what is made from a group out to its frame *)
  assert (UFR : forall c0 L0, (forall z, In z L0 -> z <> c /\ z <> up h) ->
                existsb (fun z => existsb (Nat.eqb c0) (made_of K z)) (upto_frame K L0) =
                existsb (fun z => existsb (Nat.eqb c0) (made_of m z)) (upto_frame m L0)).
  { intros c0 L0. induction L0 as [| b L0 IH]; intro H; [reflexivity |]. destruct (H b (or_introl eq_refl)) as [N1 N2].
    cbn [upto_frame]. rewrite (ThK b N1). destruct (through m b); cbn [existsb]; rewrite (MdK b N1 N2); [| reflexivity].
    rewrite IH; [reflexivity | intros z Hz; apply H; right; exact Hz]. }
  assert (UF : forall c0 l0, (forall z, In z l0 -> z <> c /\ z <> up h) ->
               existsb (fun z => existsb (Nat.eqb c0) (made_of K z)) (upto_frame K (l0 ++ R)) =
               existsb (fun z => existsb (Nat.eqb c0) (made_of m z)) (upto_frame m (l0 ++ c :: R))).
  { intros c0 l0. induction l0 as [| b l0 IH]; intro H.
    - cbn [app]. rewrite ER. cbn [upto_frame]. rewrite ThC, (ThK (up h) Nuc).
      assert (R1c : forall z, In z R1 -> z <> c /\ z <> up h).
      { intros z Hz. split; [apply OffR; rewrite ER; right; exact Hz | intro E; subst z; exact (NuR1 Hz)]. }
      destruct (through m (up h)); cbn [existsb]; rewrite MdU, existsb_app; [rewrite (UFR c0 R1 R1c) |]; rewrite orb_assoc; reflexivity.
    - destruct (H b (or_introl eq_refl)) as [N1 N2]. cbn [app upto_frame]. rewrite (ThK b N1).
      destruct (through m b); cbn [existsb]; rewrite (MdK b N1 N2); [| reflexivity].
      rewrite IH; [reflexivity | intros z Hz; apply H; right; exact Hz]. }
  split; [exact J |]. split; [exact J1 |]. split.
  { intros f x0 w Hx Ex. unfold visible in Hx. apply filter_In in Hx as [Hx Vx].
    destruct (VisIn x0 f Hx Vx) as [Hx' Vx']. destruct (LyK x0 f w Ex) as (w' & Ew' & Bw).
    exists (into c (up h) x0), w'. split; [| split; assumption].
    unfold visible. apply filter_In. split; [rewrite CKy; exact Hx' | exact Vx']. }
  split.
  { intro f. unfold made_here. destruct (fact_of_code f) as [b n | c0].
    - rewrite FaK, <- Fa, Fa, (KdK a Nac). reflexivity.
    - unfold to_frame. rewrite CKy, El, Cc. apply UF, Lc. }
  split.
  { intros f M. unfold made_around in *. destruct (fact_of_code f) as [b n | c0]; [reflexivity |]. rewrite CKy.
    apply existsb_exists in M as [z [Hz Mz]]. apply existsb_exists. rewrite El, Cc in Hz.
    assert (Hu' : In (up h) (l ++ R)) by (apply in_or_app; right; rewrite ER; left; reflexivity).
    destruct (list_eq_dec Nat.eq_dec z c) as [-> | Nzc].
    - exists (up h). split; [exact Hu' | rewrite MdU, existsb_app, Mz; reflexivity].
    - destruct (list_eq_dec Nat.eq_dec z (up h)) as [-> | Nzu].
      + exists (up h). split; [exact Hu' | rewrite MdU, existsb_app, Mz, orb_true_r; reflexivity].
      + exists z. split; [| rewrite (MdK z Nzc Nzu); exact Mz].
        apply in_app_or in Hz as [Hz | [E | Hz]]; [apply in_or_app; left; exact Hz | exfalso; exact (Nzc (eq_sym E)) | apply in_or_app; right; exact Hz]. }
  split.
  { unfold is_block. rewrite FaK, Fa, (KdK a Nac). reflexivity. }
  intros b G. unfold gone in *. rewrite Kv. exact G.
Qed.

(* Kept whole, a round leaves a group inside it judged against no less
   than it was, where the group stands after. *)
Lemma upto_round_kept_inside m j c r p v h hu q key x s y z :
  keepable m -> find_group m c = Some h -> kind h = Round q key x s -> c <> [] -> find_group m (up h) = Some hu ->
  (forall f w, find (layer h) f = Some w -> joins_well (answered m j c r p) (up h) hu f w) ->
  tree (do_edit m j (Kept c r p v)) -> found m y -> within m y c = true ->
  In z (upto_round m (chain m y)) ->
  In (into c (up h) z) (upto_round (do_edit m j (Kept c r p v)) (chain (do_edit m j (Kept c r p v)) (into c (up h) y))).
Proof.
  intros Kp Hc Kh Nc Hu AW TK Fy Wy. pose proof Kp as (T & _).
  destruct (chain_inside m c h y T Hc Nc Fy Wy) as (l & El & Cc & Nl & NlR).
  rewrite (chain_kept_inside m j c r p v h hu q key x s y l Kp Hc Kh Nc Hu AW TK Fy El Nl), El, Cc.
  assert (Fu : found m (up h)) by (unfold found; rewrite Hu; discriminate).
  assert (OffR : forall w, In w (chain m (up h)) -> w <> c).
  { intros w Hw E. subst w. assert (Fc : found m c) by (unfold found; rewrite Hc; discriminate).
    pose proof (up_not_within m c T Fc Nc) as N. unfold up_of in N. rewrite Hc in N.
    rewrite (proj2 (within_iff m (up h) c) Hw) in N. discriminate. }
  assert (Kd : forall w, w <> c -> kind_of (do_edit m j (Kept c r p v)) w = kind_of m w)
    by (intros w Nw; apply (kind_kept m j c r p v h hu q key x s w Kp Hc Kh Nc Hu AW Nw)).
  assert (Into : forall w, w <> c -> into c (up h) w = w) by (intros w Nw; unfold into; rewrite (same_path_ne w c Nw); reflexivity).
  clear El. induction l as [| a l IH]; intro Hz.
  - cbn [app upto_round] in Hz |- *.
    assert (Kc : kind_of m c = Round q key x s) by (unfold kind_of; rewrite Hc; exact Kh). rewrite Kc in Hz.
    destruct Hz as [<- | []]. unfold into. rewrite same_path_refl.
    destruct (chain_hd m (up h)) as [R1 ER]. rewrite ER. cbn [upto_round]. destruct (kind_of _ (up h)); left; reflexivity.
  - assert (Nac : a <> c) by (intro E; subst a; apply Nl; left; reflexivity).
    cbn [app upto_round] in Hz |- *. rewrite (Kd a Nac).
    destruct (kind_of m a); try (destruct Hz as [<- | Hz]; [rewrite (Into a Nac); left; reflexivity | right; apply IH; [intro H; apply Nl; right; exact H | intros w Hw; apply NlR; right; exact Hw | exact Hz]]).
    destruct Hz as [<- | []]. rewrite (Into a Nac). left. reflexivity.
Qed.

(* Kept whole, a round leaves a tell refused inside it refused where its
   teller stands after. *)
Lemma told_none_kept_inside m j c r p v h hu q key x s y f w :
  keepable m -> consistent improve (do_edit m j (Kept c r p v)) ->
  find_group m c = Some h -> kind h = Round q key x s -> c <> [] -> find_group m (up h) = Some hu ->
  (forall f w, find (layer h) f = Some w -> joins_well (answered m j c r p) (up h) hu f w) ->
  tree (do_edit m j (Kept c r p v)) -> found m y -> within m y c = true ->
  told_decision m y f w = None -> told_decision (do_edit m j (Kept c r p v)) (into c (up h) y) f w = None.
Proof.
  intros Kp CK Hc Kh Nc Hu AW TK Fy Wy D. pose proof Kp as (_ & _ & _ & _ & C).
  destruct (told_refused m y f w C D) as (o & Eo & No).
  destruct (judged_dominated m (do_edit m j (Kept c r p v)) y (into c (up h) y) f o C CK) as (o' & Eo' & U); [| exact Eo |].
  - intros z v0 Hz E. destruct (layer_kept m j c r p v h hu q key x s z f v0 Kp Hc Kh Nc Hu AW E) as (v' & E' & U).
    exists (into c (up h) z), v'. split; [apply (upto_round_kept_inside m j c r p v h hu q key x s y z Kp Hc Kh Nc Hu AW TK Fy Wy Hz) | split; assumption].
  - unfold Respect.told_decision. change (held_in improve _ (upto_round _ (chain _ (into c (up h) y))) f) with (judged improve (do_edit m j (Kept c r p v)) (into c (up h) y) f).
    rewrite Eo', (join_none_up improve laws f o w o' No U). reflexivity.
Qed.

(* Kept whole, a round leaves a group inside it in the attempt it was in. *)
Lemma attempt_kept_inside m j c r p v h hu q key x s y :
  keepable m -> kind_of m [] = Root -> find_group m c = Some h -> kind h = Round q key x s -> c <> [] -> find_group m (up h) = Some hu ->
  (forall f w, find (layer h) f = Some w -> joins_well (answered m j c r p) (up h) hu f w) ->
  tree (do_edit m j (Kept c r p v)) -> found m y -> within m y c = true ->
  attempt_of (do_edit m j (Kept c r p v)) (into c (up h) y) = attempt_of m y.
Proof.
  intros Kp Rt Hc Kh Nc Hu AW TK Fy Wy. pose proof Kp as (T & _).
  destruct (chain_inside m c h y T Hc Nc Fy Wy) as (l & El & Cc & Nl & NlR).
  assert (Fu : found m (up h)) by (unfold found; rewrite Hu; discriminate).
  assert (OffR : forall w, In w (chain m (up h)) -> w <> c).
  { intros w Hw E. subst w. assert (Fc : found m c) by (unfold found; rewrite Hc; discriminate).
    pose proof (up_not_within m c T Fc Nc) as N. unfold up_of in N. rewrite Hc in N.
    rewrite (proj2 (within_iff m (up h) c) Hw) in N. discriminate. }
  set (nr := fun (n : machine) w => match kind_of n w with Round _ _ _ _ => false | _ => true end).
  assert (E : filter (nr (do_edit m j (Kept c r p v))) (l ++ chain m (up h)) = filter (nr m) (chain m y)).
  { assert (Nrc : nr m c = false) by (unfold nr, kind_of; rewrite Hc, Kh; reflexivity).
    rewrite El, Cc, !filter_app. cbn [filter]. rewrite Nrc. f_equal; apply filter_ext_in; intros w Hw; unfold nr.
    - rewrite (kind_kept m j c r p v h hu q key x s w Kp Hc Kh Nc Hu AW); [reflexivity | intro E; subst w; exact (Nl Hw)].
    - rewrite (kind_kept m j c r p v h hu q key x s w Kp Hc Kh Nc Hu AW); [reflexivity | apply OffR, Hw]. }
  unfold attempt_of. fold (nr (do_edit m j (Kept c r p v))) (nr m).
  rewrite (chain_kept_inside m j c r p v h hu q key x s y l Kp Hc Kh Nc Hu AW TK Fy El Nl), E.
  destruct (filter (nr m) (chain m y)) as [| a X] eqn:EF; [| reflexivity]. exfalso.
  assert (H0 : In [] (filter (nr m) (chain m y))) by (apply filter_In; split; [apply (root_in_chain m y T Fy) | unfold nr; rewrite Rt; reflexivity]).
  rewrite EF in H0. exact H0.
Qed.

(* Kept whole, a round leaves a drop decided inside it the same drop. *)
Lemma resolve_drop_kept_inside m j c r p v h hu q key x s t e a why :
  keepable m -> kind_of m [] = Root -> consistent improve (do_edit m j (Kept c r p v)) ->
  find_group m c = Some h -> kind h = Round q key x s -> c <> [] -> find_group m (up h) = Some hu ->
  (forall f w, find (layer h) f = Some w -> joins_well (answered m j c r p) (up h) hu f w) ->
  tree (do_edit m j (Kept c r p v)) -> found m (group_of t) -> within m (group_of t) c = true ->
  resolve m t e = Drop a why ->
  resolve (do_edit m j (Kept c r p v)) (rehome_task c (up h) t) (rehome_effect (group_of t) (into c (up h) (group_of t)) e) = Drop a why.
Proof.
  intros Kp Rt CK Hc Kh Nc Hu AW TK Ft Wt H. unfold rehome_task.
  pose proof (attempt_kept_inside m j c r p v h hu q key x s (group_of t) Kp Rt Hc Kh Nc Hu AW TK Ft Wt) as Ea.
  pose proof (fun f0 w0 => told_none_kept_inside m j c r p v h hu q key x s (group_of t) f0 w0 Kp CK Hc Kh Nc Hu AW TK Ft Wt) as TN.
  revert Ea TN. generalize (do_edit m j (Kept c r p v)) as K. intros K Ea TN.
  destruct e; cbn in H |- *; try discriminate.
  - destruct (told_decision m (group_of t) c0 v0) as [[] |] eqn:E; try discriminate. injection H as <- <-.
    rewrite (TN c0 v0 E), Ea. reflexivity.
  - destruct (keeps_round declare m g r0 p0); discriminate.
  - injection H as <- <-. rewrite Ea. reflexivity.
Qed.

Lemma into_self g y : into g g y = y.
Proof. unfold into. destruct (same_path y g) eqn:E; [apply same_path_true in E; congruence | reflexivity]. Qed.

(* Moved to where it stands, an effect is itself. *)
Lemma rehome_effect_self g e : rehome_effect g g e = e.
Proof.
  assert (Mt : forall l, map (rehome_task g g) l = l).
  { intro l. induction l as [| w l IH]; [reflexivity |]. cbn. rewrite IH. unfold rehome_task. rewrite into_self. destruct w; reflexivity. }
  destruct e; cbn; rewrite ?Mt; try reflexivity.
  - destruct it as [[a0 s0] w0]. unfold rehome_item, rehome_task. rewrite !into_self. destruct w0; reflexivity.
  - destruct w as [[a0 k0] t0]. unfold reup, rehome_waiter, rehome_task. rewrite !into_self. destruct rg, t0; reflexivity.
Qed.

Lemma upto_round_app_round n l X : existsb (is_round n) l = true -> upto_round n (l ++ X) = upto_round n l.
Proof.
  induction l as [| a l IH]; intro H; [discriminate |]. cbn [existsb app upto_round] in H |- *. unfold is_round in H.
  destruct (kind_of n a); try reflexivity; rewrite IH by exact H; reflexivity.
Qed.

Lemma upto_round_app_none n l X : existsb (is_round n) l = false -> upto_round n (l ++ X) = l ++ upto_round n X.
Proof.
  induction l as [| a l IH]; intro H; [reflexivity |]. cbn [existsb app upto_round] in H |- *. unfold is_round in H.
  destruct (kind_of n a); try discriminate H; rewrite IH by exact H; reflexivity.
Qed.

Lemma held_in_none n B f : (forall z, In z B -> find (layer_of n z) f = None) -> held_in improve n B f = None.
Proof.
  induction B as [| z B IH]; intro H; [reflexivity |]. unfold held_in in *. cbn [map fold_right].
  rewrite IH by (intros; apply H; right; assumption). rewrite (H z (or_introl eq_refl)). reflexivity.
Qed.

Lemma held_in_app_none n A B f :
  (forall z, In z B -> find (layer_of n z) f = None) -> held_in improve n (A ++ B) f = held_in improve n A f.
Proof. intro H. pose proof (held_in_none n B f H) as E. unfold held_in in *. rewrite map_app, fold_right_app, E. reflexivity. Qed.

Lemma upto_frame_prefix n l X : (exists z, In z l /\ through n z = false) -> forall x, In x (upto_frame n (l ++ X)) -> In x l.
Proof.
  induction l as [| a l IH]; intros [z [Hz Tz]] x Hx; [destruct Hz |]. cbn [app upto_frame] in Hx.
  destruct (through n a) eqn:Ta.
  - destruct Hx as [<- | Hx]; [left; reflexivity |]. right. apply IH; [| exact Hx].
    destruct Hz as [<- | Hz]; [congruence | exists z; split; assumption].
  - destruct Hx as [<- | []]. left. reflexivity.
Qed.

Lemma nodup_split {A} (a b a' b' : list A) x : NoDup (a ++ x :: b) -> a ++ x :: b = a' ++ x :: b' -> a = a' /\ b = b'.
Proof.
  revert a'. induction a as [| y a IH]; intros a' D E; destruct a' as [| y' a']; cbn in E.
  - injection E as E. split; [reflexivity | exact E].
  - injection E as E1 E2. subst y'. exfalso. inversion D as [| ? ? N _]. apply N. rewrite E2. apply in_or_app. right. left. reflexivity.
  - injection E as E1 E2. subst y. exfalso. inversion D as [| ? ? N _]. apply N. apply in_or_app. right. left. reflexivity.
  - injection E as E1 E2. subst y'. inversion D as [| ? ? _ D1]. destruct (IH a' D1 E2) as [-> ->]. split; reflexivity.
Qed.

(* Kept whole, a round leaves the tell of a task strictly inside it judged
   as it was. Past a round inside the round nothing changes. With none,
   the task's frame is inside the round: the group right under the round
   is no trial, which would have taken the round's body with it. So the
   fact told was made inside the round, and no layer outside it holds the
   fact. *)
Lemma told_kept_inside m j c r p v h hu q key x s y t0 f w :
  wf improve m -> layers_on_way m -> owned_in_try m -> root_cells_home m ->
  In t0 (tasks m) -> group_of t0 = c ->
  find_group m c = Some h -> kind h = Round q key x s -> c <> [] -> find_group m (up h) = Some hu ->
  (forall f w, find (layer h) f = Some w -> joins_well (answered m j c r p) (up h) hu f w) ->
  tree (do_edit m j (Kept c r p v)) -> found m y -> within m y c = true -> y <> c -> made_here m y f = true ->
  told_decision (do_edit m j (Kept c r p v)) y f w = told_decision m y f w.
Proof.
  intros W Lw Ot Rc Ht0 Gt0 Hc Kh Nc Hu AW TK Fy Wy Nyc Mh.
  pose proof (wf_keepable m W) as Kp. pose proof W as (T & Nm & One & _ & Th & _).
  pose proof (kept_fields m j c r p v h hu q key x s Kp Hc Kh Nc Hu AW) as KA. cbv zeta in KA.
  destruct KA as (_ & _ & _ & _ & _ & L & FL & Kf).
  set (K := do_edit m j (Kept c r p v)) in *.
  assert (Fc : found m c) by (unfold found; rewrite Hc; discriminate).
  assert (Fu : found m (up h)) by (unfold found; rewrite Hu; discriminate).
  assert (Ouc : within m (up h) c = false).
  { assert (Eu : up_of m c = up h) by (unfold up_of; rewrite Hc; reflexivity). rewrite <- Eu. apply up_not_within; assumption. }
  assert (Nuc : up h <> c) by (intro E; rewrite E, within_refl in Ouc; discriminate).
  destruct (chain_inside m c h y T Hc Nc Fy Wy) as (l & El & Cc & Nl & NlR).
  pose proof (chain_kept_inside m j c r p v h hu q key x s y l Kp Hc Kh Nc Hu AW TK Fy El Nl) as CKy. fold K in CKy.
  assert (Iy : into c (up h) y = y) by (unfold into; rewrite (same_path_ne y c Nyc); reflexivity). rewrite Iy in CKy.
  set (R := chain m (up h)) in *.
  destruct (chain_hd m (up h)) as [R1 ER]. fold R in ER.
  assert (OffR : forall z, In z R -> z <> c) by (intros z Hz E; subst z; apply (proj2 (within_iff m (up h) c)) in Hz; congruence).
  assert (Kd : forall z, z <> c -> kind_of K z = kind_of m z) by (intros z N; apply (kind_kept m j c r p v h hu q key x s z Kp Hc Kh Nc Hu AW N)).
  assert (Ly : forall z, z <> c -> z <> up h -> layer_of K z = layer_of m z).
  { intros z N1 N2. unfold layer_of. rewrite Kf, (same_path_ne z c N1), (same_path_ne z (up h) N2). destruct (find_group m z); reflexivity. }
  assert (Lc : forall z, In z l -> z <> c /\ z <> up h).
  { intros z Hz. split; [intro E; subst z; exact (Nl Hz) | intro E; subst z; apply (NlR (up h) Hz); rewrite ER; left; reflexivity]. }
  assert (Hyl : In y l).
  { destruct (chain_hd m y) as [Y EY]. rewrite El, Cc in EY.
    destruct l as [| a l']; cbn in EY; injection EY as E _; [exfalso; exact (Nyc (eq_sym E)) | subst a; left; reflexivity]. }
  assert (Hh : held_in improve K (upto_round K (l ++ R)) f = held_in improve m (upto_round m (l ++ c :: R)) f).
  { rewrite (upto_round_kinds_in m K (l ++ R)).
    2: { intros z Hz. apply Kd. apply in_app_or in Hz as [Hz | Hz]; [apply (Lc z Hz) | apply OffR, Hz]. }
    destruct (existsb (is_round m) l) eqn:Er.
    - rewrite !upto_round_app_round by exact Er. apply held_in_layers. intros z Hz. apply upto_round_within in Hz.
      destruct (Lc z Hz) as [N1 N2]. rewrite (Ly z N1 N2). reflexivity.
    - rewrite !upto_round_app_none by exact Er. cbn [upto_round].
      assert (Kc : kind_of m c = Round q key x s) by (unfold kind_of; rewrite Hc; exact Kh). rewrite Kc.
      (* the frame of [y] is inside the round *)
      assert (NT : exists z, In z l /\ through m z = false).
      { destruct (existsb (fun z => negb (through m z)) l) eqn:Ex.
        - apply existsb_exists in Ex as [z [Hz Tz]]. exists z. split; [exact Hz |]. destruct (through m z); [discriminate | reflexivity].
        - exfalso. assert (Nl0 : l <> []) by (intro E; rewrite E in Hyl; exact Hyl).
          destruct (exists_last Nl0) as (l' & z0 & El').
          assert (Hz0 : In z0 l) by (rewrite El'; apply in_or_app; right; left; reflexivity).
          assert (Cz : chain m y = l' ++ z0 :: c :: R) by (rewrite El, Cc, El', <- app_assoc; reflexivity).
          assert (Fz0 : found m z0) by (apply (chain_found m y z0 T Fy); rewrite Cz; apply in_or_app; right; left; reflexivity).
          assert (Nz0 : z0 <> []) by (intro E; apply (NlR z0 Hz0); rewrite E; apply (root_in_chain m (up h) T Fu)).
          destruct (Preserved.chain_suffix m y z0 T ltac:(rewrite Cz; apply in_or_app; right; left; reflexivity)) as (l1 & E1 & _).
          rewrite (chain_cons m z0 T Fz0 Nz0), Cz in E1.
          pose proof (Preserved.chain_nodup m y T) as D. rewrite Cz in D.
          destruct (nodup_split l' (c :: R) l1 (chain m (up_of m z0)) z0 D E1) as [_ E2].
          destruct (chain_hd m (up_of m z0)) as [Y EY]. rewrite <- E2 in EY. injection EY as Ez0 _.
          assert (Tz0 : through m z0 = true).
          { destruct (through m z0) eqn:E; [reflexivity |]. exfalso.
            assert (H0 : existsb (fun z => negb (through m z)) l = true) by (apply existsb_exists; exists z0; split; [exact Hz0 | rewrite E; reflexivity]).
            congruence. }
          assert (Rz0 : is_round m z0 = false).
          { destruct (is_round m z0) eqn:E; [| reflexivity]. exfalso.
            assert (H0 : existsb (is_round m) l = true) by (apply existsb_exists; exists z0; split; [exact Hz0 | exact E]). congruence. }
          unfold through, is_round, kind_of in Tz0, Rz0.
          destruct (find_group m z0) as [hz |] eqn:Ez; [| discriminate].
          pose proof Ez as Ez'. apply find_group_some in Ez' as [Inz Gz].
          destruct (kind hz) eqn:Kz; try discriminate.
          destruct (Th hz Inz Kz) as (Nt & _ & _). apply (Nt t0 Ht0). rewrite Gt0, Ez0. unfold up_of. rewrite Ez. reflexivity. }
      assert (Fr : In (frame_of m y) l) by (apply (Preserved.frame_of_app m y l (chain m c) El NT)).
      assert (Sub : forall z, In z (c :: R) -> forall x0, In x0 (chain m z) -> In x0 (c :: R)).
      { intros z Hz x0 Hx0. rewrite <- Cc. destruct (Preserved.chain_suffix m c z T ltac:(rewrite Cc; exact Hz)) as (l2 & E2 & _).
        rewrite E2. apply in_or_app. right. exact Hx0. }
      (* nothing outside the frame holds the fact *)
      assert (NoVal : forall z, In z (c :: R) -> find (layer_of m z) f = None).
      { intros z Hz. destruct (find (layer_of m z) f) as [v0 |] eqn:Ev; [exfalso | reflexivity].
        unfold made_here in Mh. destruct (fact_of_code f) as [b n | c0] eqn:Ef.
        - (* a block's fact, held only inside its try *)
          destruct (kind_of m (frame_of m y)) as [| q0 | b' | | | q0 k0 x0 s0] eqn:KF; try discriminate.
          apply Nat.eqb_eq in Mh. subst b'. unfold kind_of in KF.
          destruct (find_group m (frame_of m y)) as [hF |] eqn:EF; [| discriminate]. apply find_group_some in EF as [InF GF].
          unfold layer_of in Ev. destruct (find_group m z) as [hz |] eqn:Ez; [| discriminate]. apply find_group_some in Ez as [Inz Gz].
          pose proof (Ot hF b hz f v0 n InF KF Inz Ev Ef) as Wz. rewrite Gz, GF in Wz. apply within_iff in Wz.
          destruct (Sub z Hz _ Wz) as [E0 | H0]; [rewrite <- E0 in Fr; exact (Nl Fr) | exact (NlR _ Fr H0)].
        - (* a cell, made once: inside the frame, and on the way of the layer *)
          apply existsb_exists in Mh as [x0 [Hx0 Mx0]].
          assert (Ix0 : In x0 l) by (apply (upto_frame_prefix m l (chain m c) NT); unfold to_frame in Hx0; rewrite El in Hx0; exact Hx0).
          assert (Mc0 : In c0 (made_of m x0)) by (apply existsb_exists in Mx0 as [c1 [Hc1 E1]]; apply Nat.eqb_eq in E1; subst c1; exact Hc1).
          destruct (list_eq_dec Nat.eq_dec z []) as [Ez0 | Nz0].
          + subst z. pose proof (Rc f v0 c0 Ev Ef) as Mr. pose proof (one_maker_of m c0 x0 [] One Mc0 Mr) as E0. subst x0.
            exact (NlR [] Ix0 (root_in_chain m (up h) T Fu)).
          + unfold layer_of in Ev. destruct (find_group m z) as [hz |] eqn:Ez; [| discriminate].
            pose proof Ez as Ez'. apply find_group_some in Ez' as [Inz Gz].
            pose proof (Lw hz f v0 Inz ltac:(rewrite Gz; exact Nz0) Ev) as Mw. rewrite Gz in Mw.
            apply existsb_exists in Mw as [x1 [Hx1 Mx1]].
            destruct (find_group m x1) as [h1 |] eqn:E1; [| discriminate].
            unfold makes in Mx1. rewrite Ef in Mx1.
            assert (Mc1 : In c0 (made_of m x1))
              by (unfold made_of; rewrite E1; apply existsb_exists in Mx1 as [c1 [Hc1 Ec1]]; apply Nat.eqb_eq in Ec1; subst c1; exact Hc1).
            pose proof (one_maker_of m c0 x0 x1 One Mc0 Mc1) as E0. subst x1.
            destruct (Sub z Hz x0 (upto_frame_in m (chain m z) x0 Hx1)) as [E0 | H0];
              [rewrite <- E0 in Ix0; exact (Nl Ix0) | exact (NlR _ Ix0 H0)]. }
      rewrite (held_in_app_none K l (upto_round m R) f), (held_in_app_none m l [c] f).
      + apply held_in_layers. intros z Hz. destruct (Lc z Hz) as [N1 N2]. rewrite (Ly z N1 N2). reflexivity.
      + intros z [<- | []]. apply NoVal. left. reflexivity.
      + intros z Hz. apply upto_round_within in Hz. destruct (list_eq_dec Nat.eq_dec z (up h)) as [-> | Nz].
        * pose proof (NoVal c (or_introl eq_refl)) as N1. pose proof (NoVal (up h) ltac:(right; rewrite ER; left; reflexivity)) as N2.
          unfold layer_of in N1, N2 |- *. rewrite Hc in N1. rewrite Hu in N2.
          rewrite Kf, (same_path_ne (up h) c Nuc), same_path_refl. cbn. rewrite FL, N1, N2. reflexivity.
        * rewrite (Ly z (OffR z Hz) Nz). apply NoVal. right. exact Hz. }
  unfold Respect.told_decision. rewrite CKy, Hh, El, Cc, (Ly y (proj1 (Lc y Hyl)) (proj2 (Lc y Hyl))). reflexivity.
Qed.

(* A simple step of a task of a group kept, and the keep. Before the keep
   the step works in the group; after it, the same step works in the
   group around, and what it opens and leaves is there alike. *)
Lemma simple_in_kept_as m j u ts gn kc gn' kc' ng nw ni K Ks k hk hu v a tsK tsA j2 R :
  let mS := do_edit m j (Simple ts gn kc ng nw ni) in
  wf improve m -> wf improve mS ->
  nth_error (tasks m) j = Some u -> simple_from m u ts gn kc ng nw ni ->
  find_group m k = Some hk -> k <> [] -> find_group m (up hk) = Some hu -> group_of u = k ->
  kept_as m K k hk hu v a tsK -> kept_as mS Ks k (at_name gn kc hk) hu v a tsA ->
  Permutation tsA (ts ++ R) -> Permutation (without j2 (tasks K)) (woken (awaiting m) k (Ok v) a ++ map (rehome_task k (up hk)) R) ->
  (forall h0, gid h0 <> up hk -> at_name gn' kc' h0 = h0) ->
  (forall LA L, (forall f, find LA f = merged f (find (layer hu) f) (find (layer (at_name gn kc hk)) f)) ->
                (forall f, find L f = merged f (find (layer hu) f) (find (layer hk) f)) ->
     opt_alike (Some (Group (gid hu) (up hu) (kind hu) LA (made (at_name gn kc hk) ++ made hu) (main hu) (ends hu) (frozen hu)))
               (Some (at_name gn' kc' (Group (gid hu) (up hu) (kind hu) L (made hk ++ made hu) (main hu) (ends hu) (frozen hu))))) ->
  names_once Ks ->
  names_once (do_edit K j2 (Simple (map (rehome_task k (up hk)) ts) gn' kc' (map (reup k (up hk)) ng)
                                   (map (rehome_waiter k (up hk)) nw) (map (rehome_item k (up hk)) ni))) ->
  alike Ks (do_edit K j2 (Simple (map (rehome_task k (up hk)) ts) gn' kc' (map (reup k (up hk)) ng)
                                 (map (rehome_waiter k (up hk)) nw) (map (rehome_item k (up hk)) ni))).
Proof.
  intros mS W WS Hj Sf Hk Nk Hu Gu KA KB PA PB Hoth Hu0 NA NB.
  pose proof W as (T & Nm & _).
  pose proof (simple_fresh m u ts gn kc ng nw ni Sf) as Fr.
  pose proof Sf as (Sts & Sng & Snw & Sk & _ & _ & _ & Sni).
  pose proof Hk as Hk'. apply find_group_some in Hk' as [Hink Gk].
  assert (Fk : found m k) by (unfold found; congruence).
  assert (Fu' : found m (up hk)) by (unfold found; congruence).
  assert (Ngk : forall h, ng = [h] -> gid h <> k /\ gid h <> up hk).
  { intros h Eh. destruct Sng as [E0 | [h' [E0 [_ Fh]]]]; [rewrite E0 in Eh; discriminate |]. rewrite E0 in Eh. injection Eh as <-.
    split; intro E; [apply Fk | apply Fu']; rewrite <- E; exact Fh. }
  assert (Atk : forall h0, gid h0 <> k -> at_name gn kc h0 = h0).
  { intros h0 N. unfold at_name. destruct (same_path (gid h0) gn) eqn:E; [| reflexivity]. apply same_path_true in E.
    destruct Sk as [Ek | Egn]; [subst kc; reflexivity | exfalso; apply N; rewrite E, Egn; exact Gu]. }
  destruct KB as (At & Aw & Ai & Ax & Av & LA & FLA & Af).
  destruct KA as (Kt & Kw & Ki & Kx & Kv & L0 & FL & Kf).
  rewrite at_name_up in At, Aw, Ai, Af.
  assert (Fnw : forall e, In e nw -> same_path (fst (fst e)) k = false).
  { intros e He. destruct (Snw e He) as [_ (h & Eh & Ef)]. rewrite Ef. apply same_path_ne, (proj1 (Ngk h Eh)). }
  set (E2 := Simple (map (rehome_task k (up hk)) ts) gn' kc' (map (reup k (up hk)) ng) (map (rehome_waiter k (up hk)) nw)
                    (map (rehome_item k (up hk)) ni)) in *.
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite At. change (tasks (do_edit K j2 E2)) with (map (rehome_task k (up hk)) ts ++ without j2 (tasks K)).
    change (awaiting mS) with (nw ++ awaiting m). rewrite woken_app by exact Fnw.
    eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, PA |].
    eapply Permutation_trans; [| apply Permutation_app_head, Permutation_sym, PB].
    rewrite map_app. apply Permutation_app_swap_app.
  - rewrite Aw. change (awaiting (do_edit K j2 E2)) with (map (rehome_waiter k (up hk)) nw ++ awaiting K). rewrite Kw.
    change (awaiting mS) with (nw ++ awaiting m). unfold unwaited. rewrite map_app, filter_app.
    rewrite (filter_none_true _ (map (rehome_waiter k (up hk)) nw)); [apply Permutation_refl |].
    intros e He. apply in_map_iff in He as ([[a0 k0] w0] & <- & He). pose proof (Fnw _ He) as F. cbn in F |- *. rewrite F. reflexivity.
  - rewrite Ai. change (items (do_edit K j2 E2)) with (map (rehome_item k (up hk)) ni ++ items K). rewrite Ki.
    change (items mS) with (ni ++ items m). rewrite map_app. apply Permutation_refl.
  - rewrite Ax. change (aside (do_edit K j2 E2)) with (aside K). rewrite Kx. apply up_to_refl, aside_alike_refl.
  - rewrite Av. change (verdicts (do_edit K j2 E2)) with (verdicts K). rewrite Kv. apply Permutation_refl.
  - intro x. rewrite Af. unfold mS. rewrite find_group_simple. unfold E2. rewrite find_group_simple. rewrite Kf.
    destruct (List.find (fun h => same_path (gid h) x) ng) as [h |] eqn:Eng.
    + apply find_some in Eng as [Hh Ex0]. apply same_path_true in Ex0. subst x.
      assert (Eh : ng = [h]) by (destruct Sng as [E0 | [h' [E0 _]]]; [rewrite E0 in Hh; contradiction | rewrite E0 in Hh |- *; destruct Hh as [<- | []]; reflexivity]).
      destruct (Ngk h Eh) as [N1 N2]. rewrite (same_path_ne _ _ N1), (same_path_ne _ _ N2).
      assert (EB : List.find (fun h0 => same_path (gid h0) (gid h)) (map (reup k (up hk)) ng) = Some (reup k (up hk) h))
        by (rewrite Eh; cbn; rewrite same_path_refl; reflexivity).
      rewrite EB. apply opt_alike_refl.
    + assert (EB : List.find (fun h0 => same_path (gid h0) x) (map (reup k (up hk)) ng) = None).
      { destruct Sng as [E0 | [h' [E0 _]]]; rewrite E0 in Eng |- *; [reflexivity |]. cbn in Eng |- *.
        destruct (same_path (gid h') x); [discriminate | reflexivity]. }
      rewrite EB.
      destruct (same_path x k) eqn:E1; [exact Logic.I |]. destruct (same_path x (up hk)) eqn:E2'.
      * apply same_path_true in E2'. subst x. cbn [option_map]. apply Hu0; [exact FLA | exact FL].
      * destruct (find_group m x) as [hx |] eqn:Ex; [| exact Logic.I]. cbn [option_map].
        apply find_group_some in Ex as [_ Gx].
        rewrite (Atk hx) by (rewrite Gx; intro E; rewrite E, same_path_refl in E1; discriminate).
        rewrite Hoth by (unfold reup; cbn; rewrite Gx; intro E0; rewrite E0, same_path_refl in E2'; discriminate).
        apply opt_alike_refl.
Qed.

(* A round a task opens starts in the round. *)
Lemma decide_round_start m i t st rg w : decide m i t = Some (eRound st rg w) -> group_of st = gid rg.
Proof. unfold decide, tell_effect, ruled_effect. intro H. cbv zeta in H. split_matches H; inversion H; subst; reflexivity. Qed.

(* A task moved from its group [g] to [n], its effect moved with it,
   resolves to the same simple step moved; a tell aside, judged where it
   stands, and a body's answer. *)
Lemma resolve_moved_simple m m' t g n e ts gn k ng nw ni :
  group_of t = g -> found m g -> g <> [] -> simple_from m t ts gn k ng nw ni ->
  (forall c v ts0, e <> eTell c v ts0) -> (forall g0 r p, e <> eMain g0 r p) ->
  (forall st rg w, e = eRound st rg w -> group_of st <> g) ->
  resolve m t e = Simple ts gn k ng nw ni ->
  resolve m' (rehome_task g n t) (rehome_effect g n e) =
  Simple (map (rehome_task g n) ts) (into g n gn) k (map (reup g n) ng) (map (rehome_waiter g n) nw) (map (rehome_item g n) ni).
Proof.
  intros Gt Fg Ng Sf Nt Nm Nst H. pose proof Sf as (_ & Sng & _).
  assert (Ig : into g n g = n) by (unfold into; rewrite same_path_refl; reflexivity).
  assert (I0 : into g n [] = []) by (unfold into; rewrite (same_path_ne [] g (fun E => Ng (eq_sym E))); reflexivity).
  assert (Fresh : forall h, ng = [h] -> gid h <> g).
  { intros h Eh E. destruct Sng as [E0 | [h' [E0 [_ Fh]]]]; [rewrite E0 in Eh; discriminate |]. rewrite E0 in Eh. injection Eh as <-.
    apply Fg. rewrite <- E. exact Fh. }
  assert (Rself : forall w, group_of w <> g -> rehome_task g n w = w) by (intros w Nw; apply rehome_task_same; exact Nw).
  unfold rehome_task at 1. rewrite Gt, Ig.
  destruct e as [ts1 | n1 ts1 | c v ts1 | g0 r0 p0 | body k0 kd | why | b r0 | it ts1 | st rg w0]; cbn in H |- *;
    try discriminate.
  - injection H as <- <- <- <- <- <-. rewrite I0. reflexivity.
  - injection H as <- <- <- <- <- <-. rewrite Gt, Ig. reflexivity.
  - exfalso. exact (Nt c v ts1 eq_refl).
  - exfalso. exact (Nm g0 r0 p0 eq_refl).
  - injection H as <- <- <- <- <- <-. rewrite I0.
    assert (Na : advance (place_of t) <> g) by (apply (Fresh (opened_group t kd)); reflexivity).
    cbn. rewrite (Rself (opened t body) Na). unfold reup, rehome_waiter, rehome_task, opened_group, opened_waiter, into. cbn.
    rewrite Gt, same_path_refl. reflexivity.
  - injection H as <- <- <- <- <- <-. rewrite I0. reflexivity.
  - injection H as <- <- <- <- <- <-. rewrite I0. cbn. rewrite (Rself st (Nst st rg w0 eq_refl)). reflexivity.
Qed.

(* A value below one that joins the chain joins it too. *)
Lemma joins_well_below m u hu f w w' : below f w w' -> joins_well m u hu f w' -> joins_well m u hu f w.
Proof.
  intros U [J1 J2]. unfold DiamondGroups.joins_well. split.
  - destruct (held_in improve m (upto_round m (chain m u)) f) as [o |]; [| exact Logic.I].
    intro E. apply J1. rewrite (proj1 (proj2 laws) f o w) in E. rewrite (proj1 (proj2 laws) f o w').
    exact (join_none_up improve laws f w o w' E U).
  - destruct (find (layer hu) f) as [o |]; [| exact Logic.I].
    intro E. apply J2. rewrite (proj1 (proj2 laws) f o w) in E. rewrite (proj1 (proj2 laws) f o w').
    exact (join_none_up improve laws f w o w' E U).
Qed.

(* What a tell leaves of a fact over what a layer holds of it. *)
Definition told_value c (o : option nat) v := match o with None => Some v | Some o' => improve c o' v end.

Lemma told_decision_value n g c v d :
  told_decision n g c v = Some d ->
  told_value c (find (layer_of n g) c) v = match d with Some x => Some x | None => find (layer_of n g) c end.
Proof.
  intro H. unfold Respect.told_decision in H.
  destruct (match held_in improve n (upto_round n (chain n g)) c with
            | Some w => match improve c w v with Some _ => true | None => false end | None => true end); cbn in H; [| discriminate].
  destruct (find (layer_of n g) c) as [o |]; cbn.
  - destruct (improve c o v) as [y |] eqn:E; [| discriminate].
    destruct (Nat.eqb y o) eqn:Ey; injection H as <-; [apply Nat.eqb_eq in Ey; subst y |]; reflexivity.
  - injection H as <-. reflexivity.
Qed.

(* A tell into a layer, then the layer joined below another: as the two
   joined, then the tell. *)
Lemma merged_told c a b v :
  told_value c b v <> None -> (forall a' b', a = Some a' -> b = Some b' -> improve c a' b' <> None) ->
  merged c a (told_value c b v) = told_value c (merged c a b) v.
Proof.
  intros Nb J0. destruct a as [a' |]; destruct b as [b' |]; cbn in *; try reflexivity.
  - destruct (improve c b' v) as [y |] eqn:Ey; [| contradiction]. cbn.
    destruct (improve c a' b') as [z |] eqn:Ez; [| exfalso; exact (J0 a' b' eq_refl eq_refl Ez)].
    pose proof (proj2 (proj2 laws) c a' b' v) as As. rewrite Ez, Ey in As. symmetry. exact As.
  - destruct (improve c b' v) as [y |]; [reflexivity | contradiction].
Qed.

Lemma told_value_up c b v o : opt_up c b o -> opt_up c (Some v) o -> told_value c b v <> None -> opt_up c (told_value c b v) o.
Proof.
  intros Ub Uv N. destruct b as [b' |]; cbn in *; [| exact Uv].
  destruct Ub as (o' & -> & U1). destruct Uv as (o'' & E & U2). injection E as <-.
  destruct (improve c b' v) as [y |] eqn:Ey; [| contradiction].
  destruct (join_least improve laws c b' v o' U1 U2) as (y' & Ey' & U). rewrite Ey in Ey'. injection Ey' as <-.
  exists o'. split; [reflexivity | exact U].
Qed.

Lemma filter_none_false {A} (p : A -> bool) l : (forall x, In x l -> p x = false) -> filter p l = [].
Proof. induction l as [| x l IH]; intro H; cbn; [reflexivity |]. rewrite (H x (or_introl eq_refl)). apply IH. intros y Hy. apply H. right. exact Hy. Qed.

(* Kept whole, a round leaves what is inside a group inside it as it was:
   only what stands right in the round moves. *)
Lemma kept_inside_kept m j u c r p v h hu q key x s y :
  wf improve m -> wf improve (do_edit m j (Kept c r p v)) -> (forall e, In e (items m) -> fst (fst e) = group_of (snd e)) ->
  find_group m c = Some h -> kind h = Round q key x s -> c <> [] -> find_group m (up h) = Some hu ->
  (forall f w, find (layer h) f = Some w -> joins_well (answered m j c r p) (up h) hu f w) ->
  nth_error (tasks m) j = Some u -> group_of u = c ->
  found m y -> within m y c = true -> y <> c ->
  inside_kept m (do_edit m j (Kept c r p v)) y.
Proof.
  intros W WK Sh Hc Kh Nc Hu AW Hj Gu Fy Wy Nyc.
  pose proof (wf_keepable m W) as Kp. pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & _).
  pose proof WK as (TK & NmK & _).
  pose proof (kept_fields m j c r p v h hu q key x s Kp Hc Kh Nc Hu AW) as KA. cbv zeta in KA.
  destruct KA as (Kt & Kw & Ki & Kx & _ & L & _ & Kf).
  set (K := do_edit m j (Kept c r p v)) in *.
  set (u0 := up h) in *.
  assert (Fc : found m c) by (unfold found; rewrite Hc; discriminate).
  assert (Eu : up_of m c = u0) by (unfold up_of; rewrite Hc; reflexivity).
  assert (Fu : found m u0) by (unfold found; rewrite Hu; discriminate).
  assert (Ouc : within m u0 c = false) by (rewrite <- Eu; apply up_not_within; assumption).
  assert (Nuc : u0 <> c) by (intro E; rewrite E, within_refl in Ouc; discriminate).
  assert (Ocy : within m c y = false).
  { destruct (within m c y) eqn:E; [| reflexivity]. exfalso. apply Nyc. apply (within_antisym m y c T Fy Wy E). }
  assert (Ouy : within m u0 y = false).
  { destruct (within m u0 y) eqn:E; [| reflexivity]. rewrite (within_trans m u0 y c T Fu E Wy) in Ouc. discriminate. }
  assert (WiK : forall z, found m z -> z <> c -> within K z y = within m z y)
    by (intros z Fz Nz; apply (kept_within m j c r p v h hu q key x s y z Kp Hc Kh Nc Hu AW TK Fy Nyc Fz Nz)).
  (* a group inside [y] is not the round, and its up is not the round *)
  assert (In_y : forall z, found m z -> within m z y = true -> z <> c /\ z <> u0).
  { intros z Fz Wz. split; intro E; subst z; [rewrite Wz in Ocy | rewrite Wz in Ouy]; discriminate. }
  assert (Up_y : forall z, found m z -> within m z y = true -> z <> y -> up_of m z <> c).
  { intros z Fz Wz Nz E. assert (Nz0 : z <> []) by (intro E0; subst z; apply Nc; rewrite <- E; unfold up_of; destruct T as (_ & Ru & _); exact Ru).
    rewrite (within_step m z y T Fz Nz0), (same_path_ne y z (fun E' => Nz (eq_sym E')))  in Wz. rewrite E, Ocy in Wz. discriminate. }
  unfold inside_kept. split; [| split; [| split; [| split]]].
  - (* tasks *)
    match goal with |- Permutation ?a ?b => enough (Eq : a = b) by (rewrite Eq; reflexivity) end. rewrite Kt, filter_app.
    rewrite (filter_none_false _ (woken (awaiting m) c (Ok v) None)).
    2: { intros w Hw. rewrite (woken_group m c (Ok v) None w Wp Hw ltac:(rewrite Hc; discriminate)), Eu, (WiK u0 Fu Nuc). exact Ouy. }
    cbn [app]. rewrite filter_map_swap.
    rewrite (filter_ext_in (fun w => within K (group_of (rehome_task c u0 w)) y) (fun w => within m (group_of w) y)).
    2: { intros w Hw. assert (Fw : found m (group_of w)) by (apply (tasks_in m w W); eapply in_without_in; exact Hw).
         unfold rehome_task, into. cbn [group_of moved]. destruct (same_path (group_of w) c) eqn:E.
         - apply same_path_true in E. rewrite E, (WiK u0 Fu Nuc), Ouy, Ocy. reflexivity.
         - apply WiK; [exact Fw | intro E'; rewrite E', same_path_refl in E; discriminate]. }
    rewrite map_id_in.
    2: { intros w Hw. apply filter_In in Hw as [Hw Ww]. apply rehome_task_same.
         apply (proj1 (In_y _ (tasks_in m w W (in_without_in _ _ _ Hw)) Ww)). }
    apply (filter_without_out _ _ j u Hj). rewrite Gu. exact Ocy.
  - (* groups strictly inside *)
    apply NoDup_Permutation; [apply NoDup_filter, (NoDup_map_inv gid), NmK | apply NoDup_filter, (NoDup_map_inv gid), Nm |].
    intro h'. rewrite !filter_In. split.
    + intros [Hin Hs]. pose proof (find_group_in K h' NmK Hin) as Eh. rewrite Kf in Eh.
      destruct (same_path (gid h') c) eqn:E1; [discriminate |]. assert (N1 : gid h' <> c) by (intro E; rewrite E, same_path_refl in E1; discriminate).
      destruct (same_path (gid h') u0) eqn:E2.
      * exfalso. apply same_path_true in E2. apply strictly_iff in Hs as [Hw _]. rewrite E2, (WiK u0 Fu Nuc), Ouy in Hw. discriminate.
      * destruct (find_group m (gid h')) as [h0 |] eqn:E0; [| discriminate]. cbn in Eh. injection Eh as Eh.
        assert (F0 : found m (gid h')) by (unfold found; rewrite E0; discriminate).
        unfold strictly in Hs |- *. rewrite (WiK _ F0 N1) in Hs. apply andb_true_iff in Hs as [Ws Ns].
        apply find_group_some in E0 as [In0 G0].
        assert (Up0 : up h0 <> c).
        { intro E. apply (Up_y (gid h') F0 Ws). { intro E'; rewrite E', same_path_refl in Ns; discriminate. }
          unfold up_of. rewrite <- G0, (find_group_in m h0 Nm In0). exact E. }
        rewrite reup_same in Eh by exact Up0. subst h'. split; [exact In0 |]. rewrite Ws, Ns. reflexivity.
    + intros [Hin Hs]. assert (F0 : found m (gid h')) by (apply group_found; assumption).
      apply strictly_iff in Hs as [Ws Ns'].
      destruct (In_y _ F0 Ws) as [N1 N2].
      assert (Up0 : up h' <> c).
      { intro E. apply (Up_y (gid h') F0 Ws Ns'). unfold up_of. rewrite (find_group_in m h' Nm Hin). exact E. }
      split.
      * assert (EK : find_group K (gid h') = Some h').
        { rewrite Kf, (same_path_ne _ _ N1), (same_path_ne _ _ N2), (find_group_in m h' Nm Hin). cbn [option_map].
          rewrite reup_same by exact Up0. reflexivity. }
        apply find_group_some in EK as [EK _]. exact EK.
      * unfold strictly. rewrite (WiK _ F0 N1), Ws, (same_path_ne _ _ Ns'). reflexivity.
  - (* waiters strictly inside *)
    match goal with |- Permutation ?a ?b => enough (Eq : a = b) by (rewrite Eq; reflexivity) end. rewrite Kw. unfold unwaited. rewrite filter_filter_and, filter_map_swap.
    transitivity (map (rehome_waiter c u0) (filter (fun e => strictly m (fst (fst e)) y) (awaiting m))).
    { f_equal. apply filter_ext_in. intros [[a0 k0] w0] He. cbn [fst snd rehome_waiter rehome_item]. assert (Fa : found m a0) by (apply (Wl _ He)).
         destruct (same_path a0 c) eqn:E.
         - apply same_path_true in E. subst a0. unfold strictly. rewrite Ocy. reflexivity.
         - cbn [fst snd rehome_waiter rehome_item]. unfold strictly. rewrite (WiK a0 Fa ltac:(intro E'; rewrite E', same_path_refl in E; discriminate)). reflexivity. }
    apply map_id_in. intros [[a0 k0] w0] He. apply filter_In in He as [He Hs]. cbn [fst snd] in Hs.
    assert (Fa : found m a0) by (apply (Wl _ He)). apply strictly_iff in Hs as [Ws Ns].
    unfold rehome_waiter. rewrite rehome_task_same; [reflexivity |].
    pose proof (waiter_up m ((a0, k0), w0) a0 Wp He eq_refl Fa) as Ew. cbn [snd] in Ew. rewrite Ew. apply (Up_y a0 Fa Ws Ns).
  - (* items inside *)
    match goal with |- Permutation ?a ?b => enough (Eq : a = b) by (rewrite Eq; reflexivity) end. rewrite Ki, filter_map_swap.
    transitivity (map (rehome_item c u0) (filter (fun e => within m (fst (fst e)) y) (items m))).
    { f_equal. apply filter_ext_in. intros [[a0 s0] w0] He. cbn [fst snd rehome_waiter rehome_item]. destruct G as [_ Gi]. destruct (Gi _ He) as [Fa _]. cbn [fst snd] in Fa. unfold into.
         destruct (same_path a0 c) eqn:E.
         - apply same_path_true in E. subst a0. rewrite (WiK u0 Fu Nuc), Ouy, Ocy. reflexivity.
         - apply WiK; [exact Fa | intro E'; rewrite E', same_path_refl in E; discriminate]. }
    apply map_id_in. intros [[a0 s0] w0] He. apply filter_In in He as [He Wa]. cbn [fst snd] in Wa.
    destruct G as [_ Gi]. destruct (Gi _ He) as [Fa _]. cbn [fst snd] in Fa.
    destruct (In_y a0 Fa Wa) as [N1 _]. unfold rehome_item, into. rewrite (same_path_ne _ _ N1).
    rewrite rehome_task_same; [reflexivity |]. pose proof (Sh _ He) as Es. cbn [fst snd] in Es. rewrite <- Es. exact N1.
  - (* asides strictly inside *)
    match goal with |- Permutation ?a ?b => enough (Eq : a = b) by (rewrite Eq; reflexivity) end. rewrite Kx, filter_filter_and. apply filter_ext_in. intros e He.
    assert (Fe : found m (trial_of e)) by (destruct (proj1 Al e He) as (h1 & Eh1 & _); unfold found; rewrite Eh1; discriminate).
    destruct (same_path (trial_of e) c) eqn:E; cbn [negb andb].
    + apply same_path_true in E. unfold strictly. rewrite E, Ocy. reflexivity.
    + unfold strictly. rewrite (WiK _ Fe ltac:(intro E'; rewrite E', same_path_refl in E; discriminate)). reflexivity.
Qed.

(* ------------------------------------------------------------ a group's step inside a round kept *)

Local Abbreviation reads_kept := (DiamondGroups.reads_kept improve).
Local Abbreviation group_after_reads := (DiamondGroups.group_after_reads improve final whole cells_of shape_of rule declare laws kept).

(* A read takes only the layers that hold the fact. *)
Lemma held_in_holding n l f :
  held_in improve n l f = held_in improve n (filter (fun y => match find (layer_of n y) f with Some _ => true | None => false end) l) f.
Proof.
  unfold held_in. induction l as [| y l IH]; [reflexivity |]. cbn [map fold_right filter].
  destruct (find (layer_of n y) f) eqn:E; cbn [map fold_right]; rewrite ?E, <- ?IH; reflexivity.
Qed.

(* Two reads alike: the same layers hold the fact, alike. *)
Lemma held_in_alike n n1 l l1 f :
  filter (fun y => match find (layer_of n1 y) f with Some _ => true | None => false end) l1 =
  filter (fun y => match find (layer_of n y) f with Some _ => true | None => false end) l ->
  (forall z, In z l -> find (layer_of n z) f <> None -> find (layer_of n1 z) f = find (layer_of n z) f) ->
  held_in improve n1 l1 f = held_in improve n l f.
Proof.
  intros E L. rewrite (held_in_holding n1), (held_in_holding n), E. apply held_in_layers. intros z Hz.
  apply filter_In in Hz as [Hz Hh]. apply L; [exact Hz |]. destruct (find (layer_of n z) f); [discriminate | discriminate Hh].
Qed.

Lemma find_filter {A} (p r : A -> bool) l : List.find p (filter r l) = List.find (fun a => r a && p a) l.
Proof. induction l as [| a l IH]; cbn; [reflexivity |]. destruct (r a); cbn; [destruct (p a) |]; [reflexivity | exact IH | exact IH]. Qed.

(* The line to a frame without a group seen through on it. *)
Lemma upto_frame_without n n1 c l :
  through n c = true -> (forall z, z <> c -> through n1 z = through n z) ->
  upto_frame n1 (filter (fun z => negb (same_path z c)) l) = filter (fun z => negb (same_path z c)) (upto_frame n l).
Proof.
  intros Tc Th. induction l as [| a l IH]; [reflexivity |].
  destruct (list_eq_dec Nat.eq_dec a c) as [-> | N].
  - cbn [filter upto_frame]. rewrite same_path_refl, Tc. cbn [negb filter]. rewrite same_path_refl. cbn [negb]. exact IH.
  - cbn [filter upto_frame]. rewrite (same_path_ne a c N). cbn [negb upto_frame]. rewrite (Th a N).
    destruct (through n a); cbn [filter]; rewrite (same_path_ne a c N); cbn [negb]; [rewrite IH |]; reflexivity.
Qed.

(* A round kept leaves what a settled group strictly inside it reads: the
   group's home is inside the round and is not the round
   (`task_off_line`), so the round is seen through between them and holds
   none of the facts the group may wait on (`layer_irrelevant`); a layer
   that holds such a fact holds one made inside the home (`layers_home`),
   so a read that took the round as the round around takes the next one
   alike. *)
Lemma kept_reads_inside m j u c v pp hc hu q key x s g :
  let K := do_edit m j (Kept c (Ok v) pp v) in
  reached m -> reached K -> nth_error (tasks m) j = Some u -> step_task m j u <> None -> group_of u = c ->
  find_group m c = Some hc -> kind hc = Round q key x s -> c <> [] -> find_group m (up hc) = Some hu ->
  (forall f w, find (layer hc) f = Some w -> joins_well (answered m j c (Ok v) pp) (up hc) hu f w) ->
  found m g -> within m c g = false -> within m g c = true ->
  reads_kept m K g.
Proof.
  intros K R RK Hj St Gu Hc Kh Nc Hu AW Fg Ocg Ogc.
  destruct (gctx m R) as (W & Ps & _ & Lh & Tr & _ & Rt & Sh). destruct (gctx_rounds m R) as (Sb & _ & Lw).
  pose proof (reached_owned_in_try improve final whole cells_of shape_of rule declare m R) as Ot.
  destruct (gctx K RK) as (WK & _). pose proof WK as (TK & NmK & _).
  pose proof W as (T & Nm & One & _ & _ & Wp & _ & Wl & _ & G & _).
  pose proof (wf_keepable m W) as Kp.
  destruct (kept_fields m j c (Ok v) pp v hc hu q key x s Kp Hc Kh Nc Hu AW) as (Kt & Kw & Ki & Kx & Kv & L & FL & Kf).
  fold K in Kt, Kw, Ki, Kx, Kv, Kf.
  pose proof Hc as Hc'. apply find_group_some in Hc' as [Inc Gc].
  assert (Fc : found m c) by (unfold found; rewrite Hc; discriminate).
  set (u0 := up hc) in *.
  assert (Eu : up_of m c = u0) by (unfold up_of; rewrite Hc; reflexivity).
  assert (Fu : found m u0) by (unfold found; rewrite Hu; discriminate).
  assert (Wi : forall y a, found m y -> y <> c -> found m a -> a <> c -> within K y a = within m y a)
    by (intros y a Fy Ny Fa Na; apply (kept_within m j c (Ok v) pp v hc hu q key x s a y Kp Hc Kh Nc Hu AW TK Fa Na Fy Ny)).
  assert (ChK : forall y, found m y -> y <> c -> chain K y = filter (fun z => negb (same_path z c)) (chain m y))
    by (intros y Fy Ny; apply (chain_kept m j c (Ok v) pp v hc hu q key x s y Kp Hc Kh Nc Hu AW TK Fy Ny)).
  assert (KdK : forall z, z <> c -> kind_of K z = kind_of m z)
    by (intros z Nz; apply (kind_kept m j c (Ok v) pp v hc hu q key x s z Kp Hc Kh Nc Hu AW Nz)).
  assert (ThK : forall z, z <> c -> through K z = through m z) by (intros z Nz; unfold through; rewrite (KdK z Nz); reflexivity).
  assert (Kc : kind_of m c = Round q key x s) by (unfold kind_of; rewrite Hc; exact Kh).
  assert (Thc : through m c = true) by (unfold through; rewrite Kc; reflexivity).
  set (F := home m g).
  assert (OutF : within m c F = false) by (rewrite <- Gu; apply (task_off_line m g j u W Sb Fg Hj St); rewrite Gu; exact Ocg).
  assert (gF : within m g F = true) by (apply within_iff; apply home_in).
  assert (FF : found m F) by (apply (chain_found m g F T Fg (home_in m g))).
  assert (Fin : within m F c = true).
  { destruct (comparable_within m g F c T Fg gF Ogc) as [E | E]; [exact E | rewrite E in OutF; discriminate]. }
  assert (Ngc : g <> c) by (intro E; rewrite E, within_refl in Ocg; discriminate).
  assert (Ng0 : g <> []).
  { intro E. rewrite E in Ogc. apply within_iff in Ogc. rewrite (chain_root m T) in Ogc. destruct Ogc as [E' | []]. apply Nc. symmetry. exact E'. }
  assert (Wuc : within m c u0 = true) by (rewrite (within_step m c u0 T Fc Nc), Eu, within_refl, orb_true_r; reflexivity).
  assert (Ouc : within m u0 c = false) by (rewrite <- Eu; apply up_not_within; assumption).
  assert (Nu0c : u0 <> c) by (intro E; rewrite E, within_refl in Ouc; discriminate).
  assert (Ou0g : within m u0 g = false).
  { destruct (within m u0 g) eqn:E; [| reflexivity]. rewrite (within_trans m c u0 g T Fc Wuc E) in Ocg. discriminate. }
  assert (Nu0 : u0 <> []).
  { intro E. destruct (sees_under m Ps hc Inc ltac:(rewrite Gc; exact Nc) E) as [q' Kq]. rewrite Kh in Kq. discriminate. }
  assert (InC : forall y, found m y -> within m y g = true -> within m y c = true /\ y <> c /\ y <> u0).
  { intros y Fy Wy. assert (Wyc : within m y c = true) by (apply (within_trans m y g c T Fy Wy Ogc)).
    split; [exact Wyc | split].
    - intro E. rewrite E, Ocg in Wy. discriminate.
    - intro E. rewrite E, Ouc in Wyc. discriminate. }
  set (HU := Group (gid hu) (up hu) (kind hu) L (made hc ++ made hu) (main hu) (ends hu) (frozen hu)).
  assert (FKy : forall y, y <> c -> find_group K y = if same_path y u0 then Some HU else option_map (reup c u0) (find_group m y))
    by (intros y Ny; rewrite Kf, (same_path_ne y c Ny); reflexivity).
  assert (HuK : find_group K u0 = Some HU) by (rewrite (FKy u0 Nu0c), same_path_refl; reflexivity).
  (* the round's layer holds no fact the group may wait on, and the round makes no cell made in the home *)
  assert (Lc : forall f, relevant m F f = true -> find (layer hc) f = None).
  { intros f Rf. destruct (find (layer hc) f) as [w |] eqn:Ef; [| reflexivity]. exfalso.
    rewrite (layer_irrelevant m hc f w F W Tr Lw Ot Inc ltac:(rewrite Gc; exact Nc) Ef ltac:(rewrite Gc; exact OutF)) in Rf. discriminate. }
  assert (Mc : forall f c', fact_of_code f = Made c' -> made_inside m F f = true -> ~ In c' (made hc)).
  { intros f c' Ec Mi Hm. unfold made_inside in Mi. rewrite Ec in Mi. apply existsb_exists in Mi as [h2 [Hin2 Hp2]].
    apply andb_true_iff in Hp2 as [Wh2 C2]. apply existsb_eqb_in in C2.
    pose proof (One c' hc h2 Inc Hin2 Hm C2) as Eq. rewrite <- Eq, Gc, OutF in Wh2. discriminate. }
  (* what is made inside a group other than the round is as it was *)
  assert (MI : forall z f, found m z -> z <> c -> made_inside K z f = made_inside m z f).
  { intros z f Fz Nz.
    assert (MkU : forall h0, (h0 = hc \/ h0 = hu) -> makes h0 f = true -> makes HU f = true).
    { intros h0 Eh M. unfold makes in M |- *. destruct (fact_of_code f) as [b n | c'].
      - destruct Eh as [-> | ->]; [rewrite Kh in M; discriminate | exact M].
      - cbn [made HU]. rewrite existsb_app. destruct Eh as [-> | ->]; rewrite M; [reflexivity | apply orb_true_r]. }
    assert (Wuz : within m c z = true -> within K u0 z = true).
    { intro Wcz. rewrite (Wi u0 z Fu Nu0c Fz Nz). rewrite (within_step m c z T Fc Nc), Eu in Wcz.
      rewrite (same_path_ne z c Nz) in Wcz. exact Wcz. }
    destruct (made_inside m z f) eqn:E0, (made_inside K z f) eqn:E1; try reflexivity; exfalso.
    - destruct (made_inside_maker m z f E0) as (h & Inh & Wh & Mh).
      assert (Eh : find_group m (gid h) = Some h) by (apply find_group_in; assumption).
      assert (Fh : found m (gid h)) by (apply (group_found m h Nm Inh)).
      enough (Y : made_inside K z f = true) by congruence.
      destruct (list_eq_dec Nat.eq_dec (gid h) c) as [Ehc | Nhc].
      + rewrite Ehc, Hc in Eh. injection Eh as <-. rewrite Gc in Wh.
        apply (made_inside_of_maker K z u0 HU f HuK (Wuz Wh)). apply (MkU hc (or_introl eq_refl) Mh).
      + destruct (list_eq_dec Nat.eq_dec (gid h) u0) as [Ehu | Nhu].
        * rewrite Ehu, Hu in Eh. injection Eh as <-. rewrite Ehu in Wh.
          apply (made_inside_of_maker K z u0 HU f HuK); [rewrite (Wi u0 z Fu Nu0c Fz Nz); exact Wh | apply (MkU hu (or_intror eq_refl) Mh)].
        * apply (made_inside_of_maker K z (gid h) (reup c u0 h) f).
          -- rewrite (FKy (gid h) Nhc), (same_path_ne _ _ Nhu), Eh. reflexivity.
          -- rewrite (Wi (gid h) z Fh Nhc Fz Nz). exact Wh.
          -- exact Mh.
    - destruct (made_inside_maker K z f E1) as (h & Inh & Wh & Mh).
      assert (Eh : find_group K (gid h) = Some h) by (apply find_group_in; assumption).
      enough (Y : made_inside m z f = true) by congruence.
      assert (Nhc : gid h <> c) by (intro E; rewrite Kf, E, same_path_refl in Eh; discriminate).
      rewrite (FKy (gid h) Nhc) in Eh. destruct (same_path (gid h) u0) eqn:Ehu.
      + injection Eh as <-. apply same_path_true in Ehu. rewrite Ehu in Wh. rewrite (Wi u0 z Fu Nu0c Fz Nz) in Wh.
        unfold makes in Mh. destruct (fact_of_code f) as [b n | c'] eqn:Ef.
        * apply (made_inside_of_maker m z u0 hu f Hu Wh). unfold makes. rewrite Ef. exact Mh.
        * cbn [made HU] in Mh. rewrite existsb_app in Mh. apply orb_true_iff in Mh as [Mh | Mh].
          -- apply (made_inside_of_maker m z c hc f Hc (within_trans m c u0 z T Fc Wuc Wh)). unfold makes. rewrite Ef. exact Mh.
          -- apply (made_inside_of_maker m z u0 hu f Hu Wh). unfold makes. rewrite Ef. exact Mh.
      + destruct (find_group m (gid h)) as [h0 |] eqn:Eh0; [| discriminate]. injection Eh as Eh.
        assert (Fh : found m (gid h)) by (unfold found; rewrite Eh0; discriminate).
        apply (made_inside_of_maker m z (gid h) h0 f Eh0); [rewrite <- (Wi (gid h) z Fh Nhc Fz Nz); exact Wh |].
        rewrite <- Eh in Mh. exact Mh. }
  (* the frame and the attempt of a group other than the round *)
  assert (FrK : forall y, found m y -> y <> c -> frame_of K y = frame_of m y).
  { intros y Fy Ny. unfold frame_of. rewrite (ChK y Fy Ny), filter_filter_and. f_equal. apply filter_ext. intro z.
    destruct (list_eq_dec Nat.eq_dec z c) as [-> | N]; [rewrite same_path_refl, Thc; reflexivity |].
    rewrite (same_path_ne z c N), (ThK z N). reflexivity. }
  assert (AtK : forall y, found m y -> y <> c -> attempt_of K y = attempt_of m y).
  { intros y Fy Ny. unfold attempt_of. rewrite (ChK y Fy Ny), filter_filter_and. f_equal. apply filter_ext. intro z.
    destruct (list_eq_dec Nat.eq_dec z c) as [-> | N]; [rewrite same_path_refl, Kc; reflexivity |].
    rewrite (same_path_ne z c N), (KdK z N). reflexivity. }
  assert (FrN : forall y, found m y -> frame_of m y <> c).
  { intros y Fy E. pose proof (frame_not_through m y T (through_root m Rt) Fy) as Nt. rewrite E, Thc in Nt. discriminate. }
  (* cells along a way without the round *)
  assert (MoK : forall z, z <> c -> made_of K z = if same_path z u0 then made hc ++ made hu else made_of m z).
  { intros z Nz. unfold made_of. rewrite (FKy z Nz). destruct (same_path z u0); [reflexivity |]. destruct (find_group m z); reflexivity. }
  assert (Line : forall l c', ~ In c' (made hc) ->
     existsb (fun z => existsb (Nat.eqb c') (made_of K z)) (filter (fun z => negb (same_path z c)) l) =
     existsb (fun z => existsb (Nat.eqb c') (made_of m z)) l).
  { intros l c' Nm'. assert (Ec : existsb (Nat.eqb c') (made hc) = false).
    { apply not_true_iff_false. intro E. apply existsb_eqb_in in E. contradiction. }
    induction l as [| a l IH]; [reflexivity |]. cbn [filter existsb].
    destruct (list_eq_dec Nat.eq_dec a c) as [-> | N].
    - rewrite same_path_refl. cbn [negb]. rewrite IH. unfold made_of at 2. rewrite Hc, Ec. reflexivity.
    - rewrite (same_path_ne a c N). cbn [negb existsb]. rewrite IH, (MoK a N). f_equal.
      destruct (same_path a u0) eqn:E; [| reflexivity]. apply same_path_true in E. rewrite E. unfold made_of. rewrite Hu, existsb_app, Ec. reflexivity. }
  split.
  - (* the groups strictly inside *)
    intros y Fy Sy. apply strictly_iff in Sy as [Wy Nyg]. destruct (InC y Fy Wy) as (_ & Nyc & Nyu).
    rewrite (FKy y Nyc), (same_path_ne y u0 Nyu). destruct (find_group m y) as [hy |] eqn:Ey; [| reflexivity]. cbn [option_map].
    rewrite reup_same; [reflexivity |]. intro E.
    assert (Ny0 : y <> []) by (apply (within_root_found m g y T Fg Ng0 Wy)).
    rewrite (within_step m y g T Fy Ny0), (same_path_ne g y (fun E' => Nyg (eq_sym E'))) in Wy. cbn [orb] in Wy.
    unfold up_of in Wy. rewrite Ey, E, Ocg in Wy. discriminate.
  - (* the group itself, hung where the round hung *)
    intros h0 Hg0. destruct (InC g Fg (within_refl m g)) as (_ & _ & Ngu).
    exists (reup c u0 h0). rewrite (FKy g Ngc), (same_path_ne g u0 Ngu), Hg0. cbn [option_map].
    split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [reflexivity |]]]].
    cbn [up reup]. unfold into. destruct (same_path (up h0) c); [intro E0; exfalso; exact (Nu0 E0) | exact (fun E0 => E0)].
  - (* nothing new inside *)
    intros y FyK Wy. unfold found in FyK. rewrite Kf in FyK. destruct (same_path y c) eqn:E1; [contradiction |].
    assert (Ny : y <> c) by (intro E; rewrite E, same_path_refl in E1; discriminate).
    assert (Fy : found m y).
    { destruct (same_path y u0) eqn:E2; [apply same_path_true in E2; rewrite E2; exact Fu |].
      destruct (find_group m y) eqn:E; [unfold found; rewrite E; discriminate | contradiction]. }
    split; [exact Fy |]. rewrite <- (Wi y g Fy Ny Fg Ngc). exact Wy.
  - intros y a Fy Wy Fa Wa. destruct (InC y Fy Wy) as (_ & Ny & _). destruct (InC a Fa Wa) as (_ & Na & _).
    apply Wi; assumption.
  - intros y Fy Wy. destruct (InC y Fy Wy) as (_ & Ny & _).
    split; [apply FrK; assumption | split; [apply AtK; assumption | apply KdK, FrN, Fy]].
  - (* the tasks inside *)
    rewrite Kt, filter_app.
    rewrite (filter_none_in _ (woken _ _ _ _)).
    2: { intros t0 Ht0. rewrite (woken_group m c (Ok v) None t0 Wp Ht0 Fc), Eu, (Wi u0 g Fu Nu0c Fg Ngc). exact Ou0g. }
    cbn [app]. rewrite filter_map_swap.
    rewrite (filter_ext_in (fun t0 => within K (group_of (rehome_task c u0 t0)) g) (fun t0 => within m (group_of t0) g)).
    2: { intros t0 Ht0. unfold rehome_task. cbn [group_of moved]. unfold into.
         assert (Ft0 : found m (group_of t0)) by (apply (tasks_in m t0 W); eapply in_without_in; exact Ht0).
         destruct (same_path (group_of t0) c) eqn:E.
         - apply same_path_true in E. rewrite E, (Wi u0 g Fu Nu0c Fg Ngc), Ou0g, Ocg. reflexivity.
         - apply Wi; [exact Ft0 | intro E'; rewrite E', same_path_refl in E; discriminate | exact Fg | exact Ngc]. }
    rewrite (filter_without_out _ (tasks m) j u Hj) by (rewrite Gu; exact Ocg).
    rewrite map_id_in; [apply Permutation_refl |].
    intros t0 Ht0. apply filter_In in Ht0 as [_ Ht0]. apply rehome_task_same. intro E. rewrite E, Ocg in Ht0. discriminate.
  - (* the items inside *)
    rewrite Ki, filter_map_swap.
    rewrite (filter_ext_in (fun e => within K (fst (fst (rehome_item c u0 e))) g) (fun e => within m (fst (fst e)) g)).
    2: { intros [[a0 s0] t0] He. unfold rehome_item, into. cbn [fst].
         assert (Fa : found m a0) by (destruct G as [_ Gi]; apply (proj1 (Gi _ He))).
         destruct (same_path a0 c) eqn:E.
         - apply same_path_true in E. rewrite E, (Wi u0 g Fu Nu0c Fg Ngc), Ou0g, Ocg. reflexivity.
         - apply Wi; [exact Fa | intro E'; rewrite E', same_path_refl in E; discriminate | exact Fg | exact Ngc]. }
    rewrite map_id_in; [apply Permutation_refl |].
    intros [[a0 s0] t0] He. apply filter_In in He as [He Pe]. cbn [fst] in Pe. unfold rehome_item, into.
    assert (Na : a0 <> c) by (intro E; rewrite E, Ocg in Pe; discriminate).
    rewrite (same_path_ne a0 c Na), rehome_task_same; [reflexivity |]. pose proof (Sh _ He) as E2. cbn in E2. rewrite <- E2. exact Na.
  - (* what is made inside the home, and around it *)
    intros z f Fz Rz _. apply MI; [exact Fz |]. destruct Rz as [Wz | [_ Tz]].
    + apply (InC z Fz Wz).
    + intro E. rewrite E, Thc in Tz. discriminate.
  - intros b E. unfold gone in *. rewrite Kv. exact E.
  - intros f b n _ _. unfold gone. rewrite Kv. reflexivity.
  - (* what a task inside sees *)
    intros y f Fy Wy Rf. destruct (InC y Fy Wy) as (Wyc & Nyc & _).
    assert (LB : forall z, z <> c -> find (layer_of K z) f = find (layer_of m z) f).
    { intros z Nz. unfold layer_of. rewrite (FKy z Nz). destruct (same_path z u0) eqn:E.
      - apply same_path_true in E. rewrite E, Hu. cbn [layer HU]. rewrite FL. unfold DiamondGroups.merged. rewrite (Lc f Rf). reflexivity.
      - destruct (find_group m z); reflexivity. }
    assert (PC : forall z w, In z (chain m y) -> z <> c -> find (layer_of m z) f = Some w ->
               (match round_around K z with Some r => made_inside K r f | None => true end) =
               (match round_around m z with Some r => made_inside m r f | None => true end)).
    { intros z w Hz Nz Ez.
      assert (Fz : found m z) by (apply (chain_found m y z T Fy Hz)).
      assert (RKz : round_around K z = List.find (is_round m) (filter (fun r => negb (same_path r c)) (chain m z))).
      { unfold round_around. rewrite (ChK z Fz Nz), !find_filter. apply find_ext_in. intros r _.
        destruct (list_eq_dec Nat.eq_dec r c) as [-> | N]; [rewrite same_path_refl; reflexivity |].
        rewrite (same_path_ne r c N). unfold is_round. rewrite (KdK r N). reflexivity. }
      rewrite RKz. unfold round_around. destruct (within m z c) eqn:Wzc.
      - (* inside the round: the layer holds a fact made inside the home *)
        assert (Nz0 : z <> []).
        { intro E. rewrite E in Wzc. apply within_iff in Wzc. rewrite (chain_root m T) in Wzc. destruct Wzc as [E' | []]. apply Nc. symmetry. exact E'. }
        assert (Mf : made_inside m F f = true).
        { destruct (find_group m z) as [hz |] eqn:Ez'; [| unfold found in Fz; contradiction].
          pose proof Ez' as Ez''. apply find_group_some in Ez'' as [Inz Gz].
          assert (Lz : find (layer hz) f = Some w) by (unfold layer_of in Ez; rewrite Ez' in Ez; exact Ez).
          pose proof (Lh hz f w Inz ltac:(rewrite Gz; exact Nz0) Lz) as Mh.
          unfold relevant in Rf. destruct (made_inside m F f) eqn:E; [reflexivity |].
          rewrite (relevant_off_made improve m (frame_of m (gid hz)) f W Tr) in Mh; [discriminate |].
          change (made_inside m (home m g) f) with (made_inside m F f) in Rf. rewrite E in Rf. exact Rf. }
        destruct (chain_inside m c hc z T Hc Nc Fz Wzc) as (l & El & Cc & Nl & _). fold u0 in Cc.
        rewrite El, Cc, filter_app, !find_first_app. cbn [filter List.find]. rewrite same_path_refl. cbn [negb].
        assert (Ic : is_round m c = true) by (unfold is_round; rewrite Kc; reflexivity). rewrite Ic.
        rewrite (filter_none_true _ l) by (intros r Hr; rewrite (same_path_ne r c); [reflexivity | intro E; rewrite E in Hr; exact (Nl Hr)]).
        rewrite (filter_none_true _ (chain m u0)).
        2: { intros r Hr. rewrite (same_path_ne r c); [reflexivity |]. intro E. rewrite E in Hr. apply within_iff in Hr. rewrite Hr in Ouc. discriminate. }
        destruct (List.find (is_round m) l) as [r |] eqn:Er.
        + apply find_some in Er as [Hr _]. apply MI; [| intro E; rewrite E in Hr; exact (Nl Hr)].
          apply (chain_found m z r T Fz). rewrite El. apply in_or_app. left. exact Hr.
        + rewrite (made_inside_mono m F c f T Nm Fin Mf).
          destruct (List.find (is_round m) (chain m u0)) as [r |] eqn:Er'; [| reflexivity].
          apply find_some in Er' as [Hr _].
          assert (Nr : r <> c) by (intro E; rewrite E in Hr; apply within_iff in Hr; rewrite Hr in Ouc; discriminate).
          rewrite (MI r f (chain_found m u0 r T Fu Hr) Nr). apply (made_inside_mono m F r f T Nm); [| exact Mf].
          apply (within_trans m F u0 r T FF); [apply (within_trans m F c u0 T FF Fin Wuc) | apply within_iff, Hr].
      - (* outside the round: its way out does not meet the round *)
        rewrite (filter_none_true _ (chain m z)).
        2: { intros r Hr. rewrite (same_path_ne r c); [reflexivity |]. intro E. rewrite E in Hr. apply within_iff in Hr. rewrite Hr in Wzc. discriminate. }
        destruct (List.find (is_round m) (chain m z)) as [r |] eqn:Er; [| reflexivity].
        apply find_some in Er as [Hr _]. apply MI; [apply (chain_found m z r T Fz Hr) |].
        intro E. rewrite E in Hr. apply within_iff in Hr. rewrite Hr in Wzc. discriminate. }
    unfold Machine.held. rewrite (ChK y Fy Nyc). apply held_in_alike.
    + rewrite !filter_filter_and. apply filter_ext_in. intros z Hz.
      destruct (list_eq_dec Nat.eq_dec z c) as [-> | N].
      * rewrite same_path_refl. unfold layer_of at 2. rewrite Hc, (Lc f Rf). rewrite andb_false_r. reflexivity.
      * rewrite (same_path_ne z c N), (LB z N). cbn [negb andb].
        destruct (find (layer_of m z) f) as [w |] eqn:Ez; [| rewrite !andb_false_r; reflexivity].
        rewrite (PC z w Hz N Ez). reflexivity.
    + intros z Hz Hh. apply filter_In in Hz as [Hz _]. apply LB. intro E. rewrite E in Hh. apply Hh.
      unfold layer_of. rewrite Hc. apply (Lc f Rf).
  - (* what a task inside tells *)
    intros y f Fy Wy Mf. destruct (InC y Fy Wy) as (_ & Nyc & _). unfold made_here. rewrite (FrK y Fy Nyc).
    destruct (fact_of_code f) as [b n | c'] eqn:Ef.
    + rewrite (KdK (frame_of m y) (FrN y Fy)). reflexivity.
    + unfold to_frame. rewrite (ChK y Fy Nyc), (upto_frame_without m K c _ Thc ThK). apply Line. apply (Mc f c' Ef (Mf c' eq_refl)).
  - intros y f c' Fy Wy Ef Mi. destruct (InC y Fy Wy) as (_ & Nyc & _). unfold made_around. rewrite Ef, (ChK y Fy Nyc).
    apply Line. apply (Mc f c' Ef Mi).
Qed.

(* The step of a group strictly inside a round, after the round is kept
   whole: settled still, and the same plan. *)
Lemma group_after_kept_inside m j u e c v pp g h p hc hu :
  reached m -> nth_error (tasks m) j = Some u -> decide m j u = Some e -> resolve m u e = Kept c (Ok v) pp v ->
  find_group m c = Some hc -> find_group m (up hc) = Some hu ->
  (forall f w, find (layer hc) f = Some w -> joins_well (answered m j c (Ok v) pp) (up hc) hu f w) ->
  find_group m g = Some h -> g <> [] -> settled m g = true -> plan_of m g h = Some p ->
  within m (group_of u) g = false -> within m g (group_of u) = true ->
  exists p1, plan_like m (do_edit m j (Kept c (Ok v) pp v)) p p1 /\
    does (do_edit m j (Kept c (Ok v) pp v)) (do_plan (do_edit m j (Kept c (Ok v) pp v)) g p1).
Proof.
  intros R Hj D Re Hc Hu AW Hg Ng Sg Pl Ou Ogu.
  destruct (kept_facts m j u e c (Ok v) pp v R Hj D Re) as (hc' & q & key & x & s & _ & Gu & _ & Hc' & Kh & _).
  rewrite Hc in Hc'. injection Hc' as <-.
  destruct (gctx m R) as (W & _ & X & _). pose proof W as (_ & Nm & _).
  assert (St : step_task m j u <> None) by (rewrite (step_decide improve final cells_of shape_of rule declare m j u Nm), D; cbn; discriminate).
  assert (R1 : reached (do_edit m j (Kept c (Ok v) pp v))) by (apply (reached_edit m j u e); assumption).
  assert (Nc : c <> []) by (rewrite <- Gu; apply X; eapply nth_error_In; exact Hj).
  assert (Fg : found m g) by (unfold found; rewrite Hg; discriminate).
  rewrite Gu in Ou, Ogu.
  apply (group_after_reads m _ g h p R R1); [| exact Hg | exact Ng | exact Sg | exact Pl].
  apply (kept_reads_inside m j u c v pp hc hu q key x s g R R1 Hj St Gu Hc Kh Nc Hu AW Fg Ou Ogu).
Qed.

(* ------------------------------------------------------------ a round kept inside another *)

(* Three values joined in either grouping give one value, where each
   inner join goes through. *)
Lemma merged_assoc c a b d :
  (forall a' b', a = Some a' -> b = Some b' -> improve c a' b' <> None) ->
  (forall b' d', b = Some b' -> d = Some d' -> improve c b' d' <> None) ->
  merged c (merged c a b) d = merged c a (merged c b d).
Proof.
  intros N1 N2. unfold DiamondGroups.merged. pose proof laws as (_ & _ & As).
  destruct a as [a' |], b as [b' |], d as [d' |]; cbn; try reflexivity.
  - specialize (N1 a' b' eq_refl eq_refl). specialize (N2 b' d' eq_refl eq_refl).
    destruct (improve c a' b') as [x |] eqn:Ex; [| contradiction]. destruct (improve c b' d') as [y |] eqn:Ey; [| contradiction].
    pose proof (As c a' b' d') as A. rewrite Ex, Ey in A. exact A.
  - destruct (improve c b' d'); reflexivity.
Qed.

Lemma into_away g n y : y <> g -> into g n y = y.
Proof. intro N. unfold into. rewrite (same_path_ne y g N). reflexivity. Qed.

(* A group kept into the group around, then that group kept into its
   own: as the group around kept first, then the inner group kept where
   it went. *)
Lemma into_under g k u y : g <> k -> u <> g -> into g u (into k u y) = into k u (into g k y).
Proof.
  intros Ngk Nug. destruct (list_eq_dec Nat.eq_dec y k) as [-> | N1].
  - rewrite into_own, (into_away g u u Nug), (into_away g k k (fun E => Ngk (eq_sym E))), into_own. reflexivity.
  - rewrite (into_away k u y N1). destruct (list_eq_dec Nat.eq_dec y g) as [-> | N2].
    + rewrite !into_own. reflexivity.
    + rewrite (into_away g u y N2), (into_away g k y N2), (into_away k u y N1). reflexivity.
Qed.

Lemma reup_under g k u h : g <> k -> u <> g -> reup g u (reup k u h) = reup k u (reup g k h).
Proof. intros. unfold reup. simpl. f_equal. apply into_under; assumption. Qed.

Lemma rehome_task_under g k u t : g <> k -> u <> g -> rehome_task g u (rehome_task k u t) = rehome_task k u (rehome_task g k t).
Proof. intros. unfold rehome_task, moved. simpl. f_equal. apply into_under; assumption. Qed.

Lemma rehome_waiter_under g k u e : g <> k -> u <> g -> rehome_waiter g u (rehome_waiter k u e) = rehome_waiter k u (rehome_waiter g k e).
Proof. intros. destruct e as [[a b] t]. unfold rehome_waiter. rewrite rehome_task_under by assumption. reflexivity. Qed.

Lemma rehome_item_under g k u e : g <> k -> u <> g -> rehome_item g u (rehome_item k u e) = rehome_item k u (rehome_item g k e).
Proof. intros. destruct e as [[a b] t]. unfold rehome_item. rewrite into_under, rehome_task_under by assumption. reflexivity. Qed.

Lemma woken_rehomed ws g n c r a : woken (map (rehome_waiter g n) ws) c r a = map (rehome_task g n) (woken ws c r a).
Proof.
  unfold woken. rewrite find_rehome_waiters.
  destruct (List.find (fun e => same_path (fst (fst e)) c) ws) as [[[a0 k0] t0] |]; [destruct a; reflexivity | reflexivity].
Qed.

(* Two groups kept, the first strictly inside the second but not right
   under it: each keep joins into a group of its own, and what each
   moves the other moves too. *)
Lemma kept_kept_nested_as m K1 K2 A B k1 hk1 hu1 v1 a1 ts1 ts1' k2 hk2 hu2 v2 a2 ts2 ts2' R :
  tree m -> waiter_in_parent m ->
  find_group m k1 = Some hk1 -> k1 <> [] -> find_group m (up hk1) = Some hu1 ->
  find_group m k2 = Some hk2 -> k2 <> [] -> find_group m (up hk2) = Some hu2 ->
  within m k1 k2 = true -> k1 <> k2 -> up hk1 <> k2 ->
  kept_as m K1 k1 hk1 hu1 v1 a1 ts1 -> kept_as m K2 k2 hk2 hu2 v2 a2 ts2 ->
  kept_as K2 A k1 hk1 (reup k2 (up hk2) hu1) v1 a1 ts1' -> kept_as K1 B k2 hk2 hu2 v2 a2 ts2' ->
  Permutation ts1' (woken (awaiting m) k2 (Ok v2) a2 ++ map (rehome_task k2 (up hk2)) R) ->
  Permutation ts2' (woken (awaiting m) k1 (Ok v1) a1 ++ map (rehome_task k1 (up hk1)) R) ->
  names_once A -> names_once B -> alike A B.
Proof.
  intros T Wp H1 N1 Hu1 H2 N2 Hu2 W12 N12 U12 KA1 KA2 KB1 KB2 PA PB NA NB.
  pose proof H1 as H1'. apply find_group_some in H1' as [In1 G1]. pose proof H2 as H2'. apply find_group_some in H2' as [In2 G2].
  assert (F1 : found m k1) by (unfold found; congruence). assert (F2 : found m k2) by (unfold found; congruence).
  assert (E1 : up_of m k1 = up hk1) by (unfold up_of; rewrite H1; reflexivity).
  assert (E2 : up_of m k2 = up hk2) by (unfold up_of; rewrite H2; reflexivity).
  assert (O2u : within m (up hk2) k2 = false) by (rewrite <- E2; apply up_not_within; assumption).
  assert (U21 : up hk2 <> k1) by (intro E; rewrite E, W12 in O2u; discriminate).
  assert (W1u : within m (up hk1) k2 = true) by (rewrite <- E1; apply within_up_of; assumption).
  assert (Nuu : up hk1 <> up hk2) by (intro E; rewrite E, O2u in W1u; discriminate).
  assert (Uu2 : up hu2 <> k1).
  { intro E. assert (Fu2 : found m (up hk2)) by (unfold found; congruence).
    destruct (list_eq_dec Nat.eq_dec (up hk2) []) as [E0 | N0].
    - pose proof T as (_ & Ru & _). unfold up_of in Ru. rewrite <- E0, Hu2 in Ru. rewrite Ru, E0 in E. apply N1. symmetry. exact E.
    - assert (W : within m (up hk2) k1 = true) by (rewrite (within_step m (up hk2) k1 T Fu2 N0); unfold up_of; rewrite Hu2, E, within_refl, orb_true_r; reflexivity).
      rewrite (within_trans m (up hk2) k1 k2 T Fu2 W W12) in O2u. discriminate. }
  pose proof KA1 as (K1t & K1w & K1i & K1x & K1v & L1 & FL1 & K1f).
  pose proof KA2 as (K2t & K2w & K2i & K2x & K2v & L2 & FL2 & K2f).
  destruct KB1 as (At & Aw & Ai & Ax & Av & LA & FLA & Af).
  destruct KB2 as (Bt & Bw & Bi & Bx & Bv & LB & FLB & Bf).
  assert (W1k : woken (awaiting K2) k1 (Ok v1) a1 = woken (awaiting m) k1 (Ok v1) a1)
    by (apply (woken_kept_as m K2 k2 hk2 hu2 v2 a2 ts2 k1 (Ok v1) a1 KA2 Wp F1 N12); rewrite E1; exact U12).
  assert (W2k : woken (awaiting K1) k2 (Ok v2) a2 = woken (awaiting m) k2 (Ok v2) a2)
    by (apply (woken_kept_as m K1 k1 hk1 hu1 v1 a1 ts1 k2 (Ok v2) a2 KA1 Wp F2 (fun E => N12 (eq_sym E))); rewrite E2; exact U21).
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite At, Bt, W1k, W2k.
    set (Wa := woken (awaiting m) k1 (Ok v1) a1) in *. set (Wb := woken (awaiting m) k2 (Ok v2) a2) in *.
    eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, PA |].
    eapply Permutation_trans; [| apply Permutation_app_head, Permutation_map, Permutation_sym, PB].
    rewrite !map_app.
    rewrite (map_id_in (rehome_task k1 (up hk1)) Wb).
    2: { intros y Hy. apply rehome_task_same. rewrite (woken_group m k2 (Ok v2) a2 y Wp Hy F2), E2. exact U21. }
    rewrite (map_id_in (rehome_task k2 (up hk2)) Wa).
    2: { intros y Hy. apply rehome_task_same. rewrite (woken_group m k1 (Ok v1) a1 y Wp Hy F1), E1. exact U12. }
    rewrite !map_map. rewrite (map_ext (fun x => rehome_task k1 (up hk1) (rehome_task k2 (up hk2) x)) (fun x => rehome_task k2 (up hk2) (rehome_task k1 (up hk1) x)))
      by (intro x; apply rehome_task_comm; congruence).
    rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
  - rewrite Aw, Bw, K2w, K1w. unfold unwaited.
    match goal with |- Permutation ?Lw ?Rw' =>
      assert (EL : Lw = map (fun e => rehome_waiter k1 (up hk1) (rehome_waiter k2 (up hk2) e))
                            (filter (fun e => negb (same_path (fst (fst e)) k2) && negb (same_path (fst (fst e)) k1)) (awaiting m)));
      [| assert (ER : Rw' = map (fun e => rehome_waiter k1 (up hk1) (rehome_waiter k2 (up hk2) e))
                                (filter (fun e => negb (same_path (fst (fst e)) k2) && negb (same_path (fst (fst e)) k1)) (awaiting m)));
         [| rewrite EL, ER; apply Permutation_refl]] end.
    + rewrite !filter_map_swap, filter_filter_and, map_map. f_equal. apply filter_ext. intros [[a0 b0] t0]. reflexivity.
    + rewrite !filter_map_swap, filter_filter_and, map_map. rewrite (map_ext _ (fun e => rehome_waiter k1 (up hk1) (rehome_waiter k2 (up hk2) e)))
        by (intro x; symmetry; apply rehome_waiter_comm; congruence).
      f_equal. apply filter_ext. intros [[a0 b0] t0]. simpl. apply andb_comm.
  - rewrite Ai, Bi, K2i, K1i. rewrite !map_map.
    rewrite (map_ext (fun x => rehome_item k1 (up hk1) (rehome_item k2 (up hk2) x)) (fun x => rehome_item k2 (up hk2) (rehome_item k1 (up hk1) x)))
      by (intro x; apply rehome_item_comm; congruence). apply Permutation_refl.
  - rewrite Ax, Bx, K2x, K1x. rewrite filter_comm2. apply up_to_refl, aside_alike_refl.
  - rewrite Av, Bv, K2v, K1v. apply Permutation_refl.
  - intro x. rewrite Af, Bf, K2f, K1f. cbn [reup gid up layer made kind main ends] in *.
    destruct (same_path x k1) eqn:Ek1.
    + apply same_path_true in Ek1. subst x. rewrite (same_path_ne k1 k2 N12), (same_path_ne k1 (up hk2) (fun E => U21 (eq_sym E))). exact Logic.I.
    + destruct (same_path x k2) eqn:Ek2.
      * apply same_path_true in Ek2. subst x. rewrite (same_path_ne k2 (up hk1) (fun E => U12 (eq_sym E))). exact Logic.I.
      * destruct (same_path x (up hk1)) eqn:Eu1.
        -- apply same_path_true in Eu1. subst x. rewrite (same_path_ne (up hk1) (up hk2) Nuu). cbn.
           unfold group_alike, layer_alike. cbn. repeat split; try reflexivity; try tauto.
           intro f. rewrite FLA, FL1. reflexivity.
        -- destruct (same_path x (up hk2)) eqn:Eu2.
           ++ apply same_path_true in Eu2. subst x. cbn. unfold reup. cbn [gid up kind layer made main ends]. rewrite (into_away k1 (up hk1) (up hu2) Uu2).
              unfold group_alike, layer_alike. cbn. repeat split; try reflexivity; try tauto.
              intro f. rewrite FLB, FL2. reflexivity.
           ++ destruct (find_group m x) as [h |]; [cbn [option_map]; rewrite reup_comm by congruence; apply opt_alike_refl | exact Logic.I].
Qed.

(* Two rounds kept, the first right under the second: in either order
   the first's layer and the second's join into the group around the
   second, and what each moves ends there. *)
Lemma kept_kept_under_as m K1 K2 A B k1 hk1 v1 a1 ts1 ts1' k2 hk2 hu2 v2 a2 ts2 ts2' R :
  tree m -> waiter_in_parent m ->
  find_group m k1 = Some hk1 -> k1 <> [] -> up hk1 = k2 ->
  find_group m k2 = Some hk2 -> k2 <> [] -> find_group m (up hk2) = Some hu2 ->
  kept_as m K1 k1 hk1 hk2 v1 a1 ts1 -> kept_as m K2 k2 hk2 hu2 v2 a2 ts2 ->
  (forall hb, find_group K2 (up hk2) = Some hb -> kept_as K2 A k1 (reup k2 (up hk2) hk1) hb v1 a1 ts1') ->
  (forall hb, find_group K1 k2 = Some hb -> kept_as K1 B k2 hb hu2 v2 a2 ts2') ->
  Permutation ts1' (woken (awaiting m) k2 (Ok v2) a2 ++ map (rehome_task k2 (up hk2)) R) ->
  Permutation ts2' (woken (awaiting m) k1 (Ok v1) a1 ++ map (rehome_task k1 k2) R) ->
  (forall f o a, find (layer hk2) f = Some o -> find (layer hk1) f = Some a -> improve f o a <> None) ->
  (forall f o a, find (layer hu2) f = Some o -> find (layer hk2) f = Some a -> improve f o a <> None) ->
  names_once A -> names_once B -> alike A B.
Proof.
  intros T Wp H1 N1 U1 H2 N2 Hu2 KA1 KA2 KB1 KB2 PA PB J1 J2 NA NB.
  pose proof H1 as H1'. apply find_group_some in H1' as [In1 G1]. pose proof H2 as H2'. apply find_group_some in H2' as [In2 G2].
  assert (F1 : found m k1) by (unfold found; congruence). assert (F2 : found m k2) by (unfold found; congruence).
  assert (E1 : up_of m k1 = k2) by (unfold up_of; rewrite H1; exact U1).
  assert (E2 : up_of m k2 = up hk2) by (unfold up_of; rewrite H2; reflexivity).
  assert (O1u : within m k2 k1 = false) by (rewrite <- E1; apply up_not_within; assumption).
  assert (N12 : k1 <> k2) by (intro E; rewrite E, within_refl in O1u; discriminate).
  assert (O2u : within m (up hk2) k2 = false) by (rewrite <- E2; apply up_not_within; assumption).
  assert (Nu2 : up hk2 <> k2) by (intro E; rewrite E, within_refl in O2u; discriminate).
  assert (W12 : within m k1 k2 = true) by (rewrite (within_step m k1 k2 T F1 N1), E1, within_refl, orb_true_r; reflexivity).
  assert (U21 : up hk2 <> k1).
  { intro E. assert (W : within m (up hk2) k2 = true) by (rewrite E; exact W12). rewrite W in O2u. discriminate. }
  pose proof KA1 as (K1t & K1w & K1i & K1x & K1v & L1 & FL1 & K1f).
  pose proof KA2 as (K2t & K2w & K2i & K2x & K2v & L2 & FL2 & K2f).
  rewrite U1 in K1t, K1w, K1i, K1f.
  set (hb2 := Group (gid hu2) (up hu2) (kind hu2) L2 (made hk2 ++ made hu2) (main hu2) (ends hu2) (frozen hu2)).
  assert (Hb2 : find_group K2 (up hk2) = Some hb2) by (rewrite K2f, (same_path_ne _ _ Nu2), same_path_refl; reflexivity).
  set (hb1 := Group (gid hk2) (up hk2) (kind hk2) L1 (made hk1 ++ made hk2) (main hk2) (ends hk2) (frozen hk2)).
  assert (Hb1 : find_group K1 k2 = Some hb1) by (rewrite K1f, (same_path_ne _ _ (fun E => N12 (eq_sym E))), same_path_refl; reflexivity).
  destruct (KB1 hb2 Hb2) as (At & Aw & Ai & Ax & Av & LA & FLA & Af).
  destruct (KB2 hb1 Hb1) as (Bt & Bw & Bi & Bx & Bv & LB & FLB & Bf).
  assert (Eup : up (reup k2 (up hk2) hk1) = up hk2) by (unfold reup; cbn; rewrite U1; apply into_own).
  rewrite Eup in At, Aw, Ai, Af. cbn [up hb1] in Bt, Bw, Bi, Bf.
  set (u2 := up hk2) in *.
  (* the waiter of the first: moved with the second's keep *)
  assert (W1k : woken (awaiting K2) k1 (Ok v1) a1 = map (rehome_task k2 u2) (woken (awaiting m) k1 (Ok v1) a1)).
  { rewrite K2w. unfold woken, unwaited. rewrite find_filter_keep_in.
    - change (woken (map (rehome_waiter k2 u2) (awaiting m)) k1 (Ok v1) a1 = map (rehome_task k2 u2) (woken (awaiting m) k1 (Ok v1) a1)).
      apply woken_rehomed.
    - intros e _ Ee. apply same_path_true in Ee. rewrite Ee, (same_path_ne k1 k2 N12). reflexivity. }
  assert (W2k : woken (awaiting K1) k2 (Ok v2) a2 = woken (awaiting m) k2 (Ok v2) a2)
    by (apply (woken_kept_as m K1 k1 hk1 hk2 v1 a1 ts1 k2 (Ok v2) a2 KA1 Wp F2 (fun E => N12 (eq_sym E))); rewrite E2; exact U21).
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite At, Bt, W1k, W2k.
    set (Wa := woken (awaiting m) k1 (Ok v1) a1) in *. set (Wb := woken (awaiting m) k2 (Ok v2) a2) in *.
    eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, PA |].
    eapply Permutation_trans; [| apply Permutation_app_head, Permutation_map, Permutation_sym, PB].
    rewrite !map_app.
    rewrite (map_id_in (rehome_task k1 u2) Wb).
    2: { intros y Hy. apply rehome_task_same. rewrite (woken_group m k2 (Ok v2) a2 y Wp Hy F2), E2. exact U21. }
    rewrite !map_map. rewrite (map_ext (fun x => rehome_task k1 u2 (rehome_task k2 u2 x)) (fun x => rehome_task k2 u2 (rehome_task k1 k2 x)))
      by (intro x; apply rehome_task_under; [exact N12 | exact U21]).
    rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
  - rewrite Aw, Bw, K2w, K1w. unfold unwaited.
    match goal with |- Permutation ?Lw ?Rw' =>
      assert (EL : Lw = map (fun e => rehome_waiter k1 u2 (rehome_waiter k2 u2 e))
                            (filter (fun e => negb (same_path (fst (fst e)) k2) && negb (same_path (fst (fst e)) k1)) (awaiting m)));
      [| assert (ER : Rw' = map (fun e => rehome_waiter k1 u2 (rehome_waiter k2 u2 e))
                                (filter (fun e => negb (same_path (fst (fst e)) k2) && negb (same_path (fst (fst e)) k1)) (awaiting m)));
         [| rewrite EL, ER; apply Permutation_refl]] end.
    + rewrite !filter_map_swap, filter_filter_and, map_map. f_equal. apply filter_ext. intros [[a0 b0] t0]. reflexivity.
    + rewrite !filter_map_swap, filter_filter_and, map_map. rewrite (map_ext _ (fun e => rehome_waiter k1 u2 (rehome_waiter k2 u2 e)))
        by (intro x; symmetry; apply rehome_waiter_under; [exact N12 | exact U21]).
      f_equal. apply filter_ext. intros [[a0 b0] t0]. simpl. apply andb_comm.
  - rewrite Ai, Bi, K2i, K1i. rewrite !map_map.
    rewrite (map_ext (fun x => rehome_item k1 u2 (rehome_item k2 u2 x)) (fun x => rehome_item k2 u2 (rehome_item k1 k2 x)))
      by (intro x; apply rehome_item_under; [exact N12 | exact U21]). apply Permutation_refl.
  - rewrite Ax, Bx, K2x, K1x. rewrite filter_comm2. apply up_to_refl, aside_alike_refl.
  - rewrite Av, Bv, K2v, K1v. apply Permutation_refl.
  - intro x. rewrite Af, Bf, K2f, K1f.
    destruct (same_path x k1) eqn:Ek1.
    + apply same_path_true in Ek1. subst x. rewrite (same_path_ne k1 k2 N12), (same_path_ne k1 u2 (fun E => U21 (eq_sym E))). exact Logic.I.
    + destruct (same_path x k2) eqn:Ek2.
      * apply same_path_true in Ek2. subst x. rewrite (same_path_ne k2 u2 (fun E => Nu2 (eq_sym E))). exact Logic.I.
      * destruct (same_path x u2) eqn:Eu2.
        -- apply same_path_true in Eu2. subst x. unfold hb2, hb1. cbn.
           unfold group_alike, layer_alike. cbn. repeat split; try reflexivity.
           ++ intro f. rewrite FLA, FLB. cbn. rewrite FL2, FL1.
              apply merged_assoc; intros o' a' Eo Ea; first [exact (J2 f o' a' Eo Ea) | exact (J1 f o' a' Eo Ea)].
           ++ intro Hc. rewrite !in_app_iff in Hc |- *. tauto.
           ++ intro Hc. rewrite !in_app_iff in Hc |- *. tauto.
        -- destruct (find_group m x) as [h |]; [cbn [option_map]; rewrite reup_under by first [exact N12 | exact U21]; apply opt_alike_refl | exact Logic.I].
Qed.

(* A layer that holds a fact made by a group other than a block's is
   inside that group: a cell has one maker, on the way of every layer
   that holds it, and a block's fact stays in its try. *)
Lemma layer_inside_maker m x hx z f v :
  wf improve m -> layers_on_way m -> owned_in_try m -> root_cells_home m ->
  find_group m x = Some hx -> makes hx f = true -> (forall q, kind hx <> Block q) ->
  find (layer_of m z) f = Some v -> within m z x = true.
Proof.
  intros W Lw Ot Rc Hx Mk Nb Ev. pose proof W as (T & Nm & One & _).
  pose proof Hx as Hx'. apply find_group_some in Hx' as [Inx Gx].
  assert (Ev0 := Ev). unfold layer_of in Ev. destruct (find_group m z) as [hz |] eqn:Ez; [| discriminate].
  pose proof Ez as Ez'. apply find_group_some in Ez' as [Inz Gz].
  unfold makes in Mk. destruct (fact_of_code f) as [b n | c0] eqn:Ef.
  - destruct (kind hx) as [| q | b' | | | ] eqn:Kx; try discriminate.
    + exfalso. exact (Nb q eq_refl).
    + apply Nat.eqb_eq in Mk. subst b'. rewrite <- Gz, <- Gx. apply (Ot hx b hz f v n Inx Kx Inz Ev Ef).
  - apply existsb_eqb_in in Mk.
    assert (Mx : In c0 (made_of m x)) by (unfold made_of; rewrite Hx; exact Mk).
    destruct (list_eq_dec Nat.eq_dec z []) as [-> | Nz].
    + rewrite (one_maker_of m c0 x [] One Mx (Rc f v c0 Ev0 Ef)). apply within_refl.
    + pose proof (Lw hz f v Inz ltac:(rewrite Gz; exact Nz) Ev) as M. rewrite Gz in M.
      apply existsb_exists in M as [x1 [Hx1 Mx1]].
      destruct (find_group m x1) as [h1 |] eqn:E1; [| discriminate].
      unfold makes in Mx1. rewrite Ef in Mx1. apply existsb_eqb_in in Mx1.
      assert (Mc1 : In c0 (made_of m x1)) by (unfold made_of; rewrite E1; exact Mx1).
      rewrite (one_maker_of m c0 x x1 One Mx Mc1). apply within_iff, (upto_frame_in m (chain m z) x1 Hx1).
Qed.

(* A fact in the layer of a round right under [up hg0], a group strictly
   inside [c] whose frame is inside [c]: no layer from [c] out holds it.
   Its maker is the round or a group on the way to the frame, and every
   layer that holds it is inside its maker. *)
Lemma layer_fact_inside m c g0 hg0 l f v :
  wf improve m -> layers_on_way m -> owned_in_try m -> root_cells_home m ->
  (forall h q, In h (groups m) -> kind h = Block q -> up h = []) ->
  c <> [] -> find_group m g0 = Some hg0 -> g0 <> [] -> through m g0 = true ->
  chain m (up hg0) = l ++ chain m c -> (exists z, In z l /\ through m z = false) -> find (layer hg0) f = Some v ->
  forall z, In z (chain m c) -> find (layer_of m z) f = None.
Proof.
  intros W Lw Ot Rc Bu Nc Hg0 Ng0 Tg0 El NT Ev z Hz.
  pose proof W as (T & Nm & _).
  pose proof Hg0 as Hg0'. apply find_group_some in Hg0' as [In0 G0].
  assert (F0 : found m g0) by (unfold found; rewrite Hg0; discriminate).
  assert (Eu0 : up_of m g0 = up hg0) by (unfold up_of; rewrite Hg0; reflexivity).
  assert (Fu0 : found m (up hg0)) by (rewrite <- Eu0; apply found_up; assumption).
  assert (Fc : found m c) by (apply (chain_found m (up hg0) c T Fu0); rewrite El; apply in_or_app; right; apply chain_head).
  assert (C0 : chain m g0 = g0 :: l ++ chain m c) by (rewrite (chain_cons m g0 T F0 Ng0), Eu0, El; reflexivity).
  pose proof (Preserved.chain_nodup m g0 T) as D. rewrite C0 in D.
  apply NoDup_cons_iff in D as [Ng0c D].
  pose proof (Lw hg0 f v In0 ltac:(rewrite G0; exact Ng0) Ev) as M. rewrite G0 in M.
  apply existsb_exists in M as [x [Hx Mx]].
  destruct (find_group m x) as [hx |] eqn:Ex; [| discriminate].
  assert (Inx : x = g0 \/ In x l).
  { unfold to_frame in Hx. rewrite C0 in Hx. cbn [upto_frame] in Hx. rewrite Tg0 in Hx. destruct Hx as [<- | Hx]; [left; reflexivity |].
    right. apply (upto_frame_prefix m l (chain m c) NT x Hx). }
  assert (Offx : ~ In x (chain m c)).
  { destruct Inx as [-> | Hl]; [intro H; apply Ng0c, in_or_app; right; exact H |].
    intro H. apply (nodup_app_apart l (chain m c) x D Hl H). }
  destruct (find (layer_of m z) f) as [v0 |] eqn:Ez; [exfalso | reflexivity].
  pose proof Ex as Ex'. apply find_group_some in Ex' as [Inhx Gx].
  assert (Fx : found m x) by (unfold found; rewrite Ex; discriminate).
  assert (Nb : forall q, kind hx <> Block q).
  { intros q Kx. pose proof (Bu hx q Inhx Kx) as Ux.
    destruct Inx as [-> | Hl].
    - rewrite Hg0 in Ex. injection Ex as <-. unfold through, kind_of in Tg0. rewrite Hg0, Kx in Tg0. discriminate.
    - assert (Wux : within m (up hg0) x = true) by (apply within_iff; rewrite El; apply in_or_app; left; exact Hl).
      assert (Wuc : within m (up hg0) c = true) by (apply within_iff; rewrite El; apply in_or_app; right; apply chain_head).
      destruct (comparable_within m (up hg0) x c T Fu0 Wux Wuc) as [Wxc | Wcx]; [| apply Offx, within_iff, Wcx].
      assert (Nx : x <> []) by (intro E; apply Offx; rewrite E; apply (root_in_chain m c T Fc)).
      assert (Ux' : up_of m x = []) by (unfold up_of; rewrite Ex; exact Ux).
      apply within_iff in Wxc. rewrite (chain_under_root m x T Fx Nx Ux') in Wxc.
      destruct Wxc as [E | [E | []]]; [apply Offx; rewrite E; apply chain_head | exact (Nc (eq_sym E))]. }
  pose proof (layer_inside_maker m x hx z f v0 W Lw Ot Rc Ex Mx Nb Ez) as Wzx.
  apply Offx, within_iff. apply (within_trans m c z x T Fc); [apply within_iff, Hz | exact Wzx].
Qed.

(* Kept whole, a round leaves what a group strictly inside it is judged
   against as it was, for a fact no layer from the round out holds once
   the group's frame is inside the round. Past a round inside the round
   nothing changes; with none, the frame is inside the round: the group
   right under the round is no trial, which would have taken the round's
   body with it. *)
Lemma held_kept_inside m j c r p v h hu q key x s y t0 f :
  wf improve m -> In t0 (tasks m) -> group_of t0 = c ->
  find_group m c = Some h -> kind h = Round q key x s -> c <> [] -> find_group m (up h) = Some hu ->
  (forall f w, find (layer h) f = Some w -> joins_well (answered m j c r p) (up h) hu f w) ->
  tree (do_edit m j (Kept c r p v)) -> found m y -> within m y c = true -> y <> c ->
  (forall l, chain m y = l ++ chain m c -> (exists z, In z l /\ through m z = false) ->
             forall z, In z (chain m c) -> find (layer_of m z) f = None) ->
  held_in improve (do_edit m j (Kept c r p v)) (upto_round (do_edit m j (Kept c r p v)) (chain (do_edit m j (Kept c r p v)) y)) f =
  held_in improve m (upto_round m (chain m y)) f.
Proof.
  intros W Ht0 Gt0 Hc Kh Nc Hu AW TK Fy Wy Nyc NoOut.
  pose proof (wf_keepable m W) as Kp. pose proof W as (T & Nm & One & _ & Th & _).
  pose proof (kept_fields m j c r p v h hu q key x s Kp Hc Kh Nc Hu AW) as KA. cbv zeta in KA.
  destruct KA as (_ & _ & _ & _ & _ & L & FL & Kf).
  set (K := do_edit m j (Kept c r p v)) in *.
  assert (Fc : found m c) by (unfold found; rewrite Hc; discriminate).
  assert (Fu : found m (up h)) by (unfold found; rewrite Hu; discriminate).
  assert (Ouc : within m (up h) c = false).
  { assert (Eu : up_of m c = up h) by (unfold up_of; rewrite Hc; reflexivity). rewrite <- Eu. apply up_not_within; assumption. }
  assert (Nuc : up h <> c) by (intro E; rewrite E, within_refl in Ouc; discriminate).
  destruct (chain_inside m c h y T Hc Nc Fy Wy) as (l & El & Cc & Nl & NlR).
  pose proof (chain_kept_inside m j c r p v h hu q key x s y l Kp Hc Kh Nc Hu AW TK Fy El Nl) as CKy. fold K in CKy.
  assert (Iy : into c (up h) y = y) by (unfold into; rewrite (same_path_ne y c Nyc); reflexivity). rewrite Iy in CKy.
  set (R := chain m (up h)) in *.
  destruct (chain_hd m (up h)) as [R1 ER]. fold R in ER.
  assert (OffR : forall z, In z R -> z <> c) by (intros z Hz E; subst z; apply (proj2 (within_iff m (up h) c)) in Hz; congruence).
  assert (Kd : forall z, z <> c -> kind_of K z = kind_of m z) by (intros z N; apply (kind_kept m j c r p v h hu q key x s z Kp Hc Kh Nc Hu AW N)).
  assert (Ly : forall z, z <> c -> z <> up h -> layer_of K z = layer_of m z).
  { intros z N1 N2. unfold layer_of. rewrite Kf, (same_path_ne z c N1), (same_path_ne z (up h) N2). destruct (find_group m z); reflexivity. }
  assert (Lc : forall z, In z l -> z <> c /\ z <> up h).
  { intros z Hz. split; [intro E; subst z; exact (Nl Hz) | intro E; subst z; apply (NlR (up h) Hz); rewrite ER; left; reflexivity]. }
  assert (Hyl : In y l).
  { destruct (chain_hd m y) as [Y EY]. rewrite El, Cc in EY.
    destruct l as [| a l']; cbn in EY; injection EY as E _; [exfalso; exact (Nyc (eq_sym E)) | subst a; left; reflexivity]. }
  rewrite CKy, El, Cc.
  rewrite (upto_round_kinds_in m K (l ++ R)).
  2: { intros z Hz. apply Kd. apply in_app_or in Hz as [Hz | Hz]; [apply (Lc z Hz) | apply OffR, Hz]. }
  destruct (existsb (is_round m) l) eqn:Er.
  - rewrite !upto_round_app_round by exact Er. apply held_in_layers. intros z Hz. apply upto_round_within in Hz.
    destruct (Lc z Hz) as [N1 N2]. rewrite (Ly z N1 N2). reflexivity.
  - rewrite !upto_round_app_none by exact Er. cbn [upto_round].
    assert (Kc : kind_of m c = Round q key x s) by (unfold kind_of; rewrite Hc; exact Kh). rewrite Kc.
    assert (NT : exists z, In z l /\ through m z = false).
    { destruct (existsb (fun z => negb (through m z)) l) eqn:Ex.
      - apply existsb_exists in Ex as [z [Hz Tz]]. exists z. split; [exact Hz |]. destruct (through m z); [discriminate | reflexivity].
      - exfalso. assert (Nl0 : l <> []) by (intro E; rewrite E in Hyl; exact Hyl).
        destruct (exists_last Nl0) as (l' & z0 & El').
        assert (Hz0 : In z0 l) by (rewrite El'; apply in_or_app; right; left; reflexivity).
        assert (Cz : chain m y = l' ++ z0 :: c :: R) by (rewrite El, Cc, El', <- app_assoc; reflexivity).
        assert (Fz0 : found m z0) by (apply (chain_found m y z0 T Fy); rewrite Cz; apply in_or_app; right; left; reflexivity).
        assert (Nz0 : z0 <> []) by (intro E; apply (NlR z0 Hz0); rewrite E; apply (root_in_chain m (up h) T Fu)).
        destruct (Preserved.chain_suffix m y z0 T ltac:(rewrite Cz; apply in_or_app; right; left; reflexivity)) as (l1 & E1 & _).
        rewrite (chain_cons m z0 T Fz0 Nz0), Cz in E1.
        pose proof (Preserved.chain_nodup m y T) as D. rewrite Cz in D.
        destruct (nodup_split l' (c :: R) l1 (chain m (up_of m z0)) z0 D E1) as [_ E2].
        destruct (chain_hd m (up_of m z0)) as [Y EY]. rewrite <- E2 in EY. injection EY as Ez0 _.
        assert (Tz0 : through m z0 = true).
        { destruct (through m z0) eqn:E; [reflexivity |]. exfalso.
          assert (H0 : existsb (fun z => negb (through m z)) l = true) by (apply existsb_exists; exists z0; split; [exact Hz0 | rewrite E; reflexivity]).
          congruence. }
        assert (Rz0 : is_round m z0 = false).
        { destruct (is_round m z0) eqn:E; [| reflexivity]. exfalso.
          assert (H0 : existsb (is_round m) l = true) by (apply existsb_exists; exists z0; split; [exact Hz0 | exact E]). congruence. }
        unfold through, is_round, kind_of in Tz0, Rz0.
        destruct (find_group m z0) as [hz |] eqn:Ez; [| discriminate].
        pose proof Ez as Ez'. apply find_group_some in Ez' as [Inz Gz].
        destruct (kind hz) eqn:Kz; try discriminate.
        destruct (Th hz Inz Kz) as (Nt & _ & _). apply (Nt t0 Ht0). rewrite Gt0, Ez0. unfold up_of. rewrite Ez. reflexivity. }
    assert (NoVal : forall z, In z (c :: R) -> find (layer_of m z) f = None) by (intros z Hz; apply (NoOut l El NT z); rewrite Cc; exact Hz).
    rewrite (held_in_app_none K l (upto_round m R) f), (held_in_app_none m l [c] f).
    + apply held_in_layers. intros z Hz. destruct (Lc z Hz) as [N1 N2]. rewrite (Ly z N1 N2). reflexivity.
    + intros z [<- | []]. apply NoVal. left. reflexivity.
    + intros z Hz. apply upto_round_within in Hz. destruct (list_eq_dec Nat.eq_dec z (up h)) as [-> | Nz].
      * pose proof (NoVal c (or_introl eq_refl)) as N1. pose proof (NoVal (up h) ltac:(right; rewrite ER; left; reflexivity)) as N2.
        unfold layer_of in N1, N2 |- *. rewrite Hc in N1. rewrite Hu in N2.
        rewrite Kf, (same_path_ne (up h) c Nuc), same_path_refl. cbn. rewrite FL, N1, N2. reflexivity.
      * rewrite (Ly z (OffR z Hz) Nz). apply NoVal. right. exact Hz.
Qed.

(* A value joins a group's chain where a consistent machine holds, along
   the same chain, at least what each layer held, and the value in the
   group's own layer: the machine past both orders holds both. *)
Lemma joins_well_ahead n n' u hu f w :
  consistent improve n -> consistent improve n' -> find_group n u = Some hu ->
  upto_round n' (chain n' u) = upto_round n (chain n u) ->
  (forall y, In y (upto_round n (chain n u)) -> opt_up f (find (layer_of n y) f) (find (layer_of n' y) f)) ->
  opt_up f (Some w) (find (layer_of n' u) f) ->
  joins_well n u hu f w.
Proof.
  intros Cn Cn' Hu E G Uw.
  destruct (joins_well_dec n u hu f w) as [J | NJ]; [exact J | exfalso].
  destruct (joins_refused n u hu f w Cn Hu NJ) as (z & Ez & Nz).
  pose proof (judged_up n n' u f Cn Cn' E G) as Ub. rewrite Ez in Ub. destruct Ub as (Z & EZ & UZ).
  destruct Uw as (o & Eo & Uo).
  destruct (judged_above n' u f u o Cn' (upto_round_head n' u) Eo) as (Z' & EZ' & UZ'). rewrite EZ in EZ'. injection EZ' as <-.
  destruct (join_least improve laws f z w Z UZ (up_trans improve laws f w o Z Uo UZ')) as (y & Ey & _). congruence.
Qed.

(* Judged against a round, a value joins where it joins the round's own
   layer: a round is all its chain holds. *)
Lemma joins_well_round n g h q key x s f w :
  find_group n g = Some h -> kind h = Round q key x s ->
  (forall o, find (layer h) f = Some o -> improve f o w <> None) -> joins_well n g h f w.
Proof.
  intros Hg Kh J. unfold DiamondGroups.joins_well.
  destruct (chain_hd n g) as [Y EY]. rewrite EY. cbn [upto_round].
  assert (Kg : kind_of n g = Round q key x s) by (unfold kind_of; rewrite Hg; exact Kh). rewrite Kg.
  unfold held_in. cbn [map fold_right]. unfold layer_of. rewrite Hg.
  split; destruct (find (layer h) f) as [o |] eqn:Eo; cbn; try exact Logic.I; apply J; reflexivity.
Qed.

(* One round right under the other, both kept. In either order the two
   layers join into the group around the outer round, in either grouping.
   Where one order refuses, so does the other: the machine past the other
   order is consistent and holds both layers. *)
Lemma meet_kept_kept_under m i t j u e1 e2 g1 r1 p1 v1 g2 r2 p2 v2 h1 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Kept g1 r1 p1 v1 -> resolve m u e2 = Kept g2 r2 p2 v2 ->
  find_group m g1 = Some h1 -> up h1 = g2 ->
  meet (do_edit m i (Kept g1 r1 p1 v1)) (do_edit m j (Kept g2 r2 p2 v2)).
Proof.
  intros R Nij Hi Hj D1 D2 R1 R2 H1 U1.
  destruct (kept_facts m i t e1 g1 r1 p1 v1 R Hi D1 R1) as (h1' & q1 & key1 & x1 & s1 & Ee1 & Gt & Er1 & H1' & Kh1 & _).
  rewrite H1 in H1'. injection H1' as <-.
  destruct (kept_facts m j u e2 g2 r2 p2 v2 R Hj D2 R2) as (h2 & q2 & key2 & x2 & s2 & Ee2 & Gu & Er2 & H2 & Kh2 & _).
  subst r1 r2.
  destruct (ctx m R) as (W & P & X). pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _ & _ & _ & C).
  pose proof W as (_ & _ & _ & _ & _ & _ & Wo & _ & _ & _ & Xo & _ & _ & _).
  pose proof X as (X1 & _).
  pose proof (reached_shaped m R) as (Rt & Sh & Bu).
  pose proof (wf_keepable m W) as Kp.
  assert (Ht_in : In t (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Hu_in : In u (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Ng1 : g1 <> []) by (rewrite <- Gt; apply X1, Ht_in).
  assert (Ng2 : g2 <> []) by (rewrite <- Gu; apply X1, Hu_in).
  assert (F1 : found m g1) by (unfold found; rewrite H1; discriminate).
  assert (F2 : found m g2) by (unfold found; rewrite H2; discriminate).
  pose proof H2 as H2'. apply find_group_some in H2' as [In2 Gh2].
  assert (Hu1 : find_group m (up h1) = Some h2) by (rewrite U1; exact H2).
  assert (E1 : up_of m g1 = g2) by (unfold up_of; rewrite H1; exact U1).
  assert (O21 : within m g2 g1 = false) by (rewrite <- E1; apply up_not_within; assumption).
  assert (N12 : g1 <> g2) by (intro E; rewrite E, within_refl in O21; discriminate).
  assert (W12 : within m g1 g2 = true) by (rewrite (within_step m g1 g2 T F1 Ng1), E1, within_refl, orb_true_r; reflexivity).
  set (u2 := up h2) in *.
  assert (E2 : up_of m g2 = u2) by (unfold up_of; rewrite H2; reflexivity).
  assert (Fu2 : found m u2) by (rewrite <- E2; apply found_up; assumption).
  destruct (find_group m u2) as [hu2 |] eqn:Hu2; [| contradiction].
  assert (Nu2 : u2 <> []).
  { intro E. destruct (sees_under m P h2 In2 ltac:(rewrite Gh2; exact Ng2) E) as [q' Kq]. rewrite Kh2 in Kq. discriminate. }
  assert (Ou2 : within m u2 g2 = false) by (rewrite <- E2; apply up_not_within; assumption).
  assert (Ou21 : within m u2 g1 = false).
  { destruct (within m u2 g1) eqn:E; [| reflexivity]. rewrite (within_trans m u2 g1 g2 T Fu2 E W12) in Ou2. discriminate. }
  assert (Nu2g1 : u2 <> g1) by (intro E; rewrite E, within_refl in Ou21; discriminate).
  assert (Nu2g2 : u2 <> g2) by (intro E; rewrite E, within_refl in Ou2; discriminate).
  assert (OnU : forall y, In y (chain m u2) -> found m y /\ within m y g1 = false /\ within m y g2 = false /\ y <> g1 /\ y <> g2).
  { intros y Hy. assert (Fy : found m y) by (apply (chain_found m u2 y T Fu2 Hy)).
    assert (Oy2 : within m y g2 = false).
    { destruct (within m y g2) eqn:E; [| reflexivity]. rewrite (within_trans m u2 y g2 T Fu2 (proj2 (within_iff m u2 y) Hy) E) in Ou2. discriminate. }
    assert (Oy1 : within m y g1 = false).
    { destruct (within m y g1) eqn:E; [| reflexivity]. rewrite (within_trans m y g1 g2 T Fy E W12) in Oy2. discriminate. }
    split; [exact Fy | split; [exact Oy1 | split; [exact Oy2 | split]]];
      intro E; subst y; [rewrite within_refl in Oy1 | rewrite within_refl in Oy2]; discriminate. }
  (* the attempt around both *)
  destruct (attempt_of_props m u2 T P Fu2) as (WR & FR & KR & NR0 & LR). set (Ar := attempt_of m u2) in *.
  assert (NAr : Ar <> []) by (apply NR0, Nu2).
  assert (Wg2u2 : within m g2 u2 = true) by (rewrite (within_step m g2 u2 T F2 Ng2), E2, within_refl, orb_true_r; reflexivity).
  assert (W2R : within m g2 Ar = true) by (apply (within_trans m g2 u2 Ar T F2 Wg2u2 WR)).
  assert (W1R : within m g1 Ar = true) by (apply (within_trans m g1 g2 Ar T F1 W12 W2R)).
  assert (N1R : g1 <> Ar) by (intro E; rewrite <- E in KR; unfold kind_of in KR; rewrite H1, Kh1 in KR; exact KR).
  assert (N2R : g2 <> Ar) by (intro E; rewrite <- E in KR; unfold kind_of in KR; rewrite H2, Kh2 in KR; exact KR).
  assert (A1R : attempt_of m (up h1) = Ar).
  { rewrite U1, (attempt_of_cons m g2 T Rt F2 Ng2). unfold kind_of. rewrite H2, Kh2, E2. reflexivity. }
  set (K1 := do_edit m i (Kept g1 (Ok v1) p1 v1)). set (K2 := do_edit m j (Kept g2 (Ok v2) p2 v2)).
  assert (Rm1 : reached K1) by (apply (reached_edit m i t e1); assumption).
  assert (Rm2 : reached K2) by (apply (reached_edit m j u e2); assumption).
  destruct (ctx K1 Rm1) as (W1 & P1 & _). destruct (ctx K2 Rm2) as (W2 & P2 & _).
  pose proof W1 as (T1 & Nm1 & _ & _ & _ & _ & Wo1 & _ & _ & _ & Xo1 & _ & Af1 & _ & _ & _ & C1).
  pose proof W2 as (T2 & Nm2 & _ & _ & _ & _ & Wo2 & _ & _ & _ & Xo2 & _ & Af2 & _ & _ & _ & C2).
  pose proof (wf_keepable K1 W1) as Kp1. pose proof (wf_keepable K2 W2) as Kp2.
  assert (Lm2 : layer_of m g2 = layer h2) by (unfold layer_of; rewrite H2; reflexivity).
  (* what each keep leaves, where it joins *)
  assert (After1 : (forall f w, find (layer h1) f = Some w -> joins_well (answered m i g1 (Ok v1) p1) (up h1) h2 f w) ->
            exists hb1 j1, find_group K1 g2 = Some hb1 /\ kind hb1 = kind h2 /\ up hb1 = u2 /\ layer_of K1 g2 = layer hb1 /\
              find_group K1 u2 = Some hu2 /\ nth_error (tasks K1) j1 = Some u /\
              does K1 (do_edit K1 j1 (Kept g2 (Ok v2) p2 v2)) /\ reached (do_edit K1 j1 (Kept g2 (Ok v2) p2 v2)) /\
              upto_round K1 (chain K1 u2) = upto_round m (chain m u2) /\ attempt_of K1 u2 = Ar /\ within K1 g2 Ar = true /\
              chain K1 u2 = chain m u2 /\ (forall y, In y (chain m u2) -> kind_of K1 y = kind_of m y)).
  { intro AW1.
    destruct (kept_fields m i g1 (Ok v1) p1 v1 h1 h2 q1 key1 x1 s1 Kp H1 Kh1 Ng1 Hu1 AW1) as (K1t & _ & _ & _ & _ & L1 & _ & K1f).
    fold K1 in K1t, K1f. rewrite U1 in K1t, K1f.
    destruct (kept_outside m i g1 (Ok v1) p1 v1 h1 h2 q1 key1 x1 s1 Kp H1 Kh1 Ng1 Hu1 AW1 T1) as (Sm1 & Ch1 & Kd1). fold K1 in Sm1, Ch1, Kd1.
    set (hb1 := Group (gid h2) (up h2) (kind h2) L1 (made h1 ++ made h2) (main h2) (ends h2) (frozen h2)).
    assert (Hb1 : find_group K1 g2 = Some hb1) by (rewrite K1f, (same_path_ne g2 g1 (fun E => N12 (eq_sym E))), same_path_refl; reflexivity).
    assert (Hu2K1 : find_group K1 u2 = Some hu2) by (rewrite (Sm1 u2 Fu2 Ou21 ltac:(rewrite U1; exact Nu2g2)); exact Hu2).
    assert (Ru : rehome_task g1 g2 u = u) by (apply rehome_task_same; rewrite Gu; exact (fun E => N12 (eq_sym E))).
    assert (Hj1 : In u (tasks K1)) by (rewrite K1t; apply in_or_app; right; rewrite <- Ru; apply in_map, (in_without (tasks m) i j); [exact Nij | exact Hj]).
    apply In_nth_error in Hj1 as [j1 Hj1].
    assert (D21 : decide K1 j1 u = Some e2) by (rewrite Ee2 in D2 |- *; apply (decide_main_after m K1 j j1 u g2 (Ok v2) p2 D2)).
    assert (R21 : resolve K1 u e2 = Kept g2 (Ok v2) p2 v2) by (apply (resolve_kept_after m K1 u e2 g2 (Ok v2) p2 v2 h2 hb1 R2 H2 Hb1 eq_refl)).
    assert (ChU : chain K1 u2 = chain m u2) by (apply Ch1; [exact Fu2 | exact Ou21]).
    assert (KdU : forall y, In y (chain m u2) -> kind_of K1 y = kind_of m y) by (intros y Hy; destruct (OnU y Hy) as (Fy & Oy & _); apply Kd1; assumption).
    exists hb1, j1. split; [exact Hb1 | split; [reflexivity | split; [reflexivity | split; [unfold layer_of; rewrite Hb1; reflexivity |]]]].
    split; [exact Hu2K1 | split; [exact Hj1 | split; [apply (step_from K1 j1 u e2 _ Nm1 Hj1 D21 R21) |]]].
    split; [apply (reached_edit K1 j1 u e2); assumption |].
    split; [rewrite ChU; apply upto_round_kinds_in, KdU |].
    split; [apply attempt_of_same; [exact ChU | exact KdU] |].
    split; [pose proof (kept_within m i g1 (Ok v1) p1 v1 h1 h2 q1 key1 x1 s1 Ar g2 Kp H1 Kh1 Ng1 Hu1 AW1 T1 FR (fun E => N1R (eq_sym E)) F2 (fun E => N12 (eq_sym E))) as E; fold K1 in E; rewrite E; exact W2R |].
    split; [exact ChU | exact KdU]. }
  assert (After2 : (forall f w, find (layer h2) f = Some w -> joins_well (answered m j g2 (Ok v2) p2) u2 hu2 f w) ->
            exists hb2 i2, find_group K2 g1 = Some (reup g2 u2 h1) /\ up (reup g2 u2 h1) = u2 /\ find_group K2 u2 = Some hb2 /\
              layer_of K2 u2 = layer hb2 /\ nth_error (tasks K2) i2 = Some t /\
              does K2 (do_edit K2 i2 (Kept g1 (Ok v1) p1 v1)) /\ reached (do_edit K2 i2 (Kept g1 (Ok v1) p1 v1)) /\
              upto_round K2 (chain K2 u2) = upto_round m (chain m u2) /\ attempt_of K2 u2 = Ar /\ within K2 g1 Ar = true /\
              chain K2 u2 = chain m u2 /\ (forall y, In y (chain m u2) -> kind_of K2 y = kind_of m y) /\
              (forall y, In y (chain m u2) -> chain K2 y = chain m y)).
  { intro AW2.
    destruct (kept_fields m j g2 (Ok v2) p2 v2 h2 hu2 q2 key2 x2 s2 Kp H2 Kh2 Ng2 Hu2 AW2) as (K2t & _ & _ & _ & _ & L2 & _ & K2f).
    fold K2 u2 in K2t, K2f.
    destruct (kept_outside m j g2 (Ok v2) p2 v2 h2 hu2 q2 key2 x2 s2 Kp H2 Kh2 Ng2 Hu2 AW2 T2) as (Sm2 & Ch2 & Kd2). fold K2 in Sm2, Ch2, Kd2.
    assert (H1b : find_group K2 g1 = Some (reup g2 u2 h1)) by (rewrite K2f, (same_path_ne g1 g2 N12), (same_path_ne g1 u2 (fun E => Nu2g1 (eq_sym E))), H1; reflexivity).
    assert (Eup : up (reup g2 u2 h1) = u2) by (unfold reup; cbn; rewrite U1; apply into_own).
    destruct (find_group K2 u2) as [hb2 |] eqn:Hb2.
    2: { exfalso. rewrite K2f, (same_path_ne u2 g2 Nu2g2), same_path_refl in Hb2. discriminate. }
    assert (Rt0 : rehome_task g2 u2 t = t) by (apply rehome_task_same; rewrite Gt; exact N12).
    assert (Hi2 : In t (tasks K2)) by (rewrite K2t; apply in_or_app; right; rewrite <- Rt0; apply in_map, (in_without (tasks m) j i); [congruence | exact Hi]).
    apply In_nth_error in Hi2 as [i2 Hi2].
    assert (D12 : decide K2 i2 t = Some e1) by (rewrite Ee1 in D1 |- *; apply (decide_main_after m K2 i i2 t g1 (Ok v1) p1 D1)).
    assert (R12 : resolve K2 t e1 = Kept g1 (Ok v1) p1 v1) by (apply (resolve_kept_after m K2 t e1 g1 (Ok v1) p1 v1 h1 (reup g2 u2 h1) R1 H1 H1b eq_refl)).
    assert (ChU : chain K2 u2 = chain m u2) by (apply Ch2; [exact Fu2 | exact Ou2]).
    assert (KdU : forall y, In y (chain m u2) -> kind_of K2 y = kind_of m y) by (intros y Hy; destruct (OnU y Hy) as (Fy & _ & Oy & _); apply Kd2; assumption).
    exists hb2, i2. split; [exact H1b | split; [exact Eup | split; [reflexivity | split; [unfold layer_of; rewrite Hb2; reflexivity |]]]].
    split; [exact Hi2 | split; [apply (step_from K2 i2 t e1 _ Nm2 Hi2 D12 R12) |]].
    split; [apply (reached_edit K2 i2 t e1); assumption |].
    split; [rewrite ChU; apply upto_round_kinds_in, KdU |].
    split; [apply attempt_of_same; [exact ChU | exact KdU] |].
    split; [pose proof (kept_within m j g2 (Ok v2) p2 v2 h2 hu2 q2 key2 x2 s2 Ar g1 Kp H2 Kh2 Ng2 Hu2 AW2 T2 FR (fun E => N2R (eq_sym E)) F1 N12) as E; fold K2 in E; rewrite E; exact W1R |].
    split; [exact ChU | split; [exact KdU |]]. intros y Hy. destruct (OnU y Hy) as (Fy & _ & Oy & _). apply Ch2; assumption. }
  destruct (kept_split m j g2 (Ok v2) p2 v2 h2 hu2 T H2 Ng2 Hu2) as [(NA2 & f2 & w2 & EK2) | AW2];
    destruct (kept_split m i g1 (Ok v1) p1 v1 h1 h2 T H1 Ng1 Hu1) as [(NA1 & f1 & w1 & EK1) | AW1].
  - (* both refused where they stand: the attempt around both fails *)
    fold K1 in EK1. fold K2 in EK2. rewrite A1R, (drop_answered_eq m i t g1 (Ok v1) p1 Ar _ Hi ltac:(rewrite Gt; exact W1R) W1R) in EK1.
    rewrite (drop_answered_eq m j u g2 (Ok v2) p2 Ar _ Hj ltac:(rewrite Gu; exact W2R) W2R) in EK2.
    exists K1, K2. split; [left; reflexivity | split; [left; reflexivity |]].
    rewrite EK1, EK2. apply (drop_alike m m Ar); [apply machines_alike_refl, Nm | split; [exact Wo | split; [exact Xo | exact A]] | split; discriminate].
  - (* the outer round refused, the inner one kept: kept, its layer only raises the outer one's, which is refused again *)
    fold K2 in EK2. rewrite (drop_answered_eq m j u g2 (Ok v2) p2 Ar _ Hj ltac:(rewrite Gu; exact W2R) W2R) in EK2.
    destruct (After1 AW1) as (hb1 & j1 & Hb1 & Kb1 & Ub1 & Lb1 & Hu2K1 & Hj1 & S21 & RB & UpK1 & ArK1 & W2RK1 & _).
    destruct (kept_layers m i g1 (Ok v1) p1 v1 h1 h2 q1 key1 x1 s1 Kp H1 Kh1 Ng1 Hu1 AW1) as (L11 & _ & _). fold K1 in L11.
    destruct (kept_split K1 j1 g2 (Ok v2) p2 v2 hb1 hu2 T1 Hb1 Ng2 ltac:(rewrite Ub1; exact Hu2K1)) as [(_ & f2' & w2' & EK21) | AW21].
    2: { exfalso. apply NA2. intros f w Hw. rewrite joins_well_answered.
         pose proof (L11 g2 f (fun E => N12 (eq_sym E))) as U. rewrite Lm2, Lb1, Hw in U. destruct U as (w' & Ew' & Uw).
         pose proof (AW21 f w' Ew') as J. rewrite joins_well_answered, Ub1 in J.
         apply (joins_well_down m K1 u2 hu2 hu2 f w C C1 UpK1); [| apply opt_up_refl | apply (joins_well_below K1 u2 hu2 f w w' Uw J)].
         intros y Hy. destruct (OnU y (upto_round_within m _ y Hy)) as (_ & _ & _ & Ny & _). apply L11, Ny. }
    rewrite Ub1, ArK1, (drop_answered_eq K1 j1 u g2 (Ok v2) p2 Ar _ Hj1 ltac:(rewrite Gu; exact W2RK1) W2RK1) in EK21.
    destruct (ctx _ RB) as ((_ & NB & _) & _). rewrite EK21 in NB.
    assert (NmA : names_once (ended m Ar (Some (Clash f2' w2')) (Refused taken_back))).
    { unfold names_once. rewrite (groups_drop_w m Ar (Some (Clash f2' w2')) (Some (Clash f2 w2)) (Refused taken_back) (Refused taken_back) A).
      rewrite EK2 in Nm2. exact Nm2. }
    exists (do_edit K1 j1 (Kept g2 (Ok v2) p2 v2)), K2. split; [right; exact S21 | split; [left; reflexivity |]].
    rewrite EK21, EK2. unfold drop.
    eapply alike_trans'; [apply (ended_absorbs_kept m i t g1 p1 v1 h1 h2 q1 key1 x1 s1 Ar (Some (Clash f2' w2')) (Refused taken_back) W W1 Sh H1 Kh1 Ng1 Hu1 Hi Gt AW1 FR NAr W1R N1R NB NmA) |].
    apply (drop_alike m m Ar); [apply machines_alike_refl, Nm | split; [exact Wo | split; [exact Xo | exact A]] | split; discriminate].
  - (* the inner round refused, the outer one kept: the outer layer joined around only raises what the inner one meets *)
    fold K1 in EK1. rewrite A1R, (drop_answered_eq m i t g1 (Ok v1) p1 Ar _ Hi ltac:(rewrite Gt; exact W1R) W1R) in EK1.
    destruct (After2 AW2) as (hb2 & i2 & H1b & Eup & Hb2 & Lb2 & Hi2 & S12 & RA & UpK2 & ArK2 & W1RK2 & _).
    destruct (kept_layers m j g2 (Ok v2) p2 v2 h2 hu2 q2 key2 x2 s2 Kp H2 Kh2 Ng2 Hu2 AW2) as (_ & L22 & _). fold K2 u2 in L22.
    destruct (kept_split K2 i2 g1 (Ok v1) p1 v1 (reup g2 u2 h1) hb2 T2 H1b Ng1 ltac:(rewrite Eup; exact Hb2)) as [(_ & f1' & w1' & EK12) | AW12].
    2: { exfalso. apply NA1. intros f w Hw. rewrite joins_well_answered, U1.
         apply (joins_well_round m g2 h2 q2 key2 x2 s2 f w H2 Kh2). intros o Eo N.
         pose proof (L22 f) as U. rewrite Eo, Lb2 in U. destruct U as (o' & Eo' & Uo).
         pose proof (proj2 (AW12 f w Hw)) as J. cbv beta in J. rewrite Eo' in J. apply J.
         apply (join_none_up improve laws f o w o' N Uo). }
    rewrite Eup, ArK2, (drop_answered_eq K2 i2 t g1 (Ok v1) p1 Ar _ Hi2 ltac:(rewrite Gt; exact W1RK2) W1RK2) in EK12.
    destruct (ctx _ RA) as ((_ & NA & _) & _). rewrite EK12 in NA.
    assert (NmB : names_once (ended m Ar (Some (Clash f1' w1')) (Refused taken_back))).
    { unfold names_once. rewrite (groups_drop_w m Ar (Some (Clash f1' w1')) (Some (Clash f1 w1)) (Refused taken_back) (Refused taken_back) A).
      rewrite EK1 in Nm1. exact Nm1. }
    exists K1, (do_edit K2 i2 (Kept g1 (Ok v1) p1 v1)). split; [left; reflexivity | split; [right; exact S12 |]].
    rewrite EK12, EK1. unfold drop. apply alike_sym'.
    eapply alike_trans'; [apply (ended_absorbs_kept m j u g2 p2 v2 h2 hu2 q2 key2 x2 s2 Ar (Some (Clash f1' w1')) (Refused taken_back) W W2 Sh H2 Kh2 Ng2 Hu2 Hj Gu AW2 FR NAr W2R N2R NA NmB) |].
    apply (drop_alike m m Ar); [apply machines_alike_refl, Nm | split; [exact Wo | split; [exact Xo | exact A]] | split; discriminate].
  - (* both kept where they stand *)
    destruct (After1 AW1) as (hb1 & j1 & Hb1 & Kb1 & Ub1 & Lb1 & Hu2K1 & Hj1 & S21 & RB & UpK1 & ArK1 & W2RK1 & ChK1 & KdK1).
    destruct (After2 AW2) as (hb2 & i2 & H1b & Eup & Hb2 & Lb2 & Hi2 & S12 & RA & UpK2 & ArK2 & W1RK2 & ChK2 & KdK2 & ChyK2).
    destruct (kept_layers m i g1 (Ok v1) p1 v1 h1 h2 q1 key1 x1 s1 Kp H1 Kh1 Ng1 Hu1 AW1) as (L11 & L12 & L13). fold K1 in L11, L12, L13.
    destruct (kept_layers m j g2 (Ok v2) p2 v2 h2 hu2 q2 key2 x2 s2 Kp H2 Kh2 Ng2 Hu2 AW2) as (L21 & L22 & L23). fold K2 u2 in L21, L22, L23.
    rewrite U1 in L12, L13.
    destruct (ctx _ RA) as (WA & _). pose proof WA as (TA & NA & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CA).
    destruct (ctx _ RB) as (WB & _). pose proof WB as (TB & NB & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CB).
    set (OA := do_edit K2 i2 (Kept g1 (Ok v1) p1 v1)) in *. set (OB := do_edit K1 j1 (Kept g2 (Ok v2) p2 v2)) in *.
    assert (FuK1 : found K1 u2) by (unfold found; rewrite Hu2K1; discriminate).
    assert (FuK2 : found K2 u2) by (unfold found; rewrite Hb2; discriminate).
    assert (Kh1b : kind (reup g2 u2 h1) = Round q1 key1 x1 s1) by exact Kh1.
    assert (Kb1' : kind hb1 = Round q2 key2 x2 s2) by (rewrite Kb1; exact Kh2).
    (* the inner keep joining after the outer one, the outer one joins after the inner one *)
    assert (JA : (forall f w, find (layer (reup g2 u2 h1)) f = Some w -> joins_well (answered K2 i2 g1 (Ok v1) p1) (up (reup g2 u2 h1)) hb2 f w) ->
                 forall f w, find (layer hb1) f = Some w -> joins_well (answered K1 j1 g2 (Ok v2) p2) (up hb1) hu2 f w).
    { intros AW12 f0 w0 Hf0. rewrite Ub1, joins_well_answered.
      destruct (kept_layers K2 i2 g1 (Ok v1) p1 v1 (reup g2 u2 h1) hb2 q1 key1 x1 s1 Kp2 H1b Kh1b Ng1 ltac:(rewrite Eup; exact Hb2) AW12)
        as (LA1 & LA2 & _). fold OA in LA1, LA2. rewrite Eup in LA2.
      destruct (kept_outside K2 i2 g1 (Ok v1) p1 v1 (reup g2 u2 h1) hb2 q1 key1 x1 s1 Kp2 H1b Kh1b Ng1 ltac:(rewrite Eup; exact Hb2) AW12 TA)
        as (_ & ChA & KdA). fold OA in ChA, KdA.
      assert (OK2 : forall y, In y (chain m u2) -> found K2 y /\ within K2 y g1 = false).
      { intros y Hy. split; [apply (chain_found K2 u2 y T2 FuK2); rewrite ChK2; exact Hy |].
        destruct (OnU y Hy) as (_ & Oy & _). unfold within. rewrite (ChyK2 y Hy). exact Oy. }
      apply (joins_well_ahead K1 OA u2 hu2 f0 w0 C1 CA Hu2K1).
      - destruct (OK2 u2 (chain_head m u2)) as [Fa Oa]. rewrite (ChA u2 Fa Oa), ChK2, ChK1. apply upto_round_kinds_in.
        intros y Hy. destruct (OK2 y Hy) as [Fy Oy]. rewrite (KdA y Fy Oy), (KdK2 y Hy), (KdK1 y Hy). reflexivity.
      - intros y Hy. rewrite ChK1 in Hy. apply upto_round_within in Hy. destruct (OnU y Hy) as (_ & _ & _ & Ny1 & Ny2).
        apply L13; [exact Ny1 | apply (opt_up_trans _ _ _ _ (L21 y f0 Ny2) (LA1 y f0 Ny1)) | intro E; exfalso; exact (Ny2 E)].
      - rewrite <- Hf0, <- Lb1. apply L13; [exact (fun E => N12 (eq_sym E)) | | intros _; exact (LA2 f0)].
        rewrite Lm2. apply (opt_up_trans _ _ _ _ (L22 f0) (LA1 u2 f0 Nu2g1)). }
    (* and the other way *)
    assert (JB : (forall f w, find (layer hb1) f = Some w -> joins_well (answered K1 j1 g2 (Ok v2) p2) (up hb1) hu2 f w) ->
                 forall f w, find (layer (reup g2 u2 h1)) f = Some w -> joins_well (answered K2 i2 g1 (Ok v1) p1) (up (reup g2 u2 h1)) hb2 f w).
    { intros AW21 f0 w0 Hf0. rewrite Eup, joins_well_answered.
      destruct (kept_layers K1 j1 g2 (Ok v2) p2 v2 hb1 hu2 q2 key2 x2 s2 Kp1 Hb1 Kb1' Ng2 ltac:(rewrite Ub1; exact Hu2K1) AW21)
        as (LB1 & LB2 & _). fold OB in LB1, LB2. rewrite Ub1 in LB2.
      destruct (kept_outside K1 j1 g2 (Ok v2) p2 v2 hb1 hu2 q2 key2 x2 s2 Kp1 Hb1 Kb1' Ng2 ltac:(rewrite Ub1; exact Hu2K1) AW21 TB)
        as (_ & ChB & KdB). fold OB in ChB, KdB.
      assert (OK1 : forall y, In y (chain m u2) -> found K1 y /\ within K1 y g2 = false).
      { intros y Hy. assert (Hy' : In y (chain K1 u2)) by (rewrite ChK1; exact Hy).
        split; [apply (chain_found K1 u2 y T1 FuK1 Hy') |].
        destruct (within K1 y g2) eqn:E; [| reflexivity]. exfalso.
        assert (W' : within K1 u2 g2 = true) by (apply (within_trans K1 u2 y g2 T1 FuK1); [apply within_iff, Hy' | exact E]).
        unfold within in W'. rewrite ChK1 in W'. fold (within m u2 g2) in W'. rewrite Ou2 in W'. discriminate. }
      apply (joins_well_ahead K2 OB u2 hb2 f0 w0 C2 CB Hb2).
      - destruct (OK1 u2 (chain_head m u2)) as [Fb Ob]. rewrite (ChB u2 Fb Ob), ChK1, ChK2. apply upto_round_kinds_in.
        intros y Hy. destruct (OK1 y Hy) as [Fy Oy]. rewrite (KdB y Fy Oy), (KdK1 y Hy), (KdK2 y Hy). reflexivity.
      - intros y Hy. rewrite ChK2 in Hy. apply upto_round_within in Hy. destruct (OnU y Hy) as (_ & _ & _ & Ny1 & Ny2).
        apply L23; [exact Ny2 | apply (opt_up_trans _ _ _ _ (L11 y f0 Ny1) (LB1 y f0 Ny2)) |].
        intro E. subst y. rewrite <- Lm2. apply (opt_up_trans _ _ _ _ (L11 g2 f0 (fun E => N12 (eq_sym E)))). rewrite Lb1. exact (LB2 f0).
      - rewrite <- Hf0. cbn [reup layer]. apply (opt_up_trans _ _ _ _ (L12 f0)). rewrite Lb1. exact (LB2 f0). }
    destruct (kept_split K1 j1 g2 (Ok v2) p2 v2 hb1 hu2 T1 Hb1 Ng2 ltac:(rewrite Ub1; exact Hu2K1)) as [(NA21 & f2' & w2' & EK21) | AW21];
      destruct (kept_split K2 i2 g1 (Ok v1) p1 v1 (reup g2 u2 h1) hb2 T2 H1b Ng1 ltac:(rewrite Eup; exact Hb2)) as [(NA12 & f1' & w1' & EK12) | AW12].
    + (* each refused after the other: the attempt around both fails *)
      fold OB in EK21. fold OA in EK12.
      rewrite Ub1, ArK1, (drop_answered_eq K1 j1 u g2 (Ok v2) p2 Ar _ Hj1 ltac:(rewrite Gu; exact W2RK1) W2RK1) in EK21.
      rewrite Eup, ArK2, (drop_answered_eq K2 i2 t g1 (Ok v1) p1 Ar _ Hi2 ltac:(rewrite Gt; exact W1RK2) W1RK2) in EK12.
      rewrite EK21 in NB. rewrite EK12 in NA. unfold drop in NA, NB.
      destruct (kept_fields m i g1 (Ok v1) p1 v1 h1 h2 q1 key1 x1 s1 Kp H1 Kh1 Ng1 Hu1 AW1) as (_ & _ & _ & K1x & _ & L1 & _ & K1f). fold K1 in K1x, K1f.
      assert (Bk1 : back_of K1 Ar = back_of m Ar).
      { unfold back_of. rewrite K1x, find_filter_keep_in; [reflexivity |]. intros e _ Ee. apply same_path_true in Ee. rewrite Ee.
        rewrite (same_path_ne Ar g1 (fun E => N1R (eq_sym E))). reflexivity. }
      assert (Inc1 : forall x, found m x -> within m x Ar = false -> found K1 x /\ within K1 x Ar = false).
      { intros x0 Fx Ox. assert (Nx : x0 <> g1) by (intro E; rewrite E, W1R in Ox; discriminate). split.
        - unfold found. rewrite K1f, (same_path_ne x0 g1 Nx). destruct (same_path x0 (up h1)); [discriminate |].
          destruct (find_group m x0) eqn:E; [discriminate | contradiction].
        - pose proof (kept_within m i g1 (Ok v1) p1 v1 h1 h2 q1 key1 x1 s1 Ar x0 Kp H1 Kh1 Ng1 Hu1 AW1 T1 FR (fun E => N1R (eq_sym E)) Fx Nx) as E. fold K1 in E. rewrite E. exact Ox. }
      assert (NmA : names_once (ended m Ar (Some (Clash f2' w2')) (Refused taken_back))) by (apply (names_ended_from m K1 Ar _ _ _ _ A Af1 Nm Bk1 Inc1 NB)).
      assert (NmB : names_once (ended m Ar (Some (Clash f1' w1')) (Refused taken_back)))
        by (unfold names_once; rewrite (groups_drop_w m Ar (Some (Clash f1' w1')) (Some (Clash f2' w2')) (Refused taken_back) (Refused taken_back) A); exact NmA).
      apply (meet_from K1 K2 _ _ S21 S12). rewrite EK21, EK12. unfold drop.
      eapply alike_trans'; [apply (ended_absorbs_kept m i t g1 p1 v1 h1 h2 q1 key1 x1 s1 Ar (Some (Clash f2' w2')) (Refused taken_back) W W1 Sh H1 Kh1 Ng1 Hu1 Hi Gt AW1 FR NAr W1R N1R NB NmA) |].
      eapply alike_trans'; [| apply alike_sym', (ended_absorbs_kept m j u g2 p2 v2 h2 hu2 q2 key2 x2 s2 Ar (Some (Clash f1' w1')) (Refused taken_back) W W2 Sh H2 Kh2 Ng2 Hu2 Hj Gu AW2 FR NAr W2R N2R NA NmB)].
      apply (drop_alike m m Ar); [apply machines_alike_refl, Nm | split; [exact Wo | split; [exact Xo | exact A]] | split; discriminate].
    + exfalso. apply NA21. apply JA, AW12.
    + exfalso. apply NA12. apply JB, AW21.
    + (* each joins after the other: the layers meet in either grouping *)
      apply (meet_from K1 K2 _ _ S21 S12). apply alike_sym'.
      assert (Hu' : In u (without i (tasks m))) by (apply (in_without (tasks m) i j); [exact Nij | exact Hj]).
      apply In_nth_error in Hu' as [a Ha].
      set (Rest := without a (without i (tasks m))).
      assert (Pi : Permutation (without i (tasks m)) (u :: Rest)) by (apply without_perm; exact Ha).
      assert (Pj : Permutation (without j (tasks m)) (t :: Rest)).
      { apply (without_of_perm _ _ j u Hj). eapply Permutation_trans; [apply (without_perm _ i t Hi) |].
        eapply Permutation_trans; [apply perm_skip, Pi | apply perm_swap]. }
      pose proof (kept_fields m i g1 (Ok v1) p1 v1 h1 h2 q1 key1 x1 s1 Kp H1 Kh1 Ng1 Hu1 AW1) as KA1. fold K1 in KA1.
      pose proof (kept_fields m j g2 (Ok v2) p2 v2 h2 hu2 q2 key2 x2 s2 Kp H2 Kh2 Ng2 Hu2 AW2) as KA2. fold K2 u2 in KA2.
      assert (Rt1 : rehome_task g2 u2 t = t) by (apply rehome_task_same; rewrite Gt; exact N12).
      assert (Ru2 : rehome_task g1 g2 u = u) by (apply rehome_task_same; rewrite Gu; intro E; apply N12; symmetry; exact E).
      assert (PA : Permutation (without i2 (tasks K2)) (woken (awaiting m) g2 (Ok v2) None ++ map (rehome_task g2 u2) Rest)).
      { apply (without_of_perm _ _ i2 t Hi2). rewrite (proj1 KA2).
        eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, Pj |]. cbn [map]. fold u2. rewrite Rt1. apply Permutation_sym, Permutation_middle. }
      assert (PB : Permutation (without j1 (tasks K1)) (woken (awaiting m) g1 (Ok v1) None ++ map (rehome_task g1 g2) Rest)).
      { apply (without_of_perm _ _ j1 u Hj1). rewrite (proj1 KA1), U1.
        eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, Pi |]. cbn [map]. rewrite Ru2. apply Permutation_sym, Permutation_middle. }
      apply (kept_kept_under_as m K1 K2 OA OB g1 h1 v1 None (without i (tasks m)) (without i2 (tasks K2))
               g2 h2 hu2 v2 None (without j (tasks m)) (without j1 (tasks K1)) Rest T Wp H1 Ng1 U1 H2 Ng2 Hu2 KA1 KA2);
        [intros hb Hb; fold u2 in Hb; rewrite Hb2 in Hb; injection Hb as <-; apply (kept_fields K2 i2 g1 (Ok v1) p1 v1 (reup g2 u2 h1) hb2 q1 key1 x1 s1 Kp2 H1b Kh1b Ng1 ltac:(rewrite Eup; exact Hb2) AW12) |
         intros hb Hb; rewrite Hb1 in Hb; injection Hb as <-; apply (kept_fields K1 j1 g2 (Ok v2) p2 v2 hb1 hu2 q2 key2 x2 s2 Kp1 Hb1 Kb1' Ng2 ltac:(rewrite Ub1; exact Hu2K1) AW21) |
         exact PA | exact PB | | | exact NA | exact NB];
        intros f o a0 Eo Ea; first [pose proof (proj2 (AW1 f a0 Ea)) as J | pose proof (proj2 (AW2 f a0 Ea)) as J]; cbv beta in J; rewrite Eo in J; exact J.
Qed.

(* One round strictly inside the other, not right under it. Each keep
   joins into a group of its own, and each is judged after the other as
   before: the outer keep reads nothing the inner one changes, and past
   the outer round the inner one reads only facts no layer there holds
   (`held_kept_inside`). So each refuses in either order or in neither.
   The attempt the inner one fails is the outer one's, or a drop inside
   the outer round, which meets its keep as a drop does. *)
Lemma meet_kept_kept_below m i t j u e1 e2 g1 r1 p1 v1 g2 r2 p2 v2 h1 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Kept g1 r1 p1 v1 -> resolve m u e2 = Kept g2 r2 p2 v2 ->
  within m g1 g2 = true -> g1 <> g2 -> find_group m g1 = Some h1 -> up h1 <> g2 ->
  meet (do_edit m i (Kept g1 r1 p1 v1)) (do_edit m j (Kept g2 r2 p2 v2)).
Proof.
  intros R Nij Hi Hj D1 D2 R1 R2 W12 N12 H1 U1.
  destruct (kept_facts m i t e1 g1 r1 p1 v1 R Hi D1 R1) as (h1' & q1 & key1 & x1 & s1 & Ee1 & Gt & Er1 & H1' & Kh1 & _).
  rewrite H1 in H1'. injection H1' as <-.
  destruct (kept_facts m j u e2 g2 r2 p2 v2 R Hj D2 R2) as (h2 & q2 & key2 & x2 & s2 & Ee2 & Gu & Er2 & H2 & Kh2 & _).
  subst r1 r2.
  destruct (ctx m R) as (W & P & X). pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _ & _ & _ & C).
  pose proof W as (_ & _ & _ & _ & _ & _ & Wo & _ & _ & _ & Xo & _ & _ & _).
  pose proof X as (X1 & _).
  pose proof (reached_shaped m R) as (Rt & Sh & Bu).
  pose proof (reached_gives_back_inside m R) as I.
  pose proof (reached_layers_on_way improve final whole cells_of shape_of rule declare m R) as Lw.
  pose proof (reached_owned_in_try improve final whole cells_of shape_of rule declare m R) as Ot.
  pose proof (reached_root_cells_home improve final whole cells_of shape_of rule declare m R) as Rc.
  pose proof (wf_keepable m W) as Kp.
  assert (Ht_in : In t (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Hu_in : In u (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Ng1 : g1 <> []) by (rewrite <- Gt; apply X1, Ht_in).
  assert (Ng2 : g2 <> []) by (rewrite <- Gu; apply X1, Hu_in).
  assert (F1 : found m g1) by (unfold found; rewrite H1; discriminate).
  assert (F2 : found m g2) by (unfold found; rewrite H2; discriminate).
  pose proof H2 as H2'. apply find_group_some in H2' as [In2 Gh2].
  assert (Tg1 : through m g1 = true) by (unfold through, kind_of; rewrite H1, Kh1; reflexivity).
  assert (O21 : within m g2 g1 = false).
  { destruct (within m g2 g1) eqn:E; [| reflexivity]. exfalso. exact (N12 (within_antisym m g1 g2 T F1 W12 E)). }
  set (u1 := up h1) in *. set (u2 := up h2) in *.
  assert (E1 : up_of m g1 = u1) by (unfold up_of; rewrite H1; reflexivity).
  assert (E2 : up_of m g2 = u2) by (unfold up_of; rewrite H2; reflexivity).
  assert (Fu1 : found m u1) by (rewrite <- E1; apply found_up; assumption).
  assert (Fu2 : found m u2) by (rewrite <- E2; apply found_up; assumption).
  destruct (find_group m u1) as [hu1 |] eqn:Hu1; [| contradiction].
  destruct (find_group m u2) as [hu2 |] eqn:Hu2; [| contradiction].
  assert (Ou1 : within m u1 g1 = false) by (rewrite <- E1; apply up_not_within; assumption).
  assert (Ou2 : within m u2 g2 = false) by (rewrite <- E2; apply up_not_within; assumption).
  assert (Wu1 : within m u1 g2 = true) by (rewrite <- E1; apply within_up_of; assumption).
  assert (Nu1 : u1 <> []).
  { intro E. rewrite E in Wu1. apply within_iff in Wu1. rewrite (chain_root m T) in Wu1. destruct Wu1 as [E' | []]. exact (Ng2 (eq_sym E')). }
  assert (Nu2 : u2 <> []).
  { intro E. destruct (sees_under m P h2 In2 ltac:(rewrite Gh2; exact Ng2) E) as [q' Kq]. rewrite Kh2 in Kq. discriminate. }
  assert (Ou21 : within m u2 g1 = false).
  { destruct (within m u2 g1) eqn:E; [| reflexivity]. rewrite (within_trans m u2 g1 g2 T Fu2 E W12) in Ou2. discriminate. }
  assert (Nu1g1 : u1 <> g1) by (intro E; rewrite E, within_refl in Ou1; discriminate).
  assert (Nu2g1 : u2 <> g1) by (intro E; rewrite E, within_refl in Ou21; discriminate).
  assert (Nu2g2 : u2 <> g2) by (intro E; rewrite E, within_refl in Ou2; discriminate).
  assert (Nu2u1 : u2 <> u1) by (intro E; rewrite E, Wu1 in Ou2; discriminate).
  assert (OnU : forall y, In y (chain m u2) -> found m y /\ within m y g1 = false /\ y <> u1).
  { intros y Hy. assert (Fy : found m y) by (apply (chain_found m u2 y T Fu2 Hy)).
    assert (Oy2 : within m y g2 = false).
    { destruct (within m y g2) eqn:E; [| reflexivity]. rewrite (within_trans m u2 y g2 T Fu2 (proj2 (within_iff m u2 y) Hy) E) in Ou2. discriminate. }
    split; [exact Fy | split].
    - destruct (within m y g1) eqn:E; [| reflexivity]. rewrite (within_trans m y g1 g2 T Fy E W12) in Oy2. discriminate.
    - intro E. rewrite E, Wu1 in Oy2. discriminate. }
  (* the attempts around each round *)
  destruct (attempt_of_props m u2 T P Fu2) as (WR & FR & KR & NR0 & LR). set (Ar := attempt_of m u2) in *.
  destruct (attempt_of_props m u1 T P Fu1) as (WA1 & FA1 & KA1 & NA10 & LA1). set (A1 := attempt_of m u1) in *.
  assert (NAr : Ar <> []) by (apply NR0, Nu2).
  assert (NA1 : A1 <> []) by (apply NA10, Nu1).
  assert (Wg1u1 : within m g1 u1 = true) by (rewrite (within_step m g1 u1 T F1 Ng1), E1, within_refl, orb_true_r; reflexivity).
  assert (Wg2u2 : within m g2 u2 = true) by (rewrite (within_step m g2 u2 T F2 Ng2), E2, within_refl, orb_true_r; reflexivity).
  assert (W2R : within m g2 Ar = true) by (apply (within_trans m g2 u2 Ar T F2 Wg2u2 WR)).
  assert (W1R : within m g1 Ar = true) by (apply (within_trans m g1 g2 Ar T F1 W12 W2R)).
  assert (W1A1 : within m g1 A1 = true) by (apply (within_trans m g1 u1 A1 T F1 Wg1u1 WA1)).
  assert (WA1R : within m A1 Ar = true) by (apply LA1; [apply (within_trans m u1 g2 Ar T Fu1 Wu1 W2R) | exact KR]).
  assert (NR : forall g h q key x s a, find_group m g = Some h -> kind h = Round q key x s -> no_round (kind_of m a) -> g <> a).
  { intros g h q key x s a0 Hg Kh Ka E. rewrite <- E in Ka. unfold kind_of in Ka. rewrite Hg, Kh in Ka. exact Ka. }
  assert (N1R : g1 <> Ar) by (apply (NR g1 h1 _ _ _ _ Ar H1 Kh1 KR)).
  assert (N2R : g2 <> Ar) by (apply (NR g2 h2 _ _ _ _ Ar H2 Kh2 KR)).
  assert (N1A1 : g1 <> A1) by (apply (NR g1 h1 _ _ _ _ A1 H1 Kh1 KA1)).
  assert (N2A1 : g2 <> A1) by (apply (NR g2 h2 _ _ _ _ A1 H2 Kh2 KA1)).
  (* the inner attempt is the outer one, or inside the outer round *)
  assert (EA : A1 = Ar \/ (within m A1 g2 = true /\ within m g2 A1 = false)).
  { destruct (within m A1 g2) eqn:E.
    - right. split; [reflexivity |]. destruct (within m g2 A1) eqn:E'; [| reflexivity].
      exfalso. exact (N2A1 (eq_sym (within_antisym m A1 g2 T FA1 E E'))).
    - left. destruct (comparable_within m u1 g2 A1 T Fu1 Wu1 WA1) as [W' | W']; [| rewrite W' in E; discriminate].
      assert (Wu2A1 : within m u2 A1 = true) by (rewrite <- E2; apply within_up_of; assumption).
      apply (within_antisym m A1 Ar T FA1 WA1R). apply LR; [exact Wu2A1 | exact KA1]. }
  set (K1 := do_edit m i (Kept g1 (Ok v1) p1 v1)). set (K2 := do_edit m j (Kept g2 (Ok v2) p2 v2)).
  assert (Rm1 : reached K1) by (apply (reached_edit m i t e1); assumption).
  assert (Rm2 : reached K2) by (apply (reached_edit m j u e2); assumption).
  destruct (ctx K1 Rm1) as (W1 & P1 & _). destruct (ctx K2 Rm2) as (W2 & P2 & _).
  pose proof W1 as (T1 & Nm1 & _ & _ & _ & _ & Wo1 & _ & _ & _ & Xo1 & _ & Af1 & _ & _ & _ & C1).
  pose proof W2 as (T2 & Nm2 & _ & _ & _ & _ & Wo2 & _ & _ & _ & Xo2 & _ & Af2 & _ & _ & _ & C2).
  pose proof (wf_keepable K1 W1) as Kp1. pose proof (wf_keepable K2 W2) as Kp2.
  (* the inner round kept: the outer one is where it was, judged as it was *)
  assert (After1 : (forall f w, find (layer h1) f = Some w -> joins_well (answered m i g1 (Ok v1) p1) u1 hu1 f w) ->
            exists j1, find_group K1 g2 = Some h2 /\ find_group K1 u2 = Some hu2 /\ nth_error (tasks K1) j1 = Some u /\
              does K1 (do_edit K1 j1 (Kept g2 (Ok v2) p2 v2)) /\ reached (do_edit K1 j1 (Kept g2 (Ok v2) p2 v2)) /\
              (forall f w, joins_well (answered K1 j1 g2 (Ok v2) p2) u2 hu2 f w <-> joins_well (answered m j g2 (Ok v2) p2) u2 hu2 f w) /\
              attempt_of K1 u2 = Ar /\ within K1 g2 Ar = true).
  { intro AW1.
    destruct (kept_fields m i g1 (Ok v1) p1 v1 h1 hu1 q1 key1 x1 s1 Kp H1 Kh1 Ng1 Hu1 AW1) as (K1t & _ & _ & _ & _ & L1 & _ & K1f).
    fold K1 u1 in K1t, K1f.
    destruct (kept_outside m i g1 (Ok v1) p1 v1 h1 hu1 q1 key1 x1 s1 Kp H1 Kh1 Ng1 Hu1 AW1 T1) as (Sm1 & Ch1 & Kd1). fold K1 in Sm1, Ch1, Kd1.
    assert (H2K1 : find_group K1 g2 = Some h2) by (rewrite (Sm1 g2 F2 O21 (fun E => U1 (eq_sym E))); exact H2).
    assert (Hu2K1 : find_group K1 u2 = Some hu2) by (rewrite (Sm1 u2 Fu2 Ou21 Nu2u1); exact Hu2).
    assert (Ru : rehome_task g1 u1 u = u) by (apply rehome_task_same; rewrite Gu; exact (fun E => N12 (eq_sym E))).
    assert (Hj1 : In u (tasks K1)) by (rewrite K1t; apply in_or_app; right; rewrite <- Ru; apply in_map, (in_without (tasks m) i j); [exact Nij | exact Hj]).
    apply In_nth_error in Hj1 as [j1 Hj1].
    assert (D21 : decide K1 j1 u = Some e2) by (rewrite Ee2 in D2 |- *; apply (decide_main_after m K1 j j1 u g2 (Ok v2) p2 D2)).
    assert (R21 : resolve K1 u e2 = Kept g2 (Ok v2) p2 v2) by (apply (resolve_kept_after m K1 u e2 g2 (Ok v2) p2 v2 h2 h2 R2 H2 H2K1 eq_refl)).
    assert (ChU : chain K1 u2 = chain m u2) by (apply Ch1; [exact Fu2 | exact Ou21]).
    assert (KdU : forall y, In y (chain m u2) -> kind_of K1 y = kind_of m y) by (intros y Hy; destruct (OnU y Hy) as (Fy & Oy & _); apply Kd1; assumption).
    exists j1. split; [exact H2K1 | split; [exact Hu2K1 | split; [exact Hj1 | split; [apply (step_from K1 j1 u e2 _ Nm1 Hj1 D21 R21) |]]]].
    split; [apply (reached_edit K1 j1 u e2); assumption |].
    split.
    { intros f w. rewrite !joins_well_answered. apply joins_well_eq; [| reflexivity].
      rewrite ChU, (upto_round_kinds_in m K1 (chain m u2) KdU). apply held_in_layers. intros y Hy. apply upto_round_within in Hy.
      destruct (OnU y Hy) as (Fy & Oy & Ny). unfold layer_of. rewrite (Sm1 y Fy Oy Ny). reflexivity. }
    split; [apply attempt_of_same; [exact ChU | exact KdU] |].
    pose proof (kept_within m i g1 (Ok v1) p1 v1 h1 hu1 q1 key1 x1 s1 Ar g2 Kp H1 Kh1 Ng1 Hu1 AW1 T1 FR (fun E => N1R (eq_sym E)) F2 (fun E => N12 (eq_sym E))) as E.
    fold K1 in E. rewrite E. exact W2R. }
  (* the outer round kept: the inner one is where it was, judged as it was *)
  assert (After2 : (forall f w, find (layer h2) f = Some w -> joins_well (answered m j g2 (Ok v2) p2) u2 hu2 f w) ->
            exists i2, find_group K2 g1 = Some h1 /\ find_group K2 u1 = Some (reup g2 u2 hu1) /\ nth_error (tasks K2) i2 = Some t /\
              does K2 (do_edit K2 i2 (Kept g1 (Ok v1) p1 v1)) /\ reached (do_edit K2 i2 (Kept g1 (Ok v1) p1 v1)) /\
              (forall f w, find (layer h1) f = Some w ->
                 joins_well (answered K2 i2 g1 (Ok v1) p1) u1 (reup g2 u2 hu1) f w <-> joins_well (answered m i g1 (Ok v1) p1) u1 hu1 f w) /\
              attempt_of K2 u1 = A1 /\ within K2 g1 A1 = true).
  { intro AW2.
    destruct (kept_fields m j g2 (Ok v2) p2 v2 h2 hu2 q2 key2 x2 s2 Kp H2 Kh2 Ng2 Hu2 AW2) as (K2t & _ & _ & _ & _ & L2 & _ & K2f).
    fold K2 u2 in K2t, K2f.
    assert (H1K2 : find_group K2 g1 = Some h1).
    { rewrite K2f, (same_path_ne g1 g2 N12), (same_path_ne g1 u2 (fun E => Nu2g1 (eq_sym E))), H1. cbn. rewrite reup_same; [reflexivity | exact U1]. }
    assert (Hu1K2 : find_group K2 u1 = Some (reup g2 u2 hu1)).
    { rewrite K2f, (same_path_ne u1 g2 (fun E => U1 E)), (same_path_ne u1 u2 (fun E => Nu2u1 (eq_sym E))), Hu1. reflexivity. }
    assert (Rt0 : rehome_task g2 u2 t = t) by (apply rehome_task_same; rewrite Gt; exact N12).
    assert (Hi2 : In t (tasks K2)) by (rewrite K2t; apply in_or_app; right; rewrite <- Rt0; apply in_map, (in_without (tasks m) j i); [congruence | exact Hi]).
    apply In_nth_error in Hi2 as [i2 Hi2].
    assert (D12 : decide K2 i2 t = Some e1) by (rewrite Ee1 in D1 |- *; apply (decide_main_after m K2 i i2 t g1 (Ok v1) p1 D1)).
    assert (R12 : resolve K2 t e1 = Kept g1 (Ok v1) p1 v1) by (apply (resolve_kept_after m K2 t e1 g1 (Ok v1) p1 v1 h1 h1 R1 H1 H1K2 eq_refl)).
    exists i2. split; [exact H1K2 | split; [exact Hu1K2 | split; [exact Hi2 | split; [apply (step_from K2 i2 t e1 _ Nm2 Hi2 D12 R12) |]]]].
    split; [apply (reached_edit K2 i2 t e1); assumption |].
    split.
    { intros f w Hw. rewrite !joins_well_answered. apply joins_well_eq; [| reflexivity].
      apply (held_kept_inside m j g2 (Ok v2) p2 v2 h2 hu2 q2 key2 x2 s2 u1 u f W Hu_in Gu H2 Kh2 Ng2 Hu2 AW2 T2 Fu1 Wu1 (fun E => U1 E)).
      intros l El NT. apply (layer_fact_inside m g2 g1 h1 l f w W Lw Ot Rc Bu Ng2 H1 Ng1 Tg1 El NT Hw). }
    split.
    - pose proof (attempt_kept_inside m j g2 (Ok v2) p2 v2 h2 hu2 q2 key2 x2 s2 u1 Kp Rt H2 Kh2 Ng2 Hu2 AW2 T2 Fu1 Wu1) as E.
      fold K2 u2 in E. rewrite (into_away g2 u2 u1 (fun E' => U1 E')) in E. exact E.
    - pose proof (kept_within m j g2 (Ok v2) p2 v2 h2 hu2 q2 key2 x2 s2 A1 g1 Kp H2 Kh2 Ng2 Hu2 AW2 T2 FA1 (fun E => N2A1 (eq_sym E)) F1 N12) as E.
      fold K2 in E. rewrite E. exact W1A1. }
  destruct (kept_split m j g2 (Ok v2) p2 v2 h2 hu2 T H2 Ng2 Hu2) as [(NA2 & f2 & w2 & EK2) | AW2];
    destruct (kept_split m i g1 (Ok v1) p1 v1 h1 hu1 T H1 Ng1 Hu1) as [(NA1' & f1 & w1 & EK1) | AW1].
  - (* both refused where they stand *)
    fold K1 u1 in EK1. fold K2 u2 in EK2. fold A1 in EK1.
    rewrite (drop_answered_eq m i t g1 (Ok v1) p1 A1 _ Hi ltac:(rewrite Gt; exact W1A1) W1A1) in EK1.
    rewrite (drop_answered_eq m j u g2 (Ok v2) p2 Ar _ Hj ltac:(rewrite Gu; exact W2R) W2R) in EK2.
    assert (EK1d : K1 = ended m A1 (Some (Clash f1 w1)) (Refused taken_back)) by (rewrite EK1; reflexivity).
    destruct EA as [EA | (WA1g2 & OA1g2)].
    + (* one attempt fails *)
      exists K1, K2. split; [left; reflexivity | split; [left; reflexivity |]].
      rewrite EK1, EK2, EA. apply (drop_alike m m Ar); [apply machines_alike_refl, Nm | split; [exact Wo | split; [exact Xo | exact A]] | split; discriminate].
    + (* the inner attempt is inside the outer round, which then fails as well *)
      assert (Hj1 : In u (tasks K1)) by (rewrite EK1d; apply in_drop_tasks; [exact A | exact Hu_in | rewrite Gu; exact OA1g2]).
      apply In_nth_error in Hj1 as [j1 Hj1].
      destruct (dropped_round m A1 (Some (Clash f1 w1)) (Refused taken_back) g2 h2 hu2 j j1 v2 p2 W ltac:(rewrite <- EK1d; exact Nm1)
                  ltac:(rewrite <- EK1d; exact T1) H2 Hu2 Ng2 OA1g2) as (H2d & Hu2d & Ad & Wd & Jd).
      rewrite <- EK1d in H2d, Hu2d, Ad, Wd, Jd.
      assert (S21 : does K1 (do_edit K1 j1 (Kept g2 (Ok v2) p2 v2))).
      { apply (step_from K1 j1 u e2 _ Nm1 Hj1).
        - rewrite Ee2 in D2 |- *. apply (decide_main_after m K1 j j1 u g2 (Ok v2) p2 D2).
        - apply (resolve_kept_after m K1 u e2 g2 (Ok v2) p2 v2 h2 h2 R2 H2 H2d eq_refl). }
      destruct (kept_split K1 j1 g2 (Ok v2) p2 v2 h2 hu2 T1 H2d Ng2 Hu2d) as [(_ & f & w0 & E) | AW]; [| exfalso; apply NA2; intros f w0 H; apply Jd, AW, H].
      fold u2 in E, Ad. fold Ar in Ad. rewrite Ad, (drop_answered_eq K1 j1 u g2 (Ok v2) p2 Ar _ Hj1 ltac:(rewrite Gu, Wd; exact W2R) ltac:(rewrite Wd; exact W2R)) in E.
      assert (NA1R : A1 <> Ar) by (intro E'; rewrite E' in WA1g2; rewrite (within_antisym m Ar g2 T FR WA1g2 W2R) in N2R; exact (N2R eq_refl)).
      assert (WK1' : wf improve (ended m A1 (Some (Clash f1 w1)) (Refused taken_back))) by (rewrite <- EK1d; exact W1).
      exists (do_edit K1 j1 (Kept g2 (Ok v2) p2 v2)), K2. split; [right; exact S21 | split; [left; reflexivity |]].
      rewrite E, EK2. unfold drop. rewrite EK1d.
      apply (drop_absorbs_drop m Ar A1 (Some (Clash f w0)) (Some (Clash f2 w2)) (Some (Clash f1 w1)) (Refused taken_back) (Refused taken_back)
               W WK1' I FR FA1 NAr WA1R NA1R).
      intros qb Kb. unfold kind_of in Kb. destruct (find_group m A1) as [ha |] eqn:Ea; [| discriminate].
      pose proof Ea as Ea'. apply find_group_some in Ea' as [Ina Ga].
      assert (Ua : up_of m A1 = []) by (unfold up_of; rewrite Ea; exact (Bu ha qb Ina Kb)).
      pose proof WA1R as Wa. apply within_iff in Wa. rewrite (chain_under_root m A1 T FA1 NA1 Ua) in Wa.
      destruct Wa as [E' | [E' | []]]; [exact (NA1R E') | exact (NAr (eq_sym E'))].
  - (* the outer round refused, the inner one kept: the outer one is refused again *)
    fold K2 u2 in EK2. rewrite (drop_answered_eq m j u g2 (Ok v2) p2 Ar _ Hj ltac:(rewrite Gu; exact W2R) W2R) in EK2.
    destruct (After1 AW1) as (j1 & H2K1 & Hu2K1 & Hj1 & S21 & RB & Jq & ArK1 & W2RK1).
    destruct (kept_split K1 j1 g2 (Ok v2) p2 v2 h2 hu2 T1 H2K1 Ng2 Hu2K1) as [(_ & f2' & w2' & EK21) | AW21];
      [| exfalso; apply NA2; intros f w H; apply Jq, AW21, H].
    fold u2 in EK21. rewrite ArK1, (drop_answered_eq K1 j1 u g2 (Ok v2) p2 Ar _ Hj1 ltac:(rewrite Gu; exact W2RK1) W2RK1) in EK21.
    destruct (ctx _ RB) as ((_ & NB & _) & _). rewrite EK21 in NB. unfold drop in NB.
    assert (NmA : names_once (ended m Ar (Some (Clash f2' w2')) (Refused taken_back))).
    { unfold names_once. rewrite (groups_drop_w m Ar (Some (Clash f2' w2')) (Some (Clash f2 w2)) (Refused taken_back) (Refused taken_back) A).
      rewrite EK2 in Nm2. exact Nm2. }
    exists (do_edit K1 j1 (Kept g2 (Ok v2) p2 v2)), K2. split; [right; exact S21 | split; [left; reflexivity |]].
    rewrite EK21, EK2. unfold drop.
    eapply alike_trans'; [apply (ended_absorbs_kept m i t g1 p1 v1 h1 hu1 q1 key1 x1 s1 Ar (Some (Clash f2' w2')) (Refused taken_back) W W1 Sh H1 Kh1 Ng1 Hu1 Hi Gt AW1 FR NAr W1R N1R NB NmA) |].
    apply (drop_alike m m Ar); [apply machines_alike_refl, Nm | split; [exact Wo | split; [exact Xo | exact A]] | split; discriminate].
  - (* the inner round refused, the outer one kept: the inner one is refused again *)
    fold K1 u1 in EK1. fold A1 in EK1.
    rewrite (drop_answered_eq m i t g1 (Ok v1) p1 A1 _ Hi ltac:(rewrite Gt; exact W1A1) W1A1) in EK1.
    assert (EK1d : K1 = ended m A1 (Some (Clash f1 w1)) (Refused taken_back)) by (rewrite EK1; reflexivity).
    destruct (After2 AW2) as (i2 & H1K2 & Hu1K2 & Hi2 & S12 & RA & Jq & ArK2 & W1A1K2).
    destruct (kept_split K2 i2 g1 (Ok v1) p1 v1 h1 (reup g2 u2 hu1) T2 H1K2 Ng1 Hu1K2) as [(_ & f1' & w1' & EK12) | AW12];
      [| exfalso; apply NA1'; intros f w H; apply (Jq f w H), AW12, H].
    fold u1 in EK12. rewrite ArK2, (drop_answered_eq K2 i2 t g1 (Ok v1) p1 A1 _ Hi2 ltac:(rewrite Gt; exact W1A1K2) W1A1K2) in EK12.
    destruct (ctx _ RA) as ((_ & NA & _) & _). rewrite EK12 in NA. unfold drop in NA.
    destruct EA as [EA | (WA1g2 & OA1g2)].
    + (* one attempt: it takes the outer keep with it *)
      assert (NmB : names_once (ended m Ar (Some (Clash f1' w1')) (Refused taken_back))).
      { unfold names_once. rewrite (groups_drop_w m Ar (Some (Clash f1' w1')) (Some (Clash f1 w1)) (Refused taken_back) (Refused taken_back) A).
        rewrite EK1, EA in Nm1. exact Nm1. }
      rewrite EA in NA.
      exists K1, (do_edit K2 i2 (Kept g1 (Ok v1) p1 v1)). split; [left; reflexivity | split; [right; exact S12 |]].
      rewrite EK12, EK1, EA. unfold drop. apply alike_sym'.
      eapply alike_trans'; [apply (ended_absorbs_kept m j u g2 p2 v2 h2 hu2 q2 key2 x2 s2 Ar (Some (Clash f1' w1')) (Refused taken_back) W W2 Sh H2 Kh2 Ng2 Hu2 Hj Gu AW2 FR NAr W2R N2R NA NmB) |].
      apply (drop_alike m m Ar); [apply machines_alike_refl, Nm | split; [exact Wo | split; [exact Xo | exact A]] | split; discriminate].
    + (* a drop inside the outer round: it meets the outer keep as a drop does *)
      assert (WE : wf improve (ended m A1 (Some (Clash f1 w1)) (Refused taken_back))) by (rewrite <- EK1d; exact W1).
      assert (Hj1 : In u (tasks K1)) by (rewrite EK1d; apply in_drop_tasks; [exact A | exact Hu_in | rewrite Gu; exact OA1g2]).
      apply In_nth_error in Hj1 as [j1 Hj1].
      destruct (dropped_round m A1 (Some (Clash f1 w1)) (Refused taken_back) g2 h2 hu2 j j1 v2 p2 W ltac:(rewrite <- EK1d; exact Nm1)
                  ltac:(rewrite <- EK1d; exact T1) H2 Hu2 Ng2 OA1g2) as (H2d & Hu2d & _ & _ & Jd).
      assert (D21 : decide K1 j1 u = Some e2) by (rewrite Ee2 in D2 |- *; apply (decide_main_after m K1 j j1 u g2 (Ok v2) p2 D2)).
      assert (R21 : resolve K1 u e2 = Kept g2 (Ok v2) p2 v2) by (rewrite EK1d; apply (resolve_kept_after m _ u e2 g2 (Ok v2) p2 v2 h2 h2 R2 H2 H2d eq_refl)).
      pose proof (step_from K1 j1 u e2 _ Nm1 Hj1 D21 R21) as S21.
      assert (RB : reached (do_edit K1 j1 (Kept g2 (Ok v2) p2 v2))) by (apply (reached_edit K1 j1 u e2); assumption).
      destruct (ctx _ RB) as ((_ & NB & _) & _).
      assert (NB' : names_once (ended K2 A1 (Some (Clash f1 w1)) (Refused taken_back))).
      { unfold names_once. rewrite (groups_drop_w K2 A1 (Some (Clash f1 w1)) (Some (Clash f1' w1')) (Refused taken_back) (Refused taken_back) Af2). exact NA. }
      apply (meet_from K1 K2 _ _ S21 S12). rewrite EK12. unfold drop.
      eapply alike_trans';
        [| apply (drop_alike K2 K2 A1 (Some (Clash f1 w1)) (Some (Clash f1' w1'))); [apply machines_alike_refl, Nm2 | split; [exact Wo2 | split; [exact Xo2 | exact Af2]] | split; discriminate]].
      rewrite EK1d in Hj1, NB |- *.
      apply (ended_kept_alike m A1 (Some (Clash f1 w1)) (Refused taken_back) j u j1 g2 p2 v2 h2 hu2 q2 key2 x2 s2 W WE W2 I Sh H2 Kh2 Ng2 Hu2 Hj Gu Hj1 AW2
               (fun f w0 H => proj2 (Jd f w0) (AW2 f w0 H)) NB NB' FA1 NA1 OA1g2
               (back_not_holder m A1 (Some (Clash f1 w1)) (Refused taken_back) g2 u W WE FA1 Hu_in Gu WA1g2 OA1g2)).
  - (* both kept where they stand: each joins after the other, into a group of its own *)
    destruct (After1 AW1) as (j1 & H2K1 & Hu2K1 & Hj1 & S21 & RB & Jq1 & _ & _).
    destruct (After2 AW2) as (i2 & H1K2 & Hu1K2 & Hi2 & S12 & RA & Jq2 & _ & _).
    destruct (kept_split K1 j1 g2 (Ok v2) p2 v2 h2 hu2 T1 H2K1 Ng2 Hu2K1) as [(NA21 & _) | AW21];
      [exfalso; apply NA21; intros f w H; apply Jq1, AW2, H |].
    destruct (kept_split K2 i2 g1 (Ok v1) p1 v1 h1 (reup g2 u2 hu1) T2 H1K2 Ng1 Hu1K2) as [(NA12 & _) | AW12];
      [exfalso; apply NA12; intros f w H; apply (Jq2 f w H), AW1, H |].
    destruct (ctx _ RA) as ((_ & NA & _) & _). destruct (ctx _ RB) as ((_ & NB & _) & _).
    apply (meet_from K1 K2 _ _ S21 S12). apply alike_sym'.
    assert (Hu' : In u (without i (tasks m))) by (apply (in_without (tasks m) i j); [exact Nij | exact Hj]).
    apply In_nth_error in Hu' as [a Ha].
    set (Rest := without a (without i (tasks m))).
    assert (Pi : Permutation (without i (tasks m)) (u :: Rest)) by (apply without_perm; exact Ha).
    assert (Pj : Permutation (without j (tasks m)) (t :: Rest)).
    { apply (without_of_perm _ _ j u Hj). eapply Permutation_trans; [apply (without_perm _ i t Hi) |].
      eapply Permutation_trans; [apply perm_skip, Pi | apply perm_swap]. }
    pose proof (kept_fields m i g1 (Ok v1) p1 v1 h1 hu1 q1 key1 x1 s1 Kp H1 Kh1 Ng1 Hu1 AW1) as KA1'. fold K1 u1 in KA1'.
    pose proof (kept_fields m j g2 (Ok v2) p2 v2 h2 hu2 q2 key2 x2 s2 Kp H2 Kh2 Ng2 Hu2 AW2) as KA2'. fold K2 u2 in KA2'.
    assert (Rt1 : rehome_task g2 u2 t = t) by (apply rehome_task_same; rewrite Gt; exact N12).
    assert (Ru2 : rehome_task g1 u1 u = u) by (apply rehome_task_same; rewrite Gu; intro E; apply N12; symmetry; exact E).
    assert (PA : Permutation (without i2 (tasks K2)) (woken (awaiting m) g2 (Ok v2) None ++ map (rehome_task g2 u2) Rest)).
    { apply (without_of_perm _ _ i2 t Hi2). rewrite (proj1 KA2').
      eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, Pj |]. cbn [map]. fold u2. rewrite Rt1. apply Permutation_sym, Permutation_middle. }
    assert (PB : Permutation (without j1 (tasks K1)) (woken (awaiting m) g1 (Ok v1) None ++ map (rehome_task g1 u1) Rest)).
    { apply (without_of_perm _ _ j1 u Hj1). rewrite (proj1 KA1').
      eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, Pi |]. cbn [map]. fold u1. rewrite Ru2. apply Permutation_sym, Permutation_middle. }
    apply (kept_kept_nested_as m K1 K2 _ _ g1 h1 hu1 v1 None (without i (tasks m)) (without i2 (tasks K2))
             g2 h2 hu2 v2 None (without j (tasks m)) (without j1 (tasks K1)) Rest T Wp H1 Ng1 Hu1 H2 Ng2 Hu2 W12 N12 U1 KA1' KA2'
             (kept_fields K2 i2 g1 (Ok v1) p1 v1 h1 (reup g2 u2 hu1) q1 key1 x1 s1 Kp2 H1K2 Kh1 Ng1 Hu1K2 AW12)
             (kept_fields K1 j1 g2 (Ok v2) p2 v2 h2 hu2 q2 key2 x2 s2 Kp1 H2K1 Kh2 Ng2 Hu2K1 AW21) PA PB NA NB).
Qed.

(* A value joined into a fact is above what was held, and so is what
   was held, where the join goes through. *)
Lemma merged_up f a b :
  (forall o x, a = Some o -> b = Some x -> improve f o x <> None) ->
  opt_up f a (merged f a b) /\ opt_up f b (merged f a b).
Proof.
  intro J. unfold DiamondGroups.merged. destruct a as [o |], b as [x |]; cbn.
  - specialize (J o x eq_refl eq_refl). destruct (improve f o x) as [z |] eqn:E; [| contradiction].
    destruct (join_upper improve laws f o x z E) as [U1 U2]. split; [exists z | exists z]; split; (reflexivity || assumption).
  - split; [exists o; split; [reflexivity | apply (up_refl improve laws)] | exact Logic.I].
  - split; [exact Logic.I | exists x; split; [reflexivity | apply (up_refl improve laws)]].
  - split; exact Logic.I.
Qed.

(* What is joined is below anything above both values. *)
Lemma merged_least f a b z :
  (forall o x, a = Some o -> b = Some x -> improve f o x <> None) ->
  opt_up f a z -> opt_up f b z -> opt_up f (merged f a b) z.
Proof.
  intros J Ua Ub. unfold DiamondGroups.merged. destruct a as [o |], b as [x |]; cbn in *; try assumption.
  specialize (J o x eq_refl eq_refl). destruct (improve f o x) as [y |] eqn:E; [| contradiction].
  destruct Ua as (z1 & -> & U1). destruct Ub as (z2 & E2 & U2). injection E2 as <-.
  exists z1. split; [reflexivity | apply (opt_up_join f o y x z1 E U1 U2)].
Qed.

(* A settled group strictly inside a round kept by its group step, and
   the round kept by its body. The group's keep always joins, before the
   round's keep and after it. The round's keep refuses before the group's
   step as after it, its layer only grown, and the attempt that fails
   takes the group's keep with it. Where both join: right under the round,
   the layers join into the group around the round in either grouping, and
   the round's keep joins after the group's step since the machine past the
   other order holds both; deeper, each keep joins into a group of its
   own. *)
Lemma meet_keep_kept_inside m j u e c v pp g h w :
  reached m -> nth_error (tasks m) j = Some u -> decide m j u = Some e -> resolve m u e = Kept c (Ok v) pp v ->
  find_group m g = Some h -> g <> [] -> settled m g = true -> plan_of m g h = Some (pKeep w) ->
  within m (group_of u) g = false -> within m g (group_of u) = true ->
  meet (do_edit m j (Kept c (Ok v) pp v)) (keep m g w).
Proof.
  intros R Hj D Re Hg Ng Sg Pl Ou0' Ogu'.
  destruct (kept_facts m j u e c (Ok v) pp v R Hj D Re) as (hc & q & key & x & s & Ee & Gu & _ & Hc & Kh & _).
  assert (Ou : within m c g = false) by (rewrite <- Gu; exact Ou0').
  assert (Ogu : within m g c = true) by (rewrite <- Gu; exact Ogu').
  destruct (gctx m R) as (W & Ps & X & _ & _ & I & Rt & Sh).
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & _ & _ & _ & _ & _ & A & _ & _ & _ & C).
  pose proof W as (_ & _ & _ & _ & _ & _ & Wo & _ & _ & _ & Xo & _ & _ & _).
  pose proof (wf_keepable m W) as Kp.
  pose proof Hg as Hg'. apply find_group_some in Hg' as [Hin Gh].
  assert (Fg : found m g) by (unfold found; rewrite Hg; discriminate).
  pose proof (plan_facts m g h (pKeep w) T Fg Pl) as Uh. cbv beta iota in Uh.
  assert (Hu_in : In u (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Nc : c <> []) by (rewrite <- Gu; apply X, Hu_in).
  assert (Fc : found m c) by (unfold found; rewrite Hc; discriminate).
  pose proof Hc as Hc'. apply find_group_some in Hc' as [Inc Gc].
  assert (Ngc : g <> c) by (intro E; rewrite E, Hc in Hg; injection Hg as <-; rewrite Kh in Uh; exact Uh).
  set (u0 := up hc).
  assert (Eu0 : up_of m c = u0) by (unfold up_of; rewrite Hc; reflexivity).
  assert (Fu0 : found m u0) by (rewrite <- Eu0; apply found_up; assumption).
  destruct (find_group m u0) as [hu |] eqn:Hu; [| contradiction].
  assert (Nu0 : u0 <> []).
  { intro E. destruct (sees_under m Ps hc Inc ltac:(rewrite Gc; exact Nc) E) as [q' Kq]. rewrite Kh in Kq. discriminate. }
  assert (Ou0 : within m u0 c = false) by (rewrite <- Eu0; apply up_not_within; assumption).
  assert (Ou0g : within m u0 g = false).
  { destruct (within m u0 g) eqn:E; [| reflexivity]. rewrite (within_trans m u0 g c T Fu0 E Ogu) in Ou0. discriminate. }
  set (uh := up h).
  assert (Euh : up_of m g = uh) by (unfold up_of; rewrite Hg; reflexivity).
  assert (Fuh : found m uh) by (rewrite <- Euh; apply found_up; assumption).
  destruct (find_group m uh) as [hh |] eqn:Hhh; [| contradiction].
  assert (Wuh : within m uh c = true) by (rewrite <- Euh; apply within_up_of; assumption).
  assert (OnU : forall y, In y (chain m u0) -> found m y /\ within m y c = false /\ within m y g = false /\ y <> c /\ y <> uh /\ y <> g).
  { intros y Hy. assert (Fy : found m y) by (apply (chain_found m u0 y T Fu0 Hy)).
    assert (Oyc : within m y c = false).
    { destruct (within m y c) eqn:E; [| reflexivity]. rewrite (within_trans m u0 y c T Fu0 (proj2 (within_iff m u0 y) Hy) E) in Ou0. discriminate. }
    assert (Oyg : within m y g = false).
    { destruct (within m y g) eqn:E; [| reflexivity]. rewrite (within_trans m y g c T Fy E Ogu) in Oyc. discriminate. }
    split; [exact Fy | split; [exact Oyc | split; [exact Oyg | split; [| split]]]].
    - intro E. rewrite E, within_refl in Oyc. discriminate.
    - intro E. rewrite E, Wuh in Oyc. discriminate.
    - intro E. rewrite E, within_refl in Oyg. discriminate. }
  destruct (OnU u0 (chain_head m u0)) as (_ & _ & _ & Nu0c & Nu0h & Nu0g).
  destruct (attempt_of_props m u0 T Ps Fu0) as (WR & FR & KR & NR0 & LR). set (Ar := attempt_of m u0) in *.
  assert (NAr : Ar <> []) by (apply NR0, Nu0).
  assert (Wcu : within m c u0 = true) by (rewrite (within_step m c u0 T Fc Nc), Eu0, within_refl, orb_true_r; reflexivity).
  assert (WcR : within m c Ar = true) by (apply (within_trans m c u0 Ar T Fc Wcu WR)).
  assert (WgR : within m g Ar = true) by (apply (within_trans m g c Ar T Fg Ogu WcR)).
  assert (NcR : c <> Ar) by (intro E; rewrite <- E in KR; unfold kind_of in KR; rewrite Hc, Kh in KR; exact KR).
  assert (NgR : g <> Ar).
  { intro E. apply Ngc. apply (within_antisym m g c T Fg Ogu). rewrite E. exact WcR. }
  (* the group's step, and the round's body after it *)
  set (P0 := keep m g w).
  assert (G2 : group_step m g = Some P0) by (rewrite group_step_plan, Sg, Hg, Pl; reflexivity).
  assert (E2 : does m P0) by (apply (does_group improve final whole cells_of shape_of rule declare m h P0 Hin); rewrite Gh; assumption).
  pose proof (DiamondGroups.reached_next improve final whole cells_of shape_of rule declare m P0 R E2) as R2.
  set (K := do_edit m j (Kept c (Ok v) pp v)).
  assert (R1 : reached K) by (apply (reached_edit m j u e); assumption).
  assert (St : step_task m j u <> None) by (rewrite (step_decide improve final cells_of shape_of rule declare m j u Nm), D; cbn; discriminate).
  pose proof (task_in_plan m g h (pKeep w) u W Hg Ng Pl Hu_in Ou0') as Hu2. apply In_nth_error in Hu2 as [j2 Hj2].
  destruct (task_after_plan m g h (pKeep w) j u e j2 R R2 Hg Ng Pl Hj St Ou0' Hj2 D) as [D2 Rs2]. rewrite Re in Rs2.
  change (do_plan m g (pKeep w)) with P0 in Hj2, D2, Rs2.
  destruct (gctx P0 R2) as (W2 & _). pose proof W2 as (T2 & Nm2 & _ & _ & _ & _ & Wo2 & _ & _ & _ & Xo2 & _ & A2 & _ & _ & _ & C2).
  pose proof (step_from P0 j2 u e _ Nm2 Hj2 D2 Rs2) as E4.
  pose proof (reached_edit P0 j2 u e _ R2 Nm2 Hj2 D2 Rs2) as R4. destruct (gctx _ R4) as (W4 & _). pose proof W4 as (_ & N4 & _).
  destruct (gctx K R1) as (W1 & _). pose proof W1 as (T1 & Nm1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C1).
  (* the group kept: the round and the way out of it as they were, but the round's layer grown *)
  destruct (keep_fields m g w h hh Kp Uh Hg Ng Hhh) as (P0t & _ & _ & _ & _ & L0 & FL0 & P0f). fold P0 uh in P0t, P0f.
  destruct (keep_outside m g w h hh Kp Uh T2 Hg Ng Hhh) as (Smk & Chk & Kdk). fold P0 in Smk, Chk, Kdk.
  assert (HuP : find_group P0 u0 = Some hu) by (rewrite (Smk u0 Fu0 Ou0g Nu0h); exact Hu).
  assert (ChP : chain P0 u0 = chain m u0) by (apply Chk; [exact Fu0 | exact Ou0g]).
  assert (KdP : forall y, In y (chain m u0) -> kind_of P0 y = kind_of m y) by (intros y Hy; destruct (OnU y Hy) as (Fy & _ & Oy & _); apply Kdk; assumption).
  assert (UpP : upto_round P0 (chain P0 u0) = upto_round m (chain m u0)) by (rewrite ChP; apply upto_round_kinds_in, KdP).
  assert (LyP : forall y, In y (chain m u0) -> layer_of P0 y = layer_of m y).
  { intros y Hy. destruct (OnU y Hy) as (Fy & _ & Oy & _ & Ny & _). unfold layer_of. rewrite (Smk y Fy Oy Ny). reflexivity. }
  assert (JqP : forall j' f w0, joins_well (answered P0 j' c (Ok v) pp) u0 hu f w0 <-> joins_well (answered m j c (Ok v) pp) u0 hu f w0).
  { intros j' f w0. rewrite !joins_well_answered. apply joins_well_eq; [| reflexivity]. rewrite UpP. apply held_in_layers.
    intros y Hy. rewrite (LyP y (upto_round_within m _ y Hy)). reflexivity. }
  assert (ArP : attempt_of P0 u0 = Ar) by (apply attempt_of_same; [exact ChP | exact KdP]).
  assert (WcRP : within P0 c Ar = true).
  { pose proof (DiamondGroups.keep_within improve final whole cells_of shape_of rule declare laws m g w h hh Ar Kp Uh T2 Hg Ng Hhh FR (fun E => NgR (eq_sym E)) c Fc (fun E => Ngc (eq_sym E))) as E.
    fold P0 in E. rewrite E. exact WcR. }
  assert (JL : forall f o a, find (layer hh) f = Some o -> find (layer h) f = Some a -> improve f o a <> None)
    by (intros f o a; apply (keep_joins_layers m g h hh f o a Kp Uh Hg Ng Hhh)).
  assert (HcP : exists hcP, find_group P0 c = Some hcP /\ kind hcP = kind hc /\ up hcP = u0 /\
                            (forall f, opt_up f (find (layer hc) f) (find (layer hcP) f)) /\
                            (uh = c -> forall f, find (layer hcP) f = merged f (find (layer hc) f) (find (layer h) f)) /\
                            (uh <> c -> hcP = hc)).
  { destruct (list_eq_dec Nat.eq_dec uh c) as [U | U].
    - assert (Ehh : hh = hc) by (rewrite U, Hc in Hhh; injection Hhh as ->; reflexivity). subst hh.
      eexists. split; [rewrite P0f, (same_path_ne c g (fun E => Ngc (eq_sym E))), U, same_path_refl; reflexivity |].
      split; [reflexivity | split; [reflexivity | split; [| split; [intros _ f; cbn; apply FL0 | intro N; exfalso; exact (N U)]]]].
      intro f. cbn. rewrite FL0. apply (proj1 (merged_up f _ _ (fun o a Eo Ea => JL f o a Eo Ea))).
    - exists hc. split; [rewrite (Smk c Fc Ou (fun E => U (eq_sym E))); exact Hc |].
      split; [reflexivity | split; [reflexivity | split; [intro f; apply opt_up_refl | split; [intro E; exfalso; exact (U E) | reflexivity]]]]. }
  destruct HcP as (hcP & HcP0 & KcP & UcP & LcP & McP & EcP).
  assert (HuP' : find_group P0 (up hcP) = Some hu) by (rewrite UcP; exact HuP).
  assert (KhP : kind hcP = Round q key x s) by (rewrite KcP; exact Kh).
  destruct (kept_split m j c (Ok v) pp v hc hu T Hc Nc Hu) as [(NA & f0 & w0 & EK) | AW].
  - (* the round refused: the attempt around it fails, before the group's step and after it *)
    fold u0 K in EK. rewrite (drop_answered_eq m j u c (Ok v) pp Ar _ Hj ltac:(rewrite Gu; exact WcR) WcR) in EK.
    destruct (kept_split P0 j2 c (Ok v) pp v hcP hu T2 HcP0 Nc HuP') as [(_ & f' & w' & EK') | AWP].
    2: { exfalso. apply NA. intros f w1 H1. pose proof (LcP f) as Lf. rewrite H1 in Lf. destruct Lf as (w2 & E2' & U2).
         pose proof (AWP f w2 E2') as J. rewrite UcP in J. apply JqP in J. apply (joins_well_below _ u0 hu f w1 w2 U2 J). }
    rewrite UcP, ArP, (drop_answered_eq P0 j2 u c (Ok v) pp Ar _ Hj2 ltac:(rewrite Gu; exact WcRP) WcRP) in EK'.
    rewrite EK' in N4. unfold drop in N4.
    assert (N4' : names_once (ended P0 Ar (Some (Clash f0 w0)) (Refused taken_back)))
      by (unfold names_once; rewrite (groups_drop_w P0 Ar (Some (Clash f0 w0)) (Some (Clash f' w')) (Refused taken_back) (Refused taken_back) A2); exact N4).
    assert (N1' : names_once (ended m Ar (Some (Clash f0 w0)) (Refused taken_back))) by (rewrite EK in Nm1; exact Nm1).
    exists K, (do_edit P0 j2 (Kept c (Ok v) pp v)). split; [left; reflexivity | split; [right; exact E4 |]].
    rewrite EK'. apply alike_sym'. eapply alike_trans'.
    { apply (drop_alike P0 P0 Ar (Some (Clash f' w')) (Some (Clash f0 w0))); [apply machines_alike_refl, Nm2 | split; [exact Wo2 | split; [exact Xo2 | exact A2]] |].
      split; discriminate. }
    rewrite EK. unfold drop.
    apply (drop_absorbs_plan m g h (pKeep w) Ar (Some (Clash f0 w0)) (Refused taken_back) R R2 N1' N4' Hg Ng Pl FR NAr WgR NgR).
  - (* the round joins: the group's step after it is the same keep, and it joins *)
    destruct (group_after_kept_inside m j u e c v pp g h (pKeep w) hc hu R Hj D Re Hc Hu AW Hg Ng Sg Pl Ou0' Ogu') as (p1 & Lk & E3).
    destruct p1 as [| | | w1 | |]; cbn in Lk; try contradiction. subst w1. fold K in E3. cbn [do_plan] in E3.
    pose proof (DiamondGroups.reached_next improve final whole cells_of shape_of rule declare K _ R1 E3) as RA.
    destruct (gctx _ RA) as (WA & _). pose proof WA as (TA & NA & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CA).
    pose proof (wf_keepable K W1) as Kp1. pose proof (wf_keepable P0 W2) as Kp2.
    pose proof (kept_fields m j c (Ok v) pp v hc hu q key x s Kp Hc Kh Nc Hu AW) as KA2. fold K u0 in KA2.
    pose proof KA2 as (Kt & _ & _ & _ & _ & L2 & FL2 & Kf).
    destruct (kept_outside m j c (Ok v) pp v hc hu q key x s Kp Hc Kh Nc Hu AW T1) as (Sm2 & Ch2 & Kd2). fold K in Sm2, Ch2, Kd2.
    destruct (kept_layers m j c (Ok v) pp v hc hu q key x s Kp Hc Kh Nc Hu AW) as (L21 & L22 & _). fold K u0 in L21, L22.
    assert (HgK : find_group K g = Some (reup c u0 h)).
    { rewrite Kf. fold u0. rewrite (same_path_ne g c Ngc), (same_path_ne g u0 (fun E => Nu0g (eq_sym E))), Hg. reflexivity. }
    assert (Rt0 : rehome_task g uh u = u) by (apply rehome_task_same; rewrite Gu; exact (fun E => Ngc (eq_sym E))).
    assert (PB : forall uh', uh' = uh ->
                 Permutation (without j2 (tasks P0)) (woken (awaiting m) g (Ok w) (keep_at h) ++ map (rehome_task g uh') (without j (tasks m)))).
    { intros uh' ->. apply (without_of_perm _ _ j2 u Hj2). rewrite P0t.
      eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, (without_perm _ j u Hj) |]. cbn [map]. rewrite Rt0.
      apply Permutation_sym, Permutation_middle. }
    assert (PA : Permutation (tasks K) (woken (awaiting m) c (Ok v) None ++ map (rehome_task c u0) (without j (tasks m))))
      by (rewrite Kt; apply Permutation_refl).
    assert (J2 : forall f o a, find (layer hu) f = Some o -> find (layer hc) f = Some a -> improve f o a <> None).
    { intros f o a Eo Ea. pose proof (proj2 (AW f a Ea)) as J. cbv beta in J. rewrite Eo in J. exact J. }
    destruct (list_eq_dec Nat.eq_dec uh c) as [U | U].
    + (* right under the round: both join into the group around the round *)
      assert (Ehh : hh = hc) by (rewrite U, Hc in Hhh; injection Hhh as ->; reflexivity). subst hh.
      assert (Eup : up (reup c u0 h) = u0) by (unfold reup; cbn; fold uh; rewrite U; apply into_own).
      set (hbK := Group (gid hu) (up hu) (kind hu) L2 (made hc ++ made hu) (main hu) (ends hu) (frozen hu)).
      assert (HbK : find_group K u0 = Some hbK) by (rewrite Kf; fold u0; rewrite (same_path_ne u0 c Nu0c), same_path_refl; reflexivity).
      assert (HbK' : find_group K (up (reup c u0 h)) = Some hbK) by (rewrite Eup; exact HbK).
      (* the round joins after the group's step: the machine past the other order holds both *)
      assert (AWP : forall f w1, find (layer hcP) f = Some w1 -> joins_well (answered P0 j2 c (Ok v) pp) (up hcP) hu f w1).
      { intros f w1 Hw. rewrite UcP, joins_well_answered.
        destruct (keep_fields K g w (reup c u0 h) hbK Kp1 Uh HgK Ng HbK') as (_ & _ & _ & _ & _ & LA & FLA & OAf).
        destruct (keep_outside K g w (reup c u0 h) hbK Kp1 Uh TA HgK Ng HbK') as (_ & ChA & KdA).
        rewrite Eup in OAf.
        assert (JA : forall o a, find (layer hbK) f = Some o -> find (layer (reup c u0 h)) f = Some a -> improve f o a <> None)
          by (intros o a; apply (keep_joins_layers K g (reup c u0 h) hbK f o a Kp1 Uh HgK Ng HbK')).
        assert (LAu : find (layer_of (keep K g w) u0) f = merged f (find (layer hbK) f) (find (layer h) f)).
        { unfold layer_of. rewrite OAf, (same_path_ne u0 g Nu0g), same_path_refl. cbn. apply FLA. }
        assert (FuK : found K u0) by (unfold found; rewrite HbK; discriminate).
        assert (ChK : chain K u0 = chain m u0) by (apply Ch2; [exact Fu0 | exact Ou0]).
        assert (OK : forall y, In y (chain m u0) -> found K y /\ within K y g = false /\ chain K y = chain m y).
        { intros y Hy. destruct (OnU y Hy) as (Fy & Oyc & Oyg & _).
          split; [apply (chain_found K u0 y T1 FuK); rewrite ChK; exact Hy |].
          assert (Cy : chain K y = chain m y) by (apply Ch2; assumption). split; [unfold within; rewrite Cy; exact Oyg | exact Cy]. }
        apply (joins_well_ahead P0 (keep K g w) u0 hu f w1 C2 CA HuP).
        - destruct (OK u0 (chain_head m u0)) as (Fa & Oa & _). rewrite (ChA u0 Fa Oa), ChK, ChP. apply upto_round_kinds_in.
          intros y Hy. destruct (OK y Hy) as (Fy & Oy & _). destruct (OnU y Hy) as (Fy' & Oyc & _).
          rewrite (KdA y Fy Oy), (Kd2 y Fy' Oyc), (KdP y Hy). reflexivity.
        - intros y Hy. rewrite UpP in Hy. apply upto_round_within in Hy. destruct (OnU y Hy) as (_ & _ & _ & Nyc & _ & Nyg).
          rewrite (LyP y Hy). apply (opt_up_trans _ _ _ _ (L21 y f Nyc)).
          destruct (list_eq_dec Nat.eq_dec y u0) as [-> | Nyu].
          + rewrite LAu. unfold layer_of at 1. rewrite HbK. apply (proj1 (merged_up f _ _ JA)).
          + unfold layer_of. rewrite OAf, (same_path_ne y g Nyg), (same_path_ne y u0 Nyu). destruct (find_group K y); apply opt_up_refl.
        - rewrite <- Hw, (McP U f), LAu. apply merged_least; [intros o a Eo Ea; exact (JL f o a Eo Ea) | |].
          + apply (opt_up_trans _ _ _ _ (L22 f)). unfold layer_of. rewrite HbK. apply (proj1 (merged_up f _ _ JA)).
          + apply (proj2 (merged_up f _ _ JA)). }
      destruct (kept_split P0 j2 c (Ok v) pp v hcP hu T2 HcP0 Nc HuP') as [(NA' & _) | AWP'];
        [exfalso; apply NA', AWP |].
      pose proof (reached_edit P0 j2 u e _ R2 Nm2 Hj2 D2 Rs2) as RB. destruct (gctx _ RB) as ((_ & NB & _) & _).
      apply (meet_from K P0 _ _ E3 E4).
      apply (kept_kept_under_as m P0 K (keep K g w) (do_edit P0 j2 (Kept c (Ok v) pp v)) g h w (keep_at h) (tasks m) (tasks K)
               c hc hu v None (without j (tasks m)) (without j2 (tasks P0)) (without j (tasks m)) T Wp Hg Ng U Hc Nc Hu
               (keep_fields m g w h hc Kp Uh Hg Ng Hhh) KA2);
        [intros hb Hb; fold u0 in Hb; rewrite HbK in Hb; injection Hb as <-; apply (keep_fields K g w (reup c u0 h) hbK Kp1 Uh HgK Ng HbK') |
         intros hb Hb; rewrite HcP0 in Hb; injection Hb as <-; apply (kept_fields P0 j2 c (Ok v) pp v hcP hu q key x s Kp2 HcP0 KhP Nc HuP' AWP') |
         exact PA | apply PB; exact (eq_sym U) | exact JL | exact J2 | exact NA | exact NB].
    + (* deeper: each keep joins into a group of its own, each judged as before *)
      rewrite (EcP U) in HcP0, HuP'. clear hcP KcP UcP LcP McP EcP KhP.
      assert (AWP : forall f w1, find (layer hc) f = Some w1 -> joins_well (answered P0 j2 c (Ok v) pp) u0 hu f w1)
        by (intros f w1 H1; apply JqP, AW, H1).
      assert (Nuhu : uh <> u0) by (intro E; exact (Nu0h (eq_sym E))).
      assert (HhK : find_group K uh = Some (reup c u0 hh)).
      { rewrite Kf. fold u0. rewrite (same_path_ne uh c U), (same_path_ne uh u0 Nuhu), Hhh. reflexivity. }
      assert (HgK' : find_group K g = Some h) by (rewrite HgK, reup_same; [reflexivity | exact U]).
      pose proof (reached_edit P0 j2 u e _ R2 Nm2 Hj2 D2 Rs2) as RB. destruct (gctx _ RB) as ((_ & NB & _) & _).
      apply (meet_from K P0 _ _ E3 E4).
      apply (kept_kept_nested_as m P0 K (keep K g w) (do_edit P0 j2 (Kept c (Ok v) pp v)) g h hh w (keep_at h) (tasks m) (tasks K)
               c hc hu v None (without j (tasks m)) (without j2 (tasks P0)) (without j (tasks m)) T Wp Hg Ng Hhh Hc Nc Hu Ogu Ngc U
               (keep_fields m g w h hh Kp Uh Hg Ng Hhh) KA2
               (keep_fields K g w h (reup c u0 hh) Kp1 Uh HgK' Ng HhK)
               (kept_fields P0 j2 c (Ok v) pp v hc hu q key x s Kp2 HcP0 Kh Nc HuP' AWP) PA (PB uh eq_refl) NA NB).
Qed.

(* ------------------------------------------------------------ the cases *)

Lemma meet_absorb_kept m i t j u e1 e2 why g2 r2 p2 v2 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Drop (attempt_of m (group_of t)) why -> resolve m u e2 = Kept g2 r2 p2 v2 ->
  within m (group_of u) (attempt_of m (group_of t)) = true ->
  meet (do_edit m i (Drop (attempt_of m (group_of t)) why)) (do_edit m j (Kept g2 r2 p2 v2)).
Proof.
  intros R Ne Hi Hj D1 D2 R1 R2 In_.
  destruct (kept_facts m j u e2 g2 r2 p2 v2 R Hj D2 R2) as (h & q & key & x & s & Ee2 & Gu & Er & Hg & Kh & Jx).
  subst r2. rewrite Gu in In_.
  destruct (ctx m R) as (W & P & X). pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _ & _ & _ & C).
  pose proof X as (X1 & _).
  pose proof (reached_shaped m R) as (Rt & Sh & Bu).
  pose proof (reached_gives_back_inside m R) as I.
  assert (Hu_in : In u (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Ht_in : In t (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Ng2 : g2 <> []) by (rewrite <- Gu; apply X1, Hu_in).
  assert (Fg2 : found m g2) by (unfold found; rewrite Hg; discriminate).
  pose proof Hg as Hg'. apply find_group_some in Hg' as [Hin2 Gh2].
  set (gt := group_of t) in *.
  assert (Ft : found m gt) by (apply (tasks_found m t G Ht_in)).
  assert (Nt : gt <> []) by (apply X1, Ht_in).
  destruct (attempt_of_props m gt T P Ft) as (WA & FA & KA & NA0 & LA).
  set (Ad := attempt_of m gt) in *.
  assert (NAd : Ad <> []) by (apply NA0, Nt).
  assert (Ng2A : g2 <> Ad) by (intro E; rewrite <- E in KA; unfold kind_of in KA; rewrite Hg, Kh in KA; exact KA).
  set (u0 := up h).
  assert (Eu0 : up_of m g2 = u0) by (unfold up_of; rewrite Hg; reflexivity).
  assert (Fu0 : found m u0) by (rewrite <- Eu0; apply found_up; assumption).
  destruct (find_group m u0) as [hu |] eqn:Hu; [| contradiction].
  assert (Nu0 : u0 <> []).
  { intro E. destruct (sees_under m P h Hin2 ltac:(rewrite Gh2; exact Ng2) E) as [q' Kq]. rewrite Kh in Kq. discriminate. }
  assert (Wu0A : within m u0 Ad = true) by (rewrite <- Eu0; apply within_up_of; assumption).
  set (mD := do_edit m i (Drop Ad why)). set (K := do_edit m j (Kept g2 (Ok v2) p2 v2)).
  assert (Rm1 : reached mD) by (apply (reached_edit m i t e1); assumption).
  assert (Rm2 : reached K) by (apply (reached_edit m j u e2); assumption).
  destruct (ctx mD Rm1) as (WD & PD & XD). destruct (ctx K Rm2) as (WK & PK & XK).
  pose proof WD as (TD & NmD & _). pose proof WK as (TK & NmK & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AK & _ & _ & _ & CK).
  assert (EmD : mD = ended m Ad (Some why) (Refused taken_back)) by reflexivity.
  assert (NoLeave : forall b r, e1 = eLeave b r -> False) by (intros b r E; apply (resolve_not_leave improve declare m t e1 _ why R1 b r E)).
  destruct (kept_split m j g2 (Ok v2) p2 v2 h hu T Hg Ng2 Hu) as [(NA & f & w & EK) | AW].
  - (* the round's layer refuses: the attempt around it fails *)
    fold u0 K in EK.
    destruct (attempt_of_props m u0 T P Fu0) as (WR & FR & KR & NR0 & LR).
    set (Ar := attempt_of m u0) in *.
    assert (NAr : Ar <> []) by (apply NR0, Nu0).
    assert (WgR : within m g2 Ar = true) by (apply (within_trans m g2 u0 Ar T Fg2 ltac:(rewrite (within_step m g2 u0 T Fg2 Ng2), Eu0, within_refl, orb_true_r; reflexivity) WR)).
    rewrite (drop_answered_eq m j u g2 (Ok v2) p2 Ar _ Hj ltac:(rewrite Gu; exact WgR) WgR) in EK.
    assert (EKd : K = ended m Ar (Some (Clash f w)) (Refused taken_back)) by (rewrite EK; reflexivity).
    assert (WK' : wf improve (ended m Ar (Some (Clash f w)) (Refused taken_back))) by (rewrite <- EKd; exact WK).
    assert (WRA : within m Ar Ad = true) by (apply LR; [exact Wu0A | exact KA]).
    destruct (list_eq_dec Nat.eq_dec Ar Ad) as [ERA | NRA].
    + (* the same attempt fails *)
      exists mD, K. split; [left; reflexivity | split; [left; reflexivity |]].
      rewrite EmD, EKd, <- ERA. pose proof W as (_ & _ & _ & _ & _ & _ & Wo & _ & _ & _ & Xo & _ & Fr & _).
      apply (drop_alike m m Ar (Some why) (Some (Clash f w))); [apply machines_alike_refl, Nm | split; [exact Wo | split; [exact Xo | exact Fr]] |].
      split; discriminate.
    + (* a failure inside the attempt, which the drop takes with it *)
      assert (OtR : within m gt Ar = false).
      { destruct (within m gt Ar) eqn:E; [| reflexivity]. exfalso. apply NRA.
        apply (within_antisym m Ar Ad T FR WRA). apply LA; [exact E | exact KR]. }
      assert (Ht2 : In t (tasks K)) by (rewrite EKd; apply in_drop_tasks; [exact A | exact Ht_in | exact OtR]).
      apply In_nth_error in Ht2 as [i2 Hi2].
      assert (Gr : grown m K gt).
      { rewrite EKd. apply grown_drop; [exact (sees_reads m P) | rewrite <- EKd; exact (sees_reads K PK) | exact (sees_makers m P) | exact A |
                                       rewrite <- EKd; exact NmK | exact T | rewrite <- EKd; exact TK | exact Ft | exact OtR]. }
      assert (D12 : decide K i2 t = Some e1) by (apply (decide_grown m K i i2 t e1 Gr); [intros b r E; exfalso; exact (NoLeave b r E) | exact D1]).
      assert (R12 : resolve K t e1 = Drop Ad why) by (apply (resolve_drop_grown m K t e1 _ why C CK Gr R1)).
      pose proof (step_from K i2 t e1 _ NmK Hi2 D12 R12) as S12.
      exists mD, (do_edit K i2 (Drop Ad why)). split; [left; reflexivity | split; [right; exact S12 |]].
      apply alike_sym'. cbn [do_edit]. rewrite EmD, EKd.
      apply (drop_absorbs_drop m Ad Ar (Some why) (Some why) (Some (Clash f w)) (Refused taken_back) (Refused taken_back) W WK' I FA FR NAd WRA NRA).
      intros qb Kb. unfold kind_of in Kb. destruct (find_group m Ar) as [ha |] eqn:Ea; [| discriminate].
      pose proof Ea as Ea'. apply find_group_some in Ea' as [Ina Ga].
      assert (Ua : up_of m Ar = []) by (unfold up_of; rewrite Ea; exact (Bu ha qb Ina Kb)).
      apply within_iff in WRA. rewrite (chain_under_root m Ar T FR NAr Ua) in WRA.
      destruct WRA as [E | [E | []]]; [exact (NRA E) | exact (NAd (eq_sym E))].
  - (* the round's layer joins whole: the drop takes the keep with it; a
       task of the round goes on in the group around *)
    destruct (kept_fields m j g2 (Ok v2) p2 v2 h hu q key x s (wf_keepable m W) Hg Kh Ng2 Hu AW) as (Kt & _). fold u0 K in Kt.
    assert (Ht2 : In (rehome_task g2 u0 t) (tasks K))
      by (rewrite Kt; apply in_or_app; right; apply in_map, (in_without (tasks m) j i); [congruence | exact Hi]).
    apply In_nth_error in Ht2 as [i2 Hi2].
    assert (S12 : does K (do_edit K i2 (Drop Ad why)) /\ reached (do_edit K i2 (Drop Ad why))).
    { destruct (within m gt g2) eqn:Tin.
      - pose proof (views_grow_kept m j g2 (Ok v2) p2 v2 h hu q key x s gt (wf_keepable m W) Rt (sees_reads m P) (sees_reads K PK)
                                     TK Hg Kh Ng2 Hu AW Ft Tin) as VG.
        assert (NoMain : forall g0 r0 p0, e1 = eMain g0 r0 p0 -> into g2 u0 gt = gt).
        { intros g0 r0 p0 E. subst e1. cbn in R1. destruct (keeps_round declare m g0 r0 p0); discriminate. }
        pose proof (decide_moved m K i i2 t (into g2 u0 gt) e1 VG NoLeave NoMain D1) as D12.
        pose proof (resolve_drop_kept_inside m j g2 (Ok v2) p2 v2 h hu q key x s t e1 Ad why (wf_keepable m W) Rt CK Hg Kh Ng2 Hu AW TK Ft Tin R1) as R12.
        fold K u0 gt in R12. split; [apply (step_from K i2 _ _ _ NmK Hi2 D12 R12) | apply (reached_edit K i2 _ _ _ Rm2 NmK Hi2 D12 R12)].
      - assert (Rt0 : rehome_task g2 u0 t = t) by (apply rehome_task_same; intro E; fold gt in E; rewrite E, within_refl in Tin; discriminate).
        rewrite Rt0 in Hi2.
        assert (Gr : grown m K gt)
          by (apply (grown_kept m j g2 (Ok v2) p2 v2 h hu q key x s gt W (reached_tries m R) (sees_makers m P) (sees_reads m P) (sees_reads K PK)
                                TK Hg Kh Ng2 Hu AW Ft Tin)).
        assert (D12 : decide K i2 t = Some e1) by (apply (decide_grown m K i i2 t e1 Gr); [intros b r E; exfalso; exact (NoLeave b r E) | exact D1]).
        assert (R12 : resolve K t e1 = Drop Ad why) by (apply (resolve_drop_grown m K t e1 _ why C CK Gr R1)).
        split; [apply (step_from K i2 t e1 _ NmK Hi2 D12 R12) | apply (reached_edit K i2 t e1); assumption]. }
    destruct S12 as [S12 R12']. destruct (ctx _ R12') as (W12 & _).
    exists mD, (do_edit K i2 (Drop Ad why)). split; [left; reflexivity | split; [right; exact S12 |]].
    apply alike_sym'. cbn [do_edit]. rewrite EmD.
    apply (ended_absorbs_kept m j u g2 p2 v2 h hu q key x s Ad (Some why) (Refused taken_back) W WK Sh Hg Kh Ng2 Hu Hj Gu AW FA NAd In_ Ng2A);
      [apply W12 | rewrite <- EmD; apply WD].
Qed.

(* The task of the simple step runs in the round itself. *)
Lemma meet_simple_kept_round m i t j u e1 e2 ts gn k ng nw ni g2 r2 p2 v2 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Simple ts gn k ng nw ni -> resolve m u e2 = Kept g2 r2 p2 v2 -> group_of t = group_of u ->
  meet (do_edit m i (Simple ts gn k ng nw ni)) (do_edit m j (Kept g2 r2 p2 v2)).
Proof.
  intros R Ne Hi Hj D1 D2 R1 R2 Etu.
  destruct (kept_facts m j u e2 g2 r2 p2 v2 R Hj D2 R2) as (h & q & key & x & s & Ee2 & Gu & Er & Hg & Kh & Jx). subst r2.
  rewrite Gu in Etu.
  destruct (ctx m R) as (W & P & X). pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _ & _ & _ & C).
  pose proof (reached_shaped m R) as (Rt & Sh & Bu).
  pose proof (reached_bodies improve final whole cells_of shape_of rule declare m R) as (_ & _ & _ & B1).
  assert (Hu_in : In u (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Ht_in : In t (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Fg2 : found m g2) by (unfold found; rewrite Hg; discriminate).
  assert (Ng2 : g2 <> []) by (pose proof X as (X1 & _); rewrite <- Gu; apply X1, Hu_in).
  pose proof Hg as Hg'. apply find_group_some in Hg' as [Hin2 Gh2].
  set (u0 := up h).
  assert (Eu0 : up_of m g2 = u0) by (unfold up_of; rewrite Hg; reflexivity).
  assert (Fu0 : found m u0) by (rewrite <- Eu0; apply found_up; assumption).
  destruct (find_group m u0) as [hu |] eqn:Hu; [| contradiction].
  pose proof Hu as Hu'. apply find_group_some in Hu' as [Inhu Ghu].
  assert (Nu0 : u0 <> []).
  { intro E. destruct (sees_under m P h Hin2 ltac:(rewrite Gh2; exact Ng2) E) as [q' Kq]. rewrite Kh in Kq. discriminate. }
  assert (Ou0 : within m u0 g2 = false) by (rewrite <- Eu0; apply up_not_within; assumption).
  assert (Nu0g : u0 <> g2) by (intro E; rewrite E, within_refl in Ou0; discriminate).
  set (mX := do_edit m i (Simple ts gn k ng nw ni)). set (K := do_edit m j (Kept g2 (Ok v2) p2 v2)).
  assert (Rm1 : reached mX) by (apply (reached_edit m i t e1); assumption).
  assert (Rm2 : reached K) by (apply (reached_edit m j u e2); assumption).
  destruct (ctx mX Rm1) as (WX & PX & XX). destruct (ctx K Rm2) as (WK & PK & XK).
  pose proof WX as (TX & NmX & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CX).
  pose proof WK as (TK & NmK & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CK).
  pose proof (resolve_simple m i t e1 ts gn k ng nw ni P X Hi D1 R1 NmX) as Sf.
  pose proof (simple_fresh m t ts gn k ng nw ni Sf) as Fr.
  pose proof Sf as (_ & Sng & _ & Sk & _ & _ & Smain & _).
  (* the body of the round is [u]: [t] answers no body *)
  destruct (decide_main improve final cells_of shape_of rule declare m j u g2 (Ok v2) p2 ltac:(rewrite <- Ee2; exact D2)) as [ru Su].
  assert (NoMain : forall g0 r0 p0, e1 <> eMain g0 r0 p0).
  { intros g0 r0 p0 E. rewrite E in D1. destruct (decide_main improve final cells_of shape_of rule declare m i t g0 r0 p0 D1) as [rt St].
    rewrite <- (decide_main_group improve final cells_of shape_of rule declare m i t g0 r0 p0 D1), Etu in St. exact (B1 i j t u g2 rt ru Ne Hi Hj St Su). }
  assert (NoGMain : forall r0 p0, k <> gMain r0 p0).
  { intros r0 p0 E. destruct (Smain r0 p0 E) as [rt St]. rewrite Etu in St. exact (B1 i j t u g2 rt ru Ne Hi Hj St Su). }
  assert (FX : forall y, found m y -> find_group mX y = option_map (at_name gn k) (find_group m y))
    by (intros y Fy; apply (find_group_simple_old m i ts gn k ng nw ni y Fr Fy)).
  assert (Atg : forall h0, gid h0 <> g2 -> at_name gn k h0 = h0).
  { intros h0 N. unfold at_name. destruct (same_path (gid h0) gn) eqn:E; [| reflexivity]. apply same_path_true in E.
    destruct Sk as [Ek | Egn]; [subst k; reflexivity | exfalso; apply N; rewrite E, Egn; exact Etu]. }
  assert (HgX : find_group mX g2 = Some (at_name gn k h)) by (rewrite FX, Hg by exact Fg2; reflexivity).
  assert (HuX : find_group mX (up (at_name gn k h)) = Some hu).
  { rewrite at_name_up. fold u0. rewrite FX, Hu by exact Fu0. cbn. f_equal. apply Atg. rewrite Ghu. exact Nu0g. }
  assert (KhX : kind (at_name gn k h) = Round q key x s) by (rewrite at_name_kind; exact Kh).
  assert (Hj1 : In u (tasks mX)) by (unfold mX; cbn; apply in_or_app; right; apply (in_without (tasks m) i j); [congruence | exact Hj]).
  apply In_nth_error in Hj1 as [j1 Hj1].
  assert (D21 : decide mX j1 u = Some e2) by (rewrite Ee2 in D2 |- *; apply (decide_main_after m mX j j1 u g2 (Ok v2) p2 D2)).
  assert (R21 : resolve mX u e2 = Kept g2 (Ok v2) p2 v2)
    by (apply (resolve_kept_after m mX u e2 g2 (Ok v2) p2 v2 h (at_name gn k h) R2 Hg HgX (at_name_kind gn k h))).
  pose proof (step_from mX j1 u e2 _ NmX Hj1 D21 R21) as S21.
  assert (ChX : forall y, found m y -> chain mX y = chain m y) by (intros y Fy; apply (chain_simple improve m i ts gn k ng nw ni y T TX Fr Fy)).
  assert (KdX : forall y, found m y -> kind_of mX y = kind_of m y) by (intros y Fy; apply (kind_of_simple improve m i ts gn k ng nw ni y Fr Fy)).
  assert (UpX : forall y, found m y -> upto_round mX (chain mX y) = upto_round m (chain m y)).
  { intros y Fy. rewrite (ChX y Fy). apply upto_round_kinds_in. intros z Hz. apply KdX, (chain_found m y z T Fy Hz). }
  assert (OnU : forall y, In y (chain m u0) -> found m y /\ y <> g2).
  { intros y Hy. assert (Fy : found m y) by (apply (chain_found m u0 y T Fu0 Hy)). split; [exact Fy |].
    intro E. subst y. rewrite (proj2 (within_iff m u0 g2) Hy) in Ou0. discriminate. }
  (* the chain the keep joins against is the same after the step *)
  assert (Hld : forall f, held_in improve mX (upto_round mX (chain mX u0)) f = held_in improve m (upto_round m (chain m u0)) f).
  { intro f. rewrite (UpX u0 Fu0). apply held_in_layers. intros y Hy. destruct (OnU y (upto_round_within m _ y Hy)) as [Fy Ny].
    unfold layer_of. rewrite (FX y Fy). destruct (find_group m y) as [hy |] eqn:Ey; [| reflexivity]. cbn.
    apply find_group_some in Ey as [_ Gy]. rewrite Atg by (rewrite Gy; exact Ny). reflexivity. }
  assert (Jeq : forall f w, joins_well (answered mX j1 g2 (Ok v2) p2) u0 hu f w <-> joins_well (answered m j g2 (Ok v2) p2) u0 hu f w).
  { intros f w. rewrite !joins_well_answered. apply joins_well_eq; [apply Hld | reflexivity]. }
  assert (NoLeave : forall b r, e1 <> eLeave b r) by (apply (resolve_simple_not_leave improve declare m t e1 ts gn k ng nw ni R1)).
  assert (Ft : found m (group_of t)) by (apply (tasks_found m t G Ht_in)).
  destruct (kept_split m j g2 (Ok v2) p2 v2 h hu T Hg Ng2 Hu) as [(NA & f & w & EK) | AW].
  - (* the keep refuses before the step, so after it too: the attempt around fails *)
    destruct (kept_split mX j1 g2 (Ok v2) p2 v2 (at_name gn k h) hu TX HgX Ng2 HuX) as [(_ & f' & w' & EKX) | AWX].
    2: { exfalso. apply NA. intros f0 w0 H0.
         destruct (step_layers m i t e1 ts gn k ng nw ni R1 Fr Ft) as (Lx1 & _). fold mX in Lx1.
         pose proof (Lx1 g2 f0 Fg2) as U. unfold layer_of in U. rewrite Hg, HgX, H0 in U. destruct U as (w1 & E1 & U1).
         pose proof (AWX f0 w1 E1) as J. rewrite at_name_up in J. apply (proj1 (Jeq f0 w1)) in J.
         apply (joins_well_below _ u0 hu f0 w0 w1 U1 J). }
    fold u0 K in EK. rewrite at_name_up in EKX. fold u0 in EKX.
    destruct (attempt_of_props m u0 T P Fu0) as (WR & FR & KR & NR0 & LR).
    set (Ar := attempt_of m u0) in *.
    assert (Wg2u0 : within m g2 u0 = true) by (rewrite (within_step m g2 u0 T Fg2 Ng2), Eu0, within_refl, orb_true_r; reflexivity).
    assert (WgR : within m g2 Ar = true) by (apply (within_trans m g2 u0 Ar T Fg2 Wg2u0 WR)).
    rewrite (drop_answered_eq m j u g2 (Ok v2) p2 Ar _ Hj ltac:(rewrite Gu; exact WgR) WgR) in EK.
    assert (ArX : attempt_of mX u0 = Ar).
    { unfold Ar, attempt_of. rewrite (ChX u0 Fu0). f_equal. apply filter_ext_in. intros y Hy. rewrite (KdX y (chain_found m u0 y T Fu0 Hy)). reflexivity. }
    assert (WgRX : within mX g2 Ar = true) by (unfold within; rewrite (ChX g2 Fg2); exact WgR).
    rewrite ArX, (drop_answered_eq mX j1 u g2 (Ok v2) p2 Ar _ Hj1 ltac:(rewrite Gu; exact WgRX) WgRX) in EKX.
    assert (EKd : K = ended m Ar (Some (Clash f w)) (Refused taken_back)) by (rewrite EK; reflexivity).
    exists (do_edit mX j1 (Kept g2 (Ok v2) p2 v2)), K. split; [right; exact S21 | split; [left; reflexivity |]].
    rewrite EKX, EKd. unfold drop.
    apply (drop_absorbs_simple m i t ts gn k ng nw ni Ar (Some (Clash f' w')) (Some (Clash f w)) (Refused taken_back) A Al Nm T TX G Wl Wp Hi Sf FR).
    rewrite Etu. exact WgR.
  - (* the keep joins before the step: [t] goes on in the group around *)
    pose proof (wf_keepable m W) as Kp. pose proof (wf_keepable mX WX) as KpX.
    destruct (kept_fields m j g2 (Ok v2) p2 v2 h hu q key x s Kp Hg Kh Ng2 Hu AW) as (Kt & _). fold u0 K in Kt.
    assert (Ht2 : In (rehome_task g2 u0 t) (tasks K))
      by (rewrite Kt; apply in_or_app; right; apply in_map, (in_without (tasks m) j i); [congruence | exact Hi]).
    apply In_nth_error in Ht2 as [i2 Hi2].
    assert (Tin : within m (group_of t) g2 = true) by (rewrite Etu; apply within_refl).
    pose proof (views_grow_kept m j g2 (Ok v2) p2 v2 h hu q key x s (group_of t) Kp Rt (sees_reads m P) (sees_reads K PK)
                                 TK Hg Kh Ng2 Hu AW Ft Tin) as VG.
    pose proof (decide_moved m K i i2 t (into g2 u0 (group_of t)) e1 VG NoLeave (fun g0 r0 p0 E => False_ind _ (NoMain g0 r0 p0 E)) D1) as D12.
    change (moved t (into g2 u0 (group_of t))) with (rehome_task g2 u0 t) in D12.
    assert (Ig : into g2 u0 g2 = u0) by (unfold into; rewrite same_path_refl; reflexivity).
    rewrite Etu, Ig in D12.
    (* the tasks that stay, each side *)
    assert (Hu0' : In u (without i (tasks m))) by (apply (in_without (tasks m) i j); [congruence | exact Hj]).
    apply In_nth_error in Hu0' as [j' Hj'].
    pose proof (without_perm (without i (tasks m)) j' u Hj') as P0.
    set (Rest := without j' (without i (tasks m))) in *.
    assert (Pa : Permutation (without j1 (tasks mX)) (ts ++ Rest)).
    { apply (without_of_perm _ _ j1 u Hj1). unfold mX. cbn [tasks do_edit].
      eapply Permutation_trans; [apply Permutation_app_head, P0 | apply Permutation_sym, Permutation_middle]. }
    assert (Pj : Permutation (without j (tasks m)) (t :: Rest)).
    { apply (without_of_perm _ _ j u Hj). eapply Permutation_trans; [apply (without_perm _ i t Hi) |].
      eapply Permutation_trans; [apply perm_skip, P0 | apply perm_swap]. }
    assert (Pb : Permutation (without i2 (tasks K)) (woken (awaiting m) g2 (Ok v2) None ++ map (rehome_task g2 u0) Rest)).
    { apply (without_of_perm _ _ i2 (rehome_task g2 u0 t) Hi2). rewrite Kt.
      eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, Pj |]. cbn [map].
      apply Permutation_sym, Permutation_middle. }
    pose proof R1 as R1'.
    assert (Tl : (exists c v ts0, e1 = eTell c v ts0) \/ (forall c v ts0, e1 <> eTell c v ts0))
      by (destruct e1; try (right; intros; discriminate); left; eauto).
    destruct Tl as [(c & v & ts0 & Ee1) | Nt].
    + (* a tell: judged, after the keep, in the group around *)
      rewrite Ee1 in R1, D12. cbn [rehome_effect] in D12.
      destruct (step_layers m i t e1 ts gn k ng nw ni R1' Fr Ft) as (Lx1 & Lx2 & _). fold mX in Lx1, Lx2.
      rewrite resolve_tell, Etu in R1.
      destruct (told_decision m g2 c v) as [d |] eqn:Dm; [| discriminate].
      pose proof (told_decision_value m g2 c v d Dm) as TVm. unfold layer_of in TVm. rewrite Hg in TVm.
      assert (TVn : told_value c (find (layer h) c) v <> None).
      { rewrite TVm. destruct d as [x0 |]; [discriminate | intro E; rewrite E in TVm; discriminate]. }
      assert (Shape : ts = ts0 /\ ng = [] /\ nw = [] /\ ni = [] /\ made (at_name gn k h) = made h /\
                      (forall f0, find (layer (at_name gn k h)) f0 = if Nat.eqb f0 c then told_value c (find (layer h) c) v else find (layer h) f0)).
      { destruct d as [x0 |]; injection R1 as <- <- <- <- <- <-; (repeat split); try reflexivity;
          try (unfold at_name; destruct (same_path _ _); reflexivity); intro f0.
        - unfold at_name. rewrite Gh2, same_path_refl. cbn. destruct (Nat.eqb f0 c) eqn:Ef; [| reflexivity].
          apply Nat.eqb_eq in Ef. subst f0. rewrite TVm. reflexivity.
        - unfold at_name. destruct (same_path (gid h) []); cbn;
            (destruct (Nat.eqb f0 c) eqn:Ef; [apply Nat.eqb_eq in Ef; subst f0; rewrite TVm |]); reflexivity. }
      destruct Shape as (-> & -> & -> & -> & Mh & TV).
      assert (Hc0 : find (layer (at_name gn k h)) c = told_value c (find (layer h) c) v) by (rewrite TV, Nat.eqb_refl; reflexivity).
      pose proof (kept_fields m j g2 (Ok v2) p2 v2 h hu q key x s Kp Hg Kh Ng2 Hu AW) as KA. cbv zeta in KA.
      destruct KA as (_ & _ & _ & _ & _ & L & FL & Kf). fold u0 K in Kf.
      assert (LK : forall f0, find (layer_of K u0) f0 = merged f0 (find (layer hu) f0) (find (layer h) f0)).
      { intro f0. unfold layer_of. rewrite Kf, (same_path_ne u0 g2 Nu0g), same_path_refl. cbn. apply FL. }
      destruct (kept_outside m j g2 (Ok v2) p2 v2 h hu q key x s Kp Hg Kh Ng2 Hu AW TK) as (_ & Ch & Kd). fold K in Ch, Kd.
      destruct (kept_layers m j g2 (Ok v2) p2 v2 h hu q key x s Kp Hg Kh Ng2 Hu AW) as (Lk1 & Lk2 & Lk3). fold u0 K in Lk1, Lk2, Lk3.
      assert (UpK : upto_round K (chain K u0) = upto_round m (chain m u0)).
      { rewrite (Ch u0 Fu0 Ou0). apply upto_round_kinds_in. intros z Hz. destruct (OnU z Hz) as [Fz Nz].
        apply Kd; [exact Fz |]. destruct (within m z g2) eqn:E; [| reflexivity].
        rewrite (within_trans m u0 z g2 T Fu0 (proj2 (within_iff m u0 z) Hz) E) in Ou0. discriminate. }
      assert (FuK : found K u0) by (unfold found; rewrite Kf, (same_path_ne u0 g2 Nu0g), same_path_refl; discriminate).
      assert (Gt' : group_of (rehome_task g2 u0 t) = u0) by (unfold rehome_task; cbn; rewrite Etu; exact Ig).
      assert (RK : resolve K (rehome_task g2 u0 t) (eTell c v (map (rehome_task g2 u0) ts0)) =
                   match told_decision K u0 c v with
                   | None => Drop (attempt_of K u0) (Clash c v)
                   | Some None => Simple (map (rehome_task g2 u0) ts0) [] gNone [] [] []
                   | Some (Some x') => Simple (map (rehome_task g2 u0) ts0) u0 (gTold c x') [] [] []
                   end) by (rewrite resolve_tell, Gt'; reflexivity).
      assert (Lmx : forall y f0, In y (chain m u0) -> find (layer_of mX y) f0 = find (layer_of m y) f0).
      { intros y f0 Hy. destruct (OnU y Hy) as [Fy Ny]. unfold layer_of. rewrite (FX y Fy).
        destruct (find_group m y) as [hy |] eqn:Ey; [| reflexivity]. cbn. apply find_group_some in Ey as [_ Gy].
        rewrite Atg by (rewrite Gy; exact Ny). reflexivity. }
      destruct (kept_split mX j1 g2 (Ok v2) p2 v2 (at_name gn k h) hu TX HgX Ng2 HuX) as [(NAX & f' & w' & EKX) | AWX];
        destruct (told_decision K u0 c v) as [dk |] eqn:Dk.
      * (* the keep refuses after the step, the tell goes through after the keep: the machine past the tell joins both *)
        exfalso. set (gn' := match dk with Some _ => u0 | None => [] end). set (kc' := match dk with Some x' => gTold c x' | None => gNone end).
        assert (RK' : resolve K (rehome_task g2 u0 t) (eTell c v (map (rehome_task g2 u0) ts0)) = Simple (map (rehome_task g2 u0) ts0) gn' kc' [] [] [])
          by (rewrite RK; destruct dk; reflexivity).
        assert (R12' : reached (do_edit K i2 (Simple (map (rehome_task g2 u0) ts0) gn' kc' [] [] []))) by (apply (reached_edit K i2 _ _ _ Rm2 NmK Hi2 D12 RK')).
        destruct (ctx _ R12') as (W12 & _). pose proof W12 as (T12 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C12).
        set (OB := do_edit K i2 (Simple (map (rehome_task g2 u0) ts0) gn' kc' [] [] [])) in *.
        assert (FrK : fresh K []) by (intros y []).
        destruct (step_layers K i2 (rehome_task g2 u0 t) (eTell c v (map (rehome_task g2 u0) ts0)) _ gn' kc' [] [] [] RK' FrK ltac:(rewrite Gt'; exact FuK))
          as (Lb1 & Lb2 & _). fold OB in Lb1, Lb2. rewrite Gt' in Lb2.
        apply NAX. intros f0 w0 H0. rewrite at_name_up. fold u0. rewrite joins_well_answered.
        destruct (joins_well_dec mX u0 hu f0 w0) as [J | NJ]; [exact J | exfalso].
        assert (HuX0 : find_group mX u0 = Some hu) by (rewrite at_name_up in HuX; exact HuX).
        destruct (joins_refused mX u0 hu f0 w0 CX HuX0 NJ) as (z & Ez & Nz).
        assert (UpB : upto_round OB (chain OB u0) = upto_round mX (chain mX u0)).
        { rewrite (UpX u0 Fu0), <- UpK. unfold OB. rewrite (chain_simple improve K i2 _ gn' kc' [] [] [] u0 TK T12 FrK FuK).
          apply upto_round_kinds_in. intros z0 Hz0. apply (kind_of_simple improve K i2 _ gn' kc' [] [] [] z0 FrK).
          apply (chain_found K u0 z0 TK FuK Hz0). }
        assert (Gb : forall y, In y (upto_round mX (chain mX u0)) -> opt_up f0 (find (layer_of mX y) f0) (find (layer_of OB y) f0)).
        { intros y Hy. rewrite (UpX u0 Fu0) in Hy. apply upto_round_within in Hy. destruct (OnU y Hy) as [Fy Ny].
          rewrite (Lmx y f0 Hy). apply (opt_up_trans _ _ _ _ (Lk1 y f0 Ny)), Lb1.
          unfold found. rewrite Kf, (same_path_ne y g2 Ny). destruct (same_path y u0); [discriminate |].
          destruct (find_group m y) eqn:E; [discriminate | exfalso; apply Fy; exact E]. }
        pose proof (judged_up mX OB u0 f0 CX C12 UpB Gb) as Ub. rewrite Ez in Ub. destruct Ub as (Z & EZ & UZ).
        assert (Uw : opt_up f0 (Some w0) (find (layer_of OB u0) f0)).
        { rewrite <- H0, TV. destruct (Nat.eqb f0 c) eqn:Ef.
          - apply Nat.eqb_eq in Ef. subst f0. apply told_value_up; [| exact (Lb2 c v _ eq_refl) | exact TVn].
            apply (opt_up_trans _ _ _ _ (Lk2 c) (Lb1 u0 c FuK)).
          - apply (opt_up_trans _ _ _ _ (Lk2 f0) (Lb1 u0 f0 FuK)). }
        destruct Uw as (o & Eo & Uo).
        destruct (judged_above OB u0 f0 u0 o C12 (upto_round_head OB u0) Eo) as (Z' & EZ' & UZ'). rewrite EZ in EZ'. injection EZ' as <-.
        destruct (join_least improve laws f0 z w0 Z UZ (up_trans improve laws f0 w0 o Z Uo UZ')) as (y & Ey & _). congruence.
      * (* both refuse: the attempt around the round fails, in either order *)
        fold u0 in EKX.
        destruct (attempt_of_props m u0 T P Fu0) as (WR & FR & KR & NR0 & LR).
        set (Ar := attempt_of m u0) in *.
        assert (NAr : Ar <> []) by (apply NR0, Nu0).
        assert (Ng2R : g2 <> Ar) by (intro E; rewrite <- E in KR; unfold kind_of in KR; rewrite Hg, Kh in KR; exact KR).
        assert (Wg2u0 : within m g2 u0 = true) by (rewrite (within_step m g2 u0 T Fg2 Ng2), Eu0, within_refl, orb_true_r; reflexivity).
        assert (WgR : within m g2 Ar = true) by (apply (within_trans m g2 u0 Ar T Fg2 Wg2u0 WR)).
        assert (ArX : attempt_of mX u0 = Ar).
        { unfold Ar, attempt_of. rewrite (ChX u0 Fu0). f_equal. apply filter_ext_in. intros y Hy. rewrite (KdX y (chain_found m u0 y T Fu0 Hy)). reflexivity. }
        assert (WgRX : within mX g2 Ar = true) by (unfold within; rewrite (ChX g2 Fg2); exact WgR).
        rewrite at_name_up in EKX. fold u0 in EKX.
        rewrite ArX, (drop_answered_eq mX j1 u g2 (Ok v2) p2 Ar _ Hj1 ltac:(rewrite Gu; exact WgRX) WgRX) in EKX.
        assert (GrU : grown m K u0)
          by (apply (grown_kept m j g2 (Ok v2) p2 v2 h hu q key x s u0 W (reached_tries m R) (sees_makers m P) (sees_reads m P) (sees_reads K PK)
                                TK Hg Kh Ng2 Hu AW Fu0 Ou0)).
        rewrite (attempt_of_grown m K u0 GrU) in RK. fold Ar in RK.
        pose proof (step_from K i2 _ _ _ NmK Hi2 D12 RK) as S12.
        assert (R12' : reached (do_edit K i2 (Drop Ar (Clash c v)))) by (apply (reached_edit K i2 _ _ _ Rm2 NmK Hi2 D12 RK)).
        destruct (ctx _ R12') as (W12 & _).
        assert (R21' : reached (do_edit mX j1 (Kept g2 (Ok v2) p2 v2))) by (apply (reached_edit mX j1 u e2); assumption).
        destruct (ctx _ R21') as (W21 & _). rewrite EKX in W21.
        assert (AX : alike (ended mX Ar (Some (Clash f' w')) (Refused taken_back)) (ended m Ar (Some (Clash c v)) (Refused taken_back)))
          by (apply (drop_absorbs_simple m i t ts0 gn k [] [] [] Ar (Some (Clash f' w')) (Some (Clash c v)) (Refused taken_back) A Al Nm T TX G Wl Wp Hi Sf FR);
              rewrite Etu; exact WgR).
        exists (do_edit mX j1 (Kept g2 (Ok v2) p2 v2)), (do_edit K i2 (Drop Ar (Clash c v))).
        split; [right; exact S21 | split; [right; exact S12 |]].
        rewrite EKX. cbn [do_edit]. eapply alike_trans'; [exact AX |]. apply alike_sym'.
        apply (ended_absorbs_kept m j u g2 p2 v2 h hu q key x s Ar (Some (Clash c v)) (Refused taken_back) W WK Sh Hg Kh Ng2 Hu Hj Gu AW FR NAr WgR Ng2R);
          [apply W12 | apply (alike_names _ _ AX), W21].
      * (* both go through: the round's value and the tell join in either order *)
        set (gn' := match dk with Some _ => u0 | None => [] end). set (kc' := match dk with Some x' => gTold c x' | None => gNone end).
        assert (RK' : resolve K (rehome_task g2 u0 t) (eTell c v (map (rehome_task g2 u0) ts0)) = Simple (map (rehome_task g2 u0) ts0) gn' kc' [] [] [])
          by (rewrite RK; destruct dk; reflexivity).
        pose proof (step_from K i2 _ _ _ NmK Hi2 D12 RK') as S12.
        assert (R12' : reached (do_edit K i2 (Simple (map (rehome_task g2 u0) ts0) gn' kc' [] [] []))) by (apply (reached_edit K i2 _ _ _ Rm2 NmK Hi2 D12 RK')).
        assert (R21' : reached (do_edit mX j1 (Kept g2 (Ok v2) p2 v2))) by (apply (reached_edit mX j1 u e2); assumption).
        destruct (ctx _ R12') as ((_ & N12 & _) & _). destruct (ctx _ R21') as ((_ & N21 & _) & _).
        apply (meet_from mX K _ _ S21 S12).
        apply (simple_in_kept_as m i t ts0 gn k gn' kc' [] [] [] K (do_edit mX j1 (Kept g2 (Ok v2) p2 v2)) g2 h hu v2 None
                 (without j (tasks m)) (without j1 (tasks mX)) i2 Rest W WX Hi Sf Hg Ng2 Hu Etu
                 (kept_fields m j g2 (Ok v2) p2 v2 h hu q key x s Kp Hg Kh Ng2 Hu AW)
                 (kept_fields mX j1 g2 (Ok v2) p2 v2 (at_name gn k h) hu q key x s KpX HgX KhX Ng2 HuX AWX) Pa Pb); [| | exact N21 | exact N12].
        -- intros h0 N0. unfold gn', kc'. destruct dk as [x' |]; unfold at_name; [rewrite (same_path_ne (gid h0) u0 N0) | destruct (same_path (gid h0) [])]; reflexivity.
        -- intros LA L' FA FB. pose proof (told_decision_value K u0 c v dk Dk) as TVK. rewrite LK in TVK.
           assert (Ec : merged c (find (layer hu) c) (find (layer (at_name gn k h)) c) = told_value c (find L' c) v).
           { rewrite Hc0, FB. apply merged_told; [exact TVn |]. intros a' b' Ea Eb. pose proof (proj2 (AW c b' Eb)) as J. rewrite Ea in J. exact J. }
           rewrite <- FB in TVK.
           rewrite Mh. unfold gn', kc'. destruct dk as [x' |].
           ++ assert (EB : at_name u0 (gTold c x') (Group (gid hu) (up hu) (kind hu) L' (made h ++ made hu) (main hu) (ends hu) (frozen hu)) =
                           told_group (Group (gid hu) (up hu) (kind hu) L' (made h ++ made hu) (main hu) (ends hu) (frozen hu)) c x')
                by (unfold at_name; cbn; rewrite Ghu, same_path_refl; reflexivity).
              rewrite EB. cbn. unfold group_alike, layer_alike. cbn. repeat split; try reflexivity; try tauto.
              intro f0. rewrite FA. cbn [find]. destruct (Nat.eqb f0 c) eqn:Ef.
              ** apply Nat.eqb_eq in Ef. subst f0. rewrite Ec, TVK. reflexivity.
              ** rewrite TV, Ef, FB. reflexivity.
           ++ assert (EB : forall G0, at_name [] gNone G0 = G0) by (intro G0; unfold at_name; destruct (same_path (gid G0) []); reflexivity).
              rewrite EB. cbn. unfold group_alike, layer_alike. cbn. repeat split; try reflexivity; try tauto.
              intro f0. rewrite FA. destruct (Nat.eqb f0 c) eqn:Ef.
              ** apply Nat.eqb_eq in Ef. subst f0. rewrite Ec, TVK. reflexivity.
              ** rewrite TV, Ef, FB. reflexivity.
      * (* the keep joins after the step, the tell is refused after the keep: the machine past the keep joins both *)
        exfalso. destruct (told_refused K u0 c v CK Dk) as (w1 & Ew1 & Nw1).
        assert (R21' : reached (do_edit mX j1 (Kept g2 (Ok v2) p2 v2))) by (apply (reached_edit mX j1 u e2); assumption).
        destruct (ctx _ R21') as (W21 & _). pose proof W21 as (TA & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CA).
        set (OA := do_edit mX j1 (Kept g2 (Ok v2) p2 v2)) in *.
        destruct (kept_layers mX j1 g2 (Ok v2) p2 v2 (at_name gn k h) hu q key x s KpX HgX KhX Ng2 HuX AWX) as (LA1 & LA2 & _). fold OA in LA1, LA2.
        rewrite at_name_up in LA2. fold u0 in LA2.
        destruct (kept_outside mX j1 g2 (Ok v2) p2 v2 (at_name gn k h) hu q key x s KpX HgX KhX Ng2 HuX AWX TA) as (_ & ChA & KdA). fold OA in ChA, KdA.
        assert (FmX : forall y, found m y -> found mX y)
          by (intros y Fy; unfold found; rewrite (FX y Fy); destruct (find_group m y) eqn:E; [discriminate | exfalso; apply Fy; exact E]).
        assert (OX : forall y, found m y -> within m y g2 = false -> within mX y g2 = false) by (intros y Fy Oy; unfold within; rewrite (ChX y Fy); exact Oy).
        assert (UpA : upto_round OA (chain OA u0) = upto_round K (chain K u0)).
        { rewrite UpK, <- (UpX u0 Fu0), (ChA u0 (FmX u0 Fu0) (OX u0 Fu0 Ou0)). apply upto_round_kinds_in. intros z0 Hz0.
          rewrite (ChX u0 Fu0) in Hz0. destruct (OnU z0 Hz0) as [Fz Nz]. apply KdA; [apply FmX, Fz |]. apply OX; [exact Fz |].
          destruct (within m z0 g2) eqn:E; [| reflexivity].
          rewrite (within_trans m u0 z0 g2 T Fu0 (proj2 (within_iff m u0 z0) Hz0) E) in Ou0. discriminate. }
        assert (Ga : forall y, In y (upto_round K (chain K u0)) -> opt_up c (find (layer_of K y) c) (find (layer_of OA y) c)).
        { intros y Hy. rewrite UpK in Hy. apply upto_round_within in Hy. destruct (OnU y Hy) as [Fy Ny].
          apply Lk3; [exact Ny | apply (opt_up_trans _ _ _ _ (Lx1 y c Fy) (LA1 y c Ny)) |].
          intros Ey. rewrite Ey. pose proof (Lx1 g2 c Fg2) as U. unfold layer_of in U at 1. rewrite Hg in U.
          unfold layer_of in U at 1. rewrite HgX in U. apply (opt_up_trans _ _ _ _ U (LA2 c)). }
        pose proof (judged_up K OA u0 c CK CA UpA Ga) as U. rewrite Ew1 in U. destruct U as (W' & EW & UW).
        pose proof (Lx2 c v ts0 Ee1) as Uv. rewrite Etu in Uv. unfold layer_of in Uv. rewrite HgX in Uv.
        destruct (opt_up_trans _ _ _ _ Uv (LA2 c)) as (o & Eo & Uo).
        destruct (judged_above OA u0 c u0 o CA (upto_round_head OA u0) Eo) as (W2 & EW2 & UW2). rewrite EW in EW2. injection EW2 as <-.
        destruct (join_least improve laws c w1 v W' UW (up_trans improve laws c v o W' Uo UW2)) as (y & Ey & _). congruence.
    + (* not a tell: the same step, moved *)
      assert (Nst : forall st rg w0, e1 = eRound st rg w0 -> group_of st <> g2).
      { intros st rg w0 E Est. rewrite E in D1, R1. rewrite (decide_round_start m i t st rg w0 D1) in Est.
        assert (Eng : ng = [rg]) by (cbn in R1; congruence).
        destruct Sng as [E0 | [h' [E0 [_ Fh]]]]; [congruence |]. rewrite Eng in E0. injection E0 as <-.
        apply Fg2. rewrite <- Est. exact Fh. }
      pose proof (resolve_moved_simple m K t g2 u0 e1 ts gn k ng nw ni Etu Fg2 Ng2 Sf Nt NoMain Nst R1) as R12.
      assert (Nk : forall c1 x1, k <> gTold c1 x1).
      { intros c1 x1 Ek. rewrite Ek in R1. destruct (resolve_told improve declare m t e1 ts gn c1 x1 ng nw ni R1) as (v1 & ts1 & Ee & _).
        exact (Nt c1 v1 ts1 Ee). }
      assert (Lh : forall f0, find (layer (at_name gn k h)) f0 = find (layer h) f0).
      { intro f0. unfold at_name. destruct (same_path (gid h) gn); [| reflexivity].
        destruct k as [| n1 | c1 x1 | r1 p1]; [reflexivity | reflexivity | exfalso; exact (Nk c1 x1 eq_refl) | exfalso; exact (NoGMain r1 p1 eq_refl)]. }
      assert (AWX : forall f0 w0, find (layer (at_name gn k h)) f0 = Some w0 -> joins_well (answered mX j1 g2 (Ok v2) p2) (up (at_name gn k h)) hu f0 w0).
      { intros f0 w0 E0. rewrite at_name_up. apply (proj2 (Jeq f0 w0)), AW. rewrite <- (Lh f0). exact E0. }
      pose proof (step_from K i2 _ _ _ NmK Hi2 D12 R12) as S12.
      assert (R12' : reached (do_edit K i2 (Simple (map (rehome_task g2 u0) ts) (into g2 u0 gn) k (map (reup g2 u0) ng)
                                                (map (rehome_waiter g2 u0) nw) (map (rehome_item g2 u0) ni))))
        by (apply (reached_edit K i2 _ _ _ Rm2 NmK Hi2 D12 R12)).
      assert (R21' : reached (do_edit mX j1 (Kept g2 (Ok v2) p2 v2))) by (apply (reached_edit mX j1 u e2); assumption).
      destruct (ctx _ R12') as ((_ & N12 & _) & _). destruct (ctx _ R21') as ((_ & N21 & _) & _).
      apply (meet_from mX K _ _ S21 S12).
      apply (simple_in_kept_as m i t ts gn k (into g2 u0 gn) k ng nw ni K (do_edit mX j1 (Kept g2 (Ok v2) p2 v2)) g2 h hu v2 None
               (without j (tasks m)) (without j1 (tasks mX)) i2 Rest W WX Hi Sf Hg Ng2 Hu Etu
               (kept_fields m j g2 (Ok v2) p2 v2 h hu q key x s Kp Hg Kh Ng2 Hu AW)
               (kept_fields mX j1 g2 (Ok v2) p2 v2 (at_name gn k h) hu q key x s KpX HgX KhX Ng2 HuX AWX) Pa Pb); [| | exact N21 | exact N12].
      * intros h0 N0. destruct Sk as [-> | Egn]; [unfold at_name; destruct (same_path _ _); reflexivity |].
        rewrite Egn, Etu, Ig. unfold at_name. rewrite (same_path_ne (gid h0) u0 N0). reflexivity.
      * intros LA L FA FB.
        destruct k as [| n1 | c1 x1 | r1 p1]; [| | exfalso; exact (Nk c1 x1 eq_refl) | exfalso; exact (NoGMain r1 p1 eq_refl)].
        -- assert (Eh : at_name gn gNone h = h) by (unfold at_name; destruct (same_path _ _); reflexivity).
           assert (Eg : forall G0, at_name (into g2 u0 gn) gNone G0 = G0) by (intro G0; unfold at_name; destruct (same_path _ _); reflexivity).
           rewrite Eh in FA |- *. rewrite Eg. cbn. unfold group_alike, layer_alike. cbn. repeat split; try reflexivity; try tauto.
           intro f0. rewrite FA, FB. reflexivity.
        -- destruct Sk as [E0 | Egn]; [discriminate |]. rewrite Egn, Etu, Ig. unfold at_name. rewrite Gh2, Ghu, !same_path_refl. cbn.
           unfold group_alike, layer_alike. cbn. repeat split; try reflexivity; try tauto. intro f0. rewrite FA, FB, Lh. reflexivity.
Qed.

(* A tell outside the round of a fact the round holds: they meet at the keep. *)
Lemma meet_simple_kept m i t j u e1 e2 ts gn k ng nw ni g2 r2 p2 v2 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Simple ts gn k ng nw ni -> resolve m u e2 = Kept g2 r2 p2 v2 ->
  meet (do_edit m i (Simple ts gn k ng nw ni)) (do_edit m j (Kept g2 r2 p2 v2)).
Proof.
  intros R Ne Hi Hj D1 D2 R1 R2.
  destruct (kept_facts m j u e2 g2 r2 p2 v2 R Hj D2 R2) as (h & q & key & x & s & Ee2 & Gu & Er & Hg & Kh & Jx).
  destruct (list_eq_dec Nat.eq_dec (group_of t) (group_of u)) as [Etu | Ngt2];
    [apply (meet_simple_kept_round m i t j u e1 e2 ts gn k ng nw ni g2 r2 p2 v2); assumption |].
  subst r2. rewrite Gu in Ngt2.
  destruct (ctx m R) as (W & P & X). pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _ & _ & _ & C).
  pose proof X as (X1 & _).
  pose proof (reached_shaped m R) as (Rt & Sh & Bu).
  assert (Hu_in : In u (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Ht_in : In t (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Ng2 : g2 <> []) by (rewrite <- Gu; apply X1, Hu_in).
  assert (Fg2 : found m g2) by (unfold found; rewrite Hg; discriminate).
  pose proof Hg as Hg'. apply find_group_some in Hg' as [Hin2 Gh2].
  set (gt := group_of t) in *.
  assert (Ft : found m gt) by (apply (tasks_found m t G Ht_in)).
  set (u0 := up h).
  assert (Eu0 : up_of m g2 = u0) by (unfold up_of; rewrite Hg; reflexivity).
  assert (Fu0 : found m u0) by (rewrite <- Eu0; apply found_up; assumption).
  destruct (find_group m u0) as [hu |] eqn:Hu; [| contradiction].
  pose proof Hu as Hu'. apply find_group_some in Hu' as [_ Ghu].
  assert (Nu0 : u0 <> []).
  { intro E. destruct (sees_under m P h Hin2 ltac:(rewrite Gh2; exact Ng2) E) as [q' Kq]. rewrite Kh in Kq. discriminate. }
  assert (Ou0 : within m u0 g2 = false) by (rewrite <- Eu0; apply up_not_within; assumption).
  set (mX := do_edit m i (Simple ts gn k ng nw ni)). set (K := do_edit m j (Kept g2 (Ok v2) p2 v2)).
  assert (Rm1 : reached mX) by (apply (reached_edit m i t e1); assumption).
  assert (Rm2 : reached K) by (apply (reached_edit m j u e2); assumption).
  destruct (ctx mX Rm1) as (WX & PX & XX). destruct (ctx K Rm2) as (WK & PK & XK).
  pose proof WX as (TX & NmX & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CX).
  pose proof WK as (TK & NmK & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AK & _ & _ & _ & CK).
  pose proof (resolve_simple m i t e1 ts gn k ng nw ni P X Hi D1 R1 NmX) as Sf.
  pose proof (simple_fresh m t ts gn k ng nw ni Sf) as Fr.
  assert (FX : forall y, found m y -> find_group mX y = option_map (at_name gn k) (find_group m y))
    by (intros y Fy; apply (find_group_simple_old m i ts gn k ng nw ni y Fr Fy)).
  assert (HgX : find_group mX g2 = Some h).
  { rewrite FX, Hg by exact Fg2. cbn. f_equal. unfold at_name. rewrite Gh2.
    destruct (same_path g2 gn) eqn:E; [| reflexivity]. apply same_path_true in E.
    pose proof Sf as (_ & _ & _ & Sk & _). destruct Sk as [Ek | Egn]; [subst k; reflexivity | exfalso; apply Ngt2; fold gt in Egn; rewrite <- Egn, <- E; reflexivity]. }
  assert (HuX : find_group mX u0 = Some (at_name gn k hu)) by (rewrite FX, Hu by exact Fu0; reflexivity).
  assert (Hj1 : In u (tasks mX)) by (unfold mX; cbn; apply in_or_app; right; apply (in_without (tasks m) i j); [congruence | exact Hj]).
  apply In_nth_error in Hj1 as [j1 Hj1].
  assert (D21 : decide mX j1 u = Some e2) by (rewrite Ee2 in D2 |- *; apply (decide_main_after m mX j j1 u g2 (Ok v2) p2 D2)).
  assert (R21 : resolve mX u e2 = Kept g2 (Ok v2) p2 v2) by (apply (resolve_kept_after m mX u e2 g2 (Ok v2) p2 v2 h h R2 Hg HgX eq_refl)).
  pose proof (step_from mX j1 u e2 _ NmX Hj1 D21 R21) as S21.
  assert (ChX : forall y, found m y -> chain mX y = chain m y) by (intros y Fy; apply (chain_simple improve m i ts gn k ng nw ni y T TX Fr Fy)).
  assert (KdX : forall y, found m y -> kind_of mX y = kind_of m y) by (intros y Fy; apply (kind_of_simple improve m i ts gn k ng nw ni y Fr Fy)).
  assert (UpX : forall y, found m y -> upto_round mX (chain mX y) = upto_round m (chain m y)).
  { intros y Fy. rewrite (ChX y Fy). apply upto_round_kinds_in. intros z Hz. apply KdX, (chain_found m y z T Fy Hz). }
  assert (FmX : forall y, found m y -> found mX y) by (intros y Fy; unfold found; rewrite (FX y Fy); destruct (find_group m y) eqn:E; [discriminate | exfalso; apply Fy; exact E]).
  assert (OX : forall y, found m y -> within m y g2 = false -> within mX y g2 = false) by (intros y Fy Oy; unfold within; rewrite (ChX y Fy); exact Oy).
  destruct (step_layers m i t e1 ts gn k ng nw ni R1 Fr Ft) as (Lx1 & Lx2 & Lx3). fold gt mX in Lx1, Lx2, Lx3.
  (* what the chain of the round's group holds only grew with the step *)
  assert (Jdown : forall f w0, joins_well (answered mX j1 g2 (Ok v2) p2) u0 (at_name gn k hu) f w0 -> joins_well (answered m j g2 (Ok v2) p2) u0 hu f w0).
  { intros f w0 J. rewrite joins_well_answered in J |- *.
    apply (joins_well_down m mX u0 hu (at_name gn k hu) f w0 C CX (UpX u0 Fu0)); [| | exact J].
    - intros y Hy. apply Lx1, (chain_found m u0 y T Fu0 (upto_round_within m _ y Hy)).
    - pose proof (Lx1 u0 f Fu0) as U. unfold layer_of in U. rewrite Hu, HuX in U. exact U. }
  assert (NoLeave : forall b r, e1 <> eLeave b r) by (apply (resolve_simple_not_leave improve declare m t e1 ts gn k ng nw ni R1)).
  assert (OnT : within m gt g2 = false -> forall y, In y (chain m gt) -> found m y /\ within m y g2 = false).
  { intros Tin y Hy. assert (Fy : found m y) by (apply (chain_found m gt y T Ft Hy)). split; [exact Fy |].
    destruct (within m y g2) eqn:E; [| reflexivity]. rewrite (within_trans m gt y g2 T Ft (proj2 (within_iff m gt y) Hy) E) in Tin. discriminate. }
  assert (OnU : forall y, In y (chain m u0) -> found m y /\ within m y g2 = false).
  { intros y Hy. assert (Fy : found m y) by (apply (chain_found m u0 y T Fu0 Hy)). split; [exact Fy |].
    destruct (within m y g2) eqn:E; [| reflexivity]. rewrite (within_trans m u0 y g2 T Fu0 (proj2 (within_iff m u0 y) Hy) E) in Ou0. discriminate. }
  destruct (kept_split m j g2 (Ok v2) p2 v2 h hu T Hg Ng2 Hu) as [(NA & f & w & EK) | AW].
  - (* the round's layer refuses, before the step and after it *)
    destruct (kept_split mX j1 g2 (Ok v2) p2 v2 h (at_name gn k hu) TX HgX Ng2 HuX) as [(_ & f' & w' & EKX) | AWX].
    2: { exfalso. apply NA. intros f0 w0 H0. apply Jdown, AWX, H0. }
    fold u0 K in EK. fold u0 in EKX.
    destruct (attempt_of_props m u0 T P Fu0) as (WR & FR & KR & NR0 & LR).
    set (Ar := attempt_of m u0) in *.
    assert (Wg2u0 : within m g2 u0 = true) by (rewrite (within_step m g2 u0 T Fg2 Ng2), Eu0, within_refl, orb_true_r; reflexivity).
    assert (WgR : within m g2 Ar = true) by (apply (within_trans m g2 u0 Ar T Fg2 Wg2u0 WR)).
    rewrite (drop_answered_eq m j u g2 (Ok v2) p2 Ar _ Hj ltac:(rewrite Gu; exact WgR) WgR) in EK.
    assert (ArX : attempt_of mX u0 = Ar).
    { unfold Ar, attempt_of. rewrite (ChX u0 Fu0). f_equal. apply filter_ext_in. intros y Hy. rewrite (KdX y (chain_found m u0 y T Fu0 Hy)). reflexivity. }
    assert (WgRX : within mX g2 Ar = true) by (unfold within; rewrite (ChX g2 Fg2); exact WgR).
    rewrite ArX, (drop_answered_eq mX j1 u g2 (Ok v2) p2 Ar _ Hj1 ltac:(rewrite Gu; exact WgRX) WgRX) in EKX.
    assert (EKd : K = ended m Ar (Some (Clash f w)) (Refused taken_back)) by (rewrite EK; reflexivity).
    destruct (within m gt Ar) eqn:TinR.
    + (* the step is inside the attempt that fails: the failure alone *)
      exists (do_edit mX j1 (Kept g2 (Ok v2) p2 v2)), K. split; [right; exact S21 | split; [left; reflexivity |]].
      rewrite EKX, EKd. unfold drop.
      apply (drop_absorbs_simple m i t ts gn k ng nw ni Ar (Some (Clash f' w')) (Some (Clash f w)) (Refused taken_back) A Al Nm T TX G Wl Wp Hi Sf FR TinR).
    + (* apart: each after the other *)
      assert (NmKd : names_once (ended m Ar (Some (Clash f w)) (Refused taken_back))) by (rewrite <- EKd; exact NmK).
      assert (TKd : tree (ended m Ar (Some (Clash f w)) (Refused taken_back))) by (rewrite <- EKd; exact TK).
      assert (Ht2 : In t (tasks K)) by (rewrite EKd; apply in_drop_tasks; [exact A | exact Ht_in | exact TinR]).
      apply In_nth_error in Ht2 as [i2 Hi2].
      assert (Gr : grown m K gt).
      { rewrite EKd. apply grown_drop; [exact (sees_reads m P) | rewrite <- EKd; exact (sees_reads K PK) | exact (sees_makers m P) | exact A |
                                       exact NmKd | exact T | exact TKd | exact Ft | exact TinR]. }
      assert (D12 : decide K i2 t = Some e1) by (apply (decide_grown m K i i2 t e1 Gr); [intros b r E; exfalso; exact (NoLeave b r E) | exact D1]).
      assert (R12 : resolve K t e1 = Simple ts gn k ng nw ni).
      { rewrite <- R1. apply resolve_same.
        - apply (attempt_of_grown m K gt Gr).
        - intros g0 r0 p0 E. pose proof Gr as (_ & _ & _ & _ & Ck & _). rewrite E in D1.
          rewrite <- (decide_main_group improve final cells_of shape_of rule declare m i t g0 r0 p0 D1). apply (proj2 (Ck gt (chain_head m gt))).
        - intros c0 v0 ts' E. apply told_decision_same.
          + apply (grown_chain improve m K gt Gr).
          + intros y Hy. pose proof Gr as (_ & _ & _ & _ & Ck & _). apply (proj2 (Ck y Hy)).
          + intros y Hy. apply upto_round_within in Hy. assert (Fy : found m y) by (apply (chain_found m gt y T Ft Hy)).
            assert (Oy : within m y Ar = false).
            { destruct (within m y Ar) eqn:E0; [| reflexivity]. rewrite (within_trans m gt y Ar T Ft (proj2 (within_iff m gt y) Hy) E0) in TinR. discriminate. }
            unfold layer_of. rewrite EKd, (find_group_drop m Ar _ _ y A NmKd Fy Oy). reflexivity. }
      pose proof (step_from K i2 t e1 _ NmK Hi2 D12 R12) as S12.
      apply (meet_from mX K _ _ S21 S12).
      pose proof WX as (_ & _ & _ & _ & _ & _ & WoX & _ & _ & _ & XoX & _ & FrX & _).
      rewrite EKX. eapply alike_trans'.
      { apply (drop_alike mX mX Ar (Some (Clash f' w')) (Some (Clash f w))); [apply machines_alike_refl, NmX | split; [exact WoX | split; [exact XoX | exact FrX]] |].
        split; discriminate. }
      unfold drop. rewrite EKd in Hi2 |- *.
      apply (drop_simple_alike m i t ts gn k ng nw ni Ar (Some (Clash f w)) (Refused taken_back) i2 A Al Nm NmKd T TX G Wl Wp Hi Sf FR TinR Hi2).
  - (* the round's layer joins whole before the step *)
    assert (Rt0 : rehome_task g2 u0 t = t) by (apply rehome_task_same; exact Ngt2).
    pose proof (wf_keepable m W) as Kp.
    destruct (kept_fields m j g2 (Ok v2) p2 v2 h hu q key x s Kp Hg Kh Ng2 Hu AW) as (Kt & _ & _ & _ & _ & L & FL & Kf). fold u0 K in Kt, Kf.
    destruct (kept_outside m j g2 (Ok v2) p2 v2 h hu q key x s Kp Hg Kh Ng2 Hu AW TK) as (Sm & Ch & Kd). fold K in Sm, Ch, Kd.
    destruct (kept_layers m j g2 (Ok v2) p2 v2 h hu q key x s Kp Hg Kh Ng2 Hu AW) as (Lk1 & Lk2 & Lk3). fold u0 K in Lk1, Lk2, Lk3.
    assert (FK : forall y, found m y -> y <> g2 -> found K y).
    { intros y Fy Ny. unfold found. rewrite Kf, (same_path_ne _ _ Ny). destruct (same_path y u0); [discriminate |].
      destruct (find_group m y) eqn:E; [discriminate | exfalso; apply Fy; exact E]. }
    assert (UpK : forall y, found m y -> within m y g2 = false -> upto_round K (chain K y) = upto_round m (chain m y)).
    { intros y Fy Oy. rewrite (Ch y Fy Oy). apply upto_round_kinds_in. intros z Hz.
      pose proof (chain_found m y z T Fy Hz) as Fz. apply Kd; [exact Fz |].
      destruct (within m z g2) eqn:E; [| reflexivity]. rewrite (within_trans m y z g2 T Fy (proj2 (within_iff m y z) Hz) E) in Oy. discriminate. }
    assert (Ht2 : In t (tasks K)).
    { rewrite Kt. apply in_or_app. right. rewrite <- Rt0. apply in_map, (in_without (tasks m) j i); [congruence | exact Hi]. }
    apply In_nth_error in Ht2 as [i2 Hi2].
    assert (Dm : forall c v ts0, e1 = eTell c v ts0 -> told_decision m gt c v <> None).
    { intros c v ts0 Ee1 E0. rewrite Ee1, resolve_tell in R1. fold gt in R1. rewrite E0 in R1. discriminate. }
    (* how the step decides after the keep: as before, or, from outside the round, a tell into the group the round is kept
       into, or a tell refused *)
    assert (DR12 : decide K i2 t = Some e1 /\
                   ((resolve K t e1 = Simple ts gn k ng nw ni /\ forall c v ts0, e1 = eTell c v ts0 -> gt <> u0) \/
                    (within m gt g2 = false /\ exists c v ts0 d, e1 = eTell c v ts0 /\ gt = u0 /\ told_decision K gt c v = Some d) \/
                    (within m gt g2 = false /\ exists c v ts0, e1 = eTell c v ts0 /\ told_decision K gt c v = None))).
    { destruct (within m gt g2) eqn:Tin.
      - (* inside the round: it decides as before, and is judged as before *)
        pose proof (views_grow_kept m j g2 (Ok v2) p2 v2 h hu q key x s gt Kp Rt (sees_reads m P) (sees_reads K PK)
                                     TK Hg Kh Ng2 Hu AW Ft Tin) as VG.
        assert (Igt : into g2 u0 gt = gt) by (unfold into; rewrite (same_path_ne gt g2 Ngt2); reflexivity).
        pose proof (decide_moved m K i i2 t (into g2 u0 gt) e1 VG NoLeave (fun _ _ _ _ => Igt) D1) as D12.
        assert (Mt : moved t gt = t) by (unfold gt; destruct t; reflexivity).
        rewrite Igt, rehome_effect_self, Mt in D12.
        assert (Ngu : gt <> u0) by (intro E; rewrite E in Tin; congruence).
        split; [exact D12 | left; split; [| intros c0 v0 ts' _; exact Ngu]].
        rewrite <- R1. apply resolve_same.
        + pose proof (attempt_kept_inside m j g2 (Ok v2) p2 v2 h hu q key x s gt Kp Rt Hg Kh Ng2 Hu AW TK Ft Tin) as Ea. fold u0 K in Ea. rewrite Igt in Ea. exact Ea.
        + intros g0 r0 p0 E. rewrite E in D1.
          rewrite <- (decide_main_group improve final cells_of shape_of rule declare m i t g0 r0 p0 D1).
          apply (kind_kept m j g2 (Ok v2) p2 v2 h hu q key x s gt Kp Hg Kh Ng2 Hu AW Ngt2).
        + intros c0 v0 ts' E. rewrite E in D1. destruct (decide_tell improve final cells_of shape_of rule declare m i t c0 v0 ts' D1) as [Mh _].
          apply (told_kept_inside m j g2 (Ok v2) p2 v2 h hu q key x s gt u c0 v0 W (reached_layers_on_way improve final whole cells_of shape_of rule declare m R)
                                  (reached_owned_in_try improve final whole cells_of shape_of rule declare m R) (reached_root_cells_home improve final whole cells_of shape_of rule declare m R) Hu_in Gu Hg Kh Ng2 Hu AW TK Ft Tin Ngt2 Mh).
      - (* outside it: what it reads only grew *)
        assert (Gr : grown m K gt)
          by (apply (grown_kept m j g2 (Ok v2) p2 v2 h hu q key x s gt W (reached_tries m R) (sees_makers m P) (sees_reads m P) (sees_reads K PK)
                                TK Hg Kh Ng2 Hu AW Ft Tin)).
        assert (D12 : decide K i2 t = Some e1) by (apply (decide_grown m K i i2 t e1 Gr); [intros b r E; exfalso; exact (NoLeave b r E) | exact D1]).
        assert (Same : (forall c0 v0 ts', e1 = eTell c0 v0 ts' -> told_decision K gt c0 v0 = told_decision m gt c0 v0) ->
                       resolve K t e1 = Simple ts gn k ng nw ni).
        { intro Td. rewrite <- R1. apply resolve_same; [apply (attempt_of_grown m K gt Gr) | | exact Td].
          intros g0 r0 p0 E. rewrite E in D1.
          rewrite <- (decide_main_group improve final cells_of shape_of rule declare m i t g0 r0 p0 D1). apply Kd; [exact Ft | exact Tin]. }
        split; [exact D12 |].
        { destruct e1 as [ts1 | n ts1 | c v ts1 | g0 r0 p0 | body k0 kd | why | b r0 | it ts1 | st rg w0];
            try (left; split; [apply Same; intros c0 v0 ts' E; discriminate | intros c0 v0 ts' E; discriminate]).
          destruct (told_decision K gt c v) as [d |] eqn:Dk; [| right; right; split; [reflexivity | exists c, v, ts1; split; [reflexivity | exact Dk]]].
          destruct (list_eq_dec Nat.eq_dec gt u0) as [Eg | Ng];
            [right; left; split; [reflexivity | exists c, v, ts1, d; split; [reflexivity | split; [exact Eg | exact Dk]]] |].
          left. split; [| intros c0 v0 ts' E; injection E as <- <- _; exact Ng].
          apply Same. intros c0 v0 ts' E. injection E as <- <- <-. apply told_decision_some.
          - exact (Dm c v ts1 eq_refl).
          - rewrite Dk. discriminate.
          - unfold layer_of. rewrite (Sm gt Ft Tin Ng). reflexivity. } }
    destruct DR12 as [D12 RK].
    assert (GrO : within m gt g2 = false -> grown m K gt)
      by (intro Tin; apply (grown_kept m j g2 (Ok v2) p2 v2 h hu q key x s gt W (reached_tries m R) (sees_makers m P) (sees_reads m P) (sees_reads K PK)
                                        TK Hg Kh Ng2 Hu AW Ft Tin)).
    (* past the keep, a simple step only raises layers *)
    assert (FtK : found K gt) by (apply FK; assumption).
    assert (FrK : forall ts' gn' k' ng' nw' ni', resolve K t e1 = Simple ts' gn' k' ng' nw' ni' -> fresh K ng').
    { intros ts' gn' k' ng' nw' ni' RK'. apply (simple_fresh K t ts' gn' k' ng' nw' ni').
      apply (resolve_simple K i2 t e1 ts' gn' k' ng' nw' ni' PK XK Hi2 D12 RK').
      assert (R12' : reached (do_edit K i2 (Simple ts' gn' k' ng' nw' ni'))) by (apply (reached_edit K i2 t e1); assumption).
      destruct (ctx _ R12') as ((_ & N12 & _) & _). exact N12. }
    destruct (kept_split mX j1 g2 (Ok v2) p2 v2 h (at_name gn k hu) TX HgX Ng2 HuX) as [(NAX & f' & w' & EKX) | AWX].
    + (* the keep refuses after the step *)
      (* where the step goes through after the keep, the machine past both joins what the keep refused *)
      assert (NoC : forall ts' gn' k' ng' nw' ni', resolve K t e1 = Simple ts' gn' k' ng' nw' ni' -> False).
      { intros ts' gn' k' ng' nw' ni' RK'.
        assert (R12' : reached (do_edit K i2 (Simple ts' gn' k' ng' nw' ni'))) by (apply (reached_edit K i2 t e1); assumption).
        destruct (ctx _ R12') as (W12 & _). pose proof W12 as (T12 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C12).
        set (OB := do_edit K i2 (Simple ts' gn' k' ng' nw' ni')) in *.
        destruct (step_layers K i2 t e1 ts' gn' k' ng' nw' ni' RK' (FrK _ _ _ _ _ _ RK') FtK) as (Lb1 & Lb2 & Lb3). fold gt OB in Lb1, Lb2, Lb3.
        assert (FuK : found K u0) by (apply FK; [exact Fu0 | intro E; rewrite E, within_refl in Ou0; discriminate]).
        assert (UpB : upto_round OB (chain OB u0) = upto_round mX (chain mX u0)).
        { rewrite (UpX u0 Fu0), <- (UpK u0 Fu0 Ou0). unfold OB.
          rewrite (chain_simple improve K i2 ts' gn' k' ng' nw' ni' u0 TK T12 (FrK _ _ _ _ _ _ RK') FuK).
          apply upto_round_kinds_in. intros z Hz. apply (kind_of_simple improve K i2 ts' gn' k' ng' nw' ni' z (FrK _ _ _ _ _ _ RK')).
          apply (chain_found K u0 z TK FuK Hz). }
        apply NAX. intros f0 w0 H0. rewrite joins_well_answered.
        destruct (joins_well_dec mX u0 (at_name gn k hu) f0 w0) as [J | NJ]; [exact J | exfalso].
        destruct (joins_refused mX u0 (at_name gn k hu) f0 w0 CX HuX NJ) as (z & Ez & Nz).
        assert (Gb : forall y, In y (upto_round mX (chain mX u0)) -> opt_up f0 (find (layer_of mX y) f0) (find (layer_of OB y) f0)).
        { intros y Hy. rewrite (UpX u0 Fu0) in Hy. destruct (OnU y (upto_round_within m _ y Hy)) as [Fy Oy].
          assert (Ny : y <> g2) by (intro E; rewrite E, within_refl in Oy; discriminate).
          apply Lx3; [exact Fy | apply (opt_up_trans _ _ _ _ (Lk1 y f0 Ny) (Lb1 y f0 (FK y Fy Ny))) |].
          intros c v ts0 E Ey Ef. rewrite Ey, Ef. apply (Lb2 c v ts0 E). }
        pose proof (judged_up mX OB u0 f0 CX C12 UpB Gb) as Ub. rewrite Ez in Ub. destruct Ub as (Z & EZ & UZ).
        pose proof (opt_up_trans _ _ _ _ (Lk2 f0) (Lb1 u0 f0 FuK)) as Uw. rewrite H0 in Uw. destruct Uw as (o & Eo & Uo).
        destruct (judged_above OB u0 f0 u0 o C12 (upto_round_head OB u0) Eo) as (Z' & EZ' & UZ'). rewrite EZ in EZ'. injection EZ' as <-.
        destruct (join_least improve laws f0 z w0 Z UZ (up_trans improve laws f0 w0 o Z Uo UZ')) as (y & Ey & _). congruence. }
      destruct RK as [[RK _] | [(Tin & c & v & ts0 & d & Ee1 & Eg & Dk) | (Tin & c & v & ts0 & Ee1 & Dk)]].
      * exfalso. exact (NoC _ _ _ _ _ _ RK).
      * exfalso. destruct d as [y |]; eapply (NoC ts0 _ _ [] [] []); rewrite Ee1, resolve_tell; fold gt; rewrite Dk; reflexivity.
      * (* both refuse: the keep reads the tell's group and the tell the keep's, so they are one group *)
        assert (In_u0 : In u0 (upto_round m (chain m gt))).
        { destruct (in_dec (list_eq_dec Nat.eq_dec) u0 (upto_round m (chain m gt))) as [Hin | Nin]; [exact Hin | exfalso].
          apply (Dm c v ts0 Ee1). rewrite <- Dk. symmetry. apply told_decision_same.
          - apply Ch; [exact Ft | exact Tin].
          - intros y Hy. destruct (OnT Tin y Hy) as [Fy Oy]. apply Kd; assumption.
          - intros y Hy. destruct (OnT Tin y (upto_round_within m _ y Hy)) as [Fy Oy].
            assert (Ny : y <> u0) by (intro E; rewrite E in Hy; contradiction).
            unfold layer_of. rewrite (Sm y Fy Oy Ny). reflexivity. }
        assert (In_gt : In gt (upto_round m (chain m u0))).
        { destruct (in_dec (list_eq_dec Nat.eq_dec) gt (upto_round m (chain m u0))) as [Hin | Nin]; [exact Hin | exfalso].
          assert (Eq : forall y f0, In y (upto_round m (chain m u0)) -> find (layer_of mX y) f0 = find (layer_of m y) f0).
          { intros y f0 Hy. destruct (OnU y (upto_round_within m _ y Hy)) as [Fy _].
            assert (Ny : y <> gt) by (intro E; rewrite E in Hy; contradiction).
            apply (opt_up_antisym f0); [| apply Lx1, Fy]. apply Lx3; [exact Fy | apply opt_up_refl | intros c0 v0 ts' _ E; contradiction]. }
          apply NAX. intros f0 w0 H0. rewrite joins_well_answered. pose proof (AW f0 w0 H0) as AW0. rewrite joins_well_answered in AW0.
          assert (E0 : find (layer (at_name gn k hu)) f0 = find (layer hu) f0).
          { pose proof (Eq u0 f0 (upto_round_head m u0)) as E0. unfold layer_of in E0. rewrite Hu, HuX in E0. exact E0. }
          apply (proj2 (joins_well_eq m mX u0 hu (at_name gn k hu) f0 w0 ltac:(rewrite (UpX u0 Fu0); apply held_in_layers; intros y Hy; apply Eq, Hy) E0)).
          exact AW0. }
        assert (Egu : gt = u0).
        { apply (within_antisym m gt u0 T Ft).
          - apply within_iff. exact (upto_round_within m _ u0 In_u0).
          - apply within_iff. exact (upto_round_within m _ gt In_gt). }
        destruct (attempt_of_props m u0 T P Fu0) as (WR & FR & KR & NR0 & LR).
        set (Ar := attempt_of m u0) in *.
        assert (NAr : Ar <> []) by (apply NR0, Nu0).
        assert (Ng2R : g2 <> Ar) by (intro E; rewrite <- E in KR; unfold kind_of in KR; rewrite Hg, Kh in KR; exact KR).
        assert (Wg2u0 : within m g2 u0 = true) by (rewrite (within_step m g2 u0 T Fg2 Ng2), Eu0, within_refl, orb_true_r; reflexivity).
        assert (WgR : within m g2 Ar = true) by (apply (within_trans m g2 u0 Ar T Fg2 Wg2u0 WR)).
        assert (TinR : within m gt Ar = true) by (rewrite Egu; exact WR).
        assert (ArX : attempt_of mX u0 = Ar).
        { unfold Ar, attempt_of. rewrite (ChX u0 Fu0). f_equal. apply filter_ext_in. intros y Hy. rewrite (KdX y (chain_found m u0 y T Fu0 Hy)). reflexivity. }
        assert (WgRX : within mX g2 Ar = true) by (unfold within; rewrite (ChX g2 Fg2); exact WgR).
        fold u0 in EKX. rewrite ArX, (drop_answered_eq mX j1 u g2 (Ok v2) p2 Ar _ Hj1 ltac:(rewrite Gu; exact WgRX) WgRX) in EKX.
        assert (RK' : resolve K t e1 = Drop Ar (Clash c v)).
        { rewrite Ee1, resolve_tell. fold gt. rewrite Dk, (attempt_of_grown m K gt (GrO Tin)), Egu. reflexivity. }
        pose proof (step_from K i2 t e1 _ NmK Hi2 D12 RK') as S12.
        assert (R12' : reached (do_edit K i2 (Drop Ar (Clash c v)))) by (apply (reached_edit K i2 t e1); assumption).
        destruct (ctx _ R12') as (W12 & _).
        assert (R21' : reached (do_edit mX j1 (Kept g2 (Ok v2) p2 v2))) by (apply (reached_edit mX j1 u e2); assumption).
        destruct (ctx _ R21') as (W21 & _). rewrite EKX in W21.
        assert (AX : alike (ended mX Ar (Some (Clash f' w')) (Refused taken_back)) (ended m Ar (Some (Clash c v)) (Refused taken_back)))
          by (apply (drop_absorbs_simple m i t ts gn k ng nw ni Ar (Some (Clash f' w')) (Some (Clash c v)) (Refused taken_back) A Al Nm T TX G Wl Wp Hi Sf FR TinR)).
        exists (do_edit mX j1 (Kept g2 (Ok v2) p2 v2)), (do_edit K i2 (Drop Ar (Clash c v))).
        split; [right; exact S21 | split; [right; exact S12 |]].
        rewrite EKX. cbn [do_edit]. eapply alike_trans'; [exact AX |]. apply alike_sym'.
        apply (ended_absorbs_kept m j u g2 p2 v2 h hu q key x s Ar (Some (Clash c v)) (Refused taken_back) W WK Sh Hg Kh Ng2 Hu Hj Gu AW FR NAr WgR Ng2R);
          [apply W12 | apply (alike_names _ _ AX), W21].
    + (* the keep joins after the step too *)
      assert (R21' : reached (do_edit mX j1 (Kept g2 (Ok v2) p2 v2))) by (apply (reached_edit mX j1 u e2); assumption).
      destruct (ctx _ R21') as (W21 & _). pose proof W21 as (TA & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CA).
      set (OA := do_edit mX j1 (Kept g2 (Ok v2) p2 v2)) in *.
      destruct RK as [[RK Ng] | [(Tin & c & v & ts0 & d & Ee1 & Eg & Dk) | (Tin & c & v & ts0 & Ee1 & Dk)]].
      * (* the step decides as before *)
        pose proof (step_from K i2 t e1 _ NmK Hi2 D12 RK) as S12.
        assert (R12' : reached (do_edit K i2 (Simple ts gn k ng nw ni))) by (apply (reached_edit K i2 t e1); assumption).
        destruct (ctx _ R12') as (W12 & _).
        apply (meet_from mX K _ _ S21 S12).
        apply (simple_kept_alike m i t ts gn k gn k ng nw ni j u g2 p2 v2 h hu q key x s j1 i2 W WX WK Hi Sf Hg Kh Ng2 Hu Ngt2 Ne Hj Gu Hj1 AW AWX);
          [intros; reflexivity | | apply W21 | apply W12 | exact Hi2].
        intros LA L0 FA FB. apply kept_at_name_alike; [exact FA | exact FB |].
        intros c0 x0 Ek Egn. subst k. destruct (DiamondTasks.resolve_told improve declare m t e1 ts gn c0 x0 ng nw ni R1) as (v0 & ts' & Ee & Egt).
        exfalso. apply (Ng c0 v0 ts' Ee). fold gt in Egt. rewrite <- Egt, Egn. exact Ghu.
      * (* a tell into the group the round is kept into: the two joins in either order *)
        assert (Shape : ts = ts0 /\ ng = [] /\ nw = [] /\ ni = []).
        { rewrite Ee1, resolve_tell in R1. destruct (told_decision m (group_of t) c v) as [[x0 |] |]; [| | discriminate];
            injection R1 as <- _ _ <- <- <-; repeat split; reflexivity. }
        destruct Shape as (-> & -> & -> & ->).
        set (gn' := match d with Some _ => gt | None => [] end). set (k' := match d with Some y => gTold c y | None => gNone end).
        assert (RK : resolve K t e1 = Simple ts0 gn' k' [] [] []) by (rewrite Ee1, resolve_tell; fold gt; rewrite Dk; destruct d; reflexivity).
        rewrite Ee1 in R1, RK.
        pose proof (step_from K i2 t e1 _ NmK Hi2 D12 ltac:(rewrite Ee1; exact RK)) as S12.
        assert (R12' : reached (do_edit K i2 (Simple ts0 gn' k' [] [] []))) by (apply (reached_edit K i2 t e1); first [assumption | rewrite Ee1; exact RK]).
        destruct (ctx _ R12') as (W12 & _).
        apply (meet_from mX K _ _ S21 S12).
        apply (simple_kept_alike m i t ts0 gn k gn' k' [] [] [] j u g2 p2 v2 h hu q key x s j1 i2 W WX WK Hi Sf Hg Kh Ng2 Hu Ngt2 Ne Hj Gu Hj1 AW AWX);
          [| | apply W21 | apply W12 | exact Hi2].
        -- intros h0 N0. assert (N1 : gid h0 <> group_of t) by (fold gt; rewrite Eg; exact N0).
           rewrite (proj1 (tell_at_name m t c v ts0 ts0 gn k [] [] [] h0 R1) N1), (proj1 (tell_at_name K t c v ts0 ts0 gn' k' [] [] [] h0 RK) N1).
           reflexivity.
        -- intros LA L0 FA FB.
           assert (Gt : gid hu = group_of t) by (fold gt; rewrite Ghu, Eg; reflexivity).
           destruct (proj2 (tell_at_name m t c v ts0 ts0 gn k [] [] [] hu R1) Gt ltac:(fold gt; rewrite Eg; unfold layer_of; rewrite Hu; reflexivity))
             as (l1 & E1 & F1 & N1).
           destruct (proj2 (tell_at_name K t c v ts0 ts0 gn' k' [] [] []
                              (Group (gid hu) (up hu) (kind hu) L0 (made h ++ made hu) (main hu) (ends hu) (frozen hu)) RK) Gt) as (l2 & E2 & F2 & _).
           { fold gt. rewrite Eg. unfold layer_of. rewrite Kf, (same_path_ne u0 g2 (fun E => Ngt2 (eq_trans Eg E))), same_path_refl. cbn.
             rewrite FL, FB. reflexivity. }
           rewrite E2. rewrite E1 in FA |- *. cbn. unfold group_alike, layer_alike. cbn. repeat split; try reflexivity; try tauto.
           intro f0. rewrite FA, F2. cbn. rewrite F1. destruct (Nat.eqb f0 c) eqn:Ef; [| rewrite FB; reflexivity].
           apply Nat.eqb_eq in Ef. subst f0. rewrite FB. apply merged_comm; [intros o' a' Eo Ea; injection Ea as <-; exact (N1 o' Eo) |].
           intros o' w0 Eo Ew. pose proof (proj2 (AW c w0 Ew)) as J. rewrite Eo in J. exact J.
      * (* refused after the keep: the machine past both holds what the tell joins and what refused it *)
        exfalso.
        destruct (told_refused K gt c v CK Dk) as (w & Ew & Nw).
        pose proof (wf_keepable mX WX) as KpX.
        destruct (kept_layers mX j1 g2 (Ok v2) p2 v2 h (at_name gn k hu) q key x s KpX HgX Kh Ng2 HuX AWX) as (LA1 & LA2 & LA3). fold u0 OA in LA1, LA2, LA3.
        destruct (kept_outside mX j1 g2 (Ok v2) p2 v2 h (at_name gn k hu) q key x s KpX HgX Kh Ng2 HuX AWX TA) as (_ & ChA & KdA). fold OA in ChA, KdA.
        assert (UpA : upto_round OA (chain OA gt) = upto_round K (chain K gt)).
        { rewrite (UpK gt Ft Tin), <- (UpX gt Ft), (ChA gt (FmX gt Ft) (OX gt Ft Tin)). apply upto_round_kinds_in. intros z Hz.
          rewrite (ChX gt Ft) in Hz. destruct (OnT Tin z Hz) as [Fz Oz]. apply KdA; [apply FmX, Fz | apply OX; assumption]. }
        assert (Ga : forall y, In y (upto_round K (chain K gt)) -> opt_up c (find (layer_of K y) c) (find (layer_of OA y) c)).
        { intros y Hy. rewrite (UpK gt Ft Tin) in Hy. destruct (OnT Tin y (upto_round_within m _ y Hy)) as [Fy Oy].
          assert (Ny : y <> g2) by (intro E; rewrite E, within_refl in Oy; discriminate).
          apply Lk3; [exact Ny | apply (opt_up_trans _ _ _ _ (Lx1 y c Fy) (LA1 y c Ny)) | intros Ey; rewrite Ey; apply LA2]. }
        pose proof (judged_up K OA gt c CK CA UpA Ga) as U. rewrite Ew in U. destruct U as (W' & EW & UW).
        pose proof (opt_up_trans _ _ _ _ (Lx2 c v ts0 Ee1) (LA1 gt c Ngt2)) as Uv. destruct Uv as (o & Eo & Uo).
        destruct (judged_above OA gt c gt o CA (upto_round_head OA gt) Eo) as (W2 & EW2 & UW2). rewrite EW in EW2. injection EW2 as <-.
        destruct (join_least improve laws c w v W' UW (up_trans improve laws c v o W' Uo UW2)) as (y & Ey & _). congruence.
Qed.


Lemma meet_drop_kept m i t j u e1 e2 why g2 r2 p2 v2 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Drop (attempt_of m (group_of t)) why -> resolve m u e2 = Kept g2 r2 p2 v2 ->
  within m (group_of u) (attempt_of m (group_of t)) = false ->
  meet (do_edit m i (Drop (attempt_of m (group_of t)) why)) (do_edit m j (Kept g2 r2 p2 v2)).
Proof.
  intros R Ne Hi Hj D1 D2 R1 R2 Out.
  destruct (kept_facts m j u e2 g2 r2 p2 v2 R Hj D2 R2) as (h & q & key & x & s & Ee2 & Gu & Er & Hg & Kh & Jx).
  subst r2. rewrite Gu in Out.
  destruct (ctx m R) as (W & P & X). pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _ & _ & _ & C).
  pose proof X as (X1 & _).
  pose proof (reached_shaped m R) as (Rt & Sh & Bu).
  pose proof (reached_gives_back_inside m R) as I.
  assert (Hu_in : In u (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Ht_in : In t (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Ng2 : g2 <> []) by (rewrite <- Gu; apply X1, Hu_in).
  assert (Fg2 : found m g2) by (unfold found; rewrite Hg; discriminate).
  pose proof Hg as Hg'. apply find_group_some in Hg' as [Hin2 Gh2].
  set (gt := group_of t) in *.
  assert (Ft : found m gt) by (apply (tasks_found m t G Ht_in)).
  assert (Nt : gt <> []) by (apply X1, Ht_in).
  destruct (attempt_of_props m gt T P Ft) as (WA & FA & KA & NA0 & LA).
  set (Ad := attempt_of m gt) in *.
  assert (NAd : Ad <> []) by (apply NA0, Nt).
  assert (Ngt2 : gt <> g2) by (intro E; rewrite E in WA; congruence).
  set (u0 := up h).
  assert (Eu0 : up_of m g2 = u0) by (unfold up_of; rewrite Hg; reflexivity).
  assert (Fu0 : found m u0) by (rewrite <- Eu0; apply found_up; assumption).
  destruct (find_group m u0) as [hu |] eqn:Hu; [| contradiction].
  assert (Nu0 : u0 <> []).
  { intro E. destruct (sees_under m P h Hin2 ltac:(rewrite Gh2; exact Ng2) E) as [q' Kq]. rewrite Kh in Kq. discriminate. }
  assert (Wg2u0 : within m g2 u0 = true) by (rewrite (within_step m g2 u0 T Fg2 Ng2), Eu0, within_refl, orb_true_r; reflexivity).
  assert (Ou0A : within m u0 Ad = false) by (rewrite <- Eu0; apply up_outside; assumption).
  assert (OnU0 : forall y, In y (chain m u0) -> found m y /\ within m y Ad = false).
  { intros y Hy. assert (Fy : found m y) by (apply (chain_found m u0 y T Fu0 Hy)). split; [exact Fy |].
    destruct (within m y Ad) eqn:E; [| reflexivity]. rewrite (within_trans m u0 y Ad T Fu0 (proj2 (within_iff m u0 y) Hy) E) in Ou0A. discriminate. }
  (* each step after the other *)
  set (mD := do_edit m i (Drop Ad why)). set (K := do_edit m j (Kept g2 (Ok v2) p2 v2)).
  assert (Rm1 : reached mD) by (apply (reached_edit m i t e1); assumption).
  assert (Rm2 : reached K) by (apply (reached_edit m j u e2); assumption).
  destruct (ctx mD Rm1) as (WD & PD & XD). destruct (ctx K Rm2) as (WK & PK & XK).
  pose proof WD as (TD & NmD & _). pose proof WK as (TK & NmK & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CK).
  assert (EmD : mD = ended m Ad (Some why) (Refused taken_back)) by reflexivity.
  assert (FD : forall y, found m y -> within m y Ad = false -> find_group mD y = find_group m y)
    by (intros y Fy Oy; rewrite EmD; apply find_group_drop; [exact A | rewrite <- EmD; exact NmD | exact Fy | exact Oy]).
  assert (HgD : find_group mD g2 = Some h) by (rewrite FD; assumption).
  assert (HuD : find_group mD u0 = Some hu) by (rewrite FD; [exact Hu | exact Fu0 | exact Ou0A]).
  assert (Hj1 : In u (tasks mD)) by (rewrite EmD; apply in_drop_tasks; [exact A | exact Hu_in | rewrite Gu; exact Out]).
  apply In_nth_error in Hj1 as [j1 Hj1].
  assert (D21 : decide mD j1 u = Some e2) by (rewrite Ee2 in D2 |- *; apply (decide_main_after m mD j j1 u g2 (Ok v2) p2 D2)).
  assert (R21 : resolve mD u e2 = Kept g2 (Ok v2) p2 v2) by (apply (resolve_kept_after m mD u e2 g2 (Ok v2) p2 v2 h h R2 Hg HgD eq_refl)).
  pose proof (step_from mD j1 u e2 _ NmD Hj1 D21 R21) as S21.
  assert (ChD : chain mD u0 = chain m u0) by (rewrite EmD; apply chain_drop; [exact A | rewrite <- EmD; exact NmD | exact T | rewrite <- EmD; exact TD | exact Fu0 | exact Ou0A]).
  assert (Jsame : forall f w, find (layer h) f = Some w ->
            joins_well (answered mD j1 g2 (Ok v2) p2) u0 hu f w <-> joins_well (answered m j g2 (Ok v2) p2) u0 hu f w).
  { intros f w Hw. apply joins_well_eq; [| reflexivity]. rewrite !held_upto_answered, ChD.
    rewrite (upto_round_kinds_in m mD (chain m u0)).
    - apply held_in_layers. intros y Hy. apply upto_round_within in Hy. destruct (OnU0 y Hy) as [Fy Oy].
      unfold layer_of. rewrite (FD y Fy Oy). reflexivity.
    - intros y Hy. destruct (OnU0 y Hy) as [Fy Oy]. unfold kind_of. rewrite (FD y Fy Oy). reflexivity. }
  assert (ChDy : forall y, found m y -> within m y Ad = false -> chain mD y = chain m y)
    by (intros y Fy Oy; rewrite EmD; apply chain_drop; [exact A | rewrite <- EmD; exact NmD | exact T | rewrite <- EmD; exact TD | exact Fy | exact Oy]).
  assert (WD' : wf improve (ended m Ad (Some why) (Refused taken_back))) by (rewrite <- EmD; exact WD).
  assert (NoLeave : forall b r, e1 = eLeave b r -> False) by (intros b r E; apply (resolve_not_leave improve declare m t e1 _ why R1 b r E)).
  destruct (kept_split m j g2 (Ok v2) p2 v2 h hu T Hg Ng2 Hu) as [(NA & f & w & EK) | AW].
  - (* the round's layer refuses: the attempt around the round fails, in either order *)
    destruct (kept_split mD j1 g2 (Ok v2) p2 v2 h hu TD HgD Ng2 HuD) as [(_ & f' & w' & EKD) | AWD].
    2: { exfalso. apply NA. intros f0 w0 H0. apply (Jsame f0 w0 H0), AWD, H0. }
    fold u0 K in EK. fold u0 in EKD.
    destruct (attempt_of_props m u0 T P Fu0) as (WR & FR & KR & NR0 & LR).
    set (Ar := attempt_of m u0) in *.
    assert (NAr : Ar <> []) by (apply NR0, Nu0).
    assert (WgR : within m g2 Ar = true) by (apply (within_trans m g2 u0 Ar T Fg2 Wg2u0 WR)).
    assert (WuR : within m (group_of u) Ar = true) by (rewrite Gu; exact WgR).
    rewrite (drop_answered_eq m j u g2 (Ok v2) p2 Ar _ Hj WuR WgR) in EK.
    assert (ArD : attempt_of mD u0 = Ar).
    { unfold Ar, attempt_of. rewrite ChD. f_equal. apply filter_ext_in. intros y Hy. destruct (OnU0 y Hy) as [Fy Oy].
      unfold kind_of. rewrite (FD y Fy Oy). reflexivity. }
    assert (WgRD : within mD g2 Ar = true) by (unfold within; rewrite (ChDy g2 Fg2 Out); exact WgR).
    assert (WuRD : within mD (group_of u) Ar = true) by (rewrite Gu; exact WgRD).
    rewrite ArD, (drop_answered_eq mD j1 u g2 (Ok v2) p2 Ar _ Hj1 WuRD WgRD) in EKD.
    assert (EKd : K = ended m Ar (Some (Clash f w)) (Refused taken_back)) by (rewrite EK; reflexivity).
    assert (WK' : wf improve (ended m Ar (Some (Clash f w)) (Refused taken_back))) by (rewrite <- EKd; exact WK).
    assert (NAdR : Ad <> Ar) by (intro E; rewrite <- E in WgR; congruence).
    assert (ORAd : within m Ar Ad = false).
    { destruct (within m Ar Ad) eqn:E; [| reflexivity]. rewrite (within_trans m g2 Ar Ad T Fg2 WgR E) in Out. discriminate. }
    destruct (within m Ad Ar) eqn:AinR.
    + (* the drop is inside the attempt the keep fails: that failure alone *)
      exists (do_edit mD j1 (Kept g2 (Ok v2) p2 v2)), K. split; [right; exact S21 | split; [left; reflexivity |]].
      rewrite EKD, EKd. unfold drop. rewrite EmD.
      apply (drop_absorbs_drop m Ar Ad (Some (Clash f' w')) (Some (Clash f w)) (Some why) (Refused taken_back) (Refused taken_back)
               W WD' I FR FA NAr AinR NAdR).
      intros qb Kb. unfold kind_of in Kb. destruct (find_group m Ad) as [ha |] eqn:Ea; [| discriminate].
      pose proof Ea as Ea'. apply find_group_some in Ea' as [Ina Ga].
      assert (Ua : up_of m Ad = []) by (unfold up_of; rewrite Ea; exact (Bu ha qb Ina Kb)).
      apply within_iff in AinR. rewrite (chain_under_root m Ad T FA NAd Ua) in AinR.
      destruct AinR as [E | [E | []]]; [exact (NAdR E) | exact (NAr (eq_sym E))].
    + (* apart: each drop after the other *)
      assert (OtR : within m gt Ar = false).
      { destruct (within m gt Ar) eqn:E; [| reflexivity]. exfalso.
        destruct (comparable_within m gt Ad Ar T Ft WA E) as [E' | E']; congruence. }
      assert (Ht2 : In t (tasks K)) by (rewrite EKd; apply in_drop_tasks; [exact A | exact Ht_in | exact OtR]).
      apply In_nth_error in Ht2 as [i2 Hi2].
      assert (Gr : grown m K gt).
      { rewrite EKd. apply grown_drop; [exact (sees_reads m P) | rewrite <- EKd; exact (sees_reads K PK) | exact (sees_makers m P) | exact A |
                                       rewrite <- EKd; exact NmK | exact T | rewrite <- EKd; exact TK | exact Ft | exact OtR]. }
      assert (D12 : decide K i2 t = Some e1) by (apply (decide_grown m K i i2 t e1 Gr); [intros b r E; exfalso; exact (NoLeave b r E) | exact D1]).
      assert (R12 : resolve K t e1 = Drop Ad why) by (apply (resolve_drop_grown m K t e1 _ why C CK Gr R1)).
      pose proof (step_from K i2 t e1 _ NmK Hi2 D12 R12) as S12.
      apply (meet_from mD K _ _ S21 S12).
      pose proof WD as (_ & _ & _ & _ & _ & _ & WoD & _ & _ & _ & XoD & _ & FrD & _).
      rewrite EKD. eapply alike_trans'.
      { apply (drop_alike mD mD Ar (Some (Clash f' w')) (Some (Clash f w))); [apply machines_alike_refl, NmD | split; [exact WoD | split; [exact XoD | exact FrD]] |].
        split; discriminate. }
      cbn [do_edit]. rewrite EKd. unfold drop. rewrite EmD.
      apply (drop_drop_alike m Ad Ar (Some why) (Some (Clash f w)) (Refused taken_back) (Refused taken_back) W WD' WK' I FA FR NAd NAr AinR ORAd).
  - (* the round's layer joins whole, in either order *)
    assert (AWD : forall f w, find (layer h) f = Some w -> joins_well (answered mD j1 g2 (Ok v2) p2) u0 hu f w)
      by (intros f w Hw; apply (Jsame f w Hw), AW, Hw).
    assert (Rt0 : rehome_task g2 u0 t = t) by (apply rehome_task_same; exact Ngt2).
    destruct (kept_fields m j g2 (Ok v2) p2 v2 h hu q key x s (wf_keepable m W) Hg Kh Ng2 Hu AW) as (Kt & _). fold u0 K in Kt.
    assert (Ht2 : In t (tasks K)).
    { rewrite Kt. apply in_or_app. right. rewrite <- Rt0. apply in_map, (in_without (tasks m) j i); [congruence | exact Hi]. }
    apply In_nth_error in Ht2 as [i2 Hi2].
    (* the drop's task decides as it did, inside the round or outside it *)
    assert (S12 : does K (do_edit K i2 (Drop Ad why)) /\ reached (do_edit K i2 (Drop Ad why))).
    { destruct (within m gt g2) eqn:Tin.
      - pose proof (views_grow_kept m j g2 (Ok v2) p2 v2 h hu q key x s gt (wf_keepable m W) Rt (sees_reads m P) (sees_reads K PK)
                                     TK Hg Kh Ng2 Hu AW Ft Tin) as VG.
        assert (NoMain : forall g0 r0 p0, e1 = eMain g0 r0 p0 -> into g2 u0 gt = gt).
        { intros g0 r0 p0 E. subst e1. cbn in R1. destruct (keeps_round declare m g0 r0 p0); discriminate. }
        pose proof (decide_moved m K i i2 t (into g2 u0 gt) e1 VG NoLeave NoMain D1) as D12.
        pose proof (resolve_drop_kept_inside m j g2 (Ok v2) p2 v2 h hu q key x s t e1 Ad why (wf_keepable m W) Rt CK Hg Kh Ng2 Hu AW TK Ft Tin R1) as R12.
        fold K u0 gt in R12. change (moved t (into g2 u0 gt)) with (rehome_task g2 u0 t) in D12. rewrite Rt0 in D12, R12.
        split; [apply (step_from K i2 _ _ _ NmK Hi2 D12 R12) | apply (reached_edit K i2 _ _ _ Rm2 NmK Hi2 D12 R12)].
      - assert (Gr : grown m K gt)
          by (apply (grown_kept m j g2 (Ok v2) p2 v2 h hu q key x s gt W (reached_tries m R) (sees_makers m P) (sees_reads m P) (sees_reads K PK)
                                TK Hg Kh Ng2 Hu AW Ft Tin)).
        assert (D12 : decide K i2 t = Some e1) by (apply (decide_grown m K i i2 t e1 Gr); [intros b r E; exfalso; exact (NoLeave b r E) | exact D1]).
        assert (R12 : resolve K t e1 = Drop Ad why) by (apply (resolve_drop_grown m K t e1 _ why C CK Gr R1)).
        split; [apply (step_from K i2 t e1 _ NmK Hi2 D12 R12) | apply (reached_edit K i2 t e1); assumption]. }
    destruct S12 as [S12 R12'].
    assert (R21' : reached (do_edit mD j1 (Kept g2 (Ok v2) p2 v2))) by (apply (reached_edit mD j1 u e2); assumption).
    destruct (ctx _ R12') as (W12 & _). destruct (ctx _ R21') as (W21 & _).
    apply (meet_from mD K _ _ S21 S12).
    cbn [do_edit]. rewrite EmD in Hj1, AWD, W21 |- *.
    apply (ended_kept_alike m Ad (Some why) (Refused taken_back) j u j1 g2 p2 v2 h hu q key x s W WD' WK I Sh Hg Kh Ng2 Hu Hj Gu Hj1 AW AWD);
      [apply W21 | apply W12 | exact FA | exact NAd | exact Out |].
    destruct (within m Ad g2) eqn:Ain;
      [apply (back_not_holder m Ad (Some why) (Refused taken_back) g2 u W WD' FA Hu_in Gu Ain Out) |
       apply (back_not_apart m Ad (Some why) (Refused taken_back) g2 W WD' FA NAd Fg2 Ain Out)].
Qed.

Lemma meet_leave_kept m i t j u e1 e2 bt rt g2 r2 p2 v2 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Leave (group_of t) bt rt -> resolve m u e2 = Kept g2 r2 p2 v2 ->
  meet (do_edit m i (Leave (group_of t) bt rt)) (do_edit m j (Kept g2 r2 p2 v2)).
Proof.
  intros R Ne Hi Hj D1 D2 R1 R2.
  destruct (ctx m R) as (W & P & X). pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _).
  pose proof X as (X1 & _).
  destruct (kept_facts m j u e2 g2 r2 p2 v2 R Hj D2 R2) as (h & q & key & x & s & Ee2 & Gu & Er & Hg & Kh & Jx). subst r2.
  destruct (resolve_leave m t e1 _ bt rt R1) as [Ee1 _].
  destruct (decide_leave m i t bt rt ltac:(rewrite <- Ee1; exact D1)) as (rest & St & Bt).
  pose proof (leave_ok_of m i t bt rest W P X Hi St Bt) as Lt.
  pose proof Lt as (P' & N' & T' & C & Wp' & Wl' & Hi' & Ngt & Fgt & Ugt & Bgt).
  set (gt := group_of t) in *.
  assert (Hu_in : In u (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Ng2 : g2 <> []) by (rewrite <- Gu; apply X1, Hu_in).
  assert (Fg2 : found m g2) by (unfold found; rewrite Hg; discriminate).
  pose proof Hg as Hg'. apply find_group_some in Hg' as [Hin2 Gh2].
  pose proof Bgt as Bgt0. apply block_alone_iff in Bgt0 as (Bt1 & Bt2 & Bt3).
  assert (Ogt : within m g2 gt = false).
  { rewrite <- Gu. apply Bt1. apply (in_without (tasks m) i j); [congruence | exact Hj]. }
  assert (Ng2t : g2 <> gt) by (intro E; rewrite E, within_refl in Ogt; discriminate).
  set (u0 := up h).
  assert (Eu0 : up_of m g2 = u0) by (unfold up_of; rewrite Hg; reflexivity).
  assert (Fu0 : found m u0) by (rewrite <- Eu0; apply found_up; assumption).
  destruct (find_group m u0) as [hu |] eqn:Hu; [| contradiction].
  assert (Nu0 : u0 <> []).
  { intro E. destruct (sees_under m P h Hin2 ltac:(rewrite Gh2; exact Ng2) E) as [q' Kq]. rewrite Kh in Kq. discriminate. }
  assert (Ou0gt : within m u0 gt = false) by (rewrite <- Eu0; apply up_outside; assumption).
  assert (Nu0t : u0 <> gt) by (intro E; rewrite E, within_refl in Ou0gt; discriminate).
  assert (Nu0g : u0 <> g2).
  { intro E. pose proof (up_not_within m g2 T Fg2 Ng2) as Nw. rewrite Eu0, E, within_refl in Nw. discriminate. }
  assert (Wg2u0 : within m g2 u0 = true) by (rewrite (within_step m g2 u0 T Fg2 Ng2), Eu0, within_refl, orb_true_r; reflexivity).
  destruct (find_group m gt) as [hgt |] eqn:Hgt; [| contradiction]. pose proof Hgt as Hgt'. apply find_group_some in Hgt' as [Ingt Ggt].
  assert (Uh : up hgt = []) by (unfold up_of in Ugt; rewrite Hgt in Ugt; exact Ugt).
  destruct (sees_under m P hgt Ingt ltac:(rewrite Ggt; exact Ngt) Uh) as [qb Kb].
  assert (Frgt : frame_of m gt = gt).
  { apply frame_of_not_through; [exact T | apply through_root, (sees_root m P) | exact Fgt |].
    unfold through, kind_of. rewrite Hgt, Kb. reflexivity. }
  assert (A1 : within m (frame_of m gt) (frame_of m g2) = false).
  { rewrite Frgt. destruct (within m gt (frame_of m g2)) eqn:E; [| reflexivity]. exfalso.
    apply within_iff in E. rewrite (chain_under_root m gt T Fgt Ngt Ugt) in E. destruct E as [E | [E | []]].
    - pose proof (frame_of_in m g2) as Fi. rewrite <- E in Fi. apply within_iff in Fi. congruence.
    - apply (frame_not_root m g2 P T Fg2 Ng2). symmetry. exact E. }
  assert (A2 : within m (frame_of m g2) (frame_of m gt) = false).
  { rewrite Frgt. destruct (within m (frame_of m g2) gt) eqn:E; [| reflexivity]. exfalso.
    rewrite (within_trans m g2 (frame_of m g2) gt T Fg2 (proj2 (within_iff m _ _) (frame_of_in m g2)) E) in Ogt. discriminate. }
  pose proof (reached_layers_home m R) as Lh. pose proof (reached_tries m R) as Tr.
  assert (Lap : forall f w, find (layer h) f = Some w -> find (layer_of m gt) f = None).
  { intros f w Hw. unfold layer_of. rewrite Hgt. apply (layers_apart m g2 h gt hgt f w W Lh Tr Hg Ng2 Hgt Ngt A1 A2 Hw). }
  (* each step after the other *)
  set (mL := do_edit m i (Leave gt bt rt)). set (K := do_edit m j (Kept g2 (Ok v2) p2 v2)).
  assert (Rm1 : reached mL) by (apply (reached_edit m i t e1); assumption).
  assert (Rm2 : reached K) by (apply (reached_edit m j u e2); assumption).
  destruct (ctx mL Rm1) as (WL & PL & XL). destruct (ctx K Rm2) as (WK & PK & XK).
  pose proof WL as (TL & NmL & _). pose proof WK as (TK & NmK & _).
  destruct (leave_obs m i t bt rt P' N' T' C Wp' Wl' Hi' Ngt Fgt Ugt Bgt) as (LL & hr & Er & ELL & Et & Eg & Ew & Ei & Ex & Ev).
  fold gt mL in Et, Eg, Ew, Ei, Ex, Ev.
  assert (FL : forall y, y <> gt -> y <> [] -> find_group mL y = find_group m y).
  { intros y N1 N2. rewrite Eg. destruct (same_path y gt) eqn:E; [apply same_path_true in E; contradiction |].
    destruct (same_path y []) eqn:E'; [apply same_path_true in E'; contradiction | reflexivity]. }
  assert (HgL : find_group mL g2 = Some h) by (rewrite FL; assumption).
  assert (HuL : find_group mL u0 = Some hu) by (rewrite FL; assumption).
  assert (Hj1 : In u (tasks mL)) by (apply (in_leave_tasks m i t bt rt j u Lt); [congruence | exact Hj]).
  apply In_nth_error in Hj1 as [j1 Hj1].
  assert (D21 : decide mL j1 u = Some e2) by (rewrite Ee2 in D2 |- *; apply (decide_main_after m mL j j1 u g2 (Ok v2) p2 D2)).
  assert (R21 : resolve mL u e2 = Kept g2 (Ok v2) p2 v2) by (apply (resolve_kept_after m mL u e2 g2 (Ok v2) p2 v2 h h R2 Hg HgL eq_refl)).
  pose proof (step_from mL j1 u e2 _ NmL Hj1 D21 R21) as S21.
  (* the round's layer joins alike before and after the leave: their frames are apart *)
  assert (Jsame : forall f w, find (layer h) f = Some w ->
            joins_well (answered mL j1 g2 (Ok v2) p2) u0 hu f w <-> joins_well (answered m j g2 (Ok v2) p2) u0 hu f w).
  { intros f w Hw. apply joins_well_eq; [| reflexivity]. rewrite !held_upto_answered.
    pose proof (chain_leave m i t bt rt u0 Lt TL Fu0 Ou0gt) as Ch. fold gt mL in Ch. rewrite Ch.
    pose proof (leave_reads_same m i t bt rt f (chain m u0) Lt (Lap f w Hw)) as Hr. fold gt mL in Hr. apply Hr.
    intros y Hy E. apply within_iff in Hy. fold gt in E. rewrite E, Ou0gt in Hy. discriminate. }
  assert (WL2 : forall y a, found m y -> within m y gt = false -> within mL y a = within m y a).
  { intros y a Fy Oy. unfold within. pose proof (chain_leave m i t bt rt y Lt TL Fy Oy) as Ch. fold gt mL in Ch. rewrite Ch. reflexivity. }
  destruct (kept_split m j g2 (Ok v2) p2 v2 h hu T Hg Ng2 Hu) as [(NA & f & w & EK) | AW].
  - (* the round's layer refuses: the attempt around fails, in either order *)
    destruct (kept_split mL j1 g2 (Ok v2) p2 v2 h hu TL HgL Ng2 HuL) as [(_ & f' & w' & EKL) | AWL].
    2: { exfalso. apply NA. intros f0 w0 H0. apply (Jsame f0 w0 H0), AWL, H0. }
    fold u0 K in EK. fold u0 in EKL.
    destruct (attempt_of_props m u0 T P Fu0) as (WA & FA & KA & NA0 & LA).
    set (Ar := attempt_of m u0) in *.
    assert (NAr : Ar <> []) by (apply NA0, Nu0).
    assert (Wg : within m g2 Ar = true) by (apply (within_trans m g2 u0 Ar T Fg2 Wg2u0 WA)).
    assert (Wu : within m (group_of u) Ar = true) by (rewrite Gu; exact Wg).
    rewrite (drop_answered_eq m j u g2 (Ok v2) p2 Ar _ Hj Wu Wg) in EK.
    assert (ArL : attempt_of mL u0 = Ar).
    { unfold Ar, attempt_of. pose proof (chain_leave m i t bt rt u0 Lt TL Fu0 Ou0gt) as Ch. fold gt mL in Ch. rewrite Ch. f_equal.
      apply filter_ext_in. intros y Hy. unfold kind_of. rewrite Eg.
      destruct (same_path y gt) eqn:E1; [apply same_path_true in E1; exfalso; apply within_iff in Hy; rewrite E1, Ou0gt in Hy; discriminate |].
      destruct (same_path y []) eqn:E2; [apply same_path_true in E2; subst y; rewrite Er; reflexivity | reflexivity]. }
    assert (WgL : within mL g2 Ar = true) by (rewrite WL2; assumption).
    assert (WuL : within mL (group_of u) Ar = true) by (rewrite Gu; exact WgL).
    rewrite ArL, (drop_answered_eq mL j1 u g2 (Ok v2) p2 Ar _ Hj1 WuL WgL) in EKL.
    assert (OtA : within m gt Ar = false).
    { destruct (within m gt Ar) eqn:E; [| reflexivity]. exfalso. apply within_iff in E. rewrite (chain_under_root m gt T Fgt Ngt Ugt) in E.
      destruct E as [E | [E | []]]; [| apply NAr; symmetry; exact E]. rewrite <- E in WA. rewrite WA in Ou0gt. discriminate. }
    assert (OAt : within m Ar gt = false).
    { destruct (within m Ar gt) eqn:E; [| reflexivity]. rewrite (within_trans m u0 Ar gt T Fu0 WA E) in Ou0gt. discriminate. }
    assert (EKd : K = ended m Ar (Some (Clash f w)) (Refused taken_back)) by (rewrite EK; reflexivity).
    assert (WK' : wf improve (ended m Ar (Some (Clash f w)) (Refused taken_back))) by (rewrite <- EKd; exact WK).
    assert (Ht2 : In t (tasks K)) by (rewrite EKd; apply in_drop_tasks; [exact A | eapply nth_error_In; exact Hi | exact OtA]).
    apply In_nth_error in Ht2 as [i2 Hi2].
    assert (FgtK : find_group K gt = find_group m gt).
    { rewrite EKd. apply find_group_drop; [exact A | rewrite <- EKd; exact NmK | exact Fgt | exact OtA]. }
    assert (D12 : decide K i2 t = Some e1).
    { rewrite Ee1 in D1 |- *. apply (decide_leave_any m K i i2 t bt rt D1). intros B0 U0. split.
      - rewrite EKd in Hi2 |- *. apply (block_alone_drop m Ar (Some (Clash f w)) (Refused taken_back) i t i2 W WK'); try assumption.
        apply reached_gives_back_inside, R.
      - fold gt. unfold up_of. rewrite FgtK. exact U0. }
    assert (R12 : resolve K t e1 = Leave gt bt rt) by (rewrite Ee1; reflexivity).
    pose proof (step_from K i2 t e1 _ NmK Hi2 D12 R12) as S12.
    assert (R12' : reached (do_edit K i2 (Leave gt bt rt))) by (apply (reached_edit K i2 t e1); assumption).
    assert (R21' : reached (do_edit mL j1 (Kept g2 (Ok v2) p2 v2))) by (apply (reached_edit mL j1 u e2); assumption).
    destruct (ctx _ R12') as (W12 & _). destruct (ctx _ R21') as (W21 & _).
    apply (meet_from mL K _ _ S21 S12).
    pose proof WL as (_ & _ & _ & _ & _ & _ & WoL & _ & _ & _ & XoL & _ & FrL & _).
    assert (Ng21 : names_once (drop mL Ar (Some (Clash f w)))).
    { pose proof (proj1 (proj2 W21)) as N21. rewrite EKL in N21. unfold names_once, drop in *.
      rewrite (proj1 (proj2 (drop_fields mL Ar (Some (Clash f' w')) _ FrL))) in N21.
      rewrite (proj1 (proj2 (drop_fields mL Ar (Some (Clash f w)) _ FrL))). exact N21. }
    destruct (decide_leave K i2 t bt rt ltac:(rewrite <- Ee1; exact D12)) as (rest2 & St2 & Ba2).
    pose proof (leave_ok_of K i2 t bt rest2 WK PK XK Hi2 St2 Ba2) as Lt2.
    rewrite EKL. eapply alike_trans'.
    { apply (drop_alike mL mL Ar (Some (Clash f' w')) (Some (Clash f w))); [apply machines_alike_refl, NmL | split; [exact WoL | split; [exact XoL | exact FrL]] |].
      split; discriminate. }
    apply alike_sym'. rewrite EKd in Lt2, W12 |- *. unfold drop.
    apply (leave_drop_alike m Ar i t (Some (Clash f w)) (Refused taken_back) bt rt i2 W WK'); try assumption.
    + apply reached_gives_back_inside, R.
    + apply WK'.
    + apply W12.
  - (* the round's layer joins whole, in either order *)
    assert (AWL : forall f w, find (layer h) f = Some w -> joins_well (answered mL j1 g2 (Ok v2) p2) u0 hu f w)
      by (intros f w Hw; apply (Jsame f w Hw), AW, Hw).
    pose proof (wf_keepable m W) as Kp. pose proof (wf_keepable mL WL) as KpL.
    destruct (kept_fields m j g2 (Ok v2) p2 v2 h hu q key x s Kp Hg Kh Ng2 Hu AW) as (Kt & Kw & Ki & Kx & Kv & LK & FLK & Kf).
    fold u0 K in Kt, Kw, Ki, Kx, Kv, Kf.
    destruct (kept_fields mL j1 g2 (Ok v2) p2 v2 h hu q key x s KpL HgL Kh Ng2 HuL AWL) as (At & Aw & Ai & Ax & Av & LA & FLA & Af).
    fold u0 in At, Aw, Ai, Ax, Av, Af.
    assert (WK2 : forall y a, found m y -> y <> g2 -> found m a -> a <> g2 -> within K y a = within m y a)
      by (intros y a Fy Ny Fa Na; apply (kept_within m j g2 (Ok v2) p2 v2 h hu q key x s a y Kp Hg Kh Ng2 Hu AW TK Fa Na Fy Ny)).
    assert (Ou0gtK : within K u0 gt = false) by (rewrite WK2; first [assumption | congruence]).
    assert (Rt : rehome_task g2 u0 t = t) by (apply rehome_task_same; fold gt; congruence).
    assert (Ht2 : In t (tasks K)).
    { rewrite Kt. apply in_or_app. right. rewrite <- Rt. apply in_map, (in_without (tasks m) j i); [congruence | exact Hi]. }
    apply In_nth_error in Ht2 as [i2 Hi2].
    assert (FgtK : find_group K gt = Some (reup g2 u0 hgt)).
    { rewrite Kf. destruct (same_path gt g2) eqn:E1; [apply same_path_true in E1; congruence |].
      destruct (same_path gt u0) eqn:E2; [apply same_path_true in E2; congruence |]. rewrite Hgt. reflexivity. }
    assert (UgtK : up_of K gt = []).
    { unfold up_of. rewrite FgtK. cbn. unfold into. rewrite Uh. destruct (same_path [] g2) eqn:E; [apply same_path_true in E; symmetry in E; contradiction | reflexivity]. }
    (* only t runs in its block, after the round is kept too *)
    assert (BaK : block_alone K i2 gt = true).
    { pose proof (filter_without (fun w0 => within m (group_of w0) gt) (tasks m) i t Hi (within_refl m gt)) as Pm.
      rewrite (filter_none_in _ (without i (tasks m))) in Pm by exact Bt1.
      assert (Pk : Permutation (filter (fun w0 => within K (group_of w0) gt) (tasks K)) [t]).
      { rewrite Kt, filter_app, (filter_none_in _ (woken _ _ _ _)).
        2: { intros w0 Hw0. rewrite (woken_group m g2 _ _ w0 Wp Hw0 ltac:(rewrite Hg; discriminate)), Eu0. exact Ou0gtK. }
        cbn [app]. rewrite filter_map_swap.
        rewrite (filter_ext_in (fun w0 => within K (group_of (rehome_task g2 u0 w0)) gt) (fun w0 => within m (group_of w0) gt)).
        2: { intros w0 Hw0. assert (Fw : found m (group_of w0)) by (apply (tasks_found m w0 G), (in_without_in _ j), Hw0).
             unfold rehome_task. cbn [group_of moved]. unfold into. destruct (same_path (group_of w0) g2) eqn:E.
             - apply same_path_true in E. rewrite E, Ou0gtK, Ogt. reflexivity.
             - apply WK2; [exact Fw | intro E'; rewrite E', same_path_refl in E; discriminate | exact Fgt | congruence]. }
        rewrite (filter_without_out _ (tasks m) j u Hj) by (rewrite Gu; exact Ogt).
        eapply Permutation_trans; [apply Permutation_map, Pm |]. simpl. rewrite Rt. apply Permutation_refl. }
      pose proof (filter_without (fun w0 => within K (group_of w0) gt) (tasks K) i2 t Hi2 (within_refl K gt)) as P2.
      assert (E0 : filter (fun w0 => within K (group_of w0) gt) (without i2 (tasks K)) = []).
      { assert (Pl : Permutation (t :: filter (fun w0 => within K (group_of w0) gt) (without i2 (tasks K))) [t])
          by (eapply Permutation_trans; [apply Permutation_sym, P2 | exact Pk]).
        apply Permutation_length in Pl. simpl in Pl. injection Pl as Pl. apply length_zero_iff_nil. exact Pl. }
      apply block_alone_iff. split; [| split].
      - intros w0 Hw0. destruct (within K (group_of w0) gt) eqn:Ewk; [| reflexivity].
        assert (In w0 (filter (fun w1 => within K (group_of w1) gt) (without i2 (tasks K)))) by (apply filter_In; auto).
        rewrite E0 in H. contradiction.
      - intros h' Hh'. destruct (strictly K (gid h') gt) eqn:Es; [| reflexivity]. exfalso.
        apply strictly_iff in Es as [Ws Ns].
        pose proof (find_group_in K h' NmK Hh') as Fh'. rewrite Kf in Fh'.
        destruct (same_path (gid h') g2) eqn:E1; [discriminate |].
        destruct (same_path (gid h') u0) eqn:E2.
        + apply same_path_true in E2. rewrite E2, Ou0gtK in Ws. discriminate.
        + destruct (find_group m (gid h')) as [h0 |] eqn:E0'; [| discriminate].
          assert (Fh0 : found m (gid h')) by (unfold found; rewrite E0'; discriminate).
          rewrite WK2 in Ws; [| exact Fh0 | intro E; rewrite E, same_path_refl in E1; discriminate | exact Fgt | congruence].
          apply find_group_some in E0' as [In0 G0]. pose proof (Bt2 h0 In0) as S0. rewrite G0 in S0. unfold strictly in S0.
          rewrite Ws in S0. destruct (same_path (gid h') gt) eqn:E3; [apply same_path_true in E3; contradiction | discriminate].
      - intros e He. rewrite Ki in He. apply in_map_iff in He as ([[a0 s0] w0] & <- & He0). unfold rehome_item. cbn. unfold into.
        destruct (same_path a0 g2) eqn:E; [exact Ou0gtK |].
        assert (Fa : found m a0) by (apply (proj1 (proj2 G (a0, s0, w0) He0))).
        rewrite WK2; [apply (Bt3 _ He0) | exact Fa | intro E'; rewrite E', same_path_refl in E; discriminate | exact Fgt | congruence]. }
    assert (D12 : decide K i2 t = Some e1).
    { rewrite Ee1 in D1 |- *. apply (decide_leave_any m K i i2 t bt rt D1). intros _ _. split; [exact BaK | exact UgtK]. }
    assert (R12 : resolve K t e1 = Leave gt bt rt) by (rewrite Ee1; reflexivity).
    pose proof (step_from K i2 t e1 _ NmK Hi2 D12 R12) as S12.
    assert (R12' : reached (do_edit K i2 (Leave gt bt rt))) by (apply (reached_edit K i2 t e1); assumption).
    assert (R21' : reached (do_edit mL j1 (Kept g2 (Ok v2) p2 v2))) by (apply (reached_edit mL j1 u e2); assumption).
    destruct (ctx _ R12') as (W12 & _). destruct (ctx _ R21') as (W21 & _).
    apply (meet_from mL K _ _ S21 S12).
    pose proof WK as (_ & _ & _ & _ & _ & WpK & _ & WlK & _ & _ & _ & _ & _ & _ & _ & _ & CK).
    assert (FgtK' : found K (group_of t)).
    { unfold found. fold gt. rewrite FgtK. discriminate. }
    assert (L2 : leave_ok K i2 t)
      by (exact (conj PK (conj NmK (conj TK (conj CK (conj WpK (conj WlK (conj Hi2 (conj Ngt (conj FgtK' (conj UgtK BaK))))))))))).
    assert (Otg : within m gt g2 = false).
    { destruct (within m gt g2) eqn:E; [| reflexivity]. apply within_iff in E. rewrite (chain_under_root m gt T Fgt Ngt Ugt) in E.
      destruct E as [E | [E | []]]; [exfalso; exact (Ng2t (eq_sym E)) | exfalso; exact (Ng2 (eq_sym E))]. }
    assert (Hu0' : In u (without i (tasks m))) by (apply (in_without (tasks m) i j); [congruence | exact Hj]).
    apply In_nth_error in Hu0' as [j' Hj'].
    pose proof (without_perm (without i (tasks m)) j' u Hj') as P0.
    set (Rest := without j' (without i (tasks m))) in *.
    assert (Pa : Permutation (without j1 (tasks mL)) (woken (awaiting m) gt (Ok 0) (leave_at m gt) ++ Rest)).
    { apply (without_of_perm _ _ j1 u Hj1). rewrite Et.
      eapply Permutation_trans; [apply Permutation_app_head, P0 | apply Permutation_sym, Permutation_middle]. }
    assert (Pj : Permutation (without j (tasks m)) (t :: Rest)).
    { apply (without_of_perm _ _ j u Hj). eapply Permutation_trans; [apply (without_perm _ i t Hi) |].
      eapply Permutation_trans; [apply perm_skip, P0 | apply perm_swap]. }
    assert (Pb : Permutation (without i2 (tasks K)) (woken (awaiting m) g2 (Ok v2) None ++ map (rehome_task g2 u0) Rest)).
    { apply (without_of_perm _ _ i2 t Hi2). rewrite Kt.
      eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, Pj |]. cbn [map]. rewrite Rt.
      apply Permutation_sym, Permutation_middle. }
    apply (leave_kept_as m i t bt rt K (do_edit mL j1 (Kept g2 (Ok v2) p2 v2)) g2 h hu v2 None (without j (tasks m)) (without j1 (tasks mL)) i2 Rest
             W WL WK Lt L2 Hg Ng2 Hu Ogt Otg (kept_fields m j g2 (Ok v2) p2 v2 h hu q key x s Kp Hg Kh Ng2 Hu AW));
      [| exact Pa | exact Pb | | apply W21 | apply W12].
    + intros huL E. rewrite (HuL : find_group (do_edit m i (Leave (group_of t) bt rt)) (up h) = Some hu) in E. injection E as <-. apply (kept_fields mL j1 g2 (Ok v2) p2 v2 h hu q key x s KpL HgL Kh Ng2 HuL AWL).
    + intro E. exfalso. exact (Nu0 E).
Qed.

(* Two rounds apart, each joining where it stands: where the first joins
   after the second is kept, the second joins after the first is kept,
   since the machine past both is consistent and holds what each joins. *)
Lemma kept_joins_after m i j g1 p1 v1 h1 q1 key1 x1 s1 hu1 g2 p2 v2 h2 q2 key2 x2 s2 hu2 j1 i2 hu1' hu2' :
  let K1 := do_edit m i (Kept g1 (Ok v1) p1 v1) in let K2 := do_edit m j (Kept g2 (Ok v2) p2 v2) in
  reached m -> reached K1 -> reached K2 -> reached (do_edit K2 i2 (Kept g1 (Ok v1) p1 v1)) ->
  find_group m g1 = Some h1 -> kind h1 = Round q1 key1 x1 s1 -> g1 <> [] -> find_group m (up h1) = Some hu1 ->
  find_group m g2 = Some h2 -> kind h2 = Round q2 key2 x2 s2 -> g2 <> [] -> find_group m (up h2) = Some hu2 ->
  within m g1 g2 = false -> within m g2 g1 = false ->
  (forall f w, find (layer h1) f = Some w -> joins_well (answered m i g1 (Ok v1) p1) (up h1) hu1 f w) ->
  (forall f w, find (layer h2) f = Some w -> joins_well (answered m j g2 (Ok v2) p2) (up h2) hu2 f w) ->
  find_group K1 (up h2) = Some hu2' -> find_group K2 (up h1) = Some hu1' ->
  (forall f w, find (layer h1) f = Some w -> joins_well (answered K2 i2 g1 (Ok v1) p1) (up h1) hu1' f w) ->
  forall f w, find (layer h2) f = Some w -> joins_well (answered K1 j1 g2 (Ok v2) p2) (up h2) hu2' f w.
Proof.
  intros K1 K2 R R1 R2 RB H1 Kh1 Ng1 Hu1 H2 Kh2 Ng2 Hu2 O12 O21 AW1 AW2 Hu2' Hu1' AW12 f0 w0 Hf0.
  destruct (ctx m R) as (W & _). pose proof W as (T & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C).
  destruct (ctx K1 R1) as (W1 & _). pose proof W1 as (T1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C1).
  destruct (ctx K2 R2) as (W2 & _). pose proof W2 as (T2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C2).
  destruct (ctx _ RB) as (WB & _). pose proof WB as (TB & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CB).
  set (OB := do_edit K2 i2 (Kept g1 (Ok v1) p1 v1)) in *.
  pose proof (wf_keepable m W) as Kp. pose proof (wf_keepable K2 W2) as Kp2.
  destruct (kept_layers m i g1 (Ok v1) p1 v1 h1 hu1 q1 key1 x1 s1 Kp H1 Kh1 Ng1 Hu1 AW1) as (_ & _ & L13). fold K1 in L13.
  destruct (kept_layers m j g2 (Ok v2) p2 v2 h2 hu2 q2 key2 x2 s2 Kp H2 Kh2 Ng2 Hu2 AW2) as (L21 & L22 & _). fold K2 in L21, L22.
  destruct (kept_outside m i g1 (Ok v1) p1 v1 h1 hu1 q1 key1 x1 s1 Kp H1 Kh1 Ng1 Hu1 AW1 T1) as (_ & Ch1 & Kd1). fold K1 in Ch1, Kd1.
  destruct (kept_outside m j g2 (Ok v2) p2 v2 h2 hu2 q2 key2 x2 s2 Kp H2 Kh2 Ng2 Hu2 AW2 T2) as (Sm2 & Ch2 & Kd2). fold K2 in Sm2, Ch2, Kd2.
  destruct (kept_round m j g2 (Ok v2) p2 v2 h2 hu2 q2 key2 x2 s2 g1 h1 Kp H2 Kh2 Ng2 Hu2 AW2 T2 H1 Ng1 O12 O21) as (H1k & _ & W1k & _). fold K2 in H1k, W1k.
  destruct (kept_round m i g1 (Ok v1) p1 v1 h1 hu1 q1 key1 x1 s1 g2 h2 Kp H1 Kh1 Ng1 Hu1 AW1 T1 H2 Ng2 O21 O12) as (_ & _ & _ & OnU2).
  destruct (kept_layers K2 i2 g1 (Ok v1) p1 v1 h1 hu1' q1 key1 x1 s1 Kp2 H1k Kh1 Ng1 Hu1' AW12) as (LB1 & LB2 & _). fold OB in LB1, LB2.
  destruct (kept_outside K2 i2 g1 (Ok v1) p1 v1 h1 hu1' q1 key1 x1 s1 Kp2 H1k Kh1 Ng1 Hu1' AW12 TB) as (_ & ChB & KdB). fold OB in ChB, KdB.
  assert (F2 : found m g2) by (unfold found; rewrite H2; discriminate).
  assert (Fu2 : found m (up h2)) by (unfold found; rewrite Hu2; discriminate).
  assert (Ou2 : within m (up h2) g2 = false) by (replace (up h2) with (up_of m g2) by (unfold up_of; rewrite H2; reflexivity); apply up_not_within; assumption).
  assert (OnU : forall y, In y (chain m (up h2)) -> found m y /\ within m y g1 = false /\ within m y g2 = false).
  { intros y Hy. destruct (OnU2 y Hy) as [Fy O1]. split; [exact Fy | split; [exact O1 |]].
    destruct (within m y g2) eqn:E; [| reflexivity]. rewrite (within_trans m (up h2) y g2 T Fu2 (proj2 (within_iff m (up h2) y) Hy) E) in Ou2. discriminate. }
  assert (FK2 : forall y, found m y -> within m y g2 = false -> found K2 y).
  { intros y Fy Oy. destruct (list_eq_dec Nat.eq_dec y (up h2)) as [-> | Ny].
    { destruct (kept_fields m j g2 (Ok v2) p2 v2 h2 hu2 q2 key2 x2 s2 Kp H2 Kh2 Ng2 Hu2 AW2) as (_ & _ & _ & _ & _ & L2 & _ & K2f).
      assert (Nug : up h2 <> g2) by (intro E; rewrite E, within_refl in Ou2; discriminate).
      unfold found. fold K2 in K2f. rewrite K2f, (same_path_ne _ _ Nug), same_path_refl. discriminate. }
    unfold found. rewrite (Sm2 y Fy Oy Ny). exact Fy. }
  assert (Up : forall y, In y (chain m (up h2)) -> kind_of OB y = kind_of K1 y).
  { intros y Hy. destruct (OnU y Hy) as (Fy & O1 & O2). rewrite (Kd1 y Fy O1), <- (Kd2 y Fy O2). apply KdB; [apply FK2; assumption |].
    unfold within. rewrite (Ch2 y Fy O2). exact O1. }
  assert (ChU : chain OB (up h2) = chain K1 (up h2)).
  { destruct (OnU (up h2) (chain_head m (up h2))) as (_ & O1 & O2). rewrite (Ch1 _ Fu2 O1), <- (Ch2 _ Fu2 O2). apply ChB; [apply FK2; assumption |].
    unfold within. rewrite (Ch2 _ Fu2 O2). exact O1. }
  assert (UpB : upto_round OB (chain OB (up h2)) = upto_round K1 (chain K1 (up h2))).
  { rewrite ChU. apply upto_round_kinds_in. intros y Hy. destruct (OnU (up h2) (chain_head m (up h2))) as (_ & O1 & _).
    rewrite (Ch1 _ Fu2 O1) in Hy. apply Up, Hy. }
  rewrite joins_well_answered.
  destruct (joins_well_dec K1 (up h2) hu2' f0 w0) as [J | NJ]; [exact J | exfalso].
  destruct (joins_refused K1 (up h2) hu2' f0 w0 C1 Hu2' NJ) as (z & Ez & Nz).
  assert (Gb : forall y, In y (upto_round K1 (chain K1 (up h2))) -> opt_up f0 (find (layer_of K1 y) f0) (find (layer_of OB y) f0)).
  { intros y Hy. destruct (OnU (up h2) (chain_head m (up h2))) as (_ & O1 & _). rewrite (Ch1 _ Fu2 O1) in Hy.
    apply upto_round_within in Hy. destruct (OnU y Hy) as (Fy & Oy1 & Oy2).
    assert (Ny1 : y <> g1) by (intro E; rewrite E, within_refl in Oy1; discriminate).
    assert (Ny2 : y <> g2) by (intro E; rewrite E, within_refl in Oy2; discriminate).
    apply L13; [exact Ny1 | apply (opt_up_trans _ _ _ _ (L21 y f0 Ny2) (LB1 y f0 Ny1)) | intros Ey; rewrite Ey; apply LB2]. }
  pose proof (judged_up K1 OB (up h2) f0 C1 CB UpB Gb) as Ub. rewrite Ez in Ub. destruct Ub as (Z & EZ & UZ).
  destruct (OnU (up h2) (chain_head m (up h2))) as (_ & O1u & _).
  assert (Nu1 : up h2 <> g1) by (intro E; rewrite E, within_refl in O1u; discriminate).
  pose proof (opt_up_trans _ _ _ _ (L22 f0) (LB1 (up h2) f0 Nu1)) as Uw. rewrite Hf0 in Uw. destruct Uw as (o & Eo & Uo).
  destruct (judged_above OB (up h2) f0 (up h2) o CB (upto_round_head OB (up h2)) Eo) as (Z' & EZ' & UZ'). rewrite EZ in EZ'. injection EZ' as <-.
  destruct (join_least improve laws f0 z w0 Z UZ (up_trans improve laws f0 w0 o Z Uo UZ')) as (y & Ey & _). congruence.
Qed.

(* Two rounds apart kept, the second one's layer refused where it stands:
   the attempt around it fails, in either order. *)
Lemma meet_kept_refused m i t j u e1 e2 g1 p1 v1 g2 p2 v2 h1 q1 key1 x1 s1 h2 q2 key2 x2 s2 hu1 hu2 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  e1 = eMain g1 (Ok v1) p1 -> e2 = eMain g2 (Ok v2) p2 ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Kept g1 (Ok v1) p1 v1 -> resolve m u e2 = Kept g2 (Ok v2) p2 v2 ->
  group_of t = g1 -> group_of u = g2 ->
  find_group m g1 = Some h1 -> kind h1 = Round q1 key1 x1 s1 -> find_group m g2 = Some h2 -> kind h2 = Round q2 key2 x2 s2 ->
  find_group m (up h1) = Some hu1 -> find_group m (up h2) = Some hu2 ->
  within m g1 g2 = false -> within m g2 g1 = false ->
  ~ (forall f w, find (layer h2) f = Some w -> joins_well (answered m j g2 (Ok v2) p2) (up h2) hu2 f w) ->
  meet (do_edit m i (Kept g1 (Ok v1) p1 v1)) (do_edit m j (Kept g2 (Ok v2) p2 v2)).
Proof.
  intros R Nij Hi Hj Ee1 Ee2 D1 D2 R1 R2 Gt Gu H1 Kh1 H2 Kh2 Hu1 Hu2 O12 O21 NA2.
  destruct (ctx m R) as (W & P & X). pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _ & _ & _ & C).
  pose proof X as (X1 & _).
  pose proof (reached_shaped m R) as (Rt & Sh & Bu).
  pose proof (reached_gives_back_inside m R) as I.
  assert (Ht_in : In t (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Hu_in : In u (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Ng1 : g1 <> []) by (rewrite <- Gt; apply X1, Ht_in).
  assert (Ng2 : g2 <> []) by (rewrite <- Gu; apply X1, Hu_in).
  assert (F1 : found m g1) by (unfold found; rewrite H1; discriminate).
  assert (F2 : found m g2) by (unfold found; rewrite H2; discriminate).
  pose proof H1 as H1'. apply find_group_some in H1' as [In1 Gh1]. pose proof H2 as H2'. apply find_group_some in H2' as [In2 Gh2].
  set (u1 := up h1) in *. set (u2 := up h2) in *.
  assert (Eu1 : up_of m g1 = u1) by (unfold up_of; rewrite H1; reflexivity).
  assert (Eu2 : up_of m g2 = u2) by (unfold up_of; rewrite H2; reflexivity).
  assert (Fu1 : found m u1) by (unfold found; rewrite Hu1; discriminate).
  assert (Fu2 : found m u2) by (unfold found; rewrite Hu2; discriminate).
  assert (Nu1 : u1 <> []).
  { intro E. destruct (sees_under m P h1 In1 ltac:(rewrite Gh1; exact Ng1) E) as [q' Kq]. rewrite Kh1 in Kq. discriminate. }
  assert (Nu2 : u2 <> []).
  { intro E. destruct (sees_under m P h2 In2 ltac:(rewrite Gh2; exact Ng2) E) as [q' Kq]. rewrite Kh2 in Kq. discriminate. }
  destruct (attempt_of_props m u1 T P Fu1) as (WR1 & FR1 & KR1 & NR1 & LR1). set (Ar1 := attempt_of m u1) in *.
  destruct (attempt_of_props m u2 T P Fu2) as (WR2 & FR2 & KR2 & NR2 & LR2). set (Ar2 := attempt_of m u2) in *.
  assert (NAr1 : Ar1 <> []) by (apply NR1, Nu1). assert (NAr2 : Ar2 <> []) by (apply NR2, Nu2).
  assert (Wg1u1 : within m g1 u1 = true) by (rewrite (within_step m g1 u1 T F1 Ng1), Eu1, within_refl, orb_true_r; reflexivity).
  assert (Wg2u2 : within m g2 u2 = true) by (rewrite (within_step m g2 u2 T F2 Ng2), Eu2, within_refl, orb_true_r; reflexivity).
  assert (W1R : within m g1 Ar1 = true) by (apply (within_trans m g1 u1 Ar1 T F1 Wg1u1 WR1)).
  assert (W2R : within m g2 Ar2 = true) by (apply (within_trans m g2 u2 Ar2 T F2 Wg2u2 WR2)).
  assert (NR : forall g h q key x s A, find_group m g = Some h -> kind h = Round q key x s -> no_round (kind_of m A) -> g <> A).
  { intros g h q key x s A0 Hg Kh KA E. rewrite <- E in KA. unfold kind_of in KA. rewrite Hg, Kh in KA. exact KA. }
  (* an attempt holding the other round holds the other's attempt: that is the first group out from its round that is no round *)
  assert (In12 : within m g2 Ar1 = true -> within m Ar2 Ar1 = true).
  { intro W2. apply LR2; [| exact KR1]. rewrite <- Eu2. apply (within_up_of m g2 Ar1 T F2 W2 (NR g2 h2 _ _ _ _ Ar1 H2 Kh2 KR1)). }
  assert (In21 : within m g1 Ar2 = true -> within m Ar1 Ar2 = true).
  { intro W1. apply LR1; [| exact KR2]. rewrite <- Eu1. apply (within_up_of m g1 Ar2 T F1 W1 (NR g1 h1 _ _ _ _ Ar2 H1 Kh1 KR2)). }
  assert (NoBlock : forall Aa Ab, found m Aa -> Aa <> [] -> Ab <> [] -> Aa <> Ab -> within m Aa Ab = true -> forall q, kind_of m Aa <> Block q).
  { intros Aa Ab Fa Na Nb Nab Wab qb Kb. unfold kind_of in Kb. destruct (find_group m Aa) as [ha |] eqn:Ea; [| discriminate].
    pose proof Ea as Ea'. apply find_group_some in Ea' as [Ina Ga].
    assert (Ua : up_of m Aa = []) by (unfold up_of; rewrite Ea; exact (Bu ha qb Ina Kb)).
    apply within_iff in Wab. rewrite (chain_under_root m Aa T Fa Na Ua) in Wab.
    destruct Wab as [E | [E | []]]; [exact (Nab E) | exact (Nb (eq_sym E))]. }
  set (K1 := do_edit m i (Kept g1 (Ok v1) p1 v1)). set (K2 := do_edit m j (Kept g2 (Ok v2) p2 v2)).
  assert (Rm1 : reached K1) by (apply (reached_edit m i t e1); assumption).
  assert (Rm2 : reached K2) by (apply (reached_edit m j u e2); assumption).
  destruct (ctx K1 Rm1) as (W1 & P1 & _). destruct (ctx K2 Rm2) as (W2 & P2 & _).
  pose proof W1 as (T1 & Nm1 & _ & _ & _ & _ & Wo1 & _ & _ & _ & Xo1 & _ & A1 & _ & _ & _ & C1).
  pose proof W2 as (T2 & Nm2 & _ & _ & _ & _ & Wo2 & _ & _ & _ & Xo2 & _ & A2 & _ & _ & _ & C2).
  pose proof W as (_ & _ & _ & _ & _ & _ & Wo & _ & _ & _ & Xo & _ & _ & _).
  (* the second round refused: the attempt around it fails *)
  destruct (kept_split m j g2 (Ok v2) p2 v2 h2 hu2 T H2 Ng2 Hu2) as [(_ & f2 & w2 & EK2) | AW2]; [| contradiction].
  fold u2 K2 in EK2. rewrite (drop_answered_eq m j u g2 (Ok v2) p2 Ar2 _ Hj ltac:(rewrite Gu; exact W2R) W2R) in EK2.
  assert (EK2d : K2 = ended m Ar2 (Some (Clash f2 w2)) (Refused taken_back)) by (rewrite EK2; reflexivity).
  assert (WK2 : wf improve (ended m Ar2 (Some (Clash f2 w2)) (Refused taken_back))) by (rewrite <- EK2d; exact W2).
  (* the first round's step after the second refused, where the attempt that failed does not hold it *)
  assert (AfterK2 : within m g1 Ar2 = false ->
            exists i2, nth_error (tasks K2) i2 = Some t /\ does K2 (do_edit K2 i2 (Kept g1 (Ok v1) p1 v1)) /\
            find_group K2 g1 = Some h1 /\ find_group K2 u1 = Some hu1 /\ attempt_of K2 u1 = Ar1 /\ (forall a, within K2 g1 a = within m g1 a) /\
            (forall f w0, joins_well (answered K2 i2 g1 (Ok v1) p1) u1 hu1 f w0 <-> joins_well (answered m i g1 (Ok v1) p1) u1 hu1 f w0)).
  { intro O1. assert (Ht2 : In t (tasks K2)) by (rewrite EK2d; apply in_drop_tasks; [exact A | exact Ht_in | rewrite Gt; exact O1]).
    apply In_nth_error in Ht2 as [i2 Hi2]. exists i2.
    destruct (dropped_round m Ar2 (Some (Clash f2 w2)) (Refused taken_back) g1 h1 hu1 i i2 v1 p1 W ltac:(rewrite <- EK2d; exact Nm2)
                ltac:(rewrite <- EK2d; exact T2) H1 Hu1 Ng1 O1) as (H1d & Hu1d & Ad & Wd & Jd).
    rewrite <- EK2d in H1d, Hu1d, Ad, Wd, Jd.
    split; [exact Hi2 | split; [| split; [exact H1d | split; [exact Hu1d | split; [exact Ad | split; [exact Wd | exact Jd]]]]]].
    apply (step_from K2 i2 t e1 _ Nm2 Hi2).
    - rewrite Ee1 in D1 |- *. apply (decide_main_after m K2 i i2 t g1 (Ok v1) p1 D1).
    - apply (resolve_kept_after m K2 t e1 g1 (Ok v1) p1 v1 h1 h1 R1 H1 H1d eq_refl). }
  destruct (kept_split m i g1 (Ok v1) p1 v1 h1 hu1 T H1 Ng1 Hu1) as [(NA1 & f1 & w1 & EK1) | AW1].
  - (* both refused where they stand *)
    fold u1 K1 in EK1. rewrite (drop_answered_eq m i t g1 (Ok v1) p1 Ar1 _ Hi ltac:(rewrite Gt; exact W1R) W1R) in EK1.
    assert (EK1d : K1 = ended m Ar1 (Some (Clash f1 w1)) (Refused taken_back)) by (rewrite EK1; reflexivity).
    assert (WK1 : wf improve (ended m Ar1 (Some (Clash f1 w1)) (Refused taken_back))) by (rewrite <- EK1d; exact W1).
    assert (AfterK1 : within m g2 Ar1 = false ->
              exists j1, nth_error (tasks K1) j1 = Some u /\ does K1 (do_edit K1 j1 (Kept g2 (Ok v2) p2 v2)) /\
              find_group K1 g2 = Some h2 /\ find_group K1 u2 = Some hu2 /\ attempt_of K1 u2 = Ar2 /\ (forall a, within K1 g2 a = within m g2 a) /\
              (forall f w0, joins_well (answered K1 j1 g2 (Ok v2) p2) u2 hu2 f w0 <-> joins_well (answered m j g2 (Ok v2) p2) u2 hu2 f w0)).
    { intro O2. assert (Hu1' : In u (tasks K1)) by (rewrite EK1d; apply in_drop_tasks; [exact A | exact Hu_in | rewrite Gu; exact O2]).
      apply In_nth_error in Hu1' as [j1 Hj1]. exists j1.
      destruct (dropped_round m Ar1 (Some (Clash f1 w1)) (Refused taken_back) g2 h2 hu2 j j1 v2 p2 W ltac:(rewrite <- EK1d; exact Nm1)
                  ltac:(rewrite <- EK1d; exact T1) H2 Hu2 Ng2 O2) as (H2d & Hu2d & Ad & Wd & Jd).
      rewrite <- EK1d in H2d, Hu2d, Ad, Wd, Jd.
      split; [exact Hj1 | split; [| split; [exact H2d | split; [exact Hu2d | split; [exact Ad | split; [exact Wd | exact Jd]]]]]].
      apply (step_from K1 j1 u e2 _ Nm1 Hj1).
      - rewrite Ee2 in D2 |- *. apply (decide_main_after m K1 j j1 u g2 (Ok v2) p2 D2).
      - apply (resolve_kept_after m K1 u e2 g2 (Ok v2) p2 v2 h2 h2 R2 H2 H2d eq_refl). }
    assert (Rf1 : forall j1, find_group K1 g2 = Some h2 -> find_group K1 u2 = Some hu2 -> attempt_of K1 u2 = Ar2 ->
                  (forall a, within K1 g2 a = within m g2 a) ->
                  (forall f w0, joins_well (answered K1 j1 g2 (Ok v2) p2) u2 hu2 f w0 <-> joins_well (answered m j g2 (Ok v2) p2) u2 hu2 f w0) ->
                  nth_error (tasks K1) j1 = Some u -> exists f w0, do_edit K1 j1 (Kept g2 (Ok v2) p2 v2) = ended K1 Ar2 (Some (Clash f w0)) (Refused taken_back)).
    { intros j1 H2d Hu2d Ad Wd Jd Hj1.
      destruct (kept_split K1 j1 g2 (Ok v2) p2 v2 h2 hu2 T1 H2d Ng2 Hu2d) as [(_ & f & w0 & E) | AW]; [| exfalso; apply NA2; intros f w0 H; apply Jd, AW, H].
      exists f, w0. fold u2 in E. rewrite Ad, (drop_answered_eq K1 j1 u g2 (Ok v2) p2 Ar2 _ Hj1 ltac:(rewrite Gu, Wd; exact W2R) ltac:(rewrite Wd; exact W2R)) in E.
      exact E. }
    assert (Rf2 : forall i2, find_group K2 g1 = Some h1 -> find_group K2 u1 = Some hu1 -> attempt_of K2 u1 = Ar1 ->
                  (forall a, within K2 g1 a = within m g1 a) ->
                  (forall f w0, joins_well (answered K2 i2 g1 (Ok v1) p1) u1 hu1 f w0 <-> joins_well (answered m i g1 (Ok v1) p1) u1 hu1 f w0) ->
                  nth_error (tasks K2) i2 = Some t -> exists f w0, do_edit K2 i2 (Kept g1 (Ok v1) p1 v1) = ended K2 Ar1 (Some (Clash f w0)) (Refused taken_back)).
    { intros i2 H1d Hu1d Ad Wd Jd Hi2.
      destruct (kept_split K2 i2 g1 (Ok v1) p1 v1 h1 hu1 T2 H1d Ng1 Hu1d) as [(_ & f & w0 & E) | AW]; [| exfalso; apply NA1; intros f w0 H; apply Jd, AW, H].
      exists f, w0. fold u1 in E. rewrite Ad, (drop_answered_eq K2 i2 t g1 (Ok v1) p1 Ar1 _ Hi2 ltac:(rewrite Gt, Wd; exact W1R) ltac:(rewrite Wd; exact W1R)) in E.
      exact E. }
    destruct (within m g2 Ar1) eqn:O2R, (within m g1 Ar2) eqn:O1R.
    + (* each attempt holds both rounds: they are one attempt *)
      assert (EA : Ar1 = Ar2) by (apply (within_antisym m Ar1 Ar2 T FR1); [apply In21; reflexivity | apply In12; reflexivity]).
      exists K1, K2. split; [left; reflexivity | split; [left; reflexivity |]].
      rewrite EK1d, EK2d, <- EA. apply (drop_alike m m Ar1); [apply machines_alike_refl, Nm | split; [exact Wo | split; [exact Xo | exact A]] | split; discriminate].
    + (* the first attempt holds the second round: the first round, run after, fails again inside it *)
      destruct (AfterK2 eq_refl) as (i2 & Hi2 & S12 & H1d & Hu1d & Ad & Wd & Jd).
      destruct (Rf2 i2 H1d Hu1d Ad Wd Jd Hi2) as (f1' & w1' & E12).
      assert (N21 : Ar2 <> Ar1) by (intro E; rewrite E in O1R; rewrite W1R in O1R; discriminate).
      exists K1, (do_edit K2 i2 (Kept g1 (Ok v1) p1 v1)). split; [left; reflexivity | split; [right; exact S12 |]].
      rewrite E12, EK1d. rewrite EK2d. apply alike_sym'.
      apply (drop_absorbs_drop m Ar1 Ar2 (Some (Clash f1' w1')) (Some (Clash f1 w1)) (Some (Clash f2 w2)) (Refused taken_back) (Refused taken_back)
               W WK2 I FR1 FR2 NAr1 (In12 eq_refl) N21).
      apply (NoBlock Ar2 Ar1 FR2 NAr2 NAr1 N21 (In12 eq_refl)).
    + (* the second attempt holds the first round: likewise *)
      destruct (AfterK1 eq_refl) as (j1 & Hj1 & S21 & H2d & Hu2d & Ad & Wd & Jd).
      destruct (Rf1 j1 H2d Hu2d Ad Wd Jd Hj1) as (f2' & w2' & E21).
      assert (N12 : Ar1 <> Ar2) by (intro E; rewrite E in O2R; rewrite W2R in O2R; discriminate).
      exists (do_edit K1 j1 (Kept g2 (Ok v2) p2 v2)), K2. split; [right; exact S21 | split; [left; reflexivity |]].
      rewrite E21, EK2d. rewrite EK1d.
      apply (drop_absorbs_drop m Ar2 Ar1 (Some (Clash f2' w2')) (Some (Clash f2 w2)) (Some (Clash f1 w1)) (Refused taken_back) (Refused taken_back)
               W WK1 I FR2 FR1 NAr2 (In21 eq_refl) N12).
      apply (NoBlock Ar1 Ar2 FR1 NAr1 NAr2 N12 (In21 eq_refl)).
    + (* apart: each failure after the other *)
      destruct (AfterK2 eq_refl) as (i2 & Hi2 & S12 & H1d & Hu1d & Ad & Wd & Jd).
      destruct (Rf2 i2 H1d Hu1d Ad Wd Jd Hi2) as (f1' & w1' & E12).
      destruct (AfterK1 eq_refl) as (j1 & Hj1 & S21 & H2d' & Hu2d' & Ad' & Wd' & Jd').
      destruct (Rf1 j1 H2d' Hu2d' Ad' Wd' Jd' Hj1) as (f2' & w2' & E21).
      assert (O12R : within m Ar1 Ar2 = false).
      { destruct (within m Ar1 Ar2) eqn:E; [| reflexivity]. rewrite (within_trans m g1 Ar1 Ar2 T F1 W1R E) in O1R. discriminate. }
      assert (O21R : within m Ar2 Ar1 = false).
      { destruct (within m Ar2 Ar1) eqn:E; [| reflexivity]. rewrite (within_trans m g2 Ar2 Ar1 T F2 W2R E) in O2R. discriminate. }
      apply (meet_from K1 K2 _ _ S21 S12).
      rewrite E21, E12. eapply alike_trans'.
      { apply (drop_alike K1 K1 Ar2 (Some (Clash f2' w2')) (Some (Clash f2 w2))); [apply machines_alike_refl, Nm1 | split; [exact Wo1 | split; [exact Xo1 | exact A1]] |].
        split; discriminate. }
      eapply alike_trans'; [| apply (drop_alike K2 K2 Ar1 (Some (Clash f1 w1)) (Some (Clash f1' w1'))); [apply machines_alike_refl, Nm2 | split; [exact Wo2 | split; [exact Xo2 | exact A2]] |]].
      2: split; discriminate.
      unfold drop. rewrite EK1d, EK2d.
      apply (drop_drop_alike m Ar1 Ar2 (Some (Clash f1 w1)) (Some (Clash f2 w2)) (Refused taken_back) (Refused taken_back) W WK1 WK2 I FR1 FR2 NAr1 NAr2 O12R O21R).
  - (* the first round joins where it stands *)
    pose proof (wf_keepable m W) as Kp.
    destruct (kept_fields m i g1 (Ok v1) p1 v1 h1 hu1 q1 key1 x1 s1 Kp H1 Kh1 Ng1 Hu1 AW1) as (K1t & _ & _ & _ & _ & L1 & FL1 & K1f). fold u1 K1 in K1t, K1f.
    destruct (kept_outside m i g1 (Ok v1) p1 v1 h1 hu1 q1 key1 x1 s1 Kp H1 Kh1 Ng1 Hu1 AW1 T1) as (Sm1 & Ch1 & Kd1). fold K1 in Sm1, Ch1, Kd1.
    destruct (kept_layers m i g1 (Ok v1) p1 v1 h1 hu1 q1 key1 x1 s1 Kp H1 Kh1 Ng1 Hu1 AW1) as (Lk1 & _ & _). fold u1 K1 in Lk1.
    destruct (kept_round m i g1 (Ok v1) p1 v1 h1 hu1 q1 key1 x1 s1 g2 h2 Kp H1 Kh1 Ng1 Hu1 AW1 T1 H2 Ng2 O21 O12) as (H2k & Ak & Wk & OnU2).
    fold u2 K1 in H2k, Ak, Wk.
    assert (Ru : rehome_task g1 u1 u = u) by (apply rehome_task_same; rewrite Gu; intro E; rewrite E, within_refl in O21; discriminate).
    assert (Hj1 : In u (tasks K1)).
    { rewrite K1t. apply in_or_app. right. rewrite <- Ru. apply in_map, (in_without (tasks m) i j); [exact Nij | exact Hj]. }
    apply In_nth_error in Hj1 as [j1 Hj1].
    assert (S21 : does K1 (do_edit K1 j1 (Kept g2 (Ok v2) p2 v2))).
    { apply (step_from K1 j1 u e2 _ Nm1 Hj1).
      - rewrite Ee2 in D2 |- *. apply (decide_main_after m K1 j j1 u g2 (Ok v2) p2 D2).
      - apply (resolve_kept_after m K1 u e2 g2 (Ok v2) p2 v2 h2 h2 R2 H2 H2k eq_refl). }
    assert (Ou2 : within m u2 g1 = false) by (destruct (OnU2 u2 (chain_head m u2)) as [_ E]; exact E).
    assert (Nu2g1 : u2 <> g1) by (intro E; rewrite E, within_refl in Ou2; discriminate).
    destruct (find_group K1 u2) as [hu2' |] eqn:Hu2k.
    2: { exfalso. rewrite K1f, (same_path_ne u2 g1 Nu2g1) in Hu2k. destruct (same_path u2 u1); [discriminate |]. rewrite Hu2 in Hu2k. discriminate. }
    (* after the first is kept the second is refused again: the first only raised what it reads *)
    destruct (kept_split K1 j1 g2 (Ok v2) p2 v2 h2 hu2' T1 H2k Ng2 Hu2k) as [(_ & f2' & w2' & EK21) | AW21].
    2: { exfalso. apply NA2. intros f w H. pose proof (AW21 f w H) as J. rewrite joins_well_answered in J |- *.
         assert (Up2 : upto_round K1 (chain K1 u2) = upto_round m (chain m u2)).
         { rewrite (Ch1 u2 Fu2 Ou2). apply upto_round_kinds_in. intros z Hz. destruct (OnU2 z Hz) as [Fz Oz]. apply Kd1; assumption. }
         apply (joins_well_down m K1 u2 hu2 hu2' f w C C1 Up2); [| | exact J].
         - intros y Hy. destruct (OnU2 y (upto_round_within m _ y Hy)) as [_ Oy]. apply Lk1. intro E; rewrite E, within_refl in Oy; discriminate.
         - pose proof (Lk1 u2 f Nu2g1) as U. unfold layer_of in U. rewrite Hu2, Hu2k in U. exact U. }
    fold u2 in EK21. rewrite Ak, (drop_answered_eq K1 j1 u g2 (Ok v2) p2 Ar2 _ Hj1 ltac:(rewrite Gu, Wk; exact W2R) ltac:(rewrite Wk; exact W2R)) in EK21.
    assert (R21' : reached (do_edit K1 j1 (Kept g2 (Ok v2) p2 v2))) by (apply (reached_edit K1 j1 u e2); [exact Rm1 | exact Nm1 | exact Hj1 | rewrite Ee2 in D2 |- *; apply (decide_main_after m K1 j j1 u g2 (Ok v2) p2 D2) | apply (resolve_kept_after m K1 u e2 g2 (Ok v2) p2 v2 h2 h2 R2 H2 H2k eq_refl)]).
    destruct (ctx _ R21') as ((_ & N21 & _) & _). rewrite EK21 in N21.
    assert (NE1 : names_once (ended K1 Ar2 (Some (Clash f2 w2)) (Refused taken_back)))
      by (unfold names_once; rewrite (groups_drop_w K1 Ar2 (Some (Clash f2 w2)) (Some (Clash f2' w2')) (Refused taken_back) (Refused taken_back) A1); exact N21).
    assert (DA : alike (do_edit K1 j1 (Kept g2 (Ok v2) p2 v2)) (ended K1 Ar2 (Some (Clash f2 w2)) (Refused taken_back))).
    { rewrite EK21. apply (drop_alike K1 K1 Ar2 (Some (Clash f2' w2')) (Some (Clash f2 w2))); [apply machines_alike_refl, Nm1 | split; [exact Wo1 | split; [exact Xo1 | exact A1]] |].
      split; discriminate. }
    assert (N1R2 : g1 <> Ar2) by (apply (NR g1 h1 _ _ _ _ Ar2 H1 Kh1 KR2)).
    destruct (within m g1 Ar2) eqn:O1R.
    + (* the second attempt holds the first round: its failure takes the keep with it *)
      exists (do_edit K1 j1 (Kept g2 (Ok v2) p2 v2)), K2. split; [right; exact S21 | split; [left; reflexivity |]].
      eapply alike_trans'; [exact DA |]. rewrite EK2d.
      apply (ended_absorbs_kept m i t g1 p1 v1 h1 hu1 q1 key1 x1 s1 Ar2 (Some (Clash f2 w2)) (Refused taken_back) W W1 Sh H1 Kh1 Ng1 Hu1 Hi Gt AW1 FR2 NAr2 O1R N1R2);
        [exact NE1 | rewrite <- EK2d; exact Nm2].
    + (* apart: the keep after the failure, the failure after the keep *)
      destruct (AfterK2 eq_refl) as (i2 & Hi2 & S12 & H1d & Hu1d & Ad & Wd & Jd).
      assert (AW12 : forall f w, find (layer h1) f = Some w -> joins_well (answered K2 i2 g1 (Ok v1) p1) u1 hu1 f w) by (intros f w H; apply Jd, AW1, H).
      assert (R12' : reached (do_edit K2 i2 (Kept g1 (Ok v1) p1 v1))) by (apply (reached_edit K2 i2 t e1); [exact Rm2 | exact Nm2 | exact Hi2 | rewrite Ee1 in D1 |- *; apply (decide_main_after m K2 i i2 t g1 (Ok v1) p1 D1) | apply (resolve_kept_after m K2 t e1 g1 (Ok v1) p1 v1 h1 h1 R1 H1 H1d eq_refl)]).
      destruct (ctx _ R12') as ((_ & N12 & _) & _).
      assert (ORg1 : within m Ar2 g1 = false).
      { destruct (within m Ar2 g1) eqn:E; [| reflexivity]. rewrite (within_trans m g2 Ar2 g1 T F2 W2R E) in O21. discriminate. }
      apply (meet_from K1 K2 _ _ S21 S12).
      eapply alike_trans'; [exact DA |]. apply alike_sym'.
      rewrite EK2d in Hi2, AW12, N12 |- *.
      apply (ended_kept_alike m Ar2 (Some (Clash f2 w2)) (Refused taken_back) i t i2 g1 p1 v1 h1 hu1 q1 key1 x1 s1 W WK2 W1 I Sh H1 Kh1 Ng1 Hu1 Hi Gt Hi2 AW1 AW12
               N12 NE1 FR2 NAr2 O1R (back_not_apart m Ar2 (Some (Clash f2 w2)) (Refused taken_back) g1 W WK2 FR2 NAr2 F1 ORg1 O1R)).
Qed.

(* One round kept inside the other. *)
Lemma meet_kept_kept_inside m i t j u e1 e2 g1 r1 p1 v1 g2 r2 p2 v2 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Kept g1 r1 p1 v1 -> resolve m u e2 = Kept g2 r2 p2 v2 ->
  within m g1 g2 = true \/ within m g2 g1 = true ->
  meet (do_edit m i (Kept g1 r1 p1 v1)) (do_edit m j (Kept g2 r2 p2 v2)).
Proof.
  intros R Nij Hi Hj D1 D2 R1 R2 O.
  assert (Inner : forall i t j u e1 e2 g1 r1 p1 v1 g2 r2 p2 v2,
            i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
            decide m i t = Some e1 -> decide m j u = Some e2 ->
            resolve m t e1 = Kept g1 r1 p1 v1 -> resolve m u e2 = Kept g2 r2 p2 v2 -> within m g1 g2 = true ->
            meet (do_edit m i (Kept g1 r1 p1 v1)) (do_edit m j (Kept g2 r2 p2 v2))).
  { clear i t j u e1 e2 g1 r1 p1 v1 g2 r2 p2 v2 Nij Hi Hj D1 D2 R1 R2 O.
    intros i t j u e1 e2 g1 r1 p1 v1 g2 r2 p2 v2 Nij Hi Hj D1 D2 R1 R2 W12.
    destruct (kept_facts m i t e1 g1 r1 p1 v1 R Hi D1 R1) as (h1 & _ & _ & _ & _ & Ee1 & _ & _ & H1 & _).
    destruct (kept_facts m j u e2 g2 r2 p2 v2 R Hj D2 R2) as (h2 & _ & _ & _ & _ & Ee2 & _ & _ & _ & _).
    (* two rounds, since a group has one body *)
    assert (N12 : g1 <> g2).
    { intro E. subst g2. pose proof (reached_bodies improve final whole cells_of shape_of rule declare m R) as (_ & _ & _ & B1).
      rewrite Ee1 in D1. rewrite Ee2 in D2.
      destruct (decide_main improve final cells_of shape_of rule declare m i t g1 r1 p1 D1) as [rt St].
      destruct (decide_main improve final cells_of shape_of rule declare m j u g1 r2 p2 D2) as [ru Su].
      exact (B1 i j t u g1 rt ru Nij Hi Hj St Su). }
    destruct (list_eq_dec Nat.eq_dec (up h1) g2) as [U | U].
    - apply (meet_kept_kept_under m i t j u e1 e2 g1 r1 p1 v1 g2 r2 p2 v2 h1); assumption.
    - apply (meet_kept_kept_below m i t j u e1 e2 g1 r1 p1 v1 g2 r2 p2 v2 h1); assumption. }
  destruct O as [O | O]; [apply (Inner i t j u e1 e2); assumption |].
  apply meet_sym. apply (Inner j u i t e2 e1); auto.
Qed.

Lemma meet_kept_kept m i t j u e1 e2 g1 r1 p1 v1 g2 r2 p2 v2 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Kept g1 r1 p1 v1 -> resolve m u e2 = Kept g2 r2 p2 v2 ->
  meet (do_edit m i (Kept g1 r1 p1 v1)) (do_edit m j (Kept g2 r2 p2 v2)).
Proof.
  intros R Nij Hi Hj D1 D2 R1 R2.
  destruct (within m g1 g2) eqn:O12; [apply (meet_kept_kept_inside m i t j u e1 e2); auto |].
  destruct (within m g2 g1) eqn:O21; [apply (meet_kept_kept_inside m i t j u e1 e2); auto |].
  destruct (kept_facts m i t e1 g1 r1 p1 v1 R Hi D1 R1) as (h1 & q1 & key1 & x1 & s1 & Ee1 & Gt & Er1 & H1 & Kh1 & _).
  destruct (kept_facts m j u e2 g2 r2 p2 v2 R Hj D2 R2) as (h2 & q2 & key2 & x2 & s2 & Ee2 & Gu & Er2 & H2 & Kh2 & _).
  subst r1 r2.
  destruct (ctx m R) as (W & P & X). pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _ & _ & _ & C).
  pose proof X as (X1 & _).
  pose proof (reached_shaped m R) as (Rt & Sh & Bu).
  assert (Ht_in : In t (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Hu_in : In u (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Ng1 : g1 <> []) by (rewrite <- Gt; apply X1, Ht_in).
  assert (Ng2 : g2 <> []) by (rewrite <- Gu; apply X1, Hu_in).
  assert (F1 : found m g1) by (unfold found; rewrite H1; discriminate).
  assert (F2 : found m g2) by (unfold found; rewrite H2; discriminate).
  assert (Fu1 : found m (up h1)) by (replace (up h1) with (up_of m g1) by (unfold up_of; rewrite H1; reflexivity); apply found_up; assumption).
  assert (Fu2 : found m (up h2)) by (replace (up h2) with (up_of m g2) by (unfold up_of; rewrite H2; reflexivity); apply found_up; assumption).
  destruct (find_group m (up h1)) as [hu1 |] eqn:Hu1; [| contradiction].
  destruct (find_group m (up h2)) as [hu2 |] eqn:Hu2; [| contradiction].
  destruct (kept_split m j g2 (Ok v2) p2 v2 h2 hu2 T H2 Ng2 Hu2) as [(NA2 & _) | AW2].
  { apply (meet_kept_refused m i t j u e1 e2 g1 p1 v1 g2 p2 v2 h1 q1 key1 x1 s1 h2 q2 key2 x2 s2 hu1 hu2); assumption. }
  destruct (kept_split m i g1 (Ok v1) p1 v1 h1 hu1 T H1 Ng1 Hu1) as [(NA1 & _) | AW1].
  { apply meet_sym. apply (meet_kept_refused m j u i t e2 e1 g2 p2 v2 g1 p1 v1 h2 q2 key2 x2 s2 h1 q1 key1 x1 s1 hu2 hu1); auto. }
  (* both join where they stand *)
  set (u1 := up h1) in *. set (u2 := up h2) in *.
  set (K1 := do_edit m i (Kept g1 (Ok v1) p1 v1)). set (K2 := do_edit m j (Kept g2 (Ok v2) p2 v2)).
  assert (Rm1 : reached K1) by (apply (reached_edit m i t e1); assumption).
  assert (Rm2 : reached K2) by (apply (reached_edit m j u e2); assumption).
  destruct (ctx K1 Rm1) as (W1 & _). destruct (ctx K2 Rm2) as (W2 & _).
  pose proof W1 as (T1 & Nm1 & _ & _ & _ & _ & Wo1 & _ & _ & _ & Xo1 & _ & A1 & _ & _ & _ & C1).
  pose proof W2 as (T2 & Nm2 & _ & _ & _ & _ & Wo2 & _ & _ & _ & Xo2 & _ & A2 & _ & _ & _ & C2).
  pose proof (wf_keepable m W) as Kp.
  destruct (kept_fields m i g1 (Ok v1) p1 v1 h1 hu1 q1 key1 x1 s1 Kp H1 Kh1 Ng1 Hu1 AW1) as (K1t & _ & _ & _ & _ & L1 & FL1 & K1f). fold u1 K1 in K1t, K1f.
  destruct (kept_fields m j g2 (Ok v2) p2 v2 h2 hu2 q2 key2 x2 s2 Kp H2 Kh2 Ng2 Hu2 AW2) as (K2t & _ & _ & _ & _ & L2 & FL2 & K2f). fold u2 K2 in K2t, K2f.
  destruct (kept_round m i g1 (Ok v1) p1 v1 h1 hu1 q1 key1 x1 s1 g2 h2 Kp H1 Kh1 Ng1 Hu1 AW1 T1 H2 Ng2 O21 O12) as (H2k & A2k & W2k & OnU2).
  destruct (kept_round m j g2 (Ok v2) p2 v2 h2 hu2 q2 key2 x2 s2 g1 h1 Kp H2 Kh2 Ng2 Hu2 AW2 T2 H1 Ng1 O12 O21) as (H1k & A1k & W1k & OnU1).
  fold u1 u2 K1 K2 in H2k, A2k, W2k, H1k, A1k, W1k.
  assert (Ou2 : within m u2 g1 = false) by (destruct (OnU2 u2 (chain_head m u2)) as [_ E]; exact E).
  assert (Ou1 : within m u1 g2 = false) by (destruct (OnU1 u1 (chain_head m u1)) as [_ E]; exact E).
  assert (Nu2g1 : u2 <> g1) by (intro E; rewrite E, within_refl in Ou2; discriminate).
  assert (Nu1g2 : u1 <> g2) by (intro E; rewrite E, within_refl in Ou1; discriminate).
  assert (Ru : rehome_task g1 u1 u = u) by (apply rehome_task_same; rewrite Gu; intro E; rewrite E, within_refl in O21; discriminate).
  assert (Rt0 : rehome_task g2 u2 t = t) by (apply rehome_task_same; rewrite Gt; intro E; rewrite E, within_refl in O12; discriminate).
  assert (Hj1 : In u (tasks K1)).
  { rewrite K1t. apply in_or_app. right. rewrite <- Ru. apply in_map, (in_without (tasks m) i j); [exact Nij | exact Hj]. }
  apply In_nth_error in Hj1 as [j1 Hj1].
  assert (Hi2 : In t (tasks K2)).
  { rewrite K2t. apply in_or_app. right. rewrite <- Rt0. apply in_map, (in_without (tasks m) j i); [congruence | exact Hi]. }
  apply In_nth_error in Hi2 as [i2 Hi2].
  assert (D21 : decide K1 j1 u = Some e2) by (rewrite Ee2 in D2 |- *; apply (decide_main_after m K1 j j1 u g2 (Ok v2) p2 D2)).
  assert (R21 : resolve K1 u e2 = Kept g2 (Ok v2) p2 v2) by (apply (resolve_kept_after m K1 u e2 g2 (Ok v2) p2 v2 h2 h2 R2 H2 H2k eq_refl)).
  assert (D12 : decide K2 i2 t = Some e1) by (rewrite Ee1 in D1 |- *; apply (decide_main_after m K2 i i2 t g1 (Ok v1) p1 D1)).
  assert (R12 : resolve K2 t e1 = Kept g1 (Ok v1) p1 v1) by (apply (resolve_kept_after m K2 t e1 g1 (Ok v1) p1 v1 h1 h1 R1 H1 H1k eq_refl)).
  pose proof (step_from K1 j1 u e2 _ Nm1 Hj1 D21 R21) as S21. pose proof (step_from K2 i2 t e1 _ Nm2 Hi2 D12 R12) as S12.
  assert (RA : reached (do_edit K1 j1 (Kept g2 (Ok v2) p2 v2))) by (apply (reached_edit K1 j1 u e2); assumption).
  assert (RB : reached (do_edit K2 i2 (Kept g1 (Ok v1) p1 v1))) by (apply (reached_edit K2 i2 t e1); assumption).
  destruct (ctx _ RA) as (WA & _). destruct (ctx _ RB) as (WB & _).
  destruct (find_group K1 u2) as [hu2' |] eqn:Hu2'.
  2: { exfalso. rewrite K1f, (same_path_ne u2 g1 Nu2g1) in Hu2'. destruct (same_path u2 u1); [discriminate |]. rewrite Hu2 in Hu2'. discriminate. }
  destruct (find_group K2 u1) as [hu1' |] eqn:Hu1'.
  2: { exfalso. rewrite K2f, (same_path_ne u1 g2 Nu1g2) in Hu1'. destruct (same_path u1 u2); [discriminate |]. rewrite Hu1 in Hu1'. discriminate. }
  destruct (kept_split K1 j1 g2 (Ok v2) p2 v2 h2 hu2' T1 H2k Ng2 Hu2') as [(NA21 & f2 & w2 & EK21) | AW21];
    destruct (kept_split K2 i2 g1 (Ok v1) p1 v1 h1 hu1' T2 H1k Ng1 Hu1') as [(NA12 & f1 & w1 & EK12) | AW12].
  - (* each refused after the other: they are kept into one group, and both fail the attempt around it *)
    assert (Sm1 : forall y, found m y -> within m y g1 = false -> y <> u1 -> find_group K1 y = find_group m y).
    { destruct (kept_outside m i g1 (Ok v1) p1 v1 h1 hu1 q1 key1 x1 s1 Kp H1 Kh1 Ng1 Hu1 AW1 T1) as (Sm & _). exact Sm. }
    assert (Sm2 : forall y, found m y -> within m y g2 = false -> y <> u2 -> find_group K2 y = find_group m y).
    { destruct (kept_outside m j g2 (Ok v2) p2 v2 h2 hu2 q2 key2 x2 s2 Kp H2 Kh2 Ng2 Hu2 AW2 T2) as (Sm & _). exact Sm. }
    assert (Same : forall K j0 j' g h hu hu' u0 v p g' (Sm : forall y, found m y -> within m y g' = false -> y <> u0 -> find_group K y = find_group m y)
                     (OnU : forall y, In y (chain m (up h)) -> found m y /\ within m y g' = false),
              ~ In u0 (upto_round m (chain m (up h))) -> find_group m (up h) = Some hu -> find_group K (up h) = Some hu' ->
              upto_round K (chain K (up h)) = upto_round m (chain m (up h)) ->
              forall f w0, joins_well (answered K j0 g (Ok v) p) (up h) hu' f w0 <-> joins_well (answered m j' g (Ok v) p) (up h) hu f w0).
    { intros K j0 j' g h hu hu' u0 v p g' Sm OnU Nin Hu Hu' Up f w0. rewrite !joins_well_answered.
      assert (Ly : forall y, In y (upto_round m (chain m (up h))) -> find_group K y = find_group m y).
      { intros y Hy. destruct (OnU y (upto_round_within m _ y Hy)) as [Fy Oy]. apply Sm; [exact Fy | exact Oy |]. intro E; subst y; contradiction. }
      apply joins_well_eq.
      - rewrite Up. apply held_in_layers. intros y Hy. unfold layer_of. rewrite (Ly y Hy). reflexivity.
      - pose proof (Ly (up h) (upto_round_head m (up h))) as E. rewrite Hu, Hu' in E. injection E as ->. reflexivity. }
    assert (Up1 : upto_round K1 (chain K1 u2) = upto_round m (chain m u2)).
    { destruct (kept_outside m i g1 (Ok v1) p1 v1 h1 hu1 q1 key1 x1 s1 Kp H1 Kh1 Ng1 Hu1 AW1 T1) as (_ & Ch & Kd). fold K1 in Ch, Kd.
      rewrite (Ch u2 Fu2 Ou2). apply upto_round_kinds_in. intros z Hz. destruct (OnU2 z Hz) as [Fz Oz]. apply Kd; assumption. }
    assert (Up2 : upto_round K2 (chain K2 u1) = upto_round m (chain m u1)).
    { destruct (kept_outside m j g2 (Ok v2) p2 v2 h2 hu2 q2 key2 x2 s2 Kp H2 Kh2 Ng2 Hu2 AW2 T2) as (_ & Ch & Kd). fold K2 in Ch, Kd.
      rewrite (Ch u1 Fu1 Ou1). apply upto_round_kinds_in. intros z Hz. destruct (OnU1 z Hz) as [Fz Oz]. apply Kd; assumption. }
    assert (In1 : In u1 (upto_round m (chain m u2))).
    { destruct (in_dec (list_eq_dec Nat.eq_dec) u1 (upto_round m (chain m u2))) as [Hin | Nin]; [exact Hin | exfalso].
      apply NA21. intros f w0 H. apply (proj2 (Same K1 j1 j g2 h2 hu2 hu2' u1 v2 p2 g1 Sm1 OnU2 Nin Hu2 Hu2' Up1 f w0)), AW2, H. }
    assert (In2 : In u2 (upto_round m (chain m u1))).
    { destruct (in_dec (list_eq_dec Nat.eq_dec) u2 (upto_round m (chain m u1))) as [Hin | Nin]; [exact Hin | exfalso].
      apply NA12. intros f w0 H. apply (proj2 (Same K2 i2 i g1 h1 hu1 hu1' u2 v1 p1 g2 Sm2 OnU1 Nin Hu1 Hu1' Up2 f w0)), AW1, H. }
    assert (Eu : u1 = u2).
    { apply (within_antisym m u1 u2 T Fu1); apply within_iff; [exact (upto_round_within m _ u2 In2) | exact (upto_round_within m _ u1 In1)]. }
    destruct (attempt_of_props m u2 T P Fu2) as (WR & FR & KR & NR0 & LR). set (Ar := attempt_of m u2) in *.
    assert (Nu2 : u2 <> []).
    { pose proof H2 as H2'. apply find_group_some in H2' as [In2' Gh2]. intro E.
      destruct (sees_under m P h2 In2' ltac:(rewrite Gh2; exact Ng2) E) as [q' Kq]. rewrite Kh2 in Kq. discriminate. }
    assert (NAr : Ar <> []) by (apply NR0, Nu2).
    assert (W1R : within m g1 Ar = true).
    { apply (within_trans m g1 u2 Ar T F1); [| exact WR]. rewrite (within_step m g1 u2 T F1 Ng1). unfold up_of. rewrite H1. fold u1. rewrite Eu, within_refl, orb_true_r. reflexivity. }
    assert (W2R : within m g2 Ar = true).
    { apply (within_trans m g2 u2 Ar T F2); [| exact WR]. rewrite (within_step m g2 u2 T F2 Ng2). unfold up_of. rewrite H2. fold u2. rewrite within_refl, orb_true_r. reflexivity. }
    assert (N1R : g1 <> Ar) by (intro E; rewrite <- E in KR; unfold kind_of in KR; rewrite H1, Kh1 in KR; exact KR).
    assert (N2R : g2 <> Ar) by (intro E; rewrite <- E in KR; unfold kind_of in KR; rewrite H2, Kh2 in KR; exact KR).
    fold u2 in EK21. rewrite A2k, (drop_answered_eq K1 j1 u g2 (Ok v2) p2 Ar _ Hj1 ltac:(rewrite Gu, W2k; exact W2R) ltac:(rewrite W2k; exact W2R)) in EK21.
    fold u1 in EK12. rewrite A1k in EK12. fold u1 in EK12. rewrite Eu in EK12. fold Ar in EK12.
    rewrite (drop_answered_eq K2 i2 t g1 (Ok v1) p1 Ar _ Hi2 ltac:(rewrite Gt, W1k; exact W1R) ltac:(rewrite W1k; exact W1R)) in EK12.
    pose proof WA as (_ & NA & _). pose proof WB as (_ & NB & _). rewrite EK21 in NA. rewrite EK12 in NB. unfold drop in NA, NB.
    destruct (kept_fields m i g1 (Ok v1) p1 v1 h1 hu1 q1 key1 x1 s1 Kp H1 Kh1 Ng1 Hu1 AW1) as (_ & _ & _ & K1x & _). fold K1 in K1x.
    assert (Bk1 : back_of K1 Ar = back_of m Ar).
    { unfold back_of. rewrite K1x, find_filter_keep_in; [reflexivity |]. intros e _ Ee. apply same_path_true in Ee. rewrite Ee.
      rewrite (same_path_ne Ar g1 (fun E => N1R (eq_sym E))). reflexivity. }
    assert (Inc1 : forall x, found m x -> within m x Ar = false -> found K1 x /\ within K1 x Ar = false).
    { intros x0 Fx Ox. assert (Nx : x0 <> g1) by (intro E; rewrite E, W1R in Ox; discriminate). split.
      - unfold found. rewrite K1f, (same_path_ne x0 g1 Nx). destruct (same_path x0 u1); [discriminate |].
        destruct (find_group m x0) eqn:E; [discriminate | contradiction].
      - pose proof (kept_within m i g1 (Ok v1) p1 v1 h1 hu1 q1 key1 x1 s1 Ar x0 Kp H1 Kh1 Ng1 Hu1 AW1 T1 FR (fun E => N1R (eq_sym E)) Fx Nx) as E.
        fold K1 in E. rewrite E. exact Ox. }
    assert (NmA : names_once (ended m Ar (Some (Clash f2 w2)) (Refused taken_back))) by (apply (names_ended_from m K1 Ar _ _ _ _ A A1 Nm Bk1 Inc1 NA)).
    assert (NmB : names_once (ended m Ar (Some (Clash f1 w1)) (Refused taken_back)))
      by (unfold names_once; rewrite (groups_drop_w m Ar (Some (Clash f1 w1)) (Some (Clash f2 w2)) (Refused taken_back) (Refused taken_back) A); exact NmA).
    assert (XA : alike (ended K1 Ar (Some (Clash f2 w2)) (Refused taken_back)) (ended m Ar (Some (Clash f2 w2)) (Refused taken_back)))
      by (apply (ended_absorbs_kept m i t g1 p1 v1 h1 hu1 q1 key1 x1 s1 Ar (Some (Clash f2 w2)) (Refused taken_back) W W1 Sh H1 Kh1 Ng1 Hu1 Hi Gt AW1 FR NAr W1R N1R NA NmA)).
    assert (XB : alike (ended K2 Ar (Some (Clash f1 w1)) (Refused taken_back)) (ended m Ar (Some (Clash f1 w1)) (Refused taken_back)))
      by (apply (ended_absorbs_kept m j u g2 p2 v2 h2 hu2 q2 key2 x2 s2 Ar (Some (Clash f1 w1)) (Refused taken_back) W W2 Sh H2 Kh2 Ng2 Hu2 Hj Gu AW2 FR NAr W2R N2R NB NmB)).
    exists (do_edit K1 j1 (Kept g2 (Ok v2) p2 v2)), (do_edit K2 i2 (Kept g1 (Ok v1) p1 v1)).
    split; [right; exact S21 | split; [right; exact S12 |]].
    rewrite EK21, EK12. unfold drop. eapply alike_trans'; [exact XA |]. eapply alike_trans'; [| apply alike_sym'; exact XB].
    pose proof W as (_ & _ & _ & _ & _ & _ & Wo & _ & _ & _ & Xo & _ & _ & _).
    apply (drop_alike m m Ar); [apply machines_alike_refl, Nm | split; [exact Wo | split; [exact Xo | exact A]] | split; discriminate].
  - (* the first refused after the second, the second not after the first: the machine past both is consistent *)
    exfalso. apply NA21.
    apply (kept_joins_after m i j g1 p1 v1 h1 q1 key1 x1 s1 hu1 g2 p2 v2 h2 q2 key2 x2 s2 hu2 j1 i2 hu1' hu2' R Rm1 Rm2 RB H1 Kh1 Ng1 Hu1 H2 Kh2 Ng2 Hu2
             O12 O21 AW1 AW2 Hu2' Hu1' AW12).
  - exfalso. apply NA12.
    apply (kept_joins_after m j i g2 p2 v2 h2 q2 key2 x2 s2 hu2 g1 p1 v1 h1 q1 key1 x1 s1 hu1 i2 j1 hu2' hu1' R Rm2 Rm1 RA H2 Kh2 Ng2 Hu2 H1 Kh1 Ng1 Hu1
             O21 O12 AW2 AW1 Hu1' Hu2' AW21).
  - (* both join after the other *)
    pose proof WA as (_ & NA & _). pose proof WB as (_ & NB & _).
    apply (meet_from K1 K2 _ _ S21 S12). apply alike_sym'.
    apply (kept_kept_alike m i t j u g1 p1 v1 h1 hu1 q1 key1 x1 s1 g2 p2 v2 h2 hu2 q2 key2 x2 s2 j1 i2 W W1 W2 Nij Hi Hj Gt Gu
             H1 Kh1 Ng1 Hu1 H2 Kh2 Ng2 Hu2 O12 O21 Hj1 Hi2 AW1 AW2); [| | exact NB | exact NA].
    + intros hb f w E H. change (find_group K2 u1 = Some hb) in E. rewrite Hu1' in E. injection E as <-. apply AW12, H.
    + intros hb f w E H. change (find_group K1 u2 = Some hb) in E. rewrite Hu2' in E. injection E as <-. apply AW21, H.
Qed.

Local Abbreviation reached_next := (DiamondGroups.reached_next improve final whole cells_of shape_of rule declare).
Local Abbreviation joins_spec := (DiamondGroups.joins_spec improve).

(* Where a round's layer joins whole, its join goes through. *)
Lemma kept_join_inl y j g r p h hu :
  find_group y g = Some h -> find_group y (up h) = Some hu -> g <> [] -> tree y ->
  (forall f w, find (layer h) f = Some w -> joins_well (answered y j g r p) (up h) hu f w) ->
  exists y1, join_into improve shape_of (answered y j g r p) (up_of y g) (layer_of y g) = inl y1.
Proof.
  intros Hg Hu Ng T AW.
  assert (Eu : up_of y g = up h) by (unfold up_of; rewrite Hg; reflexivity).
  assert (Lg : layer_of y g = layer h) by (unfold layer_of; rewrite Hg; reflexivity).
  rewrite Eu, Lg.
  assert (Fg : found y g) by (unfold found; rewrite Hg; discriminate).
  assert (Nug : up h <> g).
  { intro E. pose proof (up_not_within y g T Fg Ng) as Nw. rewrite Eu, E, within_refl in Nw. discriminate. }
  assert (HuA : find_group (answered y j g r p) (up h) = Some hu).
  { rewrite find_group_answered, Hu. cbn. unfold at_name. apply find_group_some in Hu as [_ Gu]. rewrite Gu.
    rewrite (same_path_ne _ _ Nug). reflexivity. }
  destruct (view_layer_spec improve final whole cells_of shape_of rule declare (layer h)) as [Nv Mv]. unfold keys in Nv.
  assert (Nx : NoDup (map fst (rev (view_layer (layer h))))) by (rewrite map_rev; apply NoDup_rev; assumption).
  destruct (joins_spec (answered y j g r p) (up h) hu (rev (view_layer (layer h))) HuA Nx) as (y1 & L & J & _).
  { intros f w Hin. rewrite <- in_rev in Hin. apply Mv in Hin. apply AW, Hin. }
  exists y1. exact J.
Qed.

(* A fact frozen in a group beside a round kept, inside it or apart. *)
Lemma freeze_kept_alike m j u c pp v hc hu q key x s j2 g cf hg w :
  let K := do_edit m j (Kept c (Ok v) pp v) in let mF := freeze improve whole m g cf in
  wf improve m -> wf improve K -> wf improve mF ->
  find_group m c = Some hc -> kind hc = Round q key x s -> c <> [] -> find_group m (up hc) = Some hu ->
  (forall f w, find (layer hc) f = Some w -> joins_well (answered m j c (Ok v) pp) (up hc) hu f w) ->
  (forall f w, find (layer hc) f = Some w -> joins_well (answered mF j2 c (Ok v) pp) (up hc) hu f w) ->
  nth_error (tasks m) j = Some u -> group_of u = c -> nth_error (tasks mF) j2 = Some u ->
  find_group m g = Some hg -> held_whole m g cf = Some w -> held_whole K g cf = held_whole m g cf -> within m c g = false ->
  names_once (freeze improve whole K g cf) -> names_once (do_edit mF j2 (Kept c (Ok v) pp v)) ->
  alike (freeze improve whole K g cf) (do_edit mF j2 (Kept c (Ok v) pp v)).
Proof.
  intros K mF W WK WF Hc Kh Nc Hu AW AWF Hj Gu Hj2 Hg Hv Hd Ocg NA NB.
  pose proof W as (T & Nm & _ & _ & _ & Wp & _). pose proof WK as (TK & _). clear WK.
  pose proof (wf_keepable m W) as Kp. pose proof (wf_keepable mF WF) as KpF.
  assert (Fc : found m c) by (unfold found; rewrite Hc; discriminate).
  assert (Fg : found m g) by (unfold found; rewrite Hg; discriminate).
  set (u0 := up hc) in *.
  assert (Eu : up_of m c = u0) by (unfold up_of; rewrite Hc; reflexivity).
  assert (Fu : found m u0) by (unfold found; rewrite Hu; discriminate).
  assert (Ngc : g <> c) by (intro E; rewrite E, within_refl in Ocg; discriminate).
  assert (Ou0 : within m u0 g = false) by (rewrite <- Eu; apply (up_outside m c g T Fc Nc Ocg)).
  assert (Nug : u0 <> g) by (intro E; rewrite E, within_refl in Ou0; discriminate).
  assert (Nuc : u0 <> c) by (intro E; pose proof (up_not_within m c T Fc Nc) as Nw; rewrite Eu, E, within_refl in Nw; discriminate).
  destruct (freeze_fields improve whole m g cf hg w Hg Hv) as (Ft & Fgr & _ & Fw & Fi & Fas & Fv). fold mF in Ft, Fgr, Fw, Fi, Fas, Fv.
  assert (HcF : find_group mF c = Some hc) by (rewrite Fgr, (same_path_ne g c Ngc); exact Hc).
  assert (HuF : find_group mF u0 = Some hu) by (rewrite Fgr, (same_path_ne g u0 (fun E => Nug (eq_sym E))); exact Hu).
  pose proof (kept_fields m j c (Ok v) pp v hc hu q key x s Kp Hc Kh Nc Hu AW) as KA. fold K u0 in KA.
  pose proof (kept_fields mF j2 c (Ok v) pp v hc hu q key x s KpF HcF Kh Nc HuF AWF) as KB. fold u0 in KB.
  destruct KA as (At & Aw & Ai & Ax & Av & L & EL & Ag).
  destruct KB as (Bt & Bw & Bi & Bx & Bv & L' & EL' & Bg).
  fold u0 in At, Aw, Ai, Ag, Bt, Bw, Bi, Bg.
  assert (HgK : find_group K g = Some (reup c u0 hg)) by (rewrite Ag, (same_path_ne g c Ngc), (same_path_ne g u0 (fun E => Nug (eq_sym E))), Hg; reflexivity).
  assert (HvK : held_whole K g cf = Some w) by (rewrite Hd; exact Hv).
  destruct (freeze_fields improve whole K g cf (reup c u0 hg) w HgK HvK) as (Rt & Rg & _ & Rw & Ri & Rx & Rv).
  assert (WK : forall y, found m y -> y <> c -> within K y g = within m y g)
    by (intros y Fy Ny; apply (kept_within m j c (Ok v) pp v hc hu q key x s g y Kp Hc Kh Nc Hu AW TK Fg Ngc Fy Ny)).
  assert (Uo : within K u0 g = false) by (rewrite (WK u0 Fu Nuc); exact Ou0).
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite Rt, At, Bt, Fw, Ft, map_app.
    rewrite (map_id_in _ (woken (awaiting m) c (Ok v) None)).
    2: { intros t Ht. apply answered_off. rewrite (woken_group m c (Ok v) None t Wp Ht Fc), Eu. exact Uo. }
    apply Permutation_app_head.
    assert (Hj2' : nth_error (map (Machine.answered m g cf w) (tasks m)) j2 = Some u) by (rewrite <- Ft; exact Hj2).
    eapply Permutation_trans; [| apply Permutation_map, Permutation_sym,
      (map_without_perm _ (tasks m) j j2 u Hj (answered_off m g cf w u ltac:(rewrite Gu; exact Ocg)) Hj2')].
    rewrite !map_map. apply Permutation_refl'. apply map_ext_in. intros t Ht.
    unfold rehome_task. rewrite answered_group. apply answered_moved. unfold into.
    destruct (same_path (group_of t) c) eqn:E.
    + apply same_path_true in E. rewrite Uo, E. symmetry. exact Ocg.
    + apply WK; [apply (tasks_in m t W (in_without_in _ _ _ Ht)) | intro E'; rewrite E', same_path_refl in E; discriminate].
  - rewrite Rw, Aw, Bw, Fw. apply Permutation_refl.
  - rewrite Ri, Ai, Bi, Fi. apply Permutation_refl.
  - rewrite Rx, Ax, Bx, Fas. apply up_to_refl, aside_alike_refl.
  - rewrite Rv, Av, Bv, Fv. apply Permutation_refl.
  - intro y. rewrite Rg, Ag, Bg, Fgr.
    destruct (same_path g y) eqn:Egy.
    + apply same_path_true in Egy. rewrite <- Egy, (same_path_ne g c Ngc), (same_path_ne g u0 (fun E => Nug (eq_sym E))).
      cbn [option_map]. apply opt_alike_refl.
    + destruct (same_path y c); [exact Logic.I |]. destruct (same_path y u0); [| apply opt_alike_refl].
      unfold opt_alike, group_alike, layer_alike. cbn. repeat split; try reflexivity; try tauto. intro f. rewrite EL, EL'. reflexivity.
Qed.

Lemma meet_kept_plan m j u e c r pp v g h p :
  reached m -> nth_error (tasks m) j = Some u -> decide m j u = Some e -> resolve m u e = Kept c r pp v ->
  find_group m g = Some h -> g <> [] -> settled m g = true -> plan_of m g h = Some p -> within m (group_of u) g = false ->
  meet (do_edit m j (Kept c r pp v)) (do_plan m g p).
Proof.
  intros R Hj D Re Hg Nh Sg Pl Ou.
  destruct (within m g (group_of u) && match p with pKeep _ => true | _ => false end) eqn:IK.
  { (* a group inside the round kept *)
    apply andb_true_iff in IK as [Ogu Pk]. destruct p as [| | | w | |]; try discriminate Pk.
    destruct (kept_facts m j u e c r pp v R Hj D Re) as (hc & q & key & x & s & _ & _ & Er & _). subst r.
    apply (meet_keep_kept_inside m j u e c v pp g h w); assumption. }
  destruct (kept_facts m j u e c r pp v R Hj D Re) as (hc & q & key & x & s & Ee & Gu & Er & Hc & Kh & _).
  subst r. rewrite Gu in Ou, IK.
  destruct (gctx m R) as (W & Ps & X & L & Tr & I & Rt & Sh). destruct (gctx_rounds m R) as (Sb & _ & Lw).
  pose proof (reached_owned_in_try improve final whole cells_of shape_of rule declare m R) as Ot.
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _).
  pose proof Hg as Hg'. apply find_group_some in Hg' as [Hin Gh].
  assert (Fg : found m g) by (unfold found; rewrite Hg; discriminate).
  set (P0 := do_plan m g p).
  assert (G2 : group_step m g = Some P0) by (rewrite group_step_plan, Sg, Hg, Pl; reflexivity).
  assert (E2 : does m P0) by (apply (does_group improve final whole cells_of shape_of rule declare m h P0 Hin); rewrite Gh; assumption).
  pose proof (reached_next m P0 R E2) as R2.
  set (K := do_edit m j (Kept c (Ok v) pp v)).
  assert (R1 : reached K) by (apply (reached_edit m j u e); assumption).
  assert (St : step_task m j u <> None) by (rewrite (step_decide improve final cells_of shape_of rule declare m j u Nm), D; cbn; discriminate).
  assert (Hu_in : In u (tasks m)) by (eapply nth_error_In; eassumption).
  pose proof (task_in_plan m g h p u W Hg Nh Pl Hu_in ltac:(rewrite Gu; exact Ou)) as Hu2. apply In_nth_error in Hu2 as [j2 Hj2].
  destruct (task_after_plan m g h p j u e j2 R R2 Hg Nh Pl Hj St ltac:(rewrite Gu; exact Ou) Hj2 D) as [D2 Rs2]. rewrite Re in Rs2.
  destruct (gctx P0 R2) as (W2 & _). pose proof W2 as (T2 & Nm2 & _ & _ & _ & _ & Wo2 & _ & _ & _ & Xo2 & _ & A2 & _).
  pose proof (step_from P0 j2 u e _ Nm2 Hj2 D2 Rs2) as E4.
  pose proof (reached_next _ _ R2 E4) as R4. destruct (gctx _ R4) as (W4 & _). pose proof W4 as (_ & N4 & _).
  destruct (gctx K R1) as (W1 & _ & _ & _ & Tr1 & _). pose proof W1 as (T1 & Nm1 & _).
  assert (Nc : c <> []) by (rewrite <- Gu; apply X, Hu_in).
  assert (Fc : found m c) by (unfold found; rewrite Hc; discriminate).
  set (u0 := up hc).
  assert (Fu0 : found m u0) by (replace u0 with (up_of m c) by (unfold up_of; rewrite Hc; reflexivity); apply found_up; assumption).
  destruct (find_group m u0) as [hu |] eqn:Hu; [| contradiction].
  assert (KeepOut : forall v0, p = pKeep v0 -> within m g c = false)
    by (intros v0 Ev; rewrite Ev in IK; change (within m g c && true = false) in IK; rewrite andb_true_r in IK; exact IK).
  assert (OcH : within m c (home m g) = false) by (rewrite <- Gu; apply (task_off_line m g j u W Sb Fg Hj St); rewrite Gu; exact Ou).
  destruct (planned_round m g h p c hc hu R R2 Hg Nh Pl Hc Nc Hu Ou (fun v0 Ev => or_intror (conj (KeepOut v0 Ev) OcH))) as (HcP & (hb & HbP & Jp) & AP & WP).
  fold P0 u0 in HcP, HbP, Jp, AP, WP.
  destruct (attempt_of_props m u0 T Ps Fu0) as (WR & FR & KR & NR0 & LR). set (Ar := attempt_of m u0) in *.
  assert (Nu0 : u0 <> []).
  { pose proof Hc as Hc'. apply find_group_some in Hc' as [Inc Gc]. intro E.
    destruct (sees_under m Ps hc Inc ltac:(rewrite Gc; exact Nc) E) as [q' Kq]. rewrite Kh in Kq. discriminate. }
  assert (NAr : Ar <> []) by (apply NR0, Nu0).
  assert (Wcu : within m c u0 = true) by (rewrite (within_step m c u0 T Fc Nc); unfold up_of; rewrite Hc; fold u0; rewrite within_refl, orb_true_r; reflexivity).
  assert (WcR : within m c Ar = true) by (apply (within_trans m c u0 Ar T Fc Wcu WR)).
  assert (EA : attempt_of m (group_of u) = Ar) by (rewrite Gu, (attempt_of_cons m c T Rt Fc Nc); unfold kind_of; rewrite Hc, Kh; unfold up_of; rewrite Hc; reflexivity).
  destruct (kept_split m j c (Ok v) pp v hc hu T Hc Nc Hu) as [(NA & f & w & EK) | AW].
  - (* refused: the attempt around the round fails, before the group's step and after it *)
    fold u0 K in EK. rewrite (drop_answered_eq m j u c (Ok v) pp Ar _ Hj ltac:(rewrite Gu; exact WcR) WcR) in EK.
    assert (EKd : K = ended m Ar (Some (Clash f w)) (Refused taken_back)) by (rewrite EK; reflexivity).
    destruct (kept_split P0 j2 c (Ok v) pp v hc hb T2 HcP Nc HbP) as [(_ & f' & w' & EK') | AWP].
    2: { exfalso. apply NA. intros f0 w0 H0. apply (Jp j j2 v pp f0 w0 H0), AWP, H0. }
    fold u0 in EK'. rewrite AP in EK'. fold Ar in EK'.
    rewrite (drop_answered_eq P0 j2 u c (Ok v) pp Ar _ Hj2 ltac:(rewrite Gu, WP; exact WcR) ltac:(rewrite WP; exact WcR)) in EK'.
    rewrite EK' in N4. unfold drop in N4.
    assert (N4' : names_once (ended P0 Ar (Some (Clash f w)) (Refused taken_back)))
      by (unfold names_once; rewrite (groups_drop_w P0 Ar (Some (Clash f w)) (Some (Clash f' w')) (Refused taken_back) (Refused taken_back) A2); exact N4).
    assert (DA : alike (ended P0 Ar (Some (Clash f w)) (Refused taken_back)) (do_edit P0 j2 (Kept c (Ok v) pp v))).
    { rewrite EK'. apply (drop_alike P0 P0 Ar); [apply machines_alike_refl, Nm2 | split; [exact Wo2 | split; [exact Xo2 | exact A2]] | split; discriminate]. }
    destruct (within m g Ar) eqn:Wg.
    + (* the attempt that fails holds the group: its failure alone *)
      assert (NgR : g <> Ar) by (intro E; rewrite <- E in WcR; rewrite WcR in Ou; discriminate).
      exists K, (do_edit P0 j2 (Kept c (Ok v) pp v)). split; [left; reflexivity | split; [right; exact E4 |]].
      apply alike_sym'. eapply alike_trans'; [apply alike_sym'; exact DA |]. rewrite EKd.
      apply (drop_absorbs_plan m g h p Ar (Some (Clash f w)) (Refused taken_back) R R2 ltac:(rewrite <- EKd; exact Nm1) N4' Hg Nh Pl FR NAr Wg NgR).
    + (* apart: the group's step after the failure, the failure after the step *)
      assert (ODg : within m Ar g = false).
      { destruct (within m Ar g) eqn:E; [| reflexivity]. rewrite (within_trans m c Ar g T Fc WcR E) in Ou. discriminate. }
      assert (OuH : within m c (home m g) = false) by exact OcH.
      assert (ODH : within m Ar (home m g) = false).
      { destruct (within m Ar (home m g)) eqn:E; [| reflexivity]. rewrite (within_trans m c Ar _ T Fc WcR E) in OuH. discriminate. }
      assert (Kf : kept_for m K g).
      { rewrite EKd. apply kept_ended; [exact W | rewrite <- EKd; exact W1 | exact I | exact Tr | rewrite <- EKd; exact Tr1 | exact Rt | exact Fg | exact FR | exact NAr | exact ODH | exact Wg]. }
      destruct (group_after m K g h p R R1 Kf Hg Nh Sg Pl) as (p1 & Lk & E3).
      exists (do_plan K g p1), (do_edit P0 j2 (Kept c (Ok v) pp v)). split; [right; exact E3 | split; [right; exact E4 |]].
      eapply alike_trans'; [| exact DA].
      pose proof (drop_plan_alike m g h p j u (Clash f w) p1 j2) as DP. cbv zeta in DP. rewrite EA in DP. fold P0 in DP.
      change (do_edit m j (Drop Ar (Clash f w))) with (ended m Ar (Some (Clash f w)) (Refused taken_back)) in DP. rewrite <- EKd in DP.
      apply DP; [exact R | exact R1 | exact R2 | exact (reached_next _ _ R1 E3) | exact N4' | exact Hg | exact Nh | exact Pl | exact Hj | exact St |
                 exact ODg | exact Wg | exact Lk | exact Hj2].
  - (* joined: the round kept beside the group's step, in either order *)
    assert (AWP : forall f w, find (layer hc) f = Some w -> joins_well (answered P0 j2 c (Ok v) pp) u0 hb f w)
      by (intros f w H; apply (Jp j j2 v pp f w H), AW, H).
    assert (GA : exists p1, plan_like m K p p1 /\ does K (do_plan K g p1)).
    { destruct (within m g c) eqn:Ogu.
      - (* the group inside the round: what it reads is kept *)
        apply (group_after_kept_inside m j u e c v pp g h p hc hu R Hj D Re Hc Hu AW Hg Nh Sg Pl); rewrite Gu; assumption.
      - assert (Kf : kept_for m K g)
          by (apply (kept_kept_for m j u c v pp hc hu q key x s g W W1 Sb Tr Tr1 Lw Ot Sh Hj St Gu Hc Kh Nc Hu AW Fg Ou Ogu)).
        apply (group_after m K g h p R R1 Kf Hg Nh Sg Pl). }
    destruct GA as (p1 & Lk & E3).
    pose proof (reached_next _ _ R1 E3) as R3. destruct (gctx _ R3) as (W3 & _). pose proof W3 as (_ & N3 & _).
    exists (do_plan K g p1), (do_edit P0 j2 (Kept c (Ok v) pp v)). split; [right; exact E3 | split; [right; exact E4 |]].
    pose proof (plan_facts m g h p T Fg Pl) as Pf.
    pose proof (wf_keepable m W) as Kp.
    unfold P0 in *. destruct p as [i t b kk | j0 t | sa c' w r | v1 | q1 key1 y1 st1 | cf];
      destruct p1 as [i1 t1 b1 kk1 | j1 t1 | sa1 c1 w1 r1 | v2 | q2 key2 y2 st2 | cf1]; cbn in Lk; try contradiction; cbn [do_plan] in *.
    + (* a trial opened *)
      destruct Lk as (-> & -> & -> & _ & Hi1). destruct Pf as (Hi & _ & Gt & _).
      assert (Ft : found m (group_of t)) by (apply (tasks_in m t W); eapply nth_error_In; eassumption).
      assert (Wt : within m (group_of t) g = true) by (rewrite <- Gt; apply attempt_of_within).
      assert (Nt : group_of t <> []) by (apply X; eapply nth_error_In; eassumption).
      assert (Oct : within m c (group_of t) = false).
      { destruct (within m c (group_of t)) eqn:E; [| reflexivity]. rewrite (within_trans m c (group_of t) g T Fc E Wt) in Ou. discriminate. }
      assert (Ik : inside_kept m K (group_of t)).
      { destruct (within m (group_of t) c) eqn:Otc.
        - apply (kept_inside_kept m j u c (Ok v) pp v hc hu q key x s (group_of t) W W1 Sh Hc Kh Nc Hu AW Hj Gu Ft Otc).
          intro E. rewrite E, within_refl in Oct. discriminate.
        - apply (kept_for_inside m K (group_of t) W W1 Rt Ft).
          apply (kept_kept_for m j u c v pp hc hu q key x s (group_of t) W W1 Sb Tr Tr1 Lw Ot Sh Hj St Gu Hc Kh Nc Hu AW Ft Oct Otc). }
      apply (open_kept_alike m i t b kk i1 j u c pp v hc hu q key x s j2 W W1 W2 Rt Hj Gu Hj2 Hc Kh Nc Hu AW N3 N4 Hi Hi1 Ft Nt Oct Ik).
    + (* an item chosen *)
      destruct Lk as (-> & it & Ej0 & Ej1 & Et). destruct Pf as (it' & Ej0' & Et' & Eg').
      rewrite Ej0 in Ej0'. injection Ej0' as <-. rewrite <- Et in *.
      assert (We : within m (fst (fst it)) g = true) by (rewrite <- Eg'; apply attempt_of_within).
      assert (Ne1 : fst (fst it) <> c) by (intro E; rewrite E, Ou in We; discriminate).
      assert (Ne2 : group_of (snd it) <> c) by (rewrite <- (Sh it (nth_error_In _ _ Ej0)); exact Ne1).
      apply (choose_kept_alike m j0 it j1 j u c pp v hc hu q key x s j2 Kp Hc Kh Nc Hu AW Hj Hj2 Gu N3 N4 Ej0 Ej1 Ne1 Ne2).
    + (* a group inside [g] ended *)
      destruct Lk as (-> & -> & ->). destruct Pf as [Cg Fc'].
      assert (Nc' : c' <> []) by (apply (within_root_found m g c' T Fg Nh Cg)).
      assert (Occ : within m c c' = false).
      { destruct (within m c c') eqn:E; [| reflexivity]. rewrite (within_trans m c c' g T Fc E Cg) in Ou. discriminate. }
      set (E := ended m c' w r).
      destruct (said_ended m sa c' w r A) as (Et & Eg & _). fold E in Et, Eg.
      assert (EP : ended (with_said m sa) c' w r = with_said E (said (ended (with_said m sa) c' w r))) by (apply ended_said_eq; exact A).
      assert (WE : wf improve E) by (pose proof W2 as W2'; rewrite EP in W2'; eapply wf_unsaid; exact W2').
      pose proof WE as (TE & NE & _).
      destruct (dropped_round m c' w r c hc hu j j2 v pp W NE TE Hc Hu Nc Occ) as (HcE & HuE & _ & _ & JE). fold E u0 in HcE, HuE, JE.
      assert (AWE : forall f0 w0, find (layer hc) f0 = Some w0 -> joins_well (answered E j2 c (Ok v) pp) u0 hu f0 w0)
        by (intros f0 w0 H0; apply JE, AW, H0).
      assert (Hj2E : nth_error (tasks E) j2 = Some u) by (rewrite <- Et; exact Hj2).
      assert (KS : do_edit (ended (with_said m sa) c' w r) j2 (Kept c (Ok v) pp v) = with_said (do_edit E j2 (Kept c (Ok v) pp v)) (said (ended (with_said m sa) c' w r))).
      { rewrite EP. apply kept_said. apply (kept_join_inl E j2 c (Ok v) pp hc hu HcE HuE Nc TE AWE). }
      assert (NKE : names_once (do_edit E j2 (Kept c (Ok v) pp v))) by (rewrite KS in N4; exact N4).
      destruct (said_ended K sa1 c' w r ltac:(apply W1)) as (_ & EgK & _).
      assert (NE1 : names_once (ended K c' w r)) by (unfold names_once; rewrite <- EgK; exact N3).
      eapply alike_trans'; [apply ended_unsaid; [apply W1 | exact NE1] |].
      rewrite KS. eapply alike_trans'; [| apply alike_sym', unsaid_alike, NKE].
      apply alike_sym'.
      apply (ended_kept_alike m c' w r j u j2 c pp v hc hu q key x s W WE W1 I Sh Hc Kh Nc Hu Hj Gu Hj2E AW AWE NKE NE1 Fc' Nc' Occ
               ltac:(destruct (within m c' c) eqn:Oc'c;
                     [apply (back_not_holder m c' w r c u W WE Fc' (nth_error_In _ _ Hj) Gu Oc'c Occ) |
                      apply (back_not_apart m c' w r c W WE Fc' Nc' Fc Oc'c Occ)])).
    + (* [g] kept *)
      subst v2. pose proof Hg as Hg2. apply find_group_some in Hg2 as [Ing Gg].
      assert (Fug : found m (up h)) by (destruct T as (_ & _ & Tu & _); apply (Tu h Ing); rewrite Gg; exact Nh).
      destruct (find_group m (up h)) as [hg' |] eqn:Hug; [| contradiction].
      pose proof Hc as Hc'. apply find_group_some in Hc' as [Inc Gc].
      apply (keep_kept_alike m g v1 h hg' j u c pp v hc hu q key x s j2 W W2 W1 Pf Hg Nh Hug Hj Gu Hj2 Hc Kh Nc Hu (KeepOut v1 eq_refl) Ou AW);
        [| exact N3 | exact N4].
      intros hb' f0 w0 E H0. change (find_group (keep m g v1) u0 = Some hb') in E. rewrite HbP in E. injection E as <-. apply AWP, H0.
    + (* the round [g] started again *)
      destruct Lk as (-> & -> & -> & ->).
      apply (again_kept_alike m g q1 key1 y1 st1 j u c pp v hc hu q key x s j2 W W2 W1 Nh Fg Hj Gu Hj2 Hc Kh Nc Hu AW Ou ltac:(intro E; rewrite E, within_refl in Ou; discriminate) N3 N4).
    + (* a fact frozen in [g] *)
      subst cf1. destruct Pf as (Kn & Mh & Hv). destruct (held_whole m g cf) as [w |] eqn:Ew; [| contradiction].
      assert (Kg : no_round (kind_of m g)) by (unfold kind_of; rewrite Hg; exact Kn).
      assert (Rel : relevant m (home m g) cf = true).
      { unfold relevant. rewrite (home_frame m g Kg T (through_root m Rt) Fg), (made_here_frame m g cf T (through_root m Rt) Fg Mh).
        reflexivity. }
      assert (HdK : held_whole K g cf = held_whole m g cf).
      { destruct (within m g c) eqn:Ogu.
        - apply held_whole_eq, (reads_held improve m K g (kept_reads_inside m j u c v pp hc hu q key x s g R R1 Hj St Gu Hc Kh Nc Hu AW Fg Ou Ogu) g cf Fg (within_refl m g) Rel).
        - apply held_whole_eq, (frame_held improve final whole cells_of shape_of rule declare laws kept m K g W W1 Rt Fg
                   (kept_kept_for m j u c v pp hc hu q key x s g W W1 Sb Tr Tr1 Lw Ot Sh Hj St Gu Hc Kh Nc Hu AW Fg Ou Ogu) g cf Fg (within_refl m g) Rel). }
      assert (Nug : u0 <> g) by (intro E; rewrite <- E, Wcu in Ou; discriminate).
      assert (Ehb : hb = hu) by (fold u0 in HbP; rewrite (freeze_other improve whole m g cf u0 Nug), Hu in HbP; injection HbP as <-; reflexivity).
      subst hb.

      apply (freeze_kept_alike m j u c pp v hc hu q key x s j2 g cf h w W W1 W2 Hc Kh Nc Hu AW AWP Hj Gu Hj2 Hg Ew HdK Ou N3 N4).
Qed.

End DiamondRounds.

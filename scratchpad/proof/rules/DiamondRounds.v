(* The diamond where a round is kept as its rule answers (`Kept`): what
   still runs in it goes on in its frame.

   A round kept is its answer set and the task that gave it gone
   (`answered`, a simple edit), then the round kept into the group around
   (`keep`). Its layer joins there whole (`kept_fields`), or a join refuses
   and the attempt around fails (`kept_split`), which takes the answer
   with it (`drop_answered_alike`). The six cases of the diamond with a
   round kept are at the end. A leave, a drop, a simple step of a task
   outside the round, another round and a group's step apart from it are
   proved. Two steps that write into one group meet there: the joins give
   one value in either order, and where one order refuses and the other
   does not, the machine the other order reaches is consistent and holds
   both values, so they join. Admitted: a task, a round or a group inside
   the round, which goes on in the group around and must decide as it
   did. *)
From Stdlib Require Import List Arith Bool Permutation Lia Cantor.
From Proof Require Import Design Machine Invariants Independence Alike Respect Diamond Unrounded DiamondTasks DiamondGroups.
Import ListNotations.

Section DiamondRounds.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
Hypothesis laws : join_laws improve.
Hypothesis kept : final_is_kept improve final.

Local Abbreviation step_task := (step_task improve final cells_of rule declare).
Local Abbreviation group_step := (group_step improve final cells_of rule declare).
Local Abbreviation enabled := (enabled improve final cells_of rule declare).
Local Abbreviation settled := (settled improve final cells_of rule declare).
Local Abbreviation stable := (stable improve final cells_of rule declare).
Local Abbreviation stable_in := (stable_in improve final cells_of rule declare).
Local Abbreviation can_step := (can_step improve final cells_of rule declare).
Local Abbreviation deferring := (deferring improve final cells_of rule declare).
Local Abbreviation reached := (reached improve final cells_of rule declare).
Local Abbreviation meet := (meet improve final cells_of rule declare).
Local Abbreviation keep := (keep improve).
Local Abbreviation held := (held improve).
Local Abbreviation decide := (decide improve final cells_of rule declare).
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
Local Abbreviation plan_of := (plan_of improve final cells_of rule declare).
Local Abbreviation do_plan := (do_plan improve).
Local Abbreviation ctx := (ctx improve final cells_of rule declare).
Local Abbreviation step_from := (step_from improve final cells_of rule declare).
Local Abbreviation meet_from := (meet_from improve final cells_of rule declare).
Local Abbreviation reached_edit := (reached_edit improve final cells_of rule declare).
Local Abbreviation leave_ok_of := (leave_ok_of improve).
Local Abbreviation decide_leave := (decide_leave improve final cells_of rule declare).
Local Abbreviation resolve_leave := (resolve_leave improve declare).
Local Abbreviation in_leave_tasks := (in_leave_tasks improve final cells_of rule declare).
Local Abbreviation leave_obs := (leave_obs improve final cells_of rule declare).
Local Abbreviation find_leave := (find_leave improve final cells_of rule declare).
Local Abbreviation chain_leave := (chain_leave improve final cells_of rule declare).
Local Abbreviation block_alone_iff := (block_alone_iff cells_of rule declare).
Local Abbreviation alike_sym' := (alike_sym' cells_of rule declare).
Local Abbreviation alike_trans' := (alike_trans' cells_of rule declare).
Local Abbreviation block_alone_drop := (block_alone_drop improve cells_of rule declare).
Local Abbreviation leave_drop_alike := (leave_drop_alike improve final cells_of rule declare).
Local Abbreviation keep_within_joined := (keep_within_joined improve final cells_of rule declare).
Local Abbreviation attempt_of_props := (attempt_of_props improve).
Local Abbreviation machines_alike_refl := (machines_alike_refl cells_of rule declare).
Local Abbreviation reached_layers_home := (reached_layers_home improve final cells_of rule declare).
Local Abbreviation reached_tries := (reached_tries improve final cells_of rule declare).
Local Abbreviation reached_gives_back_inside := (reached_gives_back_inside improve final cells_of rule declare).
Local Abbreviation layers_apart := (layers_apart improve).
Local Abbreviation frame_not_root := (frame_not_root improve).
Local Abbreviation sees_under := (sees_under improve).
Local Abbreviation sees_root := (sees_root improve).
Local Abbreviation wf_keepable := (wf_keepable improve).
Local Abbreviation root_after_alike := (root_after_alike cells_of rule declare).
Local Abbreviation keep_outside_joined := (keep_outside_joined improve final cells_of rule declare).
Local Abbreviation tasks_in := (tasks_in improve).
Local Abbreviation below := (Design.up improve).
Local Abbreviation task_off_line := (task_off_line improve final cells_of rule declare).
Local Abbreviation made_inside_kept := (made_inside_kept improve).
Local Abbreviation kept_ended := (kept_ended improve).
Local Abbreviation gctx := (gctx improve final cells_of rule declare).
Local Abbreviation group_after := (group_after improve final cells_of rule declare laws kept).
Local Abbreviation task_after_plan := (task_after_plan improve final cells_of rule declare laws kept).
Local Abbreviation drop_absorbs_plan := (drop_absorbs_plan improve final cells_of rule declare laws).
Local Abbreviation drop_plan_alike := (drop_plan_alike improve final cells_of rule declare laws kept).
Local Abbreviation task_in_plan := (task_in_plan improve final cells_of rule declare laws).
Local Abbreviation grown_drop := (grown_drop improve laws).
Local Abbreviation drop_absorbs_drop := (drop_absorbs_drop improve).
Local Abbreviation drop_drop_alike := (drop_drop_alike improve).
Local Abbreviation decide_grown := (decide_grown improve final cells_of rule declare laws kept).
Local Abbreviation resolve_drop_grown := (resolve_drop_grown improve declare laws).
Local Abbreviation attempt_of_grown := (attempt_of_grown improve).
Local Abbreviation sees_reads := (sees_reads improve).
Local Abbreviation sees_makers := (sees_makers improve).
Local Abbreviation reached_shaped := (reached_shaped improve final cells_of rule declare).
Local Abbreviation resolve_same := (resolve_same improve declare).
Local Abbreviation told_decision_same := (told_decision_same improve).
Local Abbreviation resolve_simple := (resolve_simple improve final cells_of rule declare laws).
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
  simpl in J. destruct (told_in improve m0 u f v) as [m2 |] eqn:Et; [| discriminate].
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
  pose proof (decide_main_group improve final cells_of rule declare m j u g (Ok v0') p D) as Gu.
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
  unfold Machine.keep. rewrite Ug, Lg. change (join_into improve mA (up h) (layer h)) with (joins mA (up h) (rev (view_layer (layer h)))).
  destruct (view_layer_spec improve final cells_of rule declare (layer h)) as [Nv Mv]. unfold keys in Nv.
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
  tasks K = woken (awaiting m) g (Ok v) None ++ map (rehome_task g (up h)) (without j (tasks m)) /\
  awaiting K = unwaited (map (rehome_waiter g (up h)) (awaiting m)) g /\
  items K = map (rehome_item g (up h)) (items m) /\
  aside K = filter (fun e => negb (same_path (trial_of e) g)) (aside m) /\
  verdicts K = verdicts m /\
  exists L, (forall f, find L f = merged f (find (layer hu) f) (find (layer h) f)) /\
  (forall y, find_group K y =
     if same_path y g then None
     else if same_path y (up h) then Some (Group (gid hu) (up hu) (kind hu) L (made h ++ made hu) (main hu) (ends hu))
     else option_map (reup g (up h)) (find_group m y)).
Proof.
  intros Kp Hg Kh Ng Hu J K. unfold K. rewrite kept_answered. set (mA := answered m j g r p).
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
  destruct (keep_fields_joined improve final cells_of rule declare mA g v (with_main r p h) hu (keepable_answered m j g r p Kp) J HgA Ng HuA)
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
  intro H. destruct (decide_main improve final cells_of rule declare m j u g r p H) as [rest Es].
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
  intros W Tr Im J J1 T1 Ek Kh Nk Eu' AW Fx Ox. set (m1 := do_edit m j (Kept g r p v)) in *.
  pose proof W as (T & Nm & One & _).
  pose proof Ek as Ek'. apply find_group_some in Ek' as [Hink Gk].
  assert (Fk : found m g) by (unfold found; congruence).
  assert (Eu : up_of m g = up h) by (unfold up_of; rewrite Ek; reflexivity).
  pose proof (wf_keepable m W) as Kp.
  destruct (kept_outside m j g r p v h hu q key x s Kp Ek Kh Nk Eu' AW T1) as (Sm & Ch & Kd). fold m1 in Sm, Ch, Kd.
  destruct (kept_fields m j g r p v h hu q key x s Kp Ek Kh Nk Eu' AW) as (_ & _ & _ & _ & Kv & L & FL & Kf). fold m1 in Kv, Kf.
  assert (Fh : find_group m1 (up h) = Some (Group (gid hu) (up hu) (kind hu) L (made h ++ made hu) (main hu) (ends hu))).
  { rewrite Kf. destruct (same_path (up h) g) eqn:E1; [| rewrite same_path_refl; reflexivity].
    apply same_path_true in E1. exfalso. pose proof (up_not_within m g T Fk Nk) as Nw. rewrite Eu, E1, within_refl in Nw. discriminate. }
  assert (OnX : forall y, In y (chain m y0) -> found m y /\ within m y g = false).
  { intros y Hy. assert (Fy : found m y) by (apply (chain_found m y0 y T Fx Hy)). split; [exact Fy |].
    destruct (within m y g) eqn:E; [| reflexivity].
    rewrite (within_trans m y0 y _ T Fx (proj2 (within_iff m y0 y) Hy) E) in Ox. discriminate. }
  destruct Tr as (Th & _).
  split; [exact T |]. split; [exact Fx |]. split; [exact J |]. split; [exact J1 |].
  split; [intros y Hy; destruct (OnX y Hy) as [Fy Oy]; split; [apply Ch; assumption | apply Kd; assumption] |].
  split.
  { intros y c w Hy E. destruct (OnX y Hy) as [Fy Oy]. destruct (list_eq_dec Nat.eq_dec y (up h)) as [-> | Ny].
    - unfold layer_of in E |- *. rewrite Eu' in E. rewrite Fh. simpl. rewrite FL, E. unfold DiamondGroups.merged.
      destruct (find (layer h) c) as [w' |] eqn:Ew'; [| exists w; split; [reflexivity | apply up_refl; exact laws]].
      pose proof (AW c w' Ew') as [_ Jw]. rewrite E in Jw.
      destruct (improve c w w') as [z |] eqn:Ez; [| contradiction]. exists z. split; [reflexivity |].
      apply (proj1 (join_upper improve laws c w w' z Ez)).
    - exists w. split; [unfold layer_of; rewrite (Sm y Fy Oy Ny); exact E | apply up_refl; exact laws]. }
  split.
  { intros y c Hy H. destruct (OnX y Hy) as [Fy Oy]. destruct (list_eq_dec Nat.eq_dec y (up h)) as [-> | Ny].
    - unfold made_of in H |- *. rewrite Eu' in H. rewrite Fh. simpl. apply in_or_app. right. exact H.
    - unfold made_of in H |- *. rewrite (Sm y Fy Oy Ny). exact H. }
  split.
  { intros y c Hy H. destruct (OnX y Hy) as [Fy Oy]. destruct (list_eq_dec Nat.eq_dec y (up h)) as [-> | Ny].
    - unfold made_of in H |- *. rewrite Fh in H. simpl in H. rewrite Eu'. apply in_app_iff in H as [H | H]; [| left; exact H].
      right. split; [apply (Th h c Hink H) |]. intros z Hz Hc. destruct (OnX z Hz) as [Fz Oz].
      unfold made_of in Hc. destruct (find_group m z) as [hz |] eqn:Ez; [| contradiction].
      pose proof Ez as Ez'. apply find_group_some in Ez' as [Hinz Gz].
      pose proof (One c h hz Hink Hinz H Hc) as Eg. rewrite Gk, Gz in Eg. rewrite <- Eg, within_refl in Oz. discriminate.
    - left. unfold made_of in H |- *. rewrite (Sm y Fy Oy Ny) in H. exact H. }
  split.
  { intros y f w r0 Hy E Er Mi. destruct (OnX y Hy) as [Fy Oy].
    unfold layer_of in E. destruct (find_group m y) as [hy |] eqn:Ey; [| discriminate].
    pose proof Ey as Ey'. apply find_group_some in Ey' as [Iny Gy].
    pose proof (Im hy f w r0 Iny E ltac:(rewrite Gy; exact Er) Mi) as Mk. rewrite Gy in Mk.
    apply existsb_exists in Mk as [z [Hz Mz]]. apply andb_true_iff in Mz as [Wz Mz].
    assert (Hzx : In z (chain m y0)) by (destruct (chain_suffix m y0 y T Fx Hy) as [p0 Ep]; rewrite Ep; apply in_or_app; right; exact Hz).
    destruct (OnX z Hzx) as [Fz Oz].
    destruct (find_group m z) as [hz |] eqn:Ez; [| discriminate].
    assert (Wz1 : within m1 z r0 = true) by (unfold within; rewrite (Ch z Fz Oz); exact Wz).
    destruct (list_eq_dec Nat.eq_dec z (up h)) as [-> | Nz].
    - rewrite Eu' in Ez. injection Ez as <-.
      apply (made_inside_of_maker m1 r0 (up h) _ f Fh Wz1). unfold makes in *. simpl.
      destruct (fact_of_code f); [exact Mz |]. rewrite existsb_app, Mz, orb_true_r. reflexivity.
    - apply (made_inside_of_maker m1 r0 z hz f); [rewrite (Sm z Fz Oz Nz); exact Ez | exact Wz1 | exact Mz]. }
  intros b E. unfold gone. rewrite Kv. exact E.
Qed.

(* A drop of an attempt apart from a round kept whole, in either order. *)
Lemma ended_kept_alike m c w r j u j1 k p v hk hu q key xa s :
  let mE := ended m c w r in let mK := do_edit m j (Kept k (Ok v) p v) in
  wf improve m -> wf improve mE -> wf improve mK -> gives_back_inside m ->
  (forall e, In e (items m) -> fst (fst e) = group_of (snd e)) ->
  find_group m k = Some hk -> kind hk = Round q key xa s -> k <> [] -> find_group m (up hk) = Some hu ->
  nth_error (tasks m) j = Some u -> group_of u = k -> nth_error (tasks mE) j1 = Some u ->
  (forall f w0, find (layer hk) f = Some w0 -> joins_well (answered m j k (Ok v) p) (up hk) hu f w0) ->
  (forall f w0, find (layer hk) f = Some w0 -> joins_well (answered mE j1 k (Ok v) p) (up hk) hu f w0) ->
  names_once (do_edit mE j1 (Kept k (Ok v) p v)) -> names_once (ended mK c w r) ->
  found m c -> c <> [] -> within m c k = false -> within m k c = false ->
  alike (do_edit mE j1 (Kept k (Ok v) p v)) (ended mK c w r).
Proof.
  intros mE mK W WE WK I Sh Hk Kh Nk Hu Hj Gu Hj1 AW AWE NA NB Fc Nc Ock Okc.
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _).
  pose proof WE as (TE & NmE & _). pose proof WK as (TK & NmK & _).
  pose proof (wf_keepable m W) as Kp. pose proof (wf_keepable mE WE) as KpE.
  pose proof Hk as Hk'. apply find_group_some in Hk' as [Hink Gk].
  assert (Fk : found m k) by (unfold found; congruence).
  assert (Eu : up_of m k = up hk) by (unfold up_of; rewrite Hk; reflexivity).
  assert (Fu : found m (up hk)) by (unfold found; congruence).
  assert (Ouc : within m (up hk) c = false).
  { destruct (within m (up hk) c) eqn:E; [| reflexivity]. rewrite (within_step m k c T Fk Nk), Eu, E, orb_true_r in Okc. discriminate. }
  assert (Nuk : up hk <> k).
  { intro E. pose proof (up_not_within m k T Fk Nk) as Nw. rewrite Eu, E, within_refl in Nw. discriminate. }
  assert (Ck : c <> k) by (intro E; rewrite E, within_refl in Ock; discriminate).
  assert (Fx1 : forall x, found m x -> within m x c = false -> find_group mE x = find_group m x)
    by (intros x Fx Ox; unfold mE; apply find_group_drop; [exact A | exact NmE | exact Fx | exact Ox]).
  assert (HkE : find_group mE k = Some hk) by (rewrite Fx1; [exact Hk | exact Fk | exact Okc]).
  assert (HuE : find_group mE (up hk) = Some hu) by (rewrite Fx1; [exact Hu | exact Fu | exact Ouc]).
  destruct (kept_fields m j k (Ok v) p v hk hu q key xa s Kp Hk Kh Nk Hu AW) as (Kt & Kw & Ki & Kx & Kv & L & FL & Kf). fold mK in Kt, Kw, Ki, Kx, Kv, Kf.
  destruct (kept_fields mE j1 k (Ok v) p v hk hu q key xa s KpE HkE Kh Nk HuE AWE) as (Lt & Lw & Li & Lx & Lv & L' & FL' & Lf).
  assert (Nt : forall x, found m x -> x <> k -> notin mK c x = notin m c x)
    by (intros x0 Fx Nx; unfold notin, mK; rewrite (kept_within m j k (Ok v) p v hk hu q key xa s c x0 Kp Hk Kh Nk Hu AW TK Fc Ck Fx Nx); reflexivity).
  assert (Nu' : notin mK c (up hk) = true) by (rewrite (Nt _ Fu Nuk); unfold notin; rewrite Ouc; reflexivity).
  assert (Nk' : notin m c k = true) by (unfold notin; rewrite Okc; reflexivity).
  assert (Ntk : forall y, found m y -> notin mK c (into k (up hk) y) = notin m c y).
  { intros y Fy. unfold into. destruct (same_path y k) eqn:E; [apply same_path_true in E; subst y; rewrite Nu', Nk'; reflexivity | ].
    apply Nt; [exact Fy |]. intro E'. rewrite E', same_path_refl in E. discriminate. }
  (* what c gives back is outside k *)
  assert (Bo : forall x, back_of m c <> Saved [] [] [] [] [] -> found mE x -> within mE x (up_of m c) = true -> within mE x k = false)
    by (intros x B Fx Wx; apply (back_apart improve m c w r k x W WE Fc Nc Fk Ock Okc B Fx Wx)).
  pose proof (back_inside m c w r A I) as (Bg & Bt & Bw & Bi & Bx). cbv zeta in Bg, Bt, Bw, Bi, Bx. fold mE in Bg, Bt, Bw, Bi, Bx.
  destruct (drop_fields m c w r A) as (Dt & Dg & Dw & Di & Dx & Dv). fold mE in Dt, Dg, Dw, Di, Dx, Dv.
  assert (BtK : forall x, In x (back_tasks (back_of m c)) -> group_of x <> k).
  { intros x Hx E. pose proof (Bo (group_of x) (back_nonempty_tasks m c x Hx)) as H.
    rewrite E, within_refl in H. apply diff_false_true. symmetry. apply H; [| rewrite <- E; apply Bt; exact Hx].
    rewrite <- E. apply (tasks_in mE x WE). rewrite Dt. apply in_or_app. right. apply in_or_app. left. exact Hx. }
  assert (BwK : forall e, In e (back_waiters (back_of m c)) -> fst (fst e) <> k /\ group_of (snd e) <> k).
  { intros e He. destruct (Bw e He) as [[Wx _] Wy].
    assert (Ie : In e (awaiting mE)) by (rewrite Dw; unfold unwaited; apply filter_In; split;
                                          [apply in_or_app; left; exact He | rewrite (back_fresh m c A e He); reflexivity]).
    pose proof WE as (_ & _ & _ & _ & _ & WpE & _ & WlE & _).
    split; intro E.
    - pose proof (Bo _ (back_nonempty_waiters m c e He) (WlE _ Ie) Wx) as O. rewrite E, within_refl in O. discriminate.
    - pose proof (Bo _ (back_nonempty_waiters m c e He) (waiter_found mE e TE WlE WpE Ie) Wy) as O. rewrite E, within_refl in O. discriminate. }
  assert (BiK : forall e, In e (back_items (back_of m c)) -> fst (fst e) <> k /\ group_of (snd e) <> k).
  { intros e He. destruct (Bi e He) as [Wx Wy].
    assert (Ie : In e (items mE)) by (rewrite Di; apply in_or_app; left; exact He).
    pose proof WE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & [_ GE] & _). destruct (GE e Ie) as [F1 F2].
    split; intro E.
    - pose proof (Bo _ (back_nonempty_items m c e He) F1 Wx) as O. rewrite E, within_refl in O. discriminate.
    - pose proof (Bo _ (back_nonempty_items m c e He) F2 Wy) as O. rewrite E, within_refl in O. discriminate. }
  assert (BxK : forall e, In e (back_asides (back_of m c)) -> trial_of e <> k).
  { intros e He E. destruct (Bx e He) as [Wx _].
    assert (Ie : In e (aside mE)) by (rewrite Dx; apply in_or_app; left; exact He).
    pose proof WE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [AlE _] & _). destruct (AlE e Ie) as (h & Eh & _).
    pose proof (Bo _ (back_nonempty_asides m c e He) ltac:(unfold found; rewrite Eh; discriminate) Wx) as O. rewrite E, within_refl in O. discriminate. }
  assert (Bk : back_of mK c = back_of m c).
  { unfold back_of. rewrite Kx. rewrite find_filter_keep_in; [reflexivity |]. intros e _ Ee. apply same_path_true in Ee. rewrite Ee.
    destruct (same_path c k) eqn:E; [apply same_path_true in E; contradiction | reflexivity]. }
  assert (Ucn : up_of m c <> k).
  { intro E. rewrite (within_step m c k T Fc Nc), E, within_refl, orb_true_r in Ock. discriminate. }
  assert (Wkc : woken (awaiting mK) c r None = woken (awaiting m) c r None).
  { rewrite Kw. unfold woken, unwaited. rewrite find_filter_keep_in.
    - rewrite find_rehome_waiters. destruct (List.find (fun e => same_path (fst (fst e)) c) (awaiting m)) as [[[a k0] t0] |] eqn:Ef; [| reflexivity].
      simpl. apply find_some in Ef as [He Ea]. simpl in Ea. apply same_path_true in Ea. subst a.
      destruct (find_group m c) as [hc |] eqn:Ec; [| contradiction].
      assert (Gt0 : group_of t0 = up_of m c) by (rewrite (Wp c k0 t0 hc He Ec); unfold up_of; rewrite Ec; reflexivity).
      unfold into. rewrite Gt0. destruct (same_path (up_of m c) k) eqn:E; [apply same_path_true in E; contradiction | reflexivity].
    - intros e _ Ee. apply same_path_true in Ee. rewrite Ee. destruct (same_path c k) eqn:E; [apply same_path_true in E; contradiction | reflexivity]. }
  assert (Wkk : woken (awaiting mE) k (Ok v) None = woken (awaiting m) k (Ok v) None).
  { rewrite Dw. unfold woken, unwaited. rewrite find_filter_keep_in.
    - rewrite find_app, find_none_intro.
      + rewrite find_filter_keep_in; [reflexivity |]. intros e He Ee. apply same_path_true in Ee.
        rewrite (waiter_up m e k Wp He Ee Fk), Eu. apply orb_true_iff. right. unfold notin. rewrite Ouc. reflexivity.
      + intros e He. destruct (same_path (fst (fst e)) k) eqn:E; [| reflexivity]. apply same_path_true in E. exfalso. exact (proj1 (BwK e He) E).
    - intros e _ Ee. apply same_path_true in Ee. rewrite Ee. destruct (same_path k c) eqn:E; [apply same_path_true in E; congruence | reflexivity]. }
  assert (Kc : kind_of mK c = kind_of m c).
  { unfold kind_of. rewrite Kf. destruct (same_path c k) eqn:E1; [apply same_path_true in E1; contradiction |].
    destruct (same_path c (up hk)) eqn:E2; [apply same_path_true in E2; subst c; rewrite within_refl in Ouc; discriminate |].
    destruct (find_group m c); reflexivity. }
  assert (AK : asides_fresh mK) by apply WK.
  destruct (drop_fields mK c w r AK) as (Et & Eg & Ew & Ei & Ex & Ev).
  rewrite Bk in Et, Eg, Ew, Ei, Ex. rewrite Wkc in Et.
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite Lt, Wkk, Dt, Et, Kt. rewrite filter_app.
    rewrite (filter_none_true _ (woken (awaiting m) k (Ok v) None)).
    2: { intros x0 Hx. rewrite (woken_group m k (Ok v) None x0 Wp Hx Fk), Eu. exact Nu'. }
    rewrite filter_map_swap.
    rewrite (filter_ext_in (fun x0 => notin mK c (group_of (rehome_task k (up hk) x0))) (fun x0 => notin m c (group_of x0))).
    2: { intros x0 Hx. unfold rehome_task. cbn [group_of moved]. apply Ntk. apply (tasks_in m x0 W). eapply in_without_in. exact Hx. }
    assert (Qu : notin m c (group_of u) = true) by (unfold notin; rewrite Gu, Okc; reflexivity).
    assert (Pu : Permutation (without j1 (woken (awaiting m) c r None ++ back_tasks (back_of m c) ++ filter (fun x0 => notin m c (group_of x0)) (tasks m)))
                             (woken (awaiting m) c r None ++ back_tasks (back_of m c) ++ filter (fun x0 => notin m c (group_of x0)) (without j (tasks m)))).
    { rewrite <- Dt. apply (without_of_perm _ _ j1 u Hj1). rewrite Dt.
      pose proof (filter_without (fun x0 => notin m c (group_of x0)) (tasks m) j u Hj Qu) as Pf.
      eapply Permutation_trans; [apply Permutation_app_head, Permutation_app_head, Pf |].
      rewrite !app_assoc. apply Permutation_sym, Permutation_middle. }
    eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, Pu |]. rewrite !map_app.
    rewrite (map_id_in (rehome_task k (up hk)) (woken (awaiting m) c r None)).
    2: { intros x0 Hx. apply rehome_task_same. rewrite (woken_group m c r None x0 Wp Hx Fc). exact Ucn. }
    rewrite (map_id_in (rehome_task k (up hk)) (back_tasks (back_of m c))) by (intros x0 Hx; apply rehome_task_same; apply BtK; exact Hx).
    match goal with |- Permutation (?A ++ ?B ++ ?C ++ ?D) (?B ++ ?C ++ ?A ++ ?D) =>
      rewrite (app_assoc B C (A ++ D)), (app_assoc B C D); apply Permutation_app_swap_app end.
  - rewrite Lw, Dw, Ew, Kw. unfold unwaited.
    set (nk := fun e : waiter => negb (same_path (fst (fst e)) k)). set (nc := fun e : waiter => negb (same_path (fst (fst e)) c)).
    set (Q := fun e : waiter => same_path (fst (fst e)) c || notin m c (group_of (snd e))).
    set (QK := fun e : waiter => same_path (fst (fst e)) c || notin mK c (group_of (snd e))).
    change (filter (fun e => negb (same_path (fst (fst e)) k))) with (filter nk).
    change (filter (fun e => negb (same_path (fst (fst e)) c))) with (filter nc).
    change (filter (fun e => same_path (fst (fst e)) c || notin m c (group_of (snd e)))) with (filter Q).
    change (filter (fun e => same_path (fst (fst e)) c || notin mK c (group_of (snd e)))) with (filter QK).
    assert (Rw : forall e, fst (fst (rehome_waiter k (up hk) e)) = fst (fst e)) by (intros [[a0 k0] w0]; reflexivity).
    assert (Qr : forall e, In e (awaiting m) -> QK (rehome_waiter k (up hk) e) = Q e).
    { intros [[a0 k0] w0] He. unfold QK, Q, rehome_waiter, rehome_task. cbn. rewrite Ntk; [reflexivity |].
      apply (waiter_found m ((a0, k0), w0) T Wl Wp He). }
    assert (Bid : map (rehome_waiter k (up hk)) (filter nc (back_waiters (back_of m c))) = filter nc (back_waiters (back_of m c))).
    { apply map_id_in. intros [[a0 k0] w0] He. apply filter_In in He as [He _]. unfold rehome_waiter.
      rewrite rehome_task_same; [reflexivity | apply (proj2 (BwK _ He))]. }
    assert (Bnk : filter nk (filter nc (back_waiters (back_of m c))) = filter nc (back_waiters (back_of m c))).
    { apply filter_none_true. intros e He. apply filter_In in He as [He _]. unfold nk.
      destruct (same_path (fst (fst e)) k) eqn:E; [apply same_path_true in E; exfalso; exact (proj1 (BwK e He) E) | reflexivity]. }
    rewrite filter_app, map_app, filter_app.
    eapply Permutation_trans; [apply Permutation_app_tail |].
    { rewrite map_id_in.
      - rewrite filter_none_true; [apply Permutation_refl |].
        intros e He. apply filter_In in He as [He _]. unfold nk.
        destruct (same_path (fst (fst e)) k) eqn:E; [apply same_path_true in E; exfalso; exact (proj1 (BwK e He) E) | reflexivity].
      - intros [[a0 k0] w0] He. apply filter_In in He as [He _]. unfold rehome_waiter.
        rewrite rehome_task_same; [reflexivity | apply (proj2 (BwK _ He))]. }
    rewrite filter_app. apply Permutation_app_head.
    match goal with |- Permutation ?Lw ?Rw' =>
      assert (EL : Lw = map (rehome_waiter k (up hk)) (filter (fun x => Q x && nc x && nk x) (awaiting m)));
      [| assert (ER : Rw' = map (rehome_waiter k (up hk)) (filter (fun x => Q x && nc x && nk x) (awaiting m)));
         [| rewrite EL, ER; apply Permutation_refl]] end.
    { rewrite filter_map_swap, !filter_filter_and. f_equal. apply filter_ext. intro x. unfold nk. rewrite Rw, andb_assoc. reflexivity. }
    { rewrite !filter_map_swap, !filter_filter_and. f_equal. apply filter_ext_in. intros x Hx. rewrite (Qr x Hx).
      unfold nk, nc. rewrite !Rw. destruct (Q x), (negb (same_path (fst (fst x)) c)), (negb (same_path (fst (fst x)) k)); reflexivity. }
  - rewrite Li, Di, Ei, Ki. rewrite map_app.
    match goal with |- Permutation (map ?f ?l ++ _) _ => assert (Hb : map f l = l); [| rewrite Hb] end.
    { apply map_id_in. intros [[a0 s0] w0] He. destruct (BiK _ He) as [E1 E2]. simpl in E1, E2. unfold rehome_item, into.
      destruct (same_path a0 k) eqn:E; [apply same_path_true in E; contradiction |]. rewrite rehome_task_same by exact E2. reflexivity. }
    apply Permutation_app_head. rewrite filter_map_swap.
    match goal with |- Permutation _ (map ?f (filter ?p ?l)) => rewrite (filter_ext_in p (fun x => notin m c (fst (fst x)))) end;
      [apply Permutation_refl |].
    intros [[a0 s0] w0] He. unfold rehome_item. cbn. apply Ntk. destruct G as [_ Gi]. apply (proj1 (Gi _ He)).
  - rewrite Lx, Dx, Ex, Kx. rewrite filter_app.
    rewrite (filter_none_true _ (back_asides (back_of m c))).
    2: { intros e He. destruct (same_path (trial_of e) k) eqn:E; [apply same_path_true in E; exfalso; exact (BxK e He E) | reflexivity]. }
    apply up_to_app; [apply up_to_refl, aside_alike_refl |]. rewrite !filter_filter_and.
    rewrite (filter_ext_in (fun e => notin m c (trial_of e) && negb (same_path (trial_of e) k))
                           (fun e => negb (same_path (trial_of e) k) && notin mK c (trial_of e))); [apply up_to_refl, aside_alike_refl |].
    intros e He. assert (Fe : found m (trial_of e)) by (destruct (proj1 Al e He) as (h & Eh & _); unfold found; rewrite Eh; discriminate).
    destruct (same_path (trial_of e) k) eqn:E; simpl; [apply andb_false_r |].
    rewrite andb_true_r. symmetry. apply Nt; [exact Fe |]. intro E'. rewrite E', same_path_refl in E. discriminate.
  - rewrite Lv, Dv, Ev. unfold dropped_verdicts. rewrite Kc, Kv. apply Permutation_refl.
  - (* groups *)
    assert (NoBack : forall y, found m y -> within m y c = false ->
                     List.find (fun h => same_path (gid h) y) (back_groups (back_of m c)) = None).
    { intros y Fy Oy. destruct (List.find (fun h => same_path (gid h) y) (back_groups (back_of m c))) as [h |] eqn:Eb; [| reflexivity].
      exfalso. apply find_some in Eb as [Hh Ey]. apply same_path_true in Ey.
      unfold names_once in NmE. rewrite Dg, map_app in NmE.
      apply (nodup_app_apart _ _ y NmE); [apply in_map_iff; exists h; auto |].
      destruct (find_group m y) as [hy |] eqn:Ey'; [| contradiction]. apply find_group_some in Ey' as [Hy Gy].
      apply in_map_iff. exists hy. split; [exact Gy |]. apply filter_In. split; [exact Hy | unfold notin; rewrite Gy, Oy; reflexivity]. }
    intro x. rewrite Lf. rewrite (find_group_drop_all mK c w r x AK NmK), Bk.
    destruct (same_path x k) eqn:E1.
    + apply same_path_true in E1. subst x. rewrite (NoBack k Fk Okc). rewrite Kf, same_path_refl. exact Logic.I.
    + destruct (same_path x (up hk)) eqn:E2.
      * apply same_path_true in E2. subst x. rewrite (NoBack (up hk) Fu Ouc). rewrite Kf, E1, same_path_refl, Nu'.
        cbn. unfold group_alike, layer_alike. simpl. repeat split; try reflexivity; try tauto. intro f. rewrite FL', FL. reflexivity.
      * unfold mE at 1. rewrite (find_group_drop_all m c w r x A Nm).
        destruct (List.find (fun h => same_path (gid h) x) (back_groups (back_of m c))) as [h |] eqn:Eb.
        -- cbn [option_map]. rewrite reup_same; [apply opt_alike_refl |].
           apply find_some in Eb as [Hh Ex0]. apply same_path_true in Ex0.
           assert (Hin : In h (groups mE)) by (rewrite Dg; apply in_or_app; left; exact Hh).
           assert (Fh : found mE (gid h)) by (apply group_found; assumption).
           destruct (Bg h Hh) as [Wh Nh]. pose proof (Bo (gid h) (back_nonempty_groups m c h Hh) Fh Wh) as O.
           intro E. assert (Nh0 : gid h <> []).
           { intro E0. apply Nh. rewrite E0 in Wh |- *. apply within_iff in Wh. rewrite (chain_root mE TE) in Wh. destruct Wh as [E1' | []]. exact E1'. }
           rewrite (within_step mE (gid h) k TE Fh Nh0) in O. unfold up_of in O. rewrite (find_group_in mE h NmE Hin), E, within_refl, orb_true_r in O.
           discriminate.
        -- rewrite Kf, E1, E2. destruct (find_group m x) as [hx |] eqn:Ex0; [| exact Logic.I]. cbn [option_map].
           assert (Fx : found m x) by (unfold found; congruence). assert (Nxk : x <> k) by (intro E; rewrite E, same_path_refl in E1; discriminate).
           rewrite (Nt x Fx Nxk). destruct (notin m c x); [apply opt_alike_refl | exact Logic.I].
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
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _).
  pose proof WK as (TK & NmK & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AK & _).
  pose proof (wf_keepable m W) as Kp.
  destruct (kept_fields m j k (Ok v) p v hk hu q key xa s Kp Hk Kh Nk Hu AW) as (Kt & Kw & Ki & Kx & Kv & L & FL & Kf). fold K in Kt, Kw, Ki, Kx, Kv, Kf.
  set (u0 := up hk) in *.
  assert (Fk : found m k) by (unfold found; rewrite Hk; discriminate).
  assert (Eu : up_of m k = u0) by (unfold up_of; rewrite Hk; reflexivity).
  assert (Fu : found m u0) by (rewrite <- Eu; apply found_up; assumption).
  assert (Wuc : within m u0 c = true) by (rewrite <- Eu; apply within_up_of; assumption).
  assert (Nuk : u0 <> k).
  { intro E. pose proof (up_not_within m k T Fk Nk) as Nw. rewrite Eu, E, within_refl in Nw. discriminate. }
  assert (Nck : c <> k) by (intro E; apply Nkc; symmetry; exact E).
  assert (Wi : forall y, found m y -> y <> k -> within K y c = within m y c)
    by (intros y Fy Ny; apply (kept_within m j k (Ok v) p v hk hu q key xa s c y Kp Hk Kh Nk Hu AW TK Fc Nck Fy Ny)).
  assert (Nt : forall y, found m y -> notin K c (into k u0 y) = notin m c y).
  { intros y Fy. unfold into, notin. destruct (same_path y k) eqn:E.
    - apply same_path_true in E. subst y. rewrite Wi, Wuc, Wkc by assumption. reflexivity.
    - rewrite Wi; [reflexivity | exact Fy | intro E'; rewrite E', same_path_refl in E; discriminate]. }
  assert (Nu0 : notin K c u0 = false) by (unfold notin; rewrite Wi, Wuc by assumption; reflexivity).
  assert (Ngk : notin m c k = false) by (unfold notin; rewrite Wkc; reflexivity).
  destruct (drop_fields K c w r AK) as (Et & Eg & Ew & Ei & Ex & Ev).
  destruct (drop_fields m c w r A) as (Dt & Dg & Dw & Di & Dx & Dv).
  assert (Bk : back_of K c = back_of m c).
  { unfold back_of. rewrite Kx. rewrite find_filter_keep_in; [reflexivity |]. intros e _ Ee. apply same_path_true in Ee. rewrite Ee.
    destruct (same_path c k) eqn:E; [apply same_path_true in E; contradiction | reflexivity]. }
  assert (Uc : up_of m c <> k).
  { intro E. assert (Wck : within m c k = true) by (rewrite (within_step m c k T Fc Nc0), E, within_refl, orb_true_r; reflexivity).
    apply Nkc. apply (within_antisym m k c T Fk Wkc Wck). }
  assert (Wk : woken (awaiting K) c r None = woken (awaiting m) c r None).
  { rewrite Kw. unfold woken, unwaited. rewrite find_filter_keep_in.
    - rewrite find_rehome_waiters. destruct (List.find (fun e => same_path (fst (fst e)) c) (awaiting m)) as [[[a0 k0] t0] |] eqn:Ef; [| reflexivity].
      apply find_some in Ef as [He Ea]. cbn in Ea. apply same_path_true in Ea. subst a0.
      destruct (find_group m c) as [hc |] eqn:Ec; [| contradiction].
      unfold rehome_waiter. cbn [option_map]. rewrite (rehome_task_same k u0 t0); [reflexivity |].
      rewrite (Wp c k0 t0 hc He Ec). intro E. apply Uc. unfold up_of. rewrite Ec. exact E.
    - intros e _ Ee. apply same_path_true in Ee. rewrite Ee. destruct (same_path c k) eqn:E; [apply same_path_true in E; contradiction | reflexivity]. }
  rewrite Bk in Et, Eg, Ew, Ei, Ex. rewrite Wk in Et.
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite Et, Dt, Kt. do 2 apply Permutation_app_head. rewrite filter_app, (filter_none_in _ (woken _ _ _ _)).
    2: { intros x0 Hx. rewrite (woken_group m k (Ok v) None x0 Wp Hx ltac:(rewrite Hk; discriminate)), Eu. exact Nu0. }
    cbn [app]. rewrite filter_map_swap.
    rewrite (filter_ext_in (fun x0 => notin K c (group_of (rehome_task k u0 x0))) (fun x0 => notin m c (group_of x0))).
    2: { intros x0 Hx. unfold rehome_task. cbn [group_of moved]. apply Nt. apply (tasks_in m x0 W). eapply in_without_in. exact Hx. }
    rewrite (filter_without_out _ (tasks m) j u Hj) by (rewrite Gu; exact Ngk).
    rewrite map_id_in; [apply Permutation_refl |].
    intros x0 Hx. apply filter_In in Hx as [_ Hx]. apply rehome_task_same. intro E. rewrite E, Ngk in Hx. discriminate.
  - rewrite Ew, Dw, Kw. unfold unwaited. rewrite !filter_app. apply Permutation_app_head.
    rewrite (filter_map_swap _ (rehome_waiter k u0) (awaiting m)).
    rewrite (filter_map_swap _ (rehome_waiter k u0)). rewrite (filter_map_swap _ (rehome_waiter k u0)).
    rewrite !filter_filter_and.
    assert (Rf : forall e, fst (fst (rehome_waiter k u0 e)) = fst (fst e)) by (intros [[a0 k0] t0]; reflexivity).
    match goal with |- Permutation (map _ (filter ?P _)) (filter ?P' _) =>
      transitivity (map (rehome_waiter k u0) (filter P' (awaiting m))) end.
    + apply Permutation_refl'. f_equal. apply filter_ext_in. intros [[a0 k0] t0] He. unfold rehome_waiter. cbn [fst snd].
      assert (Ft0 : found m (group_of t0)) by (apply (waiter_found m ((a0, k0), t0) T Wl Wp He)).
      replace (notin K c (group_of (rehome_task k u0 t0))) with (notin m c (group_of t0))
        by (unfold rehome_task; cbn [group_of moved]; symmetry; apply Nt, Ft0).
      destruct (same_path a0 k) eqn:Ek0.
      * apply same_path_true in Ek0. subst a0. destruct (same_path k c) eqn:Ec0; [apply same_path_true in Ec0; contradiction |]. cbn [negb orb andb].
        destruct (find_group m k) as [hk' |] eqn:Ek'; [| contradiction].
        rewrite (Wp k k0 t0 hk' He Ek'). assert (Ehk : hk' = hk) by congruence. subst hk'. fold u0. unfold notin. rewrite Wuc. reflexivity.
      * cbn [negb andb]. destruct (same_path a0 c); cbn [negb orb andb]; rewrite ?andb_true_r, ?andb_false_r; reflexivity.
    + rewrite map_id_in; [apply Permutation_refl |]. intros [[a0 k0] t0] He. apply filter_In in He as [He Pe]. unfold rehome_waiter.
      rewrite rehome_task_same; [reflexivity |]. intro E. cbn in Pe. rewrite E, Ngk in Pe.
      destruct (same_path a0 c); cbn in Pe; discriminate.
  - rewrite Ei, Di, Ki. apply Permutation_app_head. rewrite filter_map_swap.
    rewrite map_id_in.
    + apply Permutation_refl'. apply filter_ext_in. intros [[a0 s0] t0] He. unfold rehome_item. cbn [fst snd]. apply Nt.
      destruct G as [_ Gi]. apply (proj1 (Gi _ He)).
    + intros [[a0 s0] t0] He. apply filter_In in He as [He Pe]. unfold rehome_item in Pe |- *. cbn in Pe |- *.
      assert (Fa : found m a0) by (destruct G as [_ Gi]; apply (proj1 (Gi _ He))). rewrite Nt in Pe by exact Fa.
      unfold into. destruct (same_path a0 k) eqn:E; [apply same_path_true in E; rewrite E, Ngk in Pe; discriminate |].
      rewrite rehome_task_same; [reflexivity |]. pose proof (Sh _ He) as E2. cbn in E2. rewrite <- E2.
      intro E3. rewrite E3, same_path_refl in E. discriminate.
  - rewrite Ex, Dx, Kx. apply up_to_app; [apply up_to_refl, aside_alike_refl |].
    rewrite filter_filter_and.
    match goal with |- up_to _ (filter ?p ?l) (filter ?q ?l) => replace (filter p l) with (filter q l); [apply up_to_refl, aside_alike_refl |] end.
    apply filter_ext_in. intros e He. destruct (proj1 Al e He) as (h & Eh & Kt0).
    assert (Ne : trial_of e <> k) by (intro E; rewrite E, Hk in Eh; injection Eh as <-; rewrite Kh in Kt0; discriminate).
    destruct (same_path (trial_of e) k) eqn:E; [apply same_path_true in E; contradiction |]. cbn.
    unfold notin. rewrite Wi; [reflexivity | unfold found; rewrite Eh; discriminate | exact Ne].
  - rewrite Ev, Dv. unfold dropped_verdicts. rewrite Kv. unfold kind_of. rewrite Kf.
    destruct (same_path c k) eqn:E1; [apply same_path_true in E1; contradiction |].
    destruct (same_path c u0) eqn:E2.
    + apply same_path_true in E2. subst c. rewrite Hu. apply Permutation_refl.
    + destruct (find_group m c); apply Permutation_refl.
  - intro y. rewrite (find_group_drop_all K c w r y AK NmK), (find_group_drop_all m c w r y A Nm), Bk.
    destruct (List.find (fun h => same_path (gid h) y) (back_groups (back_of m c))) as [h |]; [apply opt_alike_refl |].
    rewrite Kf. destruct (same_path y k) eqn:E1.
    + apply same_path_true in E1. subst y. destruct (find_group m k); [| exact Logic.I]. rewrite Ngk. exact Logic.I.
    + destruct (same_path y u0) eqn:E2.
      * apply same_path_true in E2. subst y. unfold notin. rewrite (Wi u0 Fu Nuk), Wuc, Hu. cbn. exact Logic.I.
      * destruct (find_group m y) as [hy |] eqn:Ey; [| exact Logic.I]. cbn [option_map].
        assert (Fy : found m y) by (unfold found; rewrite Ey; discriminate).
        assert (Nyk : y <> k) by (intro E; rewrite E, same_path_refl in E1; discriminate).
        pose proof (Nt y Fy) as Ny. unfold into in Ny. rewrite E1 in Ny. rewrite Ny.
        destruct (notin m c y) eqn:Nc'; [| exact Logic.I].
        rewrite reup_same; [apply opt_alike_refl |].
        intro E. pose proof Ey as Ey'. apply find_group_some in Ey' as [Iny Gy].
        assert (Uy : up_of m y = k) by (unfold up_of; rewrite Ey; exact E).
        assert (Ny0 : y <> []).
        { intro E0. rewrite E0 in Uy. pose proof T as (_ & Ur & _). rewrite Ur in Uy. apply Nk. symmetry. exact Uy. }
        assert (Wyk : within m y k = true) by (rewrite (within_step m y k T Fy Ny0), Uy, within_refl, orb_true_r; reflexivity).
        unfold notin in Nc'. rewrite (within_trans m y k c T Fy Wyk Wkc) in Nc'. discriminate.
Qed.

(* The group around a round kept, where a simple step changes it alike
   before the keep and after it: it tells nothing the round holds. *)
Lemma kept_at_name_alike gn kc hu hk LA L :
  (forall f, find LA f = merged f (find (layer (at_name gn kc hu)) f) (find (layer hk) f)) ->
  (forall f, find L f = merged f (find (layer hu) f) (find (layer hk) f)) ->
  (forall c0 x0, kc = gTold c0 x0 -> gn = gid hu -> find (layer hk) c0 = None) ->
  opt_alike (Some (Group (gid (at_name gn kc hu)) (up (at_name gn kc hu)) (kind (at_name gn kc hu)) LA (made hk ++ made (at_name gn kc hu))
                         (main (at_name gn kc hu)) (ends (at_name gn kc hu))))
            (Some (at_name gn kc (Group (gid hu) (up hu) (kind hu) L (made hk ++ made hu) (main hu) (ends hu)))).
Proof.
  intros FLA FL Lc. unfold at_name. cbn [gid].
  destruct (same_path (gid hu) gn) eqn:Eg.
  -- apply same_path_true in Eg. destruct kc as [| n0 | c0 x0 | r0 p0]; cbn.
     ++ unfold group_alike, layer_alike. cbn. repeat split; try reflexivity; try tauto. intro f. rewrite FLA, FL. unfold at_name. rewrite ?Eg, ?same_path_refl. reflexivity.
     ++ unfold group_alike, layer_alike. cbn. repeat split; try reflexivity.
        ** intro f. rewrite FLA, FL. unfold at_name. rewrite ?Eg, ?same_path_refl. reflexivity.
        ** intro Hc. rewrite in_app_iff in Hc. simpl in Hc |- *. rewrite in_app_iff. tauto.
        ** intro Hc. simpl in Hc. rewrite in_app_iff in Hc |- *. simpl. tauto.
     ++ unfold group_alike, layer_alike. cbn. repeat split; try reflexivity; try tauto.
        intro f. rewrite FLA, FL. unfold at_name. rewrite ?Eg, ?same_path_refl. cbn. destruct (Nat.eqb f c0) eqn:Ef; [| reflexivity].
        apply Nat.eqb_eq in Ef. subst f.
        rewrite (Lc c0 x0 eq_refl (eq_sym Eg)). reflexivity.
     ++ unfold group_alike, layer_alike. cbn. repeat split; try reflexivity; try tauto. intro f. rewrite FLA, FL. unfold at_name. rewrite ?Eg, ?same_path_refl. reflexivity.
  -- unfold group_alike, layer_alike. cbn. repeat split; try reflexivity; try tauto. intro f. rewrite FLA, FL. unfold at_name. rewrite ?Eg, ?same_path_refl. reflexivity.
Qed.

(* A simple step of a task outside a round, and the round kept whole. *)
Lemma simple_kept_alike m j u ts gn kc gn' kc' ng nw ni jk uk k p v hk hu q key xa s jk1 j2 :
  let mS := do_edit m j (Simple ts gn kc ng nw ni) in let mK := do_edit m jk (Kept k (Ok v) p v) in
  wf improve m -> wf improve mS -> wf improve mK ->
  nth_error (tasks m) j = Some u -> simple_from m u ts gn kc ng nw ni ->
  find_group m k = Some hk -> kind hk = Round q key xa s -> k <> [] -> find_group m (up hk) = Some hu -> within m (group_of u) k = false ->
  j <> jk -> nth_error (tasks m) jk = Some uk -> group_of uk = k -> nth_error (tasks mS) jk1 = Some uk ->
  (forall f w0, find (layer hk) f = Some w0 -> joins_well (answered m jk k (Ok v) p) (up hk) hu f w0) ->
  (forall f w0, find (layer hk) f = Some w0 -> joins_well (answered mS jk1 k (Ok v) p) (up hk) (at_name gn kc hu) f w0) ->
  (forall h0, gid h0 <> up hk -> at_name gn' kc' h0 = at_name gn kc h0) ->
  (forall LA L, (forall f, find LA f = merged f (find (layer (at_name gn kc hu)) f) (find (layer hk) f)) ->
                (forall f, find L f = merged f (find (layer hu) f) (find (layer hk) f)) ->
     opt_alike (Some (Group (gid (at_name gn kc hu)) (up (at_name gn kc hu)) (kind (at_name gn kc hu)) LA (made hk ++ made (at_name gn kc hu))
                            (main (at_name gn kc hu)) (ends (at_name gn kc hu))))
               (Some (at_name gn' kc' (Group (gid hu) (up hu) (kind hu) L (made hk ++ made hu) (main hu) (ends hu))))) ->
  names_once (do_edit mS jk1 (Kept k (Ok v) p v)) -> names_once (do_edit mK j2 (Simple ts gn' kc' ng nw ni)) -> nth_error (tasks mK) j2 = Some u ->
  alike (do_edit mS jk1 (Kept k (Ok v) p v)) (do_edit mK j2 (Simple ts gn' kc' ng nw ni)).
Proof.
  intros mS mK W WS WK Hj Sf Hk Kh Nk Hu Ou Njk Hjk Guk Hjk1 AW AWS Hoth Hu0 NA NB Hj2.
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _).
  pose proof WS as (TS & NmS & _).
  pose proof (simple_fresh m u ts gn kc ng nw ni Sf) as Fr.
  pose proof Sf as (Sts & Sng & Snw & Sk & _ & Stold & _ & Sni).
  assert (Hun : In u (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Fu : found m (group_of u)) by (apply (tasks_in m u W Hun)).
  pose proof Hk as Hk'. apply find_group_some in Hk' as [Hink Gk].
  assert (Fk : found m k) by (unfold found; congruence).
  assert (Nuk : group_of u <> k) by (intro E; rewrite E, within_refl in Ou; discriminate).
  assert (Ngk : forall h, ng = [h] -> gid h <> k).
  { intros h Eh E. destruct Sng as [E0 | [h' [E0 [_ Fh]]]]; [rewrite E0 in Eh; discriminate |]. rewrite E0 in Eh. injection Eh as <-.
    apply Fk. rewrite <- E. exact Fh. }
  assert (Gk' : gn = group_of u \/ kc = gNone) by (destruct Sk as [E | E]; [right; exact E | left; exact E]).
  assert (HkS : find_group mS k = Some hk).
  { unfold mS. rewrite (find_group_simple_old m j ts gn kc ng nw ni k Fr Fk), Hk. cbn. unfold at_name.
    destruct (same_path (gid hk) gn) eqn:E; [| reflexivity]. apply same_path_true in E. rewrite Gk in E.
    destruct Gk' as [Eg | Ek]; [subst gn; exfalso; apply Nuk; symmetry; exact E | subst kc; reflexivity]. }
  assert (Fu' : found m (up hk)) by (unfold found; congruence).
  assert (HuS : find_group mS (up hk) = Some (at_name gn kc hu))
    by (unfold mS; rewrite (find_group_simple_old m j ts gn kc ng nw ni (up hk) Fr Fu'), Hu; reflexivity).
  pose proof (wf_keepable m W) as Kp. pose proof (wf_keepable mS WS) as KpS.
  destruct (kept_fields mS jk1 k (Ok v) p v hk (at_name gn kc hu) q key xa s KpS HkS Kh Nk HuS AWS) as (At & Aw & Ai & Ax & Av & LA & FLA & Af).
  destruct (kept_fields m jk k (Ok v) p v hk hu q key xa s Kp Hk Kh Nk Hu AW) as (Kt & Kw & Ki & Kx & Kv & L0 & FL & Kf). fold mK in Kt, Kw, Ki, Kx, Kv, Kf.
  assert (Rts : map (rehome_task k (up hk)) ts = ts).
  { apply map_id_in. intros w Hw. apply rehome_task_same. destruct (Sts w Hw) as [E | (h & E & Ew)]; rewrite ?E, ?Ew; [exact Nuk | apply Ngk; exact E]. }
  assert (Rnw : map (rehome_waiter k (up hk)) nw = nw).
  { apply map_id_in. intros [[a0 k0] w0] He. unfold rehome_waiter. rewrite rehome_task_same; [reflexivity |].
    destruct (Snw _ He) as [E _]. simpl in E. rewrite E. exact Nuk. }
  assert (Fnw : forall e, In e nw -> same_path (fst (fst e)) k = false).
  { intros e He. destruct (Snw e He) as [_ (h & Eh & Ef)]. rewrite Ef. destruct (same_path (gid h) k) eqn:E; [| reflexivity].
    apply same_path_true in E. exfalso. exact (Ngk h Eh E). }
  assert (Rni : map (rehome_item k (up hk)) ni = ni).
  { apply map_id_in. intros [[a0 s0] w0] He. destruct (Sni _ He) as [E1 E2]. simpl in E1, E2. unfold rehome_item, into.
    rewrite E1. destruct (same_path (group_of u) k) eqn:E; [apply same_path_true in E; contradiction |].
    rewrite rehome_task_same; [reflexivity | rewrite E2; exact Nuk]. }
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite At. change (tasks (do_edit mK j2 (Simple ts gn' kc' ng nw ni))) with (ts ++ without j2 (tasks mK)). rewrite Kt.
    change (awaiting mS) with (nw ++ awaiting m). rewrite woken_app by exact Fnw.
    assert (Huk : In uk (without j (tasks m))) by (apply (in_without (tasks m) j jk); [congruence | exact Hjk]).
    apply In_nth_error in Huk as [jk' Hjk'].
    set (Rest := without jk' (without j (tasks m))).
    assert (Pa : Permutation (without jk1 (ts ++ without j (tasks m))) (ts ++ Rest)).
    { change (ts ++ without j (tasks m)) with (tasks mS). apply (without_of_perm _ _ jk1 uk Hjk1). change (tasks mS) with (ts ++ without j (tasks m)).
      eapply Permutation_trans; [apply Permutation_app_head, (without_perm _ jk' uk Hjk') | apply Permutation_sym, Permutation_middle]. }
    assert (Pj : Permutation (without jk (tasks m)) (u :: Rest)).
    { apply (without_of_perm _ _ jk uk Hjk). eapply Permutation_trans; [apply (without_perm _ j u Hj) |].
      eapply Permutation_trans; [apply perm_skip, (without_perm _ jk' uk Hjk') | apply perm_swap]. }
    assert (Pb : Permutation (without j2 (woken (awaiting m) k (Ok v) None ++ map (rehome_task k (up hk)) (without jk (tasks m))))
                             (woken (awaiting m) k (Ok v) None ++ map (rehome_task k (up hk)) Rest)).
    { rewrite <- Kt. apply (without_of_perm _ _ j2 u Hj2). rewrite Kt.
      eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, Pj |]. cbn [map].
      rewrite (rehome_task_same k (up hk) u Nuk). apply Permutation_sym, Permutation_middle. }
    eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, Pa |].
    eapply Permutation_trans; [| apply Permutation_app_head, Permutation_sym, Pb].
    rewrite map_app, Rts. apply Permutation_app_swap_app.
  - rewrite Aw. change (awaiting (do_edit mK j2 (Simple ts gn' kc' ng nw ni))) with (nw ++ awaiting mK). rewrite Kw.
    change (awaiting mS) with (nw ++ awaiting m). unfold unwaited. rewrite map_app, filter_app, Rnw.
    rewrite (filter_none_true _ nw) by (intros e He; rewrite (Fnw e He); reflexivity). apply Permutation_refl.
  - rewrite Ai. change (items (do_edit mK j2 (Simple ts gn' kc' ng nw ni))) with (ni ++ items mK). rewrite Ki.
    change (items mS) with (ni ++ items m). rewrite map_app, Rni. apply Permutation_refl.
  - rewrite Ax. change (aside (do_edit mK j2 (Simple ts gn' kc' ng nw ni))) with (aside mK). rewrite Kx. apply up_to_refl, aside_alike_refl.
  - rewrite Av. change (verdicts (do_edit mK j2 (Simple ts gn' kc' ng nw ni))) with (verdicts mK). rewrite Kv. apply Permutation_refl.
  - intro x. rewrite Af. unfold mS. rewrite find_group_simple. rewrite find_group_simple. rewrite Kf.
    destruct (List.find (fun h => same_path (gid h) x) ng) as [h |] eqn:Eng.
    + apply find_some in Eng as [Hh Ex0]. apply same_path_true in Ex0. subst x.
      assert (Eh : ng = [h]) by (destruct Sng as [E0 | [h' [E0 _]]]; [rewrite E0 in Hh; contradiction | rewrite E0 in Hh |- *; destruct Hh as [<- | []]; reflexivity]).
      destruct (same_path (gid h) k) eqn:E1; [apply same_path_true in E1; exfalso; exact (Ngk h Eh E1) |].
      destruct (same_path (gid h) (up hk)) eqn:E2.
      * apply same_path_true in E2. exfalso. assert (Fh : find_group m (gid h) = None) by (apply Fr; rewrite Eh; left; reflexivity).
        rewrite E2 in Fh. congruence.
      * cbn [option_map]. rewrite reup_same; [apply opt_alike_refl |].
        destruct Sng as [E0 | [h' [E0 [Hu' _]]]]; [rewrite E0 in Eh; discriminate |]. rewrite E0 in Eh. injection Eh as <-. rewrite Hu'. exact Nuk.
    + destruct (same_path x k) eqn:E1; [exact Logic.I |]. destruct (same_path x (up hk)) eqn:E2.
      * cbn [option_map]. apply Hu0; [exact FLA | exact FL].
      * destruct (find_group m x) as [hx |] eqn:Ex; [| exact Logic.I]. cbn [option_map].
        apply find_group_some in Ex as [_ Gx]. rewrite Hoth by (unfold reup; cbn; rewrite Gx; intro E0; rewrite E0, same_path_refl in E2; discriminate).
        rewrite reup_at_name. apply opt_alike_refl.
Qed.


(* A simple edit changes a layer only at what it tells. *)
Lemma simple_layer_same gn k h f : (forall c x, k = gTold c x -> f <> c) -> find (layer (at_name gn k h)) f = find (layer h) f.
Proof.
  intro N. unfold at_name. destruct (same_path (gid h) gn); [| reflexivity].
  destruct k as [| n | c x | r p]; cbn; try reflexivity.
  destruct (Nat.eqb f c) eqn:E; [apply Nat.eqb_eq in E; exfalso; exact (N c x eq_refl E) | reflexivity].
Qed.






Lemma same_path_ne a b : a <> b -> same_path a b = false.
Proof. intro N. destruct (same_path a b) eqn:E; [apply same_path_true in E; contradiction | reflexivity]. Qed.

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

(* Two values joined into a third in either order give one value. *)
Lemma merged_comm c o a w :
  (forall o' a', o = Some o' -> a = Some a' -> improve c o' a' <> None) -> (forall o' w', o = Some o' -> w = Some w' -> improve c o' w' <> None) ->
  merged c (merged c o a) w = merged c (merged c o w) a.
Proof.
  intros N1 N2. unfold DiamondGroups.merged. pose proof laws as (_ & Cm & As).
  destruct a as [v |]; [| destruct w; [destruct o; reflexivity | reflexivity]].
  destruct o as [o' |], w as [w' |]; cbn.
  - specialize (N1 o' v eq_refl eq_refl). specialize (N2 o' w' eq_refl eq_refl).
    destruct (improve c o' v) as [x |] eqn:Ea; [| contradiction]. destruct (improve c o' w') as [y |] eqn:Eb; [| contradiction].
    pose proof (As c o' v w') as A1. pose proof (As c o' w' v) as A2. rewrite Ea in A1. rewrite Eb in A2. rewrite A1, A2, Cm. reflexivity.
  - destruct (improve c o' v); reflexivity.
  - apply Cm.
  - reflexivity.
Qed.

(* A tell that goes through changes its own group's layer at the fact
   alone, to the join of what it held and what it tells. *)
Lemma tell_at_name m t c v ts0 ts gn k ng nw ni h0 :
  resolve m t (eTell c v ts0) = Simple ts gn k ng nw ni ->
  (gid h0 <> group_of t -> at_name gn k h0 = h0) /\
  (gid h0 = group_of t -> find (layer_of m (group_of t)) c = find (layer h0) c ->
   exists l, at_name gn k h0 = Group (gid h0) (up h0) (kind h0) l (made h0) (main h0) (ends h0) /\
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


(* A round kept wakes no waiter of another group but its own. *)
Lemma woken_kept m j g r p v h hu q key x s g' r' a :
  keepable m -> find_group m g = Some h -> kind h = Round q key x s -> g <> [] -> find_group m (up h) = Some hu ->
  (forall f w, find (layer h) f = Some w -> joins_well (answered m j g r p) (up h) hu f w) ->
  found m g' -> g' <> g -> up_of m g' <> g ->
  woken (awaiting (do_edit m j (Kept g r p v))) g' r' a = woken (awaiting m) g' r' a.
Proof.
  intros Kp Hg Kh Ng Hu AW Fg Ngk Ug. pose proof Kp as (T & Nm & Wp & Wl & _).
  destruct (kept_fields m j g r p v h hu q key x s Kp Hg Kh Ng Hu AW) as (_ & Kw & _). rewrite Kw.
  unfold woken, unwaited. rewrite find_filter_keep_in.
  - rewrite find_rehome_waiters. destruct (List.find (fun e => same_path (fst (fst e)) g') (awaiting m)) as [[[a0 k0] t0] |] eqn:Ef; [| reflexivity].
    simpl. apply find_some in Ef as [He Ea]. simpl in Ea. apply same_path_true in Ea. subst a0.
    destruct (find_group m g') as [hg |] eqn:Eg; [| contradiction].
    assert (Gt0 : group_of t0 = up_of m g') by (rewrite (Wp g' k0 t0 hg He Eg); unfold up_of; rewrite Eg; reflexivity).
    unfold into. rewrite Gt0. destruct (same_path (up_of m g') g) eqn:E; [apply same_path_true in E; contradiction | reflexivity].
  - intros e _ Ee. apply same_path_true in Ee. rewrite Ee. destruct (same_path g' g) eqn:E; [apply same_path_true in E; contradiction | reflexivity].
Qed.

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
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _).
  pose proof W1 as (T1 & Nm1 & _). pose proof W2 as (T2 & Nm2 & _).
  pose proof (wf_keepable m W) as Kp. pose proof (wf_keepable K1 W1) as Kp1. pose proof (wf_keepable K2 W2) as Kp2.
  pose proof H1 as H1'. apply find_group_some in H1' as [In1 G1]. pose proof H2 as H2'. apply find_group_some in H2' as [In2 G2].
  assert (F1 : found m k1) by (unfold found; congruence). assert (F2 : found m k2) by (unfold found; congruence).
  assert (E1 : up_of m k1 = up hk1) by (unfold up_of; rewrite H1; reflexivity).
  assert (E2 : up_of m k2 = up hk2) by (unfold up_of; rewrite H2; reflexivity).
  assert (N12 : k1 <> k2) by (intro E; rewrite E, within_refl in O21; discriminate).
  assert (U12 : up hk1 <> k2) by (intro E; rewrite (within_step m k1 k2 T F1 N1), E1, E, within_refl, orb_true_r in O12; discriminate).
  assert (U21 : up hk2 <> k1) by (intro E; rewrite (within_step m k2 k1 T F2 N2), E2, E, within_refl, orb_true_r in O21; discriminate).
  destruct (kept_fields m i k1 (Ok v1) p1 v1 hk1 hu1 q1 key1 x1 s1 Kp H1 Kh1 N1 Hu1 AW1) as (K1t & K1w & K1i & K1x & K1v & L1 & FL1 & K1f).
  fold K1 in K1t, K1w, K1i, K1x, K1v, K1f.
  destruct (kept_fields m j k2 (Ok v2) p2 v2 hk2 hu2 q2 key2 x2 s2 Kp H2 Kh2 N2 Hu2 AW2) as (K2t & K2w & K2i & K2x & K2v & L2 & FL2 & K2f).
  fold K2 in K2t, K2w, K2i, K2x, K2v, K2f.
  assert (H1b : find_group K2 k1 = Some hk1).
  { rewrite K2f. destruct (same_path k1 k2) eqn:E; [apply same_path_true in E; contradiction |].
    destruct (same_path k1 (up hk2)) eqn:E'; [apply same_path_true in E'; congruence |]. rewrite H1. cbn. rewrite reup_same; [reflexivity | exact U12]. }
  assert (H2b : find_group K1 k2 = Some hk2).
  { rewrite K1f. destruct (same_path k2 k1) eqn:E; [apply same_path_true in E; congruence |].
    destruct (same_path k2 (up hk1)) eqn:E'; [apply same_path_true in E'; congruence |]. rewrite H2. cbn. rewrite reup_same; [reflexivity | exact U21]. }
  assert (Uu1 : up hu1 <> k2).
  { intro E. assert (Fu1 : found m (up hk1)) by (unfold found; congruence).
    destruct (list_eq_dec Nat.eq_dec (up hk1) []) as [E0 | N0].
    - pose proof T as (_ & Ru & _). unfold up_of in Ru. rewrite <- E0, Hu1 in Ru. rewrite Ru, E0 in E. apply N2. symmetry. exact E.
    - rewrite (within_step m k1 k2 T F1 N1), E1, (within_step m (up hk1) k2 T Fu1 N0) in O12. unfold up_of in O12. rewrite Hu1, E, within_refl in O12.
      rewrite !orb_true_r in O12. discriminate. }
  assert (Uu2 : up hu2 <> k1).
  { intro E. assert (Fu2 : found m (up hk2)) by (unfold found; congruence).
    destruct (list_eq_dec Nat.eq_dec (up hk2) []) as [E0 | N0].
    - pose proof T as (_ & Ru & _). unfold up_of in Ru. rewrite <- E0, Hu2 in Ru. rewrite Ru, E0 in E. apply N1. symmetry. exact E.
    - rewrite (within_step m k2 k1 T F2 N2), E2, (within_step m (up hk2) k1 T Fu2 N0) in O21. unfold up_of in O21. rewrite Hu2, E, within_refl in O21.
      rewrite !orb_true_r in O21. discriminate. }
  assert (Hu1b : find_group K2 (up hk1) = Some (if same_path (up hk1) (up hk2)
                                                then Group (gid hu2) (up hu2) (kind hu2) L2 (made hk2 ++ made hu2) (main hu2) (ends hu2) else hu1)).
  { rewrite K2f. destruct (same_path (up hk1) k2) eqn:E; [apply same_path_true in E; contradiction |].
    destruct (same_path (up hk1) (up hk2)) eqn:E'; [reflexivity |]. rewrite Hu1. cbn. rewrite reup_same; [reflexivity | exact Uu1]. }
  assert (Hu2b : find_group K1 (up hk2) = Some (if same_path (up hk2) (up hk1)
                                                then Group (gid hu1) (up hu1) (kind hu1) L1 (made hk1 ++ made hu1) (main hu1) (ends hu1) else hu2)).
  { rewrite K1f. destruct (same_path (up hk2) k1) eqn:E; [apply same_path_true in E; contradiction |].
    destruct (same_path (up hk2) (up hk1)) eqn:E'; [reflexivity |]. rewrite Hu2. cbn. rewrite reup_same; [reflexivity | exact Uu2]. }
  destruct (kept_fields K2 i2 k1 (Ok v1) p1 v1 hk1 _ q1 key1 x1 s1 Kp2 H1b Kh1 N1 Hu1b (fun f w => AW1b _ f w Hu1b)) as (At & Aw & Ai & Ax & Av & LA & FLA & Af).
  destruct (kept_fields K1 j1 k2 (Ok v2) p2 v2 hk2 _ q2 key2 x2 s2 Kp1 H2b Kh2 N2 Hu2b (fun f w => AW2b _ f w Hu2b)) as (Bt & Bw & Bi & Bx & Bv & LB & FLB & Bf).
  assert (W1k : woken (awaiting K2) k1 (Ok v1) None = woken (awaiting m) k1 (Ok v1) None)
    by (apply (woken_kept m j k2 (Ok v2) p2 v2 hk2 hu2 q2 key2 x2 s2 k1 (Ok v1) None Kp H2 Kh2 N2 Hu2 AW2 F1 N12); rewrite E1; exact U12).
  assert (W2k : woken (awaiting K1) k2 (Ok v2) None = woken (awaiting m) k2 (Ok v2) None)
    by (apply (woken_kept m i k1 (Ok v1) p1 v1 hk1 hu1 q1 key1 x1 s1 k2 (Ok v2) None Kp H1 Kh1 N1 Hu1 AW1 F2 (fun E => N12 (eq_sym E))); rewrite E2; exact U21).
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite At, Bt, W1k, W2k, K2t, K1t.
    assert (Hu' : In u (without i (tasks m))) by (apply (in_without (tasks m) i j); [exact Nij | exact Hj]).
    apply In_nth_error in Hu' as [a Ha].
    set (Rest := without a (without i (tasks m))).
    assert (Pi : Permutation (without i (tasks m)) (u :: Rest)) by (apply without_perm; exact Ha).
    assert (Pj : Permutation (without j (tasks m)) (t :: Rest)).
    { apply (without_of_perm _ _ j u Hj). eapply Permutation_trans; [apply (without_perm _ i t Hi) |].
      eapply Permutation_trans; [apply perm_skip, Pi | apply perm_swap]. }
    assert (Rt1 : rehome_task k2 (up hk2) t = t) by (apply rehome_task_same; rewrite Gt; exact N12).
    assert (Ru2 : rehome_task k1 (up hk1) u = u) by (apply rehome_task_same; rewrite Gu; intro E; apply N12; symmetry; exact E).
    set (Wa := woken (awaiting m) k1 (Ok v1) None) in *. set (Wb := woken (awaiting m) k2 (Ok v2) None) in *.
    assert (PA : Permutation (without i2 (Wb ++ map (rehome_task k2 (up hk2)) (without j (tasks m)))) (Wb ++ map (rehome_task k2 (up hk2)) Rest)).
    { rewrite <- K2t. apply (without_of_perm _ _ i2 t Hi2). rewrite K2t.
      eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, Pj |]. cbn [map]. rewrite Rt1. apply Permutation_sym, Permutation_middle. }
    assert (PB : Permutation (without j1 (Wa ++ map (rehome_task k1 (up hk1)) (without i (tasks m)))) (Wa ++ map (rehome_task k1 (up hk1)) Rest)).
    { rewrite <- K1t. apply (without_of_perm _ _ j1 u Hj1). rewrite K1t.
      eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, Pi |]. cbn [map]. rewrite Ru2. apply Permutation_sym, Permutation_middle. }
    eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, PA |].
    eapply Permutation_trans; [| apply Permutation_app_head, Permutation_map, Permutation_sym, PB].
    rewrite !map_app.
    rewrite (map_id_in (rehome_task k1 (up hk1)) Wb).
    2: { intros y Hy. apply rehome_task_same. rewrite (woken_group m k2 (Ok v2) None y Wp Hy F2), E2. exact U21. }
    rewrite (map_id_in (rehome_task k2 (up hk2)) Wa).
    2: { intros y Hy. apply rehome_task_same. rewrite (woken_group m k1 (Ok v1) None y Wp Hy F1), E1. exact U12. }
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
  - intro x. rewrite Af, Bf, K2f, K1f.
    destruct (same_path x k1) eqn:Ek1.
    + apply same_path_true in Ek1. subst x. destruct (same_path k1 k2) eqn:E; [apply same_path_true in E; contradiction |].
      destruct (same_path k1 (up hk2)) eqn:E'; [apply same_path_true in E'; congruence |]. exact Logic.I.
    + destruct (same_path x k2) eqn:Ek2.
      * apply same_path_true in Ek2. subst x. destruct (same_path k2 (up hk1)) eqn:E'; [apply same_path_true in E'; congruence |]. exact Logic.I.
      * destruct (same_path x (up hk1)) eqn:Eu1, (same_path x (up hk2)) eqn:Eu2.
        -- apply same_path_true in Eu1, Eu2. assert (Eu : up hk1 = up hk2) by congruence.
           assert (Ehu : hu1 = hu2) by (rewrite Eu, Hu2 in Hu1; injection Hu1 as ->; reflexivity). subst hu2.
           rewrite Eu, same_path_refl. cbn. unfold group_alike, layer_alike. cbn. repeat split; try reflexivity.
           ++ intro f. rewrite FLA, FLB. rewrite ?Eu, ?same_path_refl. cbn. rewrite FL2, FL1.
              apply merged_comm; intros o' a' Eo Ea;
                first [ (pose proof (proj2 (AW1 f a' Ea)) as J; rewrite Eo in J; exact J)
                      | (pose proof (proj2 (AW2 f a' Ea)) as J; rewrite Eo in J; exact J) ].
           ++ intro Hc. rewrite !in_app_iff in Hc |- *. tauto.
           ++ intro Hc. rewrite !in_app_iff in Hc |- *. tauto.
        -- apply same_path_true in Eu1. subst x. cbn.
           destruct (same_path (up hk1) (up hk2)) eqn:E; [try discriminate; rewrite E in Eu2; discriminate |].
           rewrite reup_same by exact Uu1. unfold group_alike, layer_alike. cbn. repeat split; try reflexivity; try tauto.
           intro f. rewrite FLA, FL1. reflexivity.
        -- apply same_path_true in Eu2. subst x. cbn.
           destruct (same_path (up hk2) (up hk1)) eqn:E; [try discriminate; rewrite E in Eu1; discriminate |].
           rewrite reup_same by exact Uu2. unfold group_alike, layer_alike. cbn. repeat split; try reflexivity; try tauto.
           intro f. rewrite FLB, FL2. reflexivity.
        -- destruct (find_group m x) as [h |]; [cbn [option_map]; rewrite reup_comm by congruence; apply opt_alike_refl | exact Logic.I].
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
  wf improve m -> wf improve K -> still_beside_trials improve final cells_of rule declare m -> tries m -> tries K ->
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
  assert (Hu0K : find_group K u0 = Some (Group (gid hu) (up hu) (kind hu) L (made h ++ made hu) (main hu) (ends hu)))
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
  destruct (kept_fields m i k (Ok v) p v hk hu q key x s Kp Hk Kh Nk Hu AW) as (Kt & Kw & Ki & Kx & Kv & L & FL & Kf). fold K in Kt, Kw, Ki, Kx, Kv, Kf.
  assert (AWc : forall f w, find (layer hk) f = Some w -> joins_well (answered (chose m j0 e) i' k (Ok v) p) (up hk) hu f w).
  { intros f w H. rewrite joins_well_answered. pose proof (AW f w H) as J. rewrite joins_well_answered in J.
    apply (proj2 (joins_same_groups m (chose m j0 e) (up hk) hu f w eq_refl)), J. }
  destruct (kept_fields (chose m j0 e) i' k (Ok v) p v hk hu q key x s (keepable_chose improve m j0 e Kp) Hk Kh Nk Hu AWc)
    as (Ct & Cw & Ci & Cx & Cv & L' & FL' & Cf).
  assert (Re : rehome_item k (up hk) e = e).
  { destruct e as [[a sx] t]. cbn in *. unfold rehome_item, into. destruct (same_path a k) eqn:E; [apply same_path_true in E; contradiction |].
    rewrite rehome_task_same by exact E2. reflexivity. }
  apply alike_by_find; [exact N1 | exact N2 | | | | | |].
  - unfold chose at 1. cbn [tasks with_items with_tasks]. rewrite Kt, Ct.
    assert (P : Permutation (without i' (tasks (chose m j0 e))) (snd e :: without i (tasks m))).
    { apply (without_of_perm _ _ i' u Hi'). cbn [chose tasks with_items with_tasks].
      eapply Permutation_trans; [apply perm_skip, (without_perm _ i u Hi) | apply perm_swap]. }
    eapply Permutation_trans; [| apply Permutation_app_head, Permutation_map, Permutation_sym, P]. cbn [map].
    rewrite (rehome_task_same k (up hk) (snd e) E2). apply Permutation_middle.
  - unfold chose at 1. cbn [awaiting with_items with_tasks]. rewrite Kw, Cw. apply Permutation_refl.
  - unfold chose at 1. cbn [items with_items with_tasks]. rewrite Ki, Ci. change (items (chose m j0 e)) with (without j0 (items m)).
    apply (without_of_perm _ _ j1 e); [rewrite <- Ki; exact Hj1 |].
    apply Permutation_trans with (map (rehome_item k (up hk)) (e :: without j0 (items m))).
    + apply Permutation_map. apply without_perm. exact Hj0.
    + cbn. rewrite Re. apply Permutation_refl.
  - unfold chose at 1. cbn [aside with_items with_tasks]. rewrite Kx, Cx. apply up_to_refl, aside_alike_refl.
  - unfold chose at 1. cbn [verdicts with_items with_tasks]. rewrite Kv, Cv. apply Permutation_refl.
  - intro y. unfold chose at 1. change (find_group (with_items (with_tasks K (snd e :: tasks K)) (without j1 (items K))) y)
      with (find_group K y). rewrite Kf, Cf.
    destruct (same_path y k); [exact Logic.I |]. destruct (same_path y (up hk)).
    + cbn. unfold group_alike, layer_alike. cbn. repeat split; try reflexivity; try tauto. intro f. rewrite FL, FL'. reflexivity.
    + apply opt_alike_refl.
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

(* A round started again beside a round apart from it kept as its rule
   answers. *)
Lemma again_kept_alike m k q key y st i u g p v hg hu qg keyg xg sg i' :
  let mA := again m k q key y st in let mK := do_edit m i (Kept g (Ok v) p v) in
  wf improve m -> wf improve mA -> wf improve mK -> k <> [] -> found m k ->
  nth_error (tasks m) i = Some u -> group_of u = g -> nth_error (tasks mA) i' = Some u ->
  find_group m g = Some hg -> kind hg = Round qg keyg xg sg -> g <> [] -> find_group m (up hg) = Some hu ->
  (forall f w, find (layer hg) f = Some w -> joins_well (answered m i g (Ok v) p) (up hg) hu f w) ->
  within m g k = false -> within m k g = false ->
  names_once (again mK k q key y st) -> names_once (do_edit mA i' (Kept g (Ok v) p v)) ->
  alike (again mK k q key y st) (do_edit mA i' (Kept g (Ok v) p v)).
Proof.
  intros mA mK W WA WK Nk Fk Hi Gu Hi' Hg Kh Ng Hu AW Ogk Okg NL NR.
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _).
  pose proof WA as (TA & NmA & _). pose proof WK as (TK & NmK & _).
  pose proof (wf_keepable m W) as Kp. pose proof (wf_keepable mA WA) as KpA.
  set (u0 := up hg) in *.
  pose proof Hg as Hg'. apply find_group_some in Hg' as [Ing Gg].
  assert (Fg : found m g) by (unfold found; congruence).
  assert (Eu : up_of m g = u0) by (unfold up_of; rewrite Hg; reflexivity).
  assert (Fu : found m u0) by (unfold found; congruence).
  assert (Ouk : within m u0 k = false) by (rewrite <- Eu; apply up_outside; assumption).
  assert (Nug : u0 <> g).
  { intro E. pose proof (up_not_within m g T Fg Ng) as Nw. rewrite Eu, E, within_refl in Nw. discriminate. }
  assert (Nkg : k <> g) by (intro E; rewrite E, within_refl in Okg; discriminate).
  assert (Nku : k <> u0) by (intro E; rewrite <- E, within_refl in Ouk; discriminate).
  destruct (again_outside m k q key y st T TA Nk) as (Sm & Ch). fold mA in Sm, Ch.
  assert (HgA : find_group mA g = Some hg) by (rewrite Sm; assumption).
  assert (HuA : find_group mA u0 = Some hu) by (rewrite Sm; assumption).
  assert (AWA : forall f w, find (layer hg) f = Some w -> joins_well (answered mA i' g (Ok v) p) u0 hu f w).
  { intros f w H. rewrite joins_well_answered. pose proof (AW f w H) as J. rewrite joins_well_answered in J.
    assert (Fy : forall z, In z (chain m u0) -> find_group mA z = find_group m z).
    { intros z Hz. assert (Fz : found m z) by (apply (chain_found m u0 z T Fu Hz)). apply Sm; [exact Fz |].
      destruct (within m z k) eqn:E; [| reflexivity]. rewrite (within_trans m u0 z k T Fu (proj2 (within_iff m u0 z) Hz) E) in Ouk. discriminate. }
    apply (proj2 (joins_same_chain m mA u0 hu f w (Ch u0 Fu Ouk) Fy)), J. }
  destruct (kept_fields m i g (Ok v) p v hg hu qg keyg xg sg Kp Hg Kh Ng Hu AW) as (Kt & Kw & Ki & Kx & Kv & L & FL & Kf). fold mK u0 in Kt, Kw, Ki, Kx, Kv, Kf.
  destruct (kept_fields mA i' g (Ok v) p v hg hu qg keyg xg sg KpA HgA Kh Ng HuA AWA) as (Rt & Rw & Ri & Rx & Rv & L' & FL' & Rf). fold u0 in Rt, Rw, Ri, Rx, Rv, Rf.
  destruct (again_fields m k q key y st) as (At & Ag & Aw & Ai & Ax & Av). fold mA in At, Ag, Aw, Ai, Ax, Av.
  destruct (again_fields mK k q key y st) as (Lt & Lg & Lw & Li & Lx & Lv).
  assert (Nt : forall x, found m x -> x <> g -> notin mK k x = notin m k x)
    by (intros x Fx Nx; unfold notin, mK; rewrite (kept_within m i g (Ok v) p v hg hu qg keyg xg sg k x Kp Hg Kh Ng Hu AW TK Fk Nkg Fx Nx); reflexivity).
  assert (Nu' : notin mK k u0 = true) by (rewrite (Nt _ Fu Nug); unfold notin; rewrite Ouk; reflexivity).
  assert (Ng' : notin m k g = true) by (unfold notin; rewrite Ogk; reflexivity).
  assert (Ntk : forall z, found m z -> notin mK k (into g u0 z) = notin m k z).
  { intros z Fz. unfold into. destruct (same_path z g) eqn:E; [apply same_path_true in E; subst z; rewrite Nu', Ng'; reflexivity |].
    apply Nt; [exact Fz |]. intro E'. rewrite E', same_path_refl in E. discriminate. }
  assert (Wk : woken (awaiting mA) g (Ok v) None = woken (awaiting m) g (Ok v) None).
  { unfold woken. rewrite Aw, find_filter_true; [reflexivity |]. intros e He Es. apply orb_true_iff. right.
    unfold notin. rewrite (waiter_up m e g Wp He (proj1 (same_path_true _ _) Es) Fg), Eu, Ouk. reflexivity. }
  assert (Bk : rehome_task g u0 (begun_task k key y st) = begun_task k key y st) by (apply rehome_task_same; exact Nkg).
  apply alike_by_find; [exact NL | exact NR | | | | | |].
  - rewrite Lt, Kt, Rt, Wk. rewrite filter_app.
    rewrite (filter_none_true _ (woken _ _ _ _)).
    2: { intros x0 Hx. rewrite (woken_group m g (Ok v) None x0 Wp Hx Fg), Eu. exact Nu'. }
    rewrite filter_map_swap.
    rewrite (filter_ext_in (fun x0 => notin mK k (group_of (rehome_task g u0 x0))) (fun x0 => notin m k (group_of x0))).
    2: { intros x0 Hx. unfold rehome_task. cbn [group_of moved]. apply Ntk. apply (tasks_in m x0 W). eapply in_without_in. exact Hx. }
    (* the rest of the tasks, without the round's body *)
    set (P := fun x0 => notin m k (group_of x0)).
    assert (Pu : P u = true) by (unfold P; rewrite Gu; exact Ng').
    assert (PT : Permutation (filter P (tasks m)) (u :: filter P (without i (tasks m)))).
    { pose proof (Permutation_filter P _ _ (without_perm (tasks m) i u Hi)) as E. cbn in E. rewrite Pu in E. exact E. }
    assert (PA : Permutation (without i' (tasks mA)) (begun_task k key y st :: filter P (without i (tasks m)))).
    { apply (without_of_perm _ _ i' u Hi'). rewrite At. fold P.
      eapply Permutation_trans; [apply perm_skip, PT | apply perm_swap]. }
    eapply Permutation_trans; [| apply Permutation_app_head, Permutation_map, Permutation_sym, PA].
    cbn [map]. rewrite Bk. apply Permutation_middle.
  - rewrite Lw, Kw, Rw, Aw. unfold unwaited. rewrite !filter_map_swap, !filter_filter_and. apply Permutation_refl'. f_equal.
    apply filter_ext_in. intros [[a0 k0] w0] He. unfold rehome_waiter, rehome_task. cbn.
    rewrite Ntk by (apply (waiter_found m ((a0, k0), w0) T Wl Wp He)). apply andb_comm.
  - rewrite Li, Ki, Ri, Ai. rewrite filter_map_swap. apply Permutation_refl'. f_equal. apply filter_ext_in. intros [[a0 s0] w0] He.
    unfold rehome_item. cbn. apply Ntk. destruct G as [_ Gi]. apply (proj1 (Gi _ He)).
  - rewrite Lx, Kx, Rx, Ax. rewrite !filter_filter_and.
    match goal with |- up_to _ (filter ?p ?l) (filter ?q ?l) => replace (filter q l) with (filter p l); [apply up_to_refl, aside_alike_refl |] end.
    apply filter_ext_in. intros e He. destruct (same_path (trial_of e) g) eqn:E; simpl; [rewrite andb_false_r; reflexivity |].
    rewrite andb_true_r. apply Nt; [destruct (proj1 Al e He) as (h & Eh & _); unfold found; rewrite Eh; discriminate |].
    intro E'. rewrite E', same_path_refl in E. discriminate.
  - rewrite Lv, Kv, Rv, Av. apply Permutation_refl.
  - intro z. rewrite find_again, Kf, Rf. unfold mA. rewrite find_again. fold mA.
    destruct (same_path z k) eqn:Ezk.
    + apply same_path_true in Ezk. subst z.
      destruct (same_path k g) eqn:E1; [apply same_path_true in E1; contradiction |].
      destruct (same_path k u0) eqn:E2; [apply same_path_true in E2; contradiction |].
      cbn [option_map]. rewrite reup_same.
      2: { cbn [up]. intro E. rewrite (within_step m k g T Fk Nk), E, within_refl, orb_true_r in Okg. discriminate. }
      assert (Uo : up_of mK k = up_of m k).
      { unfold up_of at 1. rewrite Kf, E1, E2. unfold up_of. destruct (find_group m k) as [hk |] eqn:Hk; [| contradiction].
        cbn. unfold into. destruct (same_path (up hk) g) eqn:E; [| reflexivity]. apply same_path_true in E. exfalso.
        rewrite (within_step m k g T Fk Nk) in Okg. unfold up_of in Okg. rewrite Hk, E, within_refl, orb_true_r in Okg. discriminate. }
      rewrite Uo. apply opt_alike_refl.
    + destruct (same_path z g) eqn:Ezg; [destruct (within mK z k); exact Logic.I |].
      destruct (same_path z u0) eqn:Ezu.
      * apply same_path_true in Ezu. subst z. unfold notin in Nu'. apply negb_true_iff in Nu'. rewrite Nu'.
        cbn. unfold group_alike, layer_alike. simpl. repeat split; try reflexivity; try tauto. intro f. rewrite FL, FL'. reflexivity.
      * destruct (find_group m z) as [hz |] eqn:Ez.
        -- assert (Fz : found m z) by (unfold found; rewrite Ez; discriminate).
           assert (Nzg : z <> g) by (intro E; rewrite E, same_path_refl in Ezg; discriminate).
           assert (Ez' : within mK z k = within m z k) by (pose proof (Nt z Fz Nzg) as E; unfold notin in E; destruct (within mK z k), (within m z k); simpl in E; congruence). rewrite Ez'.
           destruct (within m z k); [exact Logic.I | apply opt_alike_refl].
        -- destruct (within mK z k), (within m z k); exact Logic.I.
Qed.

Local Abbreviation keep_fields := (DiamondGroups.keep_fields improve final cells_of rule declare laws).
Local Abbreviation woken_keep := (DiamondGroups.woken_keep improve final cells_of rule declare laws).
Local Abbreviation saved_kept := (DiamondGroups.saved_kept improve final cells_of rule declare laws kept).

(* A trial opened beside a round kept as its rule answers, apart from it. *)
Lemma open_kept_alike m i t b kk i1 j u c p v hc hu qc keyc xc sc jO :
  let mK := do_edit m j (Kept c (Ok v) p v) in let mO := attempted m i t b kk Trial in
  wf improve m -> wf improve mK -> wf improve mO -> kind_of m [] = Root ->
  nth_error (tasks m) j = Some u -> group_of u = c -> nth_error (tasks mO) jO = Some u ->
  find_group m c = Some hc -> kind hc = Round qc keyc xc sc -> c <> [] -> find_group m (up hc) = Some hu ->
  (forall f w, find (layer hc) f = Some w -> joins_well (answered m j c (Ok v) p) (up hc) hu f w) ->
  names_once (attempted mK i1 t b kk Trial) -> names_once (do_edit mO jO (Kept c (Ok v) p v)) ->
  nth_error (tasks m) i = Some t -> nth_error (tasks mK) i1 = Some t ->
  found m (group_of t) -> group_of t <> [] -> within m (group_of t) c = false -> within m c (group_of t) = false ->
  kept_for m mK (group_of t) ->
  alike (attempted mK i1 t b kk Trial) (do_edit mO jO (Kept c (Ok v) p v)).
Proof.
  intros mK mO W WK WO Rt Hj Gu HjO Hc Kh Nc Hu AW NA NB Hi Hi1 Fg Ng Ogk Okg K0.
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _). pose proof WO as (TO & NmO & _).
  pose proof (wf_keepable m W) as Kp. pose proof (wf_keepable mO WO) as KpO.
  set (g := group_of t) in *. set (n := advance (place_of t)).
  destruct (open_outside m i t b kk T TO NmO Fg Ng) as (Sm & ChO & Fn). fold mO g n in Sm, ChO, Fn.
  pose proof Hc as Hc'. apply find_group_some in Hc' as [Inc Gc].
  assert (Fc : found m c) by (unfold found; congruence).
  set (u0 := up hc) in *.
  assert (Eu : up_of m c = u0) by (unfold up_of; rewrite Hc; reflexivity).
  assert (Fu : found m u0) by (unfold found; congruence).
  assert (Nkg : c <> g) by (intro E; rewrite E, within_refl in Okg; discriminate).
  assert (Ukg : u0 <> g) by (intro E; rewrite (within_step m c g T Fc Nc), Eu, E, within_refl, orb_true_r in Okg; discriminate).
  assert (Nnk : n <> c) by (intro E; apply Fc; rewrite <- E; exact Fn).
  assert (Nnu : n <> u0) by (intro E; apply Fu; rewrite <- E; exact Fn).
  assert (Ouk : within m u0 g = false).
  { destruct (within m u0 g) eqn:E; [| reflexivity]. rewrite (within_step m c g T Fc Nc), Eu, E, orb_true_r in Okg. discriminate. }
  assert (Uug : up hu <> g).
  { intro E. destruct (list_eq_dec Nat.eq_dec u0 []) as [E0 | N0].
    - pose proof T as (_ & Ru & _). unfold up_of in Ru. rewrite <- E0, Hu in Ru. rewrite Ru, E0 in E. apply Ng. symmetry. exact E.
    - rewrite (within_step m u0 g T Fu N0) in Ouk. unfold up_of in Ouk. rewrite Hu, E, within_refl, orb_true_r in Ouk. discriminate. }
  assert (HkO : find_group mO c = Some hc) by (rewrite (Sm c Fc Okg); exact Hc).
  assert (HuO : find_group mO u0 = Some hu) by (rewrite (Sm u0 Fu Ouk); exact Hu).
  assert (AWO : forall f w, find (layer hc) f = Some w -> joins_well (answered mO jO c (Ok v) p) u0 hu f w).
  { intros f w H. rewrite joins_well_answered. pose proof (AW f w H) as J. rewrite joins_well_answered in J.
    assert (Fy : forall z, In z (chain m u0) -> find_group mO z = find_group m z).
    { intros z Hz. assert (Fz : found m z) by (apply (chain_found m u0 z T Fu Hz)). apply Sm; [exact Fz |].
      destruct (within m z g) eqn:E; [| reflexivity]. rewrite (within_trans m u0 z g T Fu (proj2 (within_iff m u0 z) Hz) E) in Ouk. discriminate. }
    apply (proj2 (joins_same_chain m mO u0 hu f w (ChO u0 Fu (or_intror Ouk)) Fy)), J. }
  destruct (kept_fields m j c (Ok v) p v hc hu qc keyc xc sc Kp Hc Kh Nc Hu AW) as (Kt & Kw & Ki & Kx & Kv & L1 & FL1 & Kf). fold mK u0 in Kt, Kw, Ki, Kx, Kv, Kf.
  destruct (kept_fields mO jO c (Ok v) p v hc hu qc keyc xc sc KpO HkO Kh Nc HuO AWO) as (Bt & Bw & Bi & Bx & Bv & L2 & FL2 & Bf). fold u0 in Bt, Bw, Bi, Bx, Bv, Bf.
  destruct (open_fields mK i1 t b kk) as (At & Ag & Aw & Ai & _ & Av). fold g n in At, Ag, Aw, Ai, Av.
  destruct (open_fields m i t b kk) as (Ot & Og & Ow & Oi & _ & Ov). fold g n mO in Ot, Og, Ow, Oi, Ov.
  assert (Wk : woken (awaiting mO) c (Ok v) None = woken (awaiting m) c (Ok v) None).
  { rewrite Ow. unfold woken. cbn [List.find trial_waiter fst]. fold n.
    destruct (same_path n c) eqn:E; [apply same_path_true in E; contradiction |].
    rewrite find_rehome_waiters. destruct (List.find (fun e => same_path (fst (fst e)) c) (awaiting m)) as [[[a0 k0] t0] |] eqn:Ef; [| reflexivity].
    simpl. apply find_some in Ef as [He Ea]. simpl in Ea. apply same_path_true in Ea. subst a0.
    assert (Gt0 : group_of t0 = u0) by (rewrite (Wp c k0 t0 hc He Hc); reflexivity).
    unfold into. rewrite Gt0. destruct (same_path u0 g) eqn:Eu'; [apply same_path_true in Eu'; contradiction | reflexivity]. }
  assert (Rt_k : rehome_task c u0 t = t) by (apply rehome_task_same; exact (fun E => Nkg (eq_sym E))).
  assert (Ru_g : rehome_task g n u = u) by (apply rehome_task_same; rewrite Gu; exact Nkg).
  assert (Nij : i <> j) by (intro E; subst j; rewrite Hi in Hj; injection Hj as <-; apply Nkg; rewrite <- Gu; reflexivity).
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite At, Bt, Wk, Kt, Ot.
    assert (Hu' : In u (without i (tasks m))) by (apply (in_without (tasks m) i j); [exact Nij | exact Hj]).
    apply In_nth_error in Hu' as [a Ha].
    set (Rest := without a (without i (tasks m))).
    assert (Pi : Permutation (without i (tasks m)) (u :: Rest)) by (apply without_perm; exact Ha).
    assert (Pj : Permutation (without j (tasks m)) (t :: Rest)).
    { apply (without_of_perm _ _ j u Hj). eapply Permutation_trans; [apply (without_perm _ i t Hi) |].
      eapply Permutation_trans; [apply perm_skip, Pi | apply perm_swap]. }
    set (Wc := woken (awaiting m) c (Ok v) None) in *.
    assert (P1 : Permutation (without i1 (Wc ++ map (rehome_task c u0) (without j (tasks m)))) (Wc ++ map (rehome_task c u0) Rest)).
    { rewrite <- Kt. apply (without_of_perm _ _ i1 t Hi1). rewrite Kt.
      eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, Pj |]. cbn [map]. rewrite Rt_k.
      apply Permutation_sym, Permutation_middle. }
    assert (P2 : Permutation (without jO (opened_task t b :: map (rehome_task g n) (without i (tasks m)))) (opened_task t b :: map (rehome_task g n) Rest)).
    { rewrite <- Ot. apply (without_of_perm _ _ jO u HjO). rewrite Ot.
      eapply Permutation_trans; [apply perm_skip, Permutation_map, Pi |]. cbn [map]. rewrite Ru_g. apply perm_swap. }
    eapply Permutation_trans; [apply perm_skip, Permutation_map, P1 |].
    eapply Permutation_trans; [| apply Permutation_app_head, Permutation_map, Permutation_sym, P2].
    cbn [map]. rewrite (rehome_task_same c u0 (opened_task t b)) by (cbn; exact Nnk).
    rewrite map_app, map_map.
    rewrite (map_id_in (rehome_task g n) Wc).
    2: { intros x Hx. apply rehome_task_same. rewrite (woken_group m c (Ok v) None x Wp Hx Fc), Eu. exact Ukg. }
    rewrite map_map. rewrite (map_ext (fun x => rehome_task g n (rehome_task c u0 x)) (fun x => rehome_task c u0 (rehome_task g n x)))
      by (intro x; apply rehome_task_comm; congruence).
    apply Permutation_middle.
  - rewrite Aw, Bw, Kw, Ow. cbn [map].
    replace (rehome_waiter c u0 (trial_waiter t kk)) with (trial_waiter t kk)
      by (unfold trial_waiter, rehome_waiter; rewrite rehome_task_same; [reflexivity | exact (fun E => Nkg (eq_sym E))]).
    unfold unwaited. cbn [filter].
    replace (negb (same_path (fst (fst (trial_waiter t kk))) c)) with true
      by (unfold trial_waiter; cbn; fold n; destruct (same_path n c) eqn:E; [apply same_path_true in E; contradiction | reflexivity]).
    apply perm_skip.
    match goal with |- Permutation ?Lw ?Rw' =>
      assert (EL : Lw = map (fun e => rehome_waiter g n (rehome_waiter c u0 e)) (filter (fun e => negb (same_path (fst (fst e)) c)) (awaiting m)));
      [| assert (ER : Rw' = map (fun e => rehome_waiter g n (rehome_waiter c u0 e)) (filter (fun e => negb (same_path (fst (fst e)) c)) (awaiting m)));
         [| rewrite EL, ER; apply Permutation_refl]] end.
    + rewrite filter_map_swap, map_map. f_equal. apply filter_ext. intros [[a0 b0] t0]. reflexivity.
    + rewrite map_map, filter_map_swap.
      rewrite (map_ext (fun x => rehome_waiter c u0 (rehome_waiter g n x)) (fun e => rehome_waiter g n (rehome_waiter c u0 e)))
        by (intro x; symmetry; apply rehome_waiter_comm; congruence).
      f_equal. apply filter_ext. intros [[a0 b0] t0]. reflexivity.
  - rewrite Ai, Bi, Ki, Oi. rewrite !map_map.
    rewrite (map_ext (fun x => rehome_item g n (rehome_item c u0 x)) (fun x => rehome_item c u0 (rehome_item g n x)))
      by (intro x; apply rehome_item_comm; congruence). apply Permutation_refl.
  - rewrite (open_aside mK i1 t b kk), Bx. fold n.
    replace (aside mO) with (Aside n (opened_saved m i t) :: aside m) by (unfold mO; symmetry; apply open_aside).
    cbn [filter trial_of]. destruct (same_path n c) eqn:E; [apply same_path_true in E; contradiction |]. cbn [negb]. rewrite Kx.
    exists (Aside n (opened_saved mK i1 t) :: filter (fun e => negb (same_path (trial_of e) c)) (aside m)). split; [apply Permutation_refl |].
    constructor; [constructor; apply (saved_kept m mK i i1 t W WK Rt Fg K0 Hi Hi1) |].
    apply forall2_refl_in; intros; apply aside_alike_refl.
  - rewrite Av, Bv, Kv, Ov. apply Permutation_refl.
  - intro x. rewrite find_group_open. fold g n. rewrite Kf, Bf. unfold mO. rewrite find_group_open. fold g n.
    destruct (same_path n x) eqn:Enx.
    + apply same_path_true in Enx. subst x. destruct (same_path n c) eqn:E1; [apply same_path_true in E1; contradiction |].
      destruct (same_path n u0) eqn:E2; [apply same_path_true in E2; contradiction |]. cbn [option_map].
      rewrite reup_same; [apply opt_alike_refl | cbn; exact (fun E => Nkg (eq_sym E))].
    + destruct (same_path x c) eqn:E1; [exact Logic.I |]. destruct (same_path x u0) eqn:E2.
      * cbn [option_map]. rewrite reup_same by (cbn; exact Uug).
        unfold group_alike, layer_alike. cbn. repeat split; try reflexivity; try tauto. intro f. rewrite FL1, FL2. reflexivity.
      * destruct (find_group m x) as [hx |]; [cbn [option_map]; rewrite reup_comm by congruence; apply opt_alike_refl | exact Logic.I].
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
  (forall f, find (layer hg) f <> None -> find (layer hc) f = None) ->
  names_once (keep mK g v) -> names_once (do_edit mG i' (Kept c (Ok vc) p vc)) ->
  alike (keep mK g v) (do_edit mG i' (Kept c (Ok vc) p vc)).
Proof.
  intros mG mK W WG WK U Hg Ng Hu Hi Gu Hi' Hc Khc Nc Huc Ogc Ocg AWc AWb Dj NA NB.
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _).
  pose proof WG as (TG & NmG & _). pose proof WK as (TK & NmK & _).
  pose proof (wf_keepable m W) as Kp. pose proof (wf_keepable mG WG) as KpG. pose proof (wf_keepable mK WK) as KpK.
  pose proof Hg as Hg'. apply find_group_some in Hg' as [Ing Gg]. pose proof Hc as Hc'. apply find_group_some in Hc' as [Inc Gc].
  assert (Fg : found m g) by (unfold found; congruence). assert (Fc : found m c) by (unfold found; congruence).
  assert (Eg : up_of m g = up hg) by (unfold up_of; rewrite Hg; reflexivity).
  assert (Ec : up_of m c = up hc) by (unfold up_of; rewrite Hc; reflexivity).
  assert (Ngc : g <> c) by (intro E; rewrite E, within_refl in Ocg; discriminate).
  assert (Ugc : up hg <> c) by (intro E; rewrite (within_step m g c T Fg Ng), Eg, E, within_refl, orb_true_r in Ogc; discriminate).
  assert (Ucg : up hc <> g) by (intro E; rewrite (within_step m c g T Fc Nc), Ec, E, within_refl, orb_true_r in Ocg; discriminate).
  destruct (keep_fields m g v hg hu Kp U Hg Ng Hu) as (K1t & K1w & K1i & K1x & K1v & L1 & FL1 & K1f). fold mG in K1t, K1w, K1i, K1x, K1v, K1f.
  destruct (kept_fields m i c (Ok vc) p vc hc huc qc keyc xc sc Kp Hc Khc Nc Huc AWc) as (K2t & K2w & K2i & K2x & K2v & L2 & FL2 & K2f).
  fold mK in K2t, K2w, K2i, K2x, K2v, K2f.
  assert (H1b : find_group mK g = Some hg).
  { rewrite K2f. destruct (same_path g c) eqn:E; [apply same_path_true in E; contradiction |].
    destruct (same_path g (up hc)) eqn:E'; [apply same_path_true in E'; congruence |]. rewrite Hg. cbn. rewrite reup_same; [reflexivity | exact Ugc]. }
  assert (H2b : find_group mG c = Some hc).
  { rewrite K1f. destruct (same_path c g) eqn:E; [apply same_path_true in E; congruence |].
    destruct (same_path c (up hg)) eqn:E'; [apply same_path_true in E'; congruence |]. rewrite Hc. cbn. rewrite reup_same; [reflexivity | exact Ucg]. }
  assert (Uu1 : up hu <> c).
  { intro E. assert (Fu1 : found m (up hg)) by (unfold found; congruence).
    destruct (list_eq_dec Nat.eq_dec (up hg) []) as [E0 | N0].
    - pose proof T as (_ & Ru & _). unfold up_of in Ru. rewrite <- E0, Hu in Ru. rewrite Ru, E0 in E. apply Nc. symmetry. exact E.
    - rewrite (within_step m g c T Fg Ng), Eg, (within_step m (up hg) c T Fu1 N0) in Ogc. unfold up_of in Ogc. rewrite Hu, E, within_refl in Ogc.
      rewrite !orb_true_r in Ogc. discriminate. }
  assert (Uu2 : up huc <> g).
  { intro E. assert (Fu2 : found m (up hc)) by (unfold found; congruence).
    destruct (list_eq_dec Nat.eq_dec (up hc) []) as [E0 | N0].
    - pose proof T as (_ & Ru & _). unfold up_of in Ru. rewrite <- E0, Huc in Ru. rewrite Ru, E0 in E. apply Ng. symmetry. exact E.
    - rewrite (within_step m c g T Fc Nc), Ec, (within_step m (up hc) g T Fu2 N0) in Ocg. unfold up_of in Ocg. rewrite Huc, E, within_refl in Ocg.
      rewrite !orb_true_r in Ocg. discriminate. }
  assert (Hu1b : find_group mK (up hg) = Some (if same_path (up hg) (up hc)
                                                then Group (gid huc) (up huc) (kind huc) L2 (made hc ++ made huc) (main huc) (ends huc) else hu)).
  { rewrite K2f. destruct (same_path (up hg) c) eqn:E; [apply same_path_true in E; contradiction |].
    destruct (same_path (up hg) (up hc)) eqn:E'; [reflexivity |]. rewrite Hu. cbn. rewrite reup_same; [reflexivity | exact Uu1]. }
  assert (Hu2b : find_group mG (up hc) = Some (if same_path (up hc) (up hg)
                                                then Group (gid hu) (up hu) (kind hu) L1 (made hg ++ made hu) (main hu) (ends hu) else huc)).
  { rewrite K1f. destruct (same_path (up hc) g) eqn:E; [apply same_path_true in E; contradiction |].
    destruct (same_path (up hc) (up hg)) eqn:E'; [reflexivity |]. rewrite Huc. cbn. rewrite reup_same; [reflexivity | exact Uu2]. }
  destruct (keep_fields mK g v hg _ KpK U H1b Ng Hu1b) as (At & Aw & Ai & Ax & Av & LA & FLA & Af).
  destruct (kept_fields mG i' c (Ok vc) p vc hc _ qc keyc xc sc KpG H2b Khc Nc Hu2b (fun f w => AWb _ f w Hu2b)) as (Bt & Bw & Bi & Bx & Bv & LB & FLB & Bf).
  assert (W1k : woken (awaiting mK) g (Ok v) (keep_at hg) = woken (awaiting m) g (Ok v) (keep_at hg))
    by (apply (woken_kept m i c (Ok vc) p vc hc huc qc keyc xc sc g (Ok v) (keep_at hg) Kp Hc Khc Nc Huc AWc Fg Ngc); rewrite Eg; exact Ugc).
  assert (W2k : woken (awaiting mG) c (Ok vc) None = woken (awaiting m) c (Ok vc) None)
    by (apply (woken_keep m g v hg hu c (Ok vc) None Kp U Hg Ng Hu Fc (fun E => Ngc (eq_sym E))); rewrite Ec; exact Ucg).
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite At, Bt, W1k, W2k, K2t, K1t.
    assert (Rg : rehome_task g (up hg) u = u) by (apply rehome_task_same; rewrite Gu; exact (fun E => Ngc (eq_sym E))).
    set (Wa := woken (awaiting m) g (Ok v) (keep_at hg)) in *. set (Wb := woken (awaiting m) c (Ok vc) None) in *.
    assert (PB : Permutation (without i' (Wa ++ map (rehome_task g (up hg)) (tasks m))) (Wa ++ map (rehome_task g (up hg)) (without i (tasks m)))).
    { rewrite <- K1t. apply (without_of_perm _ _ i' u Hi'). rewrite K1t.
      eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, (without_perm _ i u Hi) |]. cbn [map]. rewrite Rg.
      apply Permutation_sym, Permutation_middle. }
    eapply Permutation_trans; [| apply Permutation_app_head, Permutation_map, Permutation_sym, PB].
    rewrite !map_app.
    rewrite (map_id_in (rehome_task g (up hg)) Wb).
    2: { intros y Hy. apply rehome_task_same. rewrite (woken_group m c (Ok vc) None y Wp Hy Fc), Ec. exact Ucg. }
    rewrite (map_id_in (rehome_task c (up hc)) Wa).
    2: { intros y Hy. apply rehome_task_same. rewrite (woken_group m g (Ok v) (keep_at hg) y Wp Hy Fg), Eg. exact Ugc. }
    rewrite !map_map. rewrite (map_ext (fun x => rehome_task g (up hg) (rehome_task c (up hc) x)) (fun x => rehome_task c (up hc) (rehome_task g (up hg) x)))
      by (intro x; apply rehome_task_comm; congruence).
    rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
  - rewrite Aw, Bw, K2w, K1w. unfold unwaited.
    match goal with |- Permutation ?Lw ?Rw' =>
      assert (EL : Lw = map (fun e => rehome_waiter g (up hg) (rehome_waiter c (up hc) e))
                            (filter (fun e => negb (same_path (fst (fst e)) c) && negb (same_path (fst (fst e)) g)) (awaiting m)));
      [| assert (ER : Rw' = map (fun e => rehome_waiter g (up hg) (rehome_waiter c (up hc) e))
                                (filter (fun e => negb (same_path (fst (fst e)) c) && negb (same_path (fst (fst e)) g)) (awaiting m)));
         [| rewrite EL, ER; apply Permutation_refl]] end.
    + rewrite !filter_map_swap, filter_filter_and, map_map. f_equal. apply filter_ext. intros [[a0 b0] t0]. reflexivity.
    + rewrite !filter_map_swap, filter_filter_and, map_map. rewrite (map_ext _ (fun e => rehome_waiter g (up hg) (rehome_waiter c (up hc) e)))
        by (intro x; symmetry; apply rehome_waiter_comm; congruence).
      f_equal. apply filter_ext. intros [[a0 b0] t0]. simpl. apply andb_comm.
  - rewrite Ai, Bi, K2i, K1i. rewrite !map_map.
    rewrite (map_ext (fun x => rehome_item g (up hg) (rehome_item c (up hc) x)) (fun x => rehome_item c (up hc) (rehome_item g (up hg) x)))
      by (intro x; apply rehome_item_comm; congruence). apply Permutation_refl.
  - rewrite Ax, Bx, K2x, K1x. rewrite filter_comm2. apply up_to_refl, aside_alike_refl.
  - rewrite Av, Bv, K2v, K1v. apply Permutation_refl.
  - intro x. rewrite Af, Bf, K2f, K1f.
    destruct (same_path x g) eqn:Ek1.
    + apply same_path_true in Ek1. subst x. destruct (same_path g c) eqn:E; [apply same_path_true in E; contradiction |].
      destruct (same_path g (up hc)) eqn:E'; [apply same_path_true in E'; congruence |]. exact Logic.I.
    + destruct (same_path x c) eqn:Ek2.
      * apply same_path_true in Ek2. subst x. destruct (same_path c (up hg)) eqn:E'; [apply same_path_true in E'; congruence |]. exact Logic.I.
      * destruct (same_path x (up hg)) eqn:Eu1, (same_path x (up hc)) eqn:Eu2.
        -- apply same_path_true in Eu1, Eu2. assert (Eu : up hg = up hc) by congruence.
           assert (Ehu : hu = huc) by (rewrite Eu, Huc in Hu; injection Hu as ->; reflexivity). subst huc.
           rewrite Eu, same_path_refl. cbn. unfold group_alike, layer_alike. cbn. repeat split; try reflexivity.
           ++ intro f. rewrite FLA, FLB. rewrite ?Eu, ?same_path_refl. cbn. rewrite FL2, FL1. unfold DiamondGroups.merged.
              destruct (find (layer hg) f) as [a1 |] eqn:Ea1, (find (layer hc) f) as [a2 |] eqn:Ea2; try reflexivity.
              exfalso. rewrite (Dj f ltac:(rewrite Ea1; discriminate)) in Ea2. discriminate.
           ++ intro Hc0. rewrite !in_app_iff in Hc0 |- *. tauto.
           ++ intro Hc0. rewrite !in_app_iff in Hc0 |- *. tauto.
        -- apply same_path_true in Eu1. subst x. cbn.
           destruct (same_path (up hg) (up hc)) eqn:E; [try discriminate; rewrite E in Eu2; discriminate |].
           rewrite reup_same by exact Uu1. unfold group_alike, layer_alike. cbn. repeat split; try reflexivity; try tauto.
           intro f. rewrite FLA, FL1. reflexivity.
        -- apply same_path_true in Eu2. subst x. cbn.
           destruct (same_path (up hc) (up hg)) eqn:E; [try discriminate; rewrite E in Eu1; discriminate |].
           rewrite reup_same by exact Uu2. unfold group_alike, layer_alike. cbn. repeat split; try reflexivity; try tauto.
           intro f. rewrite FLB, FL2. reflexivity.
        -- destruct (find_group m x) as [h |]; [cbn [option_map]; rewrite reup_comm by congruence; apply opt_alike_refl | exact Logic.I].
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
  destruct (DiamondGroups.keep_outside improve final cells_of rule declare laws m g v hg hu Kp U TK Hg Ng Hu) as (_ & Ch & Kd).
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

Lemma told_in_said m s g f v : told_in improve (with_said m s) g f v = option_map (fun y => with_said y s) (told_in improve m g f v).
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
  join_into improve (with_said m s) u l = match join_into improve m u l with inl y => inl (with_said y s) | inr e => inr e end.
Proof.
  unfold Machine.join_into. induction (rev (view_layer l)) as [| [f v] xs IH]; cbn; [reflexivity |].
  rewrite IH. destruct (fold_right _ (inl m) xs) as [y | e]; [| reflexivity].
  rewrite told_in_said. destruct (told_in improve y u f v); reflexivity.
Qed.

Lemma kept_said y s0 j g r p v :
  (exists y1, join_into improve (answered y j g r p) (up_of y g) (layer_of y g) = inl y1) ->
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

Local Abbreviation gctx_rounds := (gctx_rounds improve final cells_of rule declare).
Local Abbreviation plan_facts := (DiamondGroups.plan_facts improve final cells_of rule declare).
Local Abbreviation keep_outside := (DiamondGroups.keep_outside improve final cells_of rule declare laws).

(* A round apart from a group, after the group's step: found as it was,
   its chain out as it was, and its keep joining as it did. *)
Lemma planned_round m g h p c hc hu :
  let P := do_plan m g p in
  reached m -> reached P -> find_group m g = Some h -> g <> [] -> plan_of m g h = Some p ->
  find_group m c = Some hc -> c <> [] -> find_group m (up hc) = Some hu ->
  within m c g = false -> within m g c = false -> within m c (home m g) = false ->
  find_group P c = Some hc /\
  (exists hb, find_group P (up hc) = Some hb /\
     forall j j' v pp f w, find (layer hc) f = Some w ->
       (joins_well (answered P j' c (Ok v) pp) (up hc) hb f w <-> joins_well (answered m j c (Ok v) pp) (up hc) hu f w)) /\
  attempt_of P (up hc) = attempt_of m (up hc) /\
  (forall a, within P c a = within m c a).
Proof.
  intros P R R2 Hg Ng Pl Hc Nc Hu Ocg Ogc OcH.
  destruct (gctx m R) as (W & Ps & X & L & Tr & I & Rt & Sh). destruct (gctx_rounds m R) as (Sb & _ & Lw).
  pose proof (reached_owned_in_try improve final cells_of rule declare m R) as Ot.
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
    assert (Fy : forall y, In y (chain m u0) -> find_group P y = find_group m y)
      by (intros y Hy; destruct (OnU a Wa y Hy) as [Fy' Oy]; apply Sm; assumption).
    split; [rewrite Sm; [exact Hc | exact Fc | apply Fc0, Wa] | split; [| split]].
    - exists hu. split; [rewrite Sm; [exact Hu | exact Fu | apply Fu0, Wa] |].
      intros j j' v pp f w _. rewrite !joins_well_answered. apply (joins_same_chain m P u0 hu f w (Ch u0 Fu (Fu0 a Wa)) Fy).
    - apply attempt_of_same; [apply Ch; [exact Fu | apply Fu0, Wa] |]. intros y Hy. unfold kind_of. rewrite (Fy y Hy). reflexivity.
    - intro a0. unfold within. rewrite (Ch c Fc (Fc0 a Wa)). reflexivity. }
  unfold P in *. destruct p as [i t b kk | j0 t | sa c' w r | v | q key y st]; cbn [do_plan] in *.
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
  - (* [g] kept: its facts are none of the round's *)
    pose proof Hg as Hg'. apply find_group_some in Hg' as [Ing Gg].
    assert (Fug : found m (up h)) by (destruct T as (_ & _ & Tu & _); apply (Tu h Ing); rewrite Gg; exact Ng).
    destruct (find_group m (up h)) as [hg' |] eqn:Hug; [| contradiction].
    pose proof (wf_keepable m W) as Kp.
    destruct (keep_outside m g v h hg' Kp Pf T2 Hg Ng Hug) as (Sm & Ch & Kd).
    destruct (keep_fields m g v h hg' Kp Pf Hg Ng Hug) as (_ & _ & _ & _ & _ & L1 & FL1 & K1f).
    assert (Ncu : c <> up h).
    { intro E. assert (W' : within m g c = true) by (rewrite (within_step m g c T Fg Ng); unfold up_of; rewrite Hg, <- E, within_refl, orb_true_r; reflexivity).
      rewrite W' in Ogc. discriminate. }
    assert (Ou0g : within m u0 g = false) by (apply Fu0, within_refl).
    assert (Ocg' : within m c g = false) by exact Ocg.
    split; [rewrite Sm; [exact Hc | exact Fc | exact Ocg' | exact Ncu] | split; [| split]].
    + assert (Nu0g : u0 <> g) by (intro E; rewrite E, within_refl in Ou0g; discriminate).
      destruct (find_group (keep m g v) u0) as [hb |] eqn:Hb.
      2: { exfalso. rewrite K1f, (same_path_ne u0 g Nu0g) in Hb. destruct (same_path u0 (up h)); [discriminate |]. rewrite Hu in Hb. discriminate. }
      exists hb. split; [reflexivity |]. intros j j' v0 pp f w0 Hf.
      apply (joins_after_keep m g v h hg' c j j' (Ok v0) pp f w0 u0 hu hb Kp Pf Hg Ng Hug T2 Fu Ou0g Hu Hb).
      destruct (find (layer h) f) as [a |] eqn:Ea; [exfalso | reflexivity].
      pose proof Hc as Hc'. apply find_group_some in Hc' as [Inc Gc].
      rewrite (round_apart_layers m g h hc f W Tr Lw Ot L Rt Hg Pf Ng Inc ltac:(rewrite Gc; exact Nc) ltac:(rewrite Gc; exact OcH)
                 ltac:(rewrite Ea; discriminate)) in Hf. discriminate.
    + apply attempt_of_same; [apply Ch; [exact Fu | apply Fu0, within_refl] |]. intros y0 Hy.
      destruct (OnU g (within_refl m g) y0 Hy) as [Fy Oy]. apply Kd; assumption.
    + intro a0. unfold within. rewrite (Ch c Fc Ocg'). reflexivity.
  - (* the round [g] started again *)
    destruct (again_outside m g q key y st T T2 Ng) as (Sm & Ch).
    apply (Gen g (within_refl m g) Sm Ch).
Qed.

(* ------------------------------------------------------------ the cases *)

(* The task that drops runs inside the round. *)
Lemma meet_absorb_kept_inside m i t j u e1 e2 why g2 r2 p2 v2 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Drop (attempt_of m (group_of t)) why -> resolve m u e2 = Kept g2 r2 p2 v2 ->
  within m (group_of u) (attempt_of m (group_of t)) = true -> within m (group_of t) (group_of u) = true ->
  meet (do_edit m i (Drop (attempt_of m (group_of t)) why)) (do_edit m j (Kept g2 r2 p2 v2)).
Admitted.

Lemma meet_absorb_kept m i t j u e1 e2 why g2 r2 p2 v2 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Drop (attempt_of m (group_of t)) why -> resolve m u e2 = Kept g2 r2 p2 v2 ->
  within m (group_of u) (attempt_of m (group_of t)) = true ->
  meet (do_edit m i (Drop (attempt_of m (group_of t)) why)) (do_edit m j (Kept g2 r2 p2 v2)).
Proof.
  intros R Ne Hi Hj D1 D2 R1 R2 In_.
  destruct (kept_facts m j u e2 g2 r2 p2 v2 R Hj D2 R2) as (h & q & key & x & s & Ee2 & Gu & Er & Hg & Kh & Jx).
  destruct (within m (group_of t) (group_of u)) eqn:Tin; [apply (meet_absorb_kept_inside m i t j u e1 e2 why g2 r2 p2 v2); assumption |].
  subst r2. rewrite Gu in In_, Tin.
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
  - (* the round's layer joins whole: the drop takes the keep with it *)
    assert (Rt0 : rehome_task g2 u0 t = t) by (apply rehome_task_same; intro E; fold gt in E; rewrite E, within_refl in Tin; discriminate).
    destruct (kept_fields m j g2 (Ok v2) p2 v2 h hu q key x s (wf_keepable m W) Hg Kh Ng2 Hu AW) as (Kt & _). fold u0 K in Kt.
    assert (Ht2 : In t (tasks K)).
    { rewrite Kt. apply in_or_app. right. rewrite <- Rt0. apply in_map, (in_without (tasks m) j i); [congruence | exact Hi]. }
    apply In_nth_error in Ht2 as [i2 Hi2].
    assert (Gr : grown m K gt)
      by (apply (grown_kept m j g2 (Ok v2) p2 v2 h hu q key x s gt W (reached_tries m R) (sees_makers m P) (sees_reads m P) (sees_reads K PK)
                            TK Hg Kh Ng2 Hu AW Ft Tin)).
    assert (D12 : decide K i2 t = Some e1) by (apply (decide_grown m K i i2 t e1 Gr); [intros b r E; exfalso; exact (NoLeave b r E) | exact D1]).
    assert (R12 : resolve K t e1 = Drop Ad why) by (apply (resolve_drop_grown m K t e1 _ why C CK Gr R1)).
    pose proof (step_from K i2 t e1 _ NmK Hi2 D12 R12) as S12.
    assert (R12' : reached (do_edit K i2 (Drop Ad why))) by (apply (reached_edit K i2 t e1); assumption).
    destruct (ctx _ R12') as (W12 & _).
    exists mD, (do_edit K i2 (Drop Ad why)). split; [left; reflexivity | split; [right; exact S12 |]].
    apply alike_sym'. cbn [do_edit]. rewrite EmD.
    apply (ended_absorbs_kept m j u g2 p2 v2 h hu q key x s Ad (Some why) (Refused taken_back) W WK Sh Hg Kh Ng2 Hu Hj Gu AW FA NAd In_ Ng2A);
      [apply W12 | rewrite <- EmD; apply WD].
Qed.

(* The task of the simple step runs inside the round. *)
Lemma meet_simple_kept_inside m i t j u e1 e2 ts gn k ng nw ni g2 r2 p2 v2 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Simple ts gn k ng nw ni -> resolve m u e2 = Kept g2 r2 p2 v2 -> within m (group_of t) (group_of u) = true ->
  meet (do_edit m i (Simple ts gn k ng nw ni)) (do_edit m j (Kept g2 r2 p2 v2)).
Admitted.

(* A tell outside the round of a fact the round holds: they meet at the keep. *)
Lemma meet_simple_kept m i t j u e1 e2 ts gn k ng nw ni g2 r2 p2 v2 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Simple ts gn k ng nw ni -> resolve m u e2 = Kept g2 r2 p2 v2 ->
  meet (do_edit m i (Simple ts gn k ng nw ni)) (do_edit m j (Kept g2 r2 p2 v2)).
Proof.
  intros R Ne Hi Hj D1 D2 R1 R2.
  destruct (kept_facts m j u e2 g2 r2 p2 v2 R Hj D2 R2) as (h & q & key & x & s & Ee2 & Gu & Er & Hg & Kh & Jx).
  destruct (within m (group_of t) (group_of u)) eqn:Tin; [apply (meet_simple_kept_inside m i t j u e1 e2 ts gn k ng nw ni g2 r2 p2 v2); assumption |].
  subst r2. rewrite Gu in Tin.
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
  assert (Ngt2 : gt <> g2) by (intro E; rewrite E, within_refl in Tin; discriminate).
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
  assert (OnT : forall y, In y (chain m gt) -> found m y /\ within m y g2 = false).
  { intros y Hy. assert (Fy : found m y) by (apply (chain_found m gt y T Ft Hy)). split; [exact Fy |].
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
          rewrite <- (decide_main_group improve final cells_of rule declare m i t g0 r0 p0 D1). apply (proj2 (Ck gt (chain_head m gt))).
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
    assert (Gr : grown m K gt)
      by (apply (grown_kept m j g2 (Ok v2) p2 v2 h hu q key x s gt W (reached_tries m R) (sees_makers m P) (sees_reads m P) (sees_reads K PK)
                            TK Hg Kh Ng2 Hu AW Ft Tin)).
    assert (D12 : decide K i2 t = Some e1) by (apply (decide_grown m K i i2 t e1 Gr); [intros b r E; exfalso; exact (NoLeave b r E) | exact D1]).
    assert (Same : (forall c0 v0 ts', e1 = eTell c0 v0 ts' -> told_decision K gt c0 v0 = told_decision m gt c0 v0) ->
                   resolve K t e1 = Simple ts gn k ng nw ni).
    { intro Td. rewrite <- R1. apply resolve_same; [apply (attempt_of_grown m K gt Gr) | | exact Td].
      intros g0 r0 p0 E. rewrite E in D1.
      rewrite <- (decide_main_group improve final cells_of rule declare m i t g0 r0 p0 D1). apply Kd; [exact Ft | exact Tin]. }
    assert (Dm : forall c v ts0, e1 = eTell c v ts0 -> told_decision m gt c v <> None).
    { intros c v ts0 Ee1 E0. rewrite Ee1, resolve_tell in R1. fold gt in R1. rewrite E0 in R1. discriminate. }
    (* how the step decides after the keep: as before, or a tell into the group the round is kept into, or a tell refused *)
    assert (RK : (resolve K t e1 = Simple ts gn k ng nw ni /\ forall c v ts0, e1 = eTell c v ts0 -> gt <> u0) \/
                 (exists c v ts0 d, e1 = eTell c v ts0 /\ gt = u0 /\ told_decision K gt c v = Some d) \/
                 (exists c v ts0, e1 = eTell c v ts0 /\ told_decision K gt c v = None)).
    { destruct e1 as [ts1 | n ts1 | c v ts1 | g0 r0 p0 | body k0 kd | why | b r0 | it ts1 | st rg w0];
        try (left; split; [apply Same; intros c0 v0 ts' E; discriminate | intros c0 v0 ts' E; discriminate]).
      destruct (told_decision K gt c v) as [d |] eqn:Dk; [| right; right; exists c, v, ts1; split; [reflexivity | exact Dk]].
      destruct (list_eq_dec Nat.eq_dec gt u0) as [Eg | Ng]; [right; left; exists c, v, ts1, d; split; [reflexivity | split; [exact Eg | exact Dk]] |].
      left. split; [| intros c0 v0 ts' E; injection E as <- <- _; exact Ng].
      apply Same. intros c0 v0 ts' E. injection E as <- <- <-. apply told_decision_some.
      - exact (Dm c v ts1 eq_refl).
      - rewrite Dk. discriminate.
      - unfold layer_of. rewrite (Sm gt Ft Tin Ng). reflexivity. }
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
      destruct RK as [[RK _] | [(c & v & ts0 & d & Ee1 & Eg & Dk) | (c & v & ts0 & Ee1 & Dk)]].
      * exfalso. exact (NoC _ _ _ _ _ _ RK).
      * exfalso. destruct d as [y |]; eapply (NoC ts0 _ _ [] [] []); rewrite Ee1, resolve_tell; fold gt; rewrite Dk; reflexivity.
      * (* both refuse: the keep reads the tell's group and the tell the keep's, so they are one group *)
        assert (In_u0 : In u0 (upto_round m (chain m gt))).
        { destruct (in_dec (list_eq_dec Nat.eq_dec) u0 (upto_round m (chain m gt))) as [Hin | Nin]; [exact Hin | exfalso].
          apply (Dm c v ts0 Ee1). rewrite <- Dk. symmetry. apply told_decision_same.
          - apply Ch; [exact Ft | exact Tin].
          - intros y Hy. destruct (OnT y Hy) as [Fy Oy]. apply Kd; assumption.
          - intros y Hy. destruct (OnT y (upto_round_within m _ y Hy)) as [Fy Oy].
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
        { rewrite Ee1, resolve_tell. fold gt. rewrite Dk, (attempt_of_grown m K gt Gr), Egu. reflexivity. }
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
      destruct RK as [[RK Ng] | [(c & v & ts0 & d & Ee1 & Eg & Dk) | (c & v & ts0 & Ee1 & Dk)]].
      * (* the step decides as before *)
        pose proof (step_from K i2 t e1 _ NmK Hi2 D12 RK) as S12.
        assert (R12' : reached (do_edit K i2 (Simple ts gn k ng nw ni))) by (apply (reached_edit K i2 t e1); assumption).
        destruct (ctx _ R12') as (W12 & _).
        apply (meet_from mX K _ _ S21 S12).
        apply (simple_kept_alike m i t ts gn k gn k ng nw ni j u g2 p2 v2 h hu q key x s j1 i2 W WX WK Hi Sf Hg Kh Ng2 Hu Tin Ne Hj Gu Hj1 AW AWX);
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
        apply (simple_kept_alike m i t ts0 gn k gn' k' [] [] [] j u g2 p2 v2 h hu q key x s j1 i2 W WX WK Hi Sf Hg Kh Ng2 Hu Tin Ne Hj Gu Hj1 AW AWX);
          [| | apply W21 | apply W12 | exact Hi2].
        -- intros h0 N0. assert (N1 : gid h0 <> group_of t) by (fold gt; rewrite Eg; exact N0).
           rewrite (proj1 (tell_at_name m t c v ts0 ts0 gn k [] [] [] h0 R1) N1), (proj1 (tell_at_name K t c v ts0 ts0 gn' k' [] [] [] h0 RK) N1).
           reflexivity.
        -- intros LA L0 FA FB.
           assert (Gt : gid hu = group_of t) by (fold gt; rewrite Ghu, Eg; reflexivity).
           destruct (proj2 (tell_at_name m t c v ts0 ts0 gn k [] [] [] hu R1) Gt ltac:(fold gt; rewrite Eg; unfold layer_of; rewrite Hu; reflexivity))
             as (l1 & E1 & F1 & N1).
           destruct (proj2 (tell_at_name K t c v ts0 ts0 gn' k' [] [] []
                              (Group (gid hu) (up hu) (kind hu) L0 (made h ++ made hu) (main hu) (ends hu)) RK) Gt) as (l2 & E2 & F2 & _).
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
          rewrite (ChX gt Ft) in Hz. destruct (OnT z Hz) as [Fz Oz]. apply KdA; [apply FmX, Fz | apply OX; assumption]. }
        assert (Ga : forall y, In y (upto_round K (chain K gt)) -> opt_up c (find (layer_of K y) c) (find (layer_of OA y) c)).
        { intros y Hy. rewrite (UpK gt Ft Tin) in Hy. destruct (OnT y (upto_round_within m _ y Hy)) as [Fy Oy].
          assert (Ny : y <> g2) by (intro E; rewrite E, within_refl in Oy; discriminate).
          apply Lk3; [exact Ny | apply (opt_up_trans _ _ _ _ (Lx1 y c Fy) (LA1 y c Ny)) | intros Ey; rewrite Ey; apply LA2]. }
        pose proof (judged_up K OA gt c CK CA UpA Ga) as U. rewrite Ew in U. destruct U as (W' & EW & UW).
        pose proof (opt_up_trans _ _ _ _ (Lx2 c v ts0 Ee1) (LA1 gt c Ngt2)) as Uv. destruct Uv as (o & Eo & Uo).
        destruct (judged_above OA gt c gt o CA (upto_round_head OA gt) Eo) as (W2 & EW2 & UW2). rewrite EW in EW2. injection EW2 as <-.
        destruct (join_least improve laws c w v W' UW (up_trans improve laws c v o W' Uo UW2)) as (y & Ey & _). congruence.
Qed.


(* The attempt the drop fails is inside the round. *)
Lemma meet_drop_kept_inside m i t j u e1 e2 why g2 r2 p2 v2 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Drop (attempt_of m (group_of t)) why -> resolve m u e2 = Kept g2 r2 p2 v2 ->
  within m (group_of u) (attempt_of m (group_of t)) = false -> within m (attempt_of m (group_of t)) (group_of u) = true ->
  meet (do_edit m i (Drop (attempt_of m (group_of t)) why)) (do_edit m j (Kept g2 r2 p2 v2)).
Admitted.

Lemma meet_drop_kept m i t j u e1 e2 why g2 r2 p2 v2 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Drop (attempt_of m (group_of t)) why -> resolve m u e2 = Kept g2 r2 p2 v2 ->
  within m (group_of u) (attempt_of m (group_of t)) = false ->
  meet (do_edit m i (Drop (attempt_of m (group_of t)) why)) (do_edit m j (Kept g2 r2 p2 v2)).
Proof.
  intros R Ne Hi Hj D1 D2 R1 R2 Out.
  destruct (kept_facts m j u e2 g2 r2 p2 v2 R Hj D2 R2) as (h & q & key & x & s & Ee2 & Gu & Er & Hg & Kh & Jx).
  destruct (within m (attempt_of m (group_of t)) (group_of u)) eqn:Ain; [apply (meet_drop_kept_inside m i t j u e1 e2 why g2 r2 p2 v2); assumption |].
  subst r2. rewrite Gu in Out, Ain.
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
  assert (Otg : within m gt g2 = false).
  { destruct (within m gt g2) eqn:E; [| reflexivity]. exfalso.
    destruct (comparable_within m gt Ad g2 T Ft WA E) as [E' | E']; congruence. }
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
    assert (Rt0 : rehome_task g2 u0 t = t) by (apply rehome_task_same; intro E; fold gt in E; rewrite E, within_refl in Otg; discriminate).
    destruct (kept_fields m j g2 (Ok v2) p2 v2 h hu q key x s (wf_keepable m W) Hg Kh Ng2 Hu AW) as (Kt & _). fold u0 K in Kt.
    assert (Ht2 : In t (tasks K)).
    { rewrite Kt. apply in_or_app. right. rewrite <- Rt0. apply in_map, (in_without (tasks m) j i); [congruence | exact Hi]. }
    apply In_nth_error in Ht2 as [i2 Hi2].
    assert (Gr : grown m K gt)
      by (apply (grown_kept m j g2 (Ok v2) p2 v2 h hu q key x s gt W (reached_tries m R) (sees_makers m P) (sees_reads m P) (sees_reads K PK)
                            TK Hg Kh Ng2 Hu AW Ft Otg)).
    assert (D12 : decide K i2 t = Some e1) by (apply (decide_grown m K i i2 t e1 Gr); [intros b r E; exfalso; exact (NoLeave b r E) | exact D1]).
    assert (R12 : resolve K t e1 = Drop Ad why) by (apply (resolve_drop_grown m K t e1 _ why C CK Gr R1)).
    pose proof (step_from K i2 t e1 _ NmK Hi2 D12 R12) as S12.
    assert (R12' : reached (do_edit K i2 (Drop Ad why))) by (apply (reached_edit K i2 t e1); assumption).
    assert (R21' : reached (do_edit mD j1 (Kept g2 (Ok v2) p2 v2))) by (apply (reached_edit mD j1 u e2); assumption).
    destruct (ctx _ R12') as (W12 & _). destruct (ctx _ R21') as (W21 & _).
    apply (meet_from mD K _ _ S21 S12).
    cbn [do_edit]. rewrite EmD in Hj1, AWD, W21 |- *.
    apply (ended_kept_alike m Ad (Some why) (Refused taken_back) j u j1 g2 p2 v2 h hu q key x s W WD' WK I Sh Hg Kh Ng2 Hu Hj Gu Hj1 AW AWD);
      [apply W21 | apply W12 | exact FA | exact NAd | exact Ain | exact Out].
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
    pose proof PK as PK0. pose proof WK as (_ & _ & _ & _ & _ & WpK & _ & WlK & _ & _ & _ & _ & _ & _ & _ & _ & CK).
    destruct (leave_obs K i2 t bt rt PK NmK TK CK WpK WlK Hi2 Ngt ltac:(unfold found; fold gt; rewrite FgtK; discriminate) UgtK BaK)
      as (LL' & hr' & Er' & ELL' & Et' & Eg' & Ew' & Ei' & Ex' & Ev').
    fold gt in Et', Eg', Ew', Ei', Ex', Ev'.
    assert (Hr' : hr' = hr).
    { rewrite Kf in Er'. destruct (same_path [] g2) eqn:E1; [apply same_path_true in E1; symmetry in E1; contradiction |].
      destruct (same_path [] u0) eqn:E2; [apply same_path_true in E2; symmetry in E2; contradiction |].
      rewrite Er in Er'. injection Er' as <-. apply reup_same. apply find_group_some in Er as [Inr Gr].
      pose proof T as (_ & Ur & _). unfold up_of in Ur. rewrite <- Gr, (find_group_in m hr Nm Inr) in Ur. rewrite Ur, Gr. intro E; apply Ng2; symmetry; exact E. }
    subst hr'.
    assert (Lgt : leave_at K gt = leave_at m gt) by (unfold leave_at, kind_of, ends_of; rewrite FgtK, Hgt; reflexivity).
    assert (Wgt : woken (awaiting K) gt (Ok 0) (leave_at K gt) = woken (awaiting m) gt (Ok 0) (leave_at m gt)).
    { rewrite Lgt, Kw. unfold woken, unwaited. rewrite find_filter_keep_in.
      - rewrite find_rehome_waiters. destruct (List.find (fun e => same_path (fst (fst e)) gt) (awaiting m)) as [[[a0 k0] t0] |] eqn:Ef; [| reflexivity].
        apply find_some in Ef as [He Ea]. cbn in Ea. apply same_path_true in Ea. subst a0.
        unfold rehome_waiter. cbn [option_map]. rewrite (rehome_task_same g2 u0 t0); [reflexivity |]. rewrite (Wp gt k0 t0 hgt He Hgt), Uh. intro E; apply Ng2; symmetry; exact E.
      - intros e _ Ee. apply same_path_true in Ee. rewrite Ee. destruct (same_path gt g2) eqn:E; [apply same_path_true in E; congruence | reflexivity]. }
    assert (Wg2 : woken (awaiting mL) g2 (Ok v2) None = woken (awaiting m) g2 (Ok v2) None).
    { rewrite Ew. unfold woken, unwaited. rewrite find_filter_keep_in; [reflexivity |].
      intros e _ Ee. apply same_path_true in Ee. rewrite Ee. destruct (same_path g2 gt) eqn:E; [apply same_path_true in E; contradiction | reflexivity]. }
    assert (Mgt : map (rehome_task g2 u0) (woken (awaiting m) gt (Ok 0) (leave_at m gt)) = woken (awaiting m) gt (Ok 0) (leave_at m gt)).
    { apply map_id_in. intros w0 Hw0. apply rehome_task_same. rewrite (woken_group m gt _ _ w0 Wp Hw0 ltac:(rewrite Hgt; discriminate)), Ugt.
      intro E; apply Ng2; symmetry; exact E. }
    apply alike_by_find; [apply W21 | apply W12 | | | | | |].
    + (* tasks *)
      rewrite At, Et, Et', Wgt, Wg2, Kt.
      assert (Hu0 : In u (without i (tasks m))) by (apply (in_without (tasks m) i j); [congruence | exact Hj]).
      apply In_nth_error in Hu0 as [j' Hj'].
      pose proof (without_perm (without i (tasks m)) j' u Hj') as P0.
      set (Rest := without j' (without i (tasks m))) in *.
      assert (Pa : Permutation (without j1 (woken (awaiting m) gt (Ok 0) (leave_at m gt) ++ without i (tasks m)))
                               (woken (awaiting m) gt (Ok 0) (leave_at m gt) ++ Rest)).
      { rewrite <- Et. apply (without_of_perm _ _ j1 u Hj1). rewrite Et.
        eapply Permutation_trans; [apply Permutation_app_head, P0 | apply Permutation_sym, Permutation_middle]. }
      assert (Pj : Permutation (without j (tasks m)) (t :: Rest)).
      { apply (without_of_perm _ _ j u Hj). eapply Permutation_trans; [apply (without_perm _ i t Hi) |].
        eapply Permutation_trans; [apply perm_skip, P0 | apply perm_swap]. }
      assert (Pb : Permutation (without i2 (woken (awaiting m) g2 (Ok v2) None ++ map (rehome_task g2 u0) (without j (tasks m))))
                               (woken (awaiting m) g2 (Ok v2) None ++ map (rehome_task g2 u0) Rest)).
      { rewrite <- Kt. apply (without_of_perm _ _ i2 t Hi2). rewrite Kt.
        eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, Pj |]. cbn [map]. rewrite Rt.
        apply Permutation_sym, Permutation_middle. }
      eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, Pa |].
      eapply Permutation_trans; [| apply Permutation_app_head, Permutation_sym, Pb].
      rewrite map_app, Mgt. apply Permutation_app_swap_app.
    + (* waiters *)
      rewrite Aw, Ew, Ew', Kw. unfold unwaited.
      rewrite !filter_map_swap, !filter_filter_and. apply Permutation_refl'. f_equal. apply filter_ext. intros [[a0 b0] t0]. cbn. apply andb_comm.
    + rewrite Ai, Ei, Ei', Ki. apply Permutation_refl.
    + rewrite Ax, Ex, Ex', Kx. rewrite filter_comm2. apply up_to_refl, aside_alike_refl.
    + rewrite Av, Ev, Ev', Kv. apply Permutation_refl.
    + (* groups *)
      intro y. rewrite Af, Eg', Kf, Eg.
      destruct (same_path y g2) eqn:Ey2.
      * apply same_path_true in Ey2. subst y. destruct (same_path g2 gt) eqn:E1; [apply same_path_true in E1; contradiction |].
        destruct (same_path g2 []) eqn:E2; [apply same_path_true in E2; contradiction |]. exact Logic.I.
      * destruct (same_path y u0) eqn:Eyu.
        -- apply same_path_true in Eyu. subst y. destruct (same_path u0 gt) eqn:E1; [apply same_path_true in E1; contradiction |].
           destruct (same_path u0 []) eqn:E2; [apply same_path_true in E2; contradiction |].
           cbn. unfold group_alike, layer_alike. cbn. repeat split; try reflexivity; try tauto. intro f. rewrite FLA, FLK. reflexivity.
        -- destruct (same_path y gt) eqn:Eyt; [exact Logic.I |].
           destruct (same_path y []) eqn:Eyr.
           ++ apply same_path_true in Eyr. subst y. cbn [option_map]. rewrite reup_same.
              ** apply root_after_alike.
                 --- fold gt. unfold made_of. rewrite FgtK, Hgt. reflexivity.
                 --- intro f. rewrite ELL, ELL'. fold gt. unfold root_joined, layer_of. rewrite FgtK, Hgt.
                     rewrite Kf. destruct (same_path [] g2) eqn:E1; [apply same_path_true in E1; symmetry in E1; contradiction |].
                     destruct (same_path [] u0) eqn:E2; [apply same_path_true in E2; symmetry in E2; contradiction |]. rewrite Er. reflexivity.
              ** unfold root_after. cbn. apply find_group_some in Er as [Inr Gr]. pose proof T as (_ & Ur & _). unfold up_of in Ur.
                 rewrite <- Gr, (find_group_in m hr Nm Inr) in Ur. rewrite Ur, Gr. intro E; apply Ng2; symmetry; exact E.
           ++ apply opt_alike_refl.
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
            exists i2, nth_error (tasks K2) i2 = Some t /\ In (do_edit K2 i2 (Kept g1 (Ok v1) p1 v1)) (enabled K2) /\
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
              exists j1, nth_error (tasks K1) j1 = Some u /\ In (do_edit K1 j1 (Kept g2 (Ok v2) p2 v2)) (enabled K1) /\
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
    assert (S21 : In (do_edit K1 j1 (Kept g2 (Ok v2) p2 v2)) (enabled K1)).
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
               N12 NE1 FR2 NAr2 ORg1 O1R).
Qed.

(* One round kept inside the other. *)
Lemma meet_kept_kept_inside m i t j u e1 e2 g1 r1 p1 v1 g2 r2 p2 v2 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Kept g1 r1 p1 v1 -> resolve m u e2 = Kept g2 r2 p2 v2 ->
  within m g1 g2 = true \/ within m g2 g1 = true ->
  meet (do_edit m i (Kept g1 r1 p1 v1)) (do_edit m j (Kept g2 r2 p2 v2)).
Admitted.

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

Local Abbreviation reached_next := (DiamondGroups.reached_next improve final cells_of rule declare).
Local Abbreviation joins_spec := (DiamondGroups.joins_spec improve).

(* Where a round's layer joins whole, its join goes through. *)
Lemma kept_join_inl y j g r p h hu :
  find_group y g = Some h -> find_group y (up h) = Some hu -> g <> [] -> tree y ->
  (forall f w, find (layer h) f = Some w -> joins_well (answered y j g r p) (up h) hu f w) ->
  exists y1, join_into improve (answered y j g r p) (up_of y g) (layer_of y g) = inl y1.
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
  destruct (view_layer_spec improve final cells_of rule declare (layer h)) as [Nv Mv]. unfold keys in Nv.
  assert (Nx : NoDup (map fst (rev (view_layer (layer h))))) by (rewrite map_rev; apply NoDup_rev; assumption).
  destruct (joins_spec (answered y j g r p) (up h) hu (rev (view_layer (layer h))) HuA Nx) as (y1 & L & J & _).
  { intros f w Hin. rewrite <- in_rev in Hin. apply Mv in Hin. apply AW, Hin. }
  exists y1. exact J.
Qed.

(* The step of a group inside the round. *)
Lemma meet_kept_plan_inside m j u e c r pp v g h p :
  reached m -> nth_error (tasks m) j = Some u -> decide m j u = Some e -> resolve m u e = Kept c r pp v ->
  find_group m g = Some h -> g <> [] -> settled m g = true -> plan_of m g h = Some p -> within m (group_of u) g = false ->
  within m g (group_of u) = true ->
  meet (do_edit m j (Kept c r pp v)) (do_plan m g p).
Admitted.

Lemma meet_kept_plan m j u e c r pp v g h p :
  reached m -> nth_error (tasks m) j = Some u -> decide m j u = Some e -> resolve m u e = Kept c r pp v ->
  find_group m g = Some h -> g <> [] -> settled m g = true -> plan_of m g h = Some p -> within m (group_of u) g = false ->
  meet (do_edit m j (Kept c r pp v)) (do_plan m g p).
Proof.
  intros R Hj D Re Hg Nh Sg Pl Ou.
  destruct (within m g (group_of u)) eqn:Ogu; [apply (meet_kept_plan_inside m j u e c r pp v g h p); assumption |].
  destruct (kept_facts m j u e c r pp v R Hj D Re) as (hc & q & key & x & s & Ee & Gu & Er & Hc & Kh & _).
  subst r. rewrite Gu in Ou, Ogu.
  destruct (gctx m R) as (W & Ps & X & L & Tr & I & Rt & Sh). destruct (gctx_rounds m R) as (Sb & _ & Lw).
  pose proof (reached_owned_in_try improve final cells_of rule declare m R) as Ot.
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _).
  pose proof Hg as Hg'. apply find_group_some in Hg' as [Hin Gh].
  assert (Fg : found m g) by (unfold found; rewrite Hg; discriminate).
  set (P0 := do_plan m g p).
  assert (G2 : group_step m g = Some P0) by (rewrite group_step_plan, Sg, Hg, Pl; reflexivity).
  assert (E2 : In P0 (enabled m)) by (apply (enabled_group improve final cells_of rule declare m h P0 Hin); rewrite Gh; assumption).
  pose proof (reached_next m P0 R E2) as R2.
  set (K := do_edit m j (Kept c (Ok v) pp v)).
  assert (R1 : reached K) by (apply (reached_edit m j u e); assumption).
  assert (St : step_task m j u <> None) by (rewrite (step_decide improve final cells_of rule declare m j u Nm), D; cbn; discriminate).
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
  assert (OcH : within m c (home m g) = false) by (rewrite <- Gu; apply (task_off_line m g j u W Sb Fg Hj St); rewrite Gu; exact Ou).
  destruct (planned_round m g h p c hc hu R R2 Hg Nh Pl Hc Nc Hu Ou Ogu OcH) as (HcP & (hb & HbP & Jp) & AP & WP).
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
    assert (Kf : kept_for m K g)
      by (apply (kept_kept_for m j u c v pp hc hu q key x s g W W1 Sb Tr Tr1 Lw Ot Sh Hj St Gu Hc Kh Nc Hu AW Fg Ou Ogu)).
    destruct (group_after m K g h p R R1 Kf Hg Nh Sg Pl) as (p1 & Lk & E3).
    pose proof (reached_next _ _ R1 E3) as R3. destruct (gctx _ R3) as (W3 & _). pose proof W3 as (_ & N3 & _).
    exists (do_plan K g p1), (do_edit P0 j2 (Kept c (Ok v) pp v)). split; [right; exact E3 | split; [right; exact E4 |]].
    pose proof (plan_facts m g h p T Fg Pl) as Pf.
    pose proof (wf_keepable m W) as Kp.
    unfold P0 in *. destruct p as [i t b kk | j0 t | sa c' w r | v1 | q1 key1 y1 st1];
      destruct p1 as [i1 t1 b1 kk1 | j1 t1 | sa1 c1 w1 r1 | v2 | q2 key2 y2 st2]; cbn in Lk; try contradiction; cbn [do_plan] in *.
    + (* a trial opened *)
      destruct Lk as (-> & -> & -> & _ & Hi1). destruct Pf as (Hi & _ & Gt & _).
      assert (Ft : found m (group_of t)) by (apply (tasks_in m t W); eapply nth_error_In; eassumption).
      assert (Wt : within m (group_of t) g = true) by (rewrite <- Gt; apply attempt_of_within).
      assert (Nt : group_of t <> []) by (apply X; eapply nth_error_In; eassumption).
      assert (Otc : within m (group_of t) c = false).
      { destruct (within m (group_of t) c) eqn:E; [| reflexivity]. exfalso.
        destruct (comparable_within m (group_of t) g c T Ft Wt E) as [E' | E']; [rewrite E' in Ogu | rewrite E' in Ou]; discriminate. }
      assert (Oct : within m c (group_of t) = false).
      { destruct (within m c (group_of t)) eqn:E; [| reflexivity]. rewrite (within_trans m c (group_of t) g T Fc E Wt) in Ou. discriminate. }
      assert (Kt : kept_for m K (group_of t))
        by (apply (kept_kept_for m j u c v pp hc hu q key x s (group_of t) W W1 Sb Tr Tr1 Lw Ot Sh Hj St Gu Hc Kh Nc Hu AW Ft Oct Otc)).
      apply (open_kept_alike m i t b kk i1 j u c pp v hc hu q key x s j2 W W1 W2 Rt Hj Gu Hj2 Hc Kh Nc Hu AW N3 N4 Hi Hi1 Ft Nt Otc Oct Kt).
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
      assert (Oc'c : within m c' c = false).
      { destruct (within m c' c) eqn:E; [| reflexivity]. exfalso.
        destruct (comparable_within m c' g c T Fc' Cg E) as [E' | E']; [rewrite E' in Ogu | rewrite E' in Ou]; discriminate. }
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
      apply (ended_kept_alike m c' w r j u j2 c pp v hc hu q key x s W WE W1 I Sh Hc Kh Nc Hu Hj Gu Hj2E AW AWE NKE NE1 Fc' Nc' Oc'c Occ).
    + (* [g] kept *)
      subst v2. pose proof Hg as Hg2. apply find_group_some in Hg2 as [Ing Gg].
      assert (Fug : found m (up h)) by (destruct T as (_ & _ & Tu & _); apply (Tu h Ing); rewrite Gg; exact Nh).
      destruct (find_group m (up h)) as [hg' |] eqn:Hug; [| contradiction].
      pose proof Hc as Hc'. apply find_group_some in Hc' as [Inc Gc].
      apply (keep_kept_alike m g v1 h hg' j u c pp v hc hu q key x s j2 W W2 W1 Pf Hg Nh Hug Hj Gu Hj2 Hc Kh Nc Hu Ogu Ou AW);
        [| | exact N3 | exact N4].
      * intros hb' f0 w0 E H0. change (find_group (keep m g v1) u0 = Some hb') in E. rewrite HbP in E. injection E as <-. apply AWP, H0.
      * intros f0 Hf0. apply (round_apart_layers m g h hc f0 W Tr Lw Ot L Rt Hg Pf Nh Inc ltac:(rewrite Gc; exact Nc) ltac:(rewrite Gc; exact OcH) Hf0).
    + (* the round [g] started again *)
      destruct Lk as (-> & -> & -> & ->).
      apply (again_kept_alike m g q1 key1 y1 st1 j u c pp v hc hu q key x s j2 W W2 W1 Nh Fg Hj Gu Hj2 Hc Kh Nc Hu AW Ou Ogu N3 N4).
Qed.

End DiamondRounds.

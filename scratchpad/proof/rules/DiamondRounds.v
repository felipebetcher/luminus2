(* The diamond where a round is kept as its rule answers (`Kept`): what
   still runs in it goes on in its frame.

   A round kept is its answer set and the task that gave it gone
   (`answered`, a simple edit), then the round kept into the group around
   (`keep`). Its layer joins there whole (`kept_fields`), or a join refuses
   and the attempt around fails (`kept_split`), which takes the answer
   with it (`drop_answered_alike`). The six cases of the diamond with a
   round kept are at the end. A leave, a drop and a simple step of a task
   outside the round are proved; a tell into the group the round is kept
   into meets the keep there, and where one order refuses the machine the
   other order reaches is consistent and holds both values, so they join.
   Admitted: a task inside the round, which goes on in the group around
   and must decide as it did; another round kept; a group's step. *)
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
Lemma merged_swap c o v w :
  (forall o', o = Some o' -> improve c o' v <> None) -> (forall o' w', o = Some o' -> w = Some w' -> improve c o' w' <> None) ->
  merged c (merged c o (Some v)) w = merged c (merged c o w) (Some v).
Proof.
  intros N1 N2. unfold DiamondGroups.merged. pose proof laws as (_ & Cm & As).
  destruct o as [o' |], w as [w' |]; cbn.
  - specialize (N1 o' eq_refl). specialize (N2 o' w' eq_refl eq_refl).
    destruct (improve c o' v) as [a |] eqn:Ea; [| contradiction]. destruct (improve c o' w') as [b |] eqn:Eb; [| contradiction].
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
           apply Nat.eqb_eq in Ef. subst f0. rewrite FB. apply merged_swap; [exact N1 |].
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

Lemma meet_kept_kept m i t j u e1 e2 g1 r1 p1 v1 g2 r2 p2 v2 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Kept g1 r1 p1 v1 -> resolve m u e2 = Kept g2 r2 p2 v2 ->
  meet (do_edit m i (Kept g1 r1 p1 v1)) (do_edit m j (Kept g2 r2 p2 v2)).
Admitted.

Lemma meet_kept_plan m j u e c r pp v g h p :
  reached m -> nth_error (tasks m) j = Some u -> decide m j u = Some e -> resolve m u e = Kept c r pp v ->
  find_group m g = Some h -> g <> [] -> settled m g = true -> plan_of m g h = Some p -> within m (group_of u) g = false ->
  meet (do_edit m j (Kept c r pp v)) (do_plan m g p).
Admitted.

End DiamondRounds.

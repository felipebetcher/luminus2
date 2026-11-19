(* The diamond where a round is kept as its rule answers (`Kept`): what
   still runs in it goes on in its frame.

   A round kept is its answer set and the task that gave it gone
   (`answered`, a simple edit), then the round kept into the group around
   (`keep`). Its layer joins there whole (`kept_fields`), or a join refuses
   and the attempt around fails (`kept_split`), which takes the answer
   with it (`drop_answered_alike`). The six cases of the diamond with a
   round kept are stated at the end and admitted: a task inside the round
   goes on in the group around, where it must decide as it did. *)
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


Lemma upto_round_in m m' l : (forall y, In y l -> kind_of m' y = kind_of m y) -> upto_round m' l = upto_round m l.
Proof. induction l as [| y l IH]; intro K; simpl; [reflexivity |]. rewrite (K y (or_introl eq_refl)), IH; [reflexivity |]. intros; apply K; right; assumption. Qed.

Lemma upto_round_sub m l y : In y (upto_round m l) -> In y l.
Proof. induction l as [| x l IH]; simpl; [tauto |]. destruct (kind_of m x); simpl; intuition. Qed.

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
  rewrite (upto_round_in m _ l Kd). apply held_in_layers. intros y Hy. apply upto_round_sub in Hy.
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

(* ------------------------------------------------------------ the cases *)

Lemma meet_absorb_kept m i t j u e1 e2 why g2 r2 p2 v2 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Drop (attempt_of m (group_of t)) why -> resolve m u e2 = Kept g2 r2 p2 v2 ->
  within m (group_of u) (attempt_of m (group_of t)) = true ->
  meet (do_edit m i (Drop (attempt_of m (group_of t)) why)) (do_edit m j (Kept g2 r2 p2 v2)).
Admitted.

Lemma meet_simple_kept m i t j u e1 e2 ts gn k ng nw ni g2 r2 p2 v2 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Simple ts gn k ng nw ni -> resolve m u e2 = Kept g2 r2 p2 v2 ->
  meet (do_edit m i (Simple ts gn k ng nw ni)) (do_edit m j (Kept g2 r2 p2 v2)).
Admitted.

Lemma meet_drop_kept m i t j u e1 e2 why g2 r2 p2 v2 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Drop (attempt_of m (group_of t)) why -> resolve m u e2 = Kept g2 r2 p2 v2 ->
  within m (group_of u) (attempt_of m (group_of t)) = false ->
  meet (do_edit m i (Drop (attempt_of m (group_of t)) why)) (do_edit m j (Kept g2 r2 p2 v2)).
Admitted.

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

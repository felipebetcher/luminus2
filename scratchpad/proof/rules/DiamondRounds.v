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
  (exists f w, do_edit m j (Kept g r p v) = drop (answered m j g r p) (attempt_of m (up h)) (Some (Clash f w))) \/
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
  destruct (joins mA (up h) (rev (view_layer (layer h)))) as [m1 | [f w]] eqn:J.
  - right. intros f w Hw. destruct (view_layer_spec improve final cells_of rule declare (layer h)) as [Nv Mv]. unfold keys in Nv.
    assert (Nx : NoDup (map fst (rev (view_layer (layer h))))) by (rewrite map_rev; apply NoDup_rev; assumption).
    apply (joins_inl_well mA (up h) hu _ m1 HuA Nx J). apply -> in_rev. apply Mv. exact Hw.
  - left. exists f, w. unfold conflict. unfold mA at 2. rewrite attempt_of_answered. reflexivity.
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
Admitted.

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

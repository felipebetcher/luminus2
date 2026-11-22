(* Every machine a conductor reaches satisfies `wf`.

   The proof is by induction on `reaches`: `wf` holds of every
   conductor, and every step enabled from a machine that satisfies `wf`
   gives one that does. A step is a composition of a few edits (replace a
   task, set a group, tell, clear a group, rehome, resume, keep, open an
   attempt, enter a rule, start a round again, choose an item), and each
   invariant has its own lemma for each edit, so that an invariant added
   later is a matter of adding its lemmas.

   `chain` and `within` climb with fuel equal to the number of groups.
   The lemmas on climbing below show that a climb that reaches Root
   visits no group twice, so the fuel of any machine whose groups hold
   the climb is enough: this is what lets a step that removes groups keep
   `tree`. *)
From Stdlib Require Import List Arith Bool Lia Permutation.
From Proof Require Import Design Machine Invariants Respect.
Import ListNotations.

Section Preserved.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable whole : nat -> option nat.
Variable cells_of : nat -> list nat.
Variable shape_of : nat -> shape.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
(* Each fact's join is a join: a tell then keeps every stretch of layers
   joining. *)
Hypothesis laws : join_laws improve.

(* ------------------------------------------------------------ lists *)

Lemma nodup_map_inj {A B} (f : A -> B) (l : list A) x y :
  NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  induction l as [| z l IH]; simpl; intros N Hx Hy E; [contradiction |].
  inversion N as [| ? ? Nz Nl]; subst.
  destruct Hx as [<- | Hx], Hy as [<- | Hy]; auto.
  - exfalso. apply Nz. rewrite E. apply in_map. assumption.
  - exfalso. apply Nz. rewrite <- E. apply in_map. assumption.
Qed.

Lemma within_iff m g a : within m g a = true <-> In a (chain m g).
Proof.
  unfold within. rewrite existsb_exists. split.
  - intros (x & Hx & E). apply same_path_true in E. subst. assumption.
  - intro H. exists a. split; [assumption | apply same_path_refl].
Qed.

(* ------------------------------------------------------------ climbing *)

Lemma climb_root n m : up_of m [] = [] -> climb n m [] = [[]].
Proof. intro R. destruct n; simpl; [reflexivity |]. rewrite R. reflexivity. Qed.

Lemma climb_not_nil n m g : climb n m g <> [].
Proof. destruct n; simpl; [discriminate | destruct (same_path _ _); discriminate]. Qed.

(* A climb through [x] goes on from [x] as a climb of its own. *)
Lemma climb_split n m y x :
  In x (climb n m y) -> exists l k, climb n m y = l ++ climb k m x /\ ~ In x l /\ k + length l = n.
Proof.
  revert y; induction n as [| n IH]; intros y H; simpl in H.
  - destruct H as [<- | []]. exists [], 0. simpl. auto.
  - destruct (list_eq_dec Nat.eq_dec y x) as [<- | Hne].
    + exists [], (S n). simpl. auto.
    + destruct (same_path (up_of m y) y) eqn:E.
      * destruct H as [<- | []]; contradiction.
      * destruct H as [<- | H]; [contradiction |].
        destruct (IH _ H) as (l & k & E1 & N1 & L1).
        exists (y :: l), k. simpl. rewrite E, E1. split; [reflexivity |].
        split; [intros [-> | Hl]; contradiction | lia].
Qed.

(* A climb that reaches Root ends there. *)
Lemma climb_last n m y : In [] (climb n m y) -> up_of m [] = [] -> exists l, climb n m y = l ++ [[]].
Proof.
  intros H R. destruct (climb_split n m y [] H) as (l & k & E & _ & _). rewrite climb_root in E by assumption.
  exists l. assumption.
Qed.

(* A climb that reaches Root visits no group twice. *)
Lemma climb_nodup n m g : up_of m [] = [] -> In [] (climb n m g) -> NoDup (climb n m g).
Proof.
  intro R. revert g; induction n as [| n IH]; intros g H; simpl in *.
  - constructor; [intros [] | constructor].
  - destruct (same_path (up_of m g) g) eqn:E; [constructor; [intros [] | constructor] |].
    destruct H as [H0 | H]; [subst g; rewrite R in E; discriminate |].
    constructor; [| apply IH; assumption].
    intro Hg. destruct (climb_split n m (up_of m g) g Hg) as (l & k & E1 & _ & L1).
    destruct (climb_last n m (up_of m g) H R) as [l2 E2].
    assert (Hk : In [] (climb k m g)).
    { pose proof (app_removelast_last [] (climb_not_nil k m g)) as E3.
      rewrite E1, E3, app_assoc in E2. apply app_inj_tail in E2 as [_ E4].
      rewrite E3, E4. apply in_or_app. right. left. reflexivity. }
    pose proof (climb_stable k (S (length l)) m g Hk R) as S1.
    replace (k + S (length l)) with (S n) in S1 by lia.
    pose proof (f_equal (@length _) S1) as L2. simpl in L2. rewrite E in L2. simpl in L2. rewrite E1, length_app in L2. lia.
Qed.

(* A climb that reaches Root reaches it with one step of fuel less than
   its length. *)
Lemma climb_fuel n m g : up_of m [] = [] -> In [] (climb n m g) -> In [] (climb (pred (length (climb n m g))) m g).
Proof.
  intro R. revert g; induction n as [| n IH]; intros g H; simpl in *; [assumption |].
  destruct (same_path (up_of m g) g) eqn:E.
  - destruct H as [<- | []]. simpl. left. reflexivity.
  - simpl. destruct H as [H0 | H]; [subst g; rewrite R in E; discriminate |].
    pose proof (IH _ H) as H1. destruct (length (climb n m (up_of m g))) eqn:L.
    + apply length_zero_iff_nil in L. rewrite L in H. contradiction.
    + simpl in H1 |- *. rewrite E. right. assumption.
Qed.

(* A climb that reaches Root through groups of [m] reaches it within
   the fuel [chain] gives: it visits each group once. *)
Lemma chain_root_fuel m g n :
  up_of m [] = [] -> In [] (climb n m g) -> (forall x, In x (climb n m g) -> In x (map gid (groups m))) ->
  In [] (chain m g).
Proof.
  intros R H Hall. pose proof (climb_nodup n m g R H) as N.
  pose proof (NoDup_incl_length N Hall) as L. rewrite length_map in L.
  pose proof (climb_fuel n m g R H) as F. unfold chain.
  set (p := pred (length (climb n m g))) in *.
  replace (length (groups m)) with (p + (length (groups m) - p)) by lia.
  rewrite (climb_stable p _ m g F R). assumption.
Qed.

(* ------------------------------------------------------------ trees *)

Lemma find_gid m h : names_once m -> In h (groups m) -> find_group m (gid h) = Some h.
Proof.
  intros N Hin. unfold find_group. destruct (List.find (fun x => same_path (gid x) (gid h)) (groups m)) as [x |] eqn:E.
  - apply find_some in E as [Hx Ex]. apply same_path_true in Ex. f_equal. apply (nodup_map_inj gid (groups m)); assumption.
  - exfalso. apply (find_none _ _ E) in Hin. rewrite same_path_refl in Hin. discriminate.
Qed.

Lemma up_of_gid m h : names_once m -> In h (groups m) -> up_of m (gid h) = up h.
Proof. intros N Hin. unfold up_of. rewrite (find_gid m h N Hin). reflexivity. Qed.

Lemma kind_of_gid m h : names_once m -> In h (groups m) -> kind_of m (gid h) = kind h.
Proof. intros N Hin. unfold kind_of. rewrite (find_gid m h N Hin). reflexivity. Qed.

Lemma found_in_gids m g : find_group m g <> None <-> In g (map gid (groups m)).
Proof.
  split.
  - intro H. destruct (find_group m g) as [h |] eqn:E; [| contradiction].
    apply find_group_some in E as [Hin <-]. apply in_map. assumption.
  - intros Hin E. apply in_map_iff in Hin as (h & <- & Hin). unfold find_group in E.
    apply (find_none _ _ E) in Hin. rewrite same_path_refl in Hin. discriminate.
Qed.

(* Each up a group: a climb from a group stays among groups. *)
Definition ups_found (m : machine) :=
  forall h, In h (groups m) -> gid h <> [] -> find_group m (up h) <> None /\ up h <> gid h.

Lemma climb_found n m g :
  up_of m [] = [] -> ups_found m -> find_group m g <> None -> forall x, In x (climb n m g) -> find_group m x <> None.
Proof.
  intros R U. revert g; induction n as [| n IH]; intros g Hg x Hx; simpl in Hx.
  - destruct Hx as [<- | []]. assumption.
  - destruct (same_path (up_of m g) g) eqn:E; [destruct Hx as [<- | []]; assumption |].
    destruct Hx as [<- | Hx]; [assumption |]. apply (IH (up_of m g)); [| assumption].
    destruct (find_group m g) as [h |] eqn:F; [| contradiction]. pose proof F as F'.
    apply find_group_some in F' as [Hin Hid]. unfold up_of. rewrite F.
    destruct (list_eq_dec Nat.eq_dec g []) as [-> | Hne].
    + unfold up_of in R. rewrite F in R. rewrite R. intro C. unfold up_of in E. rewrite F, R in E. discriminate.
    + apply U; [assumption | rewrite Hid; assumption].
Qed.

Lemma tree_intro m :
  find_group m [] <> None -> up_of m [] = [] -> ups_found m ->
  (forall h, In h (groups m) -> exists n, In [] (climb n m (gid h))) -> tree m.
Proof.
  intros F R U C. split; [assumption | split; [assumption | split; [assumption |]]].
  intros h Hin. destruct (C h Hin) as [n Hn]. apply (chain_root_fuel m (gid h) n R Hn).
  intros x Hx. apply found_in_gids. apply (climb_found n m (gid h) R U); [| assumption].
  apply found_in_gids, in_map, Hin.
Qed.

Lemma tree_ups m : tree m -> ups_found m.
Proof. intros (_ & _ & U & _). exact U. Qed.

Lemma chain_climb_nonroot m h :
  tree m -> names_once m -> In h (groups m) -> gid h <> [] -> chain m (gid h) = gid h :: chain m (up h).
Proof.
  intros T N Hin Hne. pose proof T as (_ & R & U & C). pose proof (C h Hin) as Ch.
  unfold chain in *. destruct (length (groups m)) as [| k] eqn:L.
  - destruct (groups m); [contradiction | discriminate].
  - simpl in Ch |- *. rewrite (up_of_gid m h N Hin) in Ch |- *.
    destruct (same_path (up h) (gid h)) eqn:E; [apply same_path_true in E; destruct (U h Hin Hne); contradiction |].
    f_equal. destruct Ch as [Ch | Ch]; [exfalso; apply Hne; congruence |].
    pose proof (climb_stable k 1 m (up h) Ch R) as S1. rewrite Nat.add_1_r in S1. symmetry. assumption.
Qed.

(* Along a chain, the chain of a group on it is a part of it. *)
Lemma chain_sub m y x a :
  tree m -> find_group m y <> None -> In x (chain m y) -> In a (chain m x) -> In a (chain m y).
Proof.
  intros T Fy Hx Ha. pose proof T as (_ & R & _ & _). pose proof (tree_root_in m y T Fy) as Ry.
  unfold chain in *. destruct (climb_split _ m y x Hx) as (l & k & E & _ & L).
  assert (Rk : In [] (climb k m x)).
  { destruct (climb_last _ m y Ry R) as [l2 E2]. rewrite E2 in E.
    pose proof (app_removelast_last [] (climb_not_nil k m x)) as E3. rewrite E3, app_assoc in E.
    apply app_inj_tail in E as [_ E4]. rewrite E3, <- E4. apply in_or_app. right. left. reflexivity. }
  rewrite E. apply in_or_app. right.
  replace (length (groups m)) with (k + length l) in Ha by lia. rewrite (climb_stable k _ m x Rk R) in Ha. assumption.
Qed.


Lemma up_of_root_or_found m x : tree m -> up_of m x = [] \/ find_group m (up_of m x) <> None.
Proof.
  intros (A & R & U & _). unfold up_of in *. destruct (find_group m x) as [h |] eqn:E; [| left; reflexivity].
  pose proof E as E'. apply find_group_some in E' as [Hin Hid].
  destruct (list_eq_dec Nat.eq_dec (gid h) []) as [Hr | Hr].
  - left. rewrite Hr in Hid. subst x. rewrite E in R. assumption.
  - right. apply U; assumption.
Qed.

(* In a tree every climb comes to Root, a group's or not. *)
Lemma chain_root_all m x : tree m -> In [] (chain m x).
Proof.
  intro T. destruct (find_group m x) as [h |] eqn:F; [apply tree_root_in; [assumption | rewrite F; discriminate] |].
  pose proof T as (A & R & _ & _). unfold chain. destruct (length (groups m)) eqn:L.
  - destruct (groups m) eqn:Eg; [| discriminate]. exfalso. apply A. unfold find_group. rewrite Eg. reflexivity.
  - simpl. assert (Hu : up_of m x = []) by (unfold up_of; rewrite F; reflexivity). rewrite Hu.
    destruct (same_path [] x) eqn:E; [apply same_path_true in E; left; symmetry; assumption |].
    right. rewrite climb_root by assumption. left. reflexivity.
Qed.

(* ------------------------------------------------------------ the conductor *)

Lemma map_fst_combine {A B} (l : list A) (l' : list B) : length l = length l' -> map fst (combine l l') = l.
Proof. revert l'; induction l as [| x l IH]; intros [| y l'] E; simpl in *; try discriminate; [reflexivity |]. f_equal. apply IH. lia. Qed.

Lemma map_snd_combine {A B} (l : list A) (l' : list B) : length l = length l' -> map snd (combine l l') = l'.
Proof. revert l'; induction l as [| x l IH]; intros [| y l'] E; simpl in *; try discriminate; [reflexivity |]. f_equal. apply IH. lia. Qed.

Section Conductor.
Variables (blocks : list nat) (given : list (nat * nat)) (answered : list (nat * result)).
Let asked := filter (fun b => negb (existsb (fun e => Nat.eqb (fst e) b) answered)) (nodup Nat.eq_dec blocks).
Let bs := combine (seq 0 (length asked)) asked.
Let c := conductor blocks given answered.

Lemma conductor_groups : groups c = map (fun e => Group [fst e] [] (Block (snd e)) [] [] None [] []) bs ++ [Group [] [] Root given [] None [] []].
Proof. reflexivity. Qed.

Lemma bs_fst : map fst bs = seq 0 (length asked).
Proof. apply map_fst_combine. apply length_seq. Qed.

Lemma bs_snd : map snd bs = asked.
Proof. apply map_snd_combine. apply length_seq. Qed.

Lemma asked_nodup : NoDup asked.
Proof. apply NoDup_filter, NoDup_nodup. Qed.

Lemma conductor_group_cases h :
  In h (groups c) ->
  (h = Group [] [] Root given [] None [] []) \/
  (exists i q, h = Group [i] [] (Block q) [] [] None [] [] /\ In (i, q) bs).
Proof.
  rewrite conductor_groups. intro H. apply in_app_iff in H as [H | [H | []]]; [right | left; symmetry; assumption].
  apply in_map_iff in H as ([i q] & <- & Hin). exists i, q. auto.
Qed.

Lemma conductor_names : names_once c.
Proof.
  unfold names_once. rewrite conductor_groups, map_app, map_map. simpl.
  replace (map (fun x => [fst x]) bs) with (map (fun i => [i]) (map fst bs)) by (rewrite map_map; reflexivity).
  rewrite bs_fst. generalize (seq_NoDup (length asked) 0). generalize (seq 0 (length asked)) as l.
  induction l as [| i l IH]; intro N; simpl; [constructor; [intros [] | constructor] |].
  inversion N; subst. constructor; [| apply IH; assumption].
  intro H. apply in_app_iff in H as [H | [H | []]]; [| discriminate].
  apply in_map_iff in H as (j & E & Hj). injection E as ->. contradiction.
Qed.

Lemma conductor_up_of g : up_of c g = [].
Proof.
  unfold up_of. destruct (find_group c g) as [h |] eqn:E; [| reflexivity].
  apply find_group_some in E as [Hin _]. destruct (conductor_group_cases h Hin) as [-> | (i & q & -> & _)]; reflexivity.
Qed.

Lemma conductor_root : find_group c [] = Some (Group [] [] Root given [] None [] []).
Proof.
  apply (find_gid c (Group [] [] Root given [] None [] [])); [apply conductor_names |]. rewrite conductor_groups. apply in_or_app. right. left. reflexivity.
Qed.

Lemma conductor_kind_of g : kind_of c g = Root \/ exists q, kind_of c g = Block q.
Proof.
  unfold kind_of. destruct (find_group c g) as [h |] eqn:E; [| left; reflexivity].
  apply find_group_some in E as [Hin _]. destruct (conductor_group_cases h Hin) as [-> | (i & q & -> & _)];
    [left | right; exists q]; reflexivity.
Qed.

Lemma conductor_layer_of g : g <> [] -> layer_of c g = [].
Proof.
  intro Hg. unfold layer_of. destruct (find_group c g) as [h |] eqn:E; [| reflexivity].
  apply find_group_some in E as [Hin Hid]. destruct (conductor_group_cases h Hin) as [-> | (i & q & -> & _)];
    [simpl in Hid; subst; contradiction | reflexivity].
Qed.

Lemma conductor_tree : tree c.
Proof.
  apply tree_intro.
  - rewrite conductor_root. discriminate.
  - apply conductor_up_of.
  - intros h Hin Hne. destruct (conductor_group_cases h Hin) as [-> | (i & q & -> & _)]; [contradiction |].
    simpl. rewrite conductor_root. split; discriminate.
  - intros h _. exists 1. simpl. rewrite conductor_up_of. destruct (same_path [] (gid h)) eqn:E; simpl.
    + apply same_path_true in E. left. symmetry. assumption.
    + right. left. reflexivity.
Qed.

Lemma join_all_short f vs : length vs <= 1 -> join_all improve f vs <> None.
Proof. destruct vs as [| v [| w vs]]; simpl; intros L; [discriminate | discriminate | lia]. Qed.

Lemma conductor_consistent : consistent improve c.
Proof.
  intros g f. apply join_all_short.
  assert (Ch : chain c g = [g] \/ (g <> [] /\ chain c g = [g; []])).
  { unfold chain. rewrite conductor_groups, length_app. simpl. rewrite Nat.add_1_r. simpl.
    rewrite conductor_up_of. destruct (list_eq_dec Nat.eq_dec g []) as [-> | Hne]; [left; reflexivity |].
    destruct (same_path [] g) eqn:E; [apply same_path_true in E; symmetry in E; contradiction |].
    right. split; [assumption |]. rewrite climb_root by apply conductor_up_of. reflexivity. }
  assert (Up : forall l, upto_round c l = l).
  { induction l as [| x l IH]; simpl; [reflexivity |]. destruct (conductor_kind_of x) as [-> | [q ->]]; rewrite IH; reflexivity. }
  rewrite Up. unfold on_groups. destruct Ch as [-> | [Hne ->]]; simpl.
  - destruct (find (layer_of c g) f); simpl; lia.
  - rewrite (conductor_layer_of g Hne). simpl. destruct (find (layer_of c []) f); simpl; lia.
Qed.

Theorem conductor_wf : wf improve c.
Proof.
  split; [apply conductor_tree |]. split; [apply conductor_names |].
  split.
  { intros x h1 h2 H1 _ Hx _. destruct (conductor_group_cases h1 H1) as [-> | (i & q & -> & _)]; contradiction. }
  split.
  { intros h q Hin Hk Hv. destruct (conductor_group_cases h Hin) as [-> | (i & q' & -> & Hb)]; [discriminate |].
    injection Hk as <-. apply in_combine_r in Hb. unfold asked in Hb. apply filter_In in Hb as [_ Hb].
    apply negb_true_iff in Hb. apply in_map_iff in Hv as (e & Ee & He).
    assert (existsb (fun e => Nat.eqb (fst e) q') answered = true) by (apply existsb_exists; exists e; split; [assumption | apply Nat.eqb_eq; assumption]).
    unfold c, conductor in *; simpl in *. congruence. }
  split.
  { intros h Hin Hk. destruct (conductor_group_cases h Hin) as [-> | (i & q & -> & _)]; discriminate. }
  split; [intros g k t h [] |]. split; [constructor |]. split; [intros e [] |].
  split.
  { intros h Hin. destruct (conductor_group_cases h Hin) as [-> | (i & q & -> & _)]; exact I. }
  split.
  { split; [| intros e []]. intros t Ht. simpl in Ht. apply in_map_iff in Ht as ([i q] & <- & Hb). simpl.
    apply found_in_gids. change (In [i] (map gid (groups c))). rewrite conductor_groups, map_app. apply in_or_app. left.
    apply in_map_iff. exists (Group [i] [] (Block q) [] [] None [] []). split; [reflexivity |].
    apply in_map_iff. exists (i, q). auto. }
  split; [constructor |]. split; [split; [intros e [] | intros h Hin Hk; destruct (conductor_group_cases h Hin) as [-> | (i & q & -> & _)]; discriminate] |].
  split; [intros x ts gs ws its xs [] |].
  split.
  { unfold openers_apart. rewrite filter_none; [constructor |].
    intros x Hx. simpl in Hx. apply in_map_iff in Hx as (e & <- & _). reflexivity. }
  split; [constructor |].
  split; [| apply conductor_consistent].
  split.
  - rewrite conductor_groups, flat_map_app. simpl. rewrite app_nil_r.
    replace (flat_map _ _) with (@nil nat); [constructor |]. generalize bs as l. induction l as [| e l IH]; [reflexivity | exact IH].
  - rewrite conductor_groups, flat_map_app. simpl. rewrite app_nil_r.
    replace (flat_map _ _) with (map snd bs); [rewrite bs_snd; apply asked_nodup |].
    generalize bs as l. induction l as [| e l IH]; [reflexivity | simpl; f_equal; exact IH].
Qed.

End Conductor.

(* ------------------------------------------------------------ what reads the groups only *)

Section SameGroups.
Variables m m' : machine.
Hypothesis G : groups m' = groups m.

Lemma sg_find g : find_group m' g = find_group m g.
Proof. unfold find_group. rewrite G. reflexivity. Qed.
Lemma sg_up_of g : up_of m' g = up_of m g.
Proof. unfold up_of. rewrite sg_find. reflexivity. Qed.
Lemma sg_kind_of g : kind_of m' g = kind_of m g.
Proof. unfold kind_of. rewrite sg_find. reflexivity. Qed.
Lemma sg_layer_of g : layer_of m' g = layer_of m g.
Proof. unfold layer_of. rewrite sg_find. reflexivity. Qed.
Lemma sg_made_of g : made_of m' g = made_of m g.
Proof. unfold made_of. rewrite sg_find. reflexivity. Qed.
Lemma sg_chain g : chain m' g = chain m g.
Proof. unfold chain. rewrite G. apply climb_agree. intros x _. apply sg_up_of. Qed.
Lemma sg_within g a : within m' g a = within m g a.
Proof. unfold within. rewrite sg_chain. reflexivity. Qed.
Lemma sg_strictly g a : strictly m' g a = strictly m g a.
Proof. unfold strictly. rewrite sg_within. reflexivity. Qed.
Lemma sg_through g : through m' g = through m g.
Proof. unfold through. rewrite sg_kind_of. reflexivity. Qed.
Lemma sg_frame_of g : frame_of m' g = frame_of m g.
Proof. unfold frame_of. rewrite sg_chain. f_equal. apply filter_ext. intro x. rewrite sg_through. reflexivity. Qed.
Lemma sg_upto_round l : upto_round m' l = upto_round m l.
Proof. induction l as [| x l IH]; simpl; [reflexivity |]. rewrite sg_kind_of, IH. reflexivity. Qed.
Lemma sg_made_inside g f : made_inside m' g f = made_inside m g f.
Proof.
  unfold made_inside. rewrite G. destruct (fact_of_code f); apply existsb_ext_in; intros h _; rewrite ?sg_within; reflexivity.
Qed.

Lemma sg_tree : tree m -> tree m'.
Proof.
  intros (A & B & C & D). unfold tree. rewrite sg_find, sg_up_of, G. split; [assumption | split; [assumption | split]].
  - intros h Hin Hne. rewrite sg_find. apply C; assumption.
  - intros h Hin. rewrite sg_chain. apply D. assumption.
Qed.
Lemma sg_names : names_once m -> names_once m'.
Proof. unfold names_once. rewrite G. auto. Qed.
Lemma sg_one_maker : one_maker m -> one_maker m'.
Proof. unfold one_maker. rewrite G. auto. Qed.
Lemma sg_one_try : one_try m -> one_try m'.
Proof. unfold one_try. rewrite G. auto. Qed.
Lemma sg_consistent : consistent improve m -> consistent improve m'.
Proof.
  intros C g f. unfold on_groups. rewrite sg_chain, sg_upto_round.
  replace (flat_map _ _) with (on_groups m (upto_round m (chain m g)) f); [apply C |].
  unfold on_groups. apply flat_map_ext. intro x. rewrite sg_layer_of. reflexivity.
Qed.
Lemma sg_upto_frame l : upto_frame m' l = upto_frame m l.
Proof. induction l as [| x l IH]; simpl; [reflexivity |]. rewrite sg_through, IH. reflexivity. Qed.

Lemma sg_on_way : layers_on_way m -> layers_on_way m'.
Proof.
  intros L h f v Hin Hne Hf. unfold to_frame. rewrite sg_chain, sg_upto_frame. rewrite G in Hin.
  rewrite (existsb_ext_in _ (fun x => match find_group m x with Some y => makes y f | None => false end));
    [apply (L h f v); assumption |]. intros x _. rewrite sg_find. reflexivity.
Qed.

Lemma sg_layers_home : layers_home m -> layers_home m'.
Proof.
  intros L h f v Hin Hne Hf. rewrite sg_frame_of, sg_made_inside. rewrite G in Hin. apply (L h f v); assumption.
Qed.

End SameGroups.

(* What the induction carries: `wf`, that each layer's facts are made on
   its way to its frame, and the machine's shape. *)
Definition inv (m : machine) := wf improve m /\ layers_on_way m /\ shaped m.

(* What a step keeps only because of where it puts what it makes: a
   place no other task, group or item uses. *)
Definition placed (m1 : machine) := names_once m1 /\ one_maker m1 /\ openers_apart m1 /\ items_apart m1 /\ one_try m1.

(* An edit of the tasks alone: each new task in a group a task was in. *)
Lemma inv_tasks_items m m' :
  inv m -> groups m' = groups m -> awaiting m' = awaiting m -> incl (items m') (items m) -> aside m' = aside m ->
  verdicts m' = verdicts m ->
  (forall t', In t' (tasks m') -> find_group m (group_of t') <> None /\
                                  forall h, In h (groups m) -> kind h = Trial -> group_of t' <> up h) ->
  openers_apart m' -> items_apart m' -> inv m'.
Proof.
  intros ((T & N & O & B & F & W1 & W2 & W3 & W4 & IG & A1 & A2 & A3 & OA & IA & OT & C) & L & Xr & Xi & Xb) G Aw It As V Ts Op Ia.
  split; [| split; [apply (sg_on_way m m' G L) | split; [rewrite (sg_kind_of m m' G); exact Xr |
    split; [intros e He; apply Xi, It, He | rewrite G; exact Xb]]]].
  split; [apply (sg_tree m m' G T) |]. split; [apply (sg_names m m' G N) |]. split; [apply (sg_one_maker m m' G O) |].
  split; [intros h q Hin Hk; rewrite V; rewrite G in Hin; apply (B h q Hin Hk) |].
  split.
  { intros h Hin Hk. rewrite G in Hin. destruct (F h Hin Hk) as (F1 & F2 & F3). split; [| split].
    - intros t' Ht'. apply (proj2 (Ts t' Ht')); assumption.
    - rewrite G. assumption.
    - intros e He. apply F3, It, He. }
  split; [intros g k t h Hw Hf; rewrite Aw in Hw; rewrite (sg_find m m' G) in Hf; apply (W1 g k t h Hw Hf) |].
  split; [unfold waiters_once; rewrite Aw; assumption |].
  split; [intros e He; rewrite Aw in He; rewrite (sg_find m m' G); apply W3; assumption |].
  split; [intros h Hin; rewrite G in Hin; rewrite Aw; apply W4; assumption |].
  split.
  { destruct IG as (I1 & I2). split.
    - intros t' Ht'. rewrite (sg_find m m' G). apply (proj1 (Ts t' Ht')).
    - intros e He. rewrite !(sg_find m m' G). apply I2, It, He. }
  split; [unfold asides_once; rewrite As; assumption |].
  split.
  { destruct A2 as (X1 & X2). split.
    - intros e He. rewrite As in He. rewrite (sg_find m m' G). apply X1. assumption.
    - intros h Hin Hk. rewrite As. rewrite G in Hin. apply X2; assumption. }
  split; [intros x ts gs ws its xs Hx; rewrite As in Hx; apply (A3 x ts gs ws its xs Hx) |].
  split; [assumption |]. split; [assumption |].
  split; [apply (sg_one_try m m' G OT) | apply (sg_consistent m m' G C)].
Qed.

Lemma inv_tasks m m' :
  inv m -> groups m' = groups m -> awaiting m' = awaiting m -> items m' = items m -> aside m' = aside m ->
  verdicts m' = verdicts m -> (forall t', In t' (tasks m') -> exists t, In t (tasks m) /\ group_of t' = group_of t) ->
  openers_apart m' -> inv m'.
Proof.
  intros I G Aw It As V Ts Op. pose proof I as ((_ & _ & _ & _ & F & _ & _ & _ & _ & (I1 & _) & _ & _ & _ & _ & IA & _) & _).
  apply (inv_tasks_items m); try assumption; [rewrite It; apply incl_refl | | unfold items_apart; rewrite It; assumption].
  intros t' Ht'. destruct (Ts t' Ht') as (t & Ht & ->). split; [apply I1, Ht |]. intros h Hin Hk. apply (proj1 (F h Hin Hk)), Ht.
Qed.

Lemma in_without {A} (l : list A) i x : In x (without i l) -> In x l.
Proof.
  unfold without. revert i; induction l as [| y l IH]; intros [| i] H; simpl in *; auto.
  destruct H as [-> | H]; [left; reflexivity | right; apply (IH i); assumption].
Qed.

(* A task replaced by tasks in its group. *)
Lemma inv_replace m i t ts :
  inv m -> nth_error (tasks m) i = Some t -> (forall t', In t' ts -> group_of t' = group_of t) ->
  openers_apart (replace m i ts) -> inv (replace m i ts).
Proof.
  intros I Hi Ts Op. apply (inv_tasks m); try reflexivity; try assumption.
  intros t' Ht'. simpl in Ht'. apply in_app_iff in Ht' as [Ht' | Ht'].
  - exists t. split; [apply nth_error_In with i; assumption | apply Ts; assumption].
  - exists t'. split; [apply (in_without _ i); assumption | reflexivity].
Qed.

(* An item added in a group a task is in. *)
Lemma inv_add_item m e :
  inv m -> find_group m (fst (fst e)) <> None -> find_group m (group_of (snd e)) <> None -> fst (fst e) = group_of (snd e) ->
  (forall h, In h (groups m) -> kind h = Trial -> fst (fst e) <> up h) ->
  items_apart (with_items m (e :: items m)) -> inv (with_items m (e :: items m)).
Proof.
  intros ((T & N & O & B & F & W1 & W2 & W3 & W4 & IG & A1 & A2 & A3 & OA & IA & OT & C) & L & Xr & Xi & Xb) F1 F2 Hke Ftr Ia.
  set (m' := with_items m (e :: items m)). assert (G : groups m' = groups m) by reflexivity.
  split; [| split; [apply (sg_on_way m m' G L) | split; [exact Xr | split; [intros e' [<- | H']; [exact Hke | apply Xi, H'] | exact Xb]]]].
  split; [apply (sg_tree m m' G T) |]. split; [apply (sg_names m m' G N) |]. split; [apply (sg_one_maker m m' G O) |].
  split; [exact B |].
  split.
  { intros h Hin Hk. destruct (F h Hin Hk) as (X1 & X2 & X3). split; [exact X1 | split; [exact X2 |]].
    intros e' [<- | He]; [apply Ftr; assumption | apply X3; assumption]. }
  split; [exact W1 |]. split; [exact W2 |]. split; [exact W3 |]. split; [exact W4 |].
  split.
  { destruct IG as (I1 & I2). split; [exact I1 |]. intros e' [<- | He]; [split; assumption | apply I2; assumption]. }
  split; [exact A1 |]. split; [exact A2 |]. split; [exact A3 |]. split; [exact OA |]. split; [exact Ia |].
  split; [exact OT | apply (sg_consistent m m' G C)].
Qed.

Lemma task_group_found m t : inv m -> In t (tasks m) -> find_group m (group_of t) <> None.
Proof. intros ((_ & _ & _ & _ & _ & _ & _ & _ & _ & (I1 & _) & _) & _) Ht. apply I1. assumption. Qed.

Lemma task_not_trial_frame m t h : inv m -> In t (tasks m) -> In h (groups m) -> kind h = Trial -> group_of t <> up h.
Proof. intros ((_ & _ & _ & _ & F & _) & _) Ht Hin Hk. apply (proj1 (F h Hin Hk)). assumption. Qed.

(* ------------------------------------------------------------ chains in a tree *)

Lemma nodup_app_apart {A} (a b : list A) y : NoDup (a ++ b) -> In y a -> ~ In y b.
Proof.
  induction a as [| x a IH]; simpl; intros N H; [contradiction |]. inversion N as [| ? ? Nx N']; subst.
  destruct H as [<- | H]; [intro Hb; apply Nx, in_or_app; right; assumption | apply IH; assumption].
Qed.

Lemma chain_hd m x : exists r, chain m x = x :: r.
Proof. unfold chain. destruct (length (groups m)); simpl; [exists []; reflexivity | destruct (same_path _ _); eexists; reflexivity]. Qed.

Lemma chain_nodup m g : tree m -> NoDup (chain m g).
Proof. intro T. apply climb_nodup; [apply T | apply chain_root_all, T]. Qed.

(* A group on [g]'s chain: [g]'s chain goes on as its chain. *)
Lemma chain_suffix m g y : tree m -> In y (chain m g) -> exists l, chain m g = l ++ chain m y /\ ~ In y l.
Proof.
  intros T Hy. pose proof T as (_ & R & _ & _). pose proof (chain_root_all m g T) as Rg.
  unfold chain in *. destruct (climb_split _ m g y Hy) as (l & k & E & Ny & L).
  assert (Rk : In [] (climb k m y)).
  { destruct (climb_last _ m g Rg R) as [l2 E2]. rewrite E2 in E.
    pose proof (app_removelast_last [] (climb_not_nil k m y)) as E3. rewrite E3, app_assoc in E.
    apply app_inj_tail in E as [_ E4]. rewrite E3, <- E4. apply in_or_app. right. left. reflexivity. }
  exists l. split; [| assumption]. rewrite E. f_equal.
  replace (length (groups m)) with (k + length l) by lia. symmetry. apply climb_stable; assumption.
Qed.

(* Before [g] on a chain, a group's chain goes on to [g]'s. *)
Lemma chain_before m x g l y :
  tree m -> chain m x = l ++ chain m g -> In y l -> exists l', chain m y = l' ++ chain m g /\ incl l' l.
Proof.
  intros T E Hy. assert (Hyx : In y (chain m x)) by (rewrite E; apply in_or_app; left; assumption).
  destruct (chain_suffix m x y T Hyx) as (l0 & E0 & _). rewrite E in E0.
  pose proof (chain_nodup m x T) as N. rewrite E in N.
  apply app_eq_app in E0 as (l' & [[E1 E2] | [E1 E2]]).
  - exists l'. split; [assumption |]. rewrite E1. intros z Hz. apply in_or_app. right. assumption.
  - exfalso. destruct (chain_hd m y) as [r Er]. apply (nodup_app_apart l (chain m g) y N Hy).
    rewrite E2, Er. apply in_or_app. right. left. reflexivity.
Qed.

(* Two groups each on the other's chain are one. *)
Lemma chain_antisym m a g : tree m -> In a (chain m g) -> In g (chain m a) -> a = g.
Proof.
  intros T Ha Hg. destruct (chain_suffix m g a T Ha) as (l1 & E1 & _). destruct (chain_suffix m a g T Hg) as (l2 & E2 & _).
  rewrite E2, app_assoc in E1. assert (L : length (l1 ++ l2) = 0).
  { apply (f_equal (@length _)) in E1. rewrite length_app in E1. lia. }
  destruct l1, l2; try discriminate. simpl in E2. destruct (chain_hd m a) as [r Er]. destruct (chain_hd m g) as [r' Er'].
  rewrite Er, Er' in E2. injection E2. auto.
Qed.

Lemma frame_of_in m y : In (frame_of m y) (chain m y).
Proof.
  unfold frame_of. destruct (filter _ (chain m y)) as [| z r] eqn:E; simpl.
  - destruct (chain_hd m y) as [r Er]. rewrite Er. left. reflexivity.
  - assert (Hz : In z (filter (fun h => negb (through m h)) (chain m y))) by (rewrite E; left; reflexivity).
    apply filter_In in Hz. apply Hz.
Qed.

(* The frame is the first group on the chain that is not seen through. *)
Lemma frame_of_app m y l L : chain m y = l ++ L -> (exists x, In x l /\ through m x = false) -> In (frame_of m y) l.
Proof.
  intros E (x & Hx & Tx). unfold frame_of. rewrite E, filter_app.
  destruct (filter (fun h => negb (through m h)) l) as [| z r] eqn:F.
  - exfalso. assert (In x (filter (fun h => negb (through m h)) l)) by (apply filter_In; rewrite Tx; auto). rewrite F in H. contradiction.
  - simpl. assert (Hz : In z (filter (fun h => negb (through m h)) l)) by (rewrite F; left; reflexivity). apply filter_In in Hz. apply Hz.
Qed.

Lemma upto_frame_app_through m l L y : In y (upto_frame m (l ++ L)) -> ~ In y l -> forall x, In x l -> through m x = true.
Proof.
  induction l as [| z l IH]; simpl; intros H N x Hx; [contradiction |].
  destruct (through m z) eqn:Tz; [| destruct H as [<- | []]; exfalso; apply N; left; reflexivity].
  destruct Hx as [<- | Hx]; [assumption |]. destruct H as [<- | H]; [exfalso; apply N; left; reflexivity |].
  apply (IH H); [intro C; apply N; right; assumption | assumption].
Qed.

Lemma upto_round_incl mm l y : In y (upto_round mm l) -> In y l.
Proof.
  induction l as [| z l IH]; simpl; [auto |].
  destruct (kind_of mm z); simpl; intros [-> | H]; try (left; reflexivity); try contradiction; right; apply IH; assumption.
Qed.

Lemma upto_frame_incl m l y : In y (upto_frame m l) -> In y l.
Proof. induction l as [| z l IH]; simpl; [auto |]. destruct (through m z); simpl; intros [-> | H]; auto; contradiction. Qed.

Lemma root_not_through m : kind_of m [] = Root -> through m [] = false.
Proof. intro K. unfold through. rewrite K. reflexivity. Qed.

(* Up to its frame a chain is seen through: the frame of each group
   there is the frame. *)
Lemma frame_of_to_frame m g y :
  tree m -> kind_of m [] = Root -> In y (to_frame m g) -> frame_of m y = frame_of m g.
Proof.
  intros T K Hy. assert (Hc : In y (chain m g)) by (apply (upto_frame_incl m), Hy).
  destruct (chain_suffix m g y T Hc) as (l & E & Ny). unfold to_frame in Hy. rewrite E in Hy.
  pose proof (upto_frame_app_through m l (chain m y) y Hy Ny) as Th.
  unfold frame_of. rewrite E, filter_app.
  replace (filter (fun h => negb (through m h)) l) with (@nil (list nat)).
  2: { symmetry. apply filter_none. intros x Hx. rewrite Th; auto. }
  simpl. destruct (filter (fun h => negb (through m h)) (chain m y)) eqn:F; [| reflexivity].
  exfalso. assert (In [] (filter (fun h => negb (through m h)) (chain m y))) by
    (apply filter_In; split; [apply chain_root_all, T | rewrite root_not_through; auto]).
  rewrite F in H. contradiction.
Qed.

(* What a frame makes is made inside it. *)
Lemma made_here_inside m g f :
  tree m -> names_once m -> kind_of m [] = Root -> made_here m g f = true -> made_inside m (frame_of m g) f = true.
Proof.
  intros T N K H. unfold made_here, made_inside in *. destruct (fact_of_code f) as [b k | c].
  - unfold kind_of in H. destruct (find_group m (frame_of m g)) as [hf |] eqn:F; [| discriminate].
    apply find_group_some in F as [Hin Hid]. apply existsb_exists. exists hf. split; [assumption |].
    destruct (kind hf); try discriminate. rewrite H, Hid. simpl. apply within_iff. destruct (chain_hd m (frame_of m g)) as [r ->]. left. reflexivity.
  - apply existsb_exists in H as (y & Hy & Hc). unfold made_of in Hc. destruct (find_group m y) as [hy |] eqn:F; [| discriminate].
    apply find_group_some in F as [Hin Hid]. apply existsb_exists. exists hy. split; [assumption |]. rewrite Hc, andb_true_r.
    apply within_iff. rewrite Hid, <- (frame_of_to_frame m g y T K Hy). apply frame_of_in.
Qed.

Lemma existsb_mono {A} (p q : A -> bool) l : (forall x, In x l -> p x = true -> q x = true) -> existsb p l = true -> existsb q l = true.
Proof.
  intros H E. apply existsb_exists in E as (x & Hx & Px). apply existsb_exists. exists x. split; [assumption | apply H; assumption].
Qed.

(* A layer's facts made on its way to its frame are made inside the
   frame. *)
Lemma on_way_home m : tree m -> names_once m -> kind_of m [] = Root -> layers_on_way m -> layers_home m.
Proof.
  intros T N K Lw h f v Hin Hne Hf. pose proof (Lw h f v Hin Hne Hf) as E.
  apply existsb_exists in E as (x & Hx & Mx). destruct (find_group m x) as [y |] eqn:Fx; [| discriminate].
  apply find_group_some in Fx as [Hy Hid].
  assert (W : within m (gid y) (frame_of m (gid h)) = true).
  { apply within_iff. rewrite Hid, <- (frame_of_to_frame m (gid h) x T K Hx). apply frame_of_in. }
  unfold made_inside, makes in *. destruct (fact_of_code f); apply existsb_exists; exists y; (split; [assumption |]).
  - destruct (kind y); try discriminate; rewrite Mx, W; reflexivity.
  - rewrite W, Mx. reflexivity.
Qed.

Lemma frame_of_in_to_frame m g : tree m -> kind_of m [] = Root -> In (frame_of m g) (to_frame m g).
Proof.
  intros T K. unfold frame_of, to_frame. assert (Hr : In [] (chain m g)) by apply chain_root_all, T.
  induction (chain m g) as [| x l IH]; [contradiction |]. simpl.
  destruct (through m x) eqn:Tx; simpl.
  - right. apply IH. destruct Hr as [E | Hr]; [rewrite E, root_not_through in Tx by assumption; discriminate | assumption].
  - left. reflexivity.
Qed.

(* What a frame makes is made on the way to it. *)
Lemma made_here_on_way m g f :
  tree m -> kind_of m [] = Root -> made_here m g f = true ->
  existsb (fun x => match find_group m x with Some y => makes y f | None => false end) (to_frame m g) = true.
Proof.
  intros T K H. unfold made_here, makes in *. destruct (fact_of_code f) as [b k | c].
  - apply existsb_exists. exists (frame_of m g). split; [apply frame_of_in_to_frame; assumption |].
    unfold kind_of in H. destruct (find_group m (frame_of m g)) as [y |]; [destruct (kind y); try discriminate; exact H | discriminate].
  - revert H. apply existsb_mono. intros x _ E.
    unfold made_of in E. destruct (find_group m x); [exact E | discriminate].
Qed.

(* ------------------------------------------------------------ a tell *)

Definition no_round (m : machine) (l : list (list nat)) :=
  forall z, In z l -> match kind_of m z with Round _ _ _ _ => False | _ => True end.

(* Groups seen through, but no round, stand between [g] and a group
   inside it: the outermost of them is a trial right under [g]. *)
Lemma trial_under m g : forall l z,
  tree m -> names_once m -> find_group m z <> None -> chain m z = l ++ chain m g -> l <> [] ->
  no_round m l -> (forall x, In x l -> through m x = true) ->
  exists h, In h (groups m) /\ kind h = Trial /\ up h = g.
Proof.
  induction l as [| z0 l IH]; intros z T N Fz E Ne Nr Th; [contradiction |].
  destruct (find_group m z) as [hz |] eqn:Hz; [| contradiction]. pose proof Hz as Hz'. apply find_group_some in Hz' as [Hin Hid].
  assert (Hzg : z <> []).
  { intro C. rewrite C in E. pose proof (chain_root_all m g T) as Rg.
    pose proof (chain_nodup m [] T) as Nd. rewrite E in Nd. destruct (chain_hd m []) as [r' Er'].
    rewrite Er' in E. injection E as E1 _. subst z0. apply (nodup_app_apart ([] :: l) (chain m g) [] Nd); [left; reflexivity | assumption]. }
  rewrite <- Hid in E, Hzg. rewrite (chain_climb_nonroot m hz T N Hin Hzg) in E. simpl in E. injection E as E1 E2. subst z0.
  assert (Kz : kind hz = Trial).
  { pose proof (Th (gid hz) (or_introl eq_refl)) as Tz. pose proof (Nr (gid hz) (or_introl eq_refl)) as Rz.
    unfold through in Tz. rewrite (kind_of_gid m hz N Hin) in Tz, Rz. destruct (kind hz); try discriminate; try contradiction; reflexivity. }
  destruct l as [| z1 l].
  - exists hz. split; [assumption | split; [assumption |]]. simpl in E2.
    destruct (chain_hd m (up hz)) as [r Er]. destruct (chain_hd m g) as [r' Er']. rewrite Er, Er' in E2. injection E2. intros _ Hu. exact Hu.
  - apply (IH (up hz) T N); [apply (tree_ups m T); assumption | assumption | discriminate | | ].
    + intros x Hx. apply Nr. right. assumption.
    + intros x Hx. apply Th. right. assumption.
Qed.

Lemma tries_once m x y b :
  one_try m -> In x (groups m) -> In y (groups m) -> kind x = Try b -> kind y = Try b -> x = y.
Proof.
  intros (Nt & _) Hx Hy Kx Ky. revert Nt Hx Hy. generalize (groups m) as l. induction l as [| z l IH]; intros Nt Hx Hy; [contradiction |].
  simpl in Nt. destruct Hx as [<- | Hx], Hy as [<- | Hy]; auto.
  - exfalso. rewrite Kx in Nt. simpl in Nt. inversion Nt as [| ? ? Nb _]. apply Nb. apply in_flat_map. exists y. rewrite Ky. split; [assumption | left; reflexivity].
  - exfalso. rewrite Ky in Nt. simpl in Nt. inversion Nt as [| ? ? Nb _]. apply Nb. apply in_flat_map. exists x. rewrite Kx. split; [assumption | left; reflexivity].
  - apply IH; try assumption. destruct (kind z); try assumption. inversion Nt. assumption.
Qed.

Lemma frame_of_root m : kind_of m [] = Root -> tree m -> frame_of m [] = [].
Proof.
  intros K T. unfold frame_of. destruct (filter _ (chain m [])) eqn:F.
  - reflexivity.
  - unfold chain in F. rewrite climb_root in F by apply T. simpl in F. rewrite root_not_through in F by assumption.
    simpl in F. injection F. auto.
Qed.

(* A tell in [g] is of a fact made in [g]'s frame. No group inside [g]
   that a tell in [g] is judged with holds that fact: the frame of such a
   group would be [g]'s or around it, so a trial would stand right under
   [g], and [g] would hold no task to tell. *)
Lemma inner_holds_none m t g' l1 y c :
  inv m -> In t (tasks m) -> made_here m (group_of t) c = true ->
  chain m g' = l1 ++ chain m (group_of t) -> no_round m l1 -> In y l1 -> find (layer_of m y) c = None.
Proof.
  intros I Ht Mh E Nr Hy. set (g := group_of t) in *.
  pose proof I as ((T & N & O & B & F & W1 & W2 & W3 & W4 & IG & A1 & A2 & A3 & OA & IA & OT & C) & L & Xr & Xi & Xb).
  assert (Fg : find_group m g <> None) by (apply (task_group_found m t); assumption).
  destruct (find (layer_of m y) c) as [v |] eqn:Fy; [exfalso | reflexivity].
  unfold layer_of in Fy. destruct (find_group m y) as [hy |] eqn:Hy'; [| discriminate].
  pose proof Hy' as Hy''. apply find_group_some in Hy'' as [Hyin Hyid].
  pose proof (chain_nodup m g' T) as Nd. rewrite E in Nd.
  assert (Hyn : y <> []) by (intro Cy; rewrite Cy in Hy; apply (nodup_app_apart l1 (chain m g) [] Nd Hy), chain_root_all, T).
  pose proof (on_way_home m T N Xr L hy c v Hyin (ltac:(rewrite Hyid; assumption)) Fy) as Mi. rewrite Hyid in Mi.
  destruct (chain_before m g' g l1 y T E Hy) as (l2 & E2 & Inc).
  pose proof (chain_nodup m y T) as Nd2. rewrite E2 in Nd2.
  assert (Hy2 : In y l2).
  { destruct (chain_hd m y) as [r Er]. assert (In y (l2 ++ chain m g)) by (rewrite <- E2, Er; left; reflexivity).
    apply in_app_iff in H as [H | H]; [assumption |]. exfalso. apply (nodup_app_apart l1 (chain m g) y Nd Hy H). }
  set (a := frame_of m y) in *.
  (* the frame of [y] is on [g]'s chain *)
  assert (Ha : In a (chain m g)).
  { unfold made_here, made_inside in *. destruct (fact_of_code c) as [b k | c'].
    - unfold kind_of in Mh. destruct (find_group m (frame_of m g)) as [hf |] eqn:Ff; [| discriminate].
      pose proof Ff as Ff'. apply find_group_some in Ff' as [Hfin Hfid]. destruct (kind hf) as [| | bf | | |] eqn:Kf; try discriminate.
      apply Nat.eqb_eq in Mh. subst bf.
      apply existsb_exists in Mi as (hz & Hzin & Hz). destruct (kind hz) as [| q | bz | | |] eqn:Kz; try discriminate.
      + apply andb_prop in Hz as [Eb Wz]. apply within_iff in Wz. pose proof (Xb hz q Hzin Kz) as Uz.
        assert (Ch : chain m (gid hz) = [gid hz] \/ chain m (gid hz) = [gid hz; []]).
        { destruct (list_eq_dec Nat.eq_dec (gid hz) []) as [Ez | Ez].
          - left. rewrite Ez. unfold chain. rewrite climb_root by apply T. reflexivity.
          - right. rewrite (chain_climb_nonroot m hz T N Hzin Ez), Uz. unfold chain. rewrite climb_root by apply T. reflexivity. }
        assert (Ra : a = [] \/ a = gid hz) by (destruct Ch as [Ch | Ch]; rewrite Ch in Wz; simpl in Wz; intuition).
        destruct Ra as [Ra | Ra]; [rewrite Ra; apply chain_root_all, T |].
        destruct (in_dec (list_eq_dec Nat.eq_dec) a (chain m g)) as [Hin' | Hout]; [assumption | exfalso].
        assert (Ha2 : In a l2).
        { assert (In a (chain m y)) by apply frame_of_in. rewrite E2 in H. apply in_app_iff in H as [H | H]; [assumption | contradiction]. }
        destruct (chain_before m y g l2 a T E2 Ha2) as (l3 & E3 & _).
        assert (Gg : In g (chain m a)) by (rewrite E3; apply in_or_app; right; destruct (chain_hd m g) as [r ->]; left; reflexivity).
        rewrite Ra in Gg. destruct Ch as [Ch | Ch]; rewrite Ch in Gg; simpl in Gg.
        * destruct Gg as [Gg | []]. apply Hout. rewrite Ra, Gg. destruct (chain_hd m g) as [r ->]. left. reflexivity.
        * destruct Gg as [Gg | [Gg | []]]; [apply Hout; rewrite Ra, Gg; destruct (chain_hd m g) as [r ->]; left; reflexivity |].
          rewrite <- Gg in Ff. rewrite (frame_of_root m Xr T) in Ff. unfold kind_of in Xr. rewrite Ff, Kf in Xr. discriminate.
      + apply andb_prop in Hz as [Eb Wz]. apply Nat.eqb_eq in Eb. subst bz.
        rewrite (tries_once m hz hf b OT Hzin Hfin Kz Kf), Hfid in Wz. apply within_iff in Wz.
        apply (chain_sub m g (frame_of m g)); [assumption | assumption | apply frame_of_in | assumption].
    - apply existsb_exists in Mh as (z & Hz & Hcz). unfold made_of in Hcz. destruct (find_group m z) as [hz' |] eqn:Fz; [| discriminate].
      pose proof Fz as Fz'. apply find_group_some in Fz' as [Hz'in Hz'id].
      apply existsb_exists in Mi as (hz & Hzin & Hzz). apply andb_prop in Hzz as [Wz Cz].
      apply existsb_exists in Cz as (c1 & Hc1 & Ec1). apply Nat.eqb_eq in Ec1. subst c1.
      apply existsb_exists in Hcz as (c2 & Hc2 & Ec2). apply Nat.eqb_eq in Ec2. subst c2.
      pose proof (O c' hz hz' Hzin Hz'in Hc1 Hc2) as Eh. rewrite Eh, Hz'id in Wz. apply within_iff in Wz.
      apply (chain_sub m g z); [assumption | assumption | apply (upto_frame_incl m), Hz | assumption]. }
  (* so nothing between [y] and [g] is a frame *)
  assert (Th : forall x, In x l2 -> through m x = true).
  { intros x Hx. destruct (through m x) eqn:Tx; [reflexivity | exfalso].
    pose proof (frame_of_app m y l2 (chain m g) E2 (ex_intro _ x (conj Hx Tx))) as Ha2.
    apply (nodup_app_apart l2 (chain m g) a Nd2 Ha2 Ha). }
  destruct (trial_under m g l2 y T N (ltac:(rewrite Hy'; discriminate)) E2 (ltac:(intro Cn; subst l2; contradiction))
            (fun z Hz => Nr z (Inc z Hz)) Th) as (ht & Htin & Kt & Ut).
  apply (proj1 (F ht Htin Kt) t Ht). symmetry. assumption.
Qed.

(* ------------------------------------------------------------ a tell keeps layers joining *)

Lemma held_join m gs f r : join_all improve f (on_groups m gs f) = Some r -> held_in improve m gs f = r.
Proof.
  revert r; induction gs as [| x gs IH]; intros r H; [simpl in H; injection H as <-; reflexivity |].
  unfold held_in, on_groups in *. simpl in H |- *.
  destruct (find (layer_of m x) f) as [v |]; simpl in H; [| apply IH; assumption].
  destruct (join_all improve f (flat_map _ gs)) as [[w |] |] eqn:J; try discriminate.
  - rewrite (IH (Some w) eq_refl). destruct (improve f w v); [injection H as <-; reflexivity | discriminate].
  - rewrite (IH None eq_refl). injection H as <-. reflexivity.
Qed.

Lemma upto_round_app m l1 L : no_round m l1 -> upto_round m (l1 ++ L) = l1 ++ upto_round m L.
Proof.
  induction l1 as [| z l1 IH]; intro N; simpl; [reflexivity |]. pose proof (N z (or_introl eq_refl)) as Nz.
  destruct (kind_of m z); try contradiction; rewrite IH; try reflexivity; intros y Hy; apply N; right; assumption.
Qed.

Lemma upto_round_reaches m l1 L g : In g (upto_round m (l1 ++ L)) -> ~ In g l1 -> no_round m l1.
Proof.
  induction l1 as [| z l1 IH]; simpl; intros H N y Hy; [contradiction |].
  destruct (kind_of m z) eqn:K; try (destruct H as [<- | []]; exfalso; apply N; left; reflexivity);
    (destruct Hy as [<- | Hy]; [rewrite K; exact Logic.I |]);
    (destruct H as [<- | H]; [exfalso; apply N; left; reflexivity |]);
    (apply (IH H); [intro C; apply N; right; assumption | assumption]).
Qed.

Lemma on_groups_app m a b f : on_groups m (a ++ b) f = on_groups m a f ++ on_groups m b f.
Proof. unfold on_groups. apply flat_map_app. Qed.

Lemma on_groups_ext m m' l f :
  (forall y, In y l -> find (layer_of m' y) f = find (layer_of m y) f) -> on_groups m' l f = on_groups m l f.
Proof.
  unfold on_groups. induction l as [| y l IH]; intro H; simpl; [reflexivity |].
  rewrite H by (left; reflexivity). f_equal. apply IH. intros z Hz. apply H. right. assumption.
Qed.

Lemma layer_of_tell_in m g c x y f :
  (y <> g \/ f <> c) -> find (layer_of (tell_in m g c x) y) f = find (layer_of m y) f.
Proof.
  intro H. unfold layer_of. rewrite find_group_tell_in. destruct (find_group m y) as [h0 |]; [| reflexivity].
  destruct (same_path y g) eqn:E; [| reflexivity]. apply same_path_true in E. simpl.
  destruct H as [H | H]; [contradiction |]. apply Nat.eqb_neq in H. rewrite H. reflexivity.
Qed.

Lemma layer_of_tell_in_same m g c x :
  find_group m g <> None -> find (layer_of (tell_in m g c x) g) c = Some x.
Proof.
  intro H. unfold layer_of. rewrite find_group_tell_in. destruct (find_group m g) as [h0 |]; [| contradiction].
  rewrite same_path_refl. simpl. rewrite Nat.eqb_refl. reflexivity.
Qed.

Definition opt_list (o : option nat) := match o with Some v => [v] | None => [] end.

(* The value a tell leaves in its layer joins with the stretch above it
   where what the stretch held joins with the value told. *)
Lemma join_tell f V v x o r' :
  join_all improve f (opt_list o ++ V) = Some r' ->
  match r' with Some w => improve f w v <> None | None => True end ->
  ((o = None /\ x = v) \/ (exists o', o = Some o' /\ improve f o' v = Some x)) ->
  join_all improve f (x :: V) <> None.
Proof.
  intros J Fit Hx. simpl. destruct Hx as [[-> ->] | (o' & -> & Ex)]; simpl in J.
  - rewrite J. destruct r' as [w |]; [destruct (improve f w v); [discriminate | contradiction] | discriminate].
  - destruct (join_all improve f V) as [[w |] |]; try discriminate.
    destruct (improve f w o') as [y |] eqn:Ey; [| discriminate]. injection J as <-.
    destruct laws as (_ & _ & A). pose proof (A f w o' v) as Af. rewrite Ey, Ex in Af.
    rewrite <- Af. destruct (improve f y v); [discriminate | contradiction].
Qed.

(* A tell judged against what its stretch holds keeps every stretch
   joining. *)
Lemma consistent_tell m t c v x :
  inv m -> In t (tasks m) -> made_here m (group_of t) c = true ->
  match held_in improve m (upto_round m (chain m (group_of t))) c with Some w => improve c w v <> None | None => True end ->
  ((find (layer_of m (group_of t)) c = None /\ x = v) \/
   (exists o, find (layer_of m (group_of t)) c = Some o /\ improve c o v = Some x)) ->
  consistent improve (tell_in m (group_of t) c x).
Proof.
  intros I Ht Mh Fit Hx. set (g := group_of t) in *.
  pose proof I as ((T & N & O & B & F & W1 & W2 & W3 & W4 & IG & A1 & A2 & A3 & OA & IA & OT & C) & L & Xr & Xi & Xb).
  assert (Fg : find_group m g <> None) by (apply (task_group_found m t); assumption).
  intros g' f. rewrite chain_tell_in, upto_round_tell_in. set (S := upto_round m (chain m g')).
  destruct (Nat.eq_dec f c) as [-> | Hf].
  2: { rewrite (on_groups_ext m); [apply C |]. intros y _. apply layer_of_tell_in. right. assumption. }
  destruct (in_dec (list_eq_dec Nat.eq_dec) g S) as [Hg | Hg].
  2: { rewrite (on_groups_ext m); [apply C |]. intros y Hy. apply layer_of_tell_in. left. intro E. subst. contradiction. }
  assert (Hgc : In g (chain m g')) by (apply (upto_round_incl m), Hg).
  destruct (chain_suffix m g' g T Hgc) as (l1 & E1 & Ng). unfold S in Hg. rewrite E1 in Hg.
  pose proof (upto_round_reaches m l1 (chain m g) g Hg Ng) as Nr.
  unfold S. rewrite E1, upto_round_app, on_groups_app by assumption.
  rewrite (on_groups_ext m (tell_in m g c x) l1 c).
  2: { intros y Hy. apply layer_of_tell_in. left. intro E. subst. contradiction. }
  replace (on_groups m l1 c) with (@nil nat).
  2: { symmetry. assert (Hn : forall y, In y l1 -> find (layer_of m y) c = None)
         by (intros y Hy; apply (inner_holds_none m t g' l1 y c I Ht Mh E1 Nr Hy)).
       clear E1 Ng Hg Nr. unfold on_groups. induction l1 as [| y l IH]; [reflexivity |]. simpl.
       rewrite (Hn y (or_introl eq_refl)). apply IH. intros z Hz. apply Hn. right. assumption. }
  simpl. destruct (chain_hd m g) as [r Er].
  pose proof (chain_nodup m g T) as Nd. rewrite Er in Nd. inversion Nd as [| ? ? Ngr _]; subst.
  set (Ut := match kind_of m g with Round _ _ _ _ => [] | _ => upto_round m r end).
  assert (EU : upto_round m (chain m g) = g :: Ut) by (unfold Ut; rewrite Er; simpl; destruct (kind_of m g); reflexivity).
  assert (IU : forall y, In y Ut -> y <> g).
  { intros y Hy E. subst y. apply Ngr. unfold Ut in Hy. destruct (kind_of m g); try contradiction; apply (upto_round_incl m _ _ Hy). }
  rewrite EU. unfold on_groups at 1. simpl. rewrite (layer_of_tell_in_same m g c x Fg). simpl.
  fold (on_groups (tell_in m g c x) Ut c). rewrite (on_groups_ext m (tell_in m g c x) Ut c).
  2: { intros y Hy. apply layer_of_tell_in. left. apply IU. assumption. }
  pose proof (C g c) as Cg. rewrite EU in Cg.
  destruct (join_all improve c (on_groups m (g :: Ut) c)) as [r' |] eqn:J; [| contradiction].
  pose proof (held_join m (g :: Ut) c r' J) as Hh. rewrite EU, Hh in Fit.
  unfold on_groups in J. simpl in J. fold (on_groups m Ut c) in J.
  apply (join_tell c (on_groups m Ut c) v x (find (layer_of m g) c) r'); [| assumption |].
  - destruct (find (layer_of m g) c); exact J.
  - destruct Hx as [[H1 H2] | (o & H1 & H2)]; [left; split; assumption | right; exists o; split; assumption].
Qed.

(* ------------------------------------------------------------ groups edited in place *)

Lemma find_map_gid (l : list group) (phi : group -> group) g :
  (forall x, In x l -> gid (phi x) = gid x) ->
  List.find (fun y => same_path (gid y) g) (map phi l) = option_map phi (List.find (fun y => same_path (gid y) g) l).
Proof.
  induction l as [| x l IH]; intro H; simpl; [reflexivity |].
  rewrite (H x (or_introl eq_refl)). destruct (same_path (gid x) g); [reflexivity |].
  apply IH. intros y Hy. apply H. right. assumption.
Qed.

(* Each group edited in place: its name, its up and its kind kept, and
   nothing it made forgotten. *)
Section Reshape.
Variables (m m' : machine) (phi : group -> group).
Hypotheses (G : groups m' = map phi (groups m))
  (Pid : forall x, In x (groups m) -> gid (phi x) = gid x)
  (Pup : forall x, In x (groups m) -> up (phi x) = up x)
  (Pkind : forall x, In x (groups m) -> kind (phi x) = kind x)
  (Pmade : forall x, In x (groups m) -> incl (made x) (made (phi x)))
  (Ts : tasks m' = tasks m) (Aw : awaiting m' = awaiting m) (It : items m' = items m) (As : aside m' = aside m)
  (V : verdicts m' = verdicts m).

Lemma rs_find g : find_group m' g = option_map phi (find_group m g).
Proof. unfold find_group. rewrite G. apply find_map_gid. assumption. Qed.

Lemma rs_found g : find_group m' g <> None <-> find_group m g <> None.
Proof. rewrite rs_find. destruct (find_group m g); simpl; split; intros H E; try discriminate; apply H; reflexivity. Qed.

Lemma rs_in h' : In h' (groups m') -> exists x, In x (groups m) /\ h' = phi x.
Proof. rewrite G. intro H. apply in_map_iff in H as (x & <- & Hx). exists x. auto. Qed.

Lemma rs_up_of g : up_of m' g = up_of m g.
Proof.
  unfold up_of. rewrite rs_find. destruct (find_group m g) as [x |] eqn:E; [| reflexivity].
  simpl. apply find_group_some in E as [Hx _]. apply Pup. assumption.
Qed.

Lemma rs_kind_of g : kind_of m' g = kind_of m g.
Proof.
  unfold kind_of. rewrite rs_find. destruct (find_group m g) as [x |] eqn:E; [| reflexivity].
  simpl. apply find_group_some in E as [Hx _]. apply Pkind. assumption.
Qed.

Lemma rs_chain g : chain m' g = chain m g.
Proof. unfold chain. rewrite G, length_map. apply climb_agree. intros x _. apply rs_up_of. Qed.

Lemma rs_within g a : within m' g a = within m g a.
Proof. unfold within. rewrite rs_chain. reflexivity. Qed.

Lemma rs_through g : through m' g = through m g.
Proof. unfold through. rewrite rs_kind_of. reflexivity. Qed.

Lemma rs_frame_of g : frame_of m' g = frame_of m g.
Proof. unfold frame_of. rewrite rs_chain. f_equal. apply filter_ext. intro x. rewrite rs_through. reflexivity. Qed.

Lemma rs_upto_round l : upto_round m' l = upto_round m l.
Proof. induction l as [| x l IH]; simpl; [reflexivity |]. rewrite rs_kind_of, IH. reflexivity. Qed.

Lemma rs_made_inside g f : made_inside m g f = true -> made_inside m' g f = true.
Proof.
  unfold made_inside. rewrite G. destruct (fact_of_code f) as [b n | c]; intro H; apply existsb_exists in H as (x & Hx & Hp);
    apply existsb_exists; exists (phi x); (split; [apply in_map; assumption |]).
  - rewrite (Pkind x Hx), (Pid x Hx), rs_within. assumption.
  - rewrite (Pid x Hx), rs_within. apply andb_prop in Hp as [H1 H2]. rewrite H1. simpl.
    apply existsb_exists in H2 as (y & Hy & Ey). apply existsb_exists. exists y. split; [apply (Pmade x Hx); assumption | assumption].
Qed.

Lemma rs_tree : tree m -> tree m'.
Proof.
  intros (A & B & C & D). apply tree_intro.
  - apply rs_found. assumption.
  - rewrite rs_up_of. assumption.
  - intros h' Hh' Hne. destruct (rs_in h' Hh') as (x & Hx & ->). rewrite (Pid x Hx) in *. rewrite (Pup x Hx).
    rewrite rs_found. apply C; assumption.
  - intros h' Hh'. destruct (rs_in h' Hh') as (x & Hx & ->). exists (length (groups m')).
    change (In [] (chain m' (gid (phi x)))). rewrite rs_chain, (Pid x Hx). apply D. assumption.
Qed.

Lemma rs_gids : map gid (groups m') = map gid (groups m).
Proof. rewrite G, map_map. apply map_ext_in. assumption. Qed.

Lemma rs_names : names_once m -> names_once m'.
Proof. unfold names_once. rewrite rs_gids. auto. Qed.

Lemma rs_one_try : one_try m -> one_try m'.
Proof.
  unfold one_try. rewrite G, !flat_map_concat_map, !map_map.
  replace (map (fun x => match kind (phi x) with Try b => [b] | _ => [] end) (groups m))
    with (map (fun x => match kind x with Try b => [b] | _ => [] end) (groups m)) by (apply map_ext_in; intros x Hx; rewrite Pkind; auto).
  replace (map (fun x => match kind (phi x) with Block q => [q] | _ => [] end) (groups m))
    with (map (fun x => match kind x with Block q => [q] | _ => [] end) (groups m)) by (apply map_ext_in; intros x Hx; rewrite Pkind; auto).
  auto.
Qed.

(* Everything but where a layer's facts are made, and whether layers
   join. *)
Lemma rs_wf_parts :
  wf improve m ->
  tree m' /\ names_once m' /\ no_block_after_verdict m' /\ trial_holds_frame m' /\
  waiter_in_parent m' /\ waiters_once m' /\ waiters_live m' /\ waited_for m' /\ in_groups m' /\
  asides_once m' /\ asides_live m' /\ asides_fresh m' /\ openers_apart m' /\ items_apart m' /\ one_try m'.
Proof.
  intros (T & N & O & B & F & W1 & W2 & W3 & W4 & IG & A1 & A2 & A3 & OA & IA & OT & C).
  split; [apply rs_tree; assumption |]. split; [apply rs_names; assumption |].
  split; [intros h' q Hh' Hk; destruct (rs_in h' Hh') as (x & Hx & ->); rewrite V; apply (B x q Hx); rewrite <- (Pkind x Hx); assumption |].
  split.
  { intros h' Hh' Hk. destruct (rs_in h' Hh') as (x & Hx & ->). rewrite (Pkind x Hx) in Hk.
    destruct (F x Hx Hk) as (F1 & F2 & F3). rewrite (Pup x Hx). split; [| split].
    - rewrite Ts. assumption.
    - intros y' Hy' Hu Hg. destruct (rs_in y' Hy') as (y & Hy & ->). rewrite (Pup y Hy) in Hu. rewrite (Pid y Hy) in *.
      rewrite (Pid x Hx). apply F2; assumption.
    - rewrite It. assumption. }
  split.
  { intros g k t h' Hw Hf. rewrite Aw in Hw. rewrite rs_find in Hf. destruct (find_group m g) as [x |] eqn:E; [| discriminate].
    injection Hf as <-. pose proof E as E'. apply find_group_some in E' as [Hx _]. rewrite (Pup x Hx). apply (W1 g k t x Hw E). }
  split; [unfold waiters_once; rewrite Aw; assumption |].
  split; [intros e He; rewrite Aw in He; apply rs_found, W3, He |].
  split; [intros h' Hh'; destruct (rs_in h' Hh') as (x & Hx & ->); rewrite (Pkind x Hx), (Pid x Hx), Aw; apply W4, Hx |].
  split.
  { destruct IG as (I1 & I2). split.
    - intros t Ht. rewrite Ts in Ht. apply rs_found, I1, Ht.
    - intros e He. rewrite It in He. rewrite !rs_found. apply I2, He. }
  split; [unfold asides_once; rewrite As; assumption |].
  split.
  { destruct A2 as (X1 & X2). split.
    - intros e He. rewrite As in He. destruct (X1 e He) as (x & E & Hk). exists (phi x). rewrite rs_find, E.
      apply find_group_some in E as [Hx _]. rewrite (Pkind x Hx). auto.
    - intros h' Hh' Hk. destruct (rs_in h' Hh') as (x & Hx & ->). rewrite (Pkind x Hx) in Hk. rewrite (Pid x Hx), As. apply X2; assumption. }
  split; [intros x ts gs ws its xs Hx; rewrite As in Hx; apply (A3 x ts gs ws its xs Hx) |].
  split; [unfold openers_apart; rewrite Ts; assumption |]. split; [unfold items_apart; rewrite It; assumption |].
  apply rs_one_try. assumption.
Qed.

(* Where no layer changes, the layers stay home and join. *)
Hypothesis Play : forall x, In x (groups m) -> layer (phi x) = layer x.

Lemma rs_layer_of g : layer_of m' g = layer_of m g.
Proof.
  unfold layer_of. rewrite rs_find. destruct (find_group m g) as [x |] eqn:E; [| reflexivity].
  simpl. apply find_group_some in E as [Hx _]. apply Play. assumption.
Qed.

Lemma rs_consistent : consistent improve m -> consistent improve m'.
Proof.
  intros C g f. unfold on_groups. rewrite rs_chain, rs_upto_round.
  replace (flat_map _ _) with (on_groups m (upto_round m (chain m g)) f); [apply C |].
  unfold on_groups. apply flat_map_ext. intro x. rewrite rs_layer_of. reflexivity.
Qed.

Lemma rs_upto_frame l : upto_frame m' l = upto_frame m l.
Proof. induction l as [| x l IH]; simpl; [reflexivity |]. rewrite rs_through, IH. reflexivity. Qed.

Lemma rs_to_frame g : to_frame m' g = to_frame m g.
Proof. unfold to_frame. rewrite rs_chain, rs_upto_frame. reflexivity. Qed.

Lemma rs_makes x f : In x (groups m) -> makes x f = true -> makes (phi x) f = true.
Proof.
  intros Hx H. unfold makes in *. destruct (fact_of_code f); [rewrite (Pkind x Hx); assumption |].
  apply existsb_exists in H as (c & Hc & E). apply existsb_exists. exists c. split; [apply (Pmade x Hx); assumption | assumption].
Qed.

(* What was made on a way stays made on it. *)
Lemma rs_on_way_fact g f :
  existsb (fun x => match find_group m x with Some y => makes y f | None => false end) (to_frame m g) = true ->
  existsb (fun x => match find_group m' x with Some y => makes y f | None => false end) (to_frame m' g) = true.
Proof.
  rewrite rs_to_frame. apply existsb_mono. intros x _. rewrite rs_find. destruct (find_group m x) as [y |] eqn:E; [| discriminate].
  apply find_group_some in E as [Hy _]. simpl. apply rs_makes, Hy.
Qed.

Lemma rs_on_way : layers_on_way m -> layers_on_way m'.
Proof.
  intros L h' f v Hh' Hne Hf. destruct (rs_in h' Hh') as (x & Hx & ->). rewrite (Pid x Hx) in *. rewrite (Play x Hx) in Hf.
  apply rs_on_way_fact. apply (L x f v); assumption.
Qed.

Lemma rs_layers_home : layers_home m -> layers_home m'.
Proof.
  intros L h' f v Hh' Hne Hf. destruct (rs_in h' Hh') as (x & Hx & ->). rewrite (Pid x Hx) in *. rewrite (Play x Hx) in Hf.
  rewrite rs_frame_of. apply rs_made_inside. apply (L x f v); assumption.
Qed.

Lemma rs_inv : inv m -> one_maker m' -> inv m'.
Proof.
  intros [W [L [Xr [Xi Xb]]]] O. pose proof (rs_wf_parts W) as (T & N & B & F & W1 & W2 & W3 & W4 & IG & A1 & A2 & A3 & OA & IA & OT).
  split; [| split; [apply rs_on_way, L | split; [rewrite rs_kind_of; exact Xr | split; [rewrite It; exact Xi |
    intros h' q Hh' Hk; destruct (rs_in h' Hh') as (x & Hx & ->); rewrite (Pkind x Hx) in Hk; rewrite (Pup x Hx); apply (Xb x q Hx Hk)]]]].
  repeat (split; [assumption |]). apply rs_consistent. apply W.
Qed.

End Reshape.

(* One group set in place. *)
Lemma set_group_reshape m h h' :
  names_once m -> In h (groups m) -> gid h' = gid h ->
  groups (set_group m h') = map (fun x => if same_path (gid x) (gid h') then h' else x) (groups m) /\
  (forall x, In x (groups m) -> gid ((fun x => if same_path (gid x) (gid h') then h' else x) x) = gid x) /\
  (forall x, In x (groups m) -> (fun x => if same_path (gid x) (gid h') then h' else x) x = x \/ x = h).
Proof.
  intros N Hin Hg. split; [reflexivity |]. split.
  - intros x Hx. destruct (same_path (gid x) (gid h')) eqn:E; [apply same_path_true in E; congruence | reflexivity].
  - intros x Hx. destruct (same_path (gid x) (gid h')) eqn:E; [right | left; reflexivity].
    apply same_path_true in E. rewrite Hg in E. apply (nodup_map_inj gid (groups m)); assumption.
Qed.

(* A group set in place, keeping its name, up and kind and what it made,
   and its layer. *)
Lemma inv_set_group m h h' :
  inv m -> In h (groups m) -> gid h' = gid h -> up h' = up h -> kind h' = kind h -> incl (made h) (made h') ->
  layer h' = layer h -> one_maker (set_group m h') -> inv (set_group m h').
Proof.
  intros I Hin Hg Hu Hk Hm Hl O. pose proof (proj1 (proj2 (proj1 I))) as N.
  destruct (set_group_reshape m h h' N Hin Hg) as (G & Pid & P).
  apply (rs_inv m _ _ G Pid); try reflexivity; try assumption;
    intros x Hx; destruct (P x Hx) as [-> | ->]; try reflexivity; try (apply incl_refl);
    destruct (same_path (gid h) (gid h')) eqn:E; try (rewrite Hg, same_path_refl in E; discriminate); assumption.
Qed.

(* A tell in the group of a task, of a fact made in its frame. *)
Lemma inv_tell m t c v x :
  inv m -> In t (tasks m) -> made_here m (group_of t) c = true ->
  match held_in improve m (upto_round m (chain m (group_of t))) c with Some w => improve c w v <> None | None => True end ->
  ((find (layer_of m (group_of t)) c = None /\ x = v) \/
   (exists o, find (layer_of m (group_of t)) c = Some o /\ improve c o v = Some x)) ->
  one_maker (tell_in m (group_of t) c x) -> inv (tell_in m (group_of t) c x).
Proof.
  intros I Ht Mh Fit Hx O. set (g := group_of t) in *.
  pose proof I as ((T & N & O0 & B & F & W1 & W2 & W3 & W4 & IG & A1 & A2 & A3 & OA & IA & OT & C) & L & Xr & Xi & Xb).
  assert (Fg : find_group m g <> None) by (apply (task_group_found m t); assumption).
  destruct (find_group m g) as [h |] eqn:Eh; [| contradiction]. pose proof Eh as Eh'. apply find_group_some in Eh' as [Hin Hid].
  set (phi := fun y => if same_path (gid y) (gid h) then told_group h c x else y).
  assert (G : groups (tell_in m g c x) = map phi (groups m)) by (rewrite tell_in_groups, Eh; reflexivity).
  assert (P : forall y, In y (groups m) -> phi y = y \/ (y = h /\ phi y = told_group h c x)).
  { intros y Hy. unfold phi. destruct (same_path (gid y) (gid h)) eqn:E; [right | left; reflexivity].
    apply same_path_true in E. split; [apply (nodup_map_inj gid (groups m)); assumption | reflexivity]. }
  assert (Pid : forall y, In y (groups m) -> gid (phi y) = gid y) by (intros y Hy; destruct (P y Hy) as [-> | [-> ->]]; reflexivity).
  assert (Pup : forall y, In y (groups m) -> up (phi y) = up y) by (intros y Hy; destruct (P y Hy) as [-> | [-> ->]]; reflexivity).
  assert (Pk : forall y, In y (groups m) -> kind (phi y) = kind y) by (intros y Hy; destruct (P y Hy) as [-> | [-> ->]]; reflexivity).
  assert (Pm : forall y, In y (groups m) -> incl (made y) (made (phi y))) by (intros y Hy; destruct (P y Hy) as [-> | [-> ->]]; apply incl_refl).
  set (m' := tell_in m g c x) in *.
  assert (Ts : tasks m' = tasks m) by apply tasks_tell_in. assert (Aw : awaiting m' = awaiting m) by apply awaiting_tell_in.
  assert (It : items m' = items m) by apply items_tell_in. assert (As : aside m' = aside m) by apply aside_tell_in.
  assert (V : verdicts m' = verdicts m) by apply verdicts_tell_in.
  pose proof (rs_wf_parts m m' phi G Pid Pup Pk Ts Aw It As V (proj1 I))
    as (T' & N' & B' & F' & W1' & W2' & W3' & W4' & IG' & A1' & A2' & A3' & OA' & IA' & OT').
  split; [| split].
  - repeat (split; [assumption |]). apply (consistent_tell m t c v x); assumption.
  - intros h' f w Hh' Hne Hf. destruct (rs_in m m' phi G h' Hh') as (y & Hy & ->). rewrite (Pid y Hy) in *.
    apply (rs_on_way_fact m m' phi G Pid Pup Pk Pm).
    destruct (P y Hy) as [Ey | [-> Ey]]; rewrite Ey in Hf; [apply (L y f w); assumption |].
    simpl in Hf. destruct (Nat.eqb f c) eqn:Efc; [| apply (L h f w); assumption].
    apply Nat.eqb_eq in Efc. subst f. rewrite Hid. apply made_here_on_way; assumption.
  - split; [rewrite (rs_kind_of m m' phi G Pid Pk); assumption |]. split; [rewrite It; assumption |].
    intros h' q Hh' Hk. destruct (rs_in m m' phi G h' Hh') as (y & Hy & ->). rewrite (Pk y Hy) in Hk. rewrite (Pup y Hy). apply (Xb y q Hy Hk).
Qed.

(* ------------------------------------------------------------ a group opened *)

(* A new group [n], empty, under a group [g] of [m]: what reads the
   groups reads them as in [m] off [n], and [n]'s chain is [g]'s with [n]
   in front. *)
Section AddGroup.
Variables (m M : machine) (n g : list nat) (kd : gkind).
Hypotheses (T : tree m) (N : names_once m) (Fn : find_group m n = None) (Fg : find_group m g <> None)
           (G : groups M = Group n g kd [] [] None [] [] :: groups m).

Lemma ag_root : n <> [].
Proof. intro E. subst. destruct T as (A & _). contradiction. Qed.

Lemma ag_find x : find_group M x = if same_path n x then Some (Group n g kd [] [] None [] []) else find_group m x.
Proof. unfold find_group at 1. rewrite G. simpl. destruct (same_path n x); reflexivity. Qed.

Lemma ag_find_old x : x <> n -> find_group M x = find_group m x.
Proof.
  intro H. rewrite ag_find. destruct (same_path n x) eqn:E; [apply same_path_true in E; congruence | reflexivity].
Qed.

Lemma ag_found_old x : find_group m x <> None -> x <> n.
Proof. intros H E. subst. contradiction. Qed.

Lemma ag_up_of_old x : x <> n -> up_of M x = up_of m x.
Proof. intro H. unfold up_of. rewrite ag_find_old by assumption. reflexivity. Qed.

Lemma ag_kind_of_old x : x <> n -> kind_of M x = kind_of m x.
Proof. intro H. unfold kind_of. rewrite ag_find_old by assumption. reflexivity. Qed.

Lemma ag_layer_of_old x : x <> n -> layer_of M x = layer_of m x.
Proof. intro H. unfold layer_of. rewrite ag_find_old by assumption. reflexivity. Qed.

Lemma ag_kind_of_new : kind_of M n = kd.
Proof. unfold kind_of. rewrite ag_find, same_path_refl. reflexivity. Qed.

Lemma ag_up_of_new : up_of M n = g.
Proof. unfold up_of. rewrite ag_find, same_path_refl. reflexivity. Qed.

(* A climb in [m] from anywhere but [n] never comes to [n]. *)
Lemma ag_climb_avoids k x : x <> n -> forall y, In y (climb k m x) -> y <> n.
Proof.
  revert x; induction k as [| k IH]; intros x Hx y Hy; simpl in Hy.
  - destruct Hy as [<- | []]. assumption.
  - destruct (same_path (up_of m x) x); [destruct Hy as [<- | []]; assumption |].
    destruct Hy as [<- | Hy]; [assumption |]. apply (IH (up_of m x)); [| assumption].
    destruct (up_of_root_or_found m x T) as [-> | F]; [apply not_eq_sym, ag_root | apply ag_found_old, F].
Qed.

Lemma ag_chain_old x : x <> n -> chain M x = chain m x.
Proof.
  intro H. pose proof T as (A & R & U & _). unfold chain. rewrite G. cbn [length].
  rewrite (climb_agree _ m M x).
  - rewrite <- Nat.add_1_r. apply climb_stable; [apply chain_root_all, T | assumption].
  - intros y Hy. apply ag_up_of_old. apply (ag_climb_avoids _ x H y Hy).
Qed.

Lemma ag_chain_new : chain M n = n :: chain m g.
Proof.
  assert (Hg : g <> n) by (intro C; subst; apply Fg; assumption).
  unfold chain. rewrite G. cbn [length climb]. rewrite ag_up_of_new. destruct (same_path g n) eqn:E.
  - apply same_path_true in E. contradiction.
  - f_equal. apply climb_agree. intros y Hy. apply ag_up_of_old. apply (ag_climb_avoids _ g Hg y Hy).
Qed.

Lemma ag_found_mono x : find_group m x <> None -> find_group M x <> None.
Proof. intro H. rewrite ag_find. destruct (same_path n x); [discriminate | assumption]. Qed.

Lemma ag_find_new : find_group M n = Some (Group n g kd [] [] None [] []).
Proof. rewrite ag_find, same_path_refl. reflexivity. Qed.

Lemma ag_upto_round l : (forall y, In y l -> y <> n) -> upto_round M l = upto_round m l.
Proof.
  induction l as [| y l IH]; intro H; simpl; [reflexivity |].
  rewrite ag_kind_of_old by (apply H; left; reflexivity). rewrite IH by (intros z Hz; apply H; right; assumption). reflexivity.
Qed.



Lemma ag_on_groups l f : (forall y, In y l -> y <> n) -> on_groups M l f = on_groups m l f.
Proof.
  intro H. unfold on_groups. induction l as [| y l IH]; simpl; [reflexivity |].
  rewrite ag_layer_of_old by (apply H; left; reflexivity). f_equal. apply IH. intros z Hz. apply H. right. assumption.
Qed.

Lemma ag_through_old y : y <> n -> through M y = through m y.
Proof. intro H. unfold through. rewrite ag_kind_of_old by assumption. reflexivity. Qed.

Lemma ag_frame_of_old x : x <> n -> frame_of M x = frame_of m x.
Proof.
  intro H. unfold frame_of. rewrite ag_chain_old by assumption. f_equal. apply filter_ext_in. intros y Hy.
  rewrite ag_through_old; [reflexivity |]. unfold chain in Hy. apply (ag_climb_avoids _ x H y Hy).
Qed.

Lemma ag_made_inside x f : made_inside m x f = true -> made_inside M x f = true.
Proof.
  unfold made_inside. rewrite G. destruct (fact_of_code f) as [b k | c]; intro H; apply existsb_exists in H as (y & Hy & Hp);
    simpl; apply orb_true_iff; right; apply existsb_exists; exists y; (split; [assumption |]);
    assert (Hn : gid y <> n) by (apply ag_found_old; rewrite (find_gid m y N Hy); discriminate);
    unfold within; rewrite ag_chain_old by assumption; exact Hp.
Qed.

End AddGroup.

(* A climb from anywhere passes only groups whose own chain is a part of
   it, found or not. *)
Lemma chain_unfound m y : tree m -> find_group m y = None -> chain m y = [y; []].
Proof.
  intros T Fy. pose proof T as (A & R & _ & _). unfold chain. destruct (length (groups m)) eqn:L.
  - destruct (groups m) eqn:Eg; [| discriminate]. exfalso. apply A. unfold find_group. rewrite Eg. reflexivity.
  - simpl. assert (Hu : up_of m y = []) by (unfold up_of; rewrite Fy; reflexivity). rewrite Hu.
    destruct (same_path [] y) eqn:E; [apply same_path_true in E; subst y; contradiction |]. rewrite climb_root by assumption. reflexivity.
Qed.

Lemma chain_of_root m : tree m -> chain m [] = [[]].
Proof. intros (_ & R & _ & _). apply climb_root, R. Qed.

Lemma chain_sub_all m y x a : tree m -> In x (chain m y) -> In a (chain m x) -> In a (chain m y).
Proof.
  intros T Hx Ha. destruct (find_group m y) as [hy |] eqn:Fy; [apply (chain_sub m y x a T); [rewrite Fy; discriminate | assumption | assumption] |].
  rewrite (chain_unfound m y T Fy) in Hx. destruct Hx as [E | [E | []]]; subst x; [exact Ha |].
  rewrite (chain_of_root m T) in Ha. destruct Ha as [<- | []]. apply chain_root_all, T.
Qed.

(* What is not inside [g] has nothing inside [g] on its way out. *)
Lemma out_chain m g x y : tree m -> within m x g = false -> In y (chain m x) -> within m y g = false.
Proof.
  intros T Wx Hy. destruct (within m y g) eqn:Wy; [| reflexivity]. apply within_iff in Wy.
  rewrite <- Wx. symmetry. apply within_iff, (chain_sub_all m x y g T Hy Wy).
Qed.

Lemma find_filter_out {A} (p q : A -> bool) l : (forall y, p y = true -> q y = true) -> List.find p (filter q l) = List.find p l.
Proof.
  intro H. induction l as [| y l IH]; simpl; [reflexivity |]. destruct (p y) eqn:Py.
  - rewrite (H y Py). simpl. rewrite Py. reflexivity.
  - destruct (q y); simpl; [rewrite Py |]; exact IH.
Qed.

Lemma find_filter_none {A} (p q : A -> bool) l : (forall y, p y = true -> q y = false) -> List.find p (filter q l) = None.
Proof.
  intro H. induction l as [| y l IH]; simpl; [reflexivity |]. destruct (q y) eqn:Qy; [| exact IH].
  simpl. destruct (p y) eqn:Py; [rewrite (H y Py) in Qy; discriminate | exact IH].
Qed.

Lemma filter_comm {A} (p q : A -> bool) l : filter p (filter q l) = filter q (filter p l).
Proof. induction l as [| x l IH]; simpl; [reflexivity |]. destruct (p x) eqn:P, (q x) eqn:Q; simpl; rewrite ?P, ?Q, IH; reflexivity. Qed.

Lemma nodup_flat_map_filter {A B} (f : A -> list B) (p : A -> bool) l : NoDup (flat_map f l) -> NoDup (flat_map f (filter p l)).
Proof.
  induction l as [| x l IH]; intro Nd; simpl; [constructor |]. simpl in Nd.
  pose proof (NoDup_app_remove_l _ _ Nd) as N2. destruct (p x); simpl; [| apply IH, N2].
  apply NoDup_app; [apply (NoDup_app_remove_r _ _ Nd) | apply IH, N2 |]. intros a Ha Hb.
  apply in_flat_map in Hb as (z & Hz & Hb). apply filter_In in Hz as [Hz _].
  apply (nodup_app_apart _ _ a Nd Ha). apply in_flat_map. exists z. auto.
Qed.

(* [g] cleared: what is not inside [g] reads as in [m], its chain the
   same, since a chain from outside [g] never enters it. *)
Section Clear.
Variables (m : machine) (g : list nat).
Hypotheses (T : tree m) (N : names_once m) (Hg : g <> []).
Let X := cleared m g.

Lemma cl_find x : find_group X x = if within m x g then None else find_group m x.
Proof.
  unfold find_group. change (groups X) with (filter (fun h => negb (within m (gid h) g)) (groups m)).
  destruct (within m x g) eqn:W.
  - apply find_filter_none. intros y E. apply same_path_true in E. rewrite E, W. reflexivity.
  - apply find_filter_out. intros y E. apply same_path_true in E. rewrite E, W. reflexivity.
Qed.

Lemma cl_find_out x : within m x g = false -> find_group X x = find_group m x.
Proof. intro W. rewrite cl_find, W. reflexivity. Qed.

Lemma cl_find_in x : within m x g = true -> find_group X x = None.
Proof. intro W. rewrite cl_find, W. reflexivity. Qed.

Lemma cl_up_of x : within m x g = false -> up_of X x = up_of m x.
Proof. intro W. unfold up_of. rewrite cl_find_out by exact W. reflexivity. Qed.

Lemma cl_kind_of x : within m x g = false -> kind_of X x = kind_of m x.
Proof. intro W. unfold kind_of. rewrite cl_find_out by exact W. reflexivity. Qed.

Lemma cl_root : within m [] g = false.
Proof.
  destruct (within m [] g) eqn:W; [| reflexivity]. apply within_iff in W. rewrite (chain_of_root m T) in W.
  destruct W as [E | []]. symmetry in E. contradiction.
Qed.

(* The group around a group outside [g] is outside it. *)
Lemma cl_up_out h : In h (groups m) -> within m (gid h) g = false -> within m (up h) g = false.
Proof.
  intros Hin W. destruct (list_eq_dec Nat.eq_dec (gid h) []) as [E | Ne].
  - rewrite <- (up_of_gid m h N Hin), E. pose proof T as (_ & R & _). rewrite R. exact cl_root.
  - apply (out_chain m g (gid h)); [exact T | exact W |]. rewrite (chain_climb_nonroot m h T N Hin Ne). right. apply chain_head.
Qed.

Lemma cl_groups h : In h (groups X) <-> In h (groups m) /\ within m (gid h) g = false.
Proof. change (groups X) with (filter (fun h => negb (within m (gid h) g)) (groups m)). rewrite filter_In, negb_true_iff. reflexivity. Qed.

Lemma cl_tree : tree X.
Proof.
  pose proof T as (A & R & U & _). apply tree_intro.
  - rewrite cl_find_out by exact cl_root. exact A.
  - rewrite cl_up_of by exact cl_root. exact R.
  - intros h Hh Hne. apply cl_groups in Hh as [Hh W]. rewrite cl_find_out by (apply cl_up_out; assumption). apply U; assumption.
  - intros h Hh. apply cl_groups in Hh as [Hh W]. exists (length (groups m)).
    rewrite (climb_agree _ m X).
    + apply chain_root_all, T.
    + intros y Hy. apply cl_up_of, (out_chain m g (gid h)); assumption.
Qed.

Lemma cl_chain x : within m x g = false -> chain X x = chain m x.
Proof.
  intro W. pose proof cl_tree as TX. pose proof T as (_ & R & _). pose proof TX as (_ & RX & _).
  unfold chain at 1. rewrite <- (climb_stable _ (length (groups m)) X x (chain_root_all X x TX) RX).
  rewrite (climb_agree _ m X).
  - rewrite Nat.add_comm. apply climb_stable; [apply chain_root_all, T | exact R].
  - intros y Hy. apply cl_up_of, (out_chain m g x); [exact T | exact W |].
    rewrite Nat.add_comm, (climb_stable _ _ m x (chain_root_all m x T) R) in Hy. exact Hy.
Qed.

Lemma cl_within x a : within m x g = false -> within X x a = within m x a.
Proof. intro W. unfold within. rewrite cl_chain by exact W. reflexivity. Qed.

Lemma cl_through x : within m x g = false -> through X x = through m x.
Proof. intro W. unfold through. rewrite cl_kind_of by exact W. reflexivity. Qed.

Lemma cl_names : names_once X.
Proof. apply (names_filter_groups m X (fun h => negb (within m (gid h) g)) N). reflexivity. Qed.

End Clear.

Definition opening (kd : gkind) := match kd with Frame | Try _ | Round _ _ _ _ => True | _ => False end.

(* A task opens a group under its own: the task [s] runs in it, and the
   waiter [w] waits for it in the task's group. *)
Lemma inv_open_group m i t n kd s w :
  inv m -> nth_error (tasks m) i = Some t -> opening kd -> group_of s = n -> fst (fst w) = n ->
  group_of (snd w) = group_of t ->
  placed (Machine (s :: without i (tasks m)) (Group n (group_of t) kd [] [] None [] [] :: groups m) (w :: awaiting m)
                  (items m) (aside m) (verdicts m) (said m) (steps m)) ->
  inv (Machine (s :: without i (tasks m)) (Group n (group_of t) kd [] [] None [] [] :: groups m) (w :: awaiting m)
               (items m) (aside m) (verdicts m) (said m) (steps m)).
Proof.
  set (M := Machine (s :: without i (tasks m)) (Group n (group_of t) kd [] [] None [] [] :: groups m) (w :: awaiting m)
                    (items m) (aside m) (verdicts m) (said m) (steps m)).
  intros I Hi Kd Hs Hw Hwt Pl. pose proof (nth_error_In _ _ Hi) as Ht. set (g := group_of t) in *.
  pose proof I as ((T & N & O & B & F & W1 & W2 & W3 & W4 & IG & A1 & A2 & A3 & OA & IA & OT & C) & L & Xr & Xi & Xb).
  destruct Pl as (NM & OM & OpM & ItM & TrM).
  assert (G : groups M = Group n g kd [] [] None [] [] :: groups m) by reflexivity.
  assert (Fn : find_group m n = None).
  { destruct (find_group m n) as [x |] eqn:E; [| reflexivity]. exfalso. apply find_group_some in E as [Hx Hid].
    unfold names_once in NM. rewrite G in NM. simpl in NM. inversion NM as [| ? ? Nn _]. apply Nn. rewrite <- Hid. apply in_map. assumption. }
  assert (Fg : find_group m g <> None) by (apply (task_group_found m t); assumption).
  pose proof (ag_root m M n g kd T Fn G) as Rn.
  assert (Hgn : g <> n) by (apply (ag_found_old m n Fn); assumption).
  pose proof (ag_find m M n g kd G) as AF. pose proof (ag_find_old m M n g kd G) as AFo.
  pose proof (ag_found_old m n Fn) as Fo. pose proof (ag_found_mono m M n g kd G) as Fm.
  assert (Gin : forall h', In h' (groups M) -> h' = Group n g kd [] [] None [] [] \/ In h' (groups m)) by (intros h' [H | H]; auto).
  assert (Kn : forall q, kd <> Block q) by (intros q E; subst; contradiction).
  assert (Kt : kd <> Trial) by (intro E; subst; contradiction).
  assert (Up : forall h, In h (groups m) -> find_group m (up h) <> None).
  { intros h Hin. rewrite <- (up_of_gid m h N Hin). destruct (up_of_root_or_found m (gid h) T) as [-> | H]; [apply T | assumption]. }
  split; [split |].
  - (* tree *)
    apply tree_intro.
    + apply Fm. apply T.
    + rewrite (ag_up_of_old m M n g kd G) by (apply not_eq_sym; assumption). apply T.
    + intros h' Hh' Hne. destruct (Gin h' Hh') as [-> | Hin]; simpl.
      * split; [apply Fm; assumption | assumption].
      * split; [apply Fm, Up, Hin | apply T; assumption].
    + intros h' Hh'. exists (length (groups M)). change (In [] (chain M (gid h'))). destruct (Gin h' Hh') as [-> | Hin]; simpl.
      * rewrite (ag_chain_new m M n g kd T Fn Fg G). right. apply chain_root_all, T.
      * rewrite (ag_chain_old m M n g kd T Fn G) by (apply Fo; rewrite (find_gid m h' N Hin); discriminate).
        apply chain_root_all, T.
  - split; [exact NM |]. split; [exact OM |].
    split.
    { intros h' q Hh' Hk. destruct (Gin h' Hh') as [-> | Hin]; [apply Kn in Hk; contradiction | apply (B h' q Hin Hk)]. }
    split.
    { intros h' Hh' Hk. destruct (Gin h' Hh') as [-> | Hin]; [contradiction |].
      destruct (F h' Hin Hk) as (F1 & F2 & F3).
      assert (Hu : up h' <> n) by (apply Fo, Up, Hin). split; [| split].
      - intros u [<- | Hu']; [rewrite Hs; apply not_eq_sym; assumption | apply F1, (in_without _ i), Hu'].
      - intros x Hx Hux Hgx. destruct (Gin x Hx) as [-> | Hxin]; [| apply F2; assumption].
        exfalso. simpl in Hux. apply (F1 t Ht). assumption.
      - exact F3. }
    split.
    { intros g0 k0 t0 h0 Hw0 Hf0. destruct Hw0 as [E | Hw0].
      - subst w. simpl in Hw, Hwt. subst g0. rewrite (ag_find_new m M n g kd G) in Hf0. injection Hf0 as <-. simpl. assumption.
      - assert (Hg0 : g0 <> n) by (apply Fo, (W3 (g0, k0, t0)), Hw0). rewrite AFo in Hf0 by assumption. apply (W1 g0 k0 t0 h0 Hw0 Hf0). }
    split.
    { unfold waiters_once. simpl. constructor; [| exact W2]. rewrite Hw. intro H. apply in_map_iff in H as (e & E & He).
      apply (Fo (fst (fst e))); [apply W3, He | assumption]. }
    split.
    { intros e [<- | He]; [rewrite Hw, (ag_find_new m M n g kd G); discriminate | apply Fm, W3, He]. }
    split.
    { intros h' Hh'. destruct (Gin h' Hh') as [-> | Hin].
      - simpl. destruct kd; try contradiction; simpl; left; assumption.
      - pose proof (W4 h' Hin) as Wh. destruct (kind h'); simpl in Wh |- *; try exact Logic.I; right; assumption. }
    split.
    { destruct IG as (I1 & I2). split.
      - intros u [<- | Hu]; [rewrite Hs, (ag_find_new m M n g kd G); discriminate | apply Fm, I1, (in_without _ i), Hu].
      - intros e He. destruct (I2 e He). split; apply Fm; assumption. }
    split; [exact A1 |].
    split.
    { destruct A2 as (X1 & X2). split.
      - intros e He. destruct (X1 e He) as (x & Ex & Kx). exists x. rewrite AFo; [auto |]. apply Fo. rewrite Ex. discriminate.
      - intros h' Hh' Hk. destruct (Gin h' Hh') as [-> | Hin]; [contradiction | apply X2; assumption]. }
    split; [exact A3 |]. split; [exact OpM |]. split; [exact ItM |]. split; [exact TrM |].
    (* consistent *)
    intros x f. destruct (list_eq_dec Nat.eq_dec x n) as [-> | Hx].
    + rewrite (ag_chain_new m M n g kd T Fn Fg G). simpl. rewrite (ag_kind_of_new m M n g kd G).
      assert (Av : forall y, In y (chain m g) -> y <> n) by (intros y Hy; apply (ag_climb_avoids m M n g kd T Fn G _ g Hgn y Hy)).
      assert (Ln : find (layer_of M n) f = None) by (unfold layer_of; rewrite (ag_find_new m M n g kd G); reflexivity).
      destruct kd; try contradiction; simpl; unfold on_groups; simpl; rewrite ?Ln; simpl;
        try (intro E; discriminate);
        (fold (on_groups M (upto_round M (chain m g)) f); rewrite (ag_upto_round m M n g _ G) by assumption;
         rewrite (ag_on_groups m M n g _ G) by (intros y Hy; apply Av, (upto_round_incl m _ y Hy)); apply C).
    + rewrite (ag_chain_old m M n g kd T Fn G) by assumption.
      assert (Av : forall y, In y (chain m x) -> y <> n) by (intros y Hy; apply (ag_climb_avoids m M n g kd T Fn G _ x Hx y Hy)).
      rewrite (ag_upto_round m M n g kd G) by assumption.
      rewrite (ag_on_groups m M n g kd G) by (intros y Hy; apply Av, (upto_round_incl m _ y Hy)). apply C.
  - split; [| split; [rewrite (ag_kind_of_old m M n g kd G) by (apply not_eq_sym; assumption); exact Xr | split; [exact Xi |]]].
    2: { intros h' q Hh' Hk. destruct (Gin h' Hh') as [-> | Hin]; [apply Kn in Hk; contradiction | apply (Xb h' q Hin Hk)]. }
    (* layers stay on their way *)
    intros h' f v Hh' Hne Hf. destruct (Gin h' Hh') as [-> | Hin]; [discriminate |].
    assert (Hn : gid h' <> n) by (apply Fo; rewrite (find_gid m h' N Hin); discriminate).
    assert (Av : forall y, In y (chain m (gid h')) -> y <> n) by (intros y Hy; apply (ag_climb_avoids m M n g kd T Fn G _ (gid h') Hn y Hy)).
    unfold to_frame. rewrite (ag_chain_old m M n g kd T Fn G) by assumption.
    replace (upto_frame M (chain m (gid h'))) with (upto_frame m (chain m (gid h'))).
    2: { clear Hf. induction (chain m (gid h')) as [| y l IH]; simpl; [reflexivity |].
         rewrite (ag_through_old m M n g kd G) by (apply Av; left; reflexivity). rewrite IH; [reflexivity |].
         intros z Hz. apply Av. right. assumption. }
    rewrite (existsb_ext_in _ (fun x => match find_group m x with Some y => makes y f | None => false end));
      [apply (L h' f v); assumption |].
    intros x Hx. rewrite AFo; [reflexivity |]. apply Av, (upto_frame_incl m), Hx.
Qed.


(* ------------------------------------------------------------ the place discipline (to be checked) *)

(* The invariants below are stated for the search to check before they
   are proved. Places are innermost first: [h :: rest] is the [h]th place
   on the level [rest]. *)

(* At or after [p] on its level, or under such a place: where a task at
   [p] may still make a hole, open, or leave an item. *)
Definition from (p q : list nat) : Prop :=
  match p with
  | [] => False
  | h :: rest => exists x h', h <= h' /\ q = x ++ h' :: rest
  end.

(* The same, but [p] itself: where a task at [p] may still name a group
   (a frame is named by the place after its opener, a round by the place
   under its asker). *)
Definition beyond (p q : list nat) : Prop := from p q /\ q <> p.

(* Strictly under [p]. *)
Definition under (p q : list nat) : Prop := exists x, x <> [] /\ q = x ++ p.

(* A frame where what a task answers ends: a check's or a block's
   question. *)
Definition terminal (fr : frame) : bool := match fr with CheckOf _ _ | BlockOf _ => true | _ => false end.

Definition terminal_stack (fs : list frame) : bool := match fs with [fr] => terminal fr | _ => false end.

(* A group whose waiter goes on where its body ended. *)
Definition at_end (m : machine) (g : list nat) : bool := match kind_of m g with Frame | Try _ => true | _ => false end.

Definition main_of (m : machine) g := match find_group m g with Some h => main h | None => None end.

(* What a task's frames may still name, [cur] being what the place it
   returns to may name: a put goes on at the body's place, a question at
   the place after its asker's, a frame or a try's body at its end; the
   answer to a check's or a block's question names nothing. [reg] is
   [from] or [beyond]. *)
Fixpoint frames_claim (reg : list nat -> list nat -> Prop) (m : machine) (fs : list frame)
         (cur : list nat -> Prop) (q : list nat) : Prop :=
  match fs with
  | [] => False
  | Back _ None _ _ _ _ _ :: rest => cur q \/ frames_claim reg m rest cur q
  | Back _ (Some _) _ _ _ pl _ :: rest =>
      if terminal_stack rest then False
      else reg (advance pl) q \/ frames_claim reg m rest (reg (advance pl)) q
  | MainOf g :: _ => if at_end m g then cur q else False
  | _ => False
  end.

(* What a live task may still name: from its place on, and what its
   frames may. A task right on a check's or a block's frame asks its
   question, under its place, and once answered names nothing. *)
Definition task_claim (reg : list nat -> list nat -> Prop) (m : machine) (t : task) (q : list nat) : Prop :=
  let at_place := match prog_of t with Ret _ => fun _ => False | _ => reg (place_of t) end in
  if terminal_stack (stack t) then match prog_of t with Ret _ => False | _ => under (place_of t) q end
  else at_place q \/ frames_claim reg m (stack t) (reg (place_of t)) q.

(* What a waiter may still name. A trial's waiter goes on at its own
   place; a frame's or a try's goes on where the body ended, which the
   body claims until it ends and the waiter after; a round's waiter
   answers the question that opened it. *)
Definition waiter_claim (reg : list nat -> list nat -> Prop) (m : machine) (w : waiter) (q : list nat) : Prop :=
  let '(n, _, t) := w in
  let cur := match kind_of m n with
             | Trial => reg (place_of t)
             | Frame | Try _ => match main_of m n with Some _ => reg (ends_of m n) | None => fun _ => False end
             | _ => fun _ => False
             end in
  cur q \/ frames_claim reg m (stack t) cur q.

(* Everything live that may still name: each with the task whose open
   questions name its holes. An item's task claims as a task. *)
Definition claimants (reg : list nat -> list nat -> Prop) (m : machine) : list (task * (list nat -> Prop)) :=
  map (fun t => (t, task_claim reg m t)) (tasks m) ++
  map (fun w => (snd w, waiter_claim reg m w)) (awaiting m) ++
  map (fun e => (snd e, task_claim reg m (snd e))) (items m).

(* The keys a claimant's holes are named with: its open questions, or,
   for a block's task that has asked nothing yet, the key its rule will
   have. *)
Definition hole_keys (t : task) : list nat :=
  match open_of t, stack t with
  | [], [BlockOf b] => [key_of b []]
  | o, _ => map fst o
  end.

Definition hole_at (t : task) (q : list nat) : nat := cell_name Hole (hole_keys t) q.

(* A task that may open its block's try: it still claims its place. *)
Definition try_opener (m : machine) (t : task) : Prop :=
  length (open_of t) = 1 /\ is_block m (frame_of m (group_of t)) = true /\ here (place_of t) = 0 /\
  terminal_stack (stack t) = false /\ task_claim from m t (place_of t).

(* The place discipline: no two live things may name at one place;
   nothing live is named at a place something live may still name;
   two places name two holes; and no block's try is open while a task
   of the block may open it. *)
Definition places_fresh (m : machine) : Prop :=
  (forall i j a b q, nth_error (claimants from m) i = Some a -> nth_error (claimants from m) j = Some b -> i <> j ->
     snd a q -> snd b q -> False) /\
  (forall a h, In a (claimants beyond m) -> In h (groups m) -> ~ snd a (gid h)) /\
  (forall a q h, In a (claimants from m) -> snd a q -> In h (groups m) -> ~ In (hole_at (fst a) q) (made h)) /\
  (forall a b q q', In a (claimants from m) -> In b (claimants from m) -> snd a q -> snd b q' -> q <> q' ->
     hole_at (fst a) q <> hole_at (fst b) q') /\
  (forall a e, In a (claimants from m) -> In e (items m) -> ~ snd a (place_of (snd e))) /\
  (forall t h, In t (tasks m) -> try_opener m t -> In h (groups m) -> kind h <> Try (block_of t)).

(* A task on a check's or a block's frame asks its question and answers
   it, and the question's frame above it passes the answer on: these
   continuations are fixed by the machine, and name nothing. *)
Definition terminal_shape (t : task) : Prop :=
  (forall q a, stack t = [CheckOf q a] ->
     (exists us, prog_of t = Ask (Ruled q us) (fun r => Ret r)) \/ exists r, prog_of t = Ret r) /\
  (forall b, stack t = [BlockOf b] -> prog_of t = Ask (Ruled b []) (fun r => Ret r) \/ exists r, prog_of t = Ret r) /\
  (forall fs k q sc fo op pl st fr, stack t = fs ++ [Back k (Some q) sc fo op pl st; fr] -> terminal fr = true ->
     k = fun r => Ret r).

(* A task's place is under the place of the asker of each question it
   is in, level by level, or at it for a round's waiter, which answers
   there: so what it names and what its askers name once answered are
   apart. *)
Fixpoint nested (p : list nat) (fs : list frame) : Prop :=
  match fs with
  | Back _ (Some _) _ _ _ pl _ :: rest => (p = pl \/ under pl p) /\ nested (advance pl) rest
  | Back _ None _ _ _ _ _ :: rest => nested p rest
  | _ => True
  end.

(* Every task, live, waiting or an item's, has the two shapes above. *)
Definition tasks_shaped (m : machine) : Prop :=
  forall t, (In t (tasks m) \/ In t (map snd (awaiting m)) \/ In t (map snd (items m))) ->
  terminal_shape t /\ nested (place_of t) (stack t).

(* What a trial set aside: a failed trial gives back to its frame what it
   took, and the machine it gives back satisfies [base], and so on for
   what that machine set aside. [ended] is the machine's own way to give
   it back; the answer the waiter gets does not matter to [base]. *)
Inductive restorable (base : machine -> Prop) : machine -> Prop :=
  | restorable_intro m :
      base m -> (forall x s r, In (Aside x s) (aside m) -> restorable base (ended m x None r)) -> restorable base m.

(* The invariant the induction would carry once these are checked. *)
Definition sound (m : machine) : Prop :=
  restorable (fun m => wf improve m /\ layers_on_way m /\ shaped m /\ places_fresh m /\ tasks_shaped m) m.

(* ------------------------------------------------------------ names are one-to-one *)

Lemma cantor_inj a b : Cantor.to_nat a = Cantor.to_nat b -> a = b.
Proof. intro E. rewrite <- (Cantor.cancel_of_to a), <- (Cantor.cancel_of_to b), E. reflexivity. Qed.

Lemma code_inj o o' : code o = code o' -> o = o'.
Proof. destruct o, o'; simpl; intro E; try discriminate; [injection E as ->|]; reflexivity. Qed.

Lemma path_code_inj p p' : path_code p = path_code p' -> p = p'.
Proof.
  revert p'; induction p as [| x p IH]; intros [| y p'] E; cbn [path_code] in E; try discriminate; [reflexivity |].
  apply Nat.succ_inj in E. apply cantor_inj in E. injection E as -> E. f_equal. apply IH, E.
Qed.

Lemma block_place_snoc x i : block_place (x ++ [i]) = x.
Proof.
  unfold block_place. rewrite length_app. simpl. rewrite Nat.add_1_r. simpl.
  induction x as [| a x IH]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma key_of_nil_inj q q' : key_of q [] = key_of q' [] -> q = q'.
Proof. unfold key_of. intro E. apply cantor_inj in E. injection E. auto. Qed.

(* Two holes are one only where their keys' outermost and their places
   in the block are. *)
Lemma hole_name_inj ks ks' q q' :
  cell_name Hole ks q = cell_name Hole ks' q' -> outermost ks = outermost ks' /\ block_place q = block_place q'.
Proof.
  unfold cell_name. intro E. apply cantor_inj in E. injection E as E1 E2. split; [apply code_inj, E1 | apply path_code_inj, E2].
Qed.

(* ------------------------------------------------------------ regions *)

Lemma app_same_suffix (x y r : list nat) a b : x ++ a :: r = y ++ b :: r -> x = y /\ a = b.
Proof.
  intro E. assert (L : length x = length y) by (apply (f_equal (@length _)) in E; rewrite !length_app in E; simpl in E; lia).
  revert y L E; induction x as [| u x IH]; intros [| v y] L E; simpl in *; try discriminate.
  - injection E. auto.
  - injection E as -> E. injection L as L. destruct (IH y L E) as [-> ->]. auto.
Qed.

Lemma from_refl p : p <> [] -> from p p.
Proof. intro N. destruct p as [| h r]; [contradiction |]. exists [], h. auto. Qed.

Lemma from_advance p q : p <> [] -> from (advance p) q -> from p q.
Proof. intro N. destruct p as [| h r]; [contradiction |]. intros (x & h' & L & E). exists x, h'. split; [simpl in L; lia | assumption]. Qed.

Lemma under_from p q : p <> [] -> under p q -> from p q.
Proof. intro N. destruct p as [| h r]; [contradiction |]. intros (x & _ & E). exists x, h. split; [lia | assumption]. Qed.

Lemma under_advance_apart p q : p <> [] -> under p q -> from (advance p) q -> False.
Proof.
  intro N. destruct p as [| h r]; [contradiction |].
  intros (x & Nx & E1) (y & h' & L & E2). rewrite E1 in E2. apply app_same_suffix in E2 as [_ E]. lia.
Qed.

Lemma under_under_apart i j q : i <> j -> under [i] q -> under [j] q -> False.
Proof.
  intros N (x & _ & E1) (y & _ & E2). rewrite E1 in E2. apply app_inj_tail in E2 as [_ E]. contradiction.
Qed.

(* ------------------------------------------------------------ the conductor keeps the place discipline *)

Section ConductorPlaces.
Variables (blocks : list nat) (given : list (nat * nat)) (answered : list (nat * result)).
Let asked := filter (fun b => negb (existsb (fun e => Nat.eqb (fst e) b) answered)) (nodup Nat.eq_dec blocks).
Let bs := combine (seq 0 (length asked)) asked.
Let c := conductor blocks given answered.

Lemma nth_combine_seq {A} (l : list A) k i e : nth_error (combine (seq k (length l)) l) i = Some e -> fst e = k + i.
Proof.
  revert k i; induction l as [| x l IH]; intros k [| i] E; simpl in E; try discriminate.
  - injection E as <-. simpl. lia.
  - rewrite (IH (S k) i E). lia.
Qed.

Definition block_task (e : nat * nat) := Task (Ask (Ruled (snd e) []) (fun r => Ret r)) [BlockOf (snd e)] [] [] [] [fst e] [fst e] 0.

Lemma conductor_tasks : tasks c = map block_task bs.
Proof. reflexivity. Qed.

Lemma conductor_claim reg t q : In t (tasks c) -> task_claim reg c t q -> exists e, In e bs /\ t = block_task e /\ under [fst e] q.
Proof.
  rewrite conductor_tasks. intros Ht H. apply in_map_iff in Ht as (e & <- & He). exists e. split; [assumption | split; [reflexivity |]].
  exact H.
Qed.

Lemma conductor_places_fresh : places_fresh c.
Proof.
  assert (Cl : forall reg, claimants reg c = map (fun t => (t, task_claim reg c t)) (tasks c))
    by (intro reg; unfold claimants; simpl; rewrite !app_nil_r; reflexivity).
  assert (Ga : forall h, In h (groups c) -> length (gid h) <= 1).
  { intros h Hin. destruct (conductor_group_cases blocks given answered h Hin) as [-> | (i & q & -> & _)]; simpl; lia. }
  assert (Un : forall i q, under [i] q -> 2 <= length q).
  { intros i q (x & Nx & ->). destruct x; [contradiction |]. simpl. rewrite length_app. simpl. lia. }
  split; [| split; [| split; [| split; [| split]]]].
  - intros i j a b q Ha Hb Nij Aq Bq. rewrite Cl in Ha, Hb. rewrite nth_error_map in Ha, Hb.
    destruct (nth_error (tasks c) i) as [ta |] eqn:Ei; [| discriminate]. destruct (nth_error (tasks c) j) as [tb |] eqn:Ej; [| discriminate].
    injection Ha as <-. injection Hb as <-. simpl in Aq, Bq.
    rewrite conductor_tasks, nth_error_map in Ei, Ej.
    destruct (nth_error bs i) as [ei |] eqn:Hi; [| discriminate]. destruct (nth_error bs j) as [ej |] eqn:Hj; [| discriminate].
    injection Ei as <-. injection Ej as <-. apply nth_combine_seq in Hi, Hj.
    apply (under_under_apart (fst ei) (fst ej) q); [lia | exact Aq | exact Bq].
  - intros a h Ha Hh Q. rewrite Cl in Ha. apply in_map_iff in Ha as (t & <- & Ht). simpl in Q.
    destruct (conductor_claim beyond t (gid h) Ht Q) as (e & _ & _ & U). pose proof (Un _ _ U). pose proof (Ga h Hh). lia.
  - intros a q h Ha Aq Hh Hm. destruct (conductor_group_cases blocks given answered h Hh) as [-> | (i & k & -> & _)]; contradiction.
  - intros a b q q' Ha Hb Aq Bq' N E. rewrite Cl in Ha, Hb.
    apply in_map_iff in Ha as (ta & <- & Ha). apply in_map_iff in Hb as (tb & <- & Hb). simpl in *.
    destruct (conductor_claim from ta q Ha Aq) as (ea & Hea & -> & (x & _ & ->)).
    destruct (conductor_claim from tb q' Hb Bq') as (eb & Heb & -> & (y & _ & ->)).
    unfold hole_at, hole_keys in E. cbn [open_of stack block_task] in E. apply hole_name_inj in E as [E1 E2]. simpl in E1. injection E1 as E1.
    apply key_of_nil_inj in E1. rewrite !block_place_snoc in E2. subst y.
    assert (Ee : ea = eb).
    { assert (Nd : NoDup (map snd bs)) by (unfold bs; rewrite map_snd_combine by apply length_seq; apply NoDup_filter, NoDup_nodup).
      apply (nodup_map_inj snd bs); assumption. }
    subst. contradiction.
  - intros a e Ha He. contradiction.
  - intros t h Ht (_ & _ & _ & Tr & _). rewrite conductor_tasks in Ht. apply in_map_iff in Ht as (e & <- & _). discriminate.
Qed.

Lemma conductor_tasks_shaped : tasks_shaped c.
Proof.
  intros t [Ht | [[] | []]]. rewrite conductor_tasks in Ht. apply in_map_iff in Ht as (e & <- & _).
  split; [| exact Logic.I]. split; [| split].
  - intros q a E. discriminate.
  - intros b E. injection E as <-. left. reflexivity.
  - intros fs k q sc fo op pl st fr E. apply (f_equal (@length _)) in E. rewrite length_app in E. simpl in E. lia.
Qed.

End ConductorPlaces.

(* ------------------------------------------------------------ claims, apart *)

Fixpoint apart (l : list (list nat -> Prop)) : Prop :=
  match l with [] => True | a :: r => (forall b, In b r -> forall q, a q -> b q -> False) /\ apart r end.

Lemma apart_nth l : apart l -> forall i j a b q, nth_error l i = Some a -> nth_error l j = Some b -> i <> j -> a q -> b q -> False.
Proof.
  induction l as [| c l IH]; intros A i j a b q Ha Hb N Aq Bq; [destruct i; discriminate |]. destruct A as [A1 A2].
  destruct i as [| i], j as [| j]; simpl in Ha, Hb; [contradiction | | |].
  - injection Ha as <-. apply (A1 b (nth_error_In _ _ Hb) q Aq Bq).
  - injection Hb as <-. apply (A1 a (nth_error_In _ _ Ha) q Bq Aq).
  - apply (IH A2 i j a b q Ha Hb); [lia | assumption | assumption].
Qed.

Lemma nth_apart l : (forall i j a b q, nth_error l i = Some a -> nth_error l j = Some b -> i <> j -> a q -> b q -> False) -> apart l.
Proof.
  induction l as [| c l IH]; intro H; simpl; [exact Logic.I |]. split.
  - intros b Hb q Cq Bq. destruct (In_nth_error _ _ Hb) as [j Hj]. apply (H 0 (S j) c b q eq_refl Hj); [lia | assumption | assumption].
  - apply IH. intros i j a b q Ha Hb N. apply (H (S i) (S j) a b q Ha Hb). lia.
Qed.

Lemma apart_perm l l' : Permutation l l' -> apart l -> apart l'.
Proof.
  induction 1 as [| x l l' P IH | x y l | l l' l'' P1 IH1 P2 IH2]; simpl; auto.
  - intros [A1 A2]. split; [| apply IH, A2]. intros b Hb. apply A1. apply (Permutation_in b (Permutation_sym P)), Hb.
  - intros [A1 [A2 A3]]. split; [| split; [| assumption]].
    + intros b [<- | Hb] q Xq Bq; [apply (A1 x (or_introl eq_refl) q Bq Xq) | apply (A2 b Hb q Xq Bq)].
    + intros b Hb q Yq Bq. apply (A1 b (or_intror Hb) q Yq Bq).
Qed.

Lemma apart_app l1 l2 : apart (l1 ++ l2) <-> apart l1 /\ apart l2 /\ (forall a b q, In a l1 -> In b l2 -> a q -> b q -> False).
Proof.
  induction l1 as [| c l1 IH]; simpl; [split; [intro H; split; [exact Logic.I | split; [assumption | intros a b q []]] | intros (_ & H & _); assumption] |].
  split.
  - intros [A1 A2]. apply IH in A2 as (B1 & B2 & B3). split; [split; [intros b Hb; apply A1, in_or_app; left; assumption | assumption] |].
    split; [assumption |]. intros a b q [<- | Ha] Hb Aq Bq; [apply (A1 b (in_or_app _ _ _ (or_intror Hb)) q Aq Bq) | apply (B3 a b q Ha Hb Aq Bq)].
  - intros ([A1 A2] & B & C). split.
    + intros b Hb. apply in_app_iff in Hb as [Hb | Hb]; [apply A1, Hb | intros q Cq Bq; apply (C c b q (or_introl eq_refl) Hb Cq Bq)].
    + apply IH. split; [assumption | split; [assumption |]]. intros a b q Ha Hb. apply C; [right |]; assumption.
Qed.

(* One claim split into claims inside it and apart. *)
Lemma apart_split a N Q : apart (a :: Q) -> (forall n, In n N -> forall q, n q -> a q) -> apart N -> apart (N ++ Q).
Proof.
  intros [A1 A2] Sub AN. apply apart_app. split; [assumption | split; [assumption |]].
  intros n b q Hn Hb Nq Bq. apply (A1 b Hb q (Sub n Hn q Nq) Bq).
Qed.

(* ------------------------------------------------------------ claimants as triples *)

Definition triple := (task * (list nat -> Prop) * (list nat -> Prop))%type.

Definition triples (m : machine) : list triple :=
  map (fun t => (t, task_claim from m t, task_claim beyond m t)) (tasks m) ++
  map (fun w => (snd w, waiter_claim from m w, waiter_claim beyond m w)) (awaiting m) ++
  map (fun e => (snd e, task_claim from m (snd e), task_claim beyond m (snd e))) (items m).

Definition tfrom (x : triple) := snd (fst x).
Definition tbeyond (x : triple) := snd x.
Definition ttask (x : triple) := fst (fst x).

Lemma claimants_from m : claimants from m = map (fun x => (ttask x, tfrom x)) (triples m).
Proof. unfold claimants, triples. rewrite !map_app, !map_map. reflexivity. Qed.

Lemma claimants_beyond m : claimants beyond m = map (fun x => (ttask x, tbeyond x)) (triples m).
Proof. unfold claimants, triples. rewrite !map_app, !map_map. reflexivity. Qed.

(* The first five clauses of the discipline, of claimants given as a
   list. *)
Definition fresh_list (L : list triple) (G : list group) (I : list item) : Prop :=
  apart (map tfrom L) /\
  (forall x h, In x L -> In h G -> ~ tbeyond x (gid h)) /\
  (forall x q h, In x L -> tfrom x q -> In h G -> ~ In (hole_at (ttask x) q) (made h)) /\
  (forall x y q q', In x L -> In y L -> tfrom x q -> tfrom y q' -> q <> q' -> hole_at (ttask x) q <> hole_at (ttask y) q') /\
  (forall x e, In x L -> In e I -> ~ tfrom x (place_of (snd e))).

Definition try_fresh (m : machine) := forall t h, In t (tasks m) -> try_opener m t -> In h (groups m) -> kind h <> Try (block_of t).

Lemma places_fresh_list m : places_fresh m <-> fresh_list (triples m) (groups m) (items m) /\ try_fresh m.
Proof.
  unfold places_fresh, fresh_list, try_fresh. rewrite claimants_from, claimants_beyond. split.
  - intros (A & B & C & D & E & F). split; [| exact F]. split; [| split; [| split; [| split]]].
    + apply nth_apart. intros i j a b q Ha Hb N. rewrite <- (map_map (fun x => (ttask x, tfrom x)) snd) in Ha, Hb.
      rewrite nth_error_map in Ha, Hb.
      destruct (nth_error (map (fun x => (ttask x, tfrom x)) (triples m)) i) as [a' |] eqn:Ea; [| discriminate].
      destruct (nth_error (map (fun x => (ttask x, tfrom x)) (triples m)) j) as [b' |] eqn:Eb; [| discriminate].
      injection Ha as <-. injection Hb as <-. apply (A i j a' b' q Ea Eb N).
    + intros x h Hx Hh. apply (B (ttask x, tbeyond x) h); [apply (in_map (fun x => (ttask x, tbeyond x))), Hx | assumption].
    + intros x q h Hx Q Hh. apply (C (ttask x, tfrom x) q h); [apply (in_map (fun x => (ttask x, tfrom x))), Hx | assumption | assumption].
    + intros x y q q' Hx Hy Q Q'. apply (D (ttask x, tfrom x) (ttask y, tfrom y)); [apply (in_map (fun x => (ttask x, tfrom x))), Hx | apply (in_map (fun x => (ttask x, tfrom x))), Hy | assumption | assumption].
    + intros x e Hx He. apply (E (ttask x, tfrom x)); [apply (in_map (fun x => (ttask x, tfrom x))), Hx | assumption].
  - intros ((A & B & C & D & E) & F). split; [| split; [| split; [| split; [| split]]]]; try exact F.
    + intros i j a b q Ha Hb N. apply (apart_nth _ A i j (snd a) (snd b) q); try assumption.
      * rewrite <- (map_map (fun x => (ttask x, tfrom x)) snd), nth_error_map, Ha. reflexivity.
      * rewrite <- (map_map (fun x => (ttask x, tfrom x)) snd), nth_error_map, Hb. reflexivity.
    + intros a h Ha Hh. apply in_map_iff in Ha as (x & <- & Hx). apply (B x h Hx Hh).
    + intros a q h Ha Q Hh. apply in_map_iff in Ha as (x & <- & Hx). apply (C x q h Hx Q Hh).
    + intros a b q q' Ha Hb Q Q'. apply in_map_iff in Ha as (x & <- & Hx). apply in_map_iff in Hb as (y & <- & Hy). apply (D x y); assumption.
    + intros a e Ha He. apply in_map_iff in Ha as (x & <- & Hx). apply (E x e Hx He).
Qed.

(* Two claimants become one claiming inside what they claimed, each of its
   places named as by the one that claimed it: the discipline holds
   still. *)
Lemma fresh_merge a b c Q G I :
  fresh_list (a :: b :: Q) G I ->
  (forall q, tbeyond c q -> tbeyond a q \/ tbeyond b q) ->
  (forall q, tfrom c q -> (tfrom a q /\ hole_at (ttask c) q = hole_at (ttask a) q) \/
                          (tfrom b q /\ hole_at (ttask c) q = hole_at (ttask b) q)) ->
  fresh_list (c :: Q) G I.
Proof.
  intros (A & B & C & D & E) Hb Hh. simpl in A. destruct A as [Aa [Ab AQ]].
  assert (Up : forall z q, In z (c :: Q) -> tfrom z q ->
                 exists z', In z' (a :: b :: Q) /\ tfrom z' q /\ hole_at (ttask z) q = hole_at (ttask z') q).
  { intros z q [<- | Hz] Zq; [| exists z; split; [right; right; exact Hz | auto]].
    destruct (Hh q Zq) as [[Aq Ea] | [Bq Eb]]; [exists a | exists b]; split; [left; reflexivity | auto | right; left; reflexivity | auto]. }
  split; [| split; [| split; [| split]]].
  - simpl. split; [| exact AQ]. intros b0 Hb0 q Cq Bq.
    destruct (Hh q Cq) as [[Aq _] | [Bq' _]]; [apply (Aa b0 (or_intror Hb0) q Aq Bq) | apply (Ab b0 Hb0 q Bq' Bq)].
  - intros x h [<- | Hx] Hh0 Xq; [| apply (B x h (or_intror (or_intror Hx)) Hh0 Xq)].
    destruct (Hb _ Xq) as [H | H]; [apply (B a h (or_introl eq_refl) Hh0 H) | apply (B b h (or_intror (or_introl eq_refl)) Hh0 H)].
  - intros x q h Hx Xq Hh0 Hm. destruct (Up x q Hx Xq) as (z & Hz & Zq & Ez). rewrite Ez in Hm. apply (C z q h Hz Zq Hh0 Hm).
  - intros x y q q' Hx Hy Xq Yq' N. destruct (Up x q Hx Xq) as (x' & Hx' & X'q & Ex). destruct (Up y q' Hy Yq') as (y' & Hy' & Y'q & Ey).
    rewrite Ex, Ey. apply (D x' y' q q'); assumption.
  - intros x e Hx He Xq. destruct (Up x _ Hx Xq) as (z & Hz & Zq & _). apply (E z e Hz He Zq).
Qed.

Lemma fresh_list_tail a Q G I : fresh_list (a :: Q) G I -> fresh_list Q G I.
Proof.
  intros (A & B & C & D & E). simpl in A. split; [apply A |]. split; [intros x h Hx; apply B; right; exact Hx |].
  split; [intros x q h Hx; apply C; right; exact Hx |]. split; [intros x y q q' Hx Hy; apply D; right; assumption |].
  intros x e Hx. apply E. right. exact Hx.
Qed.

Lemma fresh_list_groups L G G1 I :
  (forall h1, In h1 G1 -> exists h, In h G /\ gid h = gid h1 /\ made h = made h1) -> fresh_list L G I -> fresh_list L G1 I.
Proof.
  intros HG (A & B & C & D & E). split; [exact A |]. split.
  - intros x h1 Hx Hh1. destruct (HG h1 Hh1) as (h & Hh & Eg & _). rewrite <- Eg. apply (B x h Hx Hh).
  - split; [| split; [exact D | exact E]]. intros x q h1 Hx Xq Hh1. destruct (HG h1 Hh1) as (h & Hh & _ & Em). rewrite <- Em.
    apply (C x q h Hx Xq Hh).
Qed.

Lemma fresh_list_perm L L' G I : Permutation L L' -> fresh_list L G I -> fresh_list L' G I.
Proof.
  intros P (A & B & C & D & E). pose proof (fun x H => Permutation_in x (Permutation_sym P) H) as Pi.
  split; [apply (apart_perm _ _ (Permutation_map _ P) A) |]. split; [intros x h Hx; apply B, Pi, Hx |].
  split; [intros x q h Hx; apply C, Pi, Hx |]. split; [intros x y q q' Hx Hy; apply D; apply Pi; assumption |].
  intros x e Hx. apply E, Pi, Hx.
Qed.

Definition triple_equiv (x y : triple) :=
  ttask x = ttask y /\ (forall q, tfrom x q <-> tfrom y q) /\ (forall q, tbeyond x q <-> tbeyond y q).

Lemma forall2_back {A} (R : A -> A -> Prop) L L' y : Forall2 R L L' -> In y L' -> exists x, In x L /\ R x y.
Proof.
  induction 1 as [| x z L L' Exz F IH]; intro Hy; [contradiction |].
  destruct Hy as [<- | Hy]; [exists x; split; [left |]; auto | destruct (IH Hy) as (w & Hw & Ew); exists w; split; [right |]; auto].
Qed.

Lemma fresh_list_equiv L L' G I : Forall2 triple_equiv L L' -> fresh_list L G I -> fresh_list L' G I.
Proof.
  intros F (A & B & C & D & E). pose proof (fun y => forall2_back triple_equiv L L' y F) as Back.
  split; [| split; [| split; [| split]]].
  - clear B C D E Back. revert A. induction F as [| x y L L' Exy F IH]; simpl; [auto |]. intros [A1 A2]. split; [| apply IH, A2].
    intros b Hb q Yq Bq. apply in_map_iff in Hb as (y' & <- & Hy').
    destruct (forall2_back triple_equiv L L' y' F Hy') as (x' & Hx' & (_ & E2 & _)). destruct Exy as (_ & E1 & _).
    apply (A1 (tfrom x') (in_map _ _ _ Hx') q); [apply E1, Yq | apply E2, Bq].
  - intros y h Hy Hh Q. destruct (Back y Hy) as (x & Hx & (_ & _ & E3)). apply (B x h Hx Hh), E3, Q.
  - intros y q h Hy Q Hh. destruct (Back y Hy) as (x & Hx & (E1 & E2 & _)). rewrite <- E1. apply (C x q h Hx); [apply E2, Q | assumption].
  - intros y z q q' Hy Hz Q Q'. destruct (Back y Hy) as (x & Hx & (E1 & E2 & _)). destruct (Back z Hz) as (w & Hw & (E1' & E2' & _)).
    rewrite <- E1, <- E1'. apply (D x w); [assumption | assumption | apply E2, Q | apply E2', Q'].
  - intros y e Hy He Q. destruct (Back y Hy) as (x & Hx & (_ & E2 & _)). apply (E x e Hx He), E2, Q.
Qed.

Lemma hole_at_outer a b q : outermost (hole_keys a) = outermost (hole_keys b) -> hole_at a q = hole_at b q.
Proof. unfold hole_at, cell_name. intro E. rewrite E. reflexivity. Qed.

(* A claim split into claims inside it, apart, and new names made inside
   it but outside the new claims: the discipline holds still. *)
Lemma fresh_refine t ct cb Q N G I G1 I1 :
  fresh_list ((t, ct, cb) :: Q) G I ->
  (forall x, In x Q -> forall q, tbeyond x q -> tfrom x q) -> (forall q, cb q -> ct q) ->
  (forall n, In n N -> (forall q, tfrom n q -> ct q) /\ (forall q, tbeyond n q -> cb q) /\
                       (forall q, tfrom n q -> hole_at (ttask n) q = hole_at t q)) ->
  apart (map tfrom N) ->
  (forall h1, In h1 G1 -> (exists h, In h G /\ gid h = gid h1) \/ (cb (gid h1) /\ forall n, In n N -> ~ tbeyond n (gid h1))) ->
  (forall h1 c, In h1 G1 -> In c (made h1) ->
     (exists h, In h G /\ In c (made h)) \/ (exists q0, ct q0 /\ (forall n, In n N -> ~ tfrom n q0) /\ c = hole_at t q0)) ->
  (forall e1, In e1 I1 -> (exists e, In e I /\ place_of (snd e) = place_of (snd e1)) \/
                         (ct (place_of (snd e1)) /\ forall n, In n N -> ~ tfrom n (place_of (snd e1)))) ->
  fresh_list (N ++ Q) G1 I1.
Proof.
  intros (A & B & C & D & E) QB CB HN AN HG HM HI. simpl in A. destruct A as [A1 A2].
  assert (Ap : forall x q, In x Q -> ct q -> tfrom x q -> False) by (intros x q Hx Cq Xq; apply (A1 (tfrom x) (in_map _ _ _ Hx) q Cq Xq)).
  assert (T0 : In (t, ct, cb) ((t, ct, cb) :: Q)) by (left; reflexivity).
  assert (TQ : forall x, In x Q -> In x ((t, ct, cb) :: Q)) by (intros; right; assumption).
  (* each new claimant read as [t] *)
  assert (Up : forall x q, In x (N ++ Q) -> tfrom x q -> exists y, In y ((t, ct, cb) :: Q) /\ tfrom y q /\ hole_at (ttask x) q = hole_at (ttask y) q).
  { intros x q Hx Xq. apply in_app_iff in Hx as [Hx | Hx].
    - destruct (HN x Hx) as (F1 & _ & F3). exists (t, ct, cb). split; [assumption | split; [apply F1, Xq | apply F3, Xq]].
    - exists x. auto. }
  split; [| split; [| split; [| split]]].
  - rewrite map_app. apply (apart_split ct); [split; assumption | | assumption].
    intros n Hn q Nq. apply in_map_iff in Hn as (x & <- & Hx). apply (HN x Hx), Nq.
  - intros x h1 Hx Hh1 Xg. destruct (HG h1 Hh1) as [(h & Hh & Eg) | (Cg & Ng)].
    + rewrite <- Eg in Xg. apply in_app_iff in Hx as [Hx | Hx].
      * apply (B (t, ct, cb) h T0 Hh). apply (HN x Hx), Xg.
      * apply (B x h (TQ x Hx) Hh Xg).
    + apply in_app_iff in Hx as [Hx | Hx]; [apply (Ng x Hx Xg) | apply (Ap x (gid h1) Hx (CB _ Cg) (QB x Hx _ Xg))].
  - intros x q h1 Hx Xq Hh1 Hc. destruct (HM h1 _ Hh1 Hc) as [(h & Hh & Hc') | (q0 & Cq0 & Nq0 & Ec)].
    + destruct (Up x q Hx Xq) as (y & Hy & Yq & Ey). rewrite Ey in Hc'. apply (C y q h Hy Yq Hh Hc').
    + apply in_app_iff in Hx as [Hx | Hx].
      * destruct (HN x Hx) as (F1 & _ & F3). rewrite (F3 q Xq) in Ec.
        apply (D (t, ct, cb) (t, ct, cb) q q0 T0 T0 (F1 q Xq) Cq0); [intro Eq; subst q0; apply (Nq0 x Hx Xq) | assumption].
      * destruct (list_eq_dec Nat.eq_dec q q0) as [-> | Nqq]; [apply (Ap x q0 Hx Cq0 Xq) |].
        apply (D x (t, ct, cb) q q0 (TQ x Hx) T0 Xq Cq0 Nqq Ec).
  - intros x y q q' Hx Hy Xq Yq' N'. destruct (Up x q Hx Xq) as (x' & Hx' & X'q & Ex). destruct (Up y q' Hy Yq') as (y' & Hy' & Y'q & Ey).
    rewrite Ex, Ey. apply (D x' y' q q'); assumption.
  - intros x e1 Hx He1 Xp. destruct (HI e1 He1) as [(e & He & Ep) | (Cp & Np)].
    + rewrite <- Ep in Xp. destruct (Up x _ Hx Xp) as (y & Hy & Yp & _). apply (E y e Hy He Yp).
    + apply in_app_iff in Hx as [Hx | Hx]; [apply (Np x Hx Xp) | apply (Ap x _ Hx Cp Xp)].
Qed.

(* ------------------------------------------------------------ claims of a step *)

(* At or before [p] on its level, or under such a place. *)
Definition before_at (p q : list nat) : Prop :=
  match p with [] => False | h :: rest => exists x h', h' <= h /\ q = x ++ h' :: rest end.

Lemma before_at_not_from_advance p q : before_at p q -> ~ from (advance p) q.
Proof.
  destruct p as [| h r]; [contradiction |]. intros (x & h' & L & ->) (y & h'' & L' & E). simpl in L'.
  apply app_same_suffix in E as [_ E]. lia.
Qed.

Lemma before_at_advance p q : before_at p q -> before_at (advance p) q.
Proof. destruct p as [| h r]; [contradiction |]. intros (x & h' & L & ->). exists x, h'. simpl. split; [lia | reflexivity]. Qed.

Lemma before_at_refl p : p <> [] -> before_at p p.
Proof. intro N. destruct p as [| h r]; [contradiction |]. exists [], h. auto. Qed.

Lemma under_before_at p q : p <> [] -> under p q -> before_at p q.
Proof.
  intro N. destruct p as [| h r]; [contradiction |]. intros (x & Nx & ->).
  destruct (exists_last Nx) as (x' & a & ->). exists (x' ++ [a]), h. split; [lia | reflexivity].
Qed.

(* Before a place inside [pl]'s, is before [pl]. *)
Lemma before_at_up p0 pl q : pl <> [] -> (p0 = pl \/ under pl p0) -> before_at p0 q -> before_at pl q.
Proof.
  intros Npl [-> | (y & Ny & ->)] B; [assumption |]. destruct pl as [| hp rp]; [contradiction |].
  destruct y as [| y0 y]; [contradiction |]. simpl in B. destruct B as (x & h' & L & ->).
  exists (x ++ h' :: y), hp. split; [lia | rewrite <- app_assoc; reflexivity].
Qed.

Definition backs_placed (fs : list frame) := forall k q sc fo op pl st, In (Back k q sc fo op pl st) fs -> pl <> [].

(* Nothing before a task's place is claimed by its frames beyond what
   its place claims. *)
Lemma frames_avoid m fs : forall p0 cur q,
  nested p0 fs -> backs_placed fs -> before_at p0 q -> ~ cur q -> ~ frames_claim from m fs cur q.
Proof.
  induction fs as [| fr fs IH]; intros p0 cur q Ns Bp B Nc H; simpl in H; [assumption |].
  destruct fr as [k [qq |] sc fo op pl st | g | qq a | b]; simpl in Ns.
  - destruct (terminal_stack fs); [assumption |]. destruct Ns as [U Ns].
    assert (Npl : pl <> []) by (apply (Bp k (Some qq) sc fo op pl st); left; reflexivity).
    pose proof (before_at_up p0 pl q Npl U B) as Bpl.
    destruct H as [H | H]; [apply (before_at_not_from_advance pl q Bpl H) |].
    apply (IH (advance pl) (from (advance pl)) q Ns); [| apply before_at_advance, Bpl | apply before_at_not_from_advance, Bpl | assumption].
    intros k' q' sc' fo' op' pl' st' Hin. apply (Bp k' q' sc' fo' op' pl' st'). right. assumption.
  - destruct H as [H | H]; [contradiction |]. apply (IH p0 cur q Ns); try assumption.
    intros k' q' sc' fo' op' pl' st' Hin. apply (Bp k' q' sc' fo' op' pl' st'). right. assumption.
  - destruct (at_end m g); contradiction.
  - contradiction.
  - contradiction.
Qed.

Lemma frames_mono (r1 r2 : list nat -> list nat -> Prop) m fs : forall (c1 c2 : list nat -> Prop) q,
  (forall p q, r1 p q -> r2 p q) -> (forall q, c1 q -> c2 q) -> frames_claim r1 m fs c1 q -> frames_claim r2 m fs c2 q.
Proof.
  induction fs as [| fr fs IH]; intros c1 c2 q R C H; simpl in *; [assumption |].
  destruct fr as [k [qq |] sc fo op pl st | g | qq a | b]; try assumption.
  - destruct (terminal_stack fs); [assumption |]. destruct H as [H | H]; [left; apply R, H | right; apply (IH (r1 (advance pl))); auto].
  - destruct H as [H | H]; [left; apply C, H | right; apply (IH c1); auto].
  - destruct (at_end m g); [apply C, H | assumption].
Qed.

(* What frames claim from a place they are given is that place, or what
   they claim from nothing. *)
Lemma frames_split reg m fs : forall cur q, frames_claim reg m fs cur q -> cur q \/ frames_claim reg m fs (fun _ => False) q.
Proof.
  induction fs as [| fr fs IH]; intros cur q H; simpl in *; [contradiction |].
  destruct fr as [k [qq |] sc fo op pl st | g | qq a | b]; try contradiction.
  - destruct (terminal_stack fs); [contradiction |]. right. exact H.
  - destruct H as [H | H]; [left; exact H |]. destruct (IH cur q H) as [H' | H']; [left; exact H' | right; right; exact H'].
  - destruct (at_end m g); [left; exact H | contradiction].
Qed.

Lemma beyond_from p q : beyond p q -> from p q.
Proof. intros [H _]. assumption. Qed.

Lemma task_beyond_from m t q : task_claim beyond m t q -> task_claim from m t q.
Proof.
  unfold task_claim. destruct (terminal_stack (stack t)); [auto |].
  intros [H | H]; [left | right]; [destruct (prog_of t); auto; apply beyond_from, H |].
  apply (frames_mono beyond from m (stack t) (beyond (place_of t))); [apply beyond_from | apply beyond_from | assumption].
Qed.

Lemma waiter_beyond_from m w q : waiter_claim beyond m w q -> waiter_claim from m w q.
Proof.
  destruct w as [[n k] t]. unfold waiter_claim.
  set (c1 := match kind_of m n with Trial => beyond (place_of t) | Frame | Try _ => match main_of m n with Some _ => beyond (ends_of m n) | None => fun _ => False end | _ => fun _ => False end).
  set (c2 := match kind_of m n with Trial => from (place_of t) | Frame | Try _ => match main_of m n with Some _ => from (ends_of m n) | None => fun _ => False end | _ => fun _ => False end).
  assert (C : forall q, c1 q -> c2 q) by (intro q'; unfold c1, c2; destruct (kind_of m n); auto; try apply beyond_from; destruct (main_of m n); auto; apply beyond_from).
  intros [H | H]; [left; apply C, H | right; apply (frames_mono beyond from m (stack t) c1 c2); [apply beyond_from | apply C | apply H]].
Qed.

Lemma triples_beyond_from m x : In x (triples m) -> forall q, tbeyond x q -> tfrom x q.
Proof.
  unfold triples. intro H. apply in_app_iff in H as [H | H]; [| apply in_app_iff in H as [H | H]];
    apply in_map_iff in H as (y & <- & _); unfold tbeyond, tfrom; simpl; intro q;
    [apply task_beyond_from | apply waiter_beyond_from | apply task_beyond_from].
Qed.

(* The places the groups give a claim: same where kinds, answers and ends
   are. *)
Definition same_env (m m' : machine) :=
  (forall g, kind_of m' g = kind_of m g) /\ (forall g, main_of m' g = main_of m g) /\ (forall g, ends_of m' g = ends_of m g).

Lemma frames_env reg m m' fs : forall cur q, same_env m m' -> (frames_claim reg m' fs cur q <-> frames_claim reg m fs cur q).
Proof.
  induction fs as [| fr fs IH]; intros cur q E; simpl; [tauto |].
  destruct fr as [k [qq |] sc fo op pl st | g | qq a | b]; try tauto.
  - destruct (terminal_stack fs); [tauto |]. rewrite (IH _ q E). tauto.
  - rewrite (IH _ q E). tauto.
  - unfold at_end. rewrite (proj1 E). tauto.
Qed.

Lemma task_env reg m m' t q : same_env m m' -> (task_claim reg m' t q <-> task_claim reg m t q).
Proof. intro E. unfold task_claim. destruct (terminal_stack (stack t)); [tauto |]. rewrite (frames_env reg m m' (stack t) _ q E). tauto. Qed.

Lemma waiter_env reg m m' w q : same_env m m' -> (waiter_claim reg m' w q <-> waiter_claim reg m w q).
Proof.
  intros (K & Mn & En). destruct w as [[n k] t]. unfold waiter_claim. rewrite K, Mn, En.
  rewrite (frames_env reg m m' (stack t)) by (split; [| split]; assumption). tauto.
Qed.

(* A claim reads the kinds of the groups whose bodies its frames are,
   and a waiter's the kind, answer and end of its own group. *)
Lemma frames_env_on reg m m' fs : forall cur q,
  (forall g, In (MainOf g) fs -> kind_of m' g = kind_of m g) -> (frames_claim reg m' fs cur q <-> frames_claim reg m fs cur q).
Proof.
  induction fs as [| fr fs IH]; intros cur q E; simpl; [tauto |].
  assert (E' : forall g, In (MainOf g) fs -> kind_of m' g = kind_of m g) by (intros g H; apply E; right; exact H).
  destruct fr as [k [qq |] sc fo op pl st | g | qq a | b]; try tauto.
  - destruct (terminal_stack fs); [tauto |]. rewrite (IH _ q E'). tauto.
  - rewrite (IH _ q E'). tauto.
  - unfold at_end. rewrite (E g (or_introl eq_refl)). tauto.
Qed.

Lemma task_env_on reg m m' t q :
  (forall g, In (MainOf g) (stack t) -> kind_of m' g = kind_of m g) -> (task_claim reg m' t q <-> task_claim reg m t q).
Proof. intro E. unfold task_claim. destruct (terminal_stack (stack t)); [tauto |]. rewrite (frames_env_on reg m m' (stack t) _ q E). tauto. Qed.

Lemma waiter_env_on reg m m' w q :
  kind_of m' (fst (fst w)) = kind_of m (fst (fst w)) -> main_of m' (fst (fst w)) = main_of m (fst (fst w)) ->
  ends_of m' (fst (fst w)) = ends_of m (fst (fst w)) ->
  (forall g, In (MainOf g) (stack (snd w)) -> kind_of m' g = kind_of m g) -> (waiter_claim reg m' w q <-> waiter_claim reg m w q).
Proof.
  destruct w as [[n k] t]. simpl. intros K Mn En E. unfold waiter_claim. rewrite K, Mn, En.
  rewrite (frames_env_on reg m m' (stack t) _ q E). tauto.
Qed.

Lemma forall2_map_same {A B} (R : B -> B -> Prop) (f g : A -> B) l : (forall x, In x l -> R (f x) (g x)) -> Forall2 R (map f l) (map g l).
Proof. induction l as [| x l IH]; intro H; simpl; constructor; [apply H; left; reflexivity | apply IH; intros y Hy; apply H; right; assumption]. Qed.

Definition trip (m : machine) (t : task) : triple := (t, task_claim from m t, task_claim beyond m t).

(* A task replaced by tasks, in an unchanged frame of groups. *)
Lemma triples_replace m m1 i t ts :
  same_env m m1 -> tasks m1 = ts ++ without i (tasks m) -> awaiting m1 = awaiting m -> items m1 = items m ->
  nth_error (tasks m) i = Some t ->
  exists Q, Permutation (triples m) (trip m t :: Q) /\ Forall2 triple_equiv (map (trip m) ts ++ Q) (triples m1) /\
            (forall x, In x Q -> In x (triples m)).
Proof.
  intros E T Aw It Hi.
  exists (map (trip m) (without i (tasks m)) ++
          map (fun w => (snd w, waiter_claim from m w, waiter_claim beyond m w)) (awaiting m) ++
          map (fun e => (snd e, task_claim from m (snd e), task_claim beyond m (snd e))) (items m)).
  split; [| split].
  - unfold triples. rewrite app_comm_cons. apply Permutation_app_tail.
    change (trip m t :: map (trip m) (without i (tasks m))) with (map (trip m) (t :: without i (tasks m))).
    apply Permutation_map, without_perm, Hi.
  - unfold triples. rewrite T, Aw, It, map_app, <- app_assoc. unfold trip.
    repeat apply Forall2_app.
    all: apply forall2_map_same; intros x _; unfold triple_equiv; split; [reflexivity | split; intro q]; unfold tfrom, tbeyond; simpl.
    all: first [symmetry; apply (task_env _ m m1); assumption | symmetry; apply (waiter_env _ m m1); assumption].
  - intros x Hx. unfold triples. apply in_app_iff in Hx as [Hx | Hx]; [| apply in_or_app; right; assumption]. apply in_or_app. left.
    apply in_map_iff in Hx as (u & <- & Hu). apply (in_map (trip m)), (in_without _ i), Hu.
Qed.

(* A task replaced by tasks claiming inside its claim, in an unchanged
   frame of groups, its new holes made inside its claim and outside
   theirs: the first five clauses hold still. *)
Lemma fresh_replace m m1 i t ts :
  fresh_list (triples m) (groups m) (items m) -> same_env m m1 -> tasks m1 = ts ++ without i (tasks m) ->
  awaiting m1 = awaiting m -> items m1 = items m -> nth_error (tasks m) i = Some t ->
  (forall t', In t' ts -> (forall q, task_claim from m t' q -> task_claim from m t q) /\
                          (forall q, task_claim beyond m t' q -> task_claim beyond m t q) /\
                          (forall q, task_claim from m t' q -> hole_at t' q = hole_at t q)) ->
  apart (map (task_claim from m) ts) ->
  (forall h1, In h1 (groups m1) -> exists h, In h (groups m) /\ gid h = gid h1) ->
  (forall h1 c, In h1 (groups m1) -> In c (made h1) ->
     (exists h, In h (groups m) /\ In c (made h)) \/
     (exists q0, task_claim from m t q0 /\ (forall t', In t' ts -> ~ task_claim from m t' q0) /\ c = hole_at t q0)) ->
  fresh_list (triples m1) (groups m1) (items m1).
Proof.
  intros F E T Aw It Hi Hts Ats HG HM.
  destruct (triples_replace m m1 i t ts E T Aw It Hi) as (Q & P & F2 & QI).
  apply (fresh_list_equiv (map (trip m) ts ++ Q)); [assumption |].
  apply (fresh_refine t (task_claim from m t) (task_claim beyond m t) Q (map (trip m) ts) (groups m) (items m)).
  - apply (fresh_list_perm (triples m)); assumption.
  - intros x Hx. apply (triples_beyond_from m), QI, Hx.
  - intro q. apply task_beyond_from.
  - intros n Hn. apply in_map_iff in Hn as (t' & <- & Ht'). apply Hts, Ht'.
  - unfold tfrom. rewrite map_map. exact Ats.
  - intros h1 Hh1. left. apply HG, Hh1.
  - intros h1 c Hh1 Hc. destruct (HM h1 c Hh1 Hc) as [H | (q0 & C0 & N0 & Ec)]; [left; exact H | right].
    exists q0. split; [assumption | split; [| assumption]]. intros n Hn. apply in_map_iff in Hn as (t' & <- & Ht'). apply N0, Ht'.
  - intros e1 He1. left. exists e1. split; [rewrite <- It; assumption | reflexivity].
Qed.

(* ------------------------------------------------------------ the shape of a stack *)

(* Each question a task is in was asked from a place strictly under the
   place of the question around it. *)
Fixpoint tight (p : list nat) (fs : list frame) : Prop :=
  match fs with
  | Back _ (Some _) _ _ _ pl _ :: rest => under pl p /\ tight (advance pl) rest
  | Back _ None _ _ _ _ _ :: rest => tight p rest
  | _ => True
  end.

(* What a frame gives back as the open questions: a put gives back the
   task's own, and a question its asker's, whose outermost is the
   task's. *)
Fixpoint follows (o : list (nat * option nat)) (fs : list frame) : Prop :=
  match fs with
  | Back _ (Some _) _ _ op _ _ :: rest => (op <> [] -> outermost (map fst o) = outermost (map fst op)) /\ follows op rest
  | Back _ None _ _ op _ _ :: rest => op = o /\ follows o rest
  | _ => True
  end.

(* A task runs at the stage of its innermost question, and each frame
   keeps the stage it gives back. *)
Definition at_stage (o : list (nat * option nat)) (st : nat) : Prop :=
  match o with (k, _) :: _ => st = stage_of_key declare k | [] => True end.

(* With no question open a task is at its block's place; in its block's
   own question, of stage 0, one level under it. A trial adds a level, but
   is opened only at a later stage. *)
Definition level (o : list (nat * option nat)) (p : list nat) : Prop :=
  match o with
  | [] => length p = 1
  | [(k, _)] => stage_of_key declare k = 0 -> length p = 2
  | _ => True
  end.

Definition frame_level (fr : frame) : Prop :=
  match fr with
  | Back _ None _ _ op _ st => at_stage op st
  | Back _ (Some _) _ _ op pl st => at_stage op st /\ level op pl
  | _ => True
  end.

Definition task_level (t : task) : Prop :=
  at_stage (open_of t) (stage_of t) /\ level (open_of t) (place_of t) /\ Forall frame_level (stack t).

(* The shape of a task, live, waiting or an item's, in eight facts:
   1. its place is not empty, nor the place of any of its frames;
   2. with no question open, it is a block's task: on the block's frame,
      or answered on the frame of the block's own question;
   3. its place is strictly under the place of the question it is in,
      level by level, but where it is a round's waiter (answered, at the
      place of the question it answers);
   4. a put is never right on a check's or a block's frame;
   5. a question asked with no question open is right on a block's
      frame;
   6. what each frame gives back as open questions has the outermost the
      task has;
   7. its level ([task_level]);
   and the block's task that has asked nothing yet is [unopened]. *)
Definition task_fit (t : task) : Prop :=
  place_of t <> [] /\ backs_placed (stack t) /\
  (open_of t = [] -> (exists b, stack t = [BlockOf b]) \/ (exists r fr b, prog_of t = Ret r /\ stack t = [fr; BlockOf b])) /\
  (tight (place_of t) (stack t) \/
   (exists r k q sc fo op st rest, prog_of t = Ret r /\ stack t = Back k (Some q) sc fo op (place_of t) st :: rest /\
                                   tight (advance (place_of t)) rest)) /\
  (forall fs k sc fo op pl st rest, stack t = fs ++ Back k None sc fo op pl st :: rest -> terminal_stack rest = false) /\
  (forall fs k q sc fo pl st rest, stack t = fs ++ Back k (Some q) sc fo [] pl st :: rest -> exists b, rest = [BlockOf b]) /\
  follows (open_of t) (stack t) /\ task_level t.

Definition in_machine (m : machine) (t : task) := In t (tasks m) \/ In t (map snd (awaiting m)) \/ In t (map snd (items m)).

(* No block's try is open while the block's task has asked nothing. *)
Definition unopened (m : machine) :=
  forall t b h, In t (tasks m) -> stack t = [BlockOf b] -> open_of t = [] -> (forall r, prog_of t <> Ret r) ->
  In h (groups m) -> kind h <> Try (key_of b []).

(* What the induction carries beside [inv]: the place discipline and the
   shape of every task. *)
Definition fresh_core (m : machine) :=
  places_fresh m /\ tasks_shaped m /\ (forall t, in_machine m t -> task_fit t) /\ unopened m.

Lemma tight_nested p fs : tight p fs -> nested p fs.
Proof.
  revert p; induction fs as [| [k [q |] sc fo op pl st | g | q a | b] fs IH]; intros p H; simpl in *; auto.
  destruct H as [U H]. split; [right; assumption | apply IH, H].
Qed.

Lemma under_advance pl p : under pl p -> under pl (advance p).
Proof. intros ([| a x] & Nx & ->); [contradiction |]. exists (S a :: x). split; [discriminate | reflexivity]. Qed.

Lemma tight_advance p fs : tight p fs -> tight (advance p) fs.
Proof.
  revert p; induction fs as [| [k [q |] sc fo op pl st | g | q a | b] fs IH]; intros p H; simpl in *; auto.
  destruct H as [U H]. split; [apply under_advance, U | exact H].
Qed.

Lemma under_tl_under pl p q : under pl p -> under (tl p) q -> under pl q.
Proof.
  intros (x & Nx & ->) (y & Ny & E). destruct x as [| a x]; [contradiction |]. simpl in E.
  destruct x as [| b x]; [exists y; auto |].
  exists (y ++ b :: x). split; [destruct y; discriminate | rewrite E, <- app_assoc; reflexivity].
Qed.

Lemma under_tl_advance pl q : pl <> [] -> under pl q -> under (tl (advance pl)) q.
Proof.
  destruct pl as [| h r]; [contradiction |]. intros _ (z & Nz & ->). exists (z ++ [h]).
  split; [destruct z; discriminate | rewrite <- app_assoc; reflexivity].
Qed.

Lemma from_under_tl p q : p <> [] -> from (advance p) q -> under (tl p) q.
Proof.
  destruct p as [| h r]; [contradiction |]. intros _ (x & h' & _ & ->). exists (x ++ [h']).
  split; [destruct x; discriminate | rewrite <- app_assoc; reflexivity].
Qed.

(* The frames of a task claim nothing on its place's level or under it,
   beyond what its place gives them. *)
Lemma frames_under m fs : forall p cur q,
  tight p fs -> backs_placed fs -> under (tl p) q -> ~ cur q -> ~ frames_claim from m fs cur q.
Proof.
  induction fs as [| fr fs IH]; intros p cur q Ti Bp U Nc H; simpl in H; [assumption |].
  assert (Bp' : backs_placed fs) by (intros k' q' sc' fo' op' pl' st' Hin; apply (Bp k' q' sc' fo' op' pl' st'); right; exact Hin).
  destruct fr as [k [qq |] sc fo op pl st | g | qq a | b]; simpl in Ti.
  - destruct (terminal_stack fs); [assumption |]. destruct Ti as [Up Ti].
    assert (Npl : pl <> []) by (apply (Bp k (Some qq) sc fo op pl st); left; reflexivity).
    pose proof (under_tl_under pl p q Up U) as Uq.
    destruct H as [H | H]; [apply (under_advance_apart pl q Npl Uq H) |].
    apply (IH (advance pl) (from (advance pl)) q Ti Bp' (under_tl_advance pl q Npl Uq)); [| exact H].
    intro H'. apply (under_advance_apart pl q Npl Uq H').
  - destruct H as [H | H]; [contradiction |]. apply (IH p cur q Ti Bp' U Nc H).
  - destruct (at_end m g); contradiction.
  - contradiction.
  - contradiction.
Qed.

Lemma from_advance_beyond p : p <> [] -> beyond p (advance p).
Proof.
  destruct p as [| h r]; [contradiction |]. intros _. split; [exists [], (S h); split; [simpl; lia | reflexivity] |].
  intro E. injection E. lia.
Qed.

Lemma under_tl_advance_self p : p <> [] -> under (tl p) (advance p).
Proof. destruct p as [| h r]; [contradiction |]. intros _. exists [S h]. split; [discriminate | reflexivity]. Qed.

Lemma from_advance_self p : from (advance p) p -> False.
Proof.
  destruct p as [| h r]; simpl; intros (x & h' & L & E).
  - destruct x; discriminate.
  - change (h :: r) with ([] ++ h :: r) in E. apply app_same_suffix in E as [_ E]. lia.
Qed.

Lemma under_self p : under p p -> False.
Proof. intros (x & Nx & E). destruct x; [contradiction |]. apply (f_equal (@length _)) in E. rewrite length_app in E. simpl in E. lia. Qed.

Lemma beyond_advance p q : p <> [] -> beyond (advance p) q -> beyond p q.
Proof. intros N [F _]. split; [apply from_advance; assumption |]. intros ->. apply (from_advance_self p F). Qed.

Lemma under_beyond p q : p <> [] -> under p q -> beyond p q.
Proof. intros N U. split; [apply under_from; assumption |]. intros ->. apply (under_self p U). Qed.

(* A place under [0 :: p] or at it is under [p]. *)
Lemma from_first_under p q : from (0 :: p) q -> under p q.
Proof. intros (x & h' & _ & ->). exists (x ++ [h']). split; [destruct x; discriminate | rewrite <- app_assoc; reflexivity]. Qed.

Lemma under_from_first p q : p <> [] -> from (0 :: p) q -> from p q.
Proof. intros N F. apply under_from; [assumption | apply from_first_under, F]. Qed.

Lemma under_beyond_first p q : p <> [] -> beyond (0 :: p) q -> beyond p q.
Proof. intros N [F _]. apply under_beyond; [assumption | apply from_first_under, F]. Qed.

Lemma terminal_stack_cases fs : terminal_stack fs = true -> exists fr, fs = [fr] /\ terminal fr = true.
Proof. destruct fs as [| fr [| ? ?]]; simpl; try discriminate. intro H. exists fr. auto. Qed.

(* A task on a check's or a block's frame asks its question or has
   answered. *)
Lemma terminal_prog t :
  terminal_shape t -> terminal_stack (stack t) = true ->
  (exists q us, prog_of t = Ask (Ruled q us) (fun r => Ret r)) \/ (exists r, prog_of t = Ret r).
Proof.
  intros (S1 & S2 & _) Ts. destruct (terminal_stack_cases _ Ts) as ([k qq sc fo op pl st | g | q a | b] & E & Tf); try discriminate.
  - destruct (S1 q a E) as [(us & P) | P]; [left; exists q, us | right]; assumption.
  - destruct (S2 b E) as [P | P]; [left; exists b, [] | right]; assumption.
Qed.

Lemma hole_keys_live t : terminal_stack (stack t) = false -> hole_keys t = map fst (open_of t).
Proof. unfold hole_keys. destruct (open_of t), (stack t) as [| [] [|]]; reflexivity || discriminate. Qed.

Lemma app_cons_single {A} (fs rest : list A) x y : fs ++ x :: rest = [y] -> fs = [] /\ x = y /\ rest = [].
Proof.
  destruct fs as [| a fs]; simpl; intro E; injection E as E1 E2; [auto |]. destruct fs; discriminate.
Qed.

Lemma app_two_single {A} (fs : list A) x y z : fs ++ [x; y] <> [z].
Proof. intro E. apply (f_equal (@length _)) in E. rewrite length_app in E. simpl in E. lia. Qed.

(* ------------------------------------------------------------ a task's claim, step by step *)

(* A task gone on in place or to the next place, with the same frames. *)
Lemma claim_moved reg m t t' q :
  stack t' = stack t -> (forall r, prog_of t <> Ret r) ->
  (terminal_stack (stack t) = true -> exists r, prog_of t' = Ret r) ->
  (forall q, reg (place_of t') q -> reg (place_of t) q) ->
  task_claim reg m t' q -> task_claim reg m t q.
Proof.
  intros S NR TR Rg. unfold task_claim. rewrite S. destruct (terminal_stack (stack t)) eqn:Ts.
  - destruct (TR eq_refl) as [r Hr]. rewrite Hr. contradiction.
  - intros [H | H].
    + left. assert (Hr : reg (place_of t) q) by (apply Rg; destruct (prog_of t'); first [contradiction | exact H]).
      destruct (prog_of t) eqn:P; [exfalso; exact (NR _ eq_refl) | exact Hr ..].
    + right. apply (frames_mono reg reg m (stack t) (reg (place_of t')) (reg (place_of t))); auto.
Qed.

Lemma stage_key q v : stage_of_key declare (key_of q v) = stage (declare q).
Proof. unfold stage_of_key, key_of. rewrite Cantor.cancel_of_to. reflexivity. Qed.

Lemma level_length o p p' : length p' = length p -> level o p -> level o p'.
Proof. intro E. unfold level. destruct o as [| [k x] [| y o]]; try rewrite E; auto. Qed.

Lemma length_advance p : p <> [] -> length (advance p) = length p.
Proof. destruct p; [contradiction | reflexivity]. Qed.

Lemma level_moved t t' :
  task_level t -> open_of t' = open_of t -> stage_of t' = stage_of t -> stack t' = stack t ->
  length (place_of t') = length (place_of t) -> task_level t'.
Proof.
  intros (L1 & L2 & L3) O St S E. split; [| split]; [rewrite O, St; exact L1 | rewrite O; apply (level_length _ _ _ E L2) | rewrite S; exact L3].
Qed.

Lemma fit_moved t t' :
  task_fit t -> (forall r, prog_of t <> Ret r) -> stack t' = stack t -> open_of t' = open_of t -> stage_of t' = stage_of t ->
  (place_of t' = place_of t \/ place_of t' = advance (place_of t)) -> task_fit t'.
Proof.
  intros (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8) NR S O St Pl.
  assert (Lv : task_level t') by (apply (level_moved t t'); try assumption; destruct Pl as [-> | ->]; [reflexivity | apply length_advance, F1]).
  unfold task_fit. rewrite S, O.
  assert (Ti : tight (place_of t) (stack t)) by (destruct F4 as [F4 | (r & _ & _ & _ & _ & _ & _ & _ & P & _)]; [exact F4 | exfalso; eapply NR; eassumption]).
  split; [destruct Pl as [-> | ->]; [assumption | destruct (place_of t); discriminate] |].
  split; [assumption |]. split.
  { intro E. destruct (F3 E) as [H | (r & _ & _ & P & _)]; [left; assumption | exfalso; eapply NR; eassumption]. }
  split; [left; destruct Pl as [-> | ->]; [assumption | apply tight_advance, Ti] |].
  split; [assumption |]. split; [assumption |]. split; assumption.
Qed.

Lemma shape_moved t t' :
  terminal_shape t -> stack t' = stack t -> (terminal_stack (stack t) = true -> exists r, prog_of t' = Ret r) -> terminal_shape t'.
Proof.
  intros (_ & _ & S3) S TR. unfold terminal_shape. rewrite S. split; [| split].
  - intros q a E. right. apply TR. rewrite E. reflexivity.
  - intros b E. right. apply TR. rewrite E. reflexivity.
  - exact S3.
Qed.

Lemma hole_same t t' q : open_of t' = open_of t -> stack t' = stack t -> hole_at t' q = hole_at t q.
Proof. intros O S. unfold hole_at, hole_keys. rewrite O, S. reflexivity. Qed.

(* A task's place is its own, where it has not answered. *)
Lemma claim_place reg m t :
  terminal_stack (stack t) = false -> (forall r, prog_of t <> Ret r) -> reg (place_of t) (place_of t) -> task_claim reg m t (place_of t).
Proof.
  intros Ts NR R. unfold task_claim. rewrite Ts. left. destruct (prog_of t) eqn:P; [exfalso; exact (NR _ eq_refl) | exact R ..].
Qed.

(* The next place on and the task's frames claim nothing at or before its
   place. *)
Lemma claim_after m t t' q :
  stack t' = stack t -> place_of t' = advance (place_of t) -> (terminal_stack (stack t) = true -> exists r, prog_of t' = Ret r) ->
  nested (place_of t) (stack t) -> backs_placed (stack t) -> before_at (place_of t) q -> ~ task_claim from m t' q.
Proof.
  intros S Pl TR Ns Bp B. unfold task_claim. rewrite S, Pl. destruct (terminal_stack (stack t)) eqn:Ts.
  - destruct (TR eq_refl) as [r ->]. auto.
  - intros [H | H].
    + destruct (prog_of t'); try contradiction; apply (before_at_not_from_advance _ _ B H).
    + apply (frames_avoid m (stack t) (place_of t) (from (advance (place_of t))) q Ns Bp B); [apply before_at_not_from_advance, B | exact H].
Qed.

Lemma fit_nested t : task_fit t -> nested (place_of t) (stack t).
Proof.
  intros (_ & _ & _ & [F | (r & k & q & sc & fo & op & st & rest & _ & S & F)] & _); [apply tight_nested, F |].
  rewrite S. simpl. split; [left; reflexivity | apply tight_nested, F].
Qed.

(* ------------------------------------------------------------ a task's step keeps the discipline *)

Lemma try_opener_same m m1 t :
  (forall g, frame_of m1 g = frame_of m g) -> (forall g, kind_of m1 g = kind_of m g) ->
  (task_claim from m1 t (place_of t) -> task_claim from m t (place_of t)) -> try_opener m1 t -> try_opener m t.
Proof.
  intros Fo K Cl (A & B & C & D & E). split; [assumption | split; [| split; [| split]]]; try assumption; [| apply Cl, E].
  rewrite Fo in B. unfold is_block in *. rewrite K in B. assumption.
Qed.

Lemma try_opener_env m m1 t :
  same_env m m1 -> (forall g, frame_of m1 g = frame_of m g) -> try_opener m1 t -> try_opener m t.
Proof. intros E Fo. apply try_opener_same; [exact Fo | apply E | apply (task_env from m m1 t), E]. Qed.

(* A task gone on at its place, from one that claimed what it claims. *)
Lemma try_same_place m m1 t t' :
  (forall g, frame_of m1 g = frame_of m g) -> (forall g, kind_of m1 g = kind_of m g) ->
  length (open_of t') = length (open_of t) -> group_of t' = group_of t -> place_of t' = place_of t ->
  terminal_stack (stack t) = false -> (forall q, task_claim from m1 t' q -> task_claim from m t q) ->
  try_opener m1 t' -> try_opener m t.
Proof.
  intros Fo K O G P Ts Cl (O1 & O2 & O3 & _ & O5). split; [lia |]. split; [rewrite <- G, <- Fo; unfold is_block in *; rewrite <- K; exact O2 |].
  split; [rewrite <- P; exact O3 |]. split; [exact Ts |]. rewrite <- P. apply Cl, O5.
Qed.

Definition wtrip (m : machine) (w : waiter) : triple := (snd w, waiter_claim from m w, waiter_claim beyond m w).

Lemma triples_eq m : triples m = map (trip m) (tasks m) ++ map (wtrip m) (awaiting m) ++ map (fun e => trip m (snd e)) (items m).
Proof. reflexivity. Qed.

(* A task replaced by tasks and items claiming inside its claim, apart,
   with the groups as they were but for holes made inside its claim and
   outside theirs. *)
Lemma fresh_step m m1 i t ts its :
  fresh_core m -> nth_error (tasks m) i = Some t ->
  same_env m m1 -> tasks m1 = ts ++ without i (tasks m) -> awaiting m1 = awaiting m -> items m1 = its ++ items m ->
  (forall h1, In h1 (groups m1) -> exists h, In h (groups m) /\ gid h = gid h1 /\ kind h = kind h1) ->
  (forall g, frame_of m1 g = frame_of m g) ->
  (forall h1 c, In h1 (groups m1) -> In c (made h1) ->
     (exists h, In h (groups m) /\ In c (made h)) \/
     (exists q0, task_claim from m t q0 /\ (forall t', In t' (ts ++ map snd its) -> ~ task_claim from m t' q0) /\ c = hole_at t q0)) ->
  (forall t', In t' (ts ++ map snd its) ->
     (forall q, task_claim from m t' q -> task_claim from m t q) /\
     (forall q, task_claim beyond m t' q -> task_claim beyond m t q) /\
     (forall q, task_claim from m t' q -> hole_at t' q = hole_at t q) /\
     terminal_shape t' /\ task_fit t') ->
  apart (map (task_claim from m) (ts ++ map snd its)) ->
  (forall e, In e its -> task_claim from m t (place_of (snd e)) /\
                         forall t', In t' (ts ++ map snd its) -> ~ task_claim from m t' (place_of (snd e))) ->
  (forall t', In t' ts -> try_opener m1 t' ->
     (try_opener m t /\ block_of t' = block_of t) \/
     (exists b, stack t = [BlockOf b] /\ open_of t = [] /\ (forall r, prog_of t <> Ret r) /\ block_of t' = key_of b [])) ->
  (forall t' b, In t' ts -> stack t' = [BlockOf b] -> open_of t' = [] -> (forall r, prog_of t' <> Ret r) ->
     stack t = [BlockOf b] /\ open_of t = [] /\ forall r, prog_of t <> Ret r) ->
  fresh_core m1.
Proof.
  intros (PF & TS & Fit & Un) Hi E T Aw It Gk Fo HM HN AN HI Op Bl.
  pose proof (nth_error_In _ _ Hi) as Ht.
  pose proof (proj1 (places_fresh_list m) PF) as (FL & TF).
  set (N := map (trip m) (ts ++ map snd its)).
  set (Q := map (trip m) (without i (tasks m)) ++ map (wtrip m) (awaiting m) ++ map (fun e => trip m (snd e)) (items m)).
  assert (P0 : Permutation (triples m) (trip m t :: Q)).
  { rewrite triples_eq. unfold Q. rewrite app_comm_cons. apply Permutation_app_tail.
    change (trip m t :: map (trip m) (without i (tasks m))) with (map (trip m) (t :: without i (tasks m))).
    apply Permutation_map, without_perm, Hi. }
  assert (QI : forall x, In x Q -> In x (triples m)).
  { intros x Hx. apply (Permutation_in x (Permutation_sym P0)). right. exact Hx. }
  assert (K : forall g, kind_of m1 g = kind_of m g) by apply E.
  assert (FN : fresh_list (N ++ Q) (groups m1) (items m1)).
  { apply (fresh_refine t (task_claim from m t) (task_claim beyond m t) Q N (groups m) (items m)).
    - apply (fresh_list_perm (triples m)); assumption.
    - intros x Hx. apply (triples_beyond_from m), QI, Hx.
    - intro q. apply task_beyond_from.
    - intros n Hn. unfold N in Hn. apply in_map_iff in Hn as (t' & <- & Ht'). destruct (HN t' Ht') as (H1 & H2 & H3 & _).
      split; [| split]; assumption.
    - unfold N. rewrite map_map. exact AN.
    - intros h1 Hh1. left. destruct (Gk h1 Hh1) as (h & Hh & Eg & _). exists h. auto.
    - intros h1 c Hh1 Hc. destruct (HM h1 c Hh1 Hc) as [H | (q0 & C0 & N0 & Ec)]; [left; exact H | right].
      exists q0. split; [assumption | split; [| assumption]]. intros n Hn. unfold N in Hn.
      apply in_map_iff in Hn as (t' & <- & Ht'). apply N0, Ht'.
    - intros e1 He1. rewrite It in He1. apply in_app_iff in He1 as [He1 | He1].
      + right. destruct (HI e1 He1) as [H1 H2]. split; [assumption |]. intros n Hn. unfold N in Hn.
        apply in_map_iff in Hn as (t' & <- & Ht'). apply H2, Ht'.
      + left. exists e1. auto. }
  assert (FL1 : fresh_list (triples m1) (groups m1) (items m1)).
  { set (L' := map (trip m) (ts ++ without i (tasks m)) ++ map (wtrip m) (awaiting m) ++ map (fun e => trip m (snd e)) (its ++ items m)).
    apply (fresh_list_equiv L').
    - rewrite triples_eq, T, Aw, It. unfold L'. repeat apply Forall2_app.
      all: apply forall2_map_same; intros x _; unfold triple_equiv; split; [reflexivity | split; intro q]; unfold tfrom, tbeyond, trip, wtrip; simpl.
      all: first [symmetry; apply (task_env _ m m1); assumption | symmetry; apply (waiter_env _ m m1); assumption].
    - apply (fresh_list_perm (N ++ Q)); [| exact FN]. unfold N, Q, L'. rewrite !map_app, map_map, <- !app_assoc.
      apply Permutation_app_head. rewrite !(app_assoc (map (trip m) (without i (tasks m))) (map (wtrip m) (awaiting m))).
      apply Permutation_app_swap_app. }
  split; [apply places_fresh_list; split; [exact FL1 |] |].
  { intros t' h1 Ht' Ot' Hh1. destruct (Gk h1 Hh1) as (h & Hh & _ & Ek). rewrite <- Ek.
    rewrite T in Ht'. apply in_app_iff in Ht' as [Ht' | Ht'].
    - destruct (Op t' Ht' Ot') as [[Ot Eb] | (b & S & O & NR & Eb)].
      + rewrite Eb. apply TF; assumption.
      + rewrite Eb. apply (Un t b h Ht S O NR Hh).
    - apply TF; [apply (in_without _ i), Ht' | apply (try_opener_env m m1); assumption | assumption]. }
  assert (Old : forall t', in_machine m1 t' -> (In t' (ts ++ map snd its)) \/ in_machine m t').
  { intros t' [H | [H | H]].
    - rewrite T in H. apply in_app_iff in H as [H | H]; [left; apply in_or_app; left; exact H | right; left; apply (in_without _ i), H].
    - rewrite Aw in H. right; right; left; exact H.
    - rewrite It, map_app in H. apply in_app_iff in H as [H | H]; [left; apply in_or_app; right; exact H | right; right; right; exact H]. }
  split; [| split].
  - intros t' H. destruct (Old t' H) as [Hn | Ho].
    + destruct (HN t' Hn) as (_ & _ & _ & S & F). split; [exact S | apply fit_nested, F].
    + apply TS, Ho.
  - intros t' H. destruct (Old t' H) as [Hn | Ho]; [apply (HN t' Hn) | apply Fit, Ho].
  - intros t' b h1 Ht' S O NR Hh1. destruct (Gk h1 Hh1) as (h & Hh & _ & Ek). rewrite <- Ek.
    rewrite T in Ht'. apply in_app_iff in Ht' as [Ht' | Ht'].
    + destruct (Bl t' b Ht' S O NR) as (S0 & O0 & NR0). apply (Un t b h Ht S0 O0 NR0 Hh).
    + apply (Un t' b h (in_without _ i _ Ht') S O NR Hh).
Qed.

Lemma triple_equiv_refl x : triple_equiv x x.
Proof. split; [reflexivity | split; intro; reflexivity]. Qed.

(* A task replaced by tasks and waiters claiming inside its claim, apart,
   with new groups named where it claimed beyond and they do not: every
   other claimant claims as it did, and the discipline holds still. *)
Lemma fresh_open m m1 i t ts ws :
  fresh_core m -> nth_error (tasks m) i = Some t ->
  tasks m1 = ts ++ without i (tasks m) -> awaiting m1 = ws ++ awaiting m -> items m1 = items m ->
  (forall u q, in_machine m u ->
     (task_claim from m1 u q <-> task_claim from m u q) /\ (task_claim beyond m1 u q <-> task_claim beyond m u q)) ->
  (forall w q, In w (awaiting m) ->
     (waiter_claim from m1 w q <-> waiter_claim from m w q) /\ (waiter_claim beyond m1 w q <-> waiter_claim beyond m w q)) ->
  (forall x, In x (map (trip m1) ts ++ map (wtrip m1) ws) ->
     (forall q, tfrom x q -> task_claim from m t q) /\ (forall q, tbeyond x q -> task_claim beyond m t q) /\
     (forall q, tfrom x q -> hole_at (ttask x) q = hole_at t q)) ->
  apart (map tfrom (map (trip m1) ts ++ map (wtrip m1) ws)) ->
  (forall h1, In h1 (groups m1) -> (exists h, In h (groups m) /\ gid h = gid h1) \/
     (task_claim beyond m t (gid h1) /\ forall x, In x (map (trip m1) ts ++ map (wtrip m1) ws) -> ~ tbeyond x (gid h1))) ->
  (forall h1 c, In h1 (groups m1) -> In c (made h1) -> exists h, In h (groups m) /\ In c (made h)) ->
  (forall u, In u (ts ++ map snd ws) -> terminal_shape u /\ task_fit u) ->
  try_fresh m1 -> unopened m1 ->
  fresh_core m1.
Proof.
  intros (PF & TS & Fit & Un) Hi T Aw It Et Ew HN AN HG HM HF TF1 Un1.
  pose proof (proj1 (places_fresh_list m) PF) as (FL & _).
  set (N := map (trip m1) ts ++ map (wtrip m1) ws) in *.
  set (Q := map (trip m) (without i (tasks m)) ++ map (wtrip m) (awaiting m) ++ map (fun e => trip m (snd e)) (items m)).
  assert (P0 : Permutation (triples m) (trip m t :: Q)).
  { rewrite triples_eq. unfold Q. rewrite app_comm_cons. apply Permutation_app_tail.
    change (trip m t :: map (trip m) (without i (tasks m))) with (map (trip m) (t :: without i (tasks m))).
    apply Permutation_map, without_perm, Hi. }
  assert (QI : forall x, In x Q -> In x (triples m)) by (intros x Hx; apply (Permutation_in x (Permutation_sym P0)); right; exact Hx).
  assert (FN : fresh_list (N ++ Q) (groups m1) (items m1)).
  { apply (fresh_refine t (task_claim from m t) (task_claim beyond m t) Q N (groups m) (items m)).
    - apply (fresh_list_perm (triples m)); assumption.
    - intros x Hx. apply (triples_beyond_from m), QI, Hx.
    - intro q. apply task_beyond_from.
    - exact HN.
    - exact AN.
    - exact HG.
    - intros h1 c Hh1 Hc. left. apply (HM h1 c Hh1 Hc).
    - intros e1 He1. left. exists e1. split; [rewrite <- It; exact He1 | reflexivity]. }
  assert (FL1 : fresh_list (triples m1) (groups m1) (items m1)).
  { set (L' := map (trip m1) ts ++ map (trip m) (without i (tasks m)) ++ map (wtrip m1) ws ++ map (wtrip m) (awaiting m) ++
               map (fun e => trip m (snd e)) (items m)).
    apply (fresh_list_equiv L').
    - rewrite triples_eq, T, Aw, It, !map_app, <- !app_assoc. unfold L'. repeat apply Forall2_app.
      + apply forall2_map_same. intros x _. apply triple_equiv_refl.
      + apply forall2_map_same. intros x Hx. assert (Hm : in_machine m x) by (left; apply (in_without _ i), Hx).
        split; [reflexivity | split; intro q; symmetry; [exact (proj1 (Et x q Hm)) | exact (proj2 (Et x q Hm))]].
      + apply forall2_map_same. intros x _. apply triple_equiv_refl.
      + apply forall2_map_same. intros x Hx.
        split; [reflexivity | split; intro q; symmetry; [exact (proj1 (Ew x q Hx)) | exact (proj2 (Ew x q Hx))]].
      + apply forall2_map_same. intros e He. assert (Hm : in_machine m (snd e)) by (right; right; apply in_map, He).
        split; [reflexivity | split; intro q; symmetry; [exact (proj1 (Et _ q Hm)) | exact (proj2 (Et _ q Hm))]].
    - apply (fresh_list_perm (N ++ Q)); [| exact FN]. unfold N, Q, L'. rewrite <- !app_assoc.
      apply Permutation_app_head. apply Permutation_app_swap_app. }
  split; [apply places_fresh_list; split; [exact FL1 | exact TF1] |].
  assert (Old : forall u, in_machine m1 u -> In u (ts ++ map snd ws) \/ in_machine m u).
  { intros u [H | [H | H]].
    - rewrite T in H. apply in_app_iff in H as [H | H]; [left; apply in_or_app; left; exact H | right; left; apply (in_without _ i), H].
    - rewrite Aw, map_app in H. apply in_app_iff in H as [H | H]; [left; apply in_or_app; right; exact H | right; right; left; exact H].
    - rewrite It in H. right; right; right; exact H. }
  split; [| split; [| exact Un1]].
  - intros u H. destruct (Old u H) as [Hn | Ho]; [destruct (HF u Hn) as [S F]; split; [exact S | apply fit_nested, F] | apply TS, Ho].
  - intros u H. destruct (Old u H) as [Hn | Ho]; [apply (HF u Hn) | apply Fit, Ho].
Qed.

Lemma nodup_map_filter_index {A B} (f : A -> B) (p : A -> bool) l :
  (forall i j a b, i <> j -> nth_error l i = Some a -> nth_error l j = Some b -> p a = true -> p b = true -> f a = f b -> False) ->
  NoDup (map f (filter p l)).
Proof.
  induction l as [| x l IH]; intro H; simpl; [constructor |].
  assert (IH' : NoDup (map f (filter p l))) by (apply IH; intros i j a b N Ha Hb; apply (H (S i) (S j) a b); [lia | assumption | assumption]).
  destruct (p x) eqn:Px; [| exact IH']. simpl. constructor; [| exact IH'].
  intro Hin. apply in_map_iff in Hin as (y & Ey & Hy). apply filter_In in Hy as [Hy Py].
  destruct (In_nth_error _ _ Hy) as [j Hj]. apply (H 0 (S j) x y); auto.
Qed.

Lemma opener_live t : opener t = true -> forall r, prog_of t <> Ret r.
Proof. unfold opener. intros H r E. rewrite E in H. discriminate. Qed.

(* Two openers at one place would claim it both. *)
Lemma openers_fresh m : fresh_core m -> openers_apart m.
Proof.
  intros (PF & TS & Fit & _). destruct PF as (A & _). unfold openers_apart. apply nodup_map_filter_index.
  intros i j a b N Ha Hb Oa Ob E. injection E as Eg Ep.
  assert (Cl : forall k x, nth_error (tasks m) k = Some x -> nth_error (claimants from m) k = Some (x, task_claim from m x)).
  { intros k x Hk. unfold claimants. rewrite nth_error_app1 by (rewrite length_map; apply nth_error_Some; rewrite Hk; discriminate).
    rewrite nth_error_map, Hk. reflexivity. }
  assert (Own : forall k x, nth_error (tasks m) k = Some x -> opener x = true -> task_claim from m x (place_of x)).
  { intros k x Hk Ox. pose proof (nth_error_In _ _ Hk) as Hx.
    destruct (TS x (or_introl Hx)) as (Sh & _). destruct (Fit x (or_introl Hx)) as (F1 & _).
    apply claim_place; [| apply opener_live, Ox | apply from_refl, F1].
    destruct (terminal_stack (stack x)) eqn:Ts; [| reflexivity].
    destruct (terminal_prog x Sh Ts) as [(q & us & P) | (r & P)]; unfold opener in Ox; rewrite P in Ox; discriminate. }
  apply (A i j _ _ (place_of a) (Cl i a Ha) (Cl j b Hb) N); simpl; [apply (Own i a Ha Oa) | rewrite Ep; apply (Own j b Hb Ob)].
Qed.

(* ------------------------------------------------------------ one opener of a block's try *)

Lemma without_nth {A} (l : list A) : forall i u, In u (without i l) -> exists j, j <> i /\ nth_error l j = Some u.
Proof.
  unfold without. induction l as [| x l IH]; intros [| i] u H; simpl in H; try contradiction.
  - apply In_nth_error in H as [j Hj]. exists (S j). split; [lia | exact Hj].
  - destruct H as [<- | H]; [exists 0; split; [lia | reflexivity] |]. destruct (IH i u H) as (j & Nj & Hj). exists (S j). split; [lia | exact Hj].
Qed.

Lemma claimant_task m reg j u : nth_error (tasks m) j = Some u -> nth_error (claimants reg m) j = Some (u, task_claim reg m u).
Proof.
  intro H. unfold claimants. rewrite nth_error_app1 by (rewrite length_map; apply nth_error_Some; rewrite H; discriminate).
  rewrite nth_error_map, H. reflexivity.
Qed.

Lemma outer_one t : length (open_of t) = 1 -> outermost (map fst (open_of t)) = Some (block_of t).
Proof. unfold block_of. destruct (open_of t) as [| [k o] [| ? ?]]; simpl; intro L; try discriminate. reflexivity. Qed.

(* A task of its block's own question, of stage 0, at the first place of
   its level is at the block's first place under it. *)
Lemma opener_place t :
  task_fit t -> length (open_of t) = 1 -> here (place_of t) = 0 -> stage_of_key declare (block_of t) = 0 ->
  exists a, place_of t = [0; a].
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & _ & L2 & _) L H S. unfold block_of in S.
  destruct (open_of t) as [| [k o] [| ? ?]] eqn:O; simpl in L; try discriminate. simpl in L2, S.
  specialize (L2 S). destruct (place_of t) as [| x [| a [| ? ?]]]; simpl in L2, H; try discriminate. subst. exists a. reflexivity.
Qed.

Lemma opener_stage t : task_fit t -> length (open_of t) = 1 -> stage_of t = 0 -> stage_of_key declare (block_of t) = 0.
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & L1 & _) L S. unfold block_of.
  destruct (open_of t) as [| [k o] [| ? ?]] eqn:O; simpl in L; try discriminate. simpl in L1 |- *. rewrite <- L1. exact S.
Qed.

(* Two tasks of a block that may open its try, the one of stage 0, are
   at its first place, which the discipline gives to one: no two are. *)
Lemma two_try_openers m i j t u :
  fresh_core m -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u -> i <> j ->
  try_opener m t -> try_opener m u -> stage_of t = 0 -> block_of u = block_of t -> False.
Proof.
  intros (PF & _ & Fit & _) Hi Hj Nij (T1 & _ & T3 & T4 & T5) (U1 & _ & U3 & U4 & U5) St Eb.
  pose proof (Fit t (or_introl (nth_error_In _ _ Hi))) as Ft. pose proof (Fit u (or_introl (nth_error_In _ _ Hj))) as Fu.
  pose proof (opener_stage t Ft T1 St) as Sk.
  destruct (opener_place t Ft T1 T3 Sk) as (a & Pa). destruct (opener_place u Fu U1 U3 ltac:(rewrite Eb; exact Sk)) as (b & Pb).
  destruct PF as (A & _ & _ & D & _).
  destruct (Nat.eq_dec a b) as [<- | Nab].
  - apply (A i j _ _ [0; a] (claimant_task m from i t Hi) (claimant_task m from j u Hj) Nij); simpl;
      [rewrite <- Pa; exact T5 | rewrite <- Pb; exact U5].
  - apply (D (t, task_claim from m t) (u, task_claim from m u) [0; a] [0; b]).
    + apply nth_error_In with i, claimant_task, Hi.
    + apply nth_error_In with j, claimant_task, Hj.
    + simpl. rewrite <- Pa. exact T5.
    + simpl. rewrite <- Pb. exact U5.
    + intro E. injection E. auto.
    + simpl. unfold hole_at, cell_name. rewrite (hole_keys_live t T4), (hole_keys_live u U4), (outer_one t T1), (outer_one u U1), Eb.
      reflexivity.
Qed.

(* A block's task that has asked nothing is at the block's place, and a
   task that may open its try at the first place under it: they claim a
   place in common, or two places naming one hole. *)
Lemma unopened_try_apart m i j t u b :
  fresh_core m -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u -> i <> j ->
  try_opener m t -> stage_of t = 0 -> stack u = [BlockOf b] -> open_of u = [] -> (forall r, prog_of u <> Ret r) ->
  block_of t = key_of b [] -> False.
Proof.
  intros (PF & _ & Fit & _) Hi Hj Nij (T1 & _ & T3 & T4 & T5) St S O NR Eb.
  pose proof (Fit t (or_introl (nth_error_In _ _ Hi))) as Ft. pose proof (Fit u (or_introl (nth_error_In _ _ Hj))) as Fu.
  destruct (opener_place t Ft T1 T3 (opener_stage t Ft T1 St)) as (a & Pa). clear St.
  assert (Pc : exists c, place_of u = [c]).
  { destruct Fu as (_ & _ & _ & _ & _ & _ & _ & _ & L2 & _). rewrite O in L2. simpl in L2.
    destruct (place_of u) as [| c [| ? ?]]; simpl in L2; try discriminate. exists c. reflexivity. }
  destruct Pc as (c & Pc).
  assert (Cu : forall q, under (place_of u) q -> task_claim from m u q).
  { intros q U. unfold task_claim. rewrite S. simpl. destruct (prog_of u) eqn:P; [exfalso; exact (NR _ eq_refl) | exact U ..]. }
  destruct PF as (A & _ & _ & D & _).
  destruct (Nat.eq_dec c a) as [-> | Nca].
  - apply (A i j _ _ [0; a] (claimant_task m from i t Hi) (claimant_task m from j u Hj) Nij); simpl;
      [rewrite <- Pa; exact T5 | apply Cu; rewrite Pc; exists [0]; split; [discriminate | reflexivity]].
  - apply (D (t, task_claim from m t) (u, task_claim from m u) [0; a] [0; c]).
    + apply nth_error_In with i, claimant_task, Hi.
    + apply nth_error_In with j, claimant_task, Hj.
    + simpl. rewrite <- Pa. exact T5.
    + simpl. apply Cu. rewrite Pc. exists [0]. split; [discriminate | reflexivity].
    + intro E. injection E. auto.
    + simpl. unfold hole_at, cell_name. rewrite (hole_keys_live t T4), (outer_one t T1), Eb.
      unfold hole_keys. rewrite O, S. reflexivity.
Qed.

(* ------------------------------------------------------------ where tasks run *)

Definition has_main (g : list nat) (t : task) : bool :=
  existsb (fun fr => match fr with MainOf g' => same_path g' g | _ => false end) (stack t).

Lemma has_main_in g t : has_main g t = true <-> In (MainOf g) (stack t).
Proof.
  unfold has_main. rewrite existsb_exists. split.
  - intros ([k q sc fo op pl st | g' | q a | b] & H & E); try discriminate. apply same_path_true in E. subst. exact H.
  - intro H. exists (MainOf g). split; [exact H | apply same_path_refl].
Qed.

Definition backs (fs : list frame) := forall fr, In fr fs -> exists k q sc fo op pl st, fr = Back k q sc fo op pl st.

Definition nonbody (fr : frame) : Prop := match fr with MainOf _ | BlockOf _ => False | _ => True end.

(* Every group's body a task, waiting or not, returns to is open. *)
Definition mains_live (m : machine) := forall t g, in_machine m t -> In (MainOf g) (stack t) -> find_group m g <> None.

(* What runs in the body of a frame or a try names its holes with the
   block its waiter names them with. *)
Definition body_keys (m : machine) :=
  forall g k u t, In (g, k, u) (awaiting m) -> at_end m g = true -> in_machine m t -> In (MainOf g) (stack t) ->
  outermost (hole_keys t) = outermost (hole_keys u).

Lemma hole_keys_main t g : In (MainOf g) (stack t) -> hole_keys t = map fst (open_of t).
Proof.
  intro H. unfold hole_keys. destruct (open_of t) as [| o os]; [| reflexivity].
  destruct (stack t) as [| [] [|]]; try reflexivity. destruct H as [H | []]; discriminate.
Qed.

(* Where tasks run: none in Root; a task in a group's body runs in that
   group, or in a trial inside it that took it, and one task at most is in
   each group's body; a block's frame is the last of its task's stack,
   under nothing but returns. This is [bodies] (Invariants.v) read through
   the whole stack, which a step that returns needs. *)
Definition bodied (m : machine) :=
  (forall t, In t (tasks m) -> group_of t <> []) /\
  (forall t g, In t (tasks m) -> has_main g t = true -> within m (group_of t) g = true) /\
  (forall g, length (filter (has_main g) (tasks m)) <= 1) /\
  (forall t b, In t (tasks m) -> In (BlockOf b) (stack t) -> exists fs, backs fs /\ stack t = fs ++ [BlockOf b]) /\
  (* an item is a check, outside Root *)
  (forall e, In e (items m) -> group_of (snd e) <> [] /\ exists q a, stack (snd e) = [CheckOf q a]) /\
  mains_live m /\ body_keys m.

Lemma two_in_filter {A} (p : A -> bool) l i j a b :
  i <> j -> nth_error l i = Some a -> nth_error l j = Some b -> p a = true -> p b = true -> 2 <= length (filter p l).
Proof.
  revert i j; induction l as [| x l IH]; intros i j N Ha Hb Pa Pb; [destruct i; discriminate |].
  destruct i as [| i], j as [| j]; simpl in Ha, Hb; [contradiction | | |].
  - injection Ha as ->. simpl. rewrite Pa. simpl. apply nth_error_In in Hb.
    assert (In b (filter p l)) by (apply filter_In; auto). destruct (filter p l); [contradiction | simpl; lia].
  - injection Hb as ->. simpl. rewrite Pb. simpl. apply nth_error_In in Ha.
    assert (In a (filter p l)) by (apply filter_In; auto). destruct (filter p l); [contradiction | simpl; lia].
  - simpl. pose proof (IH i j ltac:(lia) Ha Hb Pa Pb). destruct (p x); simpl; lia.
Qed.

Lemma bodied_bodies m : bodied m -> bodies m.
Proof.
  intros (B1 & B2 & B3 & B4 & _). split; [exact B1 | split; [| split]].
  - intros t b rest Ht S. assert (Hb : In (BlockOf b) (stack t)) by (rewrite S; left; reflexivity).
    destruct (B4 t b Ht Hb) as (fs & Bf & E). rewrite S in E.
    destruct fs as [| f fs]; [injection E; auto |]. injection E as Ef _.
    destruct (Bf f (or_introl eq_refl)) as (k & q & sc & fo & op & pl & st & ->). discriminate.
  - intros t g rest Ht S. apply B2; [exact Ht |]. apply has_main_in. rewrite S. left. reflexivity.
  - intros i j t u g r1 r2 N Ht Hu St Su.
    assert (Mt : has_main g t = true) by (apply has_main_in; rewrite St; left; reflexivity).
    assert (Mu : has_main g u = true) by (apply has_main_in; rewrite Su; left; reflexivity).
    pose proof (two_in_filter (has_main g) (tasks m) i j t u N Ht Hu Mt Mu). pose proof (B3 g). lia.
Qed.

Lemma backs_app a b : backs a -> backs b -> backs (a ++ b).
Proof. intros A B fr H. apply in_app_iff in H as [H | H]; [apply A | apply B]; assumption. Qed.

Lemma main_from t t' g :
  ((exists fs, backs fs /\ stack t' = fs ++ stack t) \/ (exists fs, backs fs /\ stack t = fs ++ stack t') \/
   (forall fr, In fr (stack t') -> nonbody fr)) ->
  In (MainOf g) (stack t') -> In (MainOf g) (stack t).
Proof.
  intros [(fs & Bf & S) | [(fs & Bf & S) | Nb]] Mu.
  - rewrite S in Mu. apply in_app_iff in Mu as [Mu | Mu]; [| exact Mu]. destruct (Bf _ Mu) as (k & q & sc & fo & op & pl & st & E). discriminate.
  - rewrite S. apply in_or_app. right. exact Mu.
  - exfalso. apply (Nb _ Mu).
Qed.

(* A task replaced by tasks in its group whose stacks add returns to its
   own, take returns off it, or hold no group's body nor block. *)
Lemma bodied_step m m1 i t ts :
  bodied m -> nth_error (tasks m) i = Some t -> tasks m1 = ts ++ without i (tasks m) -> (forall g, up_of m1 g = up_of m g) ->
  (forall x a, within m1 x a = within m x a) ->
  (forall t', In t' ts -> group_of t' = group_of t /\
     ((exists fs, backs fs /\ stack t' = fs ++ stack t) \/ (exists fs, backs fs /\ stack t = fs ++ stack t') \/
      (forall fr, In fr (stack t') -> nonbody fr))) ->
  (forall g, length (filter (has_main g) ts) <= length (filter (has_main g) [t])) ->
  (forall e, In e (items m1) -> In e (items m) \/ (group_of (snd e) <> [] /\ exists q a, stack (snd e) = [CheckOf q a])) ->
  awaiting m1 = awaiting m -> (forall g, find_group m g <> None -> find_group m1 g <> None) ->
  (forall g, kind_of m1 g = kind_of m g) ->
  (forall t', In t' ts -> forall g, In (MainOf g) (stack t') -> outermost (hole_keys t') = outermost (hole_keys t)) ->
  bodied m1.
Proof.
  intros (B1 & B2 & B3 & B4 & B5 & B6 & B7) Hi T U Wi HN Hc Hit Aw Gf Kd HK. pose proof (nth_error_In _ _ Hi) as Ht.
  assert (Old : forall u, In u (tasks m1) -> In u ts \/ In u (tasks m)).
  { intros u Hu. rewrite T in Hu. apply in_app_iff in Hu as [Hu | Hu]; [left | right; apply (in_without _ i)]; assumption. }
  split; [| split; [| split; [| split; [| split; [intros e He; destruct (Hit e He) as [H | H]; [apply B5, H | exact H] | split]]]]].
  6: { intros g k u u' Hw Ae Hu' Mu'. rewrite Aw in Hw. assert (Ae0 : at_end m g = true) by (unfold at_end in *; rewrite Kd in Ae; exact Ae).
       destruct Hu' as [Hu' | [Hu' | Hu']].
       - destruct (Old u' Hu') as [Hn | Ho]; [| apply (B7 g k u u' Hw Ae0 (or_introl Ho) Mu')].
         rewrite (HK u' Hn g Mu'). apply (B7 g k u t Hw Ae0 (or_introl Ht)). apply (main_from t u' g (proj2 (HN u' Hn)) Mu').
       - rewrite Aw in Hu'. apply (B7 g k u u' Hw Ae0 (or_intror (or_introl Hu')) Mu').
       - apply in_map_iff in Hu' as (e & <- & He). destruct (Hit e He) as [H | (_ & q & a & S)].
         + apply (B7 g k u (snd e) Hw Ae0 (or_intror (or_intror (in_map snd _ _ H))) Mu').
         + rewrite S in Mu'. destruct Mu' as [Mu' | []]. discriminate. }
  5: { intros u g Hu Mu. apply Gf. destruct Hu as [Hu | [Hu | Hu]].
       - destruct (Old u Hu) as [Hn | Ho]; [| apply (B6 u g (or_introl Ho) Mu)]. apply (B6 t g (or_introl Ht)).
         destruct (HN u Hn) as (_ & [(fs & Bf & S) | [(fs & Bf & S) | Nb]]).
         + rewrite S in Mu. apply in_app_iff in Mu as [Mu | Mu]; [| exact Mu].
           destruct (Bf _ Mu) as (k & q & sc & fo & op & pl & st & E). discriminate.
         + rewrite S. apply in_or_app. right. exact Mu.
         + exfalso. apply (Nb _ Mu).
       - rewrite Aw in Hu. apply (B6 u g (or_intror (or_introl Hu)) Mu).
       - apply in_map_iff in Hu as (e & <- & He). destruct (Hit e He) as [H | (_ & q & a & S)].
         + apply (B6 (snd e) g (or_intror (or_intror (in_map snd _ _ H))) Mu).
         + rewrite S in Mu. destruct Mu as [Mu | []]. discriminate. }
  - intros u Hu. destruct (Old u Hu) as [Hn | Ho]; [rewrite (proj1 (HN u Hn)); apply B1, Ht | apply B1, Ho].
  - intros u g Hu Mu. rewrite Wi. destruct (Old u Hu) as [Hn | Ho]; [| apply B2; assumption].
    destruct (HN u Hn) as (Gu & [(fs & Bf & S) | [(fs & Bf & S) | Nb]]); rewrite Gu; apply B2; try assumption; apply has_main_in;
      apply has_main_in in Mu.
    + rewrite S in Mu. apply in_app_iff in Mu as [Mu | Mu]; [| exact Mu].
      destruct (Bf _ Mu) as (k & q & sc & fo & op & pl & st & E). discriminate.
    + rewrite S. apply in_or_app. right. exact Mu.
    + exfalso. apply (Nb _ Mu).
  - intro g. rewrite T, filter_app, length_app. pose proof (B3 g) as L. pose proof (Hc g) as C.
    pose proof (Permutation_length (Permutation_filter (has_main g) _ _ (without_perm _ i t Hi))) as P.
    simpl in P |- *. simpl in C. destruct (has_main g t); simpl in *; lia.
  - intros u b Hu Bu. destruct (Old u Hu) as [Hn | Ho]; [| apply B4; assumption].
    destruct (HN u Hn) as (Gu & [(fs & Bf & S) | [(fs & Bf & S) | Nb]]).
    + rewrite S in Bu. apply in_app_iff in Bu as [Bu | Bu].
      * destruct (Bf _ Bu) as (k & q & sc & fo & op & pl & st & E). discriminate.
      * destruct (B4 t b Ht Bu) as (fs0 & B0 & E0). exists (fs ++ fs0).
        split; [apply backs_app; assumption | rewrite S, E0, app_assoc; reflexivity].
    + assert (Bt : In (BlockOf b) (stack t)) by (rewrite S; apply in_or_app; right; exact Bu).
      destruct (B4 t b Ht Bt) as (fs0 & B0 & E0). rewrite S in E0.
      apply app_eq_app in E0 as (l & [[E1 E2] | [E1 E2]]).
      * destruct l as [| x l]; simpl in E2.
        -- exists []. split; [intros fr [] | rewrite <- E2; reflexivity].
        -- injection E2 as _ E3. destruct l, (stack u); try discriminate; contradiction.
      * exists l. split; [| exact E2]. intros fr Hf. apply B0. rewrite E1. apply in_or_app. right. exact Hf.
    + exfalso. apply (Nb _ Bu).
Qed.

(* ------------------------------------------------------------ what the steps that clear a group rest on *)

(* The induction carries these beside the place discipline: the steps
   that clear, keep or resume a group rest on them. *)

(* The claimants outside [g], [g]'s own waiter left out. *)
Definition outside_triples (m : machine) (g : list nat) : list triple :=
  map (trip m) (filter (fun t => negb (within m (group_of t) g)) (tasks m)) ++
  map (wtrip m) (filter (fun e => negb (same_path (fst (fst e)) g || within m (group_of (snd e)) g)) (awaiting m)) ++
  map (fun e => trip m (snd e)) (filter (fun e => negb (within m (group_of (snd e)) g)) (items m)).

(* The task whose keys name the holes of a group's places: a round's
   start, else the waiter's task. *)
Definition region_task (m : machine) (w : waiter) : task :=
  match kind_of m (fst (fst w)) with Round _ _ _ s => s | _ => snd w end.

(* An open frame, try or round keeps the places from its name on for what
   runs inside it, even those its body has gone past: no claimant
   outside it claims there, names a hole there, or is named there. A
   waiter refused goes on at the place after the frame, and a round
   started again at its name, so these places must still be free. *)
Definition regions_fresh (m : machine) :=
  forall w, In w (awaiting m) ->
  match kind_of m (fst (fst w)) with Frame | Try _ | Round _ _ _ _ => True | _ => False end ->
  fresh_list ((region_task m w, from (fst (fst w)), beyond (fst (fst w))) :: outside_triples m (fst (fst w)))
             (filter (fun h => negb (within m (gid h) (fst (fst w)))) (groups m))
             (filter (fun e => negb (within m (group_of (snd e)) (fst (fst w)))) (items m)).

(* A group's body that a task, waiting or not, returns to is around it:
   clearing a group then leaves no frame naming a group gone. *)
Definition mains_around (m : machine) :=
  forall t g, in_machine m t -> In (MainOf g) (stack t) -> within m (group_of t) g = true.

(* Where a waiter goes on: after the frame, try or trial, or at the place
   its round was asked from. *)
Definition waiter_place (m : machine) :=
  forall g k u, In (g, k, u) (awaiting m) ->
  match kind_of m g with
  | Frame | Try _ | Trial => place_of u = advance g
  | Round _ _ _ _ => g = 0 :: place_of u
  | _ => True
  end.

(* A frame's or a try's body ends on the level it started on, at or after
   its start. *)
Definition ends_level (m : machine) :=
  forall g, match kind_of m g with Frame | Try _ => True | _ => False end -> main_of m g <> None ->
  exists j, hd 0 g <= j /\ ends_of m g = j :: tl g.

(* The place a task is at once it has returned through the frames [fs]:
   a put's outside goes on where the task is, a question's asker after
   its own place. *)
Fixpoint ret_place (p : list nat) (fs : list frame) : list nat :=
  match fs with
  | Back _ None _ _ _ _ _ :: rest => ret_place p rest
  | Back _ (Some _) _ _ _ pl _ :: rest => ret_place (advance pl) rest
  | _ => p
  end.

(* Where a body of [g] may be: on [g]'s level at or after it, or, a
   trial's, on the level under it. *)
Definition body_level (m : machine) (g p : list nat) : Prop :=
  match kind_of m g with
  | Trial => exists j, p = j :: g
  | Frame | Try _ | Round _ _ _ _ => exists j, hd 0 g <= j /\ p = j :: tl g
  | _ => True
  end.

(* A task, waiting or not, returned down to a group's body is on the
   body's level: so the body ends there. *)
Definition main_levels (m : machine) :=
  forall t fs g rest, in_machine m t -> stack t = fs ++ MainOf g :: rest -> backs fs -> body_level m g (ret_place (place_of t) fs).

(* No group of a block is waited for: a block's question answers it. *)
Definition no_block_waiter (m : machine) :=
  forall w q, In w (awaiting m) -> kind_of m (fst (fst w)) <> Block q.

(* A round keeps the task its rule starts as: in the round, at its name,
   on the round's body, of the shape a live task has. A round started
   again starts from it. The round's waiter has the questions open that
   the start has around the round's own. *)
Definition round_starts (m : machine) :=
  forall h q key x s, In h (groups m) -> kind h = Round q key x s ->
  stack s = [MainOf (gid h)] /\ place_of s = gid h /\ group_of s = gid h /\
  (exists o, open_of s = (key, Some x) :: o) /\ task_fit s /\
  (forall k u, In (gid h, k, u) (awaiting m) -> open_of u = tl (open_of s)).

(* Round starts carry over a step that keeps each group's name and kind
   and adds no waiter. *)
Lemma round_starts_same m m1 :
  (forall h1, In h1 (groups m1) -> exists h, In h (groups m) /\ gid h = gid h1 /\ kind h = kind h1) ->
  (forall w, In w (awaiting m1) -> In w (awaiting m)) -> round_starts m -> round_starts m1.
Proof.
  intros Gk Aw RS h1 q key x s H1 Kh. destruct (Gk h1 H1) as (h & Hh & Eg & Ek). rewrite <- Eg.
  rewrite <- Ek in Kh. destruct (RS h q key x s Hh Kh) as (A1 & A2 & A3 & A4 & A5 & A6).
  repeat (split; [assumption |]). intros k u Hw. apply (A6 k u), Aw, Hw.
Qed.

Definition region_kind (k : gkind) : bool := match k with Frame | Try _ | Round _ _ _ _ => true | _ => false end.

(* The region of each open frame, try or round: the places from its name
   on, named as its region task names them. *)
Definition region_triples (m : machine) : list triple :=
  map (fun w => (region_task m w, from (fst (fst w)), beyond (fst (fst w))))
      (filter (fun w => region_kind (kind_of m (fst (fst w)))) (awaiting m)).

(* Two places named as one hole are one place, over what claimants and
   regions may still name: every place one block may name ends in the
   block's index, which a hole's name leaves out. This is clause 4 of
   [places_fresh] read over the regions too, so a region taken up again
   (a round started again) names apart from every other. *)
Definition names_apart (L : list triple) :=
  forall a b q q', In a L -> In b L -> tfrom a q -> tfrom b q' -> hole_at (ttask a) q = hole_at (ttask b) q' -> q = q'.

Definition holes_apart (m : machine) := names_apart (triples m ++ region_triples m).

(* A try's waiter names its holes with the try's block. *)
Definition try_keys (m : machine) :=
  forall g k u b, In (g, k, u) (awaiting m) -> kind_of m g = Try b -> outermost (hole_keys u) = Some b.

(* What a waiter goes on with: a round's answers its asker with what the
   round gives, from the asker's question; a frame's, a try's or a
   trial's is the attempt that opened it. *)
Definition waiters_shaped (m : machine) :=
  forall g k u, In (g, k, u) (awaiting m) ->
  match kind_of m g with
  | Round _ _ _ _ => (forall r, k r = Ret r) /\ exists k0 q0 sc fo op pl st rest, stack u = Back k0 (Some q0) sc fo op pl st :: rest
  | _ => exists body k0, prog_of u = Attempt body k0
  end.

Definition extra (m : machine) :=
  regions_fresh m /\ mains_around m /\ waiter_place m /\ no_block_waiter m /\ round_starts m /\ ends_level m /\ main_levels m /\
  holes_apart m /\ try_keys m /\ waiters_shaped m.

(* What claims after a step claims where something claimed before, and
   names its holes as that did. *)
Lemma names_refine L L' :
  names_apart L -> (forall b q, In b L' -> tfrom b q -> exists a, In a L /\ tfrom a q /\ hole_at (ttask b) q = hole_at (ttask a) q) ->
  names_apart L'.
Proof.
  intros A R a b q q' Ha Hb Aq Bq E. destruct (R a q Ha Aq) as (a' & Ha' & A'q & Ea). destruct (R b q' Hb Bq) as (b' & Hb' & B'q & Eb).
  apply (A a' b' q q' Ha' Hb' A'q B'q). rewrite <- Ea, <- Eb. exact E.
Qed.

Lemma names_triples_cases m b : In b (triples m ++ region_triples m) ->
  (exists u, In u (tasks m) /\ b = trip m u) \/ (exists w, In w (awaiting m) /\ b = wtrip m w) \/
  (exists e, In e (items m) /\ b = trip m (snd e)) \/
  (exists w, In w (awaiting m) /\ region_kind (kind_of m (fst (fst w))) = true /\
             b = (region_task m w, from (fst (fst w)), beyond (fst (fst w)))).
Proof.
  intro H. apply in_app_iff in H as [H | H].
  - unfold triples in H. apply in_app_iff in H as [H | H]; [| apply in_app_iff in H as [H | H]].
    + left. apply in_map_iff in H as (u & <- & Hu). exists u. auto.
    + right; left. apply in_map_iff in H as (w & <- & Hw). exists w. auto.
    + right; right; left. apply in_map_iff in H as (e & <- & He). exists e. auto.
  - right; right; right. unfold region_triples in H. apply in_map_iff in H as (w & <- & Hw). apply filter_In in Hw as [Hw K].
    exists w. auto.
Qed.

Lemma names_task m u : In u (tasks m) -> In (trip m u) (triples m ++ region_triples m).
Proof. intro H. apply in_or_app. left. unfold triples. apply in_or_app. left. apply (in_map (fun t => (t, task_claim from m t, task_claim beyond m t))), H. Qed.

Lemma names_waiter m w : In w (awaiting m) -> In (wtrip m w) (triples m ++ region_triples m).
Proof.
  intro H. apply in_or_app. left. unfold triples. apply in_or_app. right. apply in_or_app. left.
  apply (in_map (fun w => (snd w, waiter_claim from m w, waiter_claim beyond m w))), H.
Qed.

Lemma names_item m e : In e (items m) -> In (trip m (snd e)) (triples m ++ region_triples m).
Proof.
  intro H. apply in_or_app. left. unfold triples. apply in_or_app. right. apply in_or_app. right.
  apply (in_map (fun e => (snd e, task_claim from m (snd e), task_claim beyond m (snd e)))), H.
Qed.

Lemma names_region m w : In w (awaiting m) -> region_kind (kind_of m (fst (fst w))) = true ->
  In (region_task m w, from (fst (fst w)), beyond (fst (fst w))) (triples m ++ region_triples m).
Proof.
  intros H K. apply in_or_app. right. unfold region_triples.
  apply (in_map (fun w => (region_task m w, from (fst (fst w)), beyond (fst (fst w))))), filter_In. auto.
Qed.

(* Holes named apart give clause 4 of the place discipline over any
   list of what claims, regions too. *)
Lemma names_apart_holes L a b q q' : names_apart L -> In a L -> In b L -> tfrom a q -> tfrom b q' -> q <> q' ->
  hole_at (ttask a) q <> hole_at (ttask b) q'.
Proof. intros A Ha Hb Aq Bq N E. apply N, (A a b q q' Ha Hb Aq Bq E). Qed.

(* A task [t'] that replaces [t] returns to the bodies [t] returns to, at
   the place [t] returns at or the next. *)
Definition ret_ok (t t' : task) := forall fs g rest, stack t' = fs ++ MainOf g :: rest -> backs fs ->
  exists fs0, backs fs0 /\ stack t = fs0 ++ MainOf g :: rest /\
    exists j, ret_place (place_of t') fs = Nat.iter j advance (ret_place (place_of t) fs0).

Lemma ret_place_advance p fs : ret_place (advance p) fs = ret_place p fs \/ ret_place (advance p) fs = advance (ret_place p fs).
Proof.
  induction fs as [| [k [q |] sc fo op pl st | g | q a | b] fs IH]; cbn [ret_place]; auto.
Qed.

Lemma body_level_advance m g p : body_level m g p -> body_level m g (advance p).
Proof.
  unfold body_level. destruct (kind_of m g); auto.
  all: first [ intros (j & L & ->); exists (S j); split; [lia | reflexivity] | intros (j & ->); exists (S j); reflexivity ].
Qed.

Lemma body_level_iter m g j p : body_level m g p -> body_level m g (Nat.iter j advance p).
Proof. induction j as [| j IH]; intro B; [exact B | apply body_level_advance, IH, B]. Qed.

Lemma body_level_ret m g t t' fs fs0 :
  (exists j, ret_place (place_of t') fs = Nat.iter j advance (ret_place (place_of t) fs0)) ->
  body_level m g (ret_place (place_of t) fs0) -> body_level m g (ret_place (place_of t') fs).
Proof. intros (j & ->) B. apply body_level_iter, B. Qed.

Lemma ret_place_iter j p fs : exists j', ret_place (Nat.iter j advance p) fs = Nat.iter j' advance (ret_place p fs).
Proof.
  induction j as [| j (j' & IH)]; [exists 0; reflexivity |]. change (Nat.iter (S j) advance p) with (advance (Nat.iter j advance p)).
  destruct (ret_place_advance (Nat.iter j advance p) fs) as [E | E]; rewrite E, IH; [exists j' | exists (S j')]; reflexivity.
Qed.

Lemma backs_cons_inv fr fs : backs (fr :: fs) -> backs fs.
Proof. intros B x Hx. apply B. right. exact Hx. Qed.

Lemma ret_ok_moved t t' : stack t' = stack t -> (place_of t' = place_of t \/ place_of t' = advance (place_of t)) -> ret_ok t t'.
Proof.
  intros S P fs g rest E B. exists fs. split; [exact B | split; [rewrite <- S; exact E |]].
  destruct P as [-> | ->]; [exists 0; reflexivity | apply (ret_place_iter 1)].
Qed.

Lemma ret_ok_nomain t t' : (forall g, ~ In (MainOf g) (stack t')) -> ret_ok t t'.
Proof. intros N fs g rest E _. exfalso. apply (N g). rewrite E. apply in_or_app. right. left. reflexivity. Qed.

Lemma ret_ok_push t t' fr :
  stack t' = fr :: stack t -> (forall g, fr <> MainOf g) ->
  (forall fs, exists j, ret_place (place_of t') (fr :: fs) = Nat.iter j advance (ret_place (place_of t) fs)) -> ret_ok t t'.
Proof.
  intros S Nm R fs g rest E B. destruct fs as [| f fs]; rewrite S in E; injection E as E1 E2; [exfalso; apply (Nm g), E1 |].
  subst f. exists fs. split; [apply (backs_cons_inv fr), B | split; [exact E2 | apply R]].
Qed.

Lemma ret_ok_pop t t' fr :
  stack t = fr :: stack t' -> (exists k q sc fo op pl st, fr = Back k q sc fo op pl st) ->
  (forall fs, ret_place (place_of t') fs = ret_place (place_of t) (fr :: fs)) -> ret_ok t t'.
Proof.
  intros S Bf R fs g rest E B. exists (fr :: fs). split; [| split; [rewrite S, E; reflexivity |]].
  - intros x [<- | Hx]; [exact Bf | apply B, Hx].
  - exists 0. apply R.
Qed.


Definition fresh (m : machine) := fresh_core m /\ bodied m /\ extra m.


Definition full (m : machine) := inv m /\ fresh m.

(* ------------------------------------------------------------ the regions of a step *)

Lemma within_chain m m1 : (forall g, chain m1 g = chain m g) -> forall x a, within m1 x a = within m x a.
Proof. intros C x a. unfold within. rewrite C. reflexivity. Qed.

Lemma filter_all {A} (p : A -> bool) l : (forall x, In x l -> p x = true) -> filter p l = l.
Proof. induction l as [| x l IH]; intro H; simpl; [reflexivity |]. rewrite (H x (or_introl eq_refl)), IH; [reflexivity |]. intros y Hy. apply H. right. exact Hy. Qed.

(* Fewer groups, holes and items than the discipline was stated of. *)
Lemma fresh_list_shrink L G G1 I I1 :
  (forall h1, In h1 G1 -> exists h, In h G /\ gid h = gid h1) ->
  (forall h1 c, In h1 G1 -> In c (made h1) -> exists h, In h G /\ In c (made h)) ->
  incl I1 I -> fresh_list L G I -> fresh_list L G1 I1.
Proof.
  intros HG HM S (A & B & C & D & E). split; [exact A |]. split.
  - intros x h1 Hx Hh1. destruct (HG h1 Hh1) as (h & Hh & Eg). rewrite <- Eg. apply (B x h Hx Hh).
  - split; [| split; [exact D |]].
    + intros x q h1 Hx Xq Hh1 Hc. destruct (HM h1 _ Hh1 Hc) as (h & Hh & Hc'). apply (C x q h Hx Xq Hh Hc').
    + intros x e Hx He. apply E; [exact Hx | apply S, He].
Qed.

(* The claimants outside [g] after a task is replaced by tasks and items
   of its group: those before, the task's replaced where it was outside. *)
Lemma outside_replace m m1 i t ts its g :
  same_env m m1 -> tasks m1 = ts ++ without i (tasks m) -> awaiting m1 = awaiting m -> items m1 = its ++ items m ->
  (forall x, within m1 x g = within m x g) -> nth_error (tasks m) i = Some t ->
  (forall t', In t' (ts ++ map snd its) -> group_of t' = group_of t) ->
  exists L Q, Forall2 triple_equiv L (outside_triples m1 g) /\ (forall x, In x Q -> In x (triples m)) /\
    (within m (group_of t) g = false -> Permutation (outside_triples m g) (trip m t :: Q) /\
                                        Permutation L (map (trip m) (ts ++ map snd its) ++ Q)) /\
    (within m (group_of t) g = true -> Permutation L (outside_triples m g)).
Proof.
  intros E T Aw It W Hi Gr.
  set (P := fun u => negb (within m (group_of u) g)).
  set (PW := fun e : waiter => negb (same_path (fst (fst e)) g || within m (group_of (snd e)) g)).
  set (PI := fun e : item => negb (within m (group_of (snd e)) g)).
  exists (map (trip m) (filter P (ts ++ without i (tasks m))) ++ map (wtrip m) (filter PW (awaiting m)) ++
          map (fun e => trip m (snd e)) (filter PI (its ++ items m))).
  exists (map (trip m) (filter P (without i (tasks m))) ++ map (wtrip m) (filter PW (awaiting m)) ++
          map (fun e => trip m (snd e)) (filter PI (items m))).
  assert (Pp : Permutation (filter P (tasks m)) (filter P (t :: without i (tasks m)))) by (apply Permutation_filter, without_perm, Hi).
  assert (Gts : forall u, In u ts -> group_of u = group_of t) by (intros u Hu; apply Gr, in_or_app; left; exact Hu).
  assert (Gits : forall e, In e its -> group_of (snd e) = group_of t) by (intros e He; apply Gr, in_or_app; right; apply in_map, He).
  split; [| split; [| split]].
  - unfold outside_triples. rewrite T, Aw, It.
    rewrite (filter_ext (fun t => negb (within m1 (group_of t) g)) P) by (intro; unfold P; rewrite W; reflexivity).
    rewrite (filter_ext (fun e => negb (same_path (fst (fst e)) g || within m1 (group_of (snd e)) g)) PW) by (intro; unfold PW; rewrite W; reflexivity).
    rewrite (filter_ext (fun e => negb (within m1 (group_of (snd e)) g)) PI) by (intro; unfold PI; rewrite W; reflexivity).
    repeat apply Forall2_app.
    all: apply forall2_map_same; intros x _; unfold triple_equiv; split; [reflexivity | split; intro q]; unfold tfrom, tbeyond, trip, wtrip; simpl.
    all: first [symmetry; apply (task_env _ m m1); assumption | symmetry; apply (waiter_env _ m m1); assumption].
  - intros x Hx. rewrite triples_eq. apply in_app_iff in Hx as [Hx | Hx]; [| apply in_app_iff in Hx as [Hx | Hx]].
    + apply in_or_app. left. apply in_map_iff in Hx as (u & <- & Hu). apply filter_In in Hu as [Hu _]. apply in_map, (in_without _ i), Hu.
    + apply in_or_app. right. apply in_or_app. left. apply in_map_iff in Hx as (u & <- & Hu). apply filter_In in Hu as [Hu _]. apply in_map, Hu.
    + apply in_or_app. right. apply in_or_app. right. apply in_map_iff in Hx as (u & <- & Hu). apply filter_In in Hu as [Hu _].
      apply (in_map (fun e => trip m (snd e))), Hu.
  - intro Out. assert (Pt : P t = true) by (unfold P; rewrite Out; reflexivity).
    split.
    + unfold outside_triples. fold P PW PI. simpl in Pp. rewrite Pt in Pp.
      rewrite app_comm_cons. apply Permutation_app_tail. change (trip m t :: map (trip m) (filter P (without i (tasks m))))
        with (map (trip m) (t :: filter P (without i (tasks m)))). apply Permutation_map, Pp.
    + rewrite !filter_app, (filter_all P ts), (filter_all PI its).
      2: { intros e He. unfold PI. rewrite (Gits e He), Out. reflexivity. }
      2: { intros u Hu. unfold P. rewrite (Gts u Hu), Out. reflexivity. }
      rewrite !map_app, map_map, <- !app_assoc. apply Permutation_app_head.
      rewrite !(app_assoc (map (trip m) (filter P (without i (tasks m))))). apply Permutation_app_swap_app.
  - intro Inn. assert (Pt : P t = false) by (unfold P; rewrite Inn; reflexivity).
    rewrite !filter_app, (filter_none P ts), (filter_none PI its).
    2: { intros e He. unfold PI. rewrite (Gits e He), Inn. reflexivity. }
    2: { intros u Hu. unfold P. rewrite (Gts u Hu), Inn. reflexivity. }
    simpl. unfold outside_triples. fold P PW PI. simpl in Pp. rewrite Pt in Pp.
    apply Permutation_app_tail. apply Permutation_map, Permutation_sym, Pp.
Qed.

(* A task replaced by tasks and items of its group, claiming inside its
   claim, apart, in an unchanged frame of groups: what the regions keep
   free stays free, the waiters and rounds are as they were, and a body
   returned to is one the task returned to. *)
Lemma extra_step m m1 i t ts its :
  fresh m -> nth_error (tasks m) i = Some t ->
  same_env m m1 -> tasks m1 = ts ++ without i (tasks m) -> awaiting m1 = awaiting m -> items m1 = its ++ items m ->
  (forall h1, In h1 (groups m1) -> exists h, In h (groups m) /\ gid h = gid h1 /\ kind h = kind h1) ->
  (forall g, chain m1 g = chain m g) ->
  (forall t', In t' (ts ++ map snd its) -> group_of t' = group_of t) ->
  (forall h1 c, In h1 (groups m1) -> In c (made h1) ->
     (exists h, In h (groups m) /\ gid h = gid h1 /\ In c (made h)) \/
     (gid h1 = group_of t /\ exists q0, task_claim from m t q0 /\ (forall t', In t' (ts ++ map snd its) -> ~ task_claim from m t' q0) /\
                                       c = hole_at t q0)) ->
  (forall t', In t' (ts ++ map snd its) ->
     (forall q, task_claim from m t' q -> task_claim from m t q) /\
     (forall q, task_claim beyond m t' q -> task_claim beyond m t q) /\
     (forall q, task_claim from m t' q -> hole_at t' q = hole_at t q)) ->
  apart (map (task_claim from m) (ts ++ map snd its)) ->
  (forall e, In e its -> task_claim from m t (place_of (snd e)) /\
                         forall t', In t' (ts ++ map snd its) -> ~ task_claim from m t' (place_of (snd e))) ->
  (forall t', In t' (ts ++ map snd its) -> forall g, In (MainOf g) (stack t') -> In (MainOf g) (stack t)) ->
  (forall t', In t' (ts ++ map snd its) -> ret_ok t t') ->
  extra m1.
Proof.
  intros (_ & Bd & RF & MA & WP & NB & RS & ELv & ML & HA & TK & WS) Hi E T Aw It Gk Ch Gr HM HN AN HI Mn Rk.
  pose proof (nth_error_In _ _ Hi) as Ht. pose proof (within_chain m m1 Ch) as W.
  assert (K : forall g, kind_of m1 g = kind_of m g) by apply E.
  assert (Bl : forall g p, body_level m1 g p = body_level m g p) by (intros g p; unfold body_level; rewrite K; reflexivity).
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]].
  8: { apply (names_refine (triples m ++ region_triples m)); [exact HA |].
       intros b q Hb Bq. destruct (names_triples_cases m1 b Hb) as [(u & Hu & ->) | [(w & Hw & ->) | [(e & He & ->) | (w & Hw & Kw & ->)]]].
       - cbn [tfrom trip snd fst ttask] in Bq |- *. apply (task_env _ m m1 u q E) in Bq. rewrite T in Hu. apply in_app_iff in Hu as [Hu | Hu].
         + destruct (HN u (in_or_app _ _ _ (or_introl Hu))) as (H1 & _ & H3). exists (trip m t).
           split; [apply names_task, Ht | split; [apply H1, Bq | apply H3, Bq]].
         + exists (trip m u). split; [apply names_task, (in_without _ i), Hu | split; [exact Bq | reflexivity]].
       - cbn [tfrom wtrip snd fst ttask] in Bq |- *. apply (waiter_env _ m m1 w q E) in Bq. rewrite Aw in Hw.
         exists (wtrip m w). split; [apply names_waiter, Hw | auto].
       - cbn [tfrom trip snd fst ttask] in Bq |- *. apply (task_env _ m m1 (snd e) q E) in Bq. rewrite It in He. apply in_app_iff in He as [He | He].
         + destruct (HN (snd e) (in_or_app _ _ _ (or_intror (in_map snd _ _ He)))) as (H1 & _ & H3). exists (trip m t).
           split; [apply names_task, Ht | split; [apply H1, Bq | apply H3, Bq]].
         + exists (trip m (snd e)). split; [apply names_item, He | auto].
       - rewrite Aw in Hw. rewrite K in Kw. exists (region_task m w, from (fst (fst w)), beyond (fst (fst w))).
         split; [apply names_region; assumption |]. cbn [tfrom ttask fst snd] in Bq |- *. split; [exact Bq |].
         unfold region_task. rewrite K. reflexivity. }
  8: { split; [intros g k u b Hw Kb; rewrite Aw in Hw; rewrite K in Kb; apply (TK g k u b Hw Kb) |
               intros g k u Hw; rewrite Aw in Hw; rewrite K; apply (WS g k u Hw)]. }
  6: { intros g Kg Mg. rewrite K in Kg. destruct E as (_ & Em & Ee). rewrite Em in Mg. rewrite Ee. apply (ELv g Kg Mg). }
  6: { intros u fs g rest Hu Su Bf. rewrite Bl. destruct Hu as [Hu | [Hu | Hu]].
       - rewrite T in Hu. apply in_app_iff in Hu as [Hu | Hu].
         + destruct (Rk u (in_or_app _ _ _ (or_introl Hu)) fs g rest Su Bf) as (fs0 & B0 & S0 & R0).
           apply (body_level_ret m g t u fs fs0 R0), (ML t fs0 g rest (or_introl Ht) S0 B0).
         + apply (ML u fs g rest (or_introl (in_without _ i _ Hu)) Su Bf).
       - rewrite Aw in Hu. apply (ML u fs g rest (or_intror (or_introl Hu)) Su Bf).
       - rewrite It, map_app in Hu. apply in_app_iff in Hu as [Hu | Hu].
         + destruct (Rk u (in_or_app _ _ _ (or_intror Hu)) fs g rest Su Bf) as (fs0 & B0 & S0 & R0).
           apply (body_level_ret m g t u fs fs0 R0), (ML t fs0 g rest (or_introl Ht) S0 B0).
         + apply (ML u fs g rest (or_intror (or_intror Hu)) Su Bf). }
  - intros w Hw Kw. rewrite Aw in Hw. rewrite K in Kw. set (g := fst (fst w)) in *.
    assert (Rt : region_task m1 w = region_task m w) by (unfold region_task; rewrite K; reflexivity). rewrite Rt.
    pose proof (RF w Hw Kw) as F0. fold g in F0.
    set (R := (region_task m w, from g, beyond g)) in *.
    set (G1 := filter (fun h => negb (within m1 (gid h) g)) (groups m1)).
    set (I1 := filter (fun e => negb (within m1 (group_of (snd e)) g)) (items m1)).
    set (Gm := filter (fun h => negb (within m (gid h) g)) (groups m)) in F0.
    set (Im := filter (fun e => negb (within m (group_of (snd e)) g)) (items m)) in F0.
    destruct (outside_replace m m1 i t ts its g E T Aw It (fun x => W x g) Hi Gr) as (L & Q & EL & QI & Hout & Hin).
    assert (Fe : forall L', Permutation L' L -> fresh_list (R :: L') G1 I1 -> fresh_list (R :: outside_triples m1 g) G1 I1).
    { intros L' P F1. apply (fresh_list_equiv (R :: L)); [constructor; [apply triple_equiv_refl | exact EL] |].
      apply (fresh_list_perm (R :: L')); [apply perm_skip, P | exact F1]. }
    assert (G1o : forall h1, In h1 G1 -> exists h, In h Gm /\ gid h = gid h1).
    { intros h1 H. apply filter_In in H as [H Nw]. destruct (Gk h1 H) as (h & Hh & Eg & _). exists h. split; [| exact Eg].
      apply filter_In. split; [exact Hh |]. rewrite Eg, <- W. exact Nw. }
    destruct (within m (group_of t) g) eqn:Wt.
    + apply (Fe (outside_triples m g)); [apply Permutation_sym, Hin; reflexivity |].
      apply (fresh_list_shrink _ Gm _ Im); [exact G1o | | | exact F0].
      * intros h1 c H Hc. pose proof H as H'. apply filter_In in H' as [H' Nw].
        destruct (HM h1 c H' Hc) as [(h & Hh & Eg & Hc') | (Eg & _)].
        -- exists h. split; [| exact Hc']. apply filter_In. split; [exact Hh |]. rewrite Eg, <- W. exact Nw.
        -- rewrite Eg, W, Wt in Nw. discriminate.
      * intros e He. pose proof He as He'. apply filter_In in He' as [He' Nw]. rewrite It in He'. apply in_app_iff in He' as [He' | He'].
        -- rewrite W, (Gr (snd e) (in_or_app _ _ _ (or_intror (in_map snd _ _ He')))), Wt in Nw. discriminate.
        -- apply filter_In. split; [exact He' |]. rewrite <- W. exact Nw.
    + destruct (Hout eq_refl) as (P0 & P1).
      apply (Fe (map (trip m) (ts ++ map snd its) ++ Q)); [apply Permutation_sym, P1 |].
      apply (fresh_list_perm (map (trip m) (ts ++ map snd its) ++ R :: Q)); [apply Permutation_sym, Permutation_middle |].
      apply (fresh_refine t (task_claim from m t) (task_claim beyond m t) (R :: Q) _ Gm Im).
      * apply (fresh_list_perm (R :: outside_triples m g)); [| exact F0].
        apply (Permutation_trans (perm_skip R P0)). apply perm_swap.
      * intros x [<- | Hx]; [intro q; apply beyond_from | apply (triples_beyond_from m), QI, Hx].
      * intro q. apply task_beyond_from.
      * intros n Hn. apply in_map_iff in Hn as (u & <- & Hu). apply (HN u Hu).
      * rewrite map_map. exact AN.
      * intros h1 H. left. apply (G1o h1 H).
      * intros h1 c H Hc. pose proof H as H'. apply filter_In in H' as [H' Nw].
        destruct (HM h1 c H' Hc) as [(h & Hh & Eg & Hc') | (_ & q0 & C0 & N0 & Ec)].
        -- left. exists h. split; [| exact Hc']. apply filter_In. split; [exact Hh |]. rewrite Eg, <- W. exact Nw.
        -- right. exists q0. split; [exact C0 | split; [| exact Ec]]. intros n Hn. apply in_map_iff in Hn as (u & <- & Hu). apply N0, Hu.
      * intros e He. apply filter_In in He as [He Nw]. rewrite It in He. apply in_app_iff in He as [He | He].
        -- right. destruct (HI e He) as [C0 N0]. split; [exact C0 |]. intros n Hn. apply in_map_iff in Hn as (u & <- & Hu). apply N0, Hu.
        -- left. exists e. split; [| reflexivity]. apply filter_In. split; [exact He |]. rewrite <- W. exact Nw.
  - intros u g Hu Mu. rewrite W. destruct Hu as [Hu | [Hu | Hu]].
    + rewrite T in Hu. apply in_app_iff in Hu as [Hu | Hu].
      * rewrite (Gr u (in_or_app _ _ _ (or_introl Hu))). apply (MA t g (or_introl Ht)), (Mn u (in_or_app _ _ _ (or_introl Hu))), Mu.
      * apply (MA u g (or_introl (in_without _ i _ Hu)) Mu).
    + rewrite Aw in Hu. apply (MA u g (or_intror (or_introl Hu)) Mu).
    + rewrite It, map_app in Hu. apply in_app_iff in Hu as [Hu | Hu].
      * rewrite (Gr u (in_or_app _ _ _ (or_intror Hu))). apply (MA t g (or_introl Ht)), (Mn u (in_or_app _ _ _ (or_intror Hu))), Mu.
      * apply (MA u g (or_intror (or_intror Hu)) Mu).
  - intros g k u Hw. rewrite K. rewrite Aw in Hw. apply (WP g k u Hw).
  - intros w q Hw. rewrite K. rewrite Aw in Hw. apply (NB w q Hw).
  - apply (round_starts_same m); [exact Gk | intros w0 Hw0; rewrite Aw in Hw0; exact Hw0 | exact RS].
Qed.

(* A waiter's task is in an open group: the one around the group it
   waits for. *)
Lemma waiter_group_found m w : inv m -> In w (awaiting m) -> find_group m (group_of (snd w)) <> None.
Proof.
  intros ((T & N & _ & _ & _ & W1 & _ & W3 & _) & _) Hw. destruct w as [[g k] u]. cbn [snd].
  pose proof (W3 _ Hw) as Fg. cbn [fst] in Fg. destruct (find_group m g) as [h |] eqn:F; [| contradiction].
  rewrite (W1 g k u h Hw F). apply find_group_some in F as [Hh Eh].
  destruct (list_eq_dec Nat.eq_dec (gid h) []) as [E0 | E0].
  - rewrite <- (up_of_gid m h N Hh), E0, (proj1 (proj2 T)). apply T.
  - apply (proj1 (proj1 (proj2 (proj2 T)) h Hh E0)).
Qed.

(* Every task, waiting or not, is in an open group. *)
Lemma machine_group_found m u : inv m -> in_machine m u -> find_group m (group_of u) <> None.
Proof.
  intros I [Hu | [Hu | Hu]].
  - apply (task_group_found m u I Hu).
  - apply in_map_iff in Hu as (w & <- & Hw). apply (waiter_group_found m w I Hw).
  - apply in_map_iff in Hu as (e & <- & He). pose proof I as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & I2) & _) & _). apply (I2 e He).
Qed.

(* The claimants outside [g] after a task opens a group: its body and its
   waiter are where the task was, inside or outside [g]. *)
Lemma outside_open m M i t s wn g :
  tasks M = s :: without i (tasks m) -> awaiting M = wn :: awaiting m -> items M = items m -> nth_error (tasks m) i = Some t ->
  (forall u q, in_machine m u ->
     (task_claim from M u q <-> task_claim from m u q) /\ (task_claim beyond M u q <-> task_claim beyond m u q)) ->
  (forall w q, In w (awaiting m) ->
     (waiter_claim from M w q <-> waiter_claim from m w q) /\ (waiter_claim beyond M w q <-> waiter_claim beyond m w q)) ->
  (forall u, in_machine m u -> within M (group_of u) g = within m (group_of u) g) ->
  within M (group_of s) g = within m (group_of t) g -> within M (group_of (snd wn)) g = within m (group_of t) g ->
  fst (fst wn) <> g ->
  exists L Q, Forall2 triple_equiv L (outside_triples M g) /\ (forall x, In x Q -> In x (triples m)) /\
    (within m (group_of t) g = false -> Permutation (outside_triples m g) (trip m t :: Q) /\
                                        Permutation L (trip M s :: wtrip M wn :: Q)) /\
    (within m (group_of t) g = true -> Permutation L (outside_triples m g)).
Proof.
  intros T Aw It Hi Et Ew Wo Ws Ww Nw.
  set (P := fun u => negb (within m (group_of u) g)).
  set (PW := fun e : waiter => negb (same_path (fst (fst e)) g || within m (group_of (snd e)) g)).
  set (PI := fun e : item => negb (within m (group_of (snd e)) g)).
  set (Q := map (trip m) (filter P (without i (tasks m))) ++ map (wtrip m) (filter PW (awaiting m)) ++
            map (fun e => trip m (snd e)) (filter PI (items m))).
  assert (Pp : Permutation (filter P (tasks m)) (filter P (t :: without i (tasks m)))) by (apply Permutation_filter, without_perm, Hi).
  assert (F1 : filter (fun u => negb (within M (group_of u) g)) (without i (tasks m)) = filter P (without i (tasks m))).
  { apply filter_ext_in. intros u Hu. unfold P. rewrite Wo; [reflexivity | left; apply (in_without _ i), Hu]. }
  assert (F2 : filter (fun e => negb (same_path (fst (fst e)) g || within M (group_of (snd e)) g)) (awaiting m) = filter PW (awaiting m)).
  { apply filter_ext_in. intros e He. unfold PW. rewrite Wo; [reflexivity | right; left; apply in_map, He]. }
  assert (F3 : filter (fun e => negb (within M (group_of (snd e)) g)) (items m) = filter PI (items m)).
  { apply filter_ext_in. intros e He. unfold PI. rewrite Wo; [reflexivity | right; right; apply in_map, He]. }
  assert (Sp : same_path (fst (fst wn)) g = false) by (destruct (same_path _ g) eqn:E; [apply same_path_true in E; contradiction | reflexivity]).
  assert (EqT : forall l, (forall u, In u l -> in_machine m u) -> Forall2 triple_equiv (map (trip m) l) (map (trip M) l)).
  { intros l Hl. apply forall2_map_same. intros x Hx. split; [reflexivity | split; intro q; symmetry; apply (Et x q (Hl x Hx))]. }
  assert (EqW : forall l, incl l (awaiting m) -> Forall2 triple_equiv (map (wtrip m) l) (map (wtrip M) l)).
  { intros l Hl. apply forall2_map_same. intros x Hx. split; [reflexivity | split; intro q; symmetry; apply (Ew x q (Hl x Hx))]. }
  assert (EqI : forall l, incl l (items m) -> Forall2 triple_equiv (map (fun e => trip m (snd e)) l) (map (fun e => trip M (snd e)) l)).
  { intros l Hl. apply forall2_map_same. intros x Hx. split; [reflexivity | split; intro q; symmetry; apply (Et _ q); right; right; apply in_map, Hl, Hx]. }
  assert (O1 : Forall2 triple_equiv (map (trip m) (filter P (without i (tasks m)))) (map (trip M) (filter P (without i (tasks m))))).
  { apply EqT. intros u Hu. apply filter_In in Hu as [Hu _]. left. apply (in_without _ i), Hu. }
  assert (O2 : Forall2 triple_equiv (map (wtrip m) (filter PW (awaiting m))) (map (wtrip M) (filter PW (awaiting m)))).
  { apply EqW. intros e He. apply filter_In in He as [He _]. exact He. }
  assert (O3 : Forall2 triple_equiv (map (fun e => trip m (snd e)) (filter PI (items m))) (map (fun e => trip M (snd e)) (filter PI (items m)))).
  { apply EqI. intros e He. apply filter_In in He as [He _]. exact He. }
  assert (QI : forall x, In x Q -> In x (triples m)).
  { intros x Hx. rewrite triples_eq. apply in_app_iff in Hx as [Hx | Hx]; [| apply in_app_iff in Hx as [Hx | Hx]].
    + apply in_or_app. left. apply in_map_iff in Hx as (u & <- & Hu). apply filter_In in Hu as [Hu _]. apply in_map, (in_without _ i), Hu.
    + apply in_or_app. right. apply in_or_app. left. apply in_map_iff in Hx as (u & <- & Hu). apply filter_In in Hu as [Hu _]. apply in_map, Hu.
    + apply in_or_app. right. apply in_or_app. right. apply in_map_iff in Hx as (u & <- & Hu). apply filter_In in Hu as [Hu _].
      apply (in_map (fun e => trip m (snd e))), Hu. }
  destruct (within m (group_of t) g) eqn:Wt.
  - exists Q, []. split; [| split; [intros x [] | split; [intro D; discriminate | intros _]]].
    + unfold outside_triples. rewrite T, Aw, It. cbn [filter]. rewrite Ws, Ww, Sp. cbn [negb orb]. rewrite F1, F2, F3.
      repeat apply Forall2_app; assumption.
    + unfold outside_triples, Q. fold P PW PI. apply Permutation_app_tail. apply Permutation_map.
      simpl in Pp. unfold P at 2 in Pp. rewrite Wt in Pp. cbn [negb] in Pp. apply Permutation_sym, Pp.
  - exists (trip M s :: map (trip m) (filter P (without i (tasks m))) ++ wtrip M wn :: map (wtrip m) (filter PW (awaiting m)) ++
            map (fun e => trip m (snd e)) (filter PI (items m))), Q.
    split; [| split; [exact QI | split; [intros _; split | intro D; discriminate]]].
    + unfold outside_triples. rewrite T, Aw, It. cbn [filter]. rewrite Ws, Ww, Sp. cbn [negb orb map]. rewrite F1, F2, F3.
      apply Forall2_cons; [apply triple_equiv_refl |]. apply Forall2_app; [exact O1 |].
      apply Forall2_cons; [apply triple_equiv_refl | apply Forall2_app; assumption].
    + unfold outside_triples, Q. fold P PW PI. simpl in Pp. unfold P at 2 in Pp. rewrite Wt in Pp. cbn [negb] in Pp.
      rewrite app_comm_cons. apply Permutation_app_tail.
      change (trip m t :: map (trip m) (filter P (without i (tasks m)))) with (map (trip m) (t :: filter P (without i (tasks m)))).
      apply Permutation_map, Pp.
    + apply perm_skip. unfold Q. apply Permutation_sym, Permutation_middle.
Qed.

(* A task opens a group [n] under its own, its body inside [n] and its
   waiter where the task was: the regions around keep what they kept,
   the new region is inside the task's claim, and the new waiter and
   round are of the shapes the invariants give them. *)
Lemma extra_open m M i t s n k w kd :
  fresh m -> nth_error (tasks m) i = Some t ->
  tasks M = s :: without i (tasks m) -> awaiting M = (n, k, w) :: awaiting m -> items M = items m ->
  groups M = Group n (group_of t) kd [] [] None [] [] :: groups m ->
  (forall x, x <> n -> chain M x = chain m x) -> chain M n = n :: chain m (group_of t) ->
  (forall x, x <> n -> within M x n = false) ->
  (forall x, x <> n -> kind_of M x = kind_of m x) -> kind_of M n = kd ->
  (forall h, In h (groups m) -> gid h <> n) -> (forall u, in_machine m u -> group_of u <> n) ->
  (forall w0, In w0 (awaiting m) -> fst (fst w0) <> n) ->
  group_of s = n -> group_of w = group_of t ->
  (forall g', In (MainOf g') (stack s) -> g' = n) -> (forall g', In (MainOf g') (stack w) -> In (MainOf g') (stack t)) ->
  (forall u q, in_machine m u ->
     (task_claim from M u q <-> task_claim from m u q) /\ (task_claim beyond M u q <-> task_claim beyond m u q)) ->
  (forall w0 q, In w0 (awaiting m) ->
     (waiter_claim from M w0 q <-> waiter_claim from m w0 q) /\ (waiter_claim beyond M w0 q <-> waiter_claim beyond m w0 q)) ->
  (forall x, In x [trip M s; wtrip M (n, k, w)] ->
     (forall q, tfrom x q -> task_claim from m t q) /\ (forall q, tbeyond x q -> task_claim beyond m t q) /\
     (forall q, tfrom x q -> hole_at (ttask x) q = hole_at t q)) ->
  apart (map tfrom [trip M s; wtrip M (n, k, w)]) ->
  task_claim beyond m t n -> (forall x, In x [trip M s; wtrip M (n, k, w)] -> ~ tbeyond x n) ->
  (forall q, from n q -> task_claim from m t q) -> (forall q, beyond n q -> task_claim beyond m t q) ->
  (forall q, hole_at (region_task M (n, k, w)) q = hole_at t q) ->
  match kd with Frame | Try _ | Trial => place_of w = advance n | Round _ _ _ _ => n = 0 :: place_of w | _ => True end ->
  (forall q, kd <> Block q) ->
  (forall q key x s', kd = Round q key x s' ->
     stack s' = [MainOf n] /\ place_of s' = n /\ group_of s' = n /\ (exists o, open_of s' = (key, Some x) :: o) /\ task_fit s' /\
     open_of w = tl (open_of s')) ->
  (forall x, x <> n -> main_of M x = main_of m x) -> (forall x, x <> n -> ends_of M x = ends_of m x) -> main_of M n = None ->
  (forall fs g' rest, stack s = fs ++ MainOf g' :: rest -> backs fs -> body_level M g' (ret_place (place_of s) fs)) ->
  ret_ok t w -> (forall b, kd = Try b -> outermost (hole_keys w) = Some b) ->
  match kd with
  | Round _ _ _ _ => (forall r, k r = Ret r) /\ exists k0 q0 sc fo op pl st rest, stack w = Back k0 (Some q0) sc fo op pl st :: rest
  | _ => exists body k0, prog_of w = Attempt body k0
  end ->
  extra M.
Proof.
  intros ((PF & _) & Bd & RF & MA & WP & NB & RS & ELv & ML & HA & TK & WS) Hi T Aw It G Cho Chn Avd Ko Kn Gn Un Wn Gs Gw Ms Mw Et Ew HN AN Cb NCb Rf Rb Rh Wpl Nbk Rsk
         Mo Eo Mn Ls Rw Tk Wsk.
  assert (Fd : forall g', find_group m g' <> None -> g' <> n).
  { intros g' F E. destruct (find_group m g') as [h0 |] eqn:F0; [| contradiction]. apply find_group_some in F0 as [H0 E0].
    apply (Gn h0 H0). rewrite E0. exact E. }
  assert (Bo : forall g' p, g' <> n -> body_level M g' p = body_level m g' p) by (intros g' p0 H0; unfold body_level; rewrite Ko by exact H0; reflexivity).
  pose proof Bd as (_ & _ & _ & _ & _ & B6 & _).
  pose proof (nth_error_In _ _ Hi) as Ht. pose proof (proj1 (places_fresh_list m) PF) as (FL & _).
  assert (Gt : group_of t <> n) by (apply Un; left; exact Ht).
  assert (Wo : forall x a, x <> n -> within M x a = within m x a) by (intros x a Hx; unfold within; rewrite Cho by exact Hx; reflexivity).
  assert (Wn' : forall a, a <> n -> within M n a = within m (group_of t) a).
  { intros a Ha. unfold within. rewrite Chn. cbn [existsb]. destruct (same_path a n) eqn:E; [apply same_path_true in E; contradiction | reflexivity]. }
  set (N := [trip M s; wtrip M (n, k, w)]) in *.
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]].
  8: { apply (names_refine (triples m ++ region_triples m)); [exact HA |].
       intros b q Hb Bq. destruct (names_triples_cases M b Hb) as [(u & Hu & ->) | [(w0 & Hw0 & ->) | [(e & He & ->) | (w0 & Hw0 & Kw0 & ->)]]].
       - rewrite T in Hu. destruct Hu as [<- | Hu].
         + destruct (HN (trip M s) (or_introl eq_refl)) as (H1 & _ & H3). exists (trip m t).
           split; [apply names_task, Ht | split; [apply H1, Bq | apply H3, Bq]].
         + pose proof (in_without _ i _ Hu) as Hu'. cbn [tfrom trip snd fst ttask] in Bq |- *.
           apply (proj1 (proj1 (Et u q (or_introl Hu')))) in Bq.
           exists (trip m u). split; [apply names_task, Hu' | split; [exact Bq | reflexivity]].
       - rewrite Aw in Hw0. destruct Hw0 as [<- | Hw0].
         + destruct (HN (wtrip M (n, k, w)) (or_intror (or_introl eq_refl))) as (H1 & _ & H3). exists (trip m t).
           split; [apply names_task, Ht | split; [apply H1, Bq | apply H3, Bq]].
         + cbn [tfrom wtrip snd fst ttask] in Bq |- *. apply (proj1 (proj1 (Ew w0 q Hw0))) in Bq.
           exists (wtrip m w0). split; [apply names_waiter, Hw0 | auto].
       - rewrite It in He. cbn [tfrom trip snd fst ttask] in Bq |- *.
         apply (proj1 (proj1 (Et (snd e) q (or_intror (or_intror (in_map snd _ _ He)))))) in Bq.
         exists (trip m (snd e)). split; [apply names_item, He | auto].
       - rewrite Aw in Hw0. cbn [tfrom ttask fst snd] in Bq |- *. destruct Hw0 as [<- | Hw0].
         + exists (trip m t). cbn [fst] in Bq |- *. split; [apply names_task, Ht | split; [apply Rf, Bq | apply Rh]].
         + assert (Nw : fst (fst w0) <> n) by (apply Wn, Hw0). rewrite Ko in Kw0 by exact Nw.
           exists (region_task m w0, from (fst (fst w0)), beyond (fst (fst w0))). split; [apply names_region; assumption |].
           split; [exact Bq |]. unfold region_task. rewrite Ko by exact Nw. reflexivity. }
  8: { split.
       { intros g' k' u b Hw Kb. rewrite Aw in Hw. destruct Hw as [E0 | Hw].
         - injection E0 as <- <- <-. rewrite Kn in Kb. apply Tk, Kb.
         - assert (Nw : g' <> n) by (apply (Wn _ Hw)). rewrite Ko in Kb by exact Nw. apply (TK g' k' u b Hw Kb). }
       { intros g' k' u Hw. rewrite Aw in Hw. destruct Hw as [E0 | Hw].
         - injection E0 as <- <- <-. rewrite Kn. exact Wsk.
         - rewrite Ko by (apply (Wn _ Hw)). apply (WS g' k' u Hw). } }
  6: { intros g' Kg Mg. destruct (list_eq_dec Nat.eq_dec g' n) as [-> | Ng]; [rewrite Mn in Mg; contradiction |].
       rewrite Ko in Kg by exact Ng. rewrite Mo in Mg by exact Ng. rewrite Eo by exact Ng. apply (ELv g' Kg Mg). }
  6: { intros u fs g' rest Hu Su Bf.
       assert (Old : forall u0 fs1, in_machine m u0 -> stack u0 = fs1 ++ MainOf g' :: rest -> g' <> n).
       { intros u0 fs1 Hu0 S0. apply Fd, (B6 u0 g' Hu0). rewrite S0. apply in_or_app. right. left. reflexivity. }
       destruct Hu as [Hu | [Hu | Hu]].
       - rewrite T in Hu. destruct Hu as [<- | Hu]; [apply (Ls fs g' rest Su Bf) |].
         rewrite Bo by (apply (Old u fs); [left; apply (in_without _ i), Hu | exact Su]). apply (ML u fs g' rest (or_introl (in_without _ i _ Hu)) Su Bf).
       - rewrite Aw in Hu. cbn [map snd] in Hu. destruct Hu as [<- | Hu].
         + destruct (Rw fs g' rest Su Bf) as (fs0 & B0 & S0 & R0).
           rewrite Bo by (apply (Old t fs0 (or_introl Ht) S0)). apply (body_level_ret m g' t w fs fs0 R0), (ML t fs0 g' rest (or_introl Ht) S0 B0).
         + rewrite Bo by (apply (Old u fs); [right; left; exact Hu | exact Su]). apply (ML u fs g' rest (or_intror (or_introl Hu)) Su Bf).
       - rewrite It in Hu. rewrite Bo by (apply (Old u fs); [right; right; exact Hu | exact Su]). apply (ML u fs g' rest (or_intror (or_intror Hu)) Su Bf). }
  - intros w0 Hw0 Kw0. rewrite Aw in Hw0. destruct Hw0 as [<- | Hw0].
    + (* the new region: inside the task's claim *)
      cbn [fst] in Kw0 |- *.
      set (Q0 := map (trip m) (without i (tasks m)) ++ map (wtrip m) (awaiting m) ++ map (fun e => trip m (snd e)) (items m)).
      assert (P0 : Permutation (triples m) (trip m t :: Q0)).
      { rewrite triples_eq. unfold Q0. rewrite app_comm_cons. apply Permutation_app_tail.
        change (trip m t :: map (trip m) (without i (tasks m))) with (map (trip m) (t :: without i (tasks m))).
        apply Permutation_map, without_perm, Hi. }
      set (R := (region_task M (n, k, w), from n, beyond n)).
      assert (F0 : fresh_list ([R] ++ Q0) (groups m) (items m)).
      { apply (fresh_refine t (task_claim from m t) (task_claim beyond m t) Q0 [R] (groups m) (items m)).
        - apply (fresh_list_perm (triples m)); assumption.
        - intros x Hx. apply (triples_beyond_from m). apply (Permutation_in x (Permutation_sym P0)). right. exact Hx.
        - intro q. apply task_beyond_from.
        - intros x [<- | []]. split; [exact Rf | split; [exact Rb | intros q _; apply Rh]].
        - cbn. split; [intros b [] | exact Logic.I].
        - intros h1 H. left. exists h1. auto.
        - intros h1 c H Hc. left. exists h1. auto.
        - intros e1 He1. left. exists e1. auto. }
      assert (OT : Forall2 triple_equiv Q0 (outside_triples M n)).
      { unfold outside_triples. rewrite T, Aw, It. cbn [filter fst]. rewrite Gs.
        assert (Wnn : within M n n = true) by (unfold within; rewrite Chn; cbn [existsb]; rewrite same_path_refl; reflexivity).
        rewrite Wnn, ?same_path_refl. cbn [orb negb].
        rewrite filter_all; [rewrite filter_all; [rewrite filter_all |] |].
        - unfold Q0. repeat apply Forall2_app; apply forall2_map_same; intros x Hx; split; try reflexivity; split; intro q; symmetry.
          all: first [ apply (Et x q); left; apply (in_without _ i), Hx | apply (Et x q); right; left; apply in_map, Hx
                     | apply (Ew x q Hx) | apply (Et _ q); right; right; apply in_map, Hx ].
        - intros e He. rewrite Avd; [reflexivity | apply Un; right; right; apply in_map, He].
        - intros e He. rewrite Avd; [| apply Un; right; left; apply in_map, He].
          destruct (same_path (fst (fst e)) n) eqn:E; [apply same_path_true in E; exfalso; apply (Wn e He E) | reflexivity].
        - intros u Hu. rewrite Avd; [reflexivity | apply Un; left; apply (in_without _ i), Hu]. }
      apply (fresh_list_equiv (R :: Q0)); [constructor; [apply triple_equiv_refl | exact OT] |].
      rewrite G. cbn [filter gid].
      assert (Wnn : within M n n = true) by (unfold within; rewrite Chn; cbn [existsb]; rewrite same_path_refl; reflexivity).
      rewrite Wnn. cbn [negb].
      rewrite filter_all; [rewrite It, filter_all; [exact F0 |] |].
      * intros e He. rewrite Avd; [reflexivity | apply Un; right; right; apply in_map, He].
      * intros h1 H1. rewrite Avd; [reflexivity | apply Gn, H1].
    + (* a region around: as for any step *)
      pose proof (Wn w0 Hw0) as Ng. set (g := fst (fst w0)) in *.
      rewrite Ko in Kw0 by exact Ng.
      assert (Rt : region_task M w0 = region_task m w0) by (unfold region_task; rewrite Ko by exact Ng; reflexivity). rewrite Rt.
      pose proof (RF w0 Hw0 Kw0) as F0. fold g in F0.
      set (R := (region_task m w0, from g, beyond g)) in *.
      destruct (outside_open m M i t s (n, k, w) g T Aw It Hi Et Ew) as (L & Q & EL & QI & Hout & Hin).
      { intros u Hu. apply Wo, Un, Hu. }
      { rewrite Gs. apply Wn', Ng. }
      { cbn [snd]. rewrite Gw. apply Wo, Gt. }
      { cbn [fst]. intro E. apply Ng. symmetry. exact E. }
      assert (Fe : forall L', Permutation L' L -> forall G1 I1, fresh_list (R :: L') G1 I1 -> fresh_list (R :: outside_triples M g) G1 I1).
      { intros L' P G1 I1 F1. apply (fresh_list_equiv (R :: L)); [constructor; [apply triple_equiv_refl | exact EL] |].
        apply (fresh_list_perm (R :: L')); [apply perm_skip, P | exact F1]. }
      assert (Iq : filter (fun e => negb (within M (group_of (snd e)) g)) (items M) = filter (fun e => negb (within m (group_of (snd e)) g)) (items m)).
      { rewrite It. apply filter_ext_in. intros e He. rewrite Wo; [reflexivity | apply Un; right; right; apply in_map, He]. }
      assert (Go : forall h1, In h1 (groups m) -> within M (gid h1) g = within m (gid h1) g) by (intros h1 H1; apply Wo, Gn, H1).
      rewrite Iq. rewrite G. cbn [filter gid]. rewrite (Wn' g Ng).
      rewrite (filter_ext_in (fun h => negb (within M (gid h) g)) (fun h => negb (within m (gid h) g))) by (intros h1 H1; rewrite Go by exact H1; reflexivity).
      destruct (within m (group_of t) g) eqn:Wt; cbn [negb].
      * apply (Fe (outside_triples m g)); [apply Permutation_sym, Hin; reflexivity | exact F0].
      * destruct (Hout eq_refl) as (P0 & P1).
        apply (Fe (N ++ Q)); [apply Permutation_sym, P1 |].
        apply (fresh_list_perm (N ++ R :: Q)); [apply Permutation_sym, Permutation_middle |].
        apply (fresh_refine t (task_claim from m t) (task_claim beyond m t) (R :: Q) N (filter (fun h => negb (within m (gid h) g)) (groups m))
                 (filter (fun e => negb (within m (group_of (snd e)) g)) (items m))).
        -- apply (fresh_list_perm (R :: outside_triples m g)); [| exact F0].
           apply (Permutation_trans (perm_skip R P0)). apply perm_swap.
        -- intros x [<- | Hx]; [intro q; apply beyond_from | apply (triples_beyond_from m), QI, Hx].
        -- intro q. apply task_beyond_from.
        -- exact HN.
        -- exact AN.
        -- intros h1 [<- | H]; [right; split; [exact Cb | exact NCb] | left; exists h1; auto].
        -- intros h1 c [<- | H] Hc; [destruct Hc | left; exists h1; auto].
        -- intros e He. left. exists e. auto.
  - intros u g' Hu Mu. destruct Hu as [Hu | [Hu | Hu]].
    + rewrite T in Hu. destruct Hu as [<- | Hu].
      * rewrite Gs, (Ms g' Mu). unfold within. rewrite Chn. cbn [existsb]. rewrite same_path_refl. reflexivity.
      * rewrite Wo by (apply Un; left; apply (in_without _ i), Hu). apply (MA u g' (or_introl (in_without _ i _ Hu)) Mu).
    + rewrite Aw in Hu. cbn [map snd] in Hu. destruct Hu as [<- | Hu].
      * rewrite Gw, Wo by exact Gt. apply (MA t g' (or_introl Ht)), Mw, Mu.
      * rewrite Wo by (apply Un; right; left; exact Hu). apply (MA u g' (or_intror (or_introl Hu)) Mu).
    + rewrite It in Hu. rewrite Wo by (apply Un; right; right; exact Hu). apply (MA u g' (or_intror (or_intror Hu)) Mu).
  - intros g' k' u Hw. rewrite Aw in Hw. destruct Hw as [E | Hw].
    + injection E as <- <- <-. rewrite Kn. exact Wpl.
    + rewrite Ko by (apply (Wn _ Hw)). apply (WP g' k' u Hw).
  - intros w0 q Hw. rewrite Aw in Hw. destruct Hw as [<- | Hw].
    + cbn [fst]. rewrite Kn. apply Nbk.
    + rewrite Ko by (apply (Wn _ Hw)). apply (NB w0 q Hw).
  - intros h1 q key x s' H1 Kh. rewrite G in H1. destruct H1 as [<- | H1].
    + cbn [gid]. cbn [kind] in Kh. destruct (Rsk q key x s' Kh) as (A1 & A2 & A3 & A4 & A5 & A6).
      repeat (split; [assumption |]). intros k' u Hw. rewrite Aw in Hw. destruct Hw as [E0 | Hw].
      * injection E0 as _ <-. exact A6.
      * exfalso. apply (Wn _ Hw). reflexivity.
    + destruct (RS h1 q key x s' H1 Kh) as (A1 & A2 & A3 & A4 & A5 & A6).
      repeat (split; [assumption |]). intros k' u Hw. rewrite Aw in Hw. destruct Hw as [E0 | Hw].
      * exfalso. injection E0 as E0 _ _. apply (Gn h1 H1); symmetry; exact E0.
      * apply (A6 k' u Hw).
Qed.

(* A task replaced by tasks in its group, the groups as they were. *)
Lemma full_replace m i t ts :
  full m -> nth_error (tasks m) i = Some t ->
  (forall t', In t' ts -> group_of t' = group_of t) ->
  (forall t', In t' ts ->
     (forall q, task_claim from m t' q -> task_claim from m t q) /\
     (forall q, task_claim beyond m t' q -> task_claim beyond m t q) /\
     (forall q, task_claim from m t' q -> hole_at t' q = hole_at t q) /\
     terminal_shape t' /\ task_fit t') ->
  apart (map (task_claim from m) ts) ->
  (forall t', In t' ts -> try_opener (replace m i ts) t' ->
     (try_opener m t /\ block_of t' = block_of t) \/
     (exists b, stack t = [BlockOf b] /\ open_of t = [] /\ (forall r, prog_of t <> Ret r) /\ block_of t' = key_of b [])) ->
  (forall t' b, In t' ts -> stack t' = [BlockOf b] -> open_of t' = [] -> (forall r, prog_of t' <> Ret r) ->
     stack t = [BlockOf b] /\ open_of t = [] /\ forall r, prog_of t <> Ret r) ->
  (forall t', In t' ts ->
     (exists fs, backs fs /\ stack t' = fs ++ stack t) \/ (exists fs, backs fs /\ stack t = fs ++ stack t') \/
     (forall fr, In fr (stack t') -> nonbody fr)) ->
  (forall g, length (filter (has_main g) ts) <= length (filter (has_main g) [t])) ->
  (forall t', In t' ts -> forall g, In (MainOf g) (stack t') -> outermost (hole_keys t') = outermost (hole_keys t)) ->
  (forall t', In t' ts -> ret_ok t t') ->
  full (replace m i ts).
Proof.
  intros (I & F & Bd & X) Hi Gr HN AN Op Bl Sk Cn HK Rk.
  assert (G : groups (replace m i ts) = groups m) by reflexivity.
  assert (F1 : fresh_core (replace m i ts)).
  { apply (fresh_step m _ i t ts []); try assumption; try reflexivity.
    - split; [| split]; intro g; reflexivity.
    - intros h1 Hh1. exists h1. auto.
    - intro g. apply (sg_frame_of m _ G).
    - intros h1 c Hh1 Hc. left. exists h1. auto.
    - intros t' Ht'. rewrite app_nil_r in Ht'. apply HN, Ht'.
    - rewrite app_nil_r. exact AN.
    - intros e []. }
  split; [apply (inv_replace m i t); try assumption; apply openers_fresh, F1 |]. split; [exact F1 |]. split.
  { apply (bodied_step m (replace m i ts) i t ts Bd Hi eq_refl); [intro g; reflexivity | intros x a; apply (sg_within m (replace m i ts) eq_refl x a) | | exact Cn |
      intros e He; left; exact He | reflexivity | intros g H; exact H | intro g; reflexivity | exact HK].
    intros t' Ht'. split; [apply Gr, Ht' | apply Sk, Ht']. }
  apply (extra_step m _ i t ts []); try reflexivity; try (rewrite app_nil_r); try assumption.
  - split; [exact F | split; assumption].
  - split; [| split]; intro g; reflexivity.
  - intros h1 Hh1. exists h1. auto.
  - intro g. apply (sg_chain m _ G).
  - intros h1 c Hh1 Hc. left. exists h1. auto.
  - intros t' Ht'. destruct (HN t' Ht') as (H1 & H2 & H3 & _). auto.
  - intros e [].
  - intros t' Ht' g. apply (main_from t t' g), Sk, Ht'.
Qed.

(* A task gone on in place or to the next place. *)
Lemma full_moved m i t t' :
  full m -> nth_error (tasks m) i = Some t -> (forall r, prog_of t <> Ret r) ->
  stack t' = stack t -> open_of t' = open_of t -> group_of t' = group_of t -> stage_of t' = stage_of t ->
  (place_of t' = place_of t \/ place_of t' = advance (place_of t)) ->
  (terminal_stack (stack t) = true -> exists r, prog_of t' = Ret r) ->
  full (replace m i [t']).
Proof.
  intros Fm Hi NR S O Gr St Pl TR. pose proof (nth_error_In _ _ Hi) as Ht.
  destruct Fm as (I & (PF & TS & Fit & Un) & Bd & X).
  destruct (TS t (or_introl Ht)) as (Sh & _). pose proof (Fit t (or_introl Ht)) as Ft. pose proof Ft as (Np & _).
  assert (Rf : forall q, from (place_of t') q -> from (place_of t) q) by (destruct Pl as [-> | ->]; [auto | intro q; apply from_advance, Np]).
  assert (Rb : forall q, beyond (place_of t') q -> beyond (place_of t) q) by (destruct Pl as [-> | ->]; [auto | intro q; apply beyond_advance, Np]).
  apply (full_replace m i t [t']); [split; [assumption | split; [split; [| split; [| split]]; assumption | split; assumption]] | assumption | | | | | | | | |].
  - intros u [<- | []]. assumption.
  - intros u [<- | []]. split; [| split; [| split; [| split]]].
    + intro q. apply (claim_moved from m t t' q); assumption.
    + intro q. apply (claim_moved beyond m t t' q); assumption.
    + intros q _. apply hole_same; assumption.
    + apply (shape_moved t t'); assumption.
    + apply (fit_moved t t'); assumption.
  - simpl. split; [intros b [] | exact Logic.I].
  - intros u [<- | []] Ou. left. split; [| unfold block_of; rewrite O; reflexivity].
    destruct Pl as [Pl | Pl]; [| destruct Ou as (_ & _ & O3 & _); rewrite Pl in O3; destruct (place_of t); discriminate].
    apply (try_same_place m (replace m i [t']) t t'); try assumption.
    + intro g. apply (sg_frame_of m (replace m i [t']) eq_refl).
    + intro g. apply (sg_kind_of m (replace m i [t']) eq_refl).
    + rewrite O. reflexivity.
    + destruct Ou as (_ & _ & _ & O4 & _). rewrite S in O4. exact O4.
    + intros q H. apply (task_env from m (replace m i [t']) t' q) in H; [| split; [| split]; intro; reflexivity].
      apply (claim_moved from m t t' q); assumption.
  - intros u b [<- | []] S1 O1 NR1. rewrite <- S. rewrite <- O. auto.
  - intros u [<- | []]. left. exists []. split; [intros fr [] | exact S].
  - intro g. cbn [filter]. assert (E : has_main g t' = has_main g t) by (unfold has_main; rewrite S; reflexivity). rewrite E. destruct (has_main g t); apply le_n.
  - intros u [<- | []] g' _. unfold hole_keys. rewrite S, O. reflexivity.
  - intros u [<- | []]. apply ret_ok_moved; [exact S | exact Pl].
Qed.

(* ------------------------------------------------------------ the steps of a task *)

Lemma task_facts m t : full m -> In t (tasks m) -> terminal_shape t /\ task_fit t.
Proof.
  intros (_ & ((_ & TS & Fit & _) & _)) Ht. split; [apply (TS t (or_introl Ht)) | apply (Fit t (or_introl Ht))].
Qed.

Lemma terminal_k t q us k :
  terminal_shape t -> prog_of t = Ask (Ruled q us) k -> terminal_stack (stack t) = true -> k = fun r => Ret r.
Proof.
  intros Sh P Ts. destruct (terminal_prog t Sh Ts) as [(q' & us' & P') | (r & P')]; rewrite P in P'; [| discriminate].
  injection P'. intros; subst. reflexivity.
Qed.

Lemma live_stack t :
  terminal_shape t -> (forall q us k, prog_of t <> Ask (Ruled q us) k) -> (forall r, prog_of t <> Ret r) ->
  terminal_stack (stack t) = false.
Proof.
  intros Sh A R. destruct (terminal_stack (stack t)) eqn:Ts; [| reflexivity].
  destruct (terminal_prog t Sh Ts) as [(q & us & P) | (r & P)]; [exfalso; apply (A q us _ P) | exfalso; apply (R r P)].
Qed.

Lemma terminal_back k q sc fo op pl st fs : terminal_stack (Back k q sc fo op pl st :: fs) = false.
Proof. destruct fs; reflexivity. Qed.

Lemma outermost_cons x l : l <> [] -> outermost (x :: l) = outermost l.
Proof. destruct l; [contradiction | reflexivity]. Qed.

Lemma tight_of t : task_fit t -> (forall r, prog_of t <> Ret r) -> tight (place_of t) (stack t).
Proof. intros (_ & _ & _ & [F | (r & _ & _ & _ & _ & _ & _ & _ & E & _)] & _) NR; [exact F | exfalso; apply (NR r E)]. Qed.

Lemma existsb_backs g fs : backs fs -> existsb (fun fr => match fr with MainOf g' => same_path g' g | _ => false end) fs = false.
Proof.
  induction fs as [| f fs IH]; intro B; [reflexivity |]. simpl. destruct (B f (or_introl eq_refl)) as (k & q & sc & fo & op & pl & st & ->).
  apply IH. intros fr H. apply B. right. exact H.
Qed.

Lemma has_main_backs g t t' fs : backs fs -> stack t' = fs ++ stack t -> has_main g t' = has_main g t.
Proof. intros B S. unfold has_main. rewrite S, existsb_app, existsb_backs by exact B. reflexivity. Qed.

Lemma count_one g t t' : has_main g t' = has_main g t -> length (filter (has_main g) [t']) <= length (filter (has_main g) [t]).
Proof. intro E. cbn [filter]. rewrite E. destruct (has_main g t); apply le_n. Qed.

Lemma backs_one k q sc fo op pl st : backs [Back k q sc fo op pl st].
Proof. intros fr [<- | []]. exists k, q, sc, fo, op, pl, st. reflexivity. Qed.

Lemma no_task_shapes m i t :
  full m -> nth_error (tasks m) i = Some t -> full (replace m i []).
Proof.
  intros Fm Hi. apply (full_replace m i t []); try assumption.
  all: first [exact Logic.I | solve [intros g; apply Nat.le_0_l] | solve [intros u b Hin; destruct Hin] | solve [intros u []]].
Qed.

(* A question entered: its rule runs under the asker's place. *)
Lemma claim_entered reg m t t' k q sc fo op st Q :
  stack t' = Back k (Some q) sc fo op (place_of t) st :: stack t -> place_of t' = 0 :: place_of t -> (forall r, prog_of t <> Ret r) ->
  (forall Q, reg (0 :: place_of t) Q -> under (place_of t) Q) -> (forall Q, under (place_of t) Q -> reg (place_of t) Q) ->
  (forall Q, reg (advance (place_of t)) Q -> reg (place_of t) Q) ->
  task_claim reg m t' Q -> task_claim reg m t Q.
Proof.
  intros S Pl NR Rf Rd Ra. unfold task_claim. rewrite S, Pl, terminal_back. cbn [frames_claim].
  destruct (terminal_stack (stack t)) eqn:Ts.
  - intros [H | []]. assert (U : under (place_of t) Q) by (destruct (prog_of t'); [contradiction | apply Rf, H ..]).
    destruct (prog_of t) eqn:E; [exfalso; exact (NR _ eq_refl) | exact U ..].
  - intros [H | [H | H]].
    + left. assert (U : reg (place_of t) Q) by (destruct (prog_of t'); [contradiction | apply Rd, Rf, H ..]).
      destruct (prog_of t) eqn:E; [exfalso; exact (NR _ eq_refl) | exact U ..].
    + left. destruct (prog_of t) eqn:E; [exfalso; exact (NR _ eq_refl) | apply Ra, H ..].
    + right. apply (frames_mono reg reg m (stack t) (reg (advance (place_of t)))); auto.
Qed.

Lemma full_enter_plain m i t q us k v :
  full m -> nth_error (tasks m) i = Some t -> prog_of t = Ask (Ruled q us) k -> view_of (scope_of t) us = Some v ->
  full (replace m i [Task (rule q) (Back k (Some q) (scope_of t) (forces_of t) (open_of t) (place_of t) (stage_of t) :: stack t)
                          v (forces_of t) ((key_of q v, None) :: open_of t) (group_of t) (0 :: place_of t) (stage (declare q))]).
Proof.
  intros Fm Hi P V. pose proof (nth_error_In _ _ Hi) as Ht. destruct (task_facts m t Fm Ht) as (Sh & Ft).
  pose proof Ft as (F1 & F2 & F3 & F4 & F5 & F6 & F7).
  assert (NR : forall r, prog_of t <> Ret r) by (intros r E; rewrite P in E; discriminate).
  pose proof (tight_of t Ft NR) as Ti.
  assert (Blk : open_of t = [] -> exists b, stack t = [BlockOf b] /\ q = b /\ us = [] /\ v = []).
  { intro O. destruct (F3 O) as [(b & S) | (r & _ & _ & E & _)]; [| exfalso; apply (NR r E)].
    destruct Sh as (_ & S2 & _). destruct (S2 b S) as [E | (r & E)]; rewrite P in E; [| discriminate].
    injection E as -> -> _. exists b. split; [exact S | split; [reflexivity | split; [reflexivity |]]]. simpl in V. injection V as <-. reflexivity. }
  set (back := Back k (Some q) (scope_of t) (forces_of t) (open_of t) (place_of t) (stage_of t)).
  set (t' := Task (rule q) (back :: stack t) v (forces_of t) ((key_of q v, None) :: open_of t) (group_of t) (0 :: place_of t) (stage (declare q))).
  assert (Hole : forall Q, hole_at t' Q = hole_at t Q).
  { intro Q. apply hole_at_outer. destruct (open_of t) as [| o os] eqn:O.
    - destruct (Blk eq_refl) as (b & S & -> & -> & ->). unfold hole_keys at 2. rewrite O, S. reflexivity.
    - unfold hole_keys. rewrite O. simpl map. destruct (stack t) as [| [] [|]]; reflexivity. }
  apply (full_replace m i t [t']); try assumption.
  - intros u [<- | []]. reflexivity.
  - intros u [<- | []]. split; [| split; [| split; [| split]]].
    + intro Q. apply (claim_entered from m t t' k q (scope_of t) (forces_of t) (open_of t) (stage_of t)); try reflexivity; try assumption.
      * apply from_first_under.
      * intros Q' U. apply under_from; assumption.
      * intros Q' H. apply from_advance; assumption.
    + intro Q. apply (claim_entered beyond m t t' k q (scope_of t) (forces_of t) (open_of t) (stage_of t)); try reflexivity; try assumption.
      * intros Q' [H _]. apply from_first_under, H.
      * intros Q' U. apply under_beyond; assumption.
      * intros Q' H. apply beyond_advance; assumption.
    + intros Q _. apply Hole.
    + split; [| split]; cbn [stack t'].
      * intros q' a E. discriminate.
      * intros b E. discriminate.
      * intros fs k' q' sc' fo' op' pl' st' fr E Tf. destruct fs as [| f fs].
        -- simpl in E. pose proof (f_equal (fun l => match l with Back k0 _ _ _ _ _ _ :: _ => k0 | _ => k end) E) as Ek. simpl in Ek.
           pose proof (f_equal (@tl _) E) as Es. simpl in Es. subst k'.
           apply (terminal_k t q us k Sh P). rewrite Es. simpl. exact Tf.
        -- simpl in E. injection E as _ E. destruct Sh as (_ & _ & S3). apply (S3 fs k' q' sc' fo' op' pl' st' fr E Tf).
    + split; [discriminate |]. split.
      { intros k0 q0 sc0 fo0 op0 pl0 st0 [E | H]; [injection E; intros; subst; exact F1 | apply (F2 k0 q0 sc0 fo0 op0 pl0 st0 H)]. }
      split; [intro E; discriminate |]. split.
      { left. cbn [tight stack t' place_of]. split; [exists [0]; split; [discriminate | reflexivity] | apply tight_advance, Ti]. }
      split.
      { intros fs k0 sc0 fo0 op0 pl0 st0 rest E. destruct fs as [| f fs]; simpl in E; injection E as E1 E2; [discriminate |].
        apply (F5 fs k0 sc0 fo0 op0 pl0 st0 rest E2). }
      split.
      { intros fs k0 q0 sc0 fo0 pl0 st0 rest E. destruct fs as [| f fs]; simpl in E.
        - pose proof (f_equal (fun l => match l with Back _ _ _ _ op _ _ :: _ => op | _ => open_of t end) E) as O. simpl in O.
          pose proof (f_equal (@tl _) E) as Er. simpl in Er. subst rest. destruct (Blk O) as (b & S & _). exists b. exact S.
        - injection E as _ E. apply (F6 fs k0 q0 sc0 fo0 pl0 st0 rest E). }
      destruct F7 as (F7 & L1 & L2 & L3).
      cbn [follows stack t' open_of]. split; [split; [| exact F7] |].
      { intro N. simpl map. apply outermost_cons. destruct (open_of t); [contradiction | discriminate]. }
      split; [cbn [open_of stage_of t' at_stage]; symmetry; apply stage_key |]. split.
      * cbn [open_of place_of t' level]. destruct (open_of t) eqn:O; [| exact Logic.I]. intros _. simpl. simpl in L2. rewrite L2. reflexivity.
      * cbn [stack t']. constructor; [| exact L3]. split; assumption.
  - simpl. split; [intros b [] | exact Logic.I].
  - intros u [<- | []] (O1 & _). simpl in O1. destruct (open_of t) eqn:O; [| discriminate].
    destruct (Blk eq_refl) as (b & S & -> & -> & ->). right. exists b. split; [exact S | split; [reflexivity | split; [exact NR |]]].
    reflexivity.
  - intros u b [<- | []] S. discriminate.
  - intros u [<- | []]. left. exists [back]. split; [apply backs_one | reflexivity].
  - intro g. apply count_one. apply (has_main_backs g t t' [back]); [apply backs_one | reflexivity].
  - intros u [<- | []] g' Mg. rewrite (hole_keys_main t' g' Mg). pose proof Mg as Mg'. cbn [stack t'] in Mg'.
    destruct Mg' as [Mg' | Mg']; [unfold back in Mg'; discriminate |]. rewrite (hole_keys_main t g' Mg').
    cbn [open_of t' map fst]. apply outermost_cons. intro E0. destruct (open_of t) eqn:O0; [| discriminate].
    destruct (Blk eq_refl) as (b & S & _). rewrite S in Mg'. destruct Mg' as [Mg' | []]; discriminate.
  - intros u [<- | []]. apply (ret_ok_push t t' back); [reflexivity | intros g0; discriminate |].
    intro fs. cbn [ret_place back place_of t']. apply (ret_place_iter 1).
Qed.

Lemma moved_ok m t t' :
  terminal_shape t -> task_fit t -> (forall r, prog_of t <> Ret r) -> stack t' = stack t -> open_of t' = open_of t ->
  stage_of t' = stage_of t -> (place_of t' = place_of t \/ place_of t' = advance (place_of t)) -> (terminal_stack (stack t) = true -> exists r, prog_of t' = Ret r) ->
  (forall q, task_claim from m t' q -> task_claim from m t q) /\ (forall q, task_claim beyond m t' q -> task_claim beyond m t q) /\
  (forall q, task_claim from m t' q -> hole_at t' q = hole_at t q) /\ terminal_shape t' /\ task_fit t'.
Proof.
  intros Sh Ft NR S O St Pl TR. pose proof Ft as (Np & _).
  assert (Rf : forall q, from (place_of t') q -> from (place_of t) q) by (destruct Pl as [-> | ->]; [auto | intro q; apply from_advance, Np]).
  assert (Rb : forall q, beyond (place_of t') q -> beyond (place_of t) q) by (destruct Pl as [-> | ->]; [auto | intro q; apply beyond_advance, Np]).
  split; [| split; [| split; [| split]]].
  - intro q. apply (claim_moved from m t t' q); assumption.
  - intro q. apply (claim_moved beyond m t t' q); assumption.
  - intros q _. apply hole_same; assumption.
  - apply (shape_moved t t'); assumption.
  - apply (fit_moved t t'); assumption.
Qed.


Lemma claim_replace reg m i ts u q : task_claim reg (replace m i ts) u q <-> task_claim reg m u q.
Proof. apply task_env. split; [| split]; intro; reflexivity. Qed.

Lemma block_of_same t t' : open_of t' = open_of t -> block_of t' = block_of t.
Proof. intro O. unfold block_of. rewrite O. reflexivity. Qed.

Lemma full_put m i t p body k sc' fo' :
  full m -> nth_error (tasks m) i = Some t -> prog_of t = Put p body k ->
  full (replace m i [Task body (Back k None (scope_of t) (forces_of t) (open_of t) (place_of t) (stage_of t) :: stack t)
                          sc' fo' (open_of t) (group_of t) (place_of t) (stage_of t)]).
Proof.
  intros Fm Hi P. pose proof (nth_error_In _ _ Hi) as Ht. destruct (task_facts m t Fm Ht) as (Sh & Ft).
  pose proof Ft as (F1 & F2 & F3 & F4 & F5 & F6 & F7).
  assert (NR : forall r, prog_of t <> Ret r) by (intros r E; rewrite P in E; discriminate).
  assert (Ts : terminal_stack (stack t) = false) by (apply live_stack; [exact Sh | intros q us k' E; rewrite P in E; discriminate | exact NR]).
  pose proof (tight_of t Ft NR) as Ti.
  set (back := Back k None (scope_of t) (forces_of t) (open_of t) (place_of t) (stage_of t)).
  set (t' := Task body (back :: stack t) sc' fo' (open_of t) (group_of t) (place_of t) (stage_of t)).
  assert (Cl : forall reg Q, task_claim reg m t' Q -> task_claim reg m t Q).
  { intros reg Q. unfold task_claim, t', back. cbn [stack place_of prog_of]. rewrite terminal_back, Ts, P. cbn [frames_claim].
    intros [H | [H | H]]; [left; destruct body; first [contradiction | exact H] | left; exact H | right; exact H]. }
  apply (full_replace m i t [t']); try assumption.
  - intros u [<- | []]. reflexivity.
  - intros u [<- | []]. split; [| split; [| split; [| split]]].
    + apply Cl.
    + apply Cl.
    + intros Q _. unfold hole_at. rewrite (hole_keys_live t' (terminal_back _ _ _ _ _ _ _ _)), (hole_keys_live t Ts). reflexivity.
    + split; [| split].
      * intros q' a E. discriminate.
      * intros b E. discriminate.
      * intros fs k' q' sc0 fo0 op0 pl0 st0 fr E Tf. destruct fs as [| f fs]; simpl in E; [discriminate |].
        injection E as _ E. destruct Sh as (_ & _ & S3). apply (S3 fs k' q' sc0 fo0 op0 pl0 st0 fr E Tf).
    + split; [exact F1 |]. split.
      { intros k0 q0 sc0 fo0 op0 pl0 st0 [E | H]; [injection E; intros; subst; exact F1 | apply (F2 k0 q0 sc0 fo0 op0 pl0 st0 H)]. }
      split.
      { intro O. destruct (F3 O) as [(b & S) | (r & _ & _ & E & _)]; [rewrite S in Ts; discriminate | exfalso; apply (NR r E)]. }
      split; [left; exact Ti |]. split.
      { intros fs k0 sc0 fo0 op0 pl0 st0 rest E. destruct fs as [| f fs]; simpl in E; injection E as E1 E2.
        - subst rest. exact Ts.
        - apply (F5 fs k0 sc0 fo0 op0 pl0 st0 rest E2). }
      split.
      { intros fs k0 q0 sc0 fo0 pl0 st0 rest E. destruct fs as [| f fs]; simpl in E; [discriminate |].
        injection E as _ E. apply (F6 fs k0 q0 sc0 fo0 pl0 st0 rest E). }
      destruct F7 as (F7 & L1 & L2 & L3).
      split; [split; [reflexivity | exact F7] | split; [exact L1 | split; [exact L2 | constructor; [exact L1 | exact L3]]]].
  - simpl. split; [intros b [] | exact Logic.I].
  - intros u [<- | []] Ou. left. split; [| apply block_of_same; reflexivity].
    apply (try_same_place m (replace m i [t']) t t'); try reflexivity; try assumption.
    all: try (intro g; first [apply (sg_frame_of m (replace m i [t']) eq_refl) | apply (sg_kind_of m (replace m i [t']) eq_refl)]).
    intros q H. apply Cl, (claim_replace from m i [t']), H.
  - intros u b [<- | []] S. discriminate.
  - intros u [<- | []]. left. exists [back]. split; [apply backs_one | reflexivity].
  - intro g. apply count_one. apply (has_main_backs g t t' [back]); [apply backs_one | reflexivity].
  - intros u [<- | []] g' Mg. pose proof Mg as Mg'. cbn [stack t'] in Mg'.
    destruct Mg' as [Mg' | Mg']; [unfold back in Mg'; discriminate |]. rewrite (hole_keys_main t' g' Mg), (hole_keys_main t g' Mg').
    reflexivity.
  - intros u [<- | []]. apply (ret_ok_push t t' back); [reflexivity | intros g0; discriminate |].
    intro fs. exists 0. reflexivity.
Qed.

Lemma full_pop_none m i t r k sc fo op pl st rest :
  full m -> nth_error (tasks m) i = Some t -> prog_of t = Ret r -> stack t = Back k None sc fo op pl st :: rest ->
  full (replace m i [Task (k r) rest sc fo op (group_of t) (place_of t) st]).
Proof.
  intros Fm Hi P St. pose proof (nth_error_In _ _ Hi) as Ht. destruct (task_facts m t Fm Ht) as (Sh & Ft).
  pose proof Ft as (F1 & F2 & F3 & F4 & F5 & F6 & F7).
  assert (Tr : terminal_stack rest = false) by (apply (F5 [] k sc fo op pl st rest), St).
  destruct F7 as (F7 & L1 & L2 & L3). rewrite St in F7, L3. destruct F7 as (Eo & F7). apply Forall_cons_iff in L3 as [Lf Lr].
  set (t' := Task (k r) rest sc fo op (group_of t) (place_of t) st).
  assert (Cl : forall reg Q, task_claim reg m t' Q -> task_claim reg m t Q).
  { intros reg Q. unfold task_claim, t'. cbn [stack place_of prog_of]. rewrite St, terminal_back, Tr. cbn [frames_claim].
    intros [H | H]; right; [left; destruct (k r); first [contradiction | exact H] | right; exact H]. }
  apply (full_replace m i t [t']); try assumption.
  - intros u [<- | []]. reflexivity.
  - intros u [<- | []]. split; [| split; [| split; [| split]]].
    + apply Cl.
    + apply Cl.
    + intros Q _. unfold hole_at. rewrite (hole_keys_live t' Tr), (hole_keys_live t) by (rewrite St; apply terminal_back).
      cbn [open_of t']. rewrite Eo. reflexivity.
    + destruct Sh as (_ & _ & S3). split; [| split].
      * intros q' a E. cbn [stack t'] in E. rewrite E in Tr. discriminate.
      * intros b E. cbn [stack t'] in E. rewrite E in Tr. discriminate.
      * intros fs k' q' sc0 fo0 op0 pl0 st0 fr E Tf. apply (S3 (Back k None sc fo op pl st :: fs) k' q' sc0 fo0 op0 pl0 st0 fr); [| exact Tf].
        rewrite St. cbn [stack t'] in E. rewrite E. reflexivity.
    + split; [exact F1 |]. split.
      { intros k0 q0 sc0 fo0 op0 pl0 st0 H. apply (F2 k0 q0 sc0 fo0 op0 pl0 st0). rewrite St. right. exact H. }
      split.
      { cbn [open_of t']. intro O. rewrite O in Eo. destruct (F3 (eq_sym Eo)) as [(b & S) | (r' & fr & b & _ & S)];
          rewrite St in S; [discriminate |]. injection S as _ S. rewrite S in Tr. discriminate. }
      split.
      { left. destruct F4 as [F4 | (r' & k' & q' & sc' & fo' & op' & st' & rest' & _ & S & _)]; [rewrite St in F4; exact F4 |].
        rewrite St in S. discriminate. }
      split.
      { intros fs k0 sc0 fo0 op0 pl0 st0 rest0 E. apply (F5 (Back k None sc fo op pl st :: fs) k0 sc0 fo0 op0 pl0 st0 rest0).
        rewrite St. cbn [stack t'] in E. rewrite E. reflexivity. }
      split.
      { intros fs k0 q0 sc0 fo0 pl0 st0 rest0 E. apply (F6 (Back k None sc fo op pl st :: fs) k0 q0 sc0 fo0 pl0 st0 rest0).
        rewrite St. cbn [stack t'] in E. rewrite E. reflexivity. }
      split; [cbn [open_of stack t']; rewrite Eo; exact F7 |].
      split; [exact Lf | split; [cbn [open_of place_of t']; rewrite Eo; exact L2 | exact Lr]].
  - simpl. split; [intros b [] | exact Logic.I].
  - intros u [<- | []] Ou. left. split; [| apply block_of_same; cbn [open_of t']; exact Eo].
    apply (try_same_place m (replace m i [t']) t t'); try reflexivity; try exact Ou.
    all: try (intro g; first [apply (sg_frame_of m (replace m i [t']) eq_refl) | apply (sg_kind_of m (replace m i [t']) eq_refl)]).
    all: try (cbn [open_of t']; rewrite Eo; reflexivity).
    all: try (rewrite St; apply terminal_back).
    intros q' H. apply Cl, (claim_replace from m i [t']), H.
  - intros u b [<- | []] S. cbn [stack t'] in S. rewrite S in Tr. discriminate.
  - intros u [<- | []]. right. left. exists [Back k None sc fo op pl st]. split; [apply backs_one | exact St].
  - intro g. apply count_one. symmetry. apply (has_main_backs g t' t [Back k None sc fo op pl st]); [apply backs_one | exact St].
  - intros u [<- | []] g' Mg. rewrite (hole_keys_main t' g' Mg).
    assert (Mg' : In (MainOf g') (stack t)) by (rewrite St; right; exact Mg). rewrite (hole_keys_main t g' Mg').
    cbn [open_of t']. rewrite Eo. reflexivity.
  - intros u [<- | []]. apply (ret_ok_pop t t' (Back k None sc fo op pl st) St); [do 7 eexists; reflexivity |].
    intro fs. reflexivity.
Qed.

Lemma full_pop_some m i t r k q sc fo op pl st rest :
  full m -> nth_error (tasks m) i = Some t -> prog_of t = Ret r -> stack t = Back k (Some q) sc fo op pl st :: rest ->
  full (replace m i [Task (k (passed declare q r)) rest sc fo op (group_of t) (advance pl) st]).
Proof.
  intros Fm Hi P St. pose proof (nth_error_In _ _ Hi) as Ht. destruct (task_facts m t Fm Ht) as (Sh & Ft).
  pose proof Ft as (F1 & F2 & F3 & F4 & F5 & F6 & F7).
  set (t' := Task (k (passed declare q r)) rest sc fo op (group_of t) (advance pl) st).
  assert (Kt : terminal_stack rest = true -> exists r', prog_of t' = Ret r').
  { intro Tr. destruct (terminal_stack_cases rest Tr) as (fr & -> & Tf). destruct Sh as (_ & _ & S3).
    unfold t'. cbn [prog_of]. rewrite (S3 [] k q sc fo op pl st fr St Tf). exists (passed declare q r). reflexivity. }
  assert (Npl : pl <> []) by (apply (F2 k (Some q) sc fo op pl st); rewrite St; left; reflexivity).
  destruct F7 as (F7 & L1 & L2 & L3). rewrite St in F7, L3. destruct F7 as (Eo & F7). apply Forall_cons_iff in L3 as [[Lf1 Lf2] Lr].
  assert (Cl : forall reg Q, task_claim reg m t' Q -> task_claim reg m t Q).
  { intros reg Q. unfold task_claim, t'. cbn [stack place_of prog_of]. rewrite St, terminal_back. cbn [frames_claim].
    destruct (terminal_stack rest) eqn:Tr.
    - destruct (Kt eq_refl) as [r' E]. cbn [prog_of t'] in E. rewrite E. contradiction.
    - intros [H | H]; right; [left; destruct (k (passed declare q r)); first [contradiction | exact H] | right; exact H]. }
  apply (full_replace m i t [t']); try assumption.
  - intros u [<- | []]. reflexivity.
  - intros u [<- | []]. split; [| split; [| split; [| split]]].
    + apply Cl.
    + apply Cl.
    + intros Q H. destruct (terminal_stack rest) eqn:Tr.
      { destruct (Kt eq_refl) as [r' E]. unfold task_claim in H. rewrite E in H.
        destruct (terminal_stack (stack t')); [contradiction | destruct H as [[] | H]].
        cbn [stack t'] in H. destruct rest as [| [] [|]]; try discriminate; simpl in H; contradiction. }
      apply hole_at_outer. rewrite (hole_keys_live t' Tr), (hole_keys_live t) by (rewrite St; apply terminal_back).
      cbn [open_of t']. destruct op as [| o os] eqn:Eop.
      * destruct (F6 [] k q sc fo pl st rest St) as [b ->]. discriminate.
      * symmetry. apply Eo. discriminate.
    + destruct Sh as (_ & _ & S3). split; [| split].
      * intros q' a E. right. apply Kt. cbn [stack t'] in E. rewrite E. reflexivity.
      * intros b E. right. apply Kt. cbn [stack t'] in E. rewrite E. reflexivity.
      * intros fs k' q' sc0 fo0 op0 pl0 st0 fr E Tf. apply (S3 (Back k (Some q) sc fo op pl st :: fs) k' q' sc0 fo0 op0 pl0 st0 fr); [| exact Tf].
        rewrite St. cbn [stack t'] in E. rewrite E. reflexivity.
    + split; [destruct pl; discriminate |]. split.
      { intros k0 q0 sc0 fo0 op0 pl0 st0 H. apply (F2 k0 q0 sc0 fo0 op0 pl0 st0). rewrite St. right. exact H. }
      split.
      { cbn [open_of stack t']. intro O. subst op. left. apply (F6 [] k q sc fo pl st rest St). }
      split.
      { left. cbn [place_of stack t']. destruct F4 as [F4 | (r' & k' & q' & sc' & fo' & op' & st' & rest' & _ & S & F)].
        - rewrite St in F4. apply F4.
        - rewrite St in S. pose proof (f_equal (fun l => match l with Back _ _ _ _ _ p _ :: _ => p | _ => pl end) S) as Ep.
          pose proof (f_equal (@tl _) S) as Er. simpl in Ep, Er. rewrite Ep, Er. exact F. }
      split.
      { intros fs k0 sc0 fo0 op0 pl0 st0 rest0 E. apply (F5 (Back k (Some q) sc fo op pl st :: fs) k0 sc0 fo0 op0 pl0 st0 rest0).
        rewrite St. cbn [stack t'] in E. rewrite E. reflexivity. }
      split.
      { intros fs k0 q0 sc0 fo0 pl0 st0 rest0 E. apply (F6 (Back k (Some q) sc fo op pl st :: fs) k0 q0 sc0 fo0 pl0 st0 rest0).
        rewrite St. cbn [stack t'] in E. rewrite E. reflexivity. }
      split; [exact F7 | split; [exact Lf1 | split; [cbn [open_of place_of t']; apply (level_length op pl); [apply length_advance, Npl | exact Lf2] | exact Lr]]].
  - simpl. split; [intros b [] | exact Logic.I].
  - intros u [<- | []] (_ & _ & O3 & _). cbn [place_of t'] in O3. destruct pl; discriminate.
  - intros u b [<- | []] S O NR'. exfalso. destruct (Kt ltac:(cbn [stack t'] in S; rewrite S; reflexivity)) as [r' E]. apply (NR' r' E).
  - intros u [<- | []]. right. left. exists [Back k (Some q) sc fo op pl st]. split; [apply backs_one | exact St].
  - intro g. apply count_one. symmetry. apply (has_main_backs g t' t [Back k (Some q) sc fo op pl st]); [apply backs_one | exact St].
  - intros u [<- | []] g' Mg. rewrite (hole_keys_main t' g' Mg).
    assert (Mg' : In (MainOf g') (stack t)) by (rewrite St; right; exact Mg). rewrite (hole_keys_main t g' Mg').
    cbn [open_of t']. destruct op as [| o os] eqn:Eop.
    + destruct (F6 [] k q sc fo pl st rest St) as [b Eb]. exfalso. cbn [stack t'] in Mg. rewrite Eb in Mg. destruct Mg as [Mg | []]; discriminate.
    + symmetry. apply Eo. discriminate.
  - intros u [<- | []]. apply (ret_ok_pop t t' (Back k (Some q) sc fo op pl st) St); [do 7 eexists; reflexivity |].
    intro fs. reflexivity.
Qed.

Lemma full_check_now m i t q us a k :
  full m -> nth_error (tasks m) i = Some t -> prog_of t = Check q us a k ->
  full (replace m i [goes_on t k; Task (Ask (Ruled q us) (fun r => Ret r)) [CheckOf q a] (scope_of t) (forces_of t) (open_of t)
                                       (group_of t) (place_of t) (stage_of t)]).
Proof.
  intros Fm Hi P. pose proof (nth_error_In _ _ Hi) as Ht. destruct (task_facts m t Fm Ht) as (Sh & Ft).
  pose proof Ft as (F1 & F2 & F3 & F4 & F5 & F6 & F7).
  assert (NR : forall r, prog_of t <> Ret r) by (intros r E; rewrite P in E; discriminate).
  assert (Ts : terminal_stack (stack t) = false) by (apply live_stack; [exact Sh | intros q' us' k' E; rewrite P in E; discriminate | exact NR]).
  set (it := Task (Ask (Ruled q us) (fun r => Ret r)) [CheckOf q a] (scope_of t) (forces_of t) (open_of t) (group_of t) (place_of t) (stage_of t)).
  assert (TR : terminal_stack (stack t) = true -> exists r, prog_of (goes_on t k) = Ret r) by (rewrite Ts; discriminate).
  assert (Ci : forall reg Q, task_claim reg m it Q = under (place_of t) Q) by reflexivity.
  assert (Ut : forall reg Q, (forall Q, under (place_of t) Q -> reg (place_of t) Q) -> under (place_of t) Q -> task_claim reg m t Q).
  { intros reg Q R U. unfold task_claim. rewrite Ts, P. left. apply R, U. }
  apply (full_replace m i t [goes_on t k; it]); try assumption.
  - intros u [<- | [<- | []]]; reflexivity.
  - intros u [<- | [<- | []]].
    + apply moved_ok; try assumption; try reflexivity. right. reflexivity.
    + split; [| split; [| split; [| split]]].
      * intro Q. rewrite Ci. apply Ut. intros Q' U. apply under_from; assumption.
      * intro Q. rewrite Ci. apply Ut. intros Q' U. apply under_beyond; assumption.
      * intros Q _. unfold hole_at. rewrite (hole_keys_live t Ts). unfold hole_keys. cbn [open_of stack it].
        destruct (open_of t); reflexivity.
      * split; [| split].
        -- intros q' a' E. unfold it in E |- *. cbn [stack prog_of] in E |- *. injection E as <- <-. left. exists us. reflexivity.
        -- intros b E. discriminate.
        -- intros fs k' q' sc0 fo0 op0 pl0 st0 fr E. exfalso. unfold it in E. apply (app_two_single fs _ _ _ (eq_sym E)).
      * unfold it. cbn [place_of stack open_of]. split; [exact F1 |]. split; [intros k0 q0 sc0 fo0 op0 pl0 st0 [E | []]; discriminate |].
        split.
        { intro O. destruct (F3 O) as [(b & S) | (r & _ & _ & E & _)]; [rewrite S in Ts; discriminate | exfalso; apply (NR r E)]. }
        split; [left; exact Logic.I |]. split.
        { intros fs k0 sc0 fo0 op0 pl0 st0 rest E. symmetry in E. apply app_cons_single in E as (_ & E & _). discriminate. }
        split; [| split; [exact Logic.I | destruct F7 as (_ & L1 & L2 & _); split; [exact L1 | split; [exact L2 | constructor; [exact Logic.I | constructor]]]]].
        intros fs k0 q0 sc0 fo0 pl0 st0 rest E. symmetry in E. apply app_cons_single in E as (_ & E & _). discriminate.
  - simpl. split; [| split; [intros b [] | exact Logic.I]]. intros b [<- | []] Q H1 H2. rewrite Ci in H2.
    apply (claim_after m t (goes_on t k) Q); try reflexivity; try assumption.
    all: first [apply fit_nested, Ft | apply F2 | apply under_before_at; assumption].
  - intros u [<- | [<- | []]] (_ & _ & O3 & O4 & _).
    + cbn [place_of goes_on] in O3. destruct (place_of t); discriminate.
    + discriminate.
  - intros u b [<- | [<- | []]] S; [cbn [stack goes_on] in S; rewrite S in Ts |]; discriminate.
  - intros u [<- | [<- | []]].
    + left. exists []. split; [intros fr [] | reflexivity].
    + right. right. intros fr [<- | []]. exact Logic.I.
  - intro g. cbn [filter]. replace (has_main g it) with false by reflexivity.
    replace (has_main g (goes_on t k)) with (has_main g t) by reflexivity. destruct (has_main g t); simpl; lia.
  - intros u [<- | [<- | []]] g' Mg; [reflexivity | unfold it in Mg; destruct Mg as [Mg | []]; discriminate].
  - intros u [<- | [<- | []]]; [apply ret_ok_moved; [reflexivity | right; reflexivity] |].
    apply ret_ok_nomain. intros g' [Mg | []]. discriminate.
Qed.

Lemma check_later_fresh m i t q us a k :
  full m -> nth_error (tasks m) i = Some t -> prog_of t = Check q us a k ->
  fresh (with_items (replace m i [goes_on t k]) ((group_of t, stage (declare q),
           Task (Ask (Ruled q us) (fun r => Ret r)) [CheckOf q a] (scope_of t) (forces_of t) (open_of t) (group_of t) (place_of t) (stage_of t))
           :: items m)) /\
  placed (with_items (replace m i [goes_on t k]) ((group_of t, stage (declare q),
           Task (Ask (Ruled q us) (fun r => Ret r)) [CheckOf q a] (scope_of t) (forces_of t) (open_of t) (group_of t) (place_of t) (stage_of t))
           :: items m)).
Proof.
  intros Fm Hi P. pose proof (nth_error_In _ _ Hi) as Ht. destruct (task_facts m t Fm Ht) as (Sh & Ft).
  pose proof Ft as (F1 & F2 & F3 & F4 & F5 & F6 & F7).
  assert (NR : forall r, prog_of t <> Ret r) by (intros r E; rewrite P in E; discriminate).
  assert (Ts : terminal_stack (stack t) = false) by (apply live_stack; [exact Sh | intros q' us' k' E; rewrite P in E; discriminate | exact NR]).
  set (it := Task (Ask (Ruled q us) (fun r => Ret r)) [CheckOf q a] (scope_of t) (forces_of t) (open_of t) (group_of t) (place_of t) (stage_of t)).
  assert (TR : terminal_stack (stack t) = true -> exists r, prog_of (goes_on t k) = Ret r) by (rewrite Ts; discriminate).
  assert (Ci : forall reg Q, task_claim reg m it Q = under (place_of t) Q) by reflexivity.
  assert (Ut : forall reg Q, (forall Q, under (place_of t) Q -> reg (place_of t) Q) -> under (place_of t) Q -> task_claim reg m t Q).
  { intros reg Q R U. unfold task_claim. rewrite Ts, P. left. apply R, U. }
  set (e := (group_of t, stage (declare q), it)).
  set (m1 := with_items (replace m i [goes_on t k]) (e :: items m)).
  assert (Pt : task_claim from m t (place_of t)) by (apply claim_place; [exact Ts | exact NR | apply from_refl, F1]).
  assert (Ng : ~ task_claim from m (goes_on t k) (place_of t)).
  { apply (claim_after m t (goes_on t k)); try reflexivity; try assumption.
    all: first [apply fit_nested, Ft | apply F2 | apply before_at_refl, F1]. }
  assert (Ni : ~ task_claim from m it (place_of t)) by (rewrite Ci; exact (under_self (place_of t))).
  assert (HN : forall t', In t' ([goes_on t k] ++ map snd [e]) ->
     (forall q, task_claim from m t' q -> task_claim from m t q) /\
     (forall q, task_claim beyond m t' q -> task_claim beyond m t q) /\
     (forall q, task_claim from m t' q -> hole_at t' q = hole_at t q) /\
     terminal_shape t' /\ task_fit t').
  { simpl. intros u [<- | [<- | []]].
    + apply moved_ok; try assumption; try reflexivity. right. reflexivity.
    + split; [| split; [| split; [| split]]].
    * intro Q. rewrite Ci. apply Ut. intros Q' U. apply under_from; assumption.
    * intro Q. rewrite Ci. apply Ut. intros Q' U. apply under_beyond; assumption.
    * intros Q _. unfold hole_at. rewrite (hole_keys_live t Ts). unfold hole_keys. cbn [open_of stack it].
      destruct (open_of t); reflexivity.
    * split; [| split].
      -- intros q' a' E. unfold it in E |- *. cbn [stack prog_of] in E |- *. injection E as <- <-. left. exists us. reflexivity.
      -- intros b E. discriminate.
      -- intros fs k' q' sc0 fo0 op0 pl0 st0 fr E. exfalso. unfold it in E. apply (app_two_single fs _ _ _ (eq_sym E)).
    * unfold it. cbn [place_of stack open_of]. split; [exact F1 |]. split; [intros k0 q0 sc0 fo0 op0 pl0 st0 [E | []]; discriminate |].
      split.
      { intro O. destruct (F3 O) as [(b & S) | (r & _ & _ & E & _)]; [rewrite S in Ts; discriminate | exfalso; apply (NR r E)]. }
      split; [left; exact Logic.I |]. split.
      { intros fs k0 sc0 fo0 op0 pl0 st0 rest E. symmetry in E. apply app_cons_single in E as (_ & E & _). discriminate. }
      split; [| split; [exact Logic.I | destruct F7 as (_ & L1 & L2 & _); split; [exact L1 | split; [exact L2 | constructor; [exact Logic.I | constructor]]]]].
      intros fs k0 q0 sc0 fo0 pl0 st0 rest E. symmetry in E. apply app_cons_single in E as (_ & E & _). discriminate.
  }
  assert (AN : apart (map (task_claim from m) ([goes_on t k] ++ map snd [e]))).
  { cbn [map app snd e].
    simpl. split; [| split; [intros b [] | exact Logic.I]]. intros b [<- | []] Q H1 H2. rewrite Ci in H2.
    apply (claim_after m t (goes_on t k) Q); try reflexivity; try assumption.
    all: first [apply fit_nested, Ft | apply F2 | apply under_before_at; assumption].
  }
  pose proof Fm as ((W & _) & ((PF & _) & Bd & X)). pose proof W as (_ & N & O & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IA & OT & _).
  assert (F2c : fresh_core m1).
  { apply (fresh_step m m1 i t [goes_on t k] [e]); try reflexivity; try assumption.
    - apply Fm.
    - split; [| split]; intro g; reflexivity.
    - intros h1 Hh1. exists h1. auto.
    - intro g. apply (sg_frame_of m m1 eq_refl).
    - intros h1 c Hh1 Hc. left. exists h1. auto.
    - intros e1 [<- | []]. split; [exact Pt |]. simpl. intros u [<- | [<- | []]]; assumption.
    - intros u [<- | []] (_ & _ & O3 & _). cbn [place_of goes_on] in O3. destruct (place_of t); discriminate.
    - intros u b [<- | []] S. cbn [stack goes_on] in S. rewrite S in Ts. discriminate. }
  assert (Bm : bodied m1).
  { apply (bodied_step m m1 i t [goes_on t k] Bd Hi eq_refl); [intro g; reflexivity | intros x0 a0; apply (sg_within m m1 eq_refl x0 a0) | | | | reflexivity | intros g H; exact H |
      intro g; reflexivity | intros u [<- | []] g' _; reflexivity].
    - intros u [<- | []]. split; [reflexivity | left; exists []; split; [intros fr [] | reflexivity]].
    - intro g. apply count_one. reflexivity.
    - intros e1 [<- | He1]; [right | left; exact He1]. split; [exact (proj1 Bd t Ht) | exists q, a; reflexivity]. }
  assert (X1 : extra m1).
  { apply (extra_step m m1 i t [goes_on t k] [e]); try reflexivity; try assumption.
    - apply Fm.
    - split; [| split]; intro g; reflexivity.
    - intros h1 Hh1. exists h1. auto.
    - intro g. apply (sg_chain m m1 eq_refl).
    - intros u [<- | [<- | []]]; reflexivity.
    - intros h1 c Hh1 Hc. left. exists h1. auto.
    - intros u Hu. destruct (HN u Hu) as (H1 & H2 & H3 & _). auto.
    - intros e1 [<- | []]. split; [exact Pt |]. simpl. intros u [<- | [<- | []]]; assumption.
    - intros u [<- | [<- | []]] g' Mg; [exact Mg | destruct Mg as [Mg | []]; discriminate].
    - intros u [<- | [<- | []]]; [apply ret_ok_moved; [reflexivity | right; reflexivity] |].
      apply ret_ok_nomain. intros g' [Mg | []]. discriminate. }
  split; [split; [assumption | split; assumption] |].
  split; [exact N | split; [exact O | split; [apply openers_fresh, F2c | split; [| exact OT]]]].
  unfold items_apart. cbn [items m1 with_items map]. constructor; [| exact IA].
  intro Hin. apply in_map_iff in Hin as (e1 & E1 & He1). cbn [snd fst e it place_of] in E1. injection E1 as _ E1.
  apply (proj1 (proj2 (proj2 (proj2 (proj2 PF)))) (t, task_claim from m t) e1); [| exact He1 | rewrite E1; exact Pt].
  unfold claimants. apply in_or_app. left. apply (in_map (fun t => (t, task_claim from m t))), Ht.
Qed.


(* ------------------------------------------------------------ the induction *)

Local Abbreviation enabled := (enabled improve final whole cells_of shape_of rule declare).
Local Abbreviation step_task := (step_task improve final cells_of shape_of rule declare).
Local Abbreviation group_step := (group_step improve final whole cells_of shape_of rule declare).
Local Abbreviation reaches := (reaches improve final whole cells_of shape_of rule declare).
Local Abbreviation reached := (reached improve final whole cells_of shape_of rule declare).


Lemma conductor_layers_home blocks given answered : layers_on_way (conductor blocks given answered).
Proof.
  intros h f v Hin Hne Hf. destruct (conductor_group_cases blocks given answered h Hin) as [-> | (i & q & -> & _)];
    [contradiction | discriminate].
Qed.

Lemma reaches_snoc m m1 m2 : reaches m m1 -> In m2 (enabled m1) -> reaches m m2.
Proof.
  induction 1 as [m | m m0 m1 H0 H IH | m m0 m1 H0 H IH]; intro E.
  - apply (reaches_step _ _ _ _ _ _ m m2 m2 E), reaches_here.
  - apply (reaches_step _ _ _ _ _ _ m m0 m2 H0), IH, E.
  - apply (reaches_past _ _ _ _ _ _ m m0 m2 H0), IH, E.
Qed.

Lemma reached_past m m1 : reached m -> stepped improve final whole cells_of shape_of rule declare m m1 -> reached m1.
Proof.
  intros (b & g & a & Gv & H) E. exists b, g, a. split; [exact Gv |].
  clear Gv. induction H as [m | m m0 m2 H0 H IH | m m0 m2 H0 H IH].
  - apply (reaches_past _ _ _ _ _ _ m m1 m1 E), reaches_here.
  - apply (reaches_step _ _ _ _ _ _ m m0 m1 H0), IH, E.
  - apply (reaches_past _ _ _ _ _ _ m m0 m1 H0), IH, E.
Qed.

Lemma reached_step m m1 : reached m -> In m1 (enabled m) -> reached m1.
Proof. intros (b & g & a & Gv & H) E. exists b, g, a. split; [exact Gv |]. apply (reaches_snoc _ m); assumption. Qed.


(* ------------------------------------------------------------ steps still admitted *)

(* A conflict met by a step: the attempt it is in fails. Admitted: it
   needs `cleared`, the restoring of what a trial set aside (`sound`), and
   `resume`. *)
Lemma step_conflict m g why :
  reached m -> full m -> stepped improve final whole cells_of shape_of rule declare m (conflict m g why) -> full (conflict m g why).
Admitted.

(* A round whose rule answered what it assumed is kept as it answers.
   Admitted with `keep`: a join into the group around, `rehomed`, and
   `resume`. *)
Lemma step_round_kept m i t r g h v :
  reached m -> full m -> nth_error (tasks m) i = Some t -> prog_of t = Ret r -> hd_error (stack t) = Some (MainOf g) ->
  group_of t = g -> find_group m g = Some h ->
  stepped improve final whole cells_of shape_of rule declare m
    (keep improve shape_of (set_group (replace m i []) (Group (gid h) (up h) (kind h) (layer h) (made h) (Some r) (place_of t) (frozen h))) g v) ->
  full (keep improve shape_of (set_group (replace m i []) (Group (gid h) (up h) (kind h) (layer h) (made h) (Some r) (place_of t) (frozen h))) g v).
Admitted.

(* A block's question answers: the block leaves, its group kept into
   Root. Admitted with `keep`. *)
Lemma step_block_leaves m i t r b :
  reached m -> full m -> nth_error (tasks m) i = Some t -> prog_of t = Ret r -> hd_error (stack t) = Some (BlockOf b) ->
  up_of m (group_of t) = [] ->
  stepped improve final whole cells_of shape_of rule declare m (keep improve shape_of (with_verdicts (replace m i []) ((b, r) :: verdicts m)) (group_of t) 0) ->
  full (keep improve shape_of (with_verdicts (replace m i []) ((b, r) :: verdicts m)) (group_of t) 0).
Admitted.



Lemma under_tl p q : p <> [] -> under p q -> under (tl p) q.
Proof.
  destruct p as [| h r]; [contradiction |]. intros _ (x & Nx & ->). exists (x ++ [h]).
  split; [destruct x; discriminate | rewrite <- app_assoc; reflexivity].
Qed.

(* A question that assumes something of itself opens its round: the rule
   runs in the new group under the asker's place, and the waiter answers
   the asker, claiming what the asker's frames claim once it has answered.
   Both claim inside the asker's claim and apart; the group is named
   under the asker's place. *)
Lemma step_round_opens m i t q us k v x :
  reached m -> full m -> nth_error (tasks m) i = Some t -> prog_of t = Ask (Ruled q us) k ->
  view_of (scope_of t) us = Some v -> find (open_of t) (key_of q v) = None -> assumed (declare q) = Some x ->
  full (enter_rule rule declare m i t q us k).
Proof.
  intros _ Fm Hi P V Fd As. pose proof (nth_error_In _ _ Hi) as Ht. destruct (task_facts m t Fm Ht) as (Sh & Ft).
  pose proof Fm as (_ & Fx). pose proof Ft as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & L1 & L2 & L3).
  assert (NR : forall r, prog_of t <> Ret r) by (intros r E; rewrite P in E; discriminate).
  pose proof (tight_of t Ft NR) as Ti.
  assert (Blk : open_of t = [] -> exists b, stack t = [BlockOf b] /\ q = b /\ us = [] /\ v = []).
  { intro O0. destruct (F3 O0) as [(b & S) | (r & _ & _ & E & _)]; [| exfalso; apply (NR r E)].
    destruct Sh as (_ & S2 & _). destruct (S2 b S) as [E | (r & E)]; rewrite P in E; [| discriminate].
    injection E as -> -> _. exists b. split; [exact S | split; [reflexivity | split; [reflexivity |]]]. simpl in V. injection V as <-. reflexivity. }
  destruct Fm as (I & Fc & Bd & _). pose proof Fc as (PF & TS & Fit & Un).
  pose proof I as ((T & N & O & B & F & W1 & W2 & W3 & W4 & (I1 & I2) & A1 & A2 & A3 & OA & IA & OT & C) & Lw & Xr & Xi & Xb).
  destruct Bd as (B1 & B2 & B3 & B4 & B5 & B6 & B7).
  assert (Tt : try_fresh m) by (apply places_fresh_list in PF; apply PF).
  set (p := place_of t) in *. set (g := group_of t) in *. set (n := 0 :: p). set (key := key_of q v).
  set (back := Back k (Some q) (scope_of t) (forces_of t) (open_of t) p (stage_of t)).
  set (s := Task (rule q) [MainOf n] v (forces_of t) ((key, Some x) :: open_of t) n n (stage (declare q))).
  set (kd := Round q key x s).
  set (w := Task (Ret (Ok 0)) (back :: stack t) (scope_of t) (forces_of t) (open_of t) g p (stage_of t)).
  assert (E : enter_rule rule declare m i t q us k =
              Machine (s :: without i (tasks m)) (Group n g kd [] [] None [] [] :: groups m)
                      ((n, fun r => Ret r, w) :: awaiting m) (items m) (aside m) (verdicts m) (said m) (steps m))
    by (unfold enter_rule; rewrite V; cbv zeta; rewrite Fd, As; reflexivity).
  rewrite E. clear E.
  set (M := Machine (s :: without i (tasks m)) (Group n g kd [] [] None [] [] :: groups m)
                    ((n, fun r => Ret r, w) :: awaiting m) (items m) (aside m) (verdicts m) (said m) (steps m)).
  assert (G : groups M = Group n g kd [] [] None [] [] :: groups m) by reflexivity.
  assert (Un0 : under p n) by (exists [0]; split; [discriminate | reflexivity]).
  (* the asker's claim, at its place or under it *)
  assert (Ut : forall reg q0, (forall q0, under p q0 -> reg p q0) -> under p q0 -> task_claim reg m t q0).
  { intros reg q0 R U. unfold task_claim. destruct (terminal_stack (stack t)); rewrite P; [exact U | left; apply R, U]. }
  assert (Cb : task_claim beyond m t n) by (apply Ut; [intros q0 U; apply under_beyond; assumption | exact Un0]).
  assert (Fn : find_group m n = None).
  { destruct (find_group m n) as [h |] eqn:Fh; [exfalso | reflexivity]. apply find_group_some in Fh as [Hh Eh].
    destruct PF as (_ & PB & _). apply (PB (t, task_claim beyond m t) h); [| exact Hh |].
    - unfold claimants. apply in_or_app. left. apply (in_map (fun t => (t, task_claim beyond m t))), Ht.
    - simpl. rewrite Eh. exact Cb. }
  assert (Fg : find_group m g <> None) by (apply I1, Ht).
  assert (Old : forall x, find_group m x <> None -> x <> n) by (apply (ag_found_old m n Fn)).
  assert (Fo : forall x, x <> n -> find_group M x = find_group m x) by (apply (ag_find_old m M n g kd G)).
  assert (Ko : forall x, x <> n -> kind_of M x = kind_of m x) by (intros x0 Hx; unfold kind_of; rewrite Fo by exact Hx; reflexivity).
  assert (Mo : forall x, x <> n -> main_of M x = main_of m x) by (intros x0 Hx; unfold main_of; rewrite Fo by exact Hx; reflexivity).
  assert (Eo : forall x, x <> n -> ends_of M x = ends_of m x) by (intros x0 Hx; unfold ends_of; rewrite Fo by exact Hx; reflexivity).
  assert (Kn : kind_of M n = kd) by (apply (ag_kind_of_new m M n g kd G)).
  assert (Fm' : forall x, find_group m x <> None -> find_group M x <> None) by (apply (ag_found_mono m M n g kd G)).
  assert (Lv : forall u g', in_machine m u -> In (MainOf g') (stack u) -> kind_of M g' = kind_of m g')
    by (intros u g' Hu H; apply Ko, Old, (B6 u g' Hu H)).
  assert (Et : forall u q0, in_machine m u ->
             (task_claim from M u q0 <-> task_claim from m u q0) /\ (task_claim beyond M u q0 <-> task_claim beyond m u q0))
    by (intros u q0 Hu; split; apply task_env_on; intros g' H; apply (Lv u g' Hu H)).
  assert (Ew : forall w0 q0, In w0 (awaiting m) ->
             (waiter_claim from M w0 q0 <-> waiter_claim from m w0 q0) /\ (waiter_claim beyond M w0 q0 <-> waiter_claim beyond m w0 q0)).
  { intros w0 q0 Hw. assert (Hn : fst (fst w0) <> n) by (apply Old, W3, Hw).
    assert (Hu : in_machine m (snd w0)) by (right; left; apply in_map, Hw).
    split; (apply waiter_env_on; [apply Ko, Hn | apply Mo, Hn | apply Eo, Hn | intros g' H; apply (Lv _ g' Hu H)]). }
  assert (Lt : forall g', In (MainOf g') (back :: stack t) -> kind_of M g' = kind_of m g')
    by (intros g' [H | H]; [discriminate | apply (Lv t g' (or_introl Ht) H)]).
  assert (Af : at_end M n = false) by (unfold at_end; rewrite Kn; reflexivity).
  assert (Cs : forall reg q0, task_claim reg M s q0 -> reg n q0).
  { intros reg q0. unfold task_claim, s. cbn [stack terminal_stack terminal frames_claim prog_of place_of]. rewrite Af.
    intros [H | []]. destruct (rule q); first [contradiction | exact H]. }
  assert (Cw : forall reg q0, waiter_claim reg M (n, fun r => Ret r, w) q0 ->
             terminal_stack (stack t) = false /\ (reg (advance p) q0 \/ frames_claim reg m (stack t) (reg (advance p)) q0)).
  { intros reg q0 H. unfold waiter_claim in H. rewrite Kn in H. cbn beta iota in H. destruct H as [[] | H].
    apply (frames_env_on reg m M (back :: stack t) _ q0 Lt) in H. unfold back in H. cbn [frames_claim] in H.
    destruct (terminal_stack (stack t)); [contradiction | split; [reflexivity | exact H]]. }
  assert (Wt : forall reg q0, (forall q0, reg (advance p) q0 -> reg p q0) -> waiter_claim reg M (n, fun r => Ret r, w) q0 ->
             task_claim reg m t q0).
  { intros reg q0 R H. destruct (Cw reg q0 H) as [Tst [H' | H']]; unfold task_claim; rewrite Tst; [left; rewrite P; apply R, H' | right].
    apply (frames_mono reg reg m (stack t) (reg (advance p))); auto. }
  assert (Hole : forall Q, hole_at s Q = hole_at t Q).
  { intro Q. apply hole_at_outer. destruct (open_of t) as [| o os] eqn:O0.
    - destruct (Blk eq_refl) as (b & S & -> & -> & ->). unfold hole_keys at 2. rewrite O0, S. reflexivity.
    - unfold hole_keys, s. cbn [open_of stack]. rewrite O0. simpl map. destruct (stack t) as [| [] [|]]; reflexivity. }
  assert (HN : forall y, In y (map (trip M) [s] ++ map (wtrip M) [(n, fun r => Ret r, w)]) ->
             (forall q0, tfrom y q0 -> task_claim from m t q0) /\ (forall q0, tbeyond y q0 -> task_claim beyond m t q0) /\
             (forall q0, tfrom y q0 -> hole_at (ttask y) q0 = hole_at t q0)).
  { intros y [<- | [<- | []]]; cbn [tfrom tbeyond ttask trip wtrip fst snd].
    - split; [| split].
      + intros q0 H. apply Cs in H. apply Ut; [intros q1 U; apply under_from; assumption | apply from_first_under, H].
      + intros q0 H. apply Cs in H. apply Ut; [intros q1 U; apply under_beyond; assumption | apply from_first_under, H].
      + intros q0 _. apply Hole.
    - split; [| split].
      + intros q0 H. apply (Wt from); [intros q1; apply from_advance, F1 | exact H].
      + intros q0 H. apply (Wt beyond); [intros q1; apply beyond_advance, F1 | exact H].
      + intros q0 H. destruct (Cw from q0 H) as [Tst _]. unfold hole_at.
        rewrite (hole_keys_live w (terminal_back _ _ _ _ _ _ _ _)), (hole_keys_live t Tst). reflexivity. }
  assert (AN : apart (map tfrom (map (trip M) [s] ++ map (wtrip M) [(n, fun r => Ret r, w)]))).
  { cbn [map app tfrom trip wtrip fst snd apart]. split; [| split; [intros b0 [] | exact Logic.I]].
    intros b0 [<- | []] q0 Hs Hw. apply Cs, from_first_under in Hs. destruct (Cw from q0 Hw) as [_ [H | H]].
    - apply (under_advance_apart p q0 F1 Hs H).
    - apply (frames_under m (stack t) p (from (advance p)) q0 Ti F2 (under_tl p q0 F1 Hs) (under_advance_apart p q0 F1 Hs) H). }
  assert (HG : forall h1, In h1 (groups M) -> (exists h, In h (groups m) /\ gid h = gid h1) \/
             (task_claim beyond m t (gid h1) /\
              forall y, In y (map (trip M) [s] ++ map (wtrip M) [(n, fun r => Ret r, w)]) -> ~ tbeyond y (gid h1))).
  { intros h1 [<- | Hh1]; [right | left; exists h1; auto]. cbn [gid]. split; [exact Cb |].
    intros y [<- | [<- | []]]; cbn [tbeyond trip wtrip snd]; intro H.
    - apply Cs in H. destruct H as [_ H]. apply H. reflexivity.
    - destruct (Cw beyond n H) as [_ [[H' _] | H']]; [apply (under_advance_apart p n F1 Un0 H') |].
      apply (frames_mono beyond from m (stack t) (beyond (advance p)) (from (advance p))) in H'; [| apply beyond_from | apply beyond_from].
      apply (frames_under m (stack t) p (from (advance p)) n Ti F2 (under_tl p n F1 Un0) (under_advance_apart p n F1 Un0) H'). }
  assert (HM : forall h1 c, In h1 (groups M) -> In c (made h1) -> exists h, In h (groups m) /\ In c (made h))
    by (intros h1 c [<- | Hh1] Hc; [destruct Hc | exists h1; auto]).
  assert (HF : forall u, In u ([s] ++ map snd [(n, fun r => Ret r, w)]) -> terminal_shape u /\ task_fit u).
  { intros u [<- | [<- | []]].
    - split.
      + split; [| split]; [intros q0 a Ea | intros b Ea | intros fs k' q' sc' fo' op' pl' st' fr Ea]; unfold s in Ea; cbn [stack] in Ea;
          [discriminate | discriminate |]. exfalso. apply (app_two_single fs _ _ _ (eq_sym Ea)).
      + unfold task_fit, s. cbn [place_of stack open_of stage_of].
        split; [discriminate |]. split; [intros k0 q0 sc0 fo0 op0 pl0 st0 [Ea | []]; discriminate |].
        split; [intro O0; discriminate |]. split; [left; exact Logic.I |].
        split; [intros fs k0 sc0 fo0 op0 pl0 st0 rest Ea; symmetry in Ea; apply app_cons_single in Ea as (_ & Ea & _); discriminate |].
        split; [intros fs k0 q0 sc0 fo0 pl0 st0 rest Ea; symmetry in Ea; apply app_cons_single in Ea as (_ & Ea & _); discriminate |].
        split; [exact Logic.I |]. split; [cbn [at_stage]; symmetry; apply stage_key |].
        split; [| constructor; [exact Logic.I | constructor]].
        cbn [level]. destruct (open_of t) eqn:O0; [| exact Logic.I]. intros _. unfold n. simpl in L2 |- *. lia.
    - split.
      + split; [| split]; [intros q0 a Ea; unfold w, back in Ea; discriminate | intros b Ea; unfold w, back in Ea; discriminate |].
        intros fs k' q' sc0 fo0 op0 pl0 st0 fr Ea Tf. unfold w in Ea. cbn [stack] in Ea. destruct fs as [| f fs].
        * simpl in Ea. pose proof (f_equal (fun l => match l with Back k0 _ _ _ _ _ _ :: _ => k0 | _ => k end) Ea) as Ek. simpl in Ek.
          pose proof (f_equal (@tl _) Ea) as Es. simpl in Es. subst k'.
          apply (terminal_k t q us k Sh P). rewrite Es. simpl. exact Tf.
        * simpl in Ea. injection Ea as _ Ea. destruct Sh as (_ & _ & S3). apply (S3 fs k' q' sc0 fo0 op0 pl0 st0 fr Ea Tf).
      + unfold task_fit, w. cbn [place_of stack open_of stage_of prog_of]. split; [exact F1 |]. split.
        { intros k0 q0 sc0 fo0 op0 pl0 st0 [E | H]; [injection E; intros; subst; exact F1 | apply (F2 k0 q0 sc0 fo0 op0 pl0 st0 H)]. }
        split.
        { intro O0. right. destruct (Blk O0) as (b & S & _). exists (Ok 0), back, b. rewrite S. auto. }
        split; [right; exists (Ok 0), k, q, (scope_of t), (forces_of t), (open_of t), (stage_of t), (stack t);
                split; [reflexivity | split; [reflexivity | apply tight_advance, Ti]] |].
        split.
        { intros fs k0 sc0 fo0 op0 pl0 st0 rest E. destruct fs as [| f fs]; simpl in E; injection E as E1 E2; [discriminate |].
          apply (F5 fs k0 sc0 fo0 op0 pl0 st0 rest E2). }
        split.
        { intros fs k0 q0 sc0 fo0 pl0 st0 rest E. destruct fs as [| f fs]; simpl in E.
          - pose proof (f_equal (fun l => match l with Back _ _ _ _ op _ _ :: _ => op | _ => open_of t end) E) as O0. simpl in O0.
            pose proof (f_equal (@tl _) E) as Er. simpl in Er. subst rest. destruct (Blk O0) as (b & S & _). exists b. exact S.
          - injection E as _ E. apply (F6 fs k0 q0 sc0 fo0 pl0 st0 rest E). }
        split; [split; [reflexivity | exact F7] |]. split; [exact L1 | split; [exact L2 | constructor; [split; assumption | exact L3]]]. }
  assert (Th : through M n = true) by (unfold through; rewrite Kn; reflexivity).
  assert (TF1 : try_fresh M).
  { intros u h Hu Ou Hh. destruct Hu as [<- | Hu].
    - destruct Hh as [<- | Hh]; [cbn [kind]; discriminate |].
      destruct Ou as (O1 & _). unfold s in O1. cbn [open_of length] in O1. destruct (open_of t) eqn:O0; [| discriminate].
      destruct (Blk eq_refl) as (b & S & -> & -> & ->). unfold s, block_of. cbn [open_of]. try rewrite O0.
      apply (Un t b h Ht S O0 NR Hh).
    - pose proof (in_without _ i _ Hu) as Hu'. assert (Gu : group_of u <> n) by (apply Old, I1, Hu').
      destruct Hh as [<- | Hh]; [cbn [kind]; discriminate |]. apply (Tt u h Hu'); [| exact Hh].
      destruct Ou as (O1 & O2 & O3 & O4 & O5). split; [exact O1 | split; [| split; [exact O3 | split; [exact O4 |]]]].
      + rewrite (ag_frame_of_old m M n g kd T Fn G _ Gu) in O2. unfold is_block in O2 |- *. rewrite Ko in O2; [exact O2 |].
        pose proof (frame_of_in m (group_of u)) as Hf. unfold chain in Hf. apply (ag_climb_avoids m M n g kd T Fn G _ _ Gu _ Hf).
      + apply (Et u _ (or_introl Hu')), O5. }
  assert (Un1 : unopened M).
  { intros u b h Hu Su Ou NRu Hh. destruct Hu as [<- | Hu]; [unfold s in Su; discriminate |].
    pose proof (in_without _ i _ Hu) as Hu'. destruct Hh as [<- | Hh]; [cbn [kind]; discriminate | apply (Un u b h Hu' Su Ou NRu Hh)]. }
  assert (Fc1 : fresh_core M) by (apply (fresh_open m M i t [s] [(n, fun r => Ret r, w)]); try assumption; reflexivity).
  assert (Bd1 : bodied M).
  { split; [| split; [| split; [| split; [| split; [| split]]]]].
    - intros u [<- | Hu]; [discriminate | apply B1, (in_without _ i), Hu].
    - intros u g' [<- | Hu] Mu.
      + apply has_main_in in Mu. destruct Mu as [Mu | []]. injection Mu as <-. apply within_iff, chain_head.
      + pose proof (in_without _ i _ Hu) as Hu'. unfold within.
        rewrite (ag_chain_old m M n g kd T Fn G) by (intro E; apply (I1 _ Hu'); rewrite E; exact Fn). apply B2; [exact Hu' | exact Mu].
    - intro g'. change (length (filter (has_main g') (s :: without i (tasks m))) <= 1). cbn [filter].
      destruct (has_main g' s) eqn:Hs.
      + apply has_main_in in Hs. destruct Hs as [Hs | []]. injection Hs as <-.
        rewrite filter_none; [simpl; lia |]. intros u Hu. destruct (has_main n u) eqn:Hm; [| reflexivity]. exfalso.
        apply has_main_in in Hm. apply (B6 u n (or_introl (in_without _ i _ Hu)) Hm). exact Fn.
      + pose proof (Permutation_length (Permutation_filter (has_main g') _ _ (without_perm _ i t Hi))) as Pl.
        pose proof (B3 g') as B3g. cbn [filter] in Pl. destruct (has_main g' t); simpl in Pl; lia.
    - intros u b [<- | Hu] Bu; [destruct Bu as [Bu | []]; discriminate |].
      apply (B4 u b (in_without _ i _ Hu) Bu).
    - exact B5.
    - intros u g' Hu Mu. destruct Hu as [[<- | Hu] | [[<- | Hu] | Hu]].
      + destruct Mu as [Mu | []]. injection Mu as <-. rewrite (ag_find_new m M n g kd G). discriminate.
      + apply Fm', (B6 u g'); [left; apply (in_without _ i), Hu | exact Mu].
      + destruct Mu as [Mu | Mu]; [discriminate |]. apply Fm', (B6 t g' (or_introl Ht)), Mu.
      + apply Fm', (B6 u g'); [right; left; exact Hu | exact Mu].
      + apply Fm', (B6 u g'); [right; right; exact Hu | exact Mu].
    - intros g' k' u u' Hw Ae Hu' Mu'. destruct Hw as [Ew0 | Hw].
      + injection Ew0 as <- _ _. rewrite Af in Ae. discriminate.
      + assert (Gn : g' <> n) by (apply Old, (W3 (g', k', u)), Hw).
        assert (Ae0 : at_end m g' = true) by (unfold at_end in *; rewrite Ko in Ae by exact Gn; exact Ae).
        destruct Hu' as [[<- | Hu'] | [[<- | Hu'] | Hu']].
        * destruct Mu' as [Mu' | []]. injection Mu'. intro E0. exfalso. apply Gn. symmetry. exact E0.
        * apply (B7 g' k' u u' Hw Ae0 (or_introl (in_without _ i _ Hu')) Mu').
        * cbn [snd] in *. destruct Mu' as [Mu' | Mu']; [unfold back in Mu'; discriminate |].
          transitivity (outermost (hole_keys t)); [rewrite (hole_keys_live w (terminal_back _ _ _ _ _ _ _ _)), (hole_keys_main t g' Mu'); reflexivity |].
          apply (B7 g' k' u t Hw Ae0 (or_introl Ht) Mu').
        * apply (B7 g' k' u u' Hw Ae0 (or_intror (or_introl Hu')) Mu').
        * apply (B7 g' k' u u' Hw Ae0 (or_intror (or_intror Hu')) Mu'). }
  assert (I' : inv M).
  { apply (inv_open_group m i t n kd s (n, fun r => Ret r, w) I Hi); try reflexivity; try exact Logic.I.
    split; [| split; [| split; [| split]]].
    + unfold names_once. cbn [groups M map gid]. constructor; [| exact N]. intro H. apply found_in_gids in H. contradiction.
    + intros c h1 h2 [<- | H1] [<- | H2] C1 C2; [reflexivity | destruct C1 | destruct C2 | apply (O c h1 h2); assumption].
    + apply openers_fresh, Fc1.
    + exact IA.
    + exact OT. }
  assert (X1 : extra M).
  { assert (Gu : forall u, in_machine m u -> group_of u <> n) by (intros u Hu; apply Old, (machine_group_found m u I Hu)).
    assert (Cho : forall x0, x0 <> n -> chain M x0 = chain m x0) by (intros x0 Hx; eapply ag_chain_old; eassumption).
    assert (Chn : chain M n = n :: chain m g) by (eapply ag_chain_new; eassumption).
    assert (Avd : forall x0, x0 <> n -> within M x0 n = false).
    { intros x0 Hx. unfold within. rewrite Cho by exact Hx.
      destruct (existsb _ _) eqn:E0; [| reflexivity]. apply existsb_exists in E0 as (y & Hy & Ey). apply same_path_true in Ey. subst y.
      exfalso. unfold chain in Hy. apply (ag_climb_avoids m M n g kd T Fn G _ x0 Hx n Hy). reflexivity. }
    assert (Gn : forall h0, In h0 (groups m) -> gid h0 <> n) by (intros h0 Hh0 E0; apply (Old (gid h0)); [apply found_in_gids, in_map, Hh0 | exact E0]).
    assert (Wn : forall w0, In w0 (awaiting m) -> fst (fst w0) <> n) by (intros w0 Hw0; apply Old, W3, Hw0).
    assert (Ms : forall g', In (MainOf g') (stack s) -> g' = n) by (intros g' [E0 | []]; injection E0 as <-; reflexivity).
    assert (Mw : forall g', In (MainOf g') (stack w) -> In (MainOf g') (stack t)) by (intros g' [E0 | H0]; [discriminate | exact H0]).
    assert (NCb : forall y, In y [trip M s; wtrip M (n, fun r => Ret r, w)] -> ~ tbeyond y n).
    { destruct (HG _ (or_introl eq_refl)) as [(h0 & Hh0 & E0) | (_ & H0)]; [| exact H0].
      exfalso. apply (Gn h0 Hh0 E0). }
    assert (Rf : forall q0, from n q0 -> task_claim from m t q0)
      by (intros q0 H0; apply Ut; [intros q1 U; apply under_from; assumption | apply from_first_under, H0]).
    assert (Rb : forall q0, beyond n q0 -> task_claim beyond m t q0)
      by (intros q0 H0; apply Ut; [intros q1 U; apply under_beyond; assumption | apply from_first_under, beyond_from, H0]).
    assert (Rh : forall q0, hole_at (region_task M (n, fun r => Ret r, w)) q0 = hole_at t q0)
      by (intro q0; unfold region_task; cbn [fst]; rewrite Kn; apply Hole).
    assert (Rsk : forall q0 key0 x0 s0, kd = Round q0 key0 x0 s0 ->
              stack s0 = [MainOf n] /\ place_of s0 = n /\ group_of s0 = n /\ (exists o, open_of s0 = (key0, Some x0) :: o) /\ task_fit s0 /\
              open_of w = tl (open_of s0)).
    { intros q0 key0 x0 s0 E0. injection E0 as <- <- <- <-. split; [reflexivity | split; [reflexivity | split; [reflexivity |]]].
      split; [exists (open_of t); reflexivity |]. split; [apply (HF s (or_introl eq_refl)) | reflexivity]. }
    assert (Mn : main_of M n = None) by (unfold main_of; rewrite (ag_find_new m M n g kd G); reflexivity).
    assert (Ls : forall fs g' rest, stack s = fs ++ MainOf g' :: rest -> backs fs -> body_level M g' (ret_place (place_of s) fs)).
    { intros fs g' rest Ss _. assert (Hs : stack s = [MainOf n]) by reflexivity. rewrite Hs in Ss.
      destruct fs as [| f fs]; cbn [app] in Ss; injection Ss as Ss Er; [| destruct fs; discriminate].
      subst g'. replace (ret_place (place_of s) []) with n by reflexivity. unfold body_level. rewrite Kn.
      exists 0. split; [reflexivity | reflexivity]. }
    assert (Rw : ret_ok t w).
    { apply (ret_ok_push t w back); [reflexivity | intros g0; discriminate |].
      intro fs. cbn [ret_place back place_of w]. apply (ret_place_iter 1). }
    exact (extra_open m M i t s n (fun r => Ret r) w kd Fx Hi eq_refl eq_refl eq_refl G Cho Chn Avd Ko Kn Gn Gu Wn eq_refl eq_refl Ms Mw
             Et Ew HN AN Cb NCb Rf Rb Rh eq_refl (fun q0 E0 => ltac:(discriminate)) Rsk Mo Eo Mn Ls Rw (fun b0 E0 => ltac:(discriminate))
             (conj (fun r0 => eq_refl) (ex_intro _ k (ex_intro _ q (ex_intro _ (scope_of t) (ex_intro _ (forces_of t) (ex_intro _ (open_of t)
               (ex_intro _ p (ex_intro _ (stage_of t) (ex_intro _ (stack t) eq_refl)))))))))). }
  split; [exact I' | split; [exact Fc1 | split; [exact Bd1 | exact X1]]].
Qed.


(* A task opens a frame or its block's try: the body runs in the new
   group from the next place, and the waiter keeps the opener's frames,
   with nothing at its place until the body answers. Both claim inside the
   opener's claim and apart; the group is named where the opener claimed
   beyond. *)
Lemma step_attempt_opens m i t body k :
  reached m -> full m -> nth_error (tasks m) i = Some t -> prog_of t = Attempt body k -> stage_of t = 0 ->
  full (attempted m i t body k
          (if is_block m (frame_of m (group_of t)) && Nat.eqb (length (open_of t)) 1 && Nat.eqb (here (place_of t)) 0
           then Try (block_of t) else Frame)).
Proof.
  intros _ Fm Hi P St0. pose proof (nth_error_In _ _ Hi) as Ht. destruct (task_facts m t Fm Ht) as (Sh & Ft).
  pose proof Ft as (F1 & F2 & F3 & _ & _ & _ & _ & L1 & L2 & L3).
  assert (NR : forall r, prog_of t <> Ret r) by (intros r E; rewrite P in E; discriminate).
  assert (Ts : terminal_stack (stack t) = false) by (apply live_stack; [exact Sh | intros q us k' E; rewrite P in E; discriminate | exact NR]).
  pose proof (tight_of t Ft NR) as Ti.
  pose proof Fm as (_ & Fx). destruct Fm as (I & Fc & Bd & _). pose proof Fc as (PF & TS & Fit & Un).
  pose proof I as ((T & N & O & B & F & W1 & W2 & W3 & W4 & (I1 & I2) & A1 & A2 & A3 & OA & IA & OT & C) & Lw & Xr & Xi & Xb).
  destruct Bd as (B1 & B2 & B3 & B4 & B5 & B6 & B7).
  assert (Tt : try_fresh m) by (apply places_fresh_list in PF; apply PF).
  assert (Cp : task_claim from m t (place_of t)) by (apply claim_place; [exact Ts | exact NR | apply from_refl, F1]).
  remember (if is_block m (frame_of m (group_of t)) && Nat.eqb (length (open_of t)) 1 && Nat.eqb (here (place_of t)) 0
            then Try (block_of t) else Frame) as kd eqn:Ekd.
  assert (Kd : kd = Frame \/ (kd = Try (block_of t) /\ try_opener m t)).
  { rewrite Ekd. destruct (is_block m (frame_of m (group_of t)) && _ && _) eqn:E; [right | left; reflexivity].
    apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2]. apply Nat.eqb_eq in E2, E3.
    split; [reflexivity |]. split; [exact E2 | split; [exact E1 | split; [exact E3 | split; [exact Ts | exact Cp]]]]. }
  clear Ekd.
  set (p := place_of t) in *. set (g := group_of t) in *. set (n := advance p).
  set (s := Task body [MainOf n] (scope_of t) (forces_of t) (open_of t) n n (stage_of t)).
  set (w := Task (prog_of t) (stack t) (scope_of t) (forces_of t) (open_of t) g (advance n) (stage_of t)).
  assert (E : attempted m i t body k kd = Machine (s :: without i (tasks m)) (Group n g kd [] [] None [] [] :: groups m)
                                                  ((n, k, w) :: awaiting m) (items m) (aside m) (verdicts m) (said m) (steps m))
    by (destruct Kd as [Ek | [Ek _]]; rewrite Ek; reflexivity).
  rewrite E. clear E.
  set (M := Machine (s :: without i (tasks m)) (Group n g kd [] [] None [] [] :: groups m)
                    ((n, k, w) :: awaiting m) (items m) (aside m) (verdicts m) (said m) (steps m)).
  assert (G : groups M = Group n g kd [] [] None [] [] :: groups m) by reflexivity.
  assert (Cb : task_claim beyond m t n) by (unfold task_claim; rewrite Ts; left; rewrite P; apply from_advance_beyond, F1).
  assert (Fn : find_group m n = None).
  { destruct (find_group m n) as [h |] eqn:Fh; [exfalso | reflexivity]. apply find_group_some in Fh as [Hh Eh].
    destruct PF as (_ & PB & _). apply (PB (t, task_claim beyond m t) h); [| exact Hh |].
    - unfold claimants. apply in_or_app. left. apply (in_map (fun t => (t, task_claim beyond m t))), Ht.
    - simpl. rewrite Eh. exact Cb. }
  assert (Fg : find_group m g <> None) by (apply I1, Ht).
  assert (Old : forall x, find_group m x <> None -> x <> n) by (apply (ag_found_old m n Fn)).
  assert (Fo : forall x, x <> n -> find_group M x = find_group m x) by (apply (ag_find_old m M n g kd G)).
  assert (Ko : forall x, x <> n -> kind_of M x = kind_of m x) by (intros x Hx; unfold kind_of; rewrite Fo by exact Hx; reflexivity).
  assert (Mo : forall x, x <> n -> main_of M x = main_of m x) by (intros x Hx; unfold main_of; rewrite Fo by exact Hx; reflexivity).
  assert (Eo : forall x, x <> n -> ends_of M x = ends_of m x) by (intros x Hx; unfold ends_of; rewrite Fo by exact Hx; reflexivity).
  assert (Kn : kind_of M n = kd) by (apply (ag_kind_of_new m M n g kd G)).
  assert (Mn : main_of M n = None) by (unfold main_of; rewrite (ag_find_new m M n g kd G); reflexivity).
  assert (Fm' : forall x, find_group m x <> None -> find_group M x <> None) by (apply (ag_found_mono m M n g kd G)).
  assert (Lv : forall u g', in_machine m u -> In (MainOf g') (stack u) -> kind_of M g' = kind_of m g')
    by (intros u g' Hu H; apply Ko, Old, (B6 u g' Hu H)).
  assert (Et : forall u q, in_machine m u ->
             (task_claim from M u q <-> task_claim from m u q) /\ (task_claim beyond M u q <-> task_claim beyond m u q))
    by (intros u q Hu; split; apply task_env_on; intros g' H; apply (Lv u g' Hu H)).
  assert (Ew : forall w0 q, In w0 (awaiting m) ->
             (waiter_claim from M w0 q <-> waiter_claim from m w0 q) /\ (waiter_claim beyond M w0 q <-> waiter_claim beyond m w0 q)).
  { intros w0 q Hw. assert (Hn : fst (fst w0) <> n) by (apply Old, W3, Hw).
    assert (Hu : in_machine m (snd w0)) by (right; left; apply in_map, Hw).
    split; (apply waiter_env_on; [apply Ko, Hn | apply Mo, Hn | apply Eo, Hn | intros g' H; apply (Lv _ g' Hu H)]). }
  assert (Lt : forall g', In (MainOf g') (stack t) -> kind_of M g' = kind_of m g') by (intros g' H; apply (Lv t g' (or_introl Ht) H)).
  assert (Ns : n <> []) by (unfold n; destruct (place_of t); discriminate).
  assert (At : at_end M n = true) by (unfold at_end; rewrite Kn; destruct Kd as [-> | [-> _]]; reflexivity).
  assert (Cs : forall reg q, task_claim reg M s q -> reg n q).
  { intros reg q. unfold task_claim, s. cbn [stack terminal_stack terminal frames_claim prog_of place_of]. rewrite At.
    intros [H | H]; [destruct body; first [contradiction | exact H] | exact H]. }
  assert (Cw : forall reg q, waiter_claim reg M (n, k, w) q -> frames_claim reg m (stack t) (fun _ => False) q).
  { intros reg q H. unfold waiter_claim in H. rewrite Kn, Mn in H.
    destruct Kd as [Ek | [Ek _]]; rewrite Ek in H; cbn beta iota in H; destruct H as [[] | H];
      apply (frames_env_on reg m M (stack t) _ q Lt), H. }
  assert (HN : forall x, In x (map (trip M) [s] ++ map (wtrip M) [(n, k, w)]) ->
             (forall q, tfrom x q -> task_claim from m t q) /\ (forall q, tbeyond x q -> task_claim beyond m t q) /\
             (forall q, tfrom x q -> hole_at (ttask x) q = hole_at t q)).
  { intros x [<- | [<- | []]]; cbn [tfrom tbeyond ttask trip wtrip fst snd].
    - split; [| split].
      + intros q H. apply Cs in H. unfold task_claim. rewrite Ts, P. left. apply from_advance; [exact F1 | exact H].
      + intros q H. apply Cs in H. unfold task_claim. rewrite Ts, P. left. apply beyond_advance; [exact F1 | exact H].
      + intros q _. unfold hole_at. rewrite (hole_keys_live t Ts). unfold hole_keys, s. cbn [open_of stack].
        destruct (open_of t); reflexivity.
    - split; [| split].
      + intros q H. apply Cw in H. unfold task_claim. rewrite Ts. right.
        apply (frames_mono from from m (stack t) (fun _ => False)); [auto | intros ? [] | exact H].
      + intros q H. apply Cw in H. unfold task_claim. rewrite Ts. right.
        apply (frames_mono beyond beyond m (stack t) (fun _ => False)); [auto | intros ? [] | exact H].
      + intros q _. apply hole_same; reflexivity. }
  assert (AN : apart (map tfrom (map (trip M) [s] ++ map (wtrip M) [(n, k, w)]))).
  { cbn [map app tfrom trip wtrip fst snd apart]. split; [| split; [intros b0 [] | exact Logic.I]].
    intros b0 [<- | []] q Hs Hw. apply Cs in Hs. apply Cw in Hw.
    apply (frames_under m (stack t) p (fun _ => False) q Ti F2 (from_under_tl p q F1 Hs) (fun H => H) Hw). }
  assert (HG : forall h1, In h1 (groups M) -> (exists h, In h (groups m) /\ gid h = gid h1) \/
             (task_claim beyond m t (gid h1) /\ forall x, In x (map (trip M) [s] ++ map (wtrip M) [(n, k, w)]) -> ~ tbeyond x (gid h1))).
  { intros h1 [<- | Hh1]; [right | left; exists h1; auto]. cbn [gid]. split; [exact Cb |].
    intros x [<- | [<- | []]]; cbn [tbeyond trip wtrip snd]; intro H.
    - apply Cs in H. destruct H as [_ H]. apply H. reflexivity.
    - apply Cw in H. apply (frames_mono beyond from m (stack t) (fun _ => False) (fun _ => False)) in H; [| apply beyond_from | auto].
      apply (frames_under m (stack t) p (fun _ => False) n Ti F2 (under_tl_advance_self p F1) (fun H => H) H). }
  assert (HM : forall h1 c, In h1 (groups M) -> In c (made h1) -> exists h, In h (groups m) /\ In c (made h))
    by (intros h1 c [<- | Hh1] Hc; [destruct Hc | exists h1; auto]).
  assert (HF : forall u, In u ([s] ++ map snd [(n, k, w)]) -> terminal_shape u /\ task_fit u).
  { intros u [<- | [<- | []]].
    - split.
      + split; [| split]; [intros q a Ea | intros b Ea | intros fs k' q' sc' fo' op' pl' st' fr Ea]; unfold s in Ea; cbn [stack] in Ea;
          [discriminate | discriminate |]. exfalso. apply (app_two_single fs _ _ _ (eq_sym Ea)).
      + unfold task_fit, s. cbn [place_of stack open_of stage_of].
        split; [exact Ns |]. split; [intros k0 q0 sc0 fo0 op0 pl0 st0 [Ea | []]; discriminate |].
        split; [intro O0; exfalso; destruct (F3 O0) as [(b & Sb) | (r & _ & _ & Er & _)]; [rewrite Sb in Ts; discriminate | exact (NR r Er)] |].
        split; [left; exact Logic.I |].
        split; [intros fs k0 sc0 fo0 op0 pl0 st0 rest Ea; symmetry in Ea; apply app_cons_single in Ea as (_ & Ea & _); discriminate |].
        split; [intros fs k0 q0 sc0 fo0 pl0 st0 rest Ea; symmetry in Ea; apply app_cons_single in Ea as (_ & Ea & _); discriminate |].
        split; [exact Logic.I |]. split; [exact L1 |].
        split; [apply (level_length (open_of t) p n); [apply length_advance, F1 | exact L2] | constructor; [exact Logic.I | constructor]].
    - split; [exact Sh |].
      assert (Fw : task_fit (Task (prog_of t) (stack t) (scope_of t) (forces_of t) (open_of t) g n (stage_of t)))
        by (apply (fit_moved t); [exact Ft | exact NR | reflexivity | reflexivity | reflexivity | right; reflexivity]).
      apply (fit_moved _ w Fw); [cbn [prog_of]; exact NR | reflexivity | reflexivity | reflexivity | right; reflexivity]. }
  assert (Th : through M n = false) by (unfold through; rewrite Kn; destruct Kd as [-> | [-> _]]; reflexivity).
  assert (Is : is_block M (frame_of M n) = false).
  { unfold frame_of. rewrite (ag_chain_new m M n g kd T Fn Fg G). cbn [filter]. rewrite Th. cbn [negb hd].
    unfold is_block. rewrite Kn. destruct Kd as [-> | [-> _]]; reflexivity. }
  assert (TF1 : try_fresh M).
  { intros u h Hu Ou Hh. destruct Hu as [<- | Hu].
    - destruct Ou as (_ & Ou & _). unfold s in Ou. cbn [group_of] in Ou. rewrite Is in Ou. discriminate.
    - pose proof (in_without _ i _ Hu) as Hu'. assert (Gu : group_of u <> n) by (apply Old, I1, Hu').
      assert (Ou' : try_opener m u).
      { destruct Ou as (O1 & O2 & O3 & O4 & O5). split; [exact O1 | split; [| split; [exact O3 | split; [exact O4 |]]]].
        - rewrite (ag_frame_of_old m M n g kd T Fn G _ Gu) in O2. unfold is_block in O2 |- *. rewrite Ko in O2; [exact O2 |].
          pose proof (frame_of_in m (group_of u)) as Hf. unfold chain in Hf. apply (ag_climb_avoids m M n g kd T Fn G _ _ Gu _ Hf).
        - apply (Et u _ (or_introl Hu')), O5. }
      destruct Hh as [<- | Hh]; [| apply (Tt u h Hu' Ou' Hh)].
      cbn [kind]. destruct Kd as [-> | [-> Ot]]; [discriminate |]. intro Ek. injection Ek as Ek.
      destruct (without_nth _ _ _ Hu) as (j & Nj & Hj).
      apply (two_try_openers m i j t u Fc Hi Hj (fun E => Nj (eq_sym E)) Ot Ou' St0 (eq_sym Ek)). }
  assert (Un1 : unopened M).
  { intros u b h Hu Su Ou NRu Hh. destruct Hu as [<- | Hu]; [unfold s in Su; discriminate |].
    pose proof (in_without _ i _ Hu) as Hu'. destruct Hh as [<- | Hh]; [| apply (Un u b h Hu' Su Ou NRu Hh)].
    cbn [kind]. destruct Kd as [-> | [-> Ot]]; [discriminate |]. intro Ek. injection Ek as Ek.
    destruct (without_nth _ _ _ Hu) as (j & Nj & Hj).
    apply (unopened_try_apart m i j t u b Fc Hi Hj (fun E => Nj (eq_sym E)) Ot St0 Su Ou NRu Ek). }
  assert (Fc1 : fresh_core M) by (apply (fresh_open m M i t [s] [(n, k, w)]); try assumption; reflexivity).
  assert (Bd1 : bodied M).
  { split; [| split; [| split; [| split; [| split; [| split]]]]].
    - intros u [<- | Hu]; [exact Ns | apply B1, (in_without _ i), Hu].
    - intros u g' [<- | Hu] Mu.
      + apply has_main_in in Mu. destruct Mu as [Mu | []]. injection Mu as <-. apply within_iff, chain_head.
      + pose proof (in_without _ i _ Hu) as Hu'. unfold within.
        rewrite (ag_chain_old m M n g kd T Fn G) by (intro E; apply (I1 _ Hu'); rewrite E; exact Fn). apply B2; [exact Hu' | exact Mu].
    - intro g'. change (length (filter (has_main g') (s :: without i (tasks m))) <= 1). cbn [filter].
      destruct (has_main g' s) eqn:Hs.
      + apply has_main_in in Hs. destruct Hs as [Hs | []]. injection Hs as <-.
        rewrite filter_none; [simpl; lia |]. intros u Hu. destruct (has_main n u) eqn:Hm; [| reflexivity]. exfalso.
        apply has_main_in in Hm. apply (B6 u n (or_introl (in_without _ i _ Hu)) Hm). exact Fn.
      + pose proof (Permutation_length (Permutation_filter (has_main g') _ _ (without_perm _ i t Hi))) as Pl.
        pose proof (B3 g') as B3g. cbn [filter] in Pl. destruct (has_main g' t); simpl in Pl; lia.
    - intros u b [<- | Hu] Bu; [destruct Bu as [Bu | []]; discriminate |].
      apply (B4 u b (in_without _ i _ Hu) Bu).
    - exact B5.
    - intros u g' Hu Mu. destruct Hu as [[<- | Hu] | [[<- | Hu] | Hu]].
      + destruct Mu as [Mu | []]. injection Mu as <-. rewrite (ag_find_new m M n g kd G). discriminate.
      + apply Fm', (B6 u g'); [left; apply (in_without _ i), Hu | exact Mu].
      + apply Fm', (B6 t g' (or_introl Ht)), Mu.
      + apply Fm', (B6 u g'); [right; left; exact Hu | exact Mu].
      + apply Fm', (B6 u g'); [right; right; exact Hu | exact Mu].
    - intros g' k' u u' Hw Ae Hu' Mu'. destruct Hw as [Ew0 | Hw].
      + injection Ew0 as <- <- <-.
        destruct Hu' as [[<- | Hu'] | [[<- | Hu'] | Hu']].
        * rewrite (hole_keys_main s n (or_introl eq_refl)), (hole_keys_live w Ts). reflexivity.
        * exfalso. apply (B6 u' n (or_introl (in_without _ i _ Hu')) Mu'). exact Fn.
        * exfalso. apply (B6 t n (or_introl Ht) Mu'). exact Fn.
        * exfalso. apply (B6 u' n (or_intror (or_introl Hu')) Mu'). exact Fn.
        * exfalso. apply (B6 u' n (or_intror (or_intror Hu')) Mu'). exact Fn.
      + assert (Gn : g' <> n) by (apply Old, (W3 (g', k', u)), Hw).
        assert (Ae0 : at_end m g' = true) by (unfold at_end in *; rewrite Ko in Ae by exact Gn; exact Ae).
        destruct Hu' as [[<- | Hu'] | [[<- | Hu'] | Hu']].
        * destruct Mu' as [Mu' | []]. injection Mu'. intro E0. exfalso. apply Gn. symmetry. exact E0.
        * apply (B7 g' k' u u' Hw Ae0 (or_introl (in_without _ i _ Hu')) Mu').
        * cbn [snd] in *. transitivity (outermost (hole_keys t)); [rewrite (hole_keys_live w Ts), (hole_keys_live t Ts); reflexivity |].
          apply (B7 g' k' u t Hw Ae0 (or_introl Ht) Mu').
        * apply (B7 g' k' u u' Hw Ae0 (or_intror (or_introl Hu')) Mu').
        * apply (B7 g' k' u u' Hw Ae0 (or_intror (or_intror Hu')) Mu'). }
  assert (I' : inv M).
  { apply (inv_open_group m i t n kd s (n, k, w) I Hi); try reflexivity.
    - destruct Kd as [-> | [-> _]]; exact Logic.I.
    - split; [| split; [| split; [| split]]].
      + unfold names_once. cbn [groups M map gid]. constructor; [| exact N]. intro H. apply found_in_gids in H. contradiction.
      + intros c h1 h2 [<- | H1] [<- | H2] C1 C2; [reflexivity | destruct C1 | destruct C2 | apply (O c h1 h2); assumption].
      + apply openers_fresh, Fc1.
      + exact IA.
      + cbn [groups M flat_map kind]. destruct Kd as [-> | [-> Ot]]; [exact OT |]. split; [| exact (proj2 OT)].
        constructor; [| exact (proj1 OT)]. intro H. apply in_flat_map in H as (h & Hh & Hb).
        destruct (kind h) eqn:Kh; try (destruct Hb; fail). destruct Hb as [Eb | []]. apply (Tt t h Ht Ot Hh). rewrite Kh, Eb. reflexivity. }
  assert (X1 : extra M).
  { assert (Gu : forall u, in_machine m u -> group_of u <> n) by (intros u Hu; apply Old, (machine_group_found m u I Hu)).
    assert (Cho : forall x0, x0 <> n -> chain M x0 = chain m x0) by (intros x0 Hx; eapply ag_chain_old; eassumption).
    assert (Chn : chain M n = n :: chain m g) by (eapply ag_chain_new; eassumption).
    assert (Avd : forall x0, x0 <> n -> within M x0 n = false).
    { intros x0 Hx. unfold within. rewrite Cho by exact Hx.
      destruct (existsb _ _) eqn:E0; [| reflexivity]. apply existsb_exists in E0 as (y & Hy & Ey). apply same_path_true in Ey. subst y.
      exfalso. unfold chain in Hy. apply (ag_climb_avoids m M n g kd T Fn G _ x0 Hx n Hy). reflexivity. }
    assert (Gn : forall h0, In h0 (groups m) -> gid h0 <> n) by (intros h0 Hh0 E0; apply (Old (gid h0)); [apply found_in_gids, in_map, Hh0 | exact E0]).
    assert (Wn : forall w0, In w0 (awaiting m) -> fst (fst w0) <> n) by (intros w0 Hw0; apply Old, W3, Hw0).
    assert (Ms : forall g', In (MainOf g') (stack s) -> g' = n) by (intros g' [E0 | []]; injection E0 as <-; reflexivity).
    assert (Mw : forall g', In (MainOf g') (stack w) -> In (MainOf g') (stack t)) by (intros g' H0; exact H0).
    assert (NCb : forall y, In y [trip M s; wtrip M (n, k, w)] -> ~ tbeyond y n).
    { destruct (HG _ (or_introl eq_refl)) as [(h0 & Hh0 & E0) | (_ & H0)]; [| exact H0].
      exfalso. apply (Gn h0 Hh0 E0). }
    assert (Rf : forall q0, from n q0 -> task_claim from m t q0)
      by (intros q0 H0; unfold task_claim; rewrite Ts, P; left; apply from_advance; [exact F1 | exact H0]).
    assert (Rb : forall q0, beyond n q0 -> task_claim beyond m t q0)
      by (intros q0 H0; unfold task_claim; rewrite Ts, P; left; apply beyond_advance; [exact F1 | exact H0]).
    assert (Rh : forall q0, hole_at (region_task M (n, k, w)) q0 = hole_at t q0)
      by (intro q0; unfold region_task; cbn [fst]; rewrite Kn; destruct Kd as [-> | [-> _]]; apply hole_same; reflexivity).
    assert (Wpl : match kd with Frame | Try _ | Trial => place_of w = advance n | Round _ _ _ _ => n = 0 :: place_of w | _ => True end)
      by (destruct Kd as [-> | [-> _]]; reflexivity).
    assert (Nbk : forall q0, kd <> Block q0) by (intros q0; destruct Kd as [-> | [-> _]]; discriminate).
    assert (Rsk : forall q0 key0 x0 s0, kd = Round q0 key0 x0 s0 ->
              stack s0 = [MainOf n] /\ place_of s0 = n /\ group_of s0 = n /\ (exists o, open_of s0 = (key0, Some x0) :: o) /\ task_fit s0 /\
              open_of w = tl (open_of s0))
      by (intros q0 key0 x0 s0 E0; destruct Kd as [-> | [-> _]]; discriminate).
    assert (Ls : forall fs g' rest, stack s = fs ++ MainOf g' :: rest -> backs fs -> body_level M g' (ret_place (place_of s) fs)).
    { intros fs g' rest Ss _. assert (Hs : stack s = [MainOf n]) by reflexivity. rewrite Hs in Ss.
      destruct fs as [| f fs]; cbn [app] in Ss; injection Ss as Ss Er; [| destruct fs; discriminate].
      subst g'. replace (ret_place (place_of s) []) with n by reflexivity. unfold body_level. rewrite Kn.
      destruct n as [| h0 r0] eqn:En; [contradiction |]. destruct Kd as [-> | [-> _]]; exists h0; split; reflexivity. }
    assert (Rw : ret_ok t w).
    { intros fs g' rest Sw Bf. exists fs. split; [exact Bf | split; [exact Sw |]]. cbn [place_of w].
      change (advance n) with (Nat.iter 2 advance p). apply ret_place_iter. }
    assert (Wsk : match kd with
                  | Round _ _ _ _ => (forall r, k r = Ret r) /\ exists k0 q0 sc fo op pl st rest, stack w = Back k0 (Some q0) sc fo op pl st :: rest
                  | _ => exists body k0, prog_of w = Attempt body k0 end)
      by (destruct Kd as [-> | [-> _]]; exists body, k; exact P).
    assert (Tkw : forall b, kd = Try b -> outermost (hole_keys w) = Some b).
    { intros b E0. destruct Kd as [E1 | (E1 & (O1 & _))]; rewrite E1 in E0; [discriminate |]. injection E0 as <-.
      rewrite <- (outer_one t O1). unfold hole_keys, w. cbn [open_of stack].
      destruct (open_of t) eqn:Eot; [simpl in O1; discriminate | reflexivity]. }
    exact (extra_open m M i t s n k w kd Fx Hi eq_refl eq_refl eq_refl G Cho Chn Avd Ko Kn Gn Gu Wn eq_refl eq_refl Ms Mw
             Et Ew HN AN Cb NCb Rf Rb Rh Wpl Nbk Rsk Mo Eo Mn Ls Rw Tkw Wsk). }
  split; [exact I' | split; [exact Fc1 | split; [exact Bd1 | exact X1]]].
Qed.


Lemma step_one_task m i t t' :
  inv m -> nth_error (tasks m) i = Some t -> group_of t' = group_of t -> placed (replace m i [t']) ->
  inv (replace m i [t']).
Proof.
  intros I Hi G (_ & _ & Op & _ & _). apply (inv_replace m i t); try assumption. intros u [<- | []]. assumption.
Qed.

Lemma step_no_task m i t : inv m -> nth_error (tasks m) i = Some t -> placed (replace m i []) -> inv (replace m i []).
Proof. intros I Hi (_ & _ & Op & _ & _). apply (inv_replace m i t); try assumption. intros u []. Qed.

Lemma step_new_cell m i t kd k m1 :
  reached m -> inv m -> nth_error (tasks m) i = Some t -> prog_of t = Ask (NewCell kd) k ->
  step_task m i t = Some m1 -> placed m1 -> inv m1.
Proof.
  intros _ I Hi P S Pl. unfold Machine.step_task in S. rewrite P in S. injection S as <-.
  set (n := cell_name kd (map fst (open_of t)) (place_of t)) in *.
  set (m0 := match kd, find_group m (group_of t) with
             | Hole, Some h => set_group m (Group (gid h) (up h) (kind h) (layer h) (n :: made h) (main h) (ends h) (frozen h))
             | _, _ => m end) in *.
  assert (I0 : inv m0 /\ tasks m0 = tasks m).
  { unfold m0. destruct kd; [| split; [assumption | reflexivity]]. destruct (find_group m (group_of t)) as [h |] eqn:E;
      [| split; [assumption | reflexivity]].
    split; [| reflexivity]. apply find_group_some in E as [Hin _].
    apply (inv_set_group m h); try assumption; try reflexivity; [intros c Hc; right; assumption |].
    apply Pl. }
  destruct I0 as [I0 T0]. apply (step_one_task m0 i t); try assumption; [rewrite T0; assumption | reflexivity].
Qed.

Lemma step_check m i t q us a k m1 :
  reached m -> inv m -> nth_error (tasks m) i = Some t -> prog_of t = Check q us a k ->
  step_task m i t = Some m1 -> placed m1 -> inv m1.
Proof.
  intros _ I Hi P S Pl. pose proof (nth_error_In _ _ Hi) as Ht. unfold Machine.step_task in S. rewrite P in S.
  destruct (Nat.eqb (stage (declare q)) 0); injection S as <-.
  - apply (inv_replace m i t); [assumption | assumption | | apply Pl]. intros u [<- | [<- | []]]; reflexivity.
  - match goal with |- inv (with_items ?m' (?e :: _)) => change (inv (with_items m' (e :: items m'))) end.
    apply inv_add_item; [apply (step_one_task m i t); [assumption | assumption | reflexivity |] | | | reflexivity | | apply Pl].
    + destruct Pl as (P1 & P2 & P3 & P4 & P5). split; [exact P1 | split; [exact P2 | split; [| split; [| exact P5]]]].
      * exact P3.
      * unfold items_apart in P4 |- *. simpl in P4. inversion P4. assumption.
    + simpl. apply (task_group_found m t); assumption.
    + simpl. apply (task_group_found m t); assumption.
    + intros h Hin Hk. simpl in *. apply (task_not_trial_frame m t h); assumption.
Qed.

(* ------------------------------------------------------------ steps that edit a group in place *)

Lemma set_group_facts m h h' :
  names_once m -> In h (groups m) -> gid h' = gid h -> up h' = up h -> kind h' = kind h -> main h' = main h -> ends h' = ends h ->
  same_env m (set_group m h') /\ (forall g, frame_of (set_group m h') g = frame_of m g) /\
  (forall g, up_of (set_group m h') g = up_of m g) /\ map gid (groups (set_group m h')) = map gid (groups m) /\
  (forall h1, In h1 (groups (set_group m h')) -> (h1 = h' \/ In h1 (groups m)) /\
                                               exists h0, In h0 (groups m) /\ gid h0 = gid h1 /\ kind h0 = kind h1).
Proof.
  intros N Hin Hg Hu Hk Hm He. destruct (set_group_reshape m h h' N Hin Hg) as (G & Pid & P).
  set (phi := fun x => if same_path (gid x) (gid h') then h' else x) in *.
  assert (Q : forall x, In x (groups m) -> phi x = x \/ (x = h /\ phi x = h')).
  { intros x Hx. destruct (P x Hx) as [E | E]; [left; exact E | right; split; [exact E |]]. subst x. unfold phi.
    rewrite Hg, same_path_refl. reflexivity. }
  assert (Pup : forall x, In x (groups m) -> up (phi x) = up x) by (intros x Hx; destruct (Q x Hx) as [-> | [-> ->]]; auto).
  assert (Pk : forall x, In x (groups m) -> kind (phi x) = kind x) by (intros x Hx; destruct (Q x Hx) as [-> | [-> ->]]; auto).
  assert (Pm : forall x, In x (groups m) -> main (phi x) = main x) by (intros x Hx; destruct (Q x Hx) as [-> | [-> ->]]; auto).
  assert (Pe : forall x, In x (groups m) -> ends (phi x) = ends x) by (intros x Hx; destruct (Q x Hx) as [-> | [-> ->]]; auto).
  pose proof (rs_find m (set_group m h') phi G Pid) as F.
  split; [split; [| split] | split; [| split; [| split]]].
  - intro g. apply (rs_kind_of m (set_group m h') phi G Pid Pk).
  - intro g. unfold main_of. rewrite F. destruct (find_group m g) as [x |] eqn:E; [| reflexivity].
    apply find_group_some in E as [Hx _]. apply Pm, Hx.
  - intro g. unfold ends_of. rewrite F. destruct (find_group m g) as [x |] eqn:E; [| reflexivity].
    apply find_group_some in E as [Hx _]. apply Pe, Hx.
  - apply (rs_frame_of m (set_group m h') phi G Pid Pup Pk).
  - apply (rs_up_of m (set_group m h') phi G Pid Pup).
  - apply (rs_gids m (set_group m h') phi G Pid).
  - intros h1 H1. rewrite G in H1. apply in_map_iff in H1 as (x & <- & Hx). split.
    + destruct (Q x Hx) as [-> | [_ ->]]; [right; exact Hx | left; reflexivity].
    + exists x. split; [exact Hx | split; [symmetry; apply Pid, Hx | symmetry; apply Pk, Hx]].
Qed.

Lemma one_maker_set m h h' :
  names_once m -> one_maker m -> In h (groups m) -> gid h' = gid h ->
  (forall c, In c (made h') -> In c (made h) \/ forall x, In x (groups m) -> ~ In c (made x)) -> one_maker (set_group m h').
Proof.
  intros N O Hin Hg Hm. destruct (set_group_reshape m h h' N Hin Hg) as (G & Pid & P).
  intros c h1 h2 H1 H2 C1 C2. rewrite G in H1, H2.
  apply in_map_iff in H1 as (x1 & <- & X1). apply in_map_iff in H2 as (x2 & <- & X2). rewrite (Pid x1 X1), (Pid x2 X2).
  assert (Mk : forall x, In x (groups m) -> In c (made (if same_path (gid x) (gid h') then h' else x)) ->
                 (x = h /\ In c (made h')) \/ (x <> h /\ In c (made x))).
  { intros x Hx Cx. destruct (P x Hx) as [E | E]; [| left; subst x; split; [reflexivity |]].
    - rewrite E in Cx. destruct (list_eq_dec Nat.eq_dec (gid x) (gid h)) as [Eg | Ng].
      + left. split; [apply (nodup_map_inj gid (groups m)); assumption |]. revert Cx. rewrite <- E.
        rewrite Eg, <- Hg, same_path_refl. auto.
      + right. split; [intro C; subst; contradiction | exact Cx].
    - revert Cx. rewrite Hg, same_path_refl. auto. }
  destruct (Mk x1 X1 C1) as [(-> & D1) | (N1 & D1)], (Mk x2 X2 C2) as [(-> & D2) | (N2 & D2)]; try reflexivity.
  - destruct (Hm c D1) as [D | F]; [apply (O c h x2); assumption | exfalso; apply (F x2 X2 D2)].
  - destruct (Hm c D2) as [D | F]; [apply (O c x1 h); assumption | exfalso; apply (F x1 X1 D1)].
  - apply (O c x1 x2); assumption.
Qed.

(* A group's body answers and the group records it. The body claimed, for
   a frame or a try, from its place on; that passes to the group's
   waiter, which goes on there and names holes as the body did
   ([body_keys]). Nothing else claims otherwise. *)
Lemma step_main_set m i t r g h :
  reached m -> full m -> nth_error (tasks m) i = Some t -> prog_of t = Ret r -> hd_error (stack t) = Some (MainOf g) ->
  group_of t = g -> find_group m g = Some h ->
  full (set_group (replace m i []) (Group (gid h) (up h) (kind h) (layer h) (made h) (Some r) (place_of t) (frozen h))).
Proof.
  intros _ Fm Hi P Hd Gt Fh. pose proof (nth_error_In _ _ Hi) as Ht.
  destruct Fm as (I & Fc & Bd & (RF & MA & WP & NB & RS & ELv & ML & HA & TK & WS)). pose proof Fc as (PF & TS & Fit & Un).
  pose proof I as ((T & N & O & B & F & W1 & W2 & W3 & W4 & (I1 & I2) & A1 & A2 & A3 & OA & IA & OT & C) & Lw & Xr & Xi & Xb).
  destruct Bd as (B1 & B2 & B3 & B4 & B5 & B6 & B7).
  pose proof (proj1 (places_fresh_list m) PF) as (FL & Tt).
  pose proof Fh as Fh'. apply find_group_some in Fh' as [Hin Hg].
  destruct (stack t) as [| fr rest] eqn:St; [discriminate |]. injection Hd as ->.
  assert (Mt : In (MainOf g) (stack t)) by (rewrite St; left; reflexivity).
  set (h' := Group (gid h) (up h) (kind h) (layer h) (made h) (Some r) (place_of t) (frozen h)).
  set (m0 := replace m i []). set (M := set_group m0 h').
  assert (FM : forall x, find_group M x = if same_path (gid h) x then Some h' else find_group m x)
    by (intro x; apply (find_group_set m0 h h' x eq_refl Hin)).
  assert (Same : forall x, same_path (gid h) x = true -> find_group m x = Some h)
    by (intros x E; apply same_path_true in E; rewrite <- E; apply (find_gid m h N Hin)).
  assert (KM : forall x, kind_of M x = kind_of m x)
    by (intro x; unfold kind_of; rewrite FM; destruct (same_path (gid h) x) eqn:E; [rewrite (Same x E) |]; reflexivity).
  assert (UM : forall x, up_of M x = up_of m x)
    by (intro x; unfold up_of; rewrite FM; destruct (same_path (gid h) x) eqn:E; [rewrite (Same x E) |]; reflexivity).
  assert (Other : forall x, x <> g -> find_group M x = find_group m x).
  { intros x Hx. rewrite FM. destruct (same_path (gid h) x) eqn:E; [| reflexivity]. apply same_path_true in E. congruence. }
  assert (MMg : main_of M g = Some r) by (unfold main_of; rewrite FM, <- Hg, same_path_refl; reflexivity).
  assert (EMg : ends_of M g = place_of t) by (unfold ends_of; rewrite FM, <- Hg, same_path_refl; reflexivity).
  assert (FoM : forall x, frame_of M x = frame_of m x).
  { assert (Ch : forall x, chain M x = chain m x).
    { intro x. unfold chain. replace (length (groups M)) with (length (groups m)) by (unfold M, set_group, with_groups; cbn [groups]; rewrite length_map; reflexivity).
      apply climb_agree. intros y _. apply UM. }
    intro x. unfold frame_of. rewrite Ch. f_equal. apply filter_ext. intro y. unfold through. rewrite KM. reflexivity. }
  assert (GM : forall h1, In h1 (groups M) -> exists x, In x (groups m) /\ gid x = gid h1 /\ kind x = kind h1 /\ made x = made h1).
  { unfold M, set_group, with_groups. cbn [groups]. intros h1 H. apply in_map_iff in H as (x & <- & Hx).
    destruct (same_path (gid x) (gid h')) eqn:E; [exists h; auto | exists x; auto]. }
  assert (FMm : forall x, find_group m x <> None -> find_group M x <> None)
    by (intros x H; rewrite FM; destruct (same_path (gid h) x); [discriminate | exact H]).
  assert (OldT : forall reg u q, task_claim reg M u q <-> task_claim reg m u q)
    by (intros reg u q; apply task_env_on; intros g' _; apply KM).
  assert (OldW : forall reg w' q, fst (fst w') <> g -> (waiter_claim reg M w' q <-> waiter_claim reg m w' q)).
  { intros reg w' q Hw. apply waiter_env_on; [apply KM | unfold main_of | unfold ends_of | intros g' _; apply KM];
      rewrite (Other _ Hw); reflexivity. }
  assert (Ts : terminal_stack (stack t) = false) by (rewrite St; destruct rest; reflexivity).
  assert (Tc : forall reg q, at_end m g = true -> reg (place_of t) q -> task_claim reg m t q).
  { intros reg q Ae R. unfold task_claim. rewrite Ts. right. rewrite St. cbn [frames_claim]. rewrite Ae. exact R. }
  assert (InM : forall u, in_machine M u -> in_machine m u)
    by (intros u [H | [H | H]]; [left; apply (in_without _ i), H | right; left; exact H | right; right; exact H]).
  set (IT := fun m' => map (fun e => trip m' (snd e)) (items m)).
  assert (EqT : forall l, Forall2 triple_equiv (map (trip m) l) (map (trip M) l)).
  { intro l. apply forall2_map_same. intros x _. split; [reflexivity | split; intro q; symmetry; apply OldT]. }
  assert (EqW : forall l, (forall w', In w' l -> fst (fst w') <> g) -> Forall2 triple_equiv (map (wtrip m) l) (map (wtrip M) l)).
  { intros l Hl. apply forall2_map_same. intros x Hx. split; [reflexivity | split; intro q; symmetry; apply OldW, Hl, Hx]. }
  assert (EqI : Forall2 triple_equiv (IT m) (IT M)).
  { unfold IT. apply forall2_map_same. intros x _. split; [reflexivity | split; intro q; symmetry; apply OldT]. }
  assert (FL1 : fresh_list (triples M) (groups M) (items M)).
  { apply (fresh_list_groups _ (groups m)); [intros h1 H; destruct (GM h1 H) as (x & Hx & E1 & _ & E3); exists x; auto |].
    change (items M) with (items m).
    destruct (List.find (fun e => same_path (fst (fst e)) g) (awaiting m)) as [[[g0 kg] u] |] eqn:Fw.
    - apply find_some in Fw as [Hw Ew]. apply same_path_true in Ew. cbn [fst] in Ew. subst g0.
      destruct (in_split _ _ Hw) as (l1 & l2 & Eaw).
      assert (Nl : forall w', In w' (l1 ++ l2) -> fst (fst w') <> g).
      { intros w' Hw' E. unfold waiters_once in W2. rewrite Eaw, map_app in W2. simpl in W2. apply NoDup_remove_2 in W2.
        apply W2. rewrite <- map_app, <- E. apply (in_map (fun e => fst (fst e))), Hw'. }
      assert (Wc : forall reg q, waiter_claim reg M (g, kg, u) q -> (at_end m g = true /\ reg (place_of t) q) \/ waiter_claim reg m (g, kg, u) q).
      { intros reg q H. unfold waiter_claim in H |- *. rewrite KM, MMg, EMg in H.
        assert (Fu : forall cur, frames_claim reg M (stack u) cur q -> frames_claim reg m (stack u) cur q)
          by (intros cur H0; apply (frames_env_on reg m M (stack u) cur q (fun g' _ => KM g')), H0).
        unfold at_end. destruct (kind_of m g); cbn beta iota in H |- *.
        all: first [ (destruct H as [H | H]; [left; split; [reflexivity | exact H] |];
                      apply Fu, frames_split in H as [H | H]; [left; split; [reflexivity | exact H] |];
                      right; right; apply (frames_mono reg reg m (stack u) (fun _ => False)); [auto | intros ? [] | exact H])
                   | (right; destruct H as [H | H]; [left; exact H | right; apply Fu, H]) ]. }
      set (Q := map (trip m) (without i (tasks m)) ++ map (wtrip m) (l1 ++ l2) ++ IT m).
      assert (P1 : Permutation (triples m) (trip m t :: wtrip m (g, kg, u) :: Q)).
      { rewrite triples_eq, Eaw. unfold Q, IT.
        apply (Permutation_trans (l' := (trip m t :: map (trip m) (without i (tasks m))) ++
                                        (wtrip m (g, kg, u) :: map (wtrip m) (l1 ++ l2)) ++ map (fun e => trip m (snd e)) (items m))).
        - apply Permutation_app; [change (trip m t :: map (trip m) (without i (tasks m))) with (map (trip m) (t :: without i (tasks m)));
                                  apply Permutation_map, without_perm, Hi |]. apply Permutation_app_tail.
          rewrite !map_app. simpl. apply Permutation_sym, Permutation_middle.
        - simpl. apply perm_skip. apply Permutation_sym, Permutation_middle. }
      pose proof (fresh_merge (trip m t) (wtrip m (g, kg, u)) (wtrip M (g, kg, u)) Q (groups m) (items m)
                   (fresh_list_perm _ _ _ _ P1 FL)) as FM1.
      assert (FQ : fresh_list (wtrip M (g, kg, u) :: Q) (groups m) (items m)).
      { apply FM1.
        - intros q H. cbn [tbeyond trip wtrip snd] in H |- *. destruct (Wc beyond q H) as [(Ae & R) | H']; [left; apply Tc | right]; assumption.
        - intros q H. cbn [tfrom ttask trip wtrip snd fst] in H |- *. destruct (Wc from q H) as [(Ae & R) | H']; [left | right; split; [exact H' | reflexivity]].
          split; [apply Tc; assumption |]. apply hole_at_outer. symmetry. apply (B7 g kg u t Hw Ae (or_introl Ht) Mt). }
      set (L' := map (trip m) (without i (tasks m)) ++ map (wtrip m) l1 ++ wtrip M (g, kg, u) :: map (wtrip m) l2 ++ IT m).
      apply (fresh_list_equiv L').
      + rewrite triples_eq. change (tasks M) with (without i (tasks m)). change (awaiting M) with (awaiting m). rewrite Eaw.
        unfold L'. rewrite !map_app. simpl. rewrite <- !app_assoc. simpl.
        apply Forall2_app; [apply EqT |]. apply Forall2_app; [apply EqW; intros w' Hw'; apply Nl, in_or_app; left; exact Hw' |].
        apply Forall2_cons; [apply triple_equiv_refl |]. apply Forall2_app; [apply EqW; intros w' Hw'; apply Nl, in_or_app; right; exact Hw' |].
        apply EqI.
      + apply (fresh_list_perm (wtrip M (g, kg, u) :: Q)); [| exact FQ]. unfold Q, L'. rewrite map_app.
        apply (Permutation_trans (Permutation_middle _ _ _)). apply Permutation_app_head.
        rewrite <- app_assoc. apply Permutation_middle.
    - set (Q := map (trip m) (without i (tasks m)) ++ map (wtrip m) (awaiting m) ++ IT m).
      assert (P1 : Permutation (triples m) (trip m t :: Q)).
      { rewrite triples_eq. unfold Q, IT. rewrite app_comm_cons. apply Permutation_app_tail.
        change (trip m t :: map (trip m) (without i (tasks m))) with (map (trip m) (t :: without i (tasks m))).
        apply Permutation_map, without_perm, Hi. }
      apply (fresh_list_equiv Q); [| apply (fresh_list_tail (trip m t)), (fresh_list_perm _ _ _ _ P1 FL)].
      rewrite triples_eq. change (tasks M) with (without i (tasks m)). change (awaiting M) with (awaiting m). unfold Q.
      apply Forall2_app; [apply EqT |]. apply Forall2_app; [| apply EqI]. apply EqW. intros w' Hw' E.
      apply (find_none _ _ Fw) in Hw'. rewrite E, same_path_refl in Hw'. discriminate. }
  assert (TF1 : try_fresh M).
  { intros u h1 Hu Ou Hh1. pose proof (in_without _ i _ Hu) as Hu'. destruct (GM h1 Hh1) as (x & Hx & _ & Ek & _). rewrite <- Ek.
    apply (Tt u x Hu'); [| exact Hx]. apply (try_opener_same m M); [exact FoM | exact KM | apply OldT | exact Ou]. }
  assert (Un1 : unopened M).
  { intros u b h1 Hu Su Ou NRu Hh1. destruct (GM h1 Hh1) as (x & Hx & _ & Ek & _). rewrite <- Ek.
    apply (Un u b x (in_without _ i _ Hu) Su Ou NRu Hx). }
  assert (Fc1 : fresh_core M).
  { split; [apply places_fresh_list; split; assumption |].
    split; [intros u H; apply TS, InM, H |]. split; [intros u H; apply Fit, InM, H | exact Un1]. }
  assert (ChM : forall x, chain M x = chain m x).
  { intro x. unfold chain. replace (length (groups M)) with (length (groups m)) by (unfold M, set_group, with_groups; cbn [groups]; rewrite length_map; reflexivity).
    apply climb_agree. intros y _. apply UM. }
  pose proof (within_chain m M ChM) as WM.
  assert (Bd1 : bodied M).
  { split; [| split; [| split; [| split; [| split; [| split]]]]].
    - intros u Hu. apply B1, (in_without _ i), Hu.
    - intros u g' Hu. rewrite WM. apply B2, (in_without _ i), Hu.
    - intro g'. change (length (filter (has_main g') (without i (tasks m))) <= 1).
      pose proof (Permutation_length (Permutation_filter (has_main g') _ _ (without_perm _ i t Hi))) as Pl.
      pose proof (B3 g') as B3g. cbn [filter] in Pl. destruct (has_main g' t); simpl in Pl; lia.
    - intros u b Hu Bu. apply B4; [apply (in_without _ i), Hu | exact Bu].
    - exact B5.
    - intros u g' Hu Mu. apply FMm, (B6 u g' (InM u Hu) Mu).
    - intros g' k u u' Hw Ae Hu' Mu'. apply (B7 g' k u u' Hw); [unfold at_end in *; rewrite KM in Ae; exact Ae | apply InM, Hu' | exact Mu']. }
  assert (I0 : inv m0).
  { apply (inv_replace m i t []); [exact I | exact Hi | intros u [] |]. exact (openers_fresh M Fc1). }
  assert (I' : inv M).
  { apply (inv_set_group m0 h h' I0 Hin eq_refl eq_refl eq_refl (incl_refl _) eq_refl).
    apply (one_maker_set m0 h h' N O Hin eq_refl). intros c Hc. left. exact Hc. }
  assert (Ng : g <> []) by (rewrite <- Gt; apply B1, Ht).
  assert (Wup : forall g0, g0 <> g -> within m (up h) g0 = within m g g0).
  { intros g0 N0. unfold within. rewrite <- Hg, (chain_climb_nonroot m h T N Hin) by (rewrite Hg; exact Ng). cbn [existsb].
    destruct (same_path g0 (gid h)) eqn:E; [apply same_path_true in E; rewrite Hg in E; contradiction | reflexivity]. }
  assert (X1 : extra M).
  { split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]].
    8: { apply (names_refine (triples m ++ region_triples m)); [exact HA |].
         intros b q Hb Bq. destruct (names_triples_cases M b Hb) as [(u & Hu & ->) | [(w & Hw & ->) | [(e & He & ->) | (w & Hw & Kw & ->)]]].
         - cbn [tfrom trip snd fst ttask] in Bq |- *. apply OldT in Bq. pose proof (in_without _ i _ Hu) as Hu'.
           exists (trip m u). split; [apply names_task, Hu' | auto].
         - change (awaiting M) with (awaiting m) in Hw. destruct w as [[g0 k0] u0].
           destruct (list_eq_dec Nat.eq_dec g0 g) as [-> | Ng0].
           + cbn [tfrom wtrip snd fst ttask] in Bq |- *. unfold waiter_claim in Bq. rewrite KM, MMg, EMg in Bq.
             assert (Fu : forall cur, frames_claim from M (stack u0) cur q -> frames_claim from m (stack u0) cur q)
               by (intros cur H0; apply (frames_env_on from m M (stack u0) cur q (fun g' _ => KM g')), H0).
             assert (Tq : at_end m g = true -> from (place_of t) q ->
                          exists a, In a (triples m ++ region_triples m) /\ tfrom a q /\ hole_at u0 q = hole_at (ttask a) q).
             { intros Ae R. exists (trip m t). split; [apply names_task, Ht | split; [apply Tc; assumption |]].
               apply hole_at_outer. symmetry. apply (B7 g k0 u0 t Hw Ae (or_introl Ht) Mt). }
             assert (Wq : waiter_claim from m (g, k0, u0) q ->
                          exists a, In a (triples m ++ region_triples m) /\ tfrom a q /\ hole_at u0 q = hole_at (ttask a) q)
               by (intro H0; exists (wtrip m (g, k0, u0)); split; [apply names_waiter, Hw | auto]).
             unfold waiter_claim in Wq. unfold at_end in Tq. destruct (kind_of m g); cbn beta iota in Bq, Tq, Wq.
             all: first [ (destruct Bq as [Bq | Bq]; [apply Tq; [reflexivity | exact Bq] |];
                           apply Fu, frames_split in Bq as [Bq | Bq]; [apply Tq; [reflexivity | exact Bq] |];
                           apply Wq; right; apply (frames_mono from from m (stack u0) (fun _ => False)); [auto | intros ? [] | exact Bq])
                        | (apply Wq; destruct Bq as [Bq | Bq]; [left; exact Bq | right; apply Fu, Bq]) ].
           + cbn [tfrom wtrip ttask] in Bq |- *. apply (OldW from (g0, k0, u0) q Ng0) in Bq.
             exists (wtrip m (g0, k0, u0)). split; [apply names_waiter, Hw | auto].
         - cbn [tfrom trip snd fst ttask] in Bq |- *. apply OldT in Bq. change (items M) with (items m) in He.
           exists (trip m (snd e)). split; [apply names_item, He | auto].
         - change (awaiting M) with (awaiting m) in Hw. rewrite KM in Kw.
           exists (region_task m w, from (fst (fst w)), beyond (fst (fst w))). split; [apply names_region; assumption |].
           cbn [tfrom ttask fst snd] in Bq |- *. split; [exact Bq |]. unfold region_task. rewrite KM. reflexivity. }
    8: { split; [intros g' k' u b Hw Kb; change (awaiting M) with (awaiting m) in Hw; rewrite KM in Kb; apply (TK g' k' u b Hw Kb) |
                 intros g' k' u Hw; change (awaiting M) with (awaiting m) in Hw; rewrite KM; apply (WS g' k' u Hw)]. }
    6: { intros g' Kg Mg. destruct (list_eq_dec Nat.eq_dec g' g) as [-> | Ng'].
         - rewrite KM in Kg. rewrite EMg. pose proof (ML t [] g rest (or_introl Ht) St (fun fr H => match H with end)) as B0.
           unfold body_level in B0. cbn [ret_place] in B0. destruct (kind_of m g); try contradiction; exact B0.
         - rewrite KM in Kg. unfold main_of in Mg. unfold ends_of. rewrite (Other g' Ng') in Mg |- *. apply (ELv g' Kg Mg). }
    6: { intros u fs g' rest0 Hu Su Bf. unfold body_level. rewrite KM. apply (ML u fs g' rest0 (InM u Hu) Su Bf). }
    - intros w0 Hw0 Kw0. change (awaiting M) with (awaiting m) in Hw0. rewrite KM in Kw0. set (g0 := fst (fst w0)) in *.
      assert (Rt : region_task M w0 = region_task m w0) by (unfold region_task; rewrite KM; reflexivity). rewrite Rt.
      pose proof (RF w0 Hw0 Kw0) as F0. fold g0 in F0.
      set (R := (region_task m w0, from g0, beyond g0)) in *.
      set (PT := fun u => negb (within m (group_of u) g0)) in *.
      set (PW := fun e : waiter => negb (same_path (fst (fst e)) g0 || within m (group_of (snd e)) g0)) in *.
      set (PI := fun e : item => negb (within m (group_of (snd e)) g0)) in *.
      apply (fresh_list_shrink _ (filter (fun h => negb (within m (gid h) g0)) (groups m)) _ (filter PI (items m))).
      { intros h1 H1. apply filter_In in H1 as [H1 W1']. destruct (GM h1 H1) as (x & Hx & E1 & _). exists x. split; [| exact E1].
        apply filter_In. split; [exact Hx |]. rewrite E1, <- WM. exact W1'. }
      { intros h1 c H1 Hc. apply filter_In in H1 as [H1 W1']. destruct (GM h1 H1) as (x & Hx & E1 & _ & E3). exists x.
        split; [apply filter_In; split; [exact Hx | rewrite E1, <- WM; exact W1'] | rewrite E3; exact Hc]. }
      { intros e He. apply filter_In in He as [He W1']. apply filter_In. split; [exact He |]. unfold PI. rewrite <- WM. exact W1'. }
      assert (OM0 : outside_triples M g0 = map (trip M) (filter PT (without i (tasks m))) ++ map (wtrip M) (filter PW (awaiting m)) ++
                                          map (fun e => trip M (snd e)) (filter PI (items m))).
      { unfold outside_triples. change (tasks M) with (without i (tasks m)). change (awaiting M) with (awaiting m). change (items M) with (items m).
        rewrite (filter_ext (fun t => negb (within M (group_of t) g0)) PT) by (intro; unfold PT; rewrite WM; reflexivity).
        rewrite (filter_ext (fun e => negb (same_path (fst (fst e)) g0 || within M (group_of (snd e)) g0)) PW) by (intro; unfold PW; rewrite WM; reflexivity).
        rewrite (filter_ext (fun e => negb (within M (group_of (snd e)) g0)) PI) by (intro; unfold PI; rewrite WM; reflexivity). reflexivity. }
      assert (EqT0 : forall l, Forall2 triple_equiv (map (trip m) l) (map (trip M) l)).
      { intro l. apply forall2_map_same. intros x _. split; [reflexivity | split; intro q; symmetry; apply OldT]. }
      assert (EqW0 : forall l, (forall w', In w' l -> fst (fst w') <> g) -> Forall2 triple_equiv (map (wtrip m) l) (map (wtrip M) l)).
      { intros l Hl. apply forall2_map_same. intros x Hx. split; [reflexivity | split; intro q; symmetry; apply OldW, Hl, Hx]. }
      assert (EqI0 : Forall2 triple_equiv (map (fun e => trip m (snd e)) (filter PI (items m))) (map (fun e => trip M (snd e)) (filter PI (items m)))).
      { apply forall2_map_same. intros x _. split; [reflexivity | split; intro q; symmetry; apply OldT]. }
      assert (Pp0 : Permutation (filter PT (tasks m)) (filter PT (t :: without i (tasks m)))) by (apply Permutation_filter, without_perm, Hi).
      assert (OTm : outside_triples m g0 = map (trip m) (filter PT (tasks m)) ++ map (wtrip m) (filter PW (awaiting m)) ++
                                           map (fun e => trip m (snd e)) (filter PI (items m))) by reflexivity.
      destruct (within m g g0) eqn:Wt0.
      + (* [t] inside: nothing outside changes *)
        assert (Nw : forall w', In w' (filter PW (awaiting m)) -> fst (fst w') <> g).
        { intros [[g1 k1] u1] Hw' E. cbn [fst] in E. subst g1. apply filter_In in Hw' as [Hw' Pw]. unfold PW in Pw. cbn [fst snd] in Pw.
          destruct (same_path g g0) eqn:E0; [discriminate |]. assert (N0 : g <> g0) by (intro E1; rewrite E1, same_path_refl in E0; discriminate).
          rewrite (W1 g k1 u1 h Hw' Fh), (Wup g0 (fun E1 => N0 (eq_sym E1))), Wt0 in Pw. discriminate. }
        apply (fresh_list_equiv (R :: map (trip m) (filter PT (without i (tasks m))) ++ map (wtrip m) (filter PW (awaiting m)) ++
                                     map (fun e => trip m (snd e)) (filter PI (items m)))).
        { rewrite OM0. constructor; [apply triple_equiv_refl |]. apply Forall2_app; [apply EqT0 | apply Forall2_app; [apply EqW0, Nw | exact EqI0]]. }
        apply (fresh_list_perm (R :: outside_triples m g0)); [| exact F0].
        apply perm_skip. unfold outside_triples. fold PT PW PI. apply Permutation_app_tail. apply Permutation_map.
        simpl in Pp0. unfold PT at 2 in Pp0. rewrite Gt, Wt0 in Pp0. exact Pp0.
      + (* [t] outside, and with it its group's waiter *)
        assert (N0 : g <> g0).
        { intro E1. rewrite <- E1 in Wt0. unfold within in Wt0. rewrite (proj2 (existsb_exists _ _)) in Wt0; [discriminate |].
          exists g. split; [apply chain_head | apply same_path_refl]. }
        assert (Pt : PT t = true) by (unfold PT; rewrite Gt, Wt0; reflexivity).
        destruct (List.find (fun e => same_path (fst (fst e)) g) (awaiting m)) as [[[g1 kg] u] |] eqn:Fw0.
        * apply find_some in Fw0 as [HwG Ew]. apply same_path_true in Ew. cbn [fst] in Ew. subst g1.
          destruct (in_split _ _ HwG) as (l1 & l2 & Eaw0).
          assert (Nl0 : forall w', In w' (l1 ++ l2) -> fst (fst w') <> g).
          { intros w' Hw' E. unfold waiters_once in W2. rewrite Eaw0, map_app in W2. simpl in W2. apply NoDup_remove_2 in W2.
            apply W2. rewrite <- map_app, <- E. apply (in_map (fun e => fst (fst e))), Hw'. }
          assert (Pe0 : PW (g, kg, u) = true).
          { unfold PW. cbn [fst snd]. rewrite (W1 g kg u h HwG Fh), (Wup g0 (fun E1 => N0 (eq_sym E1))), Wt0.
            destruct (same_path g g0) eqn:E0; [apply same_path_true in E0; contradiction | reflexivity]. }
          assert (Wc0 : forall reg q, waiter_claim reg M (g, kg, u) q -> (at_end m g = true /\ reg (place_of t) q) \/ waiter_claim reg m (g, kg, u) q).
          { intros reg q H. unfold waiter_claim in H |- *. rewrite KM, MMg, EMg in H.
            assert (Fu : forall cur, frames_claim reg M (stack u) cur q -> frames_claim reg m (stack u) cur q)
              by (intros cur H0; apply (frames_env_on reg m M (stack u) cur q (fun g' _ => KM g')), H0).
            unfold at_end. destruct (kind_of m g); cbn beta iota in H |- *.
            all: first [ (destruct H as [H | H]; [left; split; [reflexivity | exact H] |];
                          apply Fu, frames_split in H as [H | H]; [left; split; [reflexivity | exact H] |];
                          right; right; apply (frames_mono reg reg m (stack u) (fun _ => False)); [auto | intros ? [] | exact H])
                       | (right; destruct H as [H | H]; [left; exact H | right; apply Fu, H]) ]. }
          set (Q0 := map (trip m) (filter PT (without i (tasks m))) ++ map (wtrip m) (filter PW (l1 ++ l2)) ++
                    map (fun e => trip m (snd e)) (filter PI (items m))).
          assert (P10 : Permutation (R :: outside_triples m g0) (trip m t :: wtrip m (g, kg, u) :: R :: Q0)).
          { rewrite OTm, Eaw0, !filter_app. cbn [filter]. rewrite Pe0. unfold Q0. rewrite filter_app.
            simpl in Pp0. rewrite Pt in Pp0.
            apply (Permutation_trans (l' := R :: (trip m t :: map (trip m) (filter PT (without i (tasks m)))) ++
                                            (wtrip m (g, kg, u) :: map (wtrip m) (filter PW l1 ++ filter PW l2)) ++
                                            map (fun e => trip m (snd e)) (filter PI (items m)))).
            - apply perm_skip. apply Permutation_app.
              + change (trip m t :: map (trip m) (filter PT (without i (tasks m)))) with (map (trip m) (t :: filter PT (without i (tasks m)))).
                apply Permutation_map, Pp0.
              + apply Permutation_app_tail. rewrite !map_app. simpl. apply Permutation_sym, Permutation_middle.
            - simpl. apply (Permutation_trans (perm_swap _ _ _)). apply perm_skip.
              apply (Permutation_trans (perm_skip _ (Permutation_sym (Permutation_middle _ _ _)))).
              apply (Permutation_trans (perm_swap _ _ _)). apply perm_skip. rewrite !map_app. reflexivity. }
          pose proof (fresh_merge (trip m t) (wtrip m (g, kg, u)) (wtrip M (g, kg, u)) (R :: Q0) _ _
                       (fresh_list_perm _ _ _ _ P10 F0)) as FM10.
          assert (FQ0 : fresh_list (wtrip M (g, kg, u) :: R :: Q0) (filter (fun h => negb (within m (gid h) g0)) (groups m)) (filter PI (items m))).
          { apply FM10.
            - intros q H. cbn [tbeyond trip wtrip snd] in H |- *. destruct (Wc0 beyond q H) as [(Ae & R0) | H']; [left; apply Tc | right]; assumption.
            - intros q H. cbn [tfrom ttask trip wtrip snd fst] in H |- *. destruct (Wc0 from q H) as [(Ae & R0) | H']; [left | right; split; [exact H' | reflexivity]].
              split; [apply Tc; assumption |]. apply hole_at_outer. symmetry. apply (B7 g kg u t HwG Ae (or_introl Ht) Mt). }
          set (L0 := map (trip m) (filter PT (without i (tasks m))) ++ map (wtrip m) (filter PW l1) ++ wtrip M (g, kg, u) ::
                     map (wtrip m) (filter PW l2) ++ map (fun e => trip m (snd e)) (filter PI (items m))).
          apply (fresh_list_equiv (R :: L0)).
          { rewrite OM0, Eaw0, filter_app. cbn [filter]. rewrite Pe0. unfold L0. rewrite !map_app. cbn [map]. rewrite <- !app_assoc. cbn [app].
            constructor; [apply triple_equiv_refl |]. apply Forall2_app; [apply EqT0 |]. apply Forall2_app.
            - apply EqW0. intros w' Hw'. apply Nl0, in_or_app. left. apply filter_In in Hw' as [Hw' _]. exact Hw'.
            - apply Forall2_cons; [apply triple_equiv_refl |]. apply Forall2_app; [| exact EqI0].
              apply EqW0. intros w' Hw'. apply Nl0, in_or_app. right. apply filter_In in Hw' as [Hw' _]. exact Hw'. }
          apply (fresh_list_perm (wtrip M (g, kg, u) :: R :: Q0)); [| exact FQ0].
          apply (Permutation_trans (perm_swap _ _ _)). apply perm_skip. unfold L0, Q0. rewrite filter_app, map_app.
          apply (Permutation_trans (Permutation_middle _ _ _)). apply Permutation_app_head.
          rewrite <- app_assoc. apply Permutation_middle.
        * set (Q0 := map (trip m) (filter PT (without i (tasks m))) ++ map (wtrip m) (filter PW (awaiting m)) ++
                    map (fun e => trip m (snd e)) (filter PI (items m))).
          assert (P10 : Permutation (R :: outside_triples m g0) (trip m t :: R :: Q0)).
          { apply (Permutation_trans (l' := R :: trip m t :: Q0)); [| apply perm_swap]. apply perm_skip.
            unfold outside_triples, Q0. fold PT PW PI. rewrite app_comm_cons. apply Permutation_app_tail.
            simpl in Pp0. rewrite Pt in Pp0.
            change (trip m t :: map (trip m) (filter PT (without i (tasks m)))) with (map (trip m) (t :: filter PT (without i (tasks m)))).
            apply Permutation_map, Pp0. }
          apply (fresh_list_equiv (R :: Q0)); [| apply (fresh_list_tail (trip m t)), (fresh_list_perm _ _ _ _ P10 F0)].
          rewrite OM0. constructor; [apply triple_equiv_refl |]. apply Forall2_app; [apply EqT0 | apply Forall2_app; [| exact EqI0]].
          apply EqW0. intros w' Hw' E. apply filter_In in Hw' as [Hw' _].
          apply (find_none _ _ Fw0) in Hw'. rewrite E, same_path_refl in Hw'. discriminate.
    - intros u g' Hu Mu. rewrite WM. apply (MA u g' (InM u Hu) Mu).
    - intros g' k' u HwG. rewrite KM. apply (WP g' k' u HwG).
    - intros w0 q HwG. rewrite KM. apply (NB w0 q HwG).
    - apply (round_starts_same m); [intros h1 H1; destruct (GM h1 H1) as (x0 & Hx & E1 & E2 & _); exists x0; auto | intros w0 Hw0; exact Hw0 | exact RS]. }
  split; [exact I' | split; [exact Fc1 | split; [exact Bd1 | exact X1]]].
Qed.

Lemma fresh_regroup m i t h h' ts :
  full m -> nth_error (tasks m) i = Some t -> In h (groups m) ->
  gid h' = gid h -> up h' = up h -> kind h' = kind h -> main h' = main h -> ends h' = ends h ->
  (forall c, In c (made h') -> In c (made h) \/
     (exists q0, task_claim from m t q0 /\ (forall t', In t' ts -> ~ task_claim from m t' q0) /\ c = hole_at t q0)) ->
  gid h = group_of t \/ made h' = made h ->
  (forall t', In t' ts -> group_of t' = group_of t) ->
  (forall t', In t' ts ->
     (forall q, task_claim from m t' q -> task_claim from m t q) /\
     (forall q, task_claim beyond m t' q -> task_claim beyond m t q) /\
     (forall q, task_claim from m t' q -> hole_at t' q = hole_at t q) /\
     terminal_shape t' /\ task_fit t') ->
  apart (map (task_claim from m) ts) ->
  (forall t', In t' ts -> try_opener (replace (set_group m h') i ts) t' -> try_opener m t /\ block_of t' = block_of t) ->
  (forall t' b, In t' ts -> stack t' = [BlockOf b] -> open_of t' = [] -> (forall r, prog_of t' <> Ret r) ->
     stack t = [BlockOf b] /\ open_of t = [] /\ forall r, prog_of t <> Ret r) ->
  (forall t', In t' ts ->
     (exists fs, backs fs /\ stack t' = fs ++ stack t) \/ (exists fs, backs fs /\ stack t = fs ++ stack t') \/
     (forall fr, In fr (stack t') -> nonbody fr)) ->
  (forall g, length (filter (has_main g) ts) <= length (filter (has_main g) [t])) ->
  (forall t', In t' ts -> forall g, In (MainOf g) (stack t') -> outermost (hole_keys t') = outermost (hole_keys t)) ->
  (forall t', In t' ts -> ret_ok t t') ->
  fresh (replace (set_group m h') i ts) /\ placed (replace (set_group m h') i ts).
Proof.
  intros Fm Hi Hin Hg Hu Hk Hm He Hmade Hwh Gr HN AN Op Bl Sk Cn HK Rk. pose proof (nth_error_In _ _ Hi) as Ht.
  pose proof Fm as ((W & _) & ((PF & _) & Bd & X)). pose proof W as (_ & N & O & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IA & OT & _).
  destruct (set_group_facts m h h' N Hin Hg Hu Hk Hm He) as (E & Fo & Up & Gi & Gk).
  set (m1 := replace (set_group m h') i ts).
  assert (F1 : fresh_core m1).
  { apply (fresh_step m m1 i t ts []); try reflexivity; try assumption.
    - apply Fm.
    - intros h1 Hh1. apply (proj2 (Gk h1 Hh1)).
    - intro g. rewrite <- (Fo g). apply (sg_frame_of (set_group m h') m1 eq_refl).
    - intros h1 c Hh1 Hc. destruct (proj1 (Gk h1 Hh1)) as [-> | H1]; [| left; exists h1; auto].
      destruct (Hmade c Hc) as [D | D]; [left; exists h; auto | right; rewrite app_nil_r; exact D].
    - rewrite app_nil_r. exact HN.
    - rewrite app_nil_r. exact AN.
    - intros e [].
    - intros t' Ht' Ot'. left. apply Op; assumption. }
  assert (B1 : bodied m1).
  { apply (bodied_step m m1 i t ts Bd Hi eq_refl); [exact Up | | | exact Cn | intros e He0; left; exact He0 | reflexivity | | | exact HK].
    1: { intros x a. unfold within. rewrite (sg_chain (set_group m h') m1 eq_refl). unfold chain.
         replace (length (groups (set_group m h'))) with (length (groups m)) by (rewrite <- !(length_map gid), Gi; reflexivity).
         rewrite (climb_agree _ (set_group m h') m x); [reflexivity |]. intros y _. symmetry. apply Up. }
    3: { intro g. change (kind_of (set_group m h') g = kind_of m g). apply (proj1 E). }
    2: { intros g H. apply found_in_gids. change (In g (map gid (groups (set_group m h')))). rewrite Gi. apply found_in_gids, H. } intros t' Ht'. split; [apply Gr, Ht' | apply Sk, Ht']. }
  assert (X1 : extra m1).
  { assert (Ch : forall g, chain m1 g = chain m g).
    { intro g. rewrite (sg_chain (set_group m h') m1 eq_refl). unfold chain.
      replace (length (groups (set_group m h'))) with (length (groups m)) by (rewrite <- !(length_map gid), Gi; reflexivity).
      apply climb_agree. intros y _. apply Up. }
    assert (HM : forall h1 c, In h1 (groups m1) -> In c (made h1) ->
       (exists h0, In h0 (groups m) /\ gid h0 = gid h1 /\ In c (made h0)) \/
       (gid h1 = group_of t /\ exists q0, task_claim from m t q0 /\ (forall t', In t' ts -> ~ task_claim from m t' q0) /\
                                         c = hole_at t q0)).
    { intros h1 c Hh1 Hc. destruct (proj1 (Gk h1 Hh1)) as [-> | H1]; [| left; exists h1; auto].
      destruct (Hmade c Hc) as [D | D]; [left; exists h; auto |].
      destruct Hwh as [Ew | Ew]; [right; split; [rewrite Hg; exact Ew | exact D] | left; exists h; rewrite <- Ew; auto]. }
    apply (extra_step m m1 i t ts [] (proj2 Fm) Hi E eq_refl eq_refl eq_refl (fun h1 Hh1 => proj2 (Gk h1 Hh1)) Ch); rewrite ?app_nil_r.
    - exact Gr.
    - exact HM.
    - intros t' Ht'. destruct (HN t' Ht') as (H1 & H2 & H3 & _). auto.
    - exact AN.
    - intros e [].
    - intros t' Ht' g. apply (main_from t t' g), Sk, Ht'.
    - exact Rk. }
  split; [split; [assumption | split; assumption] |].
  split; [unfold names_once; change (NoDup (map gid (groups (set_group m h')))); rewrite Gi; exact N |].
  split.
  { change (one_maker (set_group m h')). apply (one_maker_set m h h'); try assumption.
    intros c Hc. destruct (Hmade c Hc) as [D | (q0 & C0 & _ & ->)]; [left; exact D | right].
    intros x Hx. apply (proj1 (proj2 (proj2 PF)) (t, task_claim from m t) q0 x); [| exact C0 | exact Hx].
    unfold claimants. apply in_or_app. left. apply (in_map (fun t => (t, task_claim from m t))), Ht. }
  split; [apply openers_fresh, F1 |]. split; [exact IA |].
  destruct (set_group_reshape m h h' N Hin Hg) as (G & Pid & P).
  change (one_try (set_group m h')). apply (rs_one_try m (set_group m h') _ G); [| exact OT].
  intros x Hx. destruct (P x Hx) as [-> | ->]; [reflexivity |]. rewrite Hg, same_path_refl. exact Hk.
Qed.


Lemma full_new_cell m i t kd k m1 :
  reached m -> full m -> nth_error (tasks m) i = Some t -> prog_of t = Ask (NewCell kd) k -> step_task m i t = Some m1 -> full m1.
Proof.
  intros R Fm Hi P S. pose proof S as S0. pose proof (nth_error_In _ _ Hi) as Ht. destruct (task_facts m t Fm Ht) as (Sh & Ft).
  pose proof Ft as (F1 & F2 & _).
  assert (NR : forall r, prog_of t <> Ret r) by (intros r E; rewrite P in E; discriminate).
  assert (Ts : terminal_stack (stack t) = false) by (apply live_stack; [exact Sh | intros q us k' E; rewrite P in E; discriminate | exact NR]).
  unfold Machine.step_task in S. rewrite P in S. injection S as <-.
  set (n := cell_name kd (map fst (open_of t)) (place_of t)) in *.
  assert (Mv : full (replace m i [goes_on t (k (Ok n))])).
  { apply (full_moved m i t); try assumption; try reflexivity; [right; reflexivity | rewrite Ts; discriminate]. }
  destruct kd; [| exact Mv]. destruct (find_group m (group_of t)) as [h |] eqn:F; [| exact Mv].
  apply find_group_some in F as [Hin Hid].
  set (h' := Group (gid h) (up h) (kind h) (layer h) (n :: made h) (main h) (ends h) (frozen h)).
  destruct (fresh_regroup m i t h h' [goes_on t (k (Ok n))]) as (Fr & Pl); try assumption; try reflexivity.
  - intros c [<- | Hc]; [right | left; exact Hc]. exists (place_of t). split; [apply claim_place; [exact Ts | exact NR | apply from_refl, F1] |].
    split.
    + intros u [<- | []]. apply (claim_after m t); try reflexivity; [rewrite Ts; discriminate | apply fit_nested, Ft | exact F2 | apply before_at_refl, F1].
    + unfold n, hole_at. rewrite (hole_keys_live t Ts). reflexivity.
  - left. exact Hid.
  - intros u [<- | []]. reflexivity.
  - intros u [<- | []]. apply moved_ok; try assumption; try reflexivity; [right; reflexivity | rewrite Ts; discriminate].
  - simpl. split; [intros b [] | exact Logic.I].
  - intros u [<- | []] (_ & _ & O3 & _). cbn [place_of goes_on] in O3. destruct (place_of t); discriminate.
  - intros u b [<- | []] St. cbn [stack goes_on] in St. rewrite St in Ts. discriminate.
  - intros u [<- | []]. left. exists []. split; [intros fr [] | reflexivity].
  - intro g. apply count_one. reflexivity.
  - intros u [<- | []] g' _. reflexivity.
  - intros u [<- | []]. apply ret_ok_moved; [reflexivity | right; reflexivity].
  - split; [| exact Fr]. apply (step_new_cell m i t Hole k _ R (proj1 Fm) Hi P S0 Pl).
Qed.

Lemma full_tell m i t f v k m1 :
  reached m -> full m -> nth_error (tasks m) i = Some t -> prog_of t = Tell f v k -> step_task m i t = Some m1 -> full m1.
Proof.
  intros R Fm Hi P S. assert (En : stepped improve final whole cells_of shape_of rule declare m m1) by (left; exists i, t; split; assumption).
  pose proof (nth_error_In _ _ Hi) as Ht. destruct (task_facts m t Fm Ht) as (Sh & Ft). pose proof Fm as (I & _).
  assert (NR : forall r, prog_of t <> Ret r) by (intros r E; rewrite P in E; discriminate).
  assert (Ts : terminal_stack (stack t) = false) by (apply live_stack; [exact Sh | intros q us k' E; rewrite P in E; discriminate | exact NR]).
  assert (Mv : full (replace m i [stays t k])).
  { apply (full_moved m i t); try assumption; try reflexivity; [left; reflexivity | rewrite Ts; discriminate]. }
  unfold Machine.step_task in S. rewrite P in S.
  set (g := group_of t) in *. set (c := fact_code f) in *.
  destruct (negb (holds_no_hole cells_of f v)); [injection S as <-; apply (step_conflict m); assumption |].
  destruct (made_here m g c) eqn:Mh.
  - destruct (told_in improve shape_of m g c v) as [m1' |] eqn:T; [| injection S as <-; apply (step_conflict m); assumption].
    injection S as <-. unfold told_in in T.
    destruct (match held_in improve m (upto_round m (chain m g)) c with
              | Some w => match improve c w v with Some _ => true | None => false end | None => true end) eqn:Fits;
      simpl in T; [| discriminate].
    assert (Fit : match held_in improve m (upto_round m (chain m g)) c with Some w => improve c w v <> None | None => True end).
    { destruct (held_in improve m (upto_round m (chain m g)) c); [| exact Logic.I]. destruct (improve c n v); [discriminate | discriminate]. }
    assert (Done : forall x, m1' = tell_in m g c x ->
              ((find (layer_of m g) c = None /\ x = v) \/ (exists o, find (layer_of m g) c = Some o /\ improve c o v = Some x)) ->
              full (replace m1' i [stays t k])).
    { intros x E Hx. subst m1'. assert (Fg : find_group m g <> None) by (apply (task_group_found m t); assumption).
      destruct (find_group m g) as [h |] eqn:F; [| contradiction]. pose proof F as F'. apply find_group_some in F' as [Hin Hid].
      assert (Et : tell_in m g c x = set_group m (told_group h c x)) by (unfold tell_in; rewrite F; reflexivity).
      destruct (fresh_regroup m i t h (told_group h c x) [stays t k]) as (Fr & Pl); try assumption; try reflexivity.
      - intros c' Hc. left. exact Hc.
      - right. reflexivity.
      - intros u [<- | []]. reflexivity.
      - intros u [<- | []]. apply moved_ok; try assumption; try reflexivity; [left; reflexivity | rewrite Ts; discriminate].
      - simpl. split; [intros b [] | exact Logic.I].
      - intros u [<- | []] Ou. split; [| reflexivity].
        apply (try_same_place m (replace (set_group m (told_group h c x)) i [stays t k]) t (stays t k)); try reflexivity; try assumption.
        + intro g0. rewrite <- (proj1 (proj2 (set_group_facts m h (told_group h c x) (proj1 (proj2 (proj1 I))) Hin eq_refl eq_refl eq_refl eq_refl eq_refl)) g0).
          apply (sg_frame_of (set_group m (told_group h c x)) (replace (set_group m (told_group h c x)) i [stays t k]) eq_refl).
        + intro g0. apply (proj1 (proj1 (set_group_facts m h (told_group h c x) (proj1 (proj2 (proj1 I))) Hin eq_refl eq_refl eq_refl eq_refl eq_refl)) g0).
        + intros q H. apply (claim_replace from (set_group m (told_group h c x)) i [stays t k]) in H.
          apply (task_env from m (set_group m (told_group h c x)) (stays t k) q) in H;
            [| apply (proj1 (set_group_facts m h (told_group h c x) (proj1 (proj2 (proj1 I))) Hin eq_refl eq_refl eq_refl eq_refl eq_refl))].
          apply (claim_moved from m t (stays t k) q eq_refl NR); [rewrite Ts; discriminate | intros q' Hq; exact Hq | exact H].
      - intros u b [<- | []] St. cbn [stack stays] in St. rewrite St in Ts. discriminate.
      - intros u [<- | []]. left. exists []. split; [intros fr [] | reflexivity].
      - intro g0. apply count_one. reflexivity.
      - intros u [<- | []] g' _. reflexivity.
      - intros u [<- | []]. apply ret_ok_moved; [reflexivity | left; reflexivity].
      - rewrite Et. split; [| exact Fr]. apply (step_one_task (set_group m (told_group h c x)) i t); [| exact Hi | reflexivity | exact Pl].
        rewrite <- Et. apply (inv_tell m t c v x); try assumption. fold g. rewrite Et. apply Pl. }
    destruct (find (layer_of m g) c) as [o |] eqn:Fo.
    + destruct (improve c o v) as [x |] eqn:Ex; [| discriminate]. destruct (Nat.eqb x o); injection T as <-.
      * exact Mv.
      * apply (Done x eq_refl). right. exists o. auto.
    + injection T as <-. apply (Done v eq_refl). left. auto.
  - destruct (negb _ || _); [injection S as <-; apply (step_conflict m); assumption |].
    destruct (negb (made_around m g c)); [discriminate |].
    destruct (held improve m g c) as [w |]; [| discriminate].
    destruct (improve c w v) as [u |]; [| injection S as <-; apply (step_conflict m); assumption].
    destruct (Nat.eqb u w); [injection S as <-; exact Mv | discriminate].
Qed.

Lemma full_check m i t q us a k m1 :
  reached m -> full m -> nth_error (tasks m) i = Some t -> prog_of t = Check q us a k -> step_task m i t = Some m1 -> full m1.
Proof.
  intros R Fm Hi P S. pose proof S as S0. unfold Machine.step_task in S. rewrite P in S.
  destruct (Nat.eqb (stage (declare q)) 0) eqn:St; injection S as <-.
  - apply (full_check_now m i t q us a k); assumption.
  - destruct (check_later_fresh m i t q us a k Fm Hi P) as (Fr & Pl). split; [| exact Fr].
    apply (step_check m i t q us a k _ R (proj1 Fm) Hi P); [| exact Pl]. rewrite <- S0. unfold Machine.step_task. rewrite P, St. reflexivity.
Qed.

Lemma step_task_full m i t m1 :
  reached m -> full m -> nth_error (tasks m) i = Some t -> step_task m i t = Some m1 -> full m1.
Proof.
  intros R Fm Hi S. assert (En : stepped improve final whole cells_of shape_of rule declare m m1) by (left; exists i, t; split; assumption).
  pose proof (nth_error_In _ _ Hi) as Ht. destruct (task_facts m t Fm Ht) as (Sh & Ft).
  pose proof S as S0. unfold Machine.step_task in S.
  assert (Mv : forall t', stack t' = stack t -> open_of t' = open_of t -> group_of t' = group_of t -> stage_of t' = stage_of t ->
                 (place_of t' = place_of t \/ place_of t' = advance (place_of t)) ->
                 (terminal_stack (stack t) = true -> exists r, prog_of t' = Ret r) -> (forall r, prog_of t <> Ret r) ->
                 full (replace m i [t'])).
  { intros t' A B C D0 D E NR. apply (full_moved m i t t'); assumption. }
  destruct (prog_of t) as [r | q k | f v k | q us a k | p body k | body k] eqn:P.
  - assert (Gm : forall g0 rest, stack t = MainOf g0 :: rest -> group_of t = g0).
    { intros g0 rest E. rewrite E in S. destruct (same_path (group_of t) g0) eqn:Eg; [apply same_path_true in Eg; exact Eg | discriminate]. }
    assert (Ub : forall b, stack t = [BlockOf b] -> up_of m (group_of t) = []).
    { intros b E. rewrite E in S. destruct (same_path (up_of m (group_of t)) []) eqn:Eu; [apply same_path_true in Eu; exact Eu |].
      rewrite !orb_true_r in S. discriminate. }
    assert (B : back_to improve declare m i t r = m1).
    { destruct (stack t) as [| [] [|]]; try (injection S; auto; fail).
      all: try (destruct (same_path _ _); [injection S; auto | discriminate]).
      destruct (_ || _); [discriminate | injection S; auto]. }
    subst m1. unfold back_to in *. destruct (stack t) as [| [k q sc fo op pl st | g | q a | b] rest] eqn:St.
    + apply (no_task_shapes m i t); assumption.
    + destruct q as [q |].
      * apply (full_pop_some m i t r k q sc fo op pl st rest); assumption.
      * apply (full_pop_none m i t r k sc fo op pl st rest); assumption.
    + destruct (find_group m g) as [h |] eqn:F; [| apply (no_task_shapes m i t); assumption].
      assert (Hd : hd_error (stack t) = Some (MainOf g)) by (rewrite St; reflexivity).
      destruct r as [v | d].
      * destruct (round_kept declare _) eqn:K; [apply (step_round_kept m i t (Ok v) g h v); try assumption; exact (Gm g rest eq_refl) |].
        apply (step_main_set m i t (Ok v) g h); try assumption; exact (Gm g rest eq_refl).
      * apply (step_main_set m i t (Refused d) g h); try assumption; exact (Gm g rest eq_refl).
    + destruct (agrees declare q a r); [apply (no_task_shapes m i t); assumption | apply (step_conflict m); assumption].
    + assert (Ue : up_of m (group_of t) = []).
      { destruct rest as [| fr rest']; [exact (Ub b eq_refl) |]. exfalso.
        destruct Fm as (_ & _ & (_ & _ & _ & B4 & _) & _). destruct (B4 t b Ht ltac:(rewrite St; left; reflexivity)) as (fs & Bf & E).
        rewrite St in E. destruct fs as [| f fs]; [simpl in E; injection E as E'; discriminate E' |].
        simpl in E. injection E as Ef _. destruct (Bf f (or_introl eq_refl)) as (k & q & sc & fo & op & pl & st & E2). congruence. }
      apply (step_block_leaves m i t r b); try assumption. rewrite St. reflexivity.
  - assert (NR : forall r, Ask q k <> Ret r) by discriminate.
    assert (TL : (forall q' us' k', Ask q k <> Ask (Ruled q' us') k') -> terminal_stack (stack t) = false).
    { intro A. apply live_stack; [exact Sh | rewrite P; exact A | rewrite P; exact NR]. }
    assert (Rd : forall q' us' k' (o : result), Ask q k = Ask (Ruled q' us') k' -> terminal_stack (stack t) = true -> exists r, prog_of (goes_on t (k' o)) = Ret r).
    { intros q' us' k' o E Ts. rewrite E in P. rewrite (terminal_k t q' us' k' Sh P Ts). exists o. reflexivity. }
    destruct q as [f v | f | q us | | l | l | l | c | kd].
    + destruct (seen improve m t (fact_code f)) as [w |]; [| discriminate].
      destruct (at_least improve (fact_code f) v w); [| discriminate]. injection S as <-.
      apply Mv; try reflexivity; [left; reflexivity | rewrite TL; [discriminate | intros; discriminate] | exact NR].
    + destruct (seen improve m t (fact_code f)) as [w |]; [| discriminate].
      destruct (final (fact_code f) w); [| discriminate]. injection S as <-.
      apply Mv; try reflexivity; [left; reflexivity | rewrite TL; [discriminate | intros; discriminate] | exact NR].
    + injection S as <-. destruct (_ && _).
      * apply Mv; try reflexivity; [right; reflexivity | apply (Rd q us k), eq_refl | exact NR].
      * unfold enter_rule. destruct (view_of (scope_of t) us) as [v |] eqn:V;
          [| apply Mv; try reflexivity; [right; reflexivity | apply (Rd q us k), eq_refl | exact NR]].
        destruct (find (open_of t) (key_of q v)) as [[a |] |] eqn:Fd;
          try (apply Mv; try reflexivity; [right; reflexivity | apply (Rd q us k), eq_refl | exact NR]).
        destruct (assumed (declare q)) as [x |] eqn:As.
        -- pose proof (step_round_opens m i t q us k v x R Fm Hi P V Fd As) as H. unfold enter_rule in H. rewrite V, Fd, As in H. exact H.
        -- apply (full_enter_plain m i t q us k v); assumption.
    + injection S as <-. apply Mv; try reflexivity; [left; reflexivity | rewrite TL; [discriminate | intros; discriminate] | exact NR].
    + injection S as <-. apply Mv; try reflexivity; [left; reflexivity | rewrite TL; [discriminate | intros; discriminate] | exact NR].
    + injection S as <-. apply Mv; try reflexivity; [left; reflexivity | rewrite TL; [discriminate | intros; discriminate] | exact NR].
    + injection S as <-. apply Mv; try reflexivity; [left; reflexivity | rewrite TL; [discriminate | intros; discriminate] | exact NR].
    + injection S as <-. apply Mv; try reflexivity; [left; reflexivity | rewrite TL; [discriminate | intros; discriminate] | exact NR].
    + apply (full_new_cell m i t kd k); assumption.
  - apply (full_tell m i t f v k); assumption.
  - apply (full_check m i t q us a k); assumption.
  - assert (NR : forall r, prog_of t <> Ret r) by (rewrite P; discriminate).
    assert (Ts : terminal_stack (stack t) = false) by (apply live_stack; [exact Sh | rewrite P; discriminate | exact NR]).
    destruct (entered_put t p) as [[sc' fo'] |]; injection S as <-.
    + apply (full_put m i t p body k sc' fo'); assumption.
    + apply Mv; try reflexivity; [right; reflexivity | rewrite Ts; discriminate | intros r' E; discriminate].
  - destruct (Nat.ltb 0 (stage_of t)) eqn:St; [discriminate |]. injection S as <-.
    apply Nat.ltb_ge in St. apply (step_attempt_opens m i t body k); [assumption | assumption | assumption | assumption | lia].
Qed.


Lemma group_step_cases m g m1 :
  group_step m g = Some m1 ->
  (exists i t body k, nth_error (tasks m) i = Some t /\ prog_of t = Attempt body k /\ m1 = attempted m i t body k Trial) \/
  (exists why r, m1 = ended m g why r) \/
  (exists v, m1 = keep improve shape_of m g v) \/
  (exists h q key x y start, find_group m g = Some h /\ kind h = Round q key x start /\ m1 = again m g q key y start) \/
  (exists j a s t, nth_error (items m) j = Some (a, s, t) /\ m1 = with_items (with_tasks m (t :: tasks m)) (without j (items m))) \/
  (exists c, m1 = drop (with_said m (waited m c ++ said m)) c None) \/
  (exists c, to_freeze whole m g = Some c /\ m1 = freeze improve whole m g c).
Proof.
  unfold Machine.group_step. cbv zeta. destruct (negb (settled _ _ _ _ _ m g)); [discriminate |].
  destruct (find_group m g) as [h |] eqn:Fh; [| discriminate]. destruct (deferring _ _ _ _ _ m h); [discriminate |].
  destruct (least_at _ _ (tasks m)) as [i |].
  { destruct (nth_error (tasks m) i) as [t |] eqn:Hi; [| discriminate].
    destruct (prog_of t) as [| | | | | body k] eqn:P; try discriminate. intro E; injection E as <-. left. exists i, t, body, k. auto. }
  set (refuse := match least (fun a b => earlier a b) (stuck_inside m g) with
                 | Some c => Some (drop (with_said m (waited m c ++ said m)) c None) | None => None end).
  set (fz := if existsb (fun e => same_path (attempt_of m (fst (fst e))) g) (items m) then None
             else option_map (freeze improve whole m g) (to_freeze whole m g)).
  assert (Hr : forall m1, match fz with Some _ => fz | None => refuse end = Some m1 ->
                 (exists c, m1 = drop (with_said m (waited m c ++ said m)) c None) \/
                 (exists c, to_freeze whole m g = Some c /\ m1 = freeze improve whole m g c)).
  { intros m2 E. destruct fz as [x |] eqn:Ef.
    - right. injection E as <-. unfold fz in Ef. destruct (existsb _ _); [discriminate |].
      destruct (to_freeze _ _ _) as [c |]; [| discriminate]. injection Ef as <-. exists c. split; reflexivity.
    - left. unfold refuse in E. destruct (least _ _) as [c |]; [| discriminate]. injection E as <-. exists c. reflexivity. }
  set (choose := match least_at (fun e => same_path (attempt_of m (fst (fst e))) g) before_item (items m) with
                 | Some j => match nth_error (items m) j with
                             | Some (_, _, t) => Some (with_items (with_tasks m (t :: tasks m)) (without j (items m)))
                             | None => None end
                 | None => None end).
  assert (Hc : forall m1, choose = Some m1 -> exists j a s t, nth_error (items m) j = Some (a, s, t) /\
                 m1 = with_items (with_tasks m (t :: tasks m)) (without j (items m))).
  { intros m2 E. unfold choose in E. destruct (least_at _ _ _) as [j |]; [| discriminate].
    destruct (nth_error (items m) j) as [[[a s] t] |] eqn:Hj; [| discriminate]. injection E as <-. exists j, a, s, t. auto. }
  clearbody refuse choose fz.
  assert (Ho : forall o m1, match choose with Some _ => choose | None => o end = Some m1 ->
                 (exists j a s t, nth_error (items m) j = Some (a, s, t) /\ m1 = with_items (with_tasks m (t :: tasks m)) (without j (items m))) \/
                 o = Some m1).
  { intros o m2 E. destruct choose as [x |] eqn:Ec; [left; apply Hc; assumption | right; assumption]. }
  intro E. destruct (main h) as [[v | d] |]; destruct (kind h) as [| q | b | | | q key x start] eqn:Kh; cbv beta in E.
  all: first [ discriminate
    | (injection E as <-; right; left; eexists; eexists; reflexivity)
    | (injection E as <-; right; right; left; eexists; reflexivity)
    | (destruct (join_of _ _ _); injection E as <-;
         [right; right; right; left; exists h; eexists; eexists; exists x; eexists; exists start; split; [reflexivity | split; [exact Kh | reflexivity]] |
          right; left; eexists; eexists; reflexivity])
    | (destruct (Hr _ E) as [[c ->] | [c [Tz ->]]]; do 5 right; [left; exists c; reflexivity | right; exists c; split; [exact Tz | reflexivity]])
    | (destruct (Ho _ _ E) as [C | C]; [right; right; right; right; left; exact C |];
       first [ (destruct (Hr _ C) as [[c ->] | [c [Tz ->]]]; do 5 right; [left; exists c; reflexivity | right; exists c; split; [exact Tz | reflexivity]])
             | (destruct (negb _); [injection C as <-; right; right; left; eexists; reflexivity |
                                    destruct (Hr _ C) as [[c ->] | [c [Tz ->]]]; do 5 right;
                                      [left; exists c; reflexivity | right; exists c; split; [exact Tz | reflexivity]]]) ]) ].
Qed.

Lemma group_step_shape m g m1 :
  group_step m g = Some m1 ->
  (exists i t body k, nth_error (tasks m) i = Some t /\ prog_of t = Attempt body k /\ m1 = attempted m i t body k Trial) \/
  (exists why r, m1 = ended m g why r) \/
  (exists v, m1 = keep improve shape_of m g v) \/
  (exists h q key x y start, find_group m g = Some h /\ kind h = Round q key x start /\ m1 = again m g q key y start) \/
  (exists j a s t, nth_error (items m) j = Some (a, s, t) /\ m1 = with_items (with_tasks m (t :: tasks m)) (without j (items m))) \/
  (exists c, m1 = drop (with_said m (waited m c ++ said m)) c None) \/
  (exists c, m1 = freeze improve whole m g c).
Proof.
  intro S. destruct (group_step_cases m g m1 S) as [H | [H | [H | [H | [H | [H | (c & _ & E)]]]]]];
    [left | right; left | do 2 right; left | do 3 right; left | do 4 right; left | do 5 right; left | do 6 right; exists c]; assumption.
Qed.

(* ------------------------------------------------------------ a freeze and the fault *)

Lemma without_last {A} (l : list A) x : without (length l) (l ++ [x]) = l.
Proof.
  unfold without. rewrite firstn_app, firstn_all, Nat.sub_diag, skipn_all2 by (rewrite length_app; simpl; lia).
  simpl. rewrite !app_nil_r. reflexivity.
Qed.

(* A task put first, unchanged. *)
Lemma full_rotate m i t : full m -> nth_error (tasks m) i = Some t -> full (replace m i [t]).
Proof.
  intros Fm Hi. destruct (task_facts m t Fm (nth_error_In _ _ Hi)) as (Sh & Ft).
  apply (full_replace m i t [t]); try assumption.
  - intros u [<- | []]. reflexivity.
  - intros u [<- | []]. split; [auto | split; [auto | split; [auto | split; assumption]]].
  - simpl. split; [intros b [] | exact Logic.I].
  - intros u [<- | []] Ou. left. split; [| reflexivity].
    apply (try_opener_env m (replace m i [t]) t); [split; [| split]; intro; reflexivity | intro g; apply (sg_frame_of m (replace m i [t]) eq_refl) | exact Ou].
  - intros u b [<- | []] S1 O1 NR1. auto.
  - intros u [<- | []]. left. exists []. split; [intros fr [] | reflexivity].
  - intro g. apply le_n.
  - intros u [<- | []] g' _. reflexivity.
  - intros u [<- | []]. apply ret_ok_moved; [reflexivity | left; reflexivity].
Qed.

(* A change made to each task by itself, the others as they are, is made
   to all of them: the last task not yet changed is changed and put first,
   and after as many rotations as there are tasks they are in their order
   again. *)
Lemma full_rotations M f :
  (forall N i t, full N -> nth_error (tasks N) i = Some t -> full (replace N i [f t])) ->
  forall l s, full (with_tasks M (map f s ++ l)) -> full (with_tasks M (map f (l ++ s))).
Proof.
  intros Step l. induction l as [| x l IH] using rev_ind; intros s H; [rewrite app_nil_r in H; exact H |].
  set (N := with_tasks M (map f s ++ l ++ [x])) in H.
  assert (Hi : nth_error (tasks N) (length (map f s ++ l)) = Some x).
  { unfold N, with_tasks. cbn [tasks]. rewrite app_assoc, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  pose proof (Step N _ x H Hi) as H1.
  assert (E : replace N (length (map f s ++ l)) [f x] = with_tasks M (map f (x :: s) ++ l)).
  { unfold replace, N, with_tasks. cbn [tasks groups awaiting items aside verdicts said steps].
    rewrite (app_assoc (map f s) l [x]), without_last. reflexivity. }
  rewrite E in H1. rewrite <- app_assoc. exact (IH (x :: s) H1).
Qed.

Lemma full_map M f :
  full M -> (forall N i t, full N -> nth_error (tasks N) i = Some t -> full (replace N i [f t])) ->
  full (with_tasks M (map f (tasks M))).
Proof. intros F Step. rewrite <- (app_nil_r (tasks M)). apply (full_rotations M f Step (tasks M) []). destruct M. exact F. Qed.

(* A group freezes a fact read whole and answers its readers. The group
   changes only in what it froze, which no invariant reads: it is set in
   place beside a task kept as it is, put back after. Each reader then
   goes on in place, as a read answered does. A fact to freeze is one a
   task waits to read, so there is a task. *)
Lemma gstep_freeze m g c : full m -> to_freeze whole m g = Some c -> full (freeze improve whole m g c).
Proof.
  intros Fm Tz. unfold freeze. destruct (find_group m g) as [h |] eqn:Fh; [| exact Fm].
  destruct (held_whole _ _ m g c) as [v |]; [| exact Fm]. cbv zeta.
  set (h' := Group (gid h) (up h) (kind h) (layer h) (made h) (main h) (ends h) ((c, v) :: frozen h)).
  set (M := set_group m h').
  assert (Ne : tasks m <> []) by (intro E; unfold to_freeze in Tz; rewrite E in Tz; discriminate).
  destruct (exists_last Ne) as (l & t & El).
  pose proof Fm as ((W & _) & _). pose proof W as (_ & N & _).
  apply find_group_some in Fh as [Hin _].
  assert (Hi : nth_error (tasks m) (length l) = Some t) by (rewrite El, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  destruct (task_facts m t Fm (nth_error_In _ _ Hi)) as (Sh & Ft).
  destruct (set_group_facts m h h' N Hin eq_refl eq_refl eq_refl eq_refl eq_refl) as (E & Fo & _).
  destruct (fresh_regroup m (length l) t h h' [t] Fm Hi Hin eq_refl eq_refl eq_refl eq_refl eq_refl) as (Fr & Pl).
  - intros c0 Hc. left. exact Hc.
  - right. reflexivity.
  - intros u [<- | []]. reflexivity.
  - intros u [<- | []]. split; [auto | split; [auto | split; [auto | split; assumption]]].
  - simpl. split; [intros b [] | exact Logic.I].
  - intros u [<- | []] Ou. split; [| reflexivity].
    apply (try_opener_env m (replace M (length l) [t]) t); [exact E | | exact Ou].
    intro g0. rewrite <- (Fo g0). apply (sg_frame_of M (replace M (length l) [t]) eq_refl).
  - intros u b [<- | []] S1 O1 NR1. auto.
  - intros u [<- | []]. left. exists []. split; [intros fr [] | reflexivity].
  - intro g0. apply le_n.
  - intros u [<- | []] g' _. reflexivity.
  - intros u [<- | []]. apply ret_ok_moved; [reflexivity | left; reflexivity].
  - assert (IM : inv M).
    { apply (inv_set_group m h h' (proj1 Fm) Hin eq_refl eq_refl eq_refl (incl_refl _) eq_refl). exact (proj1 (proj2 Pl)). }
    assert (F1 : full (replace M (length l) [t])).
    { split; [| exact Fr]. apply (inv_replace M (length l) t [t] IM Hi); [intros u [<- | []]; reflexivity | exact (proj1 (proj2 (proj2 Pl)))]. }
    assert (FM : full M).
    { assert (R : replace M (length l) [t] = with_tasks M (map id [t] ++ l)).
      { unfold replace. change (tasks M) with (tasks m). rewrite El, without_last. reflexivity. }
      rewrite R in F1. pose proof (full_rotations M id (fun N0 i0 t0 F0 H0 => full_rotate N0 i0 t0 F0 H0) l [t] F1) as F2.
      rewrite map_id, <- El in F2. exact F2. }
    apply (full_map M (answered m g c v) FM). intros N0 j u F0 J. unfold answered.
    destruct (prog_of u) as [r | q k | f0 v0 k | q us a k | p body k | body k] eqn:P; try (apply full_rotate; assumption).
    destruct q as [f0 v0 | f0 | q us | | l0 | l0 | l0 | c0 | kd]; try (apply full_rotate; assumption).
    destruct (_ && _); [| apply full_rotate; assumption].
    assert (NR : forall r, prog_of u <> Ret r) by (intros r E0; rewrite P in E0; discriminate).
    destruct (task_facts N0 u F0 (nth_error_In _ _ J)) as (Shu & _).
    assert (Ts : terminal_stack (stack u) = false) by (apply live_stack; [exact Shu | rewrite P; discriminate | exact NR]).
    apply (full_moved N0 j u); try reflexivity; try assumption; [left; reflexivity | rewrite Ts; discriminate].
Qed.

Lemma nodup_map_filter {A B} (f : A -> B) (p : A -> bool) l : NoDup (map f l) -> NoDup (map f (filter p l)).
Proof.
  induction l as [| x l IH]; simpl; intro Nd; [constructor |]. apply NoDup_cons_iff in Nd as [Nx Nd].
  destruct (p x); simpl; [| apply IH, Nd]. constructor; [| apply IH, Nd].
  intro H. apply Nx. apply in_map_iff in H as (y & <- & Hy). apply filter_In in Hy as [Hy _]. apply in_map, Hy.
Qed.

(* A frozen fact moved: the run faults, and Root alone is left, as it
   was. With no task, waiter, item or aside, what is left to hold is of
   Root alone. *)
Lemma step_fault m why : reached m -> full m -> full (faulted m why).
Proof.
  intros _ Fm. set (M := faulted m why).
  pose proof Fm as ((W & _ & (Kr0 & _)) & _). pose proof W as ((T1 & T2 & _) & N & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & OT & _).
  destruct (find_group m []) as [hr |] eqn:Fr; [| contradiction].
  assert (Kr : kind hr = Root) by (unfold kind_of in Kr0; rewrite Fr in Kr0; exact Kr0).
  assert (Ur : up hr = []) by (unfold up_of in T2; rewrite Fr in T2; exact T2).
  assert (Gr : gid hr = []) by (apply find_group_some in Fr; apply Fr).
  assert (HG : forall h, In h (groups M) -> h = hr).
  { intros h H. apply filter_In in H as [H E]. apply same_path_true in E.
    pose proof (find_gid m h N H) as F. rewrite E, Fr in F. injection F as ->. reflexivity. }
  assert (InR : In hr (groups M)).
  { apply filter_In. apply find_group_some in Fr as [H E]. split; [exact H | rewrite E; reflexivity]. }
  assert (FM : forall x, find_group M x = if same_path x [] then Some hr else None).
  { intro x. unfold find_group. cbn [groups M faulted]. destruct (same_path x []) eqn:Ex.
    - apply same_path_true in Ex. subst x. rewrite find_filter_out by auto. exact Fr.
    - apply find_filter_none. intros y Hy. apply same_path_true in Hy. rewrite Hy. exact Ex. }
  assert (KM : forall x, kind_of M x = Root) by (intro x; unfold kind_of; rewrite FM; destruct (same_path x []); [exact Kr | reflexivity]).
  assert (UM : forall x, up_of M x = []) by (intro x; unfold up_of; rewrite FM; destruct (same_path x []); [exact Ur | reflexivity]).
  assert (LM : forall x, x <> [] -> layer_of M x = []).
  { intros x Hx. unfold layer_of. rewrite FM. destruct (same_path x []) eqn:E; [apply same_path_true in E; contradiction | reflexivity]. }
  assert (Ch : forall x, chain M x = [x] \/ (x <> [] /\ chain M x = [x; []])).
  { intro x. unfold chain. destruct (length (groups M)) as [| n] eqn:L; [destruct (groups M); [contradiction | discriminate] |].
    simpl. rewrite UM. destruct (list_eq_dec Nat.eq_dec x []) as [-> | Hne]; [left; reflexivity |].
    destruct (same_path [] x) eqn:E; [apply same_path_true in E; symmetry in E; contradiction |].
    right. split; [assumption |]. rewrite climb_root by apply UM. reflexivity. }
  assert (C : forall reg, claimants reg M = []) by reflexivity.
  split; [split; [| split] | split; [split; [| split; [| split]] | split]].
  - split; [split; [| split; [| split]] |].
    { rewrite FM. discriminate. } { apply UM. }
    { intros h H Ne. rewrite (HG h H), Gr in Ne. contradiction. }
    { intros h H. rewrite (HG h H), Gr. apply chain_head. }
    split; [apply nodup_map_filter, N |].
    split; [intros c0 h1 h2 H1 H2 _ _; rewrite (HG h1 H1), (HG h2 H2); reflexivity |].
    split; [intros h q H K; rewrite (HG h H), Kr in K; discriminate |].
    split; [intros h H K; rewrite (HG h H), Kr in K; discriminate |].
    split; [intros g0 k t0 h []; fail |]. split; [constructor |]. split; [intros e [] |].
    split; [intros h H; rewrite (HG h H), Kr; exact Logic.I |].
    split; [split; intros ? [] |]. split; [constructor |].
    split; [split; [intros e [] | intros h H K; rewrite (HG h H), Kr in K; discriminate] |].
    split; [intros x ts gs ws its xs [] |]. split; [constructor |]. split; [constructor |].
    split; [split; apply nodup_flat_map_filter, OT |].
    intros g0 f. apply join_all_short.
    assert (Up : forall l, upto_round M l = l).
    { induction l as [| x l IH]; simpl; [reflexivity |]. rewrite KM, IH. reflexivity. }
    rewrite Up. unfold on_groups. destruct (Ch g0) as [-> | [Hne ->]]; simpl.
    + destruct (find (layer_of M g0) f); simpl; lia.
    + rewrite (LM g0 Hne). simpl. destruct (find (layer_of M []) f); simpl; lia.
  - intros h f v H Ne. rewrite (HG h H), Gr in Ne. contradiction.
  - split; [apply KM | split; [intros e [] | intros h q H K; rewrite (HG h H), Kr in K; discriminate]].
  - split; [| split; [| split; [| split; [| split]]]]; rewrite ?C.
    + intros i j a b q Ha. destruct i; discriminate.
    + intros a h [].
    + intros a q h [].
    + intros a b q q' [].
    + intros a e [].
    + intros t h [].
  - intros t [[] | [[] | []]].
  - intros t [[] | [[] | []]].
  - intros t b h [].
  - split; [intros t [] |]. split; [intros t g0 [] |]. split; [intro g0; simpl; lia |].
    split; [intros t b [] |]. split; [intros e [] |]. split; [intros t g0 [[] | [[] | []]] |]. intros g0 k u t [].
  - split; [intros w [] |]. split; [intros t g0 [[] | [[] | []]] |]. split; [intros g0 k u [] |].
    split; [intros w q [] |]. split; [intros h q key x s H K; rewrite (HG h H), Kr in K; discriminate |].
    split; [intros g0 K; rewrite KM in K; destruct K |]. split; [intros t fs g0 rest [[] | [[] | []]] |].
    split; [intros a b q q' [] |]. split; [intros g0 k u b [] |]. intros g0 k u [].
Qed.

Lemma fresh_list_items L G I I' : incl I' I -> fresh_list L G I -> fresh_list L G I'.
Proof. intros S (A & B & C & D & E). split; [exact A | split; [exact B | split; [exact C | split; [exact D |]]]]. intros x e Hx He. apply E, S, He; exact Hx. Qed.


(* ------------------------------------------------------------ a round started again *)

Lemma ag_tree m M n g kd :
  tree m -> names_once m -> find_group m n = None -> find_group m g <> None ->
  groups M = Group n g kd [] [] None [] [] :: groups m -> tree M.
Proof.
  intros T N Fn Fg G. pose proof (ag_root m M n g kd T Fn G) as Rn.
  assert (Hgn : g <> n) by (intro E; subst; contradiction).
  pose proof (ag_found_mono m M n g kd G) as Fm. pose proof (ag_found_old m n Fn) as Fo.
  assert (Gin : forall h', In h' (groups M) -> h' = Group n g kd [] [] None [] [] \/ In h' (groups m)) by (intros h' H; rewrite G in H; destruct H; auto).
  assert (Up : forall h, In h (groups m) -> find_group m (up h) <> None).
  { intros h Hin. rewrite <- (up_of_gid m h N Hin). destruct (up_of_root_or_found m (gid h) T) as [-> | H]; [apply T | assumption]. }
  apply tree_intro.
  - apply Fm. apply T.
  - rewrite (ag_up_of_old m M n g kd G) by (apply not_eq_sym; exact Rn). apply T.
  - intros h' Hh' Hne. destruct (Gin h' Hh') as [-> | Hin]; simpl.
    + split; [apply Fm; assumption | assumption].
    + split; [apply Fm, Up, Hin | apply T; assumption].
  - intros h' Hh'. exists (length (groups M)). change (In [] (chain M (gid h'))). destruct (Gin h' Hh') as [-> | Hin]; simpl.
    + rewrite (ag_chain_new m M n g kd T Fn Fg G). right. apply chain_root_all, T.
    + rewrite (ag_chain_old m M n g kd T Fn G) by (apply Fo; rewrite (find_gid m h' N Hin); discriminate).
      apply chain_root_all, T.
Qed.

Lemma upto_round_ext m m' l : (forall y, In y l -> kind_of m' y = kind_of m y) -> upto_round m' l = upto_round m l.
Proof.
  induction l as [| y l IH]; intro H; simpl; [reflexivity |].
  rewrite H by (left; reflexivity). rewrite IH by (intros z Hz; apply H; right; exact Hz). reflexivity.
Qed.

Lemma upto_frame_ext m m' l : (forall y, In y l -> through m' y = through m y) -> upto_frame m' l = upto_frame m l.
Proof.
  induction l as [| y l IH]; intro H; simpl; [reflexivity |].
  rewrite H by (left; reflexivity). rewrite IH by (intros z Hz; apply H; right; exact Hz). reflexivity.
Qed.


Lemma apart_filter {A} (h : A -> list nat -> Prop) (p : A -> bool) l : apart (map h l) -> apart (map h (filter p l)).
Proof.
  induction l as [| a l IH]; simpl; [auto |]. intros [H1 H2]. destruct (p a); simpl; [split; [| apply IH, H2] | apply IH, H2].
  intros b Hb. apply H1. apply in_map_iff in Hb as (z & <- & Hz). apply filter_In in Hz as [Hz _]. apply in_map, Hz.
Qed.

Lemma apart_filter_map {A} (f : A -> triple) p l : apart (map tfrom (map f l)) -> apart (map tfrom (map f (filter p l))).
Proof. rewrite !map_map. apply apart_filter. Qed.

Lemma in_filter_map {A} (f : A -> triple) p l a : In a (map tfrom (map f (filter p l))) -> In a (map tfrom (map f l)).
Proof.
  rewrite !map_map. intro H. apply in_map_iff in H as (z & <- & Hz). apply filter_In in Hz as [Hz _].
  apply (in_map (fun x => tfrom (f x))), Hz.
Qed.

(* The discipline holds of what stays when each kind of claimant is
   filtered. *)
Lemma fresh_list_filter3 {A B C} (f1 : A -> triple) (f2 : B -> triple) (f3 : C -> triple) l1 l2 l3 p1 p2 p3 G I :
  fresh_list (map f1 l1 ++ map f2 l2 ++ map f3 l3) G I ->
  fresh_list (map f1 (filter p1 l1) ++ map f2 (filter p2 l2) ++ map f3 (filter p3 l3)) G I.
Proof.
  intros (A0 & B0 & C0 & D0 & E0).
  assert (S : forall x, In x (map f1 (filter p1 l1) ++ map f2 (filter p2 l2) ++ map f3 (filter p3 l3)) ->
                        In x (map f1 l1 ++ map f2 l2 ++ map f3 l3)).
  { intros x H. rewrite !in_app_iff in H |- *.
    destruct H as [H | [H | H]]; apply in_map_iff in H as (z & <- & Hz); apply filter_In in Hz as [Hz _];
      [left | right; left | right; right]; apply in_map, Hz. }
  split; [| split; [intros x h Hx; apply B0, S, Hx | split; [intros x q h Hx; apply C0, S, Hx |
          split; [intros x y q q' Hx Hy; apply D0; apply S; assumption | intros x e Hx; apply E0, S, Hx]]]].
  rewrite !map_app in A0 |- *. apply apart_app in A0 as (A1 & A2 & X1). apply apart_app in A2 as (A2 & A3 & X2).
  apply apart_app. split; [apply apart_filter_map, A1 |]. split.
  - apply apart_app. split; [apply apart_filter_map, A2 | split; [apply apart_filter_map, A3 |]].
    intros a b q Ha Hb. apply (X2 a b q); [apply (in_filter_map _ _ _ _ Ha) | apply (in_filter_map _ _ _ _ Hb)].
  - intros a b q Ha Hb. apply (X1 a b q); [apply (in_filter_map _ _ _ _ Ha) |].
    apply in_app_iff in Hb as [Hb | Hb]; apply in_or_app; [left | right]; apply (in_filter_map _ _ _ _ Hb).
Qed.


Lemma filter_filter_imp {A} (p q : A -> bool) l : (forall x, In x l -> q x = true -> p x = true) -> filter q (filter p l) = filter q l.
Proof.
  induction l as [| a l IH]; intro H; simpl; [reflexivity |]. assert (IH' := IH (fun x Hx => H x (or_intror Hx))).
  destruct (p a) eqn:P; simpl; destruct (q a) eqn:Q; rewrite ?IH'; try reflexivity.
  rewrite (H a (or_introl eq_refl) Q) in P. discriminate.
Qed.

(* A place ending in [i] is from the first place under [i]. *)
Lemma from_zero_last y i : y <> [] -> from [0; i] (y ++ [i]).
Proof. intro Ny. destruct (exists_last Ny) as (x0 & h' & ->). exists x0, h'. split; [lia | rewrite <- app_assoc; reflexivity]. Qed.

Lemma from_under_zero p : p <> [] -> from p (0 :: p).
Proof. destruct p as [| h r]; [contradiction |]. intros _. exists [0], h. split; [lia | reflexivity]. Qed.

(* Two places from which one place is reached: one is from the other. *)
Lemma from_meet a b q : from a q -> from b q -> from a b \/ from b a.
Proof.
  destruct a as [| ha ra]; [contradiction |]. destruct b as [| hb rb]; [contradiction |].
  intros (x & h1 & L1 & E1) (y & h2 & L2 & E2). rewrite E1 in E2. apply app_eq_app in E2 as (l & [[Ex El] | [Ey El]]).
  - destruct l as [| l0 ls]; cbn [app] in El.
    + injection El as -> ->. destruct (Nat.le_gt_cases ha hb) as [H | H]; [left; exists [], hb; split; [exact H | reflexivity] |].
      right. exists [], ha. split; [lia | reflexivity].
    + injection El as -> ->. left. exists (hb :: ls), h1. split; [exact L1 | reflexivity].
  - destruct l as [| l0 ls]; cbn [app] in El.
    + injection El as -> ->. destruct (Nat.le_gt_cases ha hb) as [H | H]; [left; exists [], hb; split; [exact H | reflexivity] |].
      right. exists [], ha. split; [lia | reflexivity].
    + injection El as -> ->. right. exists (ha :: ls), h2. split; [exact L2 | reflexivity].
Qed.


Lemma outside_in_triples m g z : In z (outside_triples m g) -> In z (triples m).
Proof.
  unfold outside_triples. rewrite triples_eq, !in_app_iff. intros [H | [H | H]]; apply in_map_iff in H as (w & <- & Hw); apply filter_In in Hw as [Hw _].
  - left. apply in_map, Hw.
  - right; left. apply in_map, Hw.
  - right; right. apply (in_map (fun e => trip m (snd e))), Hw.
Qed.

(* A round whose answer moved what it assumes starts again: [g] is
   cleared with everything inside it, and made anew, empty, with the
   task its rule starts as. What is outside [g] reads as in [m]; [g]
   reads as in [m] but for its layer, now empty, and its start. *)
Section Again.
Variables (m : machine) (hg : group) (q key x y : nat) (start : task).
Hypotheses (I : inv m) (Fx : fresh m) (Hin : In hg (groups m)) (Hne : gid hg <> []) (K : kind hg = Round q key x start).
Let g := gid hg.
Let begun := Task (prog_of start) (stack start) (scope_of start) (forces_of start) ((key, Some y) :: tl (open_of start))
                  g (place_of start) (stage_of start).
Let kd := Round q key y begun.
Let G := Group g (up_of m g) kd [] [] None [] [].
Let X := cleared m g.
Let M := again m g q key y start.

Lemma ga_groups : groups M = G :: groups X.
Proof. reflexivity. Qed.

Lemma ga_tasks : tasks M = begun :: filter (fun t => negb (within m (group_of t) g)) (tasks m).
Proof. reflexivity. Qed.

Lemma ga_awaiting : awaiting M = filter (fun e => same_path (fst (fst e)) g || negb (within m (group_of (snd e)) g)) (awaiting m).
Proof. reflexivity. Qed.

Lemma ga_items : items M = filter (fun e => negb (within m (fst (fst e)) g)) (items m).
Proof. reflexivity. Qed.

Lemma ga_aside : aside M = filter (fun e => negb (within m (trial_of e) g)) (aside m).
Proof. reflexivity. Qed.

Lemma ga_T : tree m.
Proof. apply I. Qed.
Lemma ga_N : names_once m.
Proof. apply I. Qed.

Lemma ga_Wg : within m g g = true.
Proof. apply within_iff, chain_head. Qed.

Lemma ga_Fhg : find_group m g = Some hg.
Proof. apply find_gid; [apply ga_N | exact Hin]. Qed.

Lemma ga_Ug : up_of m g = up hg.
Proof. apply up_of_gid; [apply ga_N | exact Hin]. Qed.

Lemma ga_chain_g : chain m g = g :: chain m (up hg).
Proof. apply chain_climb_nonroot; [apply ga_T | apply ga_N | exact Hin | exact Hne]. Qed.

Lemma ga_Uo : within m (up hg) g = false.
Proof.
  destruct (within m (up hg) g) eqn:W; [| reflexivity]. apply within_iff in W. exfalso.
  pose proof ga_T as T. pose proof (proj1 (proj2 (proj2 T)) hg Hin Hne) as [_ Nu].
  apply Nu. apply (chain_antisym m (up hg) g T); [rewrite ga_chain_g; right; apply chain_head | exact W].
Qed.

Lemma ga_Xtree : tree X.
Proof. apply cl_tree; [apply ga_T | apply ga_N | exact Hne]. Qed.

Lemma ga_FXg : find_group X g = None.
Proof. apply cl_find_in, ga_Wg. Qed.

Lemma ga_FXu : find_group X (up_of m g) <> None.
Proof.
  unfold X. rewrite ga_Ug, cl_find_out by (try apply ga_Uo; try apply ga_T; try apply ga_N; try exact Hne). pose proof ga_T as T. rewrite <- ga_Ug.
  destruct (up_of_root_or_found m g T) as [-> | H]; [apply T | exact H].
Qed.

Lemma ga_tree : tree M.
Proof. apply (ag_tree X M g (up_of m g) kd ga_Xtree (cl_names m g ga_N) ga_FXg ga_FXu ga_groups). Qed.

Lemma ga_find_new : find_group M g = Some G.
Proof. apply (ag_find_new X M g (up_of m g) kd ga_groups). Qed.

Lemma ga_find_old z : z <> g -> find_group M z = if within m z g then None else find_group m z.
Proof. intro H. rewrite (ag_find_old X M g (up_of m g) kd ga_groups z H). apply cl_find. Qed.

Lemma ga_find_out z : within m z g = false -> find_group M z = find_group m z.
Proof.
  intro W. assert (H : z <> g) by (intro E; subst z; rewrite ga_Wg in W; discriminate).
  rewrite ga_find_old, W by exact H. reflexivity.
Qed.

Lemma ga_find_in z : z <> g -> within m z g = true -> find_group M z = None.
Proof. intros H W. rewrite ga_find_old, W by exact H. reflexivity. Qed.

Lemma ga_kind_out z : within m z g = false -> kind_of M z = kind_of m z.
Proof. intro W. unfold kind_of. rewrite ga_find_out by exact W. reflexivity. Qed.

Lemma ga_kind_g : kind_of M g = kd.
Proof. unfold kind_of. rewrite ga_find_new. reflexivity. Qed.

Lemma ga_layer_out z : within m z g = false -> layer_of M z = layer_of m z.
Proof. intro W. unfold layer_of. rewrite ga_find_out by exact W. reflexivity. Qed.

Lemma ga_chain_out z : within m z g = false -> chain M z = chain m z.
Proof.
  intro W. assert (H : z <> g) by (intro E; subst z; rewrite ga_Wg in W; discriminate).
  rewrite (ag_chain_old X M g (up_of m g) kd ga_Xtree ga_FXg ga_groups z H). apply cl_chain; [apply ga_T | apply ga_N | exact Hne | exact W].
Qed.

Lemma ga_chain_new : chain M g = chain m g.
Proof.
  rewrite (ag_chain_new X M g (up_of m g) kd ga_Xtree ga_FXg ga_FXu ga_groups), ga_chain_g, ga_Ug. f_equal.
  apply cl_chain; [apply ga_T | apply ga_N | exact Hne | apply ga_Uo].
Qed.

(* Off [g]'s inside, a group is outside it or is [g]. *)
Definition ga_out z := z = g \/ within m z g = false.

Lemma ga_out_chain z w : ga_out z -> In w (chain m z) -> ga_out w.
Proof.
  intros [-> | Wz] Hw.
  - rewrite ga_chain_g in Hw. destruct Hw as [<- | Hw]; [left; reflexivity | right]. apply (out_chain m g (up hg)); [apply ga_T | apply ga_Uo | exact Hw].
  - right. apply (out_chain m g z); [apply ga_T | exact Wz | exact Hw].
Qed.

Lemma ga_chain z : ga_out z -> chain M z = chain m z.
Proof. intros [-> | W]; [apply ga_chain_new | apply ga_chain_out, W]. Qed.

Lemma ga_through z : ga_out z -> through M z = through m z.
Proof.
  intros [-> | W]; unfold through; [rewrite ga_kind_g; unfold kind_of; rewrite ga_Fhg, K; reflexivity | rewrite ga_kind_out by exact W; reflexivity].
Qed.

Lemma ga_within z a : ga_out z -> within M z a = within m z a.
Proof. intro O. unfold within. rewrite ga_chain by exact O. reflexivity. Qed.

Lemma ga_groups_in h' : In h' (groups M) -> h' = G \/ (In h' (groups m) /\ within m (gid h') g = false).
Proof.
  rewrite ga_groups. intros [<- | H]; [left; reflexivity | right]. apply (cl_groups m g) in H. exact H.
Qed.

Lemma ga_tasks_in u : In u (tasks M) -> u = begun \/ (In u (tasks m) /\ within m (group_of u) g = false).
Proof. rewrite ga_tasks. intros [<- | H]; [left; reflexivity | right]. apply filter_In in H as [H W]. apply negb_true_iff in W. auto. Qed.

Lemma ga_items_in e : In e (items M) <-> In e (items m) /\ within m (fst (fst e)) g = false.
Proof. rewrite ga_items, filter_In, negb_true_iff. reflexivity. Qed.

Lemma ga_aside_in e : In e (aside M) <-> In e (aside m) /\ within m (trial_of e) g = false.
Proof. rewrite ga_aside, filter_In, negb_true_iff. reflexivity. Qed.

(* A waiter kept waits outside [g], for [g] or for a group outside it. *)
Lemma ga_waiter_out e : In e (awaiting M) ->
  In e (awaiting m) /\ within m (group_of (snd e)) g = false /\ (fst (fst e) = g \/ within m (fst (fst e)) g = false).
Proof.
  rewrite ga_awaiting. intro He. apply filter_In in He as [He P]. split; [exact He |].
  pose proof I as ((T & N & _ & _ & _ & W1 & _ & W3 & _) & _).
  destruct (find_group m (fst (fst e))) as [h0 |] eqn:F0; [| exfalso; apply (W3 e He F0)].
  destruct e as [[g0 k0] t0]. cbn [fst snd] in *. pose proof (W1 g0 k0 t0 h0 He F0) as Gt.
  pose proof F0 as F0'. apply find_group_some in F0' as [H0 E0].
  destruct (same_path g0 g) eqn:Eg.
  - apply same_path_true in Eg. subst g0. rewrite ga_Fhg in F0. injection F0 as <-. rewrite Gt. split; [apply ga_Uo | left; reflexivity].
    - cbn in P. apply negb_true_iff in P. split; [exact P | right].
    destruct (within m g0 g) eqn:W; [| reflexivity]. exfalso.
    assert (Ng : g0 <> []) by (intro E; subst g0; pose proof (cl_root m g T Hne) as R0; unfold g in *; congruence).
    rewrite <- E0 in W, Ng, Eg. apply within_iff in W. rewrite (chain_climb_nonroot m h0 T N H0 Ng) in W.
    destruct W as [W | W]; [rewrite W, same_path_refl in Eg; discriminate |].
    rewrite <- Gt in W. rewrite (proj2 (within_iff m (group_of t0) g) W) in P. discriminate.
Qed.


Lemma ga_kind_hg : kind_of m g = Round q key x start.
Proof. unfold kind_of. rewrite ga_Fhg. exact K. Qed.

Lemma ga_inv : inv M.
Proof.
  pose proof I as ((T & N & O & B & F & W1 & W2 & W3 & W4 & (I1 & I2) & A1 & A2 & A3 & OA & IA & OT & C) & Lw & Xr & Xi & Xb).
  pose proof ga_tree as TM. pose proof ga_Wg as Wg.
  assert (Gne : forall z, within m z g = false -> z <> g) by (intros z W E; subst z; rewrite Wg in W; discriminate).
  assert (Gup : forall h', In h' (groups m) -> within m (gid h') g = false -> within m (up h') g = false)
    by (intros h' H W; apply (cl_up_out m g T N Hne h' H W)).
  assert (Rg : within m [] g = false) by (apply (cl_root m g T Hne)).
  split; [split |].
  - exact TM.
  - split.
    { unfold names_once. rewrite ga_groups. cbn [map]. constructor; [| apply (cl_names m g N)].
      intro H. apply (found_in_gids X g) in H. apply H, ga_FXg. }
    split.
    { intros c h1 h2 H1 H2 C1 C2. destruct (ga_groups_in h1 H1) as [-> | [H1' _]]; [destruct C1 |].
      destruct (ga_groups_in h2 H2) as [-> | [H2' _]]; [destruct C2 | apply (O c h1 h2); assumption]. }
    split.
    { intros h' q' Hh' Hk. destruct (ga_groups_in h' Hh') as [-> | [Hh'' _]]; [discriminate | apply (B h' q' Hh'' Hk)]. }
    split.
    { intros h' Hh' Hk. destruct (ga_groups_in h' Hh') as [-> | [Hh'' Wh]]; [discriminate |].
      destruct (F h' Hh'' Hk) as (F1 & F2 & F3). pose proof (Gup h' Hh'' Wh) as Wu. split; [| split].
      - intros u Hu. destruct (ga_tasks_in u Hu) as [-> | [Hu' _]]; [| apply F1, Hu']. cbn [group_of begun]. intro E. apply (Gne _ Wu). symmetry. exact E.
      - intros x0 Hx0 Ux Gx. destruct (ga_groups_in x0 Hx0) as [-> | [Hx' _]]; [| apply F2; assumption].
        cbn [gid up G] in *. rewrite ga_Ug in Ux. apply (F2 hg Hin Ux). intro E. apply (Gne _ Wu). rewrite <- E. reflexivity.
      - intros e He. apply ga_items_in in He as [He _]. apply F3, He. }
    split.
    { intros g0 k0 t0 h0 Hw Hf. destruct (ga_waiter_out _ Hw) as (Hw' & _ & _).
      destruct (list_eq_dec Nat.eq_dec g0 g) as [-> | Ng].
      - rewrite ga_find_new in Hf. injection Hf as <-. cbn [up G]. rewrite ga_Ug. apply (W1 g k0 t0 hg Hw' ga_Fhg).
      - rewrite ga_find_old in Hf by exact Ng. destruct (within m g0 g); [discriminate | apply (W1 g0 k0 t0 h0 Hw' Hf)]. }
    split.
    { unfold waiters_once. rewrite ga_awaiting. apply nodup_filter_map, W2. }
    split.
    { intros e He. destruct (ga_waiter_out e He) as (He' & _ & [E | W]); [rewrite E, ga_find_new; discriminate |].
      rewrite ga_find_out by exact W. apply W3, He'. }
    split.
    { intros h' Hh'. destruct (ga_groups_in h' Hh') as [-> | [Hh'' Wh]].
      - cbn [kind G kd]. pose proof (W4 hg Hin) as Wg'. rewrite K in Wg'. apply in_map_iff in Wg' as (e & Ee & He).
        apply in_map_iff. exists e. split; [exact Ee |]. rewrite ga_awaiting. apply filter_In. split; [exact He |].
        apply orb_true_iff. left. apply same_path_true. exact Ee.
      - pose proof (W4 h' Hh'') as Wh'. destruct (kind h'); try exact Logic.I.
        all: apply in_map_iff in Wh' as (e & Ee & He); apply in_map_iff; exists e; split; [exact Ee |];
          rewrite ga_awaiting; apply filter_In; split; [exact He |]; apply orb_true_iff; right; apply negb_true_iff;
          destruct e as [[g0 k0] t0]; cbn [fst snd] in *; subst g0;
          rewrite (W1 _ k0 t0 h' He (find_gid m h' N Hh'')); apply Gup; assumption. }
    split.
    { split.
      - intros u Hu. destruct (ga_tasks_in u Hu) as [-> | [Hu' Wu]]; [cbn [group_of begun]; rewrite ga_find_new; discriminate |].
        rewrite ga_find_out by exact Wu. apply I1, Hu'.
      - intros e He. apply ga_items_in in He as [He' W']. assert (We : within m (group_of (snd e)) g = false) by (rewrite <- (Xi e He'); exact W').
        rewrite (ga_find_out _ W'), (ga_find_out _ We). apply I2, He'. }
    split.
    { unfold asides_once. rewrite ga_aside. apply nodup_filter_map, A1. }
    split.
    { destruct A2 as (X1 & X2). split.
      - intros e He. apply ga_aside_in in He as [He' We]. rewrite ga_find_out by exact We. apply X1, He'.
      - intros h' Hh' Hk. destruct (ga_groups_in h' Hh') as [-> | [Hh'' Wh]]; [discriminate |].
        pose proof (X2 h' Hh'' Hk) as Hx. apply in_map_iff in Hx as (e & Ee & He). apply in_map_iff. exists e.
        split; [exact Ee | apply ga_aside_in; split; [exact He | rewrite Ee; exact Wh]]. }
    split.
    { intros x0 ts gs ws its xs Hx. apply ga_aside_in in Hx as [Hx _]. apply (A3 x0 ts gs ws its xs Hx). }
    split.
    { unfold openers_apart. rewrite ga_tasks. cbn [filter]. destruct (opener begun).
      - cbn [map]. constructor; [| rewrite filter_comm; apply nodup_filter_map, OA].
        intro H. apply in_map_iff in H as (u & Eu & Hu). apply filter_In in Hu as [Hu _]. apply filter_In in Hu as [_ Wu].
        injection Eu as Eg _. cbn [group_of begun] in Eg. rewrite Eg, Wg in Wu. discriminate.
      - rewrite filter_comm. apply nodup_filter_map, OA. }
    split.
    { unfold items_apart. rewrite ga_items. apply nodup_filter_map, IA. }
    split.
    { unfold one_try. rewrite ga_groups. cbn [flat_map kind G kd app].
      change (groups X) with (filter (fun h => negb (within m (gid h) g)) (groups m)).
      split; apply nodup_flat_map_filter; apply OT. }
    (* consistent *)
    intros z f. destruct (list_eq_dec Nat.eq_dec z g) as [-> | Nz].
    + rewrite ga_chain_new, ga_chain_g. cbn [upto_round]. rewrite ga_kind_g. cbn [kd].
      unfold on_groups. cbn [flat_map]. unfold layer_of. rewrite ga_find_new. cbn. discriminate.
    + destruct (within m z g) eqn:Wz.
      * assert (Fz : find_group M z = None) by (apply ga_find_in; assumption).
        rewrite (chain_unfound M z TM Fz). cbn [upto_round].
        assert (Kz : kind_of M z = Root) by (unfold kind_of; rewrite Fz; reflexivity).
        assert (K0 : kind_of M [] = Root) by (rewrite ga_kind_out by exact Rg; exact Xr).
        rewrite Kz, K0. pose proof (C [] f) as C0. rewrite (chain_of_root m T) in C0. cbn [upto_round] in C0. rewrite Xr in C0.
        unfold on_groups in *. cbn [flat_map] in *. unfold layer_of at 1. rewrite Fz. cbn [find app].
        rewrite (ga_layer_out [] Rg). exact C0.
      * rewrite ga_chain_out by exact Wz.
        assert (Ao : forall w, In w (chain m z) -> within m w g = false) by (intros w Hw; apply (out_chain m g z); assumption).
        rewrite (upto_round_ext m M) by (intros w Hw; apply ga_kind_out, Ao, Hw).
        rewrite (on_groups_ext m M) by (intros w Hw; rewrite ga_layer_out; [reflexivity | apply Ao, (upto_round_incl m _ w Hw)]).
        apply C.
  - split; [| split; [| split]].
    + intros h' f v Hh' Hn Hf. destruct (ga_groups_in h' Hh') as [-> | [Hh'' Wh]]; [discriminate |].
      assert (Ao : forall w, In w (chain m (gid h')) -> within m w g = false) by (intros w Hw; apply (out_chain m g (gid h')); assumption).
      unfold to_frame. rewrite ga_chain_out by exact Wh.
      rewrite (upto_frame_ext m M) by (intros w Hw; apply ga_through; right; apply Ao, Hw).
      rewrite (existsb_ext_in _ (fun x0 => match find_group m x0 with Some y0 => makes y0 f | None => false end));
        [apply (Lw h' f v Hh'' Hn Hf) |].
      intros w Hw. rewrite ga_find_out; [reflexivity | apply Ao, (upto_frame_incl m), Hw].
    + rewrite ga_kind_out by exact Rg. exact Xr.
    + intros e He. apply ga_items_in in He as [He _]. apply Xi, He.
    + intros h' q' Hh' Hk. destruct (ga_groups_in h' Hh') as [-> | [Hh'' _]]; [discriminate | apply (Xb h' q' Hh'' Hk)].
Qed.

Lemma ga_start : stack start = [MainOf g] /\ place_of start = g /\ group_of start = g /\
                 (exists o, open_of start = (key, Some x) :: o) /\ task_fit start.
Proof. destruct Fx as (_ & _ & (_ & _ & _ & _ & RS & _)). destruct (RS hg q key x start Hin K) as (A1 & A2 & A3 & A4 & A5 & _). auto. Qed.

Lemma ga_begun_fit : terminal_shape begun /\ task_fit begun.
Proof.
  destruct ga_start as (Ss & Ps & _ & (o & Os) & F1 & F2 & F3 & F4 & F5 & F6 & F7 & L1 & L2 & L3).
  assert (Sb : stack begun = [MainOf g]) by exact Ss. assert (Ob : open_of begun = (key, Some y) :: o) by (cbn [open_of begun]; rewrite Os; reflexivity).
  split.
  - split; [| split]; [intros q0 a E | intros b E | intros fs k0 q0 sc fo op pl st fr E _]; rewrite Sb in E; try discriminate.
    exfalso. apply (app_two_single fs _ _ _ (eq_sym E)).
  - split; [exact F1 |]. split; [intros k0 q0 sc fo op pl st H; rewrite Sb in H; destruct H as [H | []]; discriminate |].
    split; [rewrite Ob; discriminate |]. split; [left; rewrite Sb; exact Logic.I |].
    split; [intros fs k0 sc fo op pl st rest E; rewrite Sb in E; symmetry in E; apply app_cons_single in E as (_ & E & _); discriminate |].
    split; [intros fs k0 q0 sc fo pl st rest E; rewrite Sb in E; symmetry in E; apply app_cons_single in E as (_ & E & _); discriminate |].
    split; [rewrite Sb; exact Logic.I |].
    split; [| split; [| rewrite Sb; constructor; [exact Logic.I | constructor]]].
    + rewrite Ob. cbn [stage_of begun]. rewrite Os in L1. exact L1.
    + rewrite Ob. cbn [place_of begun]. rewrite Os in L2. destruct o; exact L2.
Qed.

Lemma ga_begun_hole q0 : hole_at begun q0 = hole_at start q0.
Proof.
  destruct ga_start as (Ss & _ & _ & (o & Os) & _). unfold hole_at, hole_keys. cbn [open_of stack begun]. rewrite Os. simpl. reflexivity.
Qed.

Lemma ga_at_end_g : at_end M g = false.
Proof. unfold at_end. rewrite ga_kind_g. reflexivity. Qed.

Lemma ga_begun_claim reg q0 : task_claim reg M begun q0 -> reg g q0.
Proof.
  destruct ga_start as (Ss & Ps & _). unfold task_claim. cbn [stack place_of begun]. rewrite Ss, Ps. cbn [terminal_stack terminal frames_claim].
  rewrite ga_at_end_g. intros [H | []]. destruct (prog_of start); first [contradiction | exact H].
Qed.

Lemma ga_in_machine u : in_machine M u -> u = begun \/ (in_machine m u /\ within m (group_of u) g = false).
Proof.
  pose proof I as (_ & _ & _ & Xi & _). intros [H | [H | H]].
  - destruct (ga_tasks_in u H) as [E | [H' W]]; [left; exact E | right; split; [left; exact H' | exact W]].
  - right. apply in_map_iff in H as (w & <- & Hw). destruct (ga_waiter_out w Hw) as (Hw' & W & _).
    split; [right; left; apply in_map, Hw' | exact W].
  - right. apply in_map_iff in H as (e & <- & He). apply ga_items_in in He as [He W]. rewrite (Xi e He) in W.
    split; [right; right; apply in_map, He | exact W].
Qed.

Lemma ga_mains u g' : in_machine m u -> within m (group_of u) g = false -> In (MainOf g') (stack u) -> within m g' g = false.
Proof.
  intros Hu W Mu. destruct Fx as (_ & _ & (_ & MA & _)). pose proof (MA u g' Hu Mu) as C. apply within_iff in C.
  apply (out_chain m g (group_of u)); [apply ga_T | exact W | exact C].
Qed.

Lemma ga_tclaim reg u q0 : in_machine m u -> within m (group_of u) g = false -> (task_claim reg M u q0 <-> task_claim reg m u q0).
Proof. intros Hu W. apply task_env_on. intros g' H. apply ga_kind_out, (ga_mains u g' Hu W H). Qed.

Lemma ga_frames reg u cur q0 : in_machine m u -> within m (group_of u) g = false ->
  (frames_claim reg M (stack u) cur q0 <-> frames_claim reg m (stack u) cur q0).
Proof. intros Hu W. apply frames_env_on. intros g' H. apply ga_kind_out, (ga_mains u g' Hu W H). Qed.

Lemma ga_wclaim reg w q0 : In w (awaiting M) -> (waiter_claim reg M w q0 <-> waiter_claim reg m w q0).
Proof.
  intro Hw. destruct (ga_waiter_out w Hw) as (Hw' & W & [E | Wf]).
  - destruct w as [[g0 k0] u0]. cbn [fst snd] in *. subst g0. unfold waiter_claim. rewrite ga_kind_g, ga_kind_hg. cbn beta iota.
    rewrite (ga_frames reg u0 _ q0 (or_intror (or_introl (in_map snd _ _ Hw'))) W). reflexivity.
  - apply waiter_env_on; [apply ga_kind_out, Wf | unfold main_of; rewrite ga_find_out by exact Wf; reflexivity |
      unfold ends_of; rewrite ga_find_out by exact Wf; reflexivity |].
    intros g' H. apply ga_kind_out, (ga_mains (snd w) g' (or_intror (or_introl (in_map snd _ _ Hw'))) W H).
Qed.

Lemma ga_wg : exists kg u, In (g, kg, u) (awaiting m).
Proof.
  pose proof I as ((_ & _ & _ & _ & _ & _ & _ & _ & W4 & _) & _). pose proof (W4 hg Hin) as H. rewrite K in H.
  apply in_map_iff in H as ([[g0 kg] u] & E & Hw). cbn [fst] in E. subst g0. exists kg, u. exact Hw.
Qed.

Lemma ga_region_g kg u : In (g, kg, u) (awaiting m) ->
  In (start, from g, beyond g) (triples m ++ region_triples m).
Proof.
  intro Hw. pose proof (names_region m (g, kg, u) Hw) as H. cbn [fst] in H. rewrite ga_kind_hg in H.
  unfold region_task in H. cbn [fst] in H. rewrite ga_kind_hg in H. apply H. reflexivity.
Qed.

Lemma ga_bodied : bodied M.
Proof.
  destruct Fx as (_ & (B1 & B2 & B3 & B4 & B5 & B6 & B7) & _). pose proof ga_start as (Ss & Ps & Gs & _).
  assert (Sb : stack begun = [MainOf g]) by exact Ss.
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - intros u Hu. destruct (ga_tasks_in u Hu) as [-> | [Hu' _]]; [exact Hne | apply B1, Hu'].
  - intros u g' Hu Mu. destruct (ga_tasks_in u Hu) as [-> | [Hu' Wu]]; [| rewrite ga_within by (right; exact Wu); apply B2; assumption].
    apply has_main_in in Mu. rewrite Sb in Mu. destruct Mu as [Mu | []]. injection Mu as <-. apply within_iff, chain_head.
  - intro g'. rewrite ga_tasks. cbn [filter]. destruct (has_main g' begun) eqn:Hb.
    + apply has_main_in in Hb. rewrite Sb in Hb. destruct Hb as [Hb | []]. injection Hb as <-.
      rewrite filter_none; [simpl; lia |]. intros u Hu. apply filter_In in Hu as [Hu Wu]. destruct (has_main g u) eqn:Hm; [| reflexivity].
      rewrite (B2 u g Hu Hm) in Wu. discriminate.
    + rewrite filter_comm. pose proof (B3 g'). pose proof (filter_le (fun t => negb (within m (group_of t) g)) (filter (has_main g') (tasks m))). lia.
  - intros u b Hu Bu. destruct (ga_tasks_in u Hu) as [-> | [Hu' Wu]]; [rewrite Sb in Bu; destruct Bu as [Bu | []]; discriminate |].
    apply (B4 u b Hu' Bu).
  - intros e He. apply ga_items_in in He as [He _]. apply B5, He.
  - intros u g' Hu Mu. destruct (ga_in_machine u Hu) as [-> | [Hu' Wu]].
    + rewrite Sb in Mu. destruct Mu as [Mu | []]. injection Mu as <-. rewrite ga_find_new. discriminate.
    + rewrite ga_find_out by apply (ga_mains u g' Hu' Wu Mu). apply (B6 u g' Hu' Mu).
  - intros g0 k u u' Hw Ae Hu' Mu'. destruct (ga_waiter_out _ Hw) as (Hw' & _ & [E | W0]); cbn [fst] in *.
    + rewrite E, ga_at_end_g in Ae. discriminate.
    + assert (Ae0 : at_end m g0 = true) by (unfold at_end in *; rewrite ga_kind_out in Ae by exact W0; exact Ae).
      destruct (ga_in_machine u' Hu') as [-> | [Hu'' _]].
      * rewrite Sb in Mu'. destruct Mu' as [Mu' | []]. injection Mu' as E. subst g0. rewrite ga_Wg in W0. discriminate.
      * apply (B7 g0 k u u' Hw' Ae0 Hu'' Mu').
Qed.

Lemma ga_extra_rest : mains_around M /\ waiter_place M /\ no_block_waiter M /\ round_starts M /\ ends_level M /\ main_levels M /\
                      holes_apart M /\ try_keys M /\ waiters_shaped M.
Proof.
  destruct Fx as (_ & _ & (RF & MA & WP & NB & RS & ELv & ML & HA & TK & WS)). pose proof ga_start as (Ss & Ps & Gs & (o & Os) & Fs).
  assert (Sb : stack begun = [MainOf g]) by exact Ss.
  split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
  - intros u g' Hu Mu. destruct (ga_in_machine u Hu) as [-> | [Hu' Wu]].
    + rewrite Sb in Mu. destruct Mu as [Mu | []]. injection Mu as <-. apply within_iff, chain_head.
    + rewrite ga_within by (right; exact Wu). apply (MA u g' Hu' Mu).
  - intros g0 k u Hw. destruct (ga_waiter_out _ Hw) as (Hw' & _ & [E | W0]); cbn [fst] in *.
    + subst g0. rewrite ga_kind_g. pose proof (WP g k u Hw') as H. rewrite ga_kind_hg in H. exact H.
    + rewrite ga_kind_out by exact W0. apply (WP g0 k u Hw').
  - intros w q0 Hw. destruct (ga_waiter_out _ Hw) as (Hw' & _ & [E | W0]).
    + rewrite E, ga_kind_g. discriminate.
    + rewrite ga_kind_out by exact W0. apply (NB w q0 Hw').
  - intros h' q' key' x' s' Hh' Kh. destruct (ga_groups_in h' Hh') as [-> | [Hh'' _]].
    2: { destruct (RS h' q' key' x' s' Hh'' Kh) as (A1 & A2 & A3 & A4 & A5 & A6). repeat (split; [assumption |]).
         intros k' u Hw. apply (A6 k' u), (ga_waiter_out _ Hw). }
    cbn [kind G kd] in Kh. injection Kh as <- <- <- <-. cbn [gid G].
    split; [exact Ss | split; [exact Ps | split; [reflexivity | split; [exists o; cbn [open_of begun]; rewrite Os; reflexivity |]]]].
    split; [apply ga_begun_fit |]. intros k' u Hw. destruct (RS hg q key x start Hin K) as (_ & _ & _ & _ & _ & A6).
    cbn [open_of begun tl]. apply (A6 k' u), (ga_waiter_out _ Hw).
  - intros g0 Kg Mg. destruct (list_eq_dec Nat.eq_dec g0 g) as [-> | Ng]; [rewrite ga_kind_g in Kg; contradiction |].
    destruct (within m g0 g) eqn:W0.
    + unfold kind_of in Kg. rewrite ga_find_in in Kg by assumption. contradiction.
    + rewrite ga_kind_out in Kg by exact W0. unfold main_of, ends_of in *. rewrite ga_find_out in Mg |- * by exact W0. apply (ELv g0 Kg Mg).
  - intros u fs g' rest Hu Su Bf. destruct (ga_in_machine u Hu) as [-> | [Hu' Wu]].
    + rewrite Sb in Su. destruct fs as [| f fs]; cbn [app] in Su; injection Su as Su Er; [| destruct fs; discriminate].
      subst g'. cbn [ret_place place_of begun]. rewrite Ps. unfold body_level. rewrite ga_kind_g.
      destruct g as [| h0 r0] eqn:Eg; [contradiction | exists h0; split; [reflexivity | reflexivity]].
    + assert (Mu : In (MainOf g') (stack u)) by (rewrite Su; apply in_or_app; right; left; reflexivity).
      unfold body_level. rewrite ga_kind_out by apply (ga_mains u g' Hu' Wu Mu). apply (ML u fs g' rest Hu' Su Bf).
  - destruct ga_wg as (kg & ug & Hwg).
    apply (names_refine (triples m ++ region_triples m)); [exact HA |].
    intros b q0 Hb Bq. destruct (names_triples_cases M b Hb) as [(u & Hu & ->) | [(w & Hw & ->) | [(e & He & ->) | (w & Hw & Kw & ->)]]].
    + destruct (ga_tasks_in u Hu) as [-> | [Hu' Wu]].
      * exists (start, from g, beyond g). split; [apply (ga_region_g kg ug Hwg) |]. cbn [tfrom ttask trip fst snd] in Bq |- *.
        split; [apply (ga_begun_claim from), Bq | apply ga_begun_hole].
      * cbn [tfrom trip snd fst ttask] in Bq |- *. apply (ga_tclaim from u q0 (or_introl Hu') Wu) in Bq.
        exists (trip m u). split; [apply names_task, Hu' | auto].
    + cbn [tfrom wtrip snd fst ttask] in Bq |- *. apply (ga_wclaim from w q0 Hw) in Bq.
      exists (wtrip m w). split; [apply names_waiter, (ga_waiter_out w Hw) | auto].
    + apply ga_items_in in He as [He' W']. pose proof I as (_ & _ & _ & Xi & _). rewrite (Xi e He') in W'.
      cbn [tfrom trip snd fst ttask] in Bq |- *. apply (ga_tclaim from (snd e) q0 (or_intror (or_intror (in_map snd _ _ He'))) W') in Bq.
      exists (trip m (snd e)). split; [apply names_item, He' | auto].
    + destruct (ga_waiter_out w Hw) as (Hw' & _ & [E | W0]).
      * exists (start, from g, beyond g). split; [apply (ga_region_g kg ug Hwg) |]. cbn [tfrom ttask fst snd] in Bq |- *.
        rewrite E in Bq. split; [exact Bq |]. unfold region_task. rewrite E, ga_kind_g. apply ga_begun_hole.
      * rewrite ga_kind_out in Kw by exact W0. exists (region_task m w, from (fst (fst w)), beyond (fst (fst w))).
        split; [apply names_region; assumption |]. cbn [tfrom ttask fst snd] in Bq |- *. split; [exact Bq |].
        unfold region_task. rewrite ga_kind_out by exact W0. reflexivity.
  - split.
    + intros g0 k u b Hw Kb. destruct (ga_waiter_out _ Hw) as (Hw' & _ & [E | W0]); cbn [fst] in *.
      * subst g0. rewrite ga_kind_g in Kb. discriminate.
      * rewrite ga_kind_out in Kb by exact W0. apply (TK g0 k u b Hw' Kb).
    + intros g0 k u Hw. destruct (ga_waiter_out _ Hw) as (Hw' & _ & [E | W0]); cbn [fst] in *.
      * subst g0. pose proof (WS g k u Hw') as H. rewrite ga_kind_hg in H. rewrite ga_kind_g. exact H.
      * rewrite ga_kind_out by exact W0. apply (WS g0 k u Hw').
Qed.

Lemma ga_frame_of z : ga_out z -> frame_of M z = frame_of m z.
Proof.
  intro O. unfold frame_of. rewrite ga_chain by exact O. f_equal. apply filter_ext_in. intros w Hw.
  rewrite ga_through by apply (ga_out_chain z w O Hw). reflexivity.
Qed.

Lemma ga_is_block z : ga_out z -> is_block M z = is_block m z.
Proof.
  intros [-> | W]; unfold is_block; [rewrite ga_kind_g, ga_kind_hg; reflexivity | rewrite ga_kind_out by exact W; reflexivity].
Qed.

(* A round restarted from a start that may open its block's try finds no
   try of the block outside it. The start then has its block's question
   alone open, so the round's waiter has none and is at its block's place
   [i]: the round is named [0; i]. A try of the block is a region whose
   holes are named with the block's key, as the round's are; two places
   with one hole name are one place, so the try is named on the level of
   [i], from the round's name on, and the round's region holds it. *)
Lemma ga_try_begun h : try_opener M begun -> In h (groups M) -> kind h <> Try (block_of begun).
Proof.
  intros (O1 & _) Hh Kh.
  pose proof I as ((T & N & _ & _ & _ & W1 & _ & _ & W4 & _) & _ & Xr & _).
  destruct Fx as ((_ & _ & Fit & _) & _ & (RF & _ & WP & _ & RS & _ & _ & HA & TK & _)).
  destruct (ga_groups_in h Hh) as [-> | [Hh' Wh]]; [cbn [kind G kd] in Kh; discriminate |].
  destruct (RS hg q key x start Hin K) as (Ss & Ps & _ & (o & Os) & _ & Wo).
  destruct ga_wg as (kg & u & Hw).
  pose proof (Wo kg u Hw) as Ou. rewrite Os in Ou. cbn [tl] in Ou.
  assert (Eo : o = []).
  { cbn [open_of begun] in O1. rewrite Os in O1. cbn [tl length] in O1. destruct o; [reflexivity | cbn in O1; lia]. }
  rewrite Eo in Os, Ou. clear Eo.
  assert (Bb : block_of begun = key) by (unfold block_of; cbn [open_of begun]; rewrite Os; reflexivity).
  rewrite Bb in Kh.
  assert (Lu : length (place_of u) = 1).
  { pose proof (Fit u (or_intror (or_introl (in_map snd _ _ Hw)))) as (_ & _ & _ & _ & _ & _ & _ & _ & L2 & _).
    rewrite Ou in L2. exact L2. }
  pose proof (WP g kg u Hw) as Pg. rewrite ga_kind_hg in Pg.
  destruct (place_of u) as [| i [| ? ?]] eqn:Pu; cbn in Lu; try lia.
  assert (Kp : kind_of m (gid h) = Try key) by (rewrite (kind_of_gid m h N Hh'); exact Kh).
  pose proof (W4 h Hh') as Wh4. rewrite Kh in Wh4. apply in_map_iff in Wh4 as ([[p0 k'] u'] & Ep0 & Hw'). cbn [fst] in Ep0. subst p0.
  pose proof (TK (gid h) k' u' key Hw' Kp) as Ku'.
  pose proof (ga_region_g kg u Hw) as Ra.
  pose proof (names_region m (gid h, k', u') Hw') as Rb. cbn [fst] in Rb. rewrite Kp in Rb. specialize (Rb eq_refl).
  unfold region_task in Rb. cbn [fst snd] in Rb. rewrite Kp in Rb.
  assert (Ks : outermost (hole_keys start) = Some key) by (unfold hole_keys; rewrite Os; reflexivity).
  assert (Hk : forall q1 q2, block_place q1 = block_place q2 -> hole_at start q1 = hole_at u' q2).
  { intros q1 q2 E. unfold hole_at, cell_name. rewrite Ks, Ku', E. reflexivity. }
  set (p := gid h) in *.
  assert (Pn : p <> []) by (intro E; rewrite E, Xr in Kp; discriminate).
  destruct (exists_last Pn) as (bp & j & Ep).
  assert (Ej : j = i).
  { assert (E : 0 :: bp ++ [i] = 0 :: p).
    { apply (HA _ _ _ _ Ra Rb); cbn [tfrom ttask fst snd].
      - rewrite Pg. apply (from_zero_last (0 :: bp)). discriminate.
      - apply from_under_zero, Pn.
      - apply Hk. rewrite Ep. change (0 :: bp ++ [i]) with ((0 :: bp) ++ [i]). change (0 :: bp ++ [j]) with ((0 :: bp) ++ [j]).
        rewrite !block_place_snoc. reflexivity. }
    rewrite Ep in E. injection E as E. apply app_inj_tail in E as [_ E]. symmetry. exact E. }
  subst j.
  destruct bp as [| b0 bp].
  - assert (E : [0; i] = [0; S i]).
    { apply (HA _ _ _ _ Ra Rb); cbn [tfrom ttask fst snd].
      - rewrite Pg. exists [], 0. split; [lia | reflexivity].
      - rewrite Ep. exists [0], (S i). split; [lia | reflexivity].
      - apply Hk. reflexivity. }
    injection E as E. lia.
  - pose proof (RF _ Hw) as F0. cbn [fst] in F0. rewrite ga_kind_hg in F0. specialize (F0 Logic.I).
    destruct F0 as (_ & F2 & _).
    apply (F2 _ h (or_introl eq_refl)); [apply filter_In; split; [exact Hh' | fold p; rewrite Wh; reflexivity] |].
    cbn [tbeyond snd fst]. fold p. split.
    + rewrite Pg, Ep. apply from_zero_last. discriminate.
    + intro E. rewrite E, ga_Wg in Wh. discriminate.
Qed.

Lemma ga_try_fresh : try_fresh M.
Proof.
  destruct Fx as ((PF & _) & _). apply places_fresh_list in PF as (_ & Tt).
  intros u h Hu Ou Hh. destruct (ga_tasks_in u Hu) as [-> | [Hu' Wu]]; [apply (ga_try_begun h Ou Hh) |].
  destruct (ga_groups_in h Hh) as [-> | [Hh' _]]; [cbn [kind G kd]; discriminate |]. apply (Tt u h Hu'); [| exact Hh'].
  destruct Ou as (O1 & O2 & O3 & O4 & O5). split; [exact O1 | split; [| split; [exact O3 | split; [exact O4 |]]]].
  - assert (Of : ga_out (frame_of m (group_of u))) by (apply (ga_out_chain (group_of u)); [right; exact Wu | apply frame_of_in]).
    rewrite ga_frame_of in O2 by (right; exact Wu). rewrite ga_is_block in O2 by exact Of. exact O2.
  - apply (ga_tclaim from u _ (or_introl Hu') Wu), O5.
Qed.

Lemma ga_fresh_list : fresh_list (triples M) (groups M) (items M).
Proof.
  pose proof I as ((T & N & _ & _ & _ & W1 & W2 & W3 & W4 & _) & _ & Xr & Xi & _).
  destruct Fx as ((PF & TS & Fit & _) & _ & (RF & _ & WP & _ & _ & _ & _ & HA & _)).
  apply places_fresh_list in PF as (FL & _).
  destruct ga_wg as (kg & ug & Hwg).
  set (Pt := fun t => negb (within m (group_of t) g)).
  set (Pw := fun e : waiter => same_path (fst (fst e)) g || negb (within m (group_of (snd e)) g)).
  set (Pi := fun e : item => negb (within m (fst (fst e)) g)).
  set (LM := map (trip m) (filter Pt (tasks m)) ++ map (wtrip m) (filter Pw (awaiting m)) ++ map (fun e => trip m (snd e)) (filter Pi (items m))).
  assert (FLM : fresh_list LM (groups m) (items m)) by (unfold LM; apply fresh_list_filter3; rewrite <- triples_eq; exact FL).
  assert (LMt : forall z, In z LM -> In z (triples m)).
  { intros z H. rewrite triples_eq. unfold LM in H. rewrite !in_app_iff in H |- *.
    destruct H as [H | [H | H]]; apply in_map_iff in H as (w & <- & Hw); apply filter_In in Hw as [Hw _];
      [left; apply in_map, Hw | right; left; apply in_map, Hw | right; right; apply (in_map (fun e => trip m (snd e))), Hw]. }
  (* the region of [g] in [m] *)
  assert (RFg := RF (g, kg, ug) Hwg). cbn [fst] in RFg. rewrite ga_kind_hg in RFg. specialize (RFg Logic.I).
  unfold region_task in RFg. cbn [fst] in RFg. rewrite ga_kind_hg in RFg.
  destruct RFg as (RA & RB & RC & RD & RE). cbn [apart map] in RA. destruct RA as [RA _].
  assert (LMc : forall z, In z LM -> (exists w, In w (awaiting m) /\ fst (fst w) = g /\ z = wtrip m w) \/ In z (outside_triples m g)).
  { intros z H. unfold LM in H. rewrite !in_app_iff in H. unfold outside_triples.
    destruct H as [H | [H | H]]; apply in_map_iff in H as (w & <- & Hw); apply filter_In in Hw as [Hw P].
    - right. apply in_or_app. left. apply in_map, filter_In. split; [exact Hw | exact P].
    - destruct (same_path (fst (fst w)) g) eqn:E; [left; exists w; split; [exact Hw | split; [apply same_path_true, E | reflexivity]] |].
      right. apply in_or_app. right. apply in_or_app. left. apply in_map, filter_In. split; [exact Hw |]. unfold Pw in P. rewrite E in P |- *. exact P.
    - right. apply in_or_app. right. apply in_or_app. right. apply (in_map (fun e => trip m (snd e))), filter_In. split; [exact Hw |]. unfold Pi in P. rewrite <- (Xi w Hw). exact P. }
  set (n := trip M begun).
  assert (Nf : forall q0, tfrom n q0 -> from g q0) by (intros q0 H; apply (ga_begun_claim from), H).
  assert (Nb : forall q0, tbeyond n q0 -> beyond g q0) by (intros q0 H; apply (ga_begun_claim beyond), H).
  assert (Gm : forall h1, In h1 (groups M) -> gid h1 = g \/ (In h1 (groups m) /\ within m (gid h1) g = false /\ made h1 <> [] -> False) \/
                                                 (In h1 (groups m) /\ within m (gid h1) g = false)).
  { intros h1 H. destruct (ga_groups_in h1 H) as [-> | H']; [left; reflexivity | right; right; exact H']. }
  apply (fresh_list_equiv (n :: LM)).
  { rewrite triples_eq, ga_tasks, ga_awaiting, ga_items. cbn [map]. constructor; [apply triple_equiv_refl |]. unfold LM.
    repeat apply Forall2_app; apply forall2_map_same; intros z Hz; apply filter_In in Hz as [Hz P];
      (split; [reflexivity | split; intro q0; unfold tfrom, tbeyond, trip, wtrip; cbn [fst snd]]).
    all: first [ symmetry; apply (ga_wclaim _ z q0); rewrite ga_awaiting; apply filter_In; split; assumption
               | symmetry; apply (ga_tclaim _ _ q0); [left; exact Hz | apply negb_true_iff, P]
               | symmetry; apply (ga_tclaim _ _ q0); [right; right; apply in_map, Hz | rewrite <- (Xi z Hz); apply negb_true_iff, P] ]. }
  split; [| split; [| split; [| split]]].
  - (* apart *)
    cbn [map apart]. split; [| apply FLM].
    intros b Hb q0 Nq Bq. apply Nf in Nq. apply in_map_iff in Hb as (z & <- & Hz). destruct (LMc z Hz) as [(w & Hw & Ew & ->) | Ho].
    + destruct w as [[g0 k0] u0]. cbn [fst] in Ew. subst g0. cbn [tfrom wtrip fst snd] in Bq. unfold waiter_claim in Bq.
      rewrite ga_kind_hg in Bq. cbn beta iota in Bq. destruct Bq as [[] | Bq].
      assert (Hu0 : in_machine m u0) by (right; left; apply (in_map snd _ _ Hw)).
      pose proof (WP g k0 u0 Hw) as Pg. rewrite ga_kind_hg in Pg. cbn beta iota in Pg.
      destruct (Fit u0 Hu0) as (F1 & F2 & _). destruct (TS u0 Hu0) as (_ & Ns).
      rewrite Pg in Nq. apply from_first_under in Nq.
      apply (frames_avoid m (stack u0) (place_of u0) (fun _ => False) q0 Ns F2 (under_before_at _ _ F1 Nq) (fun H => H) Bq).
    + apply (RA (tfrom z) (in_map _ _ _ Ho) q0 Nq Bq).
  - (* names *)
    intros z h1 Hz Hh1 Zb. destruct (ga_groups_in h1 Hh1) as [-> | [Hh1' W1']].
    + cbn [gid G] in Zb. destruct Hz as [<- | Hz]; [destruct (Nb _ Zb) as [_ E]; apply E; reflexivity |].
      apply (proj1 (proj2 FLM) z hg Hz Hin Zb).
    + destruct Hz as [<- | Hz]; [| apply (proj1 (proj2 FLM) z h1 Hz Hh1' Zb)].
      apply (RB _ h1 (or_introl eq_refl)); [apply filter_In; split; [exact Hh1' | rewrite W1'; reflexivity] | apply Nb, Zb].
  - (* holes not made *)
    intros z q0 h1 Hz Zq Hh1 Hc. destruct (ga_groups_in h1 Hh1) as [-> | [Hh1' W1']]; [destruct Hc |].
    destruct Hz as [<- | Hz]; [| apply (proj1 (proj2 (proj2 FLM)) z q0 h1 Hz Zq Hh1' Hc)].
    cbn [ttask trip fst] in Hc. rewrite ga_begun_hole in Hc.
    apply (RC _ q0 h1 (or_introl eq_refl) (Nf _ Zq)); [apply filter_In; split; [exact Hh1' | rewrite W1'; reflexivity] | exact Hc].
  - (* holes apart *)
    assert (Up : forall z q0, In z (n :: LM) -> tfrom z q0 ->
               exists a, In a (triples m ++ region_triples m) /\ tfrom a q0 /\ hole_at (ttask z) q0 = hole_at (ttask a) q0).
    { intros z q0 [<- | Hz] Zq.
      - exists (start, from g, beyond g). split; [apply (ga_region_g kg ug Hwg) | split; [apply Nf, Zq | apply ga_begun_hole]].
      - exists z. split; [apply in_or_app; left; apply LMt, Hz | auto]. }
    intros z z' q0 q1 Hz Hz' Zq Zq' Nq E. destruct (Up z q0 Hz Zq) as (a & Ha & Aq & Ea). destruct (Up z' q1 Hz' Zq') as (a' & Ha' & Aq' & Ea').
    apply (names_apart_holes _ a a' q0 q1 HA Ha Ha' Aq Aq' Nq). rewrite <- Ea, <- Ea'. exact E.
  - (* items *)
    intros z e Hz He Ze. apply ga_items_in in He as [He W'].
    destruct Hz as [<- | Hz]; [| apply (proj2 (proj2 (proj2 (proj2 FLM))) z e Hz He Ze)].
    apply (RE _ e (or_introl eq_refl)); [apply filter_In; split; [exact He | rewrite <- (Xi e He), W'; reflexivity] | apply Nf, Ze].
Qed.

Lemma ga_fresh_core : fresh_core M.
Proof.
  destruct Fx as ((_ & TS & Fit & Un) & _). pose proof ga_begun_fit as (Sb & Fb). pose proof ga_start as (Ss & _).
  split; [apply places_fresh_list; split; [apply ga_fresh_list | apply ga_try_fresh] |].
  split; [| split].
  - intros u Hu. destruct (ga_in_machine u Hu) as [-> | [Hu' _]]; [split; [exact Sb | apply fit_nested, Fb] | apply TS, Hu'].
  - intros u Hu. destruct (ga_in_machine u Hu) as [-> | [Hu' _]]; [exact Fb | apply Fit, Hu'].
  - intros u b h Hu Su Ou NR Hh. destruct (ga_tasks_in u Hu) as [-> | [Hu' _]].
    + cbn [stack begun] in Su. rewrite Ss in Su. discriminate.
    + destruct (ga_groups_in h Hh) as [-> | [Hh' _]]; [cbn [kind G kd]; discriminate | apply (Un u b h Hu' Su Ou NR Hh')].
Qed.


Lemma ga_RFg : fresh_list ((start, from g, beyond g) :: outside_triples m g)
                          (filter (fun h => negb (within m (gid h) g)) (groups m))
                          (filter (fun e => negb (within m (group_of (snd e)) g)) (items m)).
Proof.
  destruct Fx as (_ & _ & (RF & _)). destruct ga_wg as (kg & ug & Hwg).
  pose proof (RF (g, kg, ug) Hwg) as R. cbn [fst] in R. rewrite ga_kind_hg in R. specialize (R Logic.I).
  unfold region_task in R. cbn [fst] in R. rewrite ga_kind_hg in R. exact R.
Qed.

(* What stays outside [g] claims apart from [g]'s region: its waiter by
   its place, the rest by the region's discipline. *)
Lemma ga_kept_apart z q0 :
  (exists u, In u (tasks m) /\ within m (group_of u) g = false /\ z = trip m u) \/
  (exists w', In w' (awaiting m) /\ within m (group_of (snd w')) g = false /\ z = wtrip m w') \/
  (exists e, In e (items m) /\ within m (group_of (snd e)) g = false /\ z = trip m (snd e)) ->
  from g q0 -> tfrom z q0 -> False.
Proof.
  destruct Fx as ((_ & TS & Fit & _) & _ & (_ & _ & WP & _)). pose proof ga_RFg as ((RA & _) & _). cbn [map] in RA.
  intros H Gq Zq. destruct H as [(u & Hu & Wu & ->) | [(w' & Hw & Ww & ->) | (e & He & We & ->)]].
  - refine (RA (tfrom (trip m u)) _ q0 Gq Zq). apply in_map. unfold outside_triples. apply in_or_app. left.
    apply in_map, filter_In. split; [exact Hu | rewrite Wu; reflexivity].
  - destruct (same_path (fst (fst w')) g) eqn:E.
    + apply same_path_true in E. destruct w' as [[g0 k0] u0]. cbn [fst snd] in E, Ww. subst g0.
      cbn [tfrom wtrip fst snd] in Zq. unfold waiter_claim in Zq. rewrite ga_kind_hg in Zq. cbn beta iota in Zq. destruct Zq as [[] | Zq].
      assert (Hu0 : in_machine m u0) by (right; left; apply (in_map snd _ _ Hw)).
      pose proof (WP g k0 u0 Hw) as Pg. rewrite ga_kind_hg in Pg. cbn beta iota in Pg.
      destruct (Fit u0 Hu0) as (F1 & F2 & _). destruct (TS u0 Hu0) as (_ & Ns).
      rewrite Pg in Gq. apply from_first_under in Gq.
      apply (frames_avoid m (stack u0) (place_of u0) (fun _ => False) q0 Ns F2 (under_before_at _ _ F1 Gq) (fun H => H) Zq).
    + refine (RA (tfrom (wtrip m w')) _ q0 Gq Zq). apply in_map. unfold outside_triples. apply in_or_app. right. apply in_or_app. left.
      apply in_map, filter_In. split; [exact Hw | rewrite E, Ww; reflexivity].
  - refine (RA (tfrom (trip m (snd e))) _ q0 Gq Zq). apply in_map. unfold outside_triples. apply in_or_app. right. apply in_or_app. right.
    apply (in_map (fun e => trip m (snd e))), filter_In. split; [exact He | rewrite We; reflexivity].
Qed.

(* Each region stays fresh once the round starts again: the round's own
   region is [m]'s, its start begun again; a region around the round
   sees what it saw; a region apart from the round sees the round's start
   added, which claims in the round's region, apart from it. *)
Lemma ga_regions_fresh : regions_fresh M.
Proof.
  pose proof I as ((T & N & _ & _ & _ & W1 & W2 & W3 & W4 & _) & _ & Xr & Xi & _).
  destruct Fx as ((PF & TS & Fit & _) & _ & (RF & _ & WP & _ & _ & _ & _ & HA & _)).
  apply places_fresh_list in PF as (FL & _). pose proof ga_RFg as RFg. destruct ga_wg as (kg & ug & Hwg).
  set (Pt := fun t => negb (within m (group_of t) g)).
  set (Pw := fun e : waiter => same_path (fst (fst e)) g || negb (within m (group_of (snd e)) g)).
  set (Pi := fun e : item => negb (within m (fst (fst e)) g)).
  (* what reads [within] in [M] reads it as in [m] off [g]'s inside *)
  assert (Wt : forall a, filter (fun t => negb (within M (group_of t) a)) (filter Pt (tasks m)) =
                         filter (fun t => negb (within m (group_of t) a)) (filter Pt (tasks m))).
  { intro a. apply filter_ext_in. intros t Ht. apply filter_In in Ht as [_ P]. unfold Pt in P. apply negb_true_iff in P.
    rewrite ga_within by (right; exact P). reflexivity. }
  assert (Ww : forall a, filter (fun e => negb (same_path (fst (fst e)) a || within M (group_of (snd e)) a)) (filter Pw (awaiting m)) =
                         filter (fun e => negb (same_path (fst (fst e)) a || within m (group_of (snd e)) a)) (filter Pw (awaiting m))).
  { intro a. apply filter_ext_in. intros e He. assert (He' : In e (awaiting M)) by (rewrite ga_awaiting; exact He).
    destruct (ga_waiter_out e He') as (_ & P & _). rewrite ga_within by (right; exact P). reflexivity. }
  assert (Wi : forall a, filter (fun e => negb (within M (group_of (snd e)) a)) (filter Pi (items m)) =
                         filter (fun e => negb (within m (group_of (snd e)) a)) (filter Pi (items m))).
  { intro a. apply filter_ext_in. intros e He. apply filter_In in He as [He P]. unfold Pi in P. rewrite (Xi e He) in P.
    apply negb_true_iff in P. rewrite ga_within by (right; exact P). reflexivity. }
  assert (Wg : forall a, filter (fun h => negb (within M (gid h) a)) (groups X) = filter (fun h => negb (within m (gid h) a)) (groups X)).
  { intro a. apply filter_ext_in. intros h He. apply (cl_groups m g) in He as [_ P]. rewrite ga_within by (right; exact P). reflexivity. }
  (* the outside of [a] in [M], read in [m] *)
  assert (OT : forall a, within M g a = true ->
     Forall2 triple_equiv
       (map (trip m) (filter (fun t => negb (within m (group_of t) a)) (filter Pt (tasks m))) ++
        map (wtrip m) (filter (fun e => negb (same_path (fst (fst e)) a || within m (group_of (snd e)) a)) (filter Pw (awaiting m))) ++
        map (fun e => trip m (snd e)) (filter (fun e => negb (within m (group_of (snd e)) a)) (filter Pi (items m))))
       (outside_triples M a)).
  { intros a Wa. unfold outside_triples. rewrite ga_tasks, ga_awaiting, ga_items. cbn [filter group_of begun]. rewrite Wa. cbn [negb].
    rewrite Wt, Ww, Wi. repeat apply Forall2_app; apply forall2_map_same; intros z Hz;
      (split; [reflexivity | split; intro q0; unfold tfrom, tbeyond, trip, wtrip; cbn [fst snd]]); apply filter_In in Hz as [Hz _].
    all: first [ symmetry; apply (ga_wclaim _ z q0); rewrite ga_awaiting; exact Hz
               | apply filter_In in Hz as [Hz P]; symmetry; apply (ga_tclaim _ _ q0); [left; exact Hz | apply negb_true_iff, P]
               | apply filter_In in Hz as [Hz P]; symmetry; apply (ga_tclaim _ _ q0);
                 [right; right; apply in_map, Hz | rewrite <- (Xi z Hz); apply negb_true_iff, P] ]. }
  intros w Hw Kw. destruct (ga_waiter_out w Hw) as (Hw' & Wtk & [E | W0]).
  - (* the round's own region *)
    unfold region_task. rewrite E, ga_kind_g. cbn [kd].
    apply (fresh_list_equiv ((begun, from g, beyond g) :: outside_triples m g)).
    { constructor; [apply triple_equiv_refl |].
      assert (Ow : forall l : list task, filter (fun t => negb (within m (group_of t) g)) (filter Pt l) = filter Pt l)
        by (intro l; apply filter_filter_imp; auto).
      replace (outside_triples m g) with
        (map (trip m) (filter (fun t => negb (within m (group_of t) g)) (filter Pt (tasks m))) ++
         map (wtrip m) (filter (fun e => negb (same_path (fst (fst e)) g || within m (group_of (snd e)) g)) (filter Pw (awaiting m))) ++
         map (fun e => trip m (snd e)) (filter (fun e => negb (within m (group_of (snd e)) g)) (filter Pi (items m))));
        [apply OT, within_iff, chain_head |].
      unfold outside_triples. f_equal; [| f_equal]; f_equal; apply filter_filter_imp.
      - intros t _ P. exact P.
      - intros e _ P. unfold Pw. apply negb_true_iff, orb_false_iff in P as [_ P]. rewrite P. apply orb_true_r.
      - intros e He P. unfold Pi. rewrite (Xi e He). exact P. }
    apply (fresh_refine start (from g) (beyond g) (outside_triples m g) [(begun, from g, beyond g)]
             (filter (fun h => negb (within m (gid h) g)) (groups m)) (filter (fun e => negb (within m (group_of (snd e)) g)) (items m))).
    + exact RFg.
    + intros z Hz. apply (triples_beyond_from m), (outside_in_triples m g), Hz.
    + intro q0. apply beyond_from.
    + intros z [<- | []]. cbn [tfrom tbeyond ttask fst snd]. split; [auto | split; [auto | intros q0 _; apply ga_begun_hole]].
    + cbn [map apart tfrom fst snd]. split; [intros b [] | exact Logic.I].
    + intros h1 H1. left. apply filter_In in H1 as [H1 P]. destruct (ga_groups_in h1 H1) as [-> | [H1' W']].
      * cbn [gid G] in P. rewrite (ga_within g g (or_introl eq_refl)), ga_Wg in P. discriminate.
      * exists h1. split; [apply filter_In; split; [exact H1' | rewrite W'; reflexivity] | reflexivity].
    + intros h1 c H1 Hc. left. apply filter_In in H1 as [H1 P]. destruct (ga_groups_in h1 H1) as [-> | [H1' W']]; [destruct Hc |].
      exists h1. split; [apply filter_In; split; [exact H1' | rewrite W'; reflexivity] | exact Hc].
    + intros e1 He1. left. apply filter_In in He1 as [He1 _]. apply ga_items_in in He1 as [He1 W'].
      exists e1. split; [apply filter_In; split; [exact He1 | rewrite <- (Xi e1 He1), W'; reflexivity] | reflexivity].
  - set (g0 := fst (fst w)) in *.
    assert (Ng : g0 <> g) by (intro E0; rewrite E0, ga_Wg in W0; discriminate).
    rewrite ga_kind_out in Kw by exact W0.
    assert (Rk : region_kind (kind_of m g0) = true) by (destruct (kind_of m g0); first [contradiction | reflexivity]).
    assert (Rt : region_task M w = region_task m w) by (unfold region_task; fold g0; rewrite ga_kind_out by exact W0; reflexivity).
    rewrite Rt. pose proof (RF w Hw' Kw) as R0. fold g0 in R0.
    set (R := (region_task m w, from g0, beyond g0)) in *.
    destruct (within m g g0) eqn:Wg0.
    + (* a region around the round *)
      assert (In0 : forall z, within m z g = true -> within m z g0 = true).
      { intros z Wz. apply within_iff in Wz. apply within_iff. apply (chain_sub_all m z g g0 T Wz). apply within_iff, Wg0. }
      assert (WM : within M g g0 = true) by (rewrite (ga_within g g0 (or_introl eq_refl)); exact Wg0).
      apply (fresh_list_equiv (R :: outside_triples m g0)).
      { constructor; [apply triple_equiv_refl |].
        replace (outside_triples m g0) with
          (map (trip m) (filter (fun t => negb (within m (group_of t) g0)) (filter Pt (tasks m))) ++
           map (wtrip m) (filter (fun e => negb (same_path (fst (fst e)) g0 || within m (group_of (snd e)) g0)) (filter Pw (awaiting m))) ++
           map (fun e => trip m (snd e)) (filter (fun e => negb (within m (group_of (snd e)) g0)) (filter Pi (items m))));
          [apply OT, WM |].
        unfold outside_triples. f_equal; [| f_equal]; f_equal; apply filter_filter_imp; intros z Hz P.
        - apply negb_true_iff in P. unfold Pt. destruct (within m (group_of z) g) eqn:E0; [rewrite (In0 _ E0) in P; discriminate | reflexivity].
        - apply negb_true_iff, orb_false_iff in P as [_ P]. unfold Pw. destruct (within m (group_of (snd z)) g) eqn:E0;
            [rewrite (In0 _ E0) in P; discriminate | apply orb_true_r].
        - apply negb_true_iff in P. unfold Pi. rewrite (Xi z Hz). destruct (within m (group_of (snd z)) g) eqn:E0;
            [rewrite (In0 _ E0) in P; discriminate | reflexivity]. }
      replace (filter (fun h => negb (within M (gid h) g0)) (groups M)) with (filter (fun h => negb (within m (gid h) g0)) (groups m)).
      2: { rewrite ga_groups. cbn [filter gid G]. rewrite WM. cbn [negb]. rewrite Wg. change (groups X) with (filter (fun h => negb (within m (gid h) g)) (groups m)).
           symmetry. apply filter_filter_imp. intros h _ P. apply negb_true_iff in P. apply negb_true_iff.
           destruct (within m (gid h) g) eqn:E0; [rewrite (In0 _ E0) in P; discriminate | reflexivity]. }
      apply (fresh_list_items _ _ (filter (fun e => negb (within m (group_of (snd e)) g0)) (items m))); [| exact R0].
      intros e He. apply filter_In in He as [He P]. apply ga_items_in in He as [He' W']. rewrite (Xi e He') in W'.
      apply filter_In. split; [exact He' |]. rewrite <- (ga_within _ g0 (or_intror W')). exact P.
    + (* a region apart from the round: the round's start is added *)
      assert (WM : within M g g0 = false) by (rewrite (ga_within g g0 (or_introl eq_refl)); exact Wg0).
      set (Q1 := fun t => negb (within m (group_of t) g0)).
      set (Q2 := fun e : waiter => negb (same_path (fst (fst e)) g0 || within m (group_of (snd e)) g0)).
      set (Q3 := fun e : item => negb (within m (group_of (snd e)) g0)).
      set (LM0 := map (trip m) (filter Q1 (filter Pt (tasks m))) ++ map (wtrip m) (filter Q2 (filter Pw (awaiting m))) ++
                  map (fun e => trip m (snd e)) (filter Q3 (filter Pi (items m)))).
      set (n := trip M begun).
      assert (FLM0 : fresh_list LM0 (groups m) (items m)).
      { unfold LM0. apply fresh_list_filter3, fresh_list_filter3. rewrite <- triples_eq. exact FL. }
      assert (LMc : forall z, In z LM0 -> In z (triples m) /\ In z (outside_triples m g0) /\
        ((exists u, In u (tasks m) /\ within m (group_of u) g = false /\ z = trip m u) \/
         (exists w', In w' (awaiting m) /\ within m (group_of (snd w')) g = false /\ z = wtrip m w') \/
         (exists e, In e (items m) /\ within m (group_of (snd e)) g = false /\ z = trip m (snd e)))).
      { intros z Hz. unfold LM0 in Hz. rewrite !in_app_iff in Hz. unfold outside_triples. rewrite triples_eq, !in_app_iff.
        destruct Hz as [Hz | [Hz | Hz]]; apply in_map_iff in Hz as (v & <- & Hv); apply filter_In in Hv as [Hv P2]; apply filter_In in Hv as [Hv P1].
        - split; [left; apply in_map, Hv | split; [left; apply in_map, filter_In; split; [exact Hv | exact P2] |]].
          left. exists v. split; [exact Hv | split; [apply negb_true_iff, P1 | reflexivity]].
        - assert (Hv' : In v (awaiting M)) by (rewrite ga_awaiting; apply filter_In; split; assumption).
          destruct (ga_waiter_out v Hv') as (_ & Wv & _).
          split; [right; left; apply in_map, Hv | split; [right; left; apply in_map, filter_In; split; [exact Hv | exact P2] |]].
          right; left. exists v. auto.
        - assert (Wv : within m (group_of (snd v)) g = false) by (rewrite <- (Xi v Hv); apply negb_true_iff, P1).
          split; [right; right; apply (in_map (fun e => trip m (snd e))), Hv |].
          split; [right; right; apply (in_map (fun e => trip m (snd e))), filter_In; split; [exact Hv | exact P2] |].
          right; right. exists v. auto. }
      assert (GM0 : forall h1, In h1 (filter (fun h => negb (within M (gid h) g0)) (groups M)) ->
                      h1 = G \/ (In h1 (groups m) /\ within m (gid h1) g = false /\ within m (gid h1) g0 = false)).
      { intros h1 H1. apply filter_In in H1 as [H1 P]. destruct (ga_groups_in h1 H1) as [-> | [H1' W']]; [left; reflexivity | right].
        rewrite ga_within in P by (right; exact W'). apply negb_true_iff in P. auto. }
      assert (IM0 : forall e, In e (filter (fun e => negb (within M (group_of (snd e)) g0)) (items M)) ->
                      In e (items m) /\ within m (group_of (snd e)) g = false /\ within m (group_of (snd e)) g0 = false).
      { intros e He. apply filter_In in He as [He P]. apply ga_items_in in He as [He' W']. rewrite (Xi e He') in W'.
        rewrite ga_within in P by (right; exact W'). apply negb_true_iff in P. auto. }
      assert (Hg0 : exists h0, In h0 (groups m) /\ gid h0 = g0).
      { destruct (find_group m g0) as [h0 |] eqn:F0; [| exfalso; apply (W3 w Hw' F0)]. apply find_group_some in F0. exists h0. exact F0. }
      destruct Hg0 as (h0 & Hh0 & Eh0).
      destruct R0 as (RA0 & RB0 & RC0 & RD0 & RE0). destruct RFg as (RA & RB & RC & RD & RE).
      cbn [map apart] in RA0, RA. destruct RA0 as [RA0 _]. destruct RA as [RA _].
      assert (Ingm : forall h1, In h1 (groups m) -> within m (gid h1) g0 = false -> In h1 (filter (fun h => negb (within m (gid h) g0)) (groups m)))
        by (intros h1 H1 P; apply filter_In; split; [exact H1 | rewrite P; reflexivity]).
      assert (Ing : forall h1, In h1 (groups m) -> within m (gid h1) g = false -> In h1 (filter (fun h => negb (within m (gid h) g)) (groups m)))
        by (intros h1 H1 P; apply filter_In; split; [exact H1 | rewrite P; reflexivity]).
      apply (fresh_list_equiv (R :: n :: LM0)).
      { constructor; [apply triple_equiv_refl |]. unfold outside_triples. rewrite ga_tasks, ga_awaiting, ga_items.
        cbn [filter group_of begun]. rewrite WM. cbn [negb map]. constructor; [apply triple_equiv_refl |].
        rewrite Wt, Ww, Wi. unfold LM0. repeat apply Forall2_app; apply forall2_map_same; intros z Hz;
          (split; [reflexivity | split; intro q0; unfold tfrom, tbeyond, trip, wtrip; cbn [fst snd]]); apply filter_In in Hz as [Hz _].
        all: first [ symmetry; apply (ga_wclaim _ z q0); rewrite ga_awaiting; exact Hz
                   | apply filter_In in Hz as [Hz P]; symmetry; apply (ga_tclaim _ _ q0); [left; exact Hz | apply negb_true_iff, P]
                   | apply filter_In in Hz as [Hz P]; symmetry; apply (ga_tclaim _ _ q0);
                     [right; right; apply in_map, Hz | rewrite <- (Xi z Hz); apply negb_true_iff, P] ]. }
      split; [| split; [| split; [| split]]].
      * cbn [map apart]. split; [| split; [| apply FLM0]].
        -- intros b [<- | Hb] q0 Rq Bq; cbn [tfrom R fst snd] in Rq.
           ++ apply (ga_begun_claim from) in Bq. destruct (from_meet g0 g q0 Rq Bq) as [Fg | Fg].
              ** apply (RB0 R hg (or_introl eq_refl)); [apply Ingm; [exact Hin | exact Wg0] |]. split; [exact Fg | exact (not_eq_sym Ng)].
              ** apply (RB _ h0 (or_introl eq_refl)); [apply Ing; [exact Hh0 | rewrite Eh0; exact W0] |]. rewrite Eh0. split; [exact Fg | exact Ng].
           ++ apply in_map_iff in Hb as (z & <- & Hz). destruct (LMc z Hz) as (_ & Oz & _).
              apply (RA0 (tfrom z) (in_map _ _ _ Oz) q0 Rq Bq).
        -- intros b Hb q0 Nq Bq. apply in_map_iff in Hb as (z & <- & Hz). destruct (LMc z Hz) as (_ & _ & Kz).
           apply (ga_kept_apart z q0 Kz); [apply (ga_begun_claim from), Nq | exact Bq].
      * intros z h1 Hz Hh1 Zb. destruct (GM0 h1 Hh1) as [-> | (H1 & W1' & W2')]; cbn [gid G] in Zb.
        -- destruct Hz as [<- | [<- | Hz]].
           ++ apply (RB0 R hg (or_introl eq_refl)); [apply Ingm; [exact Hin | exact Wg0] | exact Zb].
           ++ destruct (ga_begun_claim beyond g Zb) as [_ E0]. apply E0. reflexivity.
           ++ apply (proj1 (proj2 FLM0) z hg Hz Hin Zb).
        -- destruct Hz as [<- | [<- | Hz]].
           ++ apply (RB0 R h1 (or_introl eq_refl)); [apply Ingm; assumption | exact Zb].
           ++ apply (RB _ h1 (or_introl eq_refl)); [apply Ing; assumption | apply (ga_begun_claim beyond), Zb].
           ++ apply (proj1 (proj2 FLM0) z h1 Hz H1 Zb).
      * intros z q0 h1 Hz Zq Hh1 Hc. destruct (GM0 h1 Hh1) as [-> | (H1 & W1' & W2')]; [destruct Hc |].
        destruct Hz as [<- | [<- | Hz]].
        -- apply (RC0 R q0 h1 (or_introl eq_refl) Zq); [apply Ingm; assumption | exact Hc].
        -- cbn [ttask n trip fst] in Hc. rewrite ga_begun_hole in Hc.
           apply (RC _ q0 h1 (or_introl eq_refl) (ga_begun_claim from q0 Zq)); [apply Ing; assumption | exact Hc].
        -- apply (proj1 (proj2 (proj2 FLM0)) z q0 h1 Hz Zq H1 Hc).
      * assert (Up : forall z q0, In z (R :: n :: LM0) -> tfrom z q0 ->
                   exists a, In a (triples m ++ region_triples m) /\ tfrom a q0 /\ hole_at (ttask z) q0 = hole_at (ttask a) q0).
        { intros z q0 [<- | [<- | Hz]] Zq.
          - exists R. split; [apply (names_region m w Hw' Rk) | auto].
          - exists (start, from g, beyond g). split; [apply (ga_region_g kg ug Hwg) |].
            split; [apply (ga_begun_claim from), Zq | apply ga_begun_hole].
          - exists z. split; [apply in_or_app; left; apply (LMc z Hz) | auto]. }
        intros z z' q0 q1 Hz Hz' Zq Zq' Nq E0. destruct (Up z q0 Hz Zq) as (a & Ha & Aq & Ea). destruct (Up z' q1 Hz' Zq') as (a' & Ha' & Aq' & Ea').
        apply (names_apart_holes _ a a' q0 q1 HA Ha Ha' Aq Aq' Nq). rewrite <- Ea, <- Ea'. exact E0.
      * intros z e Hz He Ze. destruct (IM0 e He) as (He' & W1' & W2').
        destruct Hz as [<- | [<- | Hz]].
        -- apply (RE0 R e (or_introl eq_refl)); [apply filter_In; split; [exact He' | rewrite W2'; reflexivity] | exact Ze].
        -- apply (RE _ e (or_introl eq_refl)); [apply filter_In; split; [exact He' | rewrite W1'; reflexivity] | apply (ga_begun_claim from), Ze].
        -- apply (proj2 (proj2 (proj2 (proj2 FLM0))) z e Hz He' Ze).
Qed.

Lemma ga_full : full M.
Proof.
  split; [apply ga_inv | split; [apply ga_fresh_core | split; [apply ga_bodied |]]].
  split; [apply ga_regions_fresh | apply ga_extra_rest].
Qed.

End Again.

(* The steps of a settled group. Choosing an item is proved; opening a
   trial (`rehomed` and setting aside), ending refused, keeping, and
   starting a round again (`cleared`) are admitted, for the reasons given
   at `step_conflict`. *)
Section GroupStep.
Variables (m : machine) (h : group) (m1 : machine).
Hypotheses (R : reached m) (Fm : full m) (Hin : In h (groups m)) (Hne : gid h <> [])
           (S : group_step m (gid h) = Some m1).

Lemma gstep_trial i t body k :
  nth_error (tasks m) i = Some t -> prog_of t = Attempt body k -> m1 = attempted m i t body k Trial -> full m1.
Admitted.

Lemma gstep_ended why r : m1 = ended m (gid h) why r -> full m1.
Admitted.

Lemma gstep_keep v : m1 = keep improve shape_of m (gid h) v -> full m1.
Admitted.

(* Restated with the round's kind, which [group_step] reads. *)
Lemma gstep_again q key x y start : kind h = Round q key x start -> m1 = again m (gid h) q key y start -> full m1.
Proof. intros K E. subst m1. destruct Fm as (I & Fx). apply (ga_full m h q key x y start I Fx Hin Hne K). Qed.

Lemma gstep_choose j a s t :
  nth_error (items m) j = Some (a, s, t) -> m1 = with_items (with_tasks m (t :: tasks m)) (without j (items m)) -> full m1.
Proof.
  intros Hj E. subst m1. pose proof (nth_error_In _ _ Hj) as He.
  destruct Fm as (I & ((PF & TS & Fit & Un) & Bd & (RF & MA & WP & NB & RS & ELv & ML & HA & TK & WS))).
  pose proof I as ((_ & _ & _ & _ & F & _ & _ & _ & _ & (I1 & I2) & _ & _ & _ & _ & IA & _) & _ & _ & Xi & _).
  set (m1 := with_items (with_tasks m (t :: tasks m)) (without j (items m))).
  pose proof (without_perm (items m) j _ Hj) as Pi.
  destruct Bd as (B1 & B2 & B3 & B4 & B5 & B6 & B7). destruct (B5 _ He) as (Gt & q & a' & St). simpl in Gt, St.
  assert (Inc : incl (items m1) (items m)) by (intros e Hx; apply (in_without _ j), Hx).
  assert (Old : forall u, in_machine m1 u -> in_machine m u).
  { intros u [[<- | H] | [H | H]]; [right; right; apply (in_map snd _ _ He) | left; exact H | right; left; exact H |].
    right; right. apply in_map_iff in H as (e & <- & H). apply in_map, Inc, H. }
  assert (Nt : ~ try_opener m1 t) by (intros (_ & _ & _ & O4 & _); rewrite St in O4; discriminate).
  assert (Env : same_env m m1) by (split; [| split]; intro; reflexivity).
  assert (Fc : fresh_core m1).
  { split; [| split; [intros u H; apply TS, Old, H | split; [intros u H; apply Fit, Old, H |]]].
    - apply places_fresh_list. apply places_fresh_list in PF as (FL & TF). split.
      + apply (fresh_list_items _ _ (items m)); [exact Inc |].
        set (L := map (trip m) (t :: tasks m) ++ map (wtrip m) (awaiting m) ++ map (fun e => trip m (snd e)) (without j (items m))).
        apply (fresh_list_equiv L).
        * rewrite triples_eq. unfold L. cbn [m1 tasks awaiting items with_items with_tasks]. repeat apply Forall2_app.
          all: apply forall2_map_same; intros x _; unfold triple_equiv; split; [reflexivity | split; intro q']; unfold tfrom, tbeyond, trip, wtrip; simpl.
          all: first [symmetry; apply (task_env _ m m1); assumption | symmetry; apply (waiter_env _ m m1); assumption].
        * apply (fresh_list_perm (triples m)); [| exact FL]. rewrite triples_eq. unfold L.
          apply (Permutation_trans (l' := map (trip m) (tasks m) ++ map (wtrip m) (awaiting m) ++
                                         trip m t :: map (fun e => trip m (snd e)) (without j (items m)))).
          -- apply Permutation_app_head, Permutation_app_head. apply (Permutation_map (fun e => trip m (snd e)) Pi).
          -- change (map (trip m) (t :: tasks m)) with (trip m t :: map (trip m) (tasks m)). rewrite !app_assoc.
             rewrite <- app_comm_cons. apply Permutation_sym, Permutation_middle.
      + intros u h1 [<- | Hu] Ou Hh1; [contradiction |]. apply TF; [exact Hu | | exact Hh1].
        apply (try_opener_env m m1); [exact Env | intro; apply (sg_frame_of m m1 eq_refl) | exact Ou].
    - intros u b h1 [<- | Hu] Su; [rewrite St in Su; discriminate | apply Un; assumption]. }
  assert (Hm : forall g, has_main g t = false) by (intro g; unfold has_main; rewrite St; reflexivity).
  assert (W1 : forall x g0, within m1 x g0 = within m x g0) by (intros x g0; apply (sg_within m m1 eq_refl)).
  assert (K1 : forall x, kind_of m1 x = kind_of m x) by (intro x; apply (sg_kind_of m m1 eq_refl)).
  assert (X1 : extra m1).
  { split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]].
    8: { apply (names_refine (triples m ++ region_triples m)); [exact HA |].
         intros b q0 Hb Bq. destruct (names_triples_cases m1 b Hb) as [(u & Hu & ->) | [(w & Hw & ->) | [(e & He0 & ->) | (w & Hw & Kw & ->)]]].
         - cbn [tfrom trip snd fst ttask] in Bq |- *. apply (task_env _ m m1 u q0 Env) in Bq. destruct Hu as [<- | Hu].
           + exists (trip m (snd (a, s, t))). split; [apply names_item, He | auto].
           + exists (trip m u). split; [apply names_task, Hu | auto].
         - cbn [tfrom wtrip snd fst ttask] in Bq |- *. apply (waiter_env _ m m1 w q0 Env) in Bq.
           exists (wtrip m w). split; [apply names_waiter, Hw | auto].
         - cbn [tfrom trip snd fst ttask] in Bq |- *. apply (task_env _ m m1 (snd e) q0 Env) in Bq.
           exists (trip m (snd e)). split; [apply names_item, Inc, He0 | auto].
         - change (awaiting m1) with (awaiting m) in Hw. rewrite K1 in Kw.
           exists (region_task m w, from (fst (fst w)), beyond (fst (fst w))). split; [apply names_region; assumption |].
           cbn [tfrom ttask fst snd] in Bq |- *. split; [exact Bq |]. unfold region_task. rewrite K1. reflexivity. }
    8: { split; [intros g' k' u b Hw Kb; change (awaiting m1) with (awaiting m) in Hw; rewrite K1 in Kb; apply (TK g' k' u b Hw Kb) |
                 intros g' k' u Hw; change (awaiting m1) with (awaiting m) in Hw; rewrite K1; apply (WS g' k' u Hw)]. }
    6: { exact ELv. }
    6: { intros u fs g' rest Hu Su Bf. unfold body_level. rewrite K1. destruct Hu as [[<- | Hu] | Hu].
         - exfalso. rewrite St in Su. destruct fs as [| f fs]; cbn [app] in Su; injection Su as Su Er; [discriminate | destruct fs; discriminate].
         - apply (ML u fs g' rest (or_introl Hu) Su Bf).
         - apply (ML u fs g' rest (Old u (or_intror Hu)) Su Bf). }
    - intros w0 Hw0 Kw0. change (awaiting m1) with (awaiting m) in Hw0. rewrite K1 in Kw0. set (g0 := fst (fst w0)) in *.
      assert (Rt : region_task m1 w0 = region_task m w0) by (unfold region_task; rewrite K1; reflexivity). rewrite Rt.
      pose proof (RF w0 Hw0 Kw0) as F0. fold g0 in F0.
      set (Rg := (region_task m w0, from g0, beyond g0)) in *.
      set (PT := fun u => negb (within m (group_of u) g0)).
      set (PW := fun e : waiter => negb (same_path (fst (fst e)) g0 || within m (group_of (snd e)) g0)).
      set (PI := fun e : item => negb (within m (group_of (snd e)) g0)).
      assert (OTm : outside_triples m g0 = map (trip m) (filter PT (tasks m)) ++ map (wtrip m) (filter PW (awaiting m)) ++
                                           map (fun e => trip m (snd e)) (filter PI (items m))) by reflexivity.
      assert (OT1 : outside_triples m1 g0 = map (trip m1) (filter PT (t :: tasks m)) ++ map (wtrip m1) (filter PW (awaiting m)) ++
                                           map (fun e => trip m1 (snd e)) (filter PI (without j (items m)))).
      { unfold outside_triples. change (tasks m1) with (t :: tasks m). change (awaiting m1) with (awaiting m). change (items m1) with (without j (items m)).
        rewrite (filter_ext (fun t => negb (within m1 (group_of t) g0)) PT) by (intro; unfold PT; rewrite W1; reflexivity).
        rewrite (filter_ext (fun e => negb (same_path (fst (fst e)) g0 || within m1 (group_of (snd e)) g0)) PW) by (intro; unfold PW; rewrite W1; reflexivity).
        rewrite (filter_ext (fun e => negb (within m1 (group_of (snd e)) g0)) PI) by (intro; unfold PI; rewrite W1; reflexivity). reflexivity. }
      set (Lg := map (trip m) (filter PT (t :: tasks m)) ++ map (wtrip m) (filter PW (awaiting m)) ++
                map (fun e => trip m (snd e)) (filter PI (without j (items m)))).
      apply (fresh_list_equiv (Rg :: Lg)).
      { rewrite OT1. constructor; [apply triple_equiv_refl |]. unfold Lg. repeat apply Forall2_app.
        all: apply forall2_map_same; intros x _; unfold triple_equiv; split; [reflexivity | split; intro q']; unfold tfrom, tbeyond, trip, wtrip; simpl.
        all: first [symmetry; apply (task_env _ m m1); assumption | symmetry; apply (waiter_env _ m m1); assumption]. }
      assert (Ii : incl (filter (fun e => negb (within m1 (group_of (snd e)) g0)) (items m1)) (filter PI (items m))).
      { intros e0 H0. apply filter_In in H0 as [H0 P0]. apply filter_In. split; [apply (in_without _ j), H0 | unfold PI; rewrite <- W1; exact P0]. }
      apply (fresh_list_items _ _ _ _ Ii).
      rewrite (filter_ext (fun h => negb (within m1 (gid h) g0)) (fun h => negb (within m (gid h) g0))) by (intro; rewrite W1; reflexivity).
      change (groups m1) with (groups m).
      apply (fresh_list_perm (Rg :: outside_triples m g0)); [| exact F0]. apply perm_skip. rewrite OTm. unfold Lg.
      apply Permutation_sym.
      pose proof (Permutation_filter PI _ _ Pi) as Pf. cbn [filter] in Pf |- *.
      assert (E0 : PI (a, s, t) = PT t) by reflexivity. rewrite E0 in Pf. change (filter (fun e : item => negb (within m (group_of (snd e)) g0)) (items m)) with (filter PI (items m)) in Pf.
      destruct (PT t).
      + cbn [map]. apply (Permutation_trans (l' := (map (trip m) (filter PT (tasks m)) ++ map (wtrip m) (filter PW (awaiting m))) ++
          trip m t :: map (fun e => trip m (snd e)) (filter PI (without j (items m))))).
        * cbn [app]. rewrite (app_assoc (map (trip m) (filter PT (tasks m)))). apply Permutation_middle.
        * rewrite <- app_assoc. apply Permutation_app_head, Permutation_app_head.
          pose proof (Permutation_map (fun e => trip m (snd e)) Pf) as Pm. cbn [map snd] in Pm. exact (Permutation_sym Pm).
      + apply Permutation_app_head, Permutation_app_head.
        pose proof (Permutation_map (fun e => trip m (snd e)) Pf) as Pm. cbn [map snd] in Pm. exact (Permutation_sym Pm).
    - intros u g' Hu Mu. rewrite W1. destruct Hu as [[<- | Hu] | Hu].
      + rewrite St in Mu. destruct Mu as [Mu | []]. discriminate.
      + apply (MA u g' (or_introl Hu) Mu).
      + apply (MA u g' (Old u (or_intror Hu)) Mu).
    - intros g' k' u Hw. rewrite K1. apply (WP g' k' u Hw).
    - intros w0 q0 Hw. rewrite K1. apply (NB w0 q0 Hw).
    - exact RS. }
  split; [| split; [exact Fc | split; [| exact X1]]].
  - apply (inv_tasks_items m); try reflexivity; try assumption.
    + intros t' [<- | Ht'].
      * split; [apply (proj2 (I2 _ He)) |]. intros h' Hin' Hk. pose proof (Xi _ He) as Ea. simpl in Ea. rewrite <- Ea.
        apply (proj2 (proj2 (F h' Hin' Hk)) _ He).
      * split; [apply I1, Ht' |]. intros h' Hin' Hk. apply (proj1 (F h' Hin' Hk)), Ht'.
    + apply openers_fresh, Fc.
    + unfold items_apart. pose proof (Permutation_NoDup (Permutation_map (fun e => (snd (fst e), place_of (snd e))) Pi) IA) as N.
      inversion N. assumption.
  - split; [| split; [| split; [| split]]].
    + intros u [<- | Hu]; [exact Gt | apply B1, Hu].
    + intros u g [<- | Hu] Mu; [rewrite Hm in Mu; discriminate | rewrite (sg_within m m1 eq_refl); apply B2; assumption].
    + intro g. cbn [m1 tasks with_items with_tasks filter]. rewrite Hm. apply B3.
    + intros u b [<- | Hu] Bu; [rewrite St in Bu; destruct Bu as [Bu | []]; discriminate | apply B4; assumption].
    + split; [intros e Hx; apply B5, Inc, Hx |]. split; [intros u g Hu Mu; apply (B6 u g); [apply Old, Hu | exact Mu] |].
      intros g k u u' Hw Ae Hu' Mu'. apply (B7 g k u u' Hw Ae (Old u' Hu') Mu').
Qed.

Lemma gstep_refuse c : m1 = drop (with_said m (waited m c ++ said m)) c None -> full m1.
Admitted.

End GroupStep.

Lemma group_step_full m h m1 :
  reached m -> full m -> In h (groups m) -> gid h <> [] -> group_step m (gid h) = Some m1 -> full m1.
Proof.
  intros R Fm Hin Hne S.
  destruct (group_step_cases m (gid h) m1 S) as
    [(i & t & body & k & Hi & P & E) | [(why & r & E) | [(v & E) | [(h' & q & key & x & y & start & Fh & K & E) |
     [(j & a & s & t & Hj & E) | [(c & E) | (c & Tz & E)]]]]]].
  - eapply gstep_trial; eassumption.
  - eapply gstep_ended; eassumption.
  - eapply gstep_keep; eassumption.
  - rewrite (find_gid m h (proj1 (proj2 (proj1 (proj1 Fm)))) Hin) in Fh. injection Fh as <-. eapply gstep_again; eassumption.
  - eapply gstep_choose; eassumption.
  - eapply gstep_refuse; eassumption.
  - subst m1. apply (gstep_freeze m (gid h) c Fm Tz).
Qed.

Lemma step_full m m1 : reached m -> full m -> In m1 (enabled m) -> full m1.
Proof.
  intros R Fm E. destruct (in_enabled improve final whole cells_of shape_of rule declare m m1 E) as
    [(y & f & x & _ & ->) | [_ [(i & t & Hi & S) | (h & Hin & Hne & S)]]]; [apply step_fault; assumption | |].
  - apply (step_task_full m i t); assumption.
  - apply (group_step_full m h); assumption.
Qed.

Lemma reaches_full m0 m : reaches m0 m -> reached m0 -> full m0 -> full m.
Proof.
  induction 1 as [m0 | m0 m1 m2 E H IH | m0 m1 m2 E H IH]; intros R F; [assumption | |].
  - apply IH; [apply (reached_step m0); assumption | apply (step_full m0); assumption].
  - apply IH; [apply (reached_past m0); assumption |].
    destruct E as [(i & t & Hi & S) | (h & Hin & Hne & S)]; [apply (step_task_full m0 i t) | apply (group_step_full m0 h)]; assumption.
Qed.

(* The conductor's holes are named apart: it has no region. *)
Lemma conductor_holes blocks given answered : holes_apart (conductor blocks given answered).
Proof.
  set (c := conductor blocks given answered). assert (R : region_triples c = []) by reflexivity.
  intros a b q q' Ha Hb Aq Bq E. rewrite R, app_nil_r in Ha, Hb.
  destruct (list_eq_dec Nat.eq_dec q q') as [Eq | Nq]; [exact Eq | exfalso].
  destruct (conductor_places_fresh blocks given answered) as (_ & _ & _ & D & _).
  apply (D (ttask a, tfrom a) (ttask b, tfrom b) q q'); try assumption; rewrite claimants_from; apply (in_map (fun x => (ttask x, tfrom x))); assumption.
Qed.

Lemma conductor_full blocks given answered : full (conductor blocks given answered).
Proof.
  assert (Tc : forall t, In t (tasks (conductor blocks given answered)) -> exists e, t = block_task e) by (intros t Ht; rewrite conductor_tasks in Ht; apply in_map_iff in Ht as (e & <- & _); exists e; reflexivity).
  assert (Mc : forall t, in_machine (conductor blocks given answered) t -> In t (tasks (conductor blocks given answered))) by (intros t [H | [[] | []]]; exact H).
  split; [split; [apply conductor_wf | split; [apply conductor_layers_home | split; [| split; [intros e [] |]]]] |].
  - unfold kind_of. rewrite conductor_root. reflexivity.
  - intros h q Hin Hk. destruct (conductor_group_cases blocks given answered h Hin) as [-> | (i & q' & -> & _)]; [discriminate | reflexivity].
  - split; [split; [apply conductor_places_fresh | split; [apply conductor_tasks_shaped | split]] |].
    + intros t H. destruct (Tc t (Mc t H)) as ([i b] & ->). unfold block_task. cbn.
      split; [discriminate |]. split; [intros k q sc fo op pl st [E | []]; discriminate |].
      split; [intros _; left; exists b; reflexivity |]. split; [left; exact Logic.I |].
      split; [intros fs k sc fo op pl st rest E; symmetry in E; apply app_cons_single in E as (_ & E & _); discriminate |].
      split; [intros fs k q sc fo pl st rest E; symmetry in E; apply app_cons_single in E as (_ & E & _); discriminate |].
      split; [exact Logic.I |]. split; [exact Logic.I | split; [reflexivity | constructor; [exact Logic.I | constructor]]].
    + intros t b h Ht _ _ _ Hh. destruct (conductor_group_cases blocks given answered h Hh) as [-> | (i & q & -> & _)]; discriminate.
    + split; [split; [| split; [| split; [| split]]] |
              split; [intros w [] | split; [| split; [intros g k u [] | split; [intros w q [] | split; [| split; [| split; [| split; [apply conductor_holes | split; [intros g k u b [] | intros g k u []]]]]]]]]]].
      6: { intros t g H Mt. destruct (Tc t (Mc t H)) as ([i b] & ->). destruct Mt as [Mt | []]. discriminate. }
      6: { intros h q key x s Hh Kh. destruct (conductor_group_cases blocks given answered h Hh) as [-> | (i & q' & -> & _)]; discriminate. }
      6: { intros g Kg. destruct (conductor_kind_of blocks given answered g) as [E | (q & E)]; rewrite E in Kg; contradiction. }
      6: { intros t fs g rest H St _. destruct (Tc t (Mc t H)) as ([i b] & ->). cbn in St.
           destruct fs as [| f fs]; cbn [app] in St; injection St as St Er; [discriminate | destruct fs; discriminate]. }
      * intros t Ht. destruct (Tc t Ht) as ([i b] & ->). discriminate.
      * intros t g Ht Mt. destruct (Tc t Ht) as ([i b] & ->). discriminate.
      * intro g. rewrite filter_none; [simpl; lia |]. intros t Ht. destruct (Tc t Ht) as ([i b] & ->). reflexivity.
      * intros t b Ht Bt. destruct (Tc t Ht) as ([i b'] & ->). cbn in Bt |- *. destruct Bt as [Bt | []]. injection Bt as <-.
        exists []. split; [intros fr [] | reflexivity].
      * split; [intros e [] |]. split; [| intros g k u t' []].
        intros t g H Mt. destruct (Tc t (Mc t H)) as ([i b] & ->). destruct Mt as [Mt | []]. discriminate.
Qed.

Lemma reached_full m : reached m -> full m.
Proof.
  intros (b & g & a & Gv & H). apply (reaches_full _ m H); [exists b, g, a; split; [exact Gv | apply reaches_here] | apply conductor_full].
Qed.

Theorem reached_wf m : reached m -> wf improve m.
Proof. intro R. apply (reached_full m R). Qed.

Theorem reached_layers_on_way_proof m : reached m -> layers_on_way m.
Proof. intro R. apply (reached_full m R). Qed.

Theorem reached_layers_home_proof m : reached m -> layers_home m.
Proof.
  intro R. destruct (reached_full m R) as (((T & N & _) & L & K & _) & _). apply on_way_home; assumption.
Qed.

Theorem reached_shaped_proof m : reached m -> shaped m.
Proof. intro R. apply (reached_full m R). Qed.

Theorem reached_bodies_proof m : reached m -> bodies m.
Proof. intro R. apply bodied_bodies, (reached_full m R). Qed.

End Preserved.

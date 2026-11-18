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
From Stdlib Require Import List Arith Bool Lia.
From Proof Require Import Design Machine Invariants Respect.
Import ListNotations.

Section Preserved.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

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

Lemma conductor_groups : groups c = map (fun e => Group [fst e] [] (Block (snd e)) [] [] None []) bs ++ [Group [] [] Root given [] None []].
Proof. reflexivity. Qed.

Lemma bs_fst : map fst bs = seq 0 (length asked).
Proof. apply map_fst_combine. apply length_seq. Qed.

Lemma bs_snd : map snd bs = asked.
Proof. apply map_snd_combine. apply length_seq. Qed.

Lemma asked_nodup : NoDup asked.
Proof. apply NoDup_filter, NoDup_nodup. Qed.

Lemma conductor_group_cases h :
  In h (groups c) ->
  (h = Group [] [] Root given [] None []) \/
  (exists i q, h = Group [i] [] (Block q) [] [] None [] /\ In (i, q) bs).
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

Lemma conductor_root : find_group c [] = Some (Group [] [] Root given [] None []).
Proof.
  apply (find_gid c (Group [] [] Root given [] None [])); [apply conductor_names |]. rewrite conductor_groups. apply in_or_app. right. left. reflexivity.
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
    apply in_map_iff. exists (Group [i] [] (Block q) [] [] None []). split; [reflexivity |].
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

End Preserved.

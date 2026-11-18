(* The diamond for plain rules, in its two cases with a group's step.

   Under plain rules (`simple_decl`, Diamond.v) a group with a step gives
   its body's refusal, is kept, or refuses one stuck group inside it: no
   trial opens and nothing is chosen. A group with a step is settled, so
   every task inside it is blocked, and two groups with a step are never
   one inside the other. Each step then edits a part of the tree of
   groups the other does not read, and the two edits commute.

   The proof reads each edit as what it does to the tasks, the waiters,
   the verdicts and each group found by its name (`alike_by_find`,
   Respect.v), and shows the second step reads alike before and after
   the first. A task's step is read as an edit (`tedit`) that
   `task_replay` shows is again its step after the group's; a group's
   step as a plan (`plan`) that `frame_step` shows is again its step after
   an edit that leaves the group's frame as it was (`frame_kept`). A task
   whose conflict fails an attempt around the group takes the group's
   step with it (`fails_absorb`). *)
From Stdlib Require Import List Arith Bool Permutation Lia.
From Proof Require Import Design Machine Invariants Independence Alike Respect Diamond.
Import ListNotations.

Section DiamondGroups.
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
Local Abbreviation keep := (keep improve).
Local Abbreviation held := (held improve).

(* ------------------------------------------------------------ reaching *)

(* One step after a reached machine is reached. *)
Lemma reaches_last a b c :
  reaches improve final cells_of rule declare a b -> In c (enabled b) -> reaches improve final cells_of rule declare a c.
Proof.
  induction 1 as [b | a m1 b H R IH]; intro E.
  - apply (reaches_step _ _ _ _ _ b c c E). apply reaches_here.
  - apply (reaches_step _ _ _ _ _ a m1 c H). apply IH. assumption.
Qed.

Lemma reached_step m m1 : reached m -> In m1 (enabled m) -> reached m1.
Proof.
  intros (bs & gv & an & R) E. exists bs, gv, an. eapply reaches_last; eassumption.
Qed.

(* What a plain machine reached keeps true beyond `wf` and
   `layers_home`, besides `bodies` and `shaped` (Invariants.v): a cell
   made is a hole, and a block's try is open only while the block has not
   left, inside its block's group. Each is kept by every step of plain
   rules, from a conductor. *)
Definition tries_shape (m : machine) :=
  (forall h c, In h (groups m) -> In c (made h) -> is_hole c = true) /\
  (forall h b, In h (groups m) -> kind h = Try b -> gone m b = false) /\
  (forall h b, In h (groups m) -> kind h = Try b ->
     exists hb q, In hb (groups m) /\ kind hb = Block q /\ key_of q [] = b /\ within m (gid h) (gid hb) = true).

Lemma reached_tries_shape m : simple_decl declare -> reached m -> tries_shape m.
Proof. intros _ R. exact (reached_tries improve final cells_of rule declare m R). Qed.

(* Everything this file reads of a reached machine's shape. *)
Definition plain_shape (m : machine) :=
  (forall h c, In h (groups m) -> In c (made h) -> is_hole c = true) /\
  (forall h b, In h (groups m) -> kind h = Try b -> gone m b = false) /\
  (forall t x rest, In t (tasks m) -> stack t = MainOf x :: rest -> group_of t = x) /\
  (forall t, In t (tasks m) -> group_of t <> []) /\
  (forall h q, In h (groups m) -> kind h = Block q -> up h = []) /\
  (forall h b, In h (groups m) -> kind h = Try b ->
     exists hb q, In hb (groups m) /\ kind hb = Block q /\ key_of q [] = b /\ within m (gid h) (gid hb) = true) /\
  (forall t b rest, In t (tasks m) -> stack t = BlockOf b :: rest -> rest = []).

Lemma reached_plain_shape m : simple_decl declare -> reached m -> plain_shape m.
Proof.
  intros D R. destruct (reached_tries_shape m D R) as (T1 & T2 & T7).
  destruct (reached_bodies improve final cells_of rule declare m R) as (B4 & B9 & B3 & _).
  destruct (Invariants.reached_shaped improve final cells_of rule declare m R) as (_ & _ & S6).
  split; [exact T1 | split; [exact T2 | split; [| split; [exact B4 | split; [exact S6 | split; [exact T7 |]]]]]].
  - intros t x rest Hin Es. apply (B3 t x rest Hin Es).
  - intros t b rest Hin Es. apply (B9 t b rest Hin Es).
Qed.

(* ------------------------------------------------------------ the tree *)

Lemma find_group_in m h : names_once m -> In h (groups m) -> find_group m (gid h) = Some h.
Proof.
  unfold names_once, find_group. intros N Hin. induction (groups m) as [| x l IH]; [contradiction |].
  simpl in *. inversion N as [| ? ? Hx N1]; subst. destruct Hin as [-> | Hin].
  - rewrite same_path_refl. reflexivity.
  - destruct (same_path (gid x) (gid h)) eqn:E.
    + apply same_path_true in E. exfalso. apply Hx. rewrite E. apply in_map. assumption.
    + apply IH; assumption.
Qed.

Lemma find_group_found m g : find_group m g <> None -> exists h, find_group m g = Some h.
Proof. destruct (find_group m g) as [h |]; [exists h; reflexivity | contradiction]. Qed.

Lemma climb_head n m g : exists rest, climb n m g = g :: rest.
Proof. destruct n; simpl; [exists []; reflexivity | destruct (same_path (up_of m g) g); eexists; reflexivity]. Qed.

Lemma chain_hd m g : exists rest, chain m g = g :: rest.
Proof. apply climb_head. Qed.

(* A climb through [y] goes on as [y]'s own climb, past groups that are not
   Root. *)
Lemma climb_split n m g y :
  up_of m [] = [] -> In y (climb n m g) ->
  exists p k, k <= n /\ climb n m g = p ++ climb k m y /\ ~ In [] p.
Proof.
  intro Hr. revert g. induction n as [| n IH]; intros g Hin.
  - simpl in Hin. destruct Hin as [<- | []]. exists [], 0. simpl. auto.
  - simpl in Hin |- *. destruct (same_path (up_of m g) g) eqn:E.
    + destruct Hin as [<- | []]. exists [], (S n). simpl. rewrite E. auto.
    + destruct Hin as [<- | Hin].
      * exists [], (S n). simpl. rewrite E. auto.
      * destruct (IH _ Hin) as (p & k & Hk & Hc & Hp). exists (g :: p), k. split; [lia |]. rewrite Hc. split; [reflexivity |].
        intros [Hg | Hg]; [| contradiction]. subst g. rewrite Hr in E. simpl in E. discriminate.
Qed.

(* In a tree, the chain of [x] through [y] ends as the chain of [y]. *)
Lemma chain_suffix m x y :
  tree m -> In [] (chain m x) -> In y (chain m x) -> exists p, chain m x = p ++ chain m y.
Proof.
  intros T R Hy. pose proof (proj1 (proj2 T)) as Hr. unfold chain in *.
  destruct (climb_split _ m x y Hr Hy) as (p & k & Hk & Hc & Hp). exists p. rewrite Hc in R |- *.
  apply in_app_iff in R as [R | R]; [contradiction |].
  replace (length (groups m)) with (k + (length (groups m) - k)) by lia. rewrite climb_stable by assumption. reflexivity.
Qed.

Lemma within_chain m x a : within m x a = true <-> In a (chain m x).
Proof.
  unfold within. rewrite existsb_exists. split.
  - intros [y [Hy E]]. apply same_path_true in E. subst. assumption.
  - intro H. exists a. split; [assumption | apply same_path_refl].
Qed.

Lemma within_refl m x : within m x x = true.
Proof. apply within_chain. apply chain_head. Qed.

Lemma tree_root m x : tree m -> find_group m x <> None -> In [] (chain m x).
Proof. intros T F. apply tree_root_in; assumption. Qed.

Lemma within_trans m x y z :
  tree m -> find_group m x <> None -> within m x y = true -> within m y z = true -> within m x z = true.
Proof.
  intros T F Hy Hz. apply within_chain in Hy, Hz. apply within_chain.
  destruct (chain_suffix m x y T (tree_root m x T F) Hy) as [p E]. rewrite E. apply in_or_app. right. assumption.
Qed.

(* Two groups around one are one around the other. *)
Lemma within_comparable m x a b :
  tree m -> find_group m x <> None -> within m x a = true -> within m x b = true ->
  within m a b = true \/ within m b a = true.
Proof.
  intros T F Ha Hb. apply within_chain in Ha, Hb.
  destruct (chain_suffix m x a T (tree_root m x T F) Ha) as [p Ep].
  destruct (chain_suffix m x b T (tree_root m x T F) Hb) as [q Eq].
  rewrite Ep in Eq. rewrite !within_chain.
  destruct (app_eq_app _ _ _ _ Eq) as [r [[E1 E2] | [E1 E2]]].
  - right. rewrite E2. apply in_or_app. right. apply chain_head.
  - left. rewrite E2. apply in_or_app. right. apply chain_head.
Qed.

(* A group other than Root has its chain through its up. *)
Lemma chain_up m g :
  tree m -> find_group m g <> None -> g <> [] -> chain m g = g :: chain m (up_of m g).
Proof.
  intros T F Hg. pose proof T as (_ & Hr & Hu & _).
  destruct (find_group_found m g F) as [h Eh]. pose proof Eh as Eh'. apply find_group_some in Eh' as [Hin Hid].
  assert (Hup : up_of m g = up h) by (unfold up_of; rewrite Eh; reflexivity).
  destruct (Hu h Hin) as [Fu Ne]; [congruence |].
  assert (R : In [] (chain m g)) by (apply tree_root; assumption).
  unfold chain in *. destruct (length (groups m)) as [| n] eqn:L.
  - destruct (groups m); [contradiction | discriminate].
  - simpl in R |- *. rewrite Hup in *. destruct (same_path (up h) g) eqn:E.
    + apply same_path_true in E. congruence.
    + f_equal. destruct R as [R | R]; [congruence |].
      rewrite <- (climb_stable n 1 m (up h)) by assumption. rewrite Nat.add_1_r. reflexivity.
Qed.

Lemma within_up m g a :
  tree m -> find_group m g <> None -> g <> [] ->
  within m g a = true <-> g = a \/ within m (up_of m g) a = true.
Proof.
  intros T F Hg. rewrite !within_chain, (chain_up m g T F Hg). simpl. split; intros [H | H]; auto.
Qed.

(* A chain is read off the ups along it: in another tree with the same
   ups there, it is the same. *)
Lemma chain_kept m m1 x :
  tree m -> tree m1 -> find_group m x <> None ->
  (forall y, In y (chain m x) -> find_group m1 y <> None /\ up_of m1 y = up_of m y) ->
  chain m1 x = chain m x.
Proof.
  intros T T1 F H. apply chain_same; try assumption. intros y Hy. destruct (H y Hy). split; assumption.
Qed.

Lemma strictly_iff m x a : strictly m x a = true <-> within m x a = true /\ x <> a.
Proof.
  unfold strictly. rewrite andb_true_iff, negb_true_iff. split; intros [H1 H2]; split; try assumption.
  - intro E. subst. rewrite same_path_refl in H2. discriminate.
  - destruct (same_path x a) eqn:E; [apply same_path_true in E; contradiction | reflexivity].
Qed.


(* ------------------------------------------------------------ plain machines *)

Definition ordinary (k : gkind) := match k with Trial | Round _ _ _ _ => False | _ => True end.

Lemma kind_of_plain m x : plain m -> ordinary (kind_of m x).
Proof.
  intros (_ & _ & Hk & _). unfold kind_of. destruct (find_group m x) as [h |] eqn:E; [| exact I].
  apply find_group_some in E as [Hin _]. apply Hk. assumption.
Qed.

Lemma through_plain m x : plain m -> through m x = false.
Proof. intro P. unfold through. pose proof (kind_of_plain m x P). destruct (kind_of m x); try reflexivity; contradiction. Qed.

Lemma frame_of_plain m g : plain m -> frame_of m g = g.
Proof.
  intro P. unfold frame_of. destruct (chain_hd m g) as [r E]. rewrite E. simpl. rewrite through_plain by assumption. reflexivity.
Qed.

Lemma to_frame_plain m g : plain m -> to_frame m g = [g].
Proof.
  intro P. unfold to_frame. destruct (chain_hd m g) as [r E]. rewrite E. simpl. rewrite through_plain by assumption. reflexivity.
Qed.

Lemma upto_round_plain m l : plain m -> upto_round m l = l.
Proof.
  intro P. induction l as [| x l IH]; simpl; [reflexivity |]. pose proof (kind_of_plain m x P).
  destruct (kind_of m x); try contradiction; rewrite IH; reflexivity.
Qed.

Lemma attempt_of_plain m g : plain m -> attempt_of m g = g.
Proof.
  intro P. unfold attempt_of. destruct (chain_hd m g) as [r E]. rewrite E. simpl. pose proof (kind_of_plain m g P).
  destruct (kind_of m g); try contradiction; reflexivity.
Qed.

Lemma ordinary_in m h : plain m -> In h (groups m) -> ordinary (kind h).
Proof. intros (_ & _ & Hk & _) Hin. apply Hk. assumption. Qed.

Lemma deferring_plain m h : plain m -> In h (groups m) -> deferring m h = false.
Proof.
  intros P Hin. pose proof (ordinary_in m h P Hin). unfold Machine.deferring.
  destruct (kind h); try contradiction; reflexivity.
Qed.

Lemma opener_plain m t : plain m -> In t (tasks m) -> opener t = false.
Proof.
  intros (_ & _ & _ & Ht & _) Hin. unfold opener. rewrite (Ht t Hin). destruct (prog_of t); reflexivity.
Qed.

Lemma least_at_none {A} (ok : A -> bool) lt l : (forall x, In x l -> ok x = false) -> least_at ok lt l = None.
Proof.
  intro H. unfold least_at. rewrite filter_none; [reflexivity |].
  intros [i x] Hx. simpl. apply H. apply in_indexed in Hx. eapply nth_error_In. eassumption.
Qed.

Lemma least_some {A} (lt : A -> A -> bool) x l : exists c, least lt (x :: l) = Some c.
Proof.
  unfold least. simpl. generalize x. induction l as [| y l IH]; intro z; simpl; [exists z; reflexivity |].
  destruct (lt y z); apply IH.
Qed.

Lemma stuck_inside_cons m g : exists c l, stuck_inside m g = c :: l.
Proof.
  unfold stuck_inside. destruct (through m g); [eexists; eexists; reflexivity |].
  destruct (filter _ _) as [| c l]; eexists; eexists; reflexivity.
Qed.

(* The stuck group a group with nothing else to do refuses. *)
Definition stuck_least m g := match least (fun a b => earlier a b) (stuck_inside m g) with Some c => c | None => g end.

Definition refused_step m g := drop (with_said m (waited m (stuck_least m g) ++ said m)) (stuck_least m g) None.

Definition busy m g := existsb (fun t => within m (group_of t) g) (tasks m) || existsb (fun x => strictly m (gid x) g) (groups m).

(* A plain group's step: give its body's refusal, be kept, or refuse a
   stuck group. *)
Definition plain_step m g h :=
  match main h with
  | Some (Refused d) => ended m g (Some (Gave d)) (Refused d)
  | Some (Ok v) => if busy m g then refused_step m g else keep m g v
  | None => refused_step m g
  end.

Lemma group_step_plain m g :
  plain m ->
  group_step m g = if settled m g then match find_group m g with Some h => Some (plain_step m g h) | None => None end else None.
Proof.
  intro P. pose proof P as (Hi & Hx & Hk & Ht & Hw). unfold Machine.group_step.
  destruct (settled m g); simpl; [| reflexivity].
  destruct (find_group m g) as [h |] eqn:Eh; [| reflexivity].
  apply find_group_some in Eh as [Hin Hid].
  rewrite (deferring_plain m h P Hin).
  rewrite least_at_none by (intros t Ht'; rewrite (opener_plain m t P Ht'), andb_false_r; reflexivity).
  rewrite Hi. simpl.
  destruct (stuck_inside_cons m g) as (c0 & l0 & Es).
  destruct (least_some (fun a b => earlier a b) c0 l0) as [c Ec].
  assert (Er : stuck_least m g = c) by (unfold stuck_least; rewrite Es, Ec; reflexivity).
  unfold plain_step, refused_step, busy. rewrite Er, Es, Ec.
  pose proof (ordinary_in m h P Hin) as O.
  destruct (main h) as [[v | d] |], (kind h); try contradiction; try reflexivity;
    simpl; destruct (_ || _); reflexivity.
Qed.


(* ------------------------------------------------------------ reading a machine *)

Lemma chain_ups m m1 x :
  length (groups m1) = length (groups m) -> (forall y, up_of m1 y = up_of m y) -> chain m1 x = chain m x.
Proof. intros L U. unfold chain. rewrite L. apply climb_agree. intros y _. apply U. Qed.

Lemma upto_round_kinds m m1 l : (forall y, kind_of m1 y = kind_of m y) -> upto_round m1 l = upto_round m l.
Proof. intro K. induction l as [| y l IH]; simpl; [reflexivity |]. rewrite K, IH. reflexivity. Qed.

Lemma held_in_layers m m1 gs f :
  (forall y, In y gs -> find (layer_of m1 y) f = find (layer_of m y) f) -> held_in improve m1 gs f = held_in improve m gs f.
Proof.
  intro H. unfold held_in. induction gs as [| y gs IH]; simpl; [reflexivity |].
  rewrite H by (left; reflexivity). rewrite IH by (intros; apply H; right; assumption). reflexivity.
Qed.

(* What a chain holds of a fact, where its values join, is their join. *)
Lemma held_in_join_all m gs f o :
  join_all improve f (on_groups m gs f) = Some o -> held_in improve m gs f = o.
Proof.
  revert o. induction gs as [| y gs IH]; intros o H.
  - simpl in H. injection H as <-. reflexivity.
  - unfold on_groups in H. cbn [flat_map] in H. fold (on_groups m gs f) in H.
    unfold held_in. cbn [map fold_right]. fold (held_in improve m gs f).
    destruct (find (layer_of m y) f) as [v |]; simpl in H; [| apply IH; assumption].
    destruct (join_all improve f (on_groups m gs f)) as [[w |] |] eqn:E; try discriminate.
    + rewrite (IH _ eq_refl). destruct (improve f w v); [injection H as <-; reflexivity | discriminate].
    + rewrite (IH _ eq_refl). injection H as <-. reflexivity.
Qed.

(* ------------------------------------------------------------ resuming *)

(* The task a waiter for [g] goes on as. *)
Definition resumed (aw : list waiter) g r (at_ : option (list nat)) : list task :=
  match List.find (fun e => same_path (fst (fst e)) g) aw with
  | Some (_, k, t) => [Task (k r) (stack t) (scope_of t) (forces_of t) (open_of t) (group_of t)
                            (match at_ with Some p => p | None => place_of t end) (stage_of t)]
  | None => []
  end.

Lemma filter_find_none {A} (p : A -> bool) l : List.find p l = None -> filter (fun e => negb (p e)) l = l.
Proof.
  intro E. induction l as [| x l IH]; simpl in *; [reflexivity |].
  destruct (p x); [discriminate | simpl; rewrite IH; auto].
Qed.

Lemma resume_parts m g r a :
  tasks (resume m g r a) = resumed (awaiting m) g r a ++ tasks m /\
  awaiting (resume m g r a) = filter (fun e => negb (same_path (fst (fst e)) g)) (awaiting m) /\
  groups (resume m g r a) = groups m /\ items (resume m g r a) = items m /\ aside (resume m g r a) = aside m /\
  verdicts (resume m g r a) = verdicts m.
Proof.
  unfold resume, resumed. destruct (List.find (fun e => same_path (fst (fst e)) g) (awaiting m)) as [[[x k] t] |] eqn:E.
  - simpl. repeat split; reflexivity.
  - simpl. rewrite (filter_find_none _ _ E). repeat split; reflexivity.
Qed.

Lemma find_filter_pass {A} (p q : A -> bool) l :
  (forall x, p x = true -> q x = true) -> List.find p (filter q l) = List.find p l.
Proof.
  intro H. induction l as [| x l IH]; simpl; [reflexivity |].
  destruct (p x) eqn:E; [rewrite (H x E); simpl; rewrite E; reflexivity |].
  destruct (q x); simpl; [rewrite E |]; assumption.
Qed.

Lemma find_group_filter gs (P : list nat -> bool) x :
  List.find (fun h => same_path (gid h) x) (filter (fun h => negb (P (gid h))) gs) =
  if P x then None else List.find (fun h => same_path (gid h) x) gs.
Proof.
  induction gs as [| y gs IH]; simpl; [destruct (P x); reflexivity |].
  destruct (P (gid y)) eqn:Ey; simpl.
  - rewrite IH. destruct (same_path (gid y) x) eqn:E; [| reflexivity]. apply same_path_true in E. subst. rewrite Ey. reflexivity.
  - destruct (same_path (gid y) x) eqn:E; [| assumption]. apply same_path_true in E. subst. rewrite Ey. reflexivity.
Qed.

(* ------------------------------------------------------------ a group ends *)

Definition verdict_of m c (r : result) : list (nat * result) := match kind_of m c with Block q => [(q, r)] | _ => [] end.

(* A group ended: what is inside it goes, the waiter for it goes on, and a
   block's verdict is given. *)
Lemma ended_parts m c why r :
  aside m = [] ->
  tasks (ended m c why r) = resumed (awaiting m) c r None ++ filter (fun t => negb (within m (group_of t) c)) (tasks m) /\
  awaiting (ended m c why r) =
    filter (fun e => negb (same_path (fst (fst e)) c))
           (filter (fun e => same_path (fst (fst e)) c || negb (within m (group_of (snd e)) c)) (awaiting m)) /\
  (forall x, find_group (ended m c why r) x = if within m x c then None else find_group m x) /\
  verdicts (ended m c why r) = verdict_of m c r ++ verdicts m /\
  items (ended m c why r) = filter (fun e => negb (within m (fst (fst e)) c)) (items m) /\
  aside (ended m c why r) = [] /\
  length (groups (ended m c why r)) <= length (groups m).
Proof.
  intro Hx. unfold ended. rewrite Hx. cbn beta iota zeta delta [List.find]. unfold verdict_of.
  set (m1 := match kind_of m c, why with
             | Try b, Some w => with_said (cleared m c) ((b, w) :: said (cleared m c))
             | Block q, _ => match why with
                             | Some w => with_said (with_verdicts (cleared m c) ((q, r) :: verdicts (cleared m c)))
                                           ((key_of q [], w) :: said (with_verdicts (cleared m c) ((q, r) :: verdicts (cleared m c))))
                             | None => with_verdicts (cleared m c) ((q, r) :: verdicts (cleared m c)) end
             | _, _ => cleared m c end).
  assert (E : tasks m1 = tasks (cleared m c) /\ awaiting m1 = awaiting (cleared m c) /\ groups m1 = groups (cleared m c) /\
              items m1 = items (cleared m c) /\ aside m1 = aside (cleared m c) /\
              verdicts m1 = match kind_of m c with Block q => [(q, r)] | _ => [] end ++ verdicts m).
  { subst m1. destruct (kind_of m c), why; repeat split; reflexivity. }
  destruct E as (Et & Ew & Eg & Ei & Ex & Ev).
  destruct (resume_parts m1 c r None) as (Rt & Rw & Rg & Ri & Rx & Rv).
  rewrite Rt, Rw, Rg, Ri, Rx, Rv, Et, Ew, Eg, Ei, Ex, Ev. simpl.
  repeat split.
  - unfold resumed. rewrite find_filter_pass; [reflexivity |]. intros e He. rewrite He. reflexivity.
  - intro x. unfold find_group at 1. rewrite Rg, Eg. simpl. apply (find_group_filter (groups m) (fun y => within m y c)).
  - rewrite Hx. reflexivity.
  - apply filter_le.
Qed.

(* ------------------------------------------------------------ a layer joined *)

(* What a fact holds after a value is joined into what was held. *)
Definition merged f (o w : option nat) : option nat :=
  match w with None => o | Some v => match o with None => Some v | Some o => improve f o v end end.

Definition with_layer (h : group) l := Group (gid h) (up h) (kind h) l (made h) (main h) (ends h).

(* A value joins what a group's chain holds, and what its layer holds. *)
Definition joins_well m u (hu : group) f v :=
  (match held_in improve m (upto_round m (chain m u)) f with Some w => improve f w v <> None | None => True end) /\
  (match find (layer hu) f with Some o => improve f o v <> None | None => True end).

Lemma joins_spec m u hu xs :
  find_group m u = Some hu -> NoDup (map fst xs) -> (forall f v, In (f, v) xs -> joins_well m u hu f v) ->
  exists m1 L, joins improve m u xs = inl m1 /\
    tasks m1 = tasks m /\ awaiting m1 = awaiting m /\ items m1 = items m /\ aside m1 = aside m /\ verdicts m1 = verdicts m /\
    length (groups m1) = length (groups m) /\
    (forall x, find_group m1 x = if same_path x u then Some (with_layer hu L) else find_group m x) /\
    (forall f, find L f = match find xs f with Some v => merged f (find (layer hu) f) (Some v) | None => find (layer hu) f end).
Proof.
  intros Hu. induction xs as [| [f v] xs IH]; intros N W.
  - exists m, (layer hu). simpl. repeat split; try reflexivity.
    intro x. destruct (same_path x u) eqn:E; [| reflexivity]. apply same_path_true in E. subst.
    rewrite Hu. destruct hu; reflexivity.
  - simpl in N. inversion N as [| ? ? Nf N1]; subst.
    destruct (IH N1 (fun f' v' H => W f' v' (or_intror H))) as (m0 & L0 & J0 & At & Aw & Ai & Ax & Av & Al & Fg & Fl).
    simpl. rewrite J0. simpl.
    assert (U : forall y, up_of m0 y = up_of m y).
    { intro y. unfold up_of. rewrite Fg. destruct (same_path y u) eqn:E; [| reflexivity].
      apply same_path_true in E. subst. rewrite Hu. reflexivity. }
    assert (K : forall y, kind_of m0 y = kind_of m y).
    { intro y. unfold kind_of. rewrite Fg. destruct (same_path y u) eqn:E; [| reflexivity].
      apply same_path_true in E. subst. rewrite Hu. reflexivity. }
    assert (Lf : forall y, find (layer_of m0 y) f = find (layer_of m y) f).
    { intro y. unfold layer_of. rewrite Fg. destruct (same_path y u) eqn:E; [| reflexivity].
      apply same_path_true in E. subst. rewrite Hu. simpl. rewrite Fl.
      destruct (find xs f) eqn:E2; [| reflexivity]. exfalso. apply Nf.
      clear -E2. induction xs as [| [a b] xs IH]; simpl in *; [discriminate |].
      destruct (Nat.eqb f a) eqn:E; [left; apply Nat.eqb_eq in E; congruence | right; apply IH; assumption]. }
    assert (Hold : find (layer_of m0 u) f = find (layer hu) f).
    { rewrite Lf. unfold layer_of. rewrite Hu. reflexivity. }
    destruct (W f v (or_introl eq_refl)) as [W1 W2].
    rewrite told_in_decision. unfold told_decision.
    rewrite (chain_ups m m0 u Al U), (upto_round_kinds m m0 _ K), (held_in_layers m m0 _ f (fun y _ => Lf y)), Hold.
    assert (Fits : match held_in improve m (upto_round m (chain m u)) f with
                   | Some w => match improve f w v with Some _ => true | None => false end | None => true end = true).
    { destruct (held_in improve m (upto_round m (chain m u)) f); [| reflexivity].
      destruct (improve f n v); [reflexivity | contradiction]. }
    rewrite Fits. simpl.
    assert (Fg0u : find_group m0 u = Some (with_layer hu L0)) by (rewrite Fg, same_path_refl; reflexivity).
    assert (Tell : forall x, exists L1, (forall f', find L1 f' = if Nat.eqb f' f then Some x else find L0 f') /\
                   forall y, find_group (tell_in m0 u f x) y = if same_path y u then Some (with_layer hu L1) else find_group m y).
    { intro x. exists ((f, x) :: L0). split; [intro f'; reflexivity |].
      intro y. rewrite find_group_tell_in, Fg. destruct (same_path y u); [reflexivity | destruct (find_group m y); reflexivity]. }
    destruct (find (layer hu) f) as [o |] eqn:Eo.
    + destruct (improve f o v) as [x |] eqn:Ex; [| contradiction].
      destruct (Nat.eqb x o) eqn:Exo; simpl.
      * apply Nat.eqb_eq in Exo. subst x. exists m0, L0. repeat split; try assumption.
        intro f'. rewrite Fl. simpl. destruct (Nat.eqb f' f) eqn:E; [| reflexivity].
        apply Nat.eqb_eq in E. subst f'. rewrite Eo, Ex.
        destruct (find xs f) eqn:E2; [| reflexivity]. exfalso. apply Nf.
        clear -E2. induction xs as [| [a b] xs IH]; simpl in *; [discriminate |].
        destruct (Nat.eqb f a) eqn:E; [left; apply Nat.eqb_eq in E; congruence | right; apply IH; assumption].
      * destruct (Tell x) as (L1 & F1 & G1). exists (tell_in m0 u f x), L1.
        rewrite tasks_tell_in, awaiting_tell_in, items_tell_in, aside_tell_in, verdicts_tell_in, length_groups_tell_in.
        repeat split; try assumption.
        intro f'. rewrite F1, Fl. simpl. destruct (Nat.eqb f' f) eqn:E; [apply Nat.eqb_eq in E; subst; rewrite Eo, Ex; reflexivity | reflexivity].
    + simpl. destruct (Tell v) as (L1 & F1 & G1). exists (tell_in m0 u f v), L1.
      rewrite tasks_tell_in, awaiting_tell_in, items_tell_in, aside_tell_in, verdicts_tell_in, length_groups_tell_in.
      repeat split; try assumption.
      intro f'. rewrite F1, Fl. simpl. destruct (Nat.eqb f' f) eqn:E; [apply Nat.eqb_eq in E; subst; rewrite Eo; reflexivity | reflexivity].
Qed.


(* What keeping a group reads of a machine. *)
Definition keepable m := tree m /\ names_once m /\ waiter_in_parent m /\ waiters_live m /\ consistent improve m.

Lemma wf_keepable m : wf improve m -> keepable m.
Proof. intros (T & N & _ & _ & _ & Wp & _ & Wl & _ & _ & _ & _ & _ & _ & _ & _ & C). exact (conj T (conj N (conj Wp (conj Wl C)))). Qed.

(* A layer joined into the group around, where the machine's chains join:
   no join refuses. *)
Lemma keep_joins_well m g hg hu f v :
  keepable m -> plain m -> find_group m g = Some hg -> g <> [] -> find_group m (up hg) = Some hu ->
  find (layer hg) f = Some v -> joins_well m (up hg) hu f v.
Proof.
  intros W P Hg Ng Hu Hv. pose proof W as (T & _ & _ & _ & C).
  destruct laws as (_ & _ & La).
  assert (Fg : find_group m g <> None) by congruence.
  assert (Eu : up_of m g = up hg) by (unfold up_of; rewrite Hg; reflexivity).
  specialize (C g f). rewrite upto_round_plain in C by assumption. rewrite (chain_up m g T Fg Ng), Eu in C.
  unfold on_groups in C. cbn [flat_map] in C. fold (on_groups m (chain m (up hg)) f) in C.
  assert (Lg : layer_of m g = layer hg) by (unfold layer_of; rewrite Hg; reflexivity).
  rewrite Lg, Hv in C. simpl in C.
  destruct (join_all improve f (on_groups m (chain m (up hg)) f)) as [o |] eqn:Ej; [| contradiction].
  split.
  - rewrite upto_round_plain by assumption. rewrite (held_in_join_all m _ f o Ej).
    destruct o as [w |]; [| exact I]. destruct (improve f w v); [discriminate | contradiction].
  - destruct (find (layer hu) f) as [o' |] eqn:Eo; [| exact I].
    destruct (chain_hd m (up hg)) as [rest Er]. rewrite Er in Ej. unfold on_groups in Ej. cbn [flat_map] in Ej.
    fold (on_groups m rest f) in Ej.
    assert (Lu : layer_of m (up hg) = layer hu) by (unfold layer_of; rewrite Hu; reflexivity).
    rewrite Lu, Eo in Ej. simpl in Ej.
    destruct (join_all improve f (on_groups m rest f)) as [[w' |] |]; try discriminate.
    + specialize (La f w' o' v). destruct (improve f w' o') as [w |] eqn:Ew; [| discriminate].
      injection Ej as <-. destruct (improve f w v) as [z |]; [| contradiction].
      destruct (improve f o' v); [discriminate | discriminate].
    + injection Ej as <-. destruct (improve f o' v); [discriminate | contradiction].
Qed.

Lemma find_nodup_in (xs : list (nat * nat)) f v : NoDup (map fst xs) -> find xs f = Some v <-> In (f, v) xs.
Proof.
  induction xs as [| [a b] xs IH]; intro N; simpl; [split; [discriminate | contradiction] |].
  inversion N as [| ? ? Na N1]; subst. destruct (Nat.eqb f a) eqn:E.
  - apply Nat.eqb_eq in E. subst. split; [intro H; injection H as ->; left; reflexivity |].
    intros [H | H]; [injection H as ->; reflexivity | exfalso; apply Na; apply (in_map fst) in H; assumption].
  - rewrite IH by assumption. split; [intro H; right; assumption | intros [H | H]; [| assumption]].
    injection H as -> ->. rewrite Nat.eqb_refl in E. discriminate.
Qed.

Lemma find_view l f : find (rev (view_layer l)) f = find l f.
Proof.
  destruct (view_layer_spec improve final cells_of rule declare l) as [N M]. unfold keys in N.
  assert (N' : NoDup (map fst (rev (view_layer l)))) by (rewrite map_rev; apply NoDup_rev; assumption).
  destruct (find l f) as [v |] eqn:E.
  - apply find_nodup_in; [assumption |]. rewrite <- in_rev. apply M. assumption.
  - destruct (find (rev (view_layer l)) f) as [w |] eqn:E2; [| reflexivity].
    apply find_nodup_in in E2; [| assumption]. rewrite <- in_rev in E2. apply M in E2. congruence.
Qed.

Lemma map_id_in {A} (f : A -> A) l : (forall x, In x l -> f x = x) -> map f l = l.
Proof. intro H. induction l as [| x l IH]; simpl; [reflexivity |]. rewrite H, IH; [reflexivity | intros; apply H; right; assumption | left; reflexivity]. Qed.

Lemma find_map_gid (F : group -> group) l x :
  (forall h, gid (F h) = gid h) ->
  List.find (fun h => same_path (gid h) x) (map F l) = option_map F (List.find (fun h => same_path (gid h) x) l).
Proof.
  intro H. induction l as [| y l IH]; simpl; [reflexivity |]. rewrite H. destruct (same_path (gid y) x); [reflexivity | assumption].
Qed.

Lemma task_eta t : Task (prog_of t) (stack t) (scope_of t) (forces_of t) (open_of t) (group_of t) (place_of t) (stage_of t) = t.
Proof. destruct t; reflexivity. Qed.

Lemma group_eta h : Group (gid h) (up h) (kind h) (layer h) (made h) (main h) (ends h) = h.
Proof. destruct h; reflexivity. Qed.

Lemma busy_false m g : busy m g = false ->
  (forall t, In t (tasks m) -> within m (group_of t) g = false) /\ (forall x, In x (groups m) -> strictly m (gid x) g = false).
Proof.
  unfold busy. rewrite orb_false_iff. intros [H1 H2]. split; intros y Hy.
  - destruct (within m (group_of y) g) eqn:E; [| reflexivity]. rewrite <- H1. symmetry. apply existsb_exists. exists y. auto.
  - destruct (strictly m (gid y) g) eqn:E; [| reflexivity]. rewrite <- H2. symmetry. apply existsb_exists. exists y. auto.
Qed.

(* A group with nothing inside it whose up is [g] is [g] itself. *)
Lemma up_not_empty m g x :
  tree m -> names_once m -> busy m g = false -> In x (groups m) -> up x = g -> gid x = g.
Proof.
  intros T N B Hin Hu. destruct (list_eq_dec Nat.eq_dec (gid x) g) as [E | Ne]; [assumption |].
  exfalso. destruct (busy_false m g B) as [_ B2]. specialize (B2 x Hin).
  assert (Fx : find_group m (gid x) = Some x) by (apply find_group_in; assumption).
  assert (Nx : gid x <> []).
  { intro E0. pose proof T as (_ & Hr & _). unfold up_of in Hr. rewrite <- E0, Fx in Hr. congruence. }
  assert (S : strictly m (gid x) g = true).
  { apply strictly_iff. split; [| assumption]. apply within_up; [assumption | congruence | assumption |].
    right. unfold up_of. rewrite Fx, Hu. apply within_refl. }
  congruence.
Qed.

Lemma find_group_same_groups m m' x : groups m' = groups m -> find_group m' x = find_group m x.
Proof. intro E. unfold find_group. rewrite E. reflexivity. Qed.

Lemma find_group_resume m g r a x : find_group (resume m g r a) x = find_group m x.
Proof. apply find_group_same_groups. apply resume_parts. Qed.

Lemma into_other (x g u : list nat) : x <> g -> (if same_path x g then u else x) = x.
Proof. intro Ne. destruct (same_path x g) eqn:E; [apply same_path_true in E; contradiction | reflexivity]. Qed.

Definition keep_at (hg : group) := match kind hg with Frame | Try _ => Some (ends hg) | _ => None end.

(* A group with nothing inside kept: its layer joins the group around,
   its cells go there, and its waiter goes on. *)
Lemma keep_parts m g v hg hu :
  keepable m -> plain m -> find_group m g = Some hg -> g <> [] -> find_group m (up hg) = Some hu -> busy m g = false ->
  tasks (keep m g v) = resumed (awaiting m) g (Ok v) (keep_at hg) ++ tasks m /\
  awaiting (keep m g v) = filter (fun e => negb (same_path (fst (fst e)) g)) (awaiting m) /\
  verdicts (keep m g v) = verdicts m /\ items (keep m g v) = [] /\ aside (keep m g v) = [] /\
  exists L, (forall f, find L f = merged f (find (layer hu) f) (find (layer hg) f)) /\
  (forall x, find_group (keep m g v) x =
             if same_path x g then None
             else if same_path x (up hg) then Some (Group (gid hu) (up hu) (kind hu) L (made hg ++ made hu) (main hu) (ends hu))
             else find_group m x).
Proof.
  intros W P Hg Ng Hu B.
  pose proof W as (T & Nm & Wp & Wl & _).
  pose proof P as (Pi & Px & _).
  destruct (busy_false m g B) as [B1 B2].
  assert (Eu : up_of m g = up hg) by (unfold up_of; rewrite Hg; reflexivity).
  assert (Lg : layer_of m g = layer hg) by (unfold layer_of; rewrite Hg; reflexivity).
  pose proof Hu as Hu'. apply find_group_some in Hu' as [Huin Hgu].
  pose proof Hg as Hg'. apply find_group_some in Hg' as [Hgin Hgg].
  destruct (view_layer_spec improve final cells_of rule declare (layer hg)) as [Nv Mv]. unfold keys in Nv.
  assert (Nx : NoDup (map fst (rev (view_layer (layer hg))))) by (rewrite map_rev; apply NoDup_rev; assumption).
  destruct (joins_spec m (up hg) hu (rev (view_layer (layer hg))) Hu Nx) as (m1 & L & J & At & Aw & Ai & Ax & Av & Al & Fg & Fl).
  { intros f w Hin. rewrite <- in_rev in Hin. apply Mv in Hin.
    apply (keep_joins_well m g hg hu f w W P Hg Ng Hu Hin). }
  assert (Mg : made_of m g = made hg) by (unfold made_of; rewrite Hg; reflexivity).
  assert (F1u : find_group m1 (up hg) = Some (with_layer hu L)) by (rewrite Fg, same_path_refl; reflexivity).
  set (hn := Group (gid hu) (up hu) (kind hu) L (made hg ++ made hu) (main hu) (ends hu)).
  set (m2 := set_group m1 hn).
  assert (In1 : In (with_layer hu L) (groups m1)) by (apply find_group_some in F1u; apply F1u).
  assert (F2 : forall x, find_group m2 x = if same_path x (up hg) then Some hn else find_group m x).
  { intro x. subst m2. rewrite (find_group_set m1 (with_layer hu L) hn x eq_refl In1). simpl. rewrite Hgu.
    rewrite Fg. destruct (same_path (up hg) x) eqn:E1, (same_path x (up hg)) eqn:E2; try reflexivity;
      apply same_path_true in E1 || apply same_path_true in E2; subst; rewrite same_path_refl in *; discriminate. }
  (* nothing has [g] as its group or its up *)
  assert (Tg : forall t, In t (tasks m) -> group_of t <> g).
  { intros t Ht E. specialize (B1 t Ht). rewrite E, within_refl in B1. discriminate. }
  assert (Nup : forall x h, find_group m x = Some h -> up h <> g).
  { intros x h Ex E. pose proof Ex as Ex'. apply find_group_some in Ex' as [Hin Hid].
    pose proof (up_not_empty m g h T Nm B Hin E) as Gh. subst x.
    rewrite Gh, Hg in Ex. injection Ex as <-. pose proof T as (_ & _ & Ht & _). destruct (Ht hg Hgin) as [_ Ne]; [congruence |].
    apply Ne. congruence. }
  assert (Wg : forall e, In e (awaiting m) -> group_of (snd e) <> g).
  { intros [[a k] t] He E. simpl in E. destruct (find_group_found m a (Wl _ He)) as [ha Ea].
    pose proof (Wp a k t ha He Ea) as Ew. rewrite E in Ew. apply (Nup a ha Ea). symmetry. assumption. }
  set (m3 := rehomed m2 g (up hg)).
  assert (R3t : tasks m3 = tasks m).
  { subst m3 m2. unfold rehomed. simpl. rewrite At. apply map_id_in. intros t Ht. rewrite into_other by (apply Tg; assumption). apply task_eta. }
  assert (R3w : awaiting m3 = awaiting m).
  { subst m3 m2. unfold rehomed. simpl. rewrite Aw. apply map_id_in. intros [[a k] t] He.
    rewrite into_other by (apply (Wg _ He)). unfold moved. rewrite task_eta. reflexivity. }
  assert (R3i : items m3 = []) by (subst m3 m2; unfold rehomed; simpl; rewrite Ai, Pi; reflexivity).
  assert (R3x : aside m3 = []) by (subst m3 m2; unfold rehomed; simpl; rewrite Ax; assumption).
  assert (R3v : verdicts m3 = verdicts m) by (subst m3 m2; unfold rehomed; simpl; assumption).
  assert (R3g : forall x, x <> g -> find_group m3 x = if same_path x (up hg) then Some hn else find_group m x).
  { intros x Nxg. unfold find_group at 1. subst m3. unfold rehomed. cbn [groups].
    rewrite find_map_gid by reflexivity. fold (find_group m2 x). rewrite F2.
    destruct (same_path x (up hg)) eqn:Exu.
    + simpl. f_equal. subst hn. rewrite into_other; [reflexivity |]. intro E. apply (Nup (up hg) hu Hu E).
    + destruct (find_group m x) as [h |] eqn:Ex; [| reflexivity]. simpl. f_equal.
      rewrite into_other by (apply (Nup x h Ex)). apply group_eta. }
  unfold Machine.keep. rewrite Eu, Lg.
  change (join_into improve m (up hg) (layer hg)) with (joins improve m (up hg) (rev (view_layer (layer hg)))).
  rewrite J. cbv zeta. rewrite F1u, Mg. cbn beta iota.
  change (set_group m1 _) with m2. fold m3.
  assert (Ek : kind_of m g = kind hg) by (unfold kind_of; rewrite Hg; reflexivity).
  assert (Ee : ends_of m g = ends hg) by (unfold ends_of; rewrite Hg; reflexivity).
  rewrite Ek, Ee.
  match goal with |- context [resume ?M g (Ok v) ?A] => destruct (resume_parts M g (Ok v) A) as (Rt & Rw & Rg & Ri & Rx & Rv) end.
  rewrite Rt, Rw, Ri, Rx, Rv. cbn [tasks awaiting items aside verdicts]. rewrite R3t, R3w, R3i, R3x, R3v.
  split; [unfold keep_at; destruct (kind hg); reflexivity |].
  split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
  exists L. split.
  - intro f. rewrite Fl, find_view. unfold merged. destruct (find (layer hg) f); reflexivity.
  - intro x. rewrite find_group_resume. unfold find_group at 1. cbn [groups].
    rewrite (find_group_filter _ (fun y => same_path y g)).
    destruct (same_path x g) eqn:Exg; [reflexivity |].
    fold (find_group m3 x). apply R3g. intro E. subst. rewrite same_path_refl in Exg. discriminate.
Qed.


(* ------------------------------------------------------------ apart *)

Lemma chain_found m x : tree m -> find_group m x <> None -> forall y, In y (chain m x) -> find_group m y <> None.
Proof.
  intro T. unfold chain. generalize (length (groups m)). intro n. revert x.
  induction n as [| n IH]; intros x F y Hy; simpl in Hy.
  - destruct Hy as [<- | []]. assumption.
  - destruct (same_path (up_of m x) x) eqn:E.
    + destruct Hy as [<- | []]. assumption.
    + destruct Hy as [<- | Hy]; [assumption |]. apply (IH (up_of m x)); [| assumption].
      destruct (find_group_found m x F) as [h Eh]. pose proof Eh as Eh'. apply find_group_some in Eh' as [Hin Hid].
      destruct (list_eq_dec Nat.eq_dec x []) as [-> | Nx].
      * pose proof T as (_ & Hr & _). rewrite Hr in E. discriminate.
      * unfold up_of. rewrite Eh. pose proof T as (_ & _ & Hu & _). apply (Hu h Hin). congruence.
Qed.

Lemma apart_overlap m a b x :
  tree m -> find_group m x <> None -> within m a b = false -> within m b a = false ->
  within m x a = true -> within m x b = true -> False.
Proof. intros T F Ab Ba Ha Hb. destruct (within_comparable m x a b T F Ha Hb); congruence. Qed.

(* Every group on the chain of one inside [k] is inside [k] or around it. *)
Lemma chain_parts m x k y :
  tree m -> find_group m x <> None -> within m x k = true -> In y (chain m x) -> within m y k = true \/ In y (chain m k).
Proof.
  intros T F Hk Hy. apply within_chain in Hy as Hy'.
  destruct (within_comparable m x y k T F Hy' Hk) as [H | H]; [left; assumption | right; apply within_chain; assumption].
Qed.

Lemma existsb_eqb_in c l : existsb (Nat.eqb c) l = true <-> In c l.
Proof.
  rewrite existsb_exists. split; [intros [x [Hx E]]; apply Nat.eqb_eq in E; subst; assumption | intro H; exists c; split; [assumption | apply Nat.eqb_refl]].
Qed.

Lemma least_in {A} (lt : A -> A -> bool) l c : least lt l = Some c -> In c l.
Proof.
  unfold least. assert (G : forall acc, fold_left (fun acc x => match acc with Some y => if lt x y then Some x else acc | None => Some x end) l acc = Some c ->
                              acc = Some c \/ In c l).
  { induction l as [| x l IH]; intros acc H; simpl in H; [left; assumption |].
    destruct (IH _ H) as [E | E]; [| right; right; assumption].
    destruct acc as [y |]; [destruct (lt x y) |]; injection E as <-; [right; left; reflexivity | left; reflexivity | right; left; reflexivity]. }
  intro H. destruct (G None H) as [E | E]; [discriminate | assumption].
Qed.

Lemma stuck_inside_within m g c : plain m -> In c (stuck_inside m g) -> within m c g = true.
Proof.
  intros P H. unfold stuck_inside in H. rewrite through_plain in H by assumption.
  destruct (filter _ _) as [| x l] eqn:E.
  - destruct H as [<- | []]. apply within_refl.
  - rewrite <- E in H. apply filter_In in H as [H _]. apply in_map_iff in H as [h [<- H]].
    apply filter_In in H as [_ H]. apply strictly_iff in H. apply H.
Qed.

Lemma stuck_least_within m g : plain m -> within m (stuck_least m g) g = true.
Proof.
  intro P. unfold stuck_least. destruct (least _ (stuck_inside m g)) as [c |] eqn:E; [| apply within_refl].
  apply stuck_inside_within; [assumption |]. eapply least_in. eassumption.
Qed.

(* ------------------------------------------------------------ a frame kept *)

(* What a task inside [k] may wait on, where [k] is stable. *)
Definition relevant m k f := made_inside m k f || has_left m f || untold f.

(* An edit of [m] into [m1] that leaves what is inside [k] as it was, and
   what [k] reads of the groups around it at the facts it may wait on. *)
Definition frame_kept m m1 k :=
  (forall x, within m x k = true -> find_group m1 x = find_group m x) /\
  (forall x, find_group m1 x <> None -> within m1 x k = true -> find_group m x <> None /\ within m x k = true) /\
  (forall x, find_group m x <> None -> within m x k = true -> chain m1 x = chain m x) /\
  Permutation (filter (fun t => within m1 (group_of t) k) (tasks m1)) (filter (fun t => within m (group_of t) k) (tasks m)) /\
  (forall x f, In x (chain m k) -> relevant m k f = true -> find (layer_of m1 x) f = find (layer_of m x) f) /\
  (forall x f c, In x (chain m k) -> fact_of_code f = Made c -> made_inside m k f = true ->
                 (In c (made_of m1 x) <-> In c (made_of m x))) /\
  (forall b, gone m b = true -> gone m1 b = true) /\
  (forall f b n, fact_of_code f = Owned b n -> made_inside m k f = true -> gone m1 b = gone m b).

Lemma fact_of_code_fact f : fact_of_code (fact_code f) = f.
Proof.
  unfold fact_of_code. destruct f as [b n|n]; cbn [fact_code].
  - rewrite Nat.odd_even, Nat.div2_double, Cantor.cancel_of_to. reflexivity.
  - rewrite Nat.odd_succ, Nat.even_mul, Nat.div2_succ_double. reflexivity.
Qed.

Ltac finish_none :=
  repeat match goal with
         | |- context [match ?x with Some _ => _ | None => _ end] => destruct x
         | |- context [if ?b then _ else _] => destruct b
         end; first [reflexivity | discriminate].

Lemma existsb_map_eq {A B} (p : B -> bool) (f : A -> B) l : existsb p (map f l) = existsb (fun x => p (f x)) l.
Proof. induction l as [| x l IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

(* The groups a plain stuck group may refuse: those inside it with
   nothing inside them, or itself. *)
Definition stuck_ids m g := map gid (filter (fun h => strictly m (gid h) g) (groups m)).

Lemma stuck_inside_plain m g :
  plain m ->
  stuck_inside m g = match filter (fun y => negb (existsb (fun x => strictly m x y) (stuck_ids m g))) (stuck_ids m g) with
                     | [] => [g] | l => l end.
Proof.
  intro P. unfold stuck_inside, stuck_ids. rewrite through_plain by assumption.
  set (inner := filter (fun h => strictly m (gid h) g) (groups m)).
  rewrite (filter_ext (fun h => (through m h || negb (existsb (fun x => strictly m (gid x) h) inner)) &&
                                negb (existsb (fun x => through m (gid x) && strictly m h (gid x)) inner))
                      (fun y => negb (existsb (fun x => strictly m x y) (map gid inner)))); [reflexivity |].
  intro y. rewrite through_plain by assumption. simpl. rewrite existsb_map_eq.
  rewrite (existsb_ext_in (fun x => through m (gid x) && strictly m y (gid x)) (fun _ => false))
    by (intros x _; rewrite through_plain by assumption; reflexivity).
  assert (Ef : forall l : list group, existsb (fun _ => false) l = false) by (induction l; auto).
  rewrite Ef, andb_true_r. reflexivity.
Qed.

Lemma existsb_filter_self {A} (p : A -> bool) l : existsb p l = existsb (fun _ => true) (filter p l).
Proof. induction l as [| x l IH]; simpl; [reflexivity |]. destruct (p x); simpl; [reflexivity | assumption]. Qed.

Lemma forallb_false_exists_intro {A} (p : A -> bool) l x : In x l -> p x = false -> forallb p l = false.
Proof.
  intros Hin Hp. destruct (forallb p l) eqn:E; [| reflexivity]. rewrite forallb_forall in E. rewrite (E x Hin) in Hp. discriminate.
Qed.

Lemma in_without_in {A} (l : list A) j x : In x (without j l) -> In x l.
Proof.
  unfold without. intro H. apply in_app_iff in H as [H | H].
  - rewrite <- (firstn_skipn j l). apply in_or_app. left. assumption.
  - rewrite <- (firstn_skipn (S j) l). apply in_or_app. right. assumption.
Qed.

(* What a plain group's step does: end a group inside it, or be kept. *)
Inductive plan := Ends (c : list nat) (w : option met) (r : result) | Keeps (v : nat).

Definition apply_plan m g (sa : list (nat * met)) p :=
  match p with Ends c w r => ended (with_said m sa) c w r | Keeps v => keep m g v end.

Definition plan_of m g h :=
  match main h with
  | Some (Refused d) => Ends g (Some (Gave d)) (Refused d)
  | Some (Ok v) => if busy m g then Ends (stuck_least m g) None (Refused taken_back) else Keeps v
  | None => Ends (stuck_least m g) None (Refused taken_back)
  end.

Definition said_of m g h :=
  match main h with Some (Refused _) => said m | _ => waited m (stuck_least m g) ++ said m end.

Lemma with_said_same m : with_said m (said m) = m.
Proof. destruct m; reflexivity. Qed.

Lemma plain_step_plan m g h : plain_step m g h = apply_plan m g (said_of m g h) (plan_of m g h).
Proof.
  unfold plain_step, apply_plan, plan_of, said_of, refused_step, drop.
  destruct (main h) as [[v | d] |]; [destruct (busy m g); reflexivity | rewrite with_said_same; reflexivity | reflexivity].
Qed.

Section Frame.
Variables (m m1 : machine) (k : list nat).
Hypotheses (W : wf improve m) (W1 : wf improve m1) (P : plain m) (P1 : plain m1)
           (Fk : find_group m k <> None) (K : frame_kept m m1 k).

Let T : tree m := proj1 W.
Let T1 : tree m1 := proj1 W1.
Let Nm : names_once m := proj1 (proj2 W).
Let Nm1 : names_once m1 := proj1 (proj2 W1).

Lemma in_groups_task (w : wf improve m) t : In t (tasks m) -> find_group m (group_of t) <> None.
Proof. intro H. destruct w as (_ & _ & _ & _ & _ & _ & _ & _ & _ & [G _] & _). apply G. assumption. Qed.

Lemma frame_within x a : find_group m x <> None -> within m x k = true -> within m1 x a = within m x a.
Proof. intros F H. unfold within. destruct K as (_ & _ & C & _). rewrite (C x F H). reflexivity. Qed.

Lemma frame_find_inside x : within m x k = true -> find_group m1 x = find_group m x.
Proof. apply K. Qed.

Lemma frame_layer x y f : find_group m x <> None -> within m x k = true -> In y (chain m x) -> relevant m k f = true ->
  find (layer_of m1 y) f = find (layer_of m y) f.
Proof.
  intros F H Hy R. destruct (chain_parts m x k y T F H Hy) as [Hk | Hk].
  - unfold layer_of. rewrite (frame_find_inside y Hk). reflexivity.
  - apply K; assumption.
Qed.

Lemma frame_held x f : find_group m x <> None -> within m x k = true -> relevant m k f = true -> held m1 x f = held m x f.
Proof.
  intros F H R. rewrite (held_plain improve final cells_of rule declare m1 x f P1), (held_plain improve final cells_of rule declare m x f P). destruct K as (_ & _ & C & _). rewrite (C x F H).
  apply held_in_layers. intros y Hy. apply (frame_layer x); assumption.
Qed.

Lemma frame_gone f b n : fact_of_code f = Owned b n -> relevant m k f = true -> gone m1 b = gone m b.
Proof.
  intros E R. unfold relevant, has_left, untold in R. rewrite E in R. rewrite orb_false_r in R.
  apply orb_true_iff in R as [R | R].
  - destruct K as (_ & _ & _ & _ & _ & _ & _ & G). apply (G f b n E R).
  - destruct K as (_ & _ & _ & _ & _ & _ & G & _). rewrite R. apply G. assumption.
Qed.

Lemma frame_seen u f : find_group m (group_of u) <> None -> within m (group_of u) k = true -> relevant m k f = true ->
  seen improve m1 u f = seen improve m u f.
Proof.
  intros F H R. unfold seen. destruct (fact_of_code f) as [b n | c] eqn:E.
  - rewrite (frame_gone f b n E R). destruct (_ || gone m b); [apply frame_held |]; auto.
  - apply frame_held; assumption.
Qed.

Lemma frame_kind x : within m x k = true -> kind_of m1 x = kind_of m x.
Proof. intro H. unfold kind_of. rewrite (frame_find_inside x H). reflexivity. Qed.

Lemma frame_made_of x : within m x k = true -> made_of m1 x = made_of m x.
Proof. intro H. unfold made_of. rewrite (frame_find_inside x H). reflexivity. Qed.

Lemma frame_made_here x f : within m x k = true -> made_here m1 x f = made_here m x f.
Proof.
  intro H. unfold made_here. rewrite (frame_of_plain m1 x P1), (frame_of_plain m x P), (to_frame_plain m1 x P1), (to_frame_plain m x P).
  rewrite (frame_kind x H). simpl. rewrite (frame_made_of x H). reflexivity.
Qed.

Lemma frame_is_block x : within m x k = true -> is_block m1 (frame_of m1 x) = is_block m (frame_of m x).
Proof. intro H. rewrite (frame_of_plain m1 x P1), (frame_of_plain m x P). unfold is_block. rewrite (frame_kind x H). reflexivity. Qed.

Lemma frame_made_around x f c : find_group m x <> None -> within m x k = true -> fact_of_code f = Made c -> made_inside m k f = true ->
  made_around m1 x f = made_around m x f.
Proof.
  intros F H E M. unfold made_around. rewrite E. destruct K as (_ & _ & C & _). rewrite (C x F H).
  apply existsb_ext_in. intros y Hy.
  destruct (chain_parts m x k y T F H Hy) as [Hk | Hk].
  - rewrite (frame_made_of y Hk). reflexivity.
  - destruct K as (_ & _ & _ & _ & _ & Mo & _). specialize (Mo y f c Hk E M).
    destruct (existsb (Nat.eqb c) (made_of m y)) eqn:E1.
    + apply existsb_eqb_in in E1. apply existsb_eqb_in. apply Mo. assumption.
    + destruct (existsb (Nat.eqb c) (made_of m1 y)) eqn:E2; [| reflexivity].
      apply existsb_eqb_in in E2. apply Mo in E2. apply existsb_eqb_in in E2. congruence.
Qed.

(* The tasks inside [k] are the same, so a task's question whether
   another of its group runs reads the same. *)
Lemma filter_without {A} (Q : A -> bool) l j u :
  nth_error l j = Some u -> Q u = true -> Permutation (filter Q l) (u :: filter Q (without j l)).
Proof.
  intros Hj Hq. pose proof (without_perm l j u Hj) as Pm. apply (Permutation_filter Q) in Pm. simpl in Pm. rewrite Hq in Pm. exact Pm.
Qed.

Lemma frame_others u i j gu :
  nth_error (tasks m) j = Some u -> nth_error (tasks m1) i = Some u -> within m (group_of u) k = true ->
  find_group m gu <> None -> within m gu k = true ->
  existsb (fun t => within m (group_of t) gu) (without j (tasks m)) = true ->
  existsb (fun t => within m1 (group_of t) gu) (without i (tasks m1)) = true.
Proof.
  intros Hj Hi Hu Fg Hg E.
  destruct K as (_ & _ & _ & Pt & _).
  assert (Fu : find_group m (group_of u) <> None) by (apply (in_groups_task W); eapply nth_error_In; eassumption).
  assert (Hu1 : within m1 (group_of u) k = true) by (rewrite frame_within; assumption).
  pose proof (filter_without (fun t => within m (group_of t) k) _ _ _ Hj Hu) as A.
  pose proof (filter_without (fun t => within m1 (group_of t) k) _ _ _ Hi Hu1) as A1.
  assert (Pr : Permutation (filter (fun t => within m1 (group_of t) k) (without i (tasks m1)))
                           (filter (fun t => within m (group_of t) k) (without j (tasks m)))).
  { apply (Permutation_cons_inv (a := u)). eapply Permutation_trans; [apply Permutation_sym, A1 |].
    eapply Permutation_trans; [exact Pt | exact A]. }
  apply existsb_exists in E as [t [Ht Et]].
  assert (Ft : find_group m (group_of t) <> None) by (apply (in_groups_task W); eapply in_without_in; eassumption).
  assert (Tk : within m (group_of t) k = true) by (apply (within_trans m _ gu k T Ft Et Hg)).
  assert (In1 : In t (filter (fun t => within m1 (group_of t) k) (without i (tasks m1)))).
  { apply (Permutation_in _ (Permutation_sym Pr)). apply filter_In. split; assumption. }
  apply filter_In in In1 as [In1 _]. apply existsb_exists. exists t. split; [assumption |].
  rewrite frame_within; assumption.
Qed.

(* A task inside [k] blocked on what it may wait on stays blocked. *)
Lemma frame_blocked u i j :
  nth_error (tasks m) j = Some u -> nth_error (tasks m1) i = Some u -> within m (group_of u) k = true ->
  (answering u = true \/ relevant m k (waits_on u) = true) ->
  step_task m j u = None -> step_task m1 i u = None.
Proof.
  intros Hj Hi Hk Hw H.
  assert (Fu : find_group m (group_of u) <> None) by (apply (in_groups_task W); eapply nth_error_In; eassumption).
  assert (St : stage_of u = 0) by (destruct P as (_ & _ & _ & Ps & _); apply Ps; eapply nth_error_In; eassumption).
  unfold Machine.step_task in H |- *. cbv zeta in H |- *.
  unfold answering, waits_on in Hw.
  destruct (prog_of u) as [r | q kk | f v kk | q us a kk | pt body kk | body kk] eqn:Ep.
  - destruct (stack u) as [| [] [|]] eqn:Es; try discriminate.
    pose proof P as (Pi & _). pose proof P1 as (Pi1 & _). rewrite Pi in H. rewrite Pi1.
    cbn [existsb] in H |- *. rewrite orb_false_r in H |- *.
    destruct (existsb _ (indexed (tasks m)) || existsb _ (groups m)) eqn:E; [| discriminate].
    rewrite (existsb_other_index (fun t => within m (group_of t) (group_of u)) (tasks m) j) in E.
    rewrite (existsb_other_index (fun t => within m1 (group_of t) (group_of u)) (tasks m1) i).
    apply orb_true_iff in E as [E | E].
    + rewrite (frame_others u i j (group_of u) Hj Hi Hk Fu Hk E). reflexivity.
    + apply existsb_exists in E as [h [Hh Eh]].
      assert (Fh : find_group m (gid h) = Some h) by (apply find_group_in; assumption).
      assert (Wh : within m (gid h) k = true) by (apply strictly_iff in Eh; apply (within_trans m _ (group_of u)); [exact T | congruence | apply Eh | assumption]).
      assert (Fh1 : find_group m1 (gid h) = Some h) by (rewrite frame_find_inside; assumption).
      apply find_group_some in Fh1 as [Hh1 _].
      assert (B1 : existsb (fun h => strictly m1 (gid h) (group_of u)) (groups m1) = true).
      { apply existsb_exists. exists h. split; [assumption |].
        unfold strictly. rewrite frame_within; [exact Eh | congruence | assumption]. }
      rewrite B1, orb_true_r. reflexivity.
  - destruct Hw as [Hw | Hw]; [discriminate |].
    destruct q; try discriminate; simpl in Hw; rewrite (frame_seen u); try assumption;
      (destruct (seen improve m u (fact_code f)) as [w |]; [| reflexivity];
       match goal with |- (if ?b then _ else _) = None => destruct b; [discriminate | reflexivity] end).
  - destruct Hw as [Hw | Hw]; [discriminate |]. simpl in Hw.
    destruct (holds_no_hole cells_of f v); simpl in H |- *; [| discriminate].
    rewrite (frame_made_here (group_of u) (fact_code f) Hk).
    destruct (made_here m (group_of u) (fact_code f)); [destruct (told_in improve m (group_of u) (fact_code f) v); discriminate |].
    rewrite (frame_is_block (group_of u) Hk).
    destruct f as [b n | c].
    + destruct (negb (Nat.eqb b (block_of u)) || is_block m (frame_of m (group_of u))); [discriminate |].
      unfold made_around in H |- *. rewrite fact_of_code_fact in H |- *. simpl in H |- *.
      rewrite frame_held; try assumption. finish_none.
    + cbn beta iota in H |- *. destruct (is_hole c) eqn:Hc; [| discriminate]. cbn [negb orb] in H |- *.
      assert (M : made_inside m k (fact_code (Made c)) = true).
      { unfold relevant, has_left, untold in Hw. rewrite fact_of_code_fact, Hc in Hw. simpl in Hw. rewrite !orb_false_r in Hw. assumption. }
      rewrite (frame_made_around (group_of u) (fact_code (Made c)) c Fu Hk (fact_of_code_fact _) M).
      rewrite frame_held; try assumption. finish_none.
  - destruct (Nat.eqb _ 0); discriminate.
  - destruct (entered_put u pt) as [[] |]; discriminate.
  - rewrite St in H. discriminate.
Qed.

Lemma frame_in_groups h : In h (groups m) -> within m (gid h) k = true -> In h (groups m1).
Proof.
  intros Hin Hw. assert (F : find_group m (gid h) = Some h) by (apply find_group_in; assumption).
  rewrite <- (frame_find_inside _ Hw) in F. apply find_group_some in F. apply F.
Qed.

Lemma frame_in_groups1 h : In h (groups m1) -> within m1 (gid h) k = true -> In h (groups m) /\ within m (gid h) k = true.
Proof.
  intros Hin Hw. assert (F : find_group m1 (gid h) = Some h) by (apply find_group_in; assumption).
  destruct K as (_ & E2 & _). destruct (E2 (gid h) ltac:(congruence) Hw) as [_ Wm].
  rewrite (frame_find_inside _ Wm) in F. apply find_group_some in F. split; [apply F | assumption].
Qed.

Lemma frame_existsb_groups (Q1 Q0 : group -> bool) :
  (forall h, In h (groups m1) -> Q1 h = true -> within m1 (gid h) k = true) ->
  (forall h, In h (groups m) -> Q0 h = true -> within m (gid h) k = true) ->
  (forall h, In h (groups m) -> within m (gid h) k = true -> Q1 h = Q0 h) ->
  existsb Q1 (groups m1) = existsb Q0 (groups m).
Proof.
  intros H1 H0 E. destruct (existsb Q0 (groups m)) eqn:E0.
  - apply existsb_exists in E0 as [h [Hin Hp]]. apply existsb_exists. exists h.
    pose proof (H0 h Hin Hp) as Wh. split; [apply frame_in_groups; assumption | rewrite E; assumption].
  - destruct (existsb Q1 (groups m1)) eqn:E1; [| reflexivity].
    apply existsb_exists in E1 as [h [Hin Hp]]. destruct (frame_in_groups1 h Hin (H1 h Hin Hp)) as [Hin0 Wh].
    rewrite <- E0. symmetry. apply existsb_exists. exists h. split; [assumption | rewrite <- E; assumption].
Qed.

Lemma group_found (mm : machine) h : names_once mm -> In h (groups mm) -> find_group mm (gid h) <> None.
Proof. intros N H. rewrite (find_group_in mm h N H). discriminate. Qed.

Lemma frame_made_inside x f : find_group m x <> None -> within m x k = true -> made_inside m1 x f = made_inside m x f.
Proof.
  intros Fx Hx. assert (Hx1 : within m1 x k = true) by (rewrite frame_within; assumption).
  assert (Fx1 : find_group m1 x <> None) by (rewrite frame_find_inside; assumption).
  assert (In1 : forall h, In h (groups m1) -> within m1 (gid h) x = true -> within m1 (gid h) k = true)
    by (intros h Hin Hw; apply (within_trans m1 _ x k T1 (group_found m1 h Nm1 Hin) Hw Hx1)).
  assert (In0 : forall h, In h (groups m) -> within m (gid h) x = true -> within m (gid h) k = true)
    by (intros h Hin Hw; apply (within_trans m _ x k T (group_found m h Nm Hin) Hw Hx)).
  assert (Ew : forall h, In h (groups m) -> within m (gid h) k = true -> within m1 (gid h) x = within m (gid h) x)
    by (intros h Hin Hw; apply frame_within; [apply group_found |]; assumption).
  unfold made_inside. destruct (fact_of_code f) as [b n | c].
  - apply frame_existsb_groups.
    + intros h Hin Hp. destruct (kind h); try discriminate; apply andb_true_iff in Hp as [_ Hp]; apply In1; assumption.
    + intros h Hin Hp. destruct (kind h); try discriminate; apply andb_true_iff in Hp as [_ Hp]; apply In0; assumption.
    + intros h Hin Hw. rewrite (Ew h Hin Hw). reflexivity.
  - apply frame_existsb_groups.
    + intros h Hin Hp. apply andb_true_iff in Hp as [Hp _]. apply In1; assumption.
    + intros h Hin Hp. apply andb_true_iff in Hp as [Hp _]. apply In0; assumption.
    + intros h Hin Hw. rewrite (Ew h Hin Hw). reflexivity.
Qed.

Lemma forallb_false_exists {A} (p : A -> bool) l : forallb p l = false -> exists x, In x l /\ p x = false.
Proof.
  induction l as [| x l IH]; simpl; [discriminate |]. intro H. apply andb_false_iff in H as [H | H].
  - exists x. auto.
  - destruct (IH H) as [y [Hy E]]. exists y. auto.
Qed.

Lemma frame_task_in t : In t (tasks m) -> within m (group_of t) k = true -> In t (tasks m1).
Proof.
  intros Hin Hw. destruct K as (_ & _ & _ & Pt & _).
  assert (H : In t (filter (fun t => within m (group_of t) k) (tasks m))) by (apply filter_In; auto).
  apply (Permutation_in _ (Permutation_sym Pt)) in H. apply filter_In in H. apply H.
Qed.

Lemma frame_task_in1 t : In t (tasks m1) -> within m1 (group_of t) k = true -> In t (tasks m) /\ within m (group_of t) k = true.
Proof.
  intros Hin Hw. destruct K as (_ & _ & _ & Pt & _).
  assert (H : In t (filter (fun t => within m1 (group_of t) k) (tasks m1))) by (apply filter_In; auto).
  apply (Permutation_in _ Pt) in H. apply filter_In in H. apply H.
Qed.

Lemma waits_kept t j :
  nth_error (tasks m) j = Some t -> within m (group_of t) k = true ->
  stable_in m k k = true ->
  can_step m j t = false /\ (answering t = true \/ relevant m k (waits_on t) = true).
Proof.
  intros Hj Hw S. unfold Machine.stable_in in S. rewrite forallb_forall in S.
  specialize (S (j, t) (nth_in_indexed _ _ _ Hj)). simpl in S. rewrite Hw in S. simpl in S.
  apply andb_true_iff in S as [S1 S2]. apply negb_true_iff in S1. split; [assumption |].
  rewrite (opener_plain m t P (nth_error_In _ _ Hj)) in S2. simpl in S2.
  unfold relevant. apply orb_true_iff in S2 as [S2 | S2]; [apply orb_true_iff in S2 as [S2 | S2] |].
  - apply orb_true_iff in S2 as [S2 | S2]; [left; assumption | right].
    rewrite S2. rewrite !orb_true_r. reflexivity.
  - right. rewrite S2. reflexivity.
  - right. rewrite S2. rewrite orb_true_r. reflexivity.
Qed.

Lemma frame_stable : stable_in m k k = true -> stable_in m1 k k = true.
Proof.
  intro S. unfold Machine.stable_in. apply forallb_forall. intros [i t] Hin. simpl.
  destruct (within m1 (group_of t) k) eqn:Wt; [simpl | reflexivity].
  apply in_indexed in Hin. destruct (frame_task_in1 t (nth_error_In _ _ Hin) Wt) as [Ht Wt0].
  apply In_nth_error in Ht as [j Hj].
  destruct (waits_kept t j Hj Wt0 S) as [Cs Wc].
  assert (B : step_task m1 i t = None).
  { apply (frame_blocked t i j Hj Hin Wt0 Wc). unfold Machine.can_step in Cs. destruct (step_task m j t); [discriminate | reflexivity]. }
  unfold Machine.can_step. rewrite B. simpl.
  assert (Ft : find_group m (group_of t) <> None) by (apply (in_groups_task W); eapply nth_error_In; eassumption).
  destruct Wc as [Wc | Wc]; [rewrite Wc; rewrite !orb_true_r; reflexivity |].
  unfold relevant in Wc. rewrite (frame_made_inside k (waits_on t) Fk (within_refl m k)).
  apply orb_true_iff in Wc as [Wc | Wc]; [apply orb_true_iff in Wc as [Wc | Wc] |].
  - rewrite Wc. rewrite !orb_true_r. reflexivity.
  - unfold has_left in Wc |- *. destruct (fact_of_code (waits_on t)); [| discriminate].
    destruct K as (_ & _ & _ & _ & _ & _ & G & _). rewrite (G _ Wc). rewrite !orb_true_r. reflexivity.
  - rewrite Wc. rewrite !orb_true_r. reflexivity.
Qed.

(* A group inside [k] that is not stable stays so. *)
Lemma frame_unstable y : stable_in m k k = true -> find_group m y <> None -> within m y k = true ->
  stable_in m y y = false -> stable_in m1 y y = false.
Proof.
  intros S Fy Wy Sy. unfold Machine.stable_in in Sy. apply forallb_false_exists in Sy as [[j u] [Hin Hu]].
  simpl in Hu. apply orb_false_iff in Hu as [Hu1 Hu2]. apply negb_false_iff in Hu1.
  apply in_indexed in Hin.
  assert (Fu : find_group m (group_of u) <> None) by (apply (in_groups_task W); eapply nth_error_In; eassumption).
  assert (Wu : within m (group_of u) k = true) by (apply (within_trans m _ y k T Fu Hu1 Wy)).
  destruct (waits_kept u j Hin Wu S) as [Cs Wc].
  rewrite Cs in Hu2. simpl in Hu2. rewrite (opener_plain m u P (nth_error_In _ _ Hin)) in Hu2. simpl in Hu2.
  apply orb_false_iff in Hu2 as [Hu2 Hl]. apply orb_false_iff in Hu2 as [Hu2 Hm]. apply orb_false_iff in Hu2 as [Ha Hun].
  destruct Wc as [Wc | Wc]; [congruence |].
  assert (Mk : made_inside m k (waits_on u) = true).
  { unfold relevant in Wc. rewrite Hl, Hun in Wc. rewrite !orb_false_r in Wc. assumption. }
  pose proof (frame_task_in u (nth_error_In _ _ Hin) Wu) as Hu1'. apply In_nth_error in Hu1' as [i Hi].
  unfold Machine.stable_in. apply forallb_false_exists_intro with (i, u); [apply nth_in_indexed; assumption |].
  simpl. rewrite (frame_within (group_of u) y Fu Wu), Hu1. simpl.
  rewrite (opener_plain m1 u P1 (nth_error_In _ _ Hi)), Ha, Hun. simpl.
  rewrite (frame_made_inside y (waits_on u) Fy Wy), Hm. simpl.
  assert (Hl1 : has_left m1 (waits_on u) = false).
  { unfold has_left in Hl |- *. destruct (fact_of_code (waits_on u)) as [b n |] eqn:E; [| reflexivity].
    rewrite (frame_gone (waits_on u) b n E); [assumption |]. unfold relevant. rewrite Mk. reflexivity. }
  rewrite Hl1. rewrite andb_false_r. reflexivity.
Qed.

Lemma frame_busy : busy m1 k = busy m k.
Proof.
  unfold busy. f_equal.
  - rewrite !(existsb_filter_self (fun t => within _ (group_of t) k)). apply existsb_perm. apply K.
  - apply frame_existsb_groups.
    + intros h _ H. apply strictly_iff in H. apply H.
    + intros h _ H. apply strictly_iff in H. apply H.
    + intros h Hin Hw. unfold strictly. rewrite frame_within; [reflexivity | apply group_found; assumption | assumption].
Qed.

Lemma frame_stuck_ids : Permutation (stuck_ids m1 k) (stuck_ids m k).
Proof.
  unfold stuck_ids. apply NoDup_Permutation.
  - apply (NoDup_map_inv id). rewrite map_id. pose proof Nm1 as N. unfold names_once in N.
    clear -N. induction (groups m1) as [| h l IH]; simpl; [constructor |]. inversion N as [| ? ? Hh N1]; subst.
    destruct (strictly m1 (gid h) k); simpl; [constructor; [| apply IH; assumption] | apply IH; assumption].
    intro H. apply Hh. apply in_map_iff in H as [x [Ex H]]. apply filter_In in H as [H _]. rewrite <- Ex. apply in_map. assumption.
  - apply (NoDup_map_inv id). rewrite map_id. pose proof Nm as N. unfold names_once in N.
    clear -N. induction (groups m) as [| h l IH]; simpl; [constructor |]. inversion N as [| ? ? Hh N1]; subst.
    destruct (strictly m (gid h) k); simpl; [constructor; [| apply IH; assumption] | apply IH; assumption].
    intro H. apply Hh. apply in_map_iff in H as [x [Ex H]]. apply filter_In in H as [H _]. rewrite <- Ex. apply in_map. assumption.
  - intro x. rewrite !in_map_iff. split.
    + intros [h [<- H]]. apply filter_In in H as [Hin Hs]. apply strictly_iff in Hs as [Hw Ne].
      destruct (frame_in_groups1 h Hin Hw) as [Hin0 Hw0]. exists h. split; [reflexivity |].
      apply filter_In. split; [assumption |]. apply strictly_iff. split; assumption.
    + intros [h [<- H]]. apply filter_In in H as [Hin Hs]. apply strictly_iff in Hs as [Hw Ne].
      exists h. split; [reflexivity |]. apply filter_In. split; [apply frame_in_groups; assumption |].
      apply strictly_iff. split; [| assumption]. rewrite frame_within; [assumption | apply group_found | ]; assumption.
Qed.

Lemma in_stuck_ids mm g x : In x (stuck_ids mm g) -> exists h, In h (groups mm) /\ gid h = x /\ strictly mm x g = true.
Proof.
  unfold stuck_ids. intro H. apply in_map_iff in H as [h [<- H]]. apply filter_In in H as [Hin Hs]. exists h. auto.
Qed.

Lemma frame_stuck_inside : Permutation (stuck_inside m1 k) (stuck_inside m k).
Proof.
  rewrite (stuck_inside_plain m1 k P1), (stuck_inside_plain m k P).
  pose proof frame_stuck_ids as Ps.
  assert (Eq : forall y, In y (stuck_ids m1 k) ->
               negb (existsb (fun x => strictly m1 x y) (stuck_ids m1 k)) = negb (existsb (fun x => strictly m x y) (stuck_ids m k))).
  { intros y Hy. f_equal. rewrite (existsb_perm _ _ _ Ps). apply existsb_ext_in. intros x Hx.
    destruct (in_stuck_ids m k x Hx) as [h [Hin [<- Hs]]]. apply strictly_iff in Hs as [Hw _].
    unfold strictly. rewrite frame_within; [reflexivity | apply group_found | ]; assumption. }
  assert (Pf : Permutation (filter (fun y => negb (existsb (fun x => strictly m1 x y) (stuck_ids m1 k))) (stuck_ids m1 k))
                           (filter (fun y => negb (existsb (fun x => strictly m x y) (stuck_ids m k))) (stuck_ids m k))).
  { rewrite (filter_ext_in _ _ _ Eq). apply Permutation_filter. assumption. }
  destruct (filter _ (stuck_ids m1 k)) as [| a l], (filter _ (stuck_ids m k)) as [| b l'].
  - reflexivity.
  - apply Permutation_nil in Pf. discriminate.
  - apply Permutation_sym, Permutation_nil in Pf. discriminate.
  - assumption.
Qed.

Lemma frame_stuck_least : stuck_least m1 k = stuck_least m k.
Proof.
  unfold stuck_least, least.
  change (fun acc x => match acc with Some y => if earlier x y then Some x else acc | None => Some x end)
    with (least_step (list nat) (list nat) (fun x => x) earlier).
  rewrite (least_perm _ _ (fun x => x) earlier earlier_strict (list_eq_dec Nat.eq_dec) _ _ frame_stuck_inside); [reflexivity |].
  rewrite map_id. destruct (stuck_inside_alike m1 m1 k) as [_ N]; [| assumption].
  apply machines_alike_refl; [exact cells_of | exact rule | exact declare | exact Nm1].
Qed.

Lemma frame_step hk : find_group m k = Some hk -> settled m k = true ->
  group_step m1 k = Some (apply_plan m1 k (said_of m1 k hk) (plan_of m k hk)).
Proof.
  intros Hk S. rewrite (group_step_plain m1 k P1).
  assert (S1 : settled m1 k = true).
  { unfold Machine.settled, Machine.stable in S |- *. apply andb_true_iff in S as [S0 Sg].
    rewrite (frame_of_plain m k P) in S0. rewrite (frame_of_plain m1 k P1).
    apply andb_true_iff. split; [apply frame_stable; assumption |].
    apply forallb_forall. intros h Hin. destruct (strictly m1 (gid h) k) eqn:Es; [simpl | reflexivity].
    apply strictly_iff in Es as [Hw Ne]. destruct (frame_in_groups1 h Hin Hw) as [Hin0 Hw0].
    rewrite forallb_forall in Sg. specialize (Sg h Hin0).
    assert (Es0 : strictly m (gid h) k = true) by (apply strictly_iff; split; assumption).
    rewrite Es0, (deferring_plain m h P Hin0) in Sg. simpl in Sg. rewrite orb_false_r in Sg.
    apply negb_true_iff in Sg. unfold Machine.stable in Sg. rewrite (frame_of_plain m (gid h) P) in Sg.
    unfold Machine.stable. rewrite (frame_of_plain m1 (gid h) P1).
    rewrite (frame_unstable (gid h) S0 (group_found m h Nm Hin0) Hw0 Sg). reflexivity. }
  rewrite S1, (frame_find_inside k (within_refl m k)), Hk. rewrite plain_step_plan. f_equal.
  unfold plan_of. rewrite frame_busy, frame_stuck_least. reflexivity.
Qed.

End Frame.


(* ------------------------------------------------------------ edits apart *)

Lemma ended_said_parts m sa c why r :
  aside m = [] ->
  tasks (ended (with_said m sa) c why r) = resumed (awaiting m) c r None ++ filter (fun t => negb (within m (group_of t) c)) (tasks m) /\
  awaiting (ended (with_said m sa) c why r) =
    filter (fun e => negb (same_path (fst (fst e)) c))
           (filter (fun e => same_path (fst (fst e)) c || negb (within m (group_of (snd e)) c)) (awaiting m)) /\
  (forall x, find_group (ended (with_said m sa) c why r) x = if within m x c then None else find_group m x) /\
  verdicts (ended (with_said m sa) c why r) = verdict_of m c r ++ verdicts m /\
  items (ended (with_said m sa) c why r) = filter (fun e => negb (within m (fst (fst e)) c)) (items m) /\
  aside (ended (with_said m sa) c why r) = [] /\
  length (groups (ended (with_said m sa) c why r)) <= length (groups m).
Proof.
  intro Hx. destruct (ended_parts (with_said m sa) c why r Hx) as (A & B & C & D & E & F & G).
  assert (Ws : forall x a, within (with_said m sa) x a = within m x a).
  { intros x a. unfold within. rewrite (chain_ups m (with_said m sa) x); reflexivity. }
  rewrite A, B, D, E, G. split; [| split; [| split; [| split; [| split; [| split]]]]].
  - f_equal. apply filter_ext. intro t. rewrite Ws. reflexivity.
  - f_equal. apply filter_ext. intro e. rewrite Ws. reflexivity.
  - intro x. rewrite C, Ws. reflexivity.
  - reflexivity.
  - apply filter_ext. intro e. rewrite Ws. reflexivity.
  - exact F.
  - reflexivity.
Qed.

Lemma key_of_inj q q' : key_of q [] = key_of q' [] -> q = q'.
Proof. unfold key_of. intro E. apply (f_equal Cantor.of_nat) in E. rewrite !Cantor.cancel_of_to in E. injection E as E. assumption. Qed.

(* A block with a try or a group open has not left. *)
Lemma gone_inside m h b :
  wf improve m -> plain_shape m -> In h (groups m) ->
  (kind h = Try b \/ exists q, kind h = Block q /\ key_of q [] = b) -> gone m b = false.
Proof.
  intros W S Hin [Hk | [q [Hk Eb]]].
  - destruct S as (_ & S2 & _). apply (S2 h b Hin Hk).
  - destruct W as (_ & _ & _ & Nb & _). specialize (Nb h q Hin Hk). unfold gone.
    destruct (existsb _ (verdicts m)) eqn:E; [| reflexivity]. apply existsb_exists in E as [[q' r] [Hv Eq]]. simpl in Eq.
    apply Nat.eqb_eq in Eq. rewrite <- Eb in Eq. apply key_of_inj in Eq. subst q'. exfalso. apply Nb.
    apply (in_map fst) in Hv. assumption.
Qed.

Lemma made_inside_owned m k f b n :
  fact_of_code f = Owned b n -> made_inside m k f = true ->
  exists h, In h (groups m) /\ within m (gid h) k = true /\ (kind h = Try b \/ exists q, kind h = Block q /\ key_of q [] = b).
Proof.
  unfold made_inside. intros E M. rewrite E in M. apply existsb_exists in M as [h [Hin Hp]]. exists h. split; [assumption |].
  destruct (kind h) as [| q | b' | | | ]; try discriminate; apply andb_true_iff in Hp as [Eb Hw]; apply Nat.eqb_eq in Eb; subst; split; auto.
  right. exists q. auto.
Qed.

Lemma made_inside_made m k f c :
  fact_of_code f = Made c -> made_inside m k f = true ->
  exists h, In h (groups m) /\ within m (gid h) k = true /\ In c (made h).
Proof.
  unfold made_inside. intros E M. rewrite E in M. apply existsb_exists in M as [h [Hin Hp]]. exists h.
  apply andb_true_iff in Hp as [Hw Hc]. apply existsb_eqb_in in Hc. auto.
Qed.

(* The up of a group is not inside it. *)
Lemma up_not_within m x : tree m -> find_group m x <> None -> x <> [] -> within m (up_of m x) x = false.
Proof.
  intros T F N. destruct (within m (up_of m x) x) eqn:E; [| reflexivity]. exfalso.
  pose proof (chain_up m x T F N) as C.
  assert (Fu : find_group m (up_of m x) <> None) by (apply (chain_found m x T F); rewrite C; right; apply chain_head).
  apply within_chain in E. destruct (chain_suffix m (up_of m x) x T (tree_root m _ T Fu) E) as [p Ep].
  rewrite C in Ep. apply (f_equal (@length _)) in Ep. rewrite length_app in Ep. simpl in Ep. lia.
Qed.

Lemma unique_kind (l : list group) (sel : group -> list nat) a x y :
  NoDup (flat_map sel l) -> In x l -> In y l -> sel x = [a] -> sel y = [a] -> x = y.
Proof.
  induction l as [| z l IH]; intros N Hx Hy Sx Sy; [contradiction |]. simpl in N.
  destruct Hx as [<- | Hx], Hy as [<- | Hy]; try reflexivity.
  - rewrite Sx in N. inversion N as [| ? ? Hn _]. exfalso. apply Hn. apply in_flat_map. exists y. rewrite Sy. split; [assumption | left; reflexivity].
  - rewrite Sy in N. inversion N as [| ? ? Hn _]. exfalso. apply Hn. apply in_flat_map. exists x. rewrite Sx. split; [assumption | left; reflexivity].
  - apply IH; try assumption. apply NoDup_app_remove_l in N. assumption.
Qed.

Lemma filter_compose {A} (p q r : A -> bool) l : (forall x, In x l -> p x && q x = r x) -> filter p (filter q l) = filter r l.
Proof.
  induction l as [| x l IH]; intro E; simpl; [reflexivity |].
  specialize (E x (or_introl eq_refl)) as Ex. destruct (q x) eqn:Q; simpl.
  - destruct (p x) eqn:Pp; simpl in Ex; rewrite <- Ex; simpl; rewrite IH by (intros; apply E; right; assumption); reflexivity.
  - rewrite andb_false_r in Ex. rewrite <- Ex. apply IH. intros; apply E; right; assumption.
Qed.

Lemma find_filter_in {A} (p q : A -> bool) l :
  (forall x, In x l -> p x = true -> q x = true) -> List.find p (filter q l) = List.find p l.
Proof.
  induction l as [| x l IH]; intro H; simpl; [reflexivity |].
  destruct (p x) eqn:E.
  - rewrite (H x (or_introl eq_refl) E). simpl. rewrite E. reflexivity.
  - destruct (q x); simpl; [rewrite E |]; apply IH; intros y Hy Hp; apply H; [right | | right |]; assumption.
Qed.

Lemma resumed_filter (aw : list waiter) q c r a :
  (forall e, In e aw -> fst (fst e) = c -> q e = true) -> resumed (filter q aw) c r a = resumed aw c r a.
Proof.
  intro H. unfold resumed. rewrite find_filter_in; [reflexivity |].
  intros e He Ek. apply H; [assumption | apply same_path_true; assumption].
Qed.

Lemma ended_awaiting_one m c (aw : list waiter) :
  filter (fun e => negb (same_path (fst (fst e)) c))
         (filter (fun e => same_path (fst (fst e)) c || negb (within m (group_of (snd e)) c)) aw) =
  filter (fun e => negb (same_path (fst (fst e)) c) && negb (within m (group_of (snd e)) c)) aw.
Proof. apply filter_compose. intros e _. destruct (same_path (fst (fst e)) c); reflexivity. Qed.

(* After a group ends, a chain that does not pass through it is the same. *)
Lemma chain_ends m m1 c x :
  tree m -> tree m1 -> (forall y, find_group m1 y = if within m y c then None else find_group m y) ->
  find_group m x <> None -> within m x c = false -> chain m1 x = chain m x.
Proof.
  intros T T1 Af Fx Wx. apply chain_kept; [exact T | exact T1 | assumption |]. intros y Hy.
  assert (Fy : find_group m y <> None) by (apply (chain_found m x T Fx); assumption).
  assert (Wy : within m y c = false).
  { destruct (within m y c) eqn:E; [| reflexivity]. rewrite <- Wx. symmetry.
    apply (within_trans m x y c T Fx); [apply within_chain |]; assumption. }
  unfold up_of. rewrite !Af, Wy. split; [assumption | reflexivity].
Qed.

(* After a group is kept, a chain that does not pass through it is the same. *)
Lemma chain_keeps m m1 g u hu hn x :
  tree m -> tree m1 -> find_group m u = Some hu -> up hn = up hu ->
  (forall y, find_group m1 y = if same_path y g then None else if same_path y u then Some hn else find_group m y) ->
  find_group m x <> None -> within m x g = false -> chain m1 x = chain m x.
Proof.
  intros T T1 Hu Eu Af Fx Wx. apply chain_kept; [exact T | exact T1 | assumption |]. intros y Hy.
  assert (Fy : find_group m y <> None) by (apply (chain_found m x T Fx); assumption).
  assert (Ny : y <> g) by (intro E; subst y; assert (within m x g = true) by (apply within_chain; assumption); congruence).
  unfold up_of. rewrite !Af. destruct (same_path y g) eqn:E1; [apply same_path_true in E1; contradiction |].
  destruct (same_path y u) eqn:E2.
  - apply same_path_true in E2. subst y. rewrite Hu, Eu. split; [discriminate | reflexivity].
  - split; [assumption | reflexivity].
Qed.

Lemma alike_parts m3 m4 :
  names_once m3 -> names_once m4 -> plain m3 -> plain m4 ->
  Permutation (tasks m3) (tasks m4) -> Permutation (awaiting m3) (awaiting m4) -> Permutation (verdicts m3) (verdicts m4) ->
  (forall x, opt_alike (find_group m3 x) (find_group m4 x)) -> alike m3 m4.
Proof.
  intros N3 N4 (I3 & X3 & _) (I4 & X4 & _) Pt Pw Pv F. apply alike_by_find; try assumption.
  - rewrite I3, I4. reflexivity.
  - rewrite X3, X4. apply up_to_refl. intros x. apply aside_alike_refl.
Qed.

Lemma opt_alike_refl o : opt_alike o o.
Proof. destruct o; simpl; [apply group_alike_refl | exact I]. Qed.

Lemma group_alike_layers h L L' mg mg' :
  (forall f, find L f = find L' f) -> (forall c, In c mg <-> In c mg') ->
  group_alike (Group (gid h) (up h) (kind h) L mg (main h) (ends h)) (Group (gid h) (up h) (kind h) L' mg' (main h) (ends h)).
Proof. intros E M. unfold group_alike, layer_alike. simpl. repeat split; try reflexivity; try apply E; apply M. Qed.

Section Apart.
Variable m : machine.
Hypotheses (W : wf improve m) (P : plain m) (H : layers_home m) (S : plain_shape m).

Let T : tree m := proj1 W.
Let Nm : names_once m := proj1 (proj2 W).

(* Two groups apart share nothing inside. *)
Lemma apart_inside a b x : find_group m x <> None -> within m a b = false -> within m b a = false ->
  within m x a = true -> within m x b = true -> False.
Proof. intros F Ab Ba Ha Hb. exact (apart_overlap m a b x T F Ab Ba Ha Hb). Qed.

Lemma apart_within_inside c g k : find_group m c <> None -> within m c g = true -> within m g k = false -> within m k g = false ->
  find_group m k <> None -> within m c k = false /\ within m k c = false.
Proof.
  intros Fc Cg Gk Kg Fk. split.
  - destruct (within m c k) eqn:E; [| reflexivity]. exfalso. apply (apart_inside g k c Fc Gk Kg Cg E).
  - destruct (within m k c) eqn:E; [| reflexivity]. exfalso. apply (apart_inside g k k Fk Gk Kg); [| apply within_refl].
    apply (within_trans m k c g T Fk E Cg).
Qed.

(* A fact a group's layer holds is not one a group apart from it may wait
   on. *)
Lemma layer_apart g hg k f :
  find_group m g = Some hg -> g <> [] -> find_group m k <> None -> k <> [] ->
  within m g k = false -> within m k g = false -> find (layer hg) f <> None -> relevant m k f = false.
Proof.
  intros Hg Ng Fk Nk Gk Kg Hf. destruct (find (layer hg) f) as [v |] eqn:Ev; [| contradiction].
  pose proof Hg as Hg'. apply find_group_some in Hg' as [Hgin Hgid].
  pose proof (H hg f v Hgin ltac:(congruence) Ev) as Mg. rewrite Hgid, (frame_of_plain m g P) in Mg.
  pose proof W as (_ & _ & One & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [Tries Blocks] & _).
  unfold relevant, has_left, untold. destruct (fact_of_code f) as [b n | c] eqn:E.
  - destruct (made_inside_owned m g f b n E Mg) as (h1 & Hin1 & W1 & K1).
    rewrite (gone_inside m h1 b W S Hin1 K1). simpl. rewrite !orb_false_r.
    destruct (made_inside m k f) eqn:Mk; [| reflexivity]. exfalso.
    destruct (made_inside_owned m k f b n E Mk) as (h2 & Hin2 & W2 & K2).
    assert (F1 : find_group m (gid h1) <> None) by (apply group_found; assumption).
    assert (F2 : find_group m (gid h2) <> None) by (apply group_found; assumption).
    destruct S as (_ & _ & _ & _ & _ & St & _).
    assert (Ut : forall x y, In x (groups m) -> In y (groups m) -> kind x = Try b -> kind y = Try b -> x = y).
    { intros x y Hx Hy Kx Ky. apply (unique_kind (groups m) (fun h => match kind h with Try b => [b] | _ => [] end) b);
        try assumption; [rewrite Kx | rewrite Ky]; reflexivity. }
    assert (Ub : forall x y q q', In x (groups m) -> In y (groups m) -> kind x = Block q -> kind y = Block q' ->
                 key_of q [] = b -> key_of q' [] = b -> x = y).
    { intros x y q q' Hx Hy Kx Ky Ex Ey. assert (q' = q) by (apply key_of_inj; congruence). subst q'.
      apply (unique_kind (groups m) (fun h => match kind h with Block q => [q] | _ => [] end) q);
        try assumption; [rewrite Kx | rewrite Ky]; reflexivity. }
    assert (Both : exists x, In x (groups m) /\ within m (gid x) g = true /\ within m (gid x) k = true).
    { destruct K1 as [K1 | [q1 [K1 E1]]], K2 as [K2 | [q2 [K2 E2]]].
      - exists h1. rewrite (Ut h1 h2 Hin1 Hin2 K1 K2) in *. auto.
      - destruct (St h1 b Hin1 K1) as (hb & q & Hb & Kb & Eb & Wb). rewrite (Ub hb h2 q q2 Hb Hin2 Kb K2 Eb E2) in Wb.
        exists h1. split; [assumption | split; [assumption |]]. apply (within_trans m _ (gid h2)); [exact T | apply group_found | |]; assumption.
      - destruct (St h2 b Hin2 K2) as (hb & q & Hb & Kb & Eb & Wb). rewrite (Ub hb h1 q q1 Hb Hin1 Kb K1 Eb E1) in Wb.
        exists h2. split; [assumption | split; [| assumption]]. apply (within_trans m _ (gid h1)); [exact T | apply group_found | |]; assumption.
      - exists h1. rewrite (Ub h1 h2 q1 q2 Hin1 Hin2 K1 K2 E1 E2) in *. auto. }
    destruct Both as (x & Hx & Xg & Xk). exact (apart_inside g k (gid x) (group_found m x Nm Hx) Gk Kg Xg Xk).
  - destruct (made_inside_made m g f c E Mg) as (h1 & Hin1 & W1 & C1).
    assert (Hc : is_hole c = true) by (destruct S as (S1 & _); apply (S1 h1 c Hin1 C1)).
    rewrite Hc. simpl. rewrite !orb_false_r.
    destruct (made_inside m k f) eqn:Mk; [| reflexivity]. exfalso.
    destruct (made_inside_made m k f c E Mk) as (h2 & Hin2 & W2 & C2).
    pose proof (One c h1 h2 Hin1 Hin2 C1 C2) as Eh.
    assert (F1 : find_group m (gid h1) <> None) by (apply group_found; assumption).
    rewrite <- Eh in W2. apply (apart_inside g k (gid h1) F1 Gk Kg W1 W2).
Qed.

Definition plan_ok mm g p :=
  match p with Ends c _ _ => find_group mm c <> None /\ within mm c g = true | Keeps v => busy mm g = false end.

Lemma stuck_least_found g : find_group m g <> None -> find_group m (stuck_least m g) <> None.
Proof.
  intro F. unfold stuck_least. destruct (least _ (stuck_inside m g)) as [c |] eqn:E; [| assumption].
  apply least_in in E. rewrite (stuck_inside_plain m g P) in E.
  destruct (filter _ (stuck_ids m g)) as [| a l] eqn:Ef.
  - destruct E as [<- | []]. assumption.
  - rewrite <- Ef in E. apply filter_In in E as [E _]. destruct (in_stuck_ids m g c E) as [h [Hin [<- _]]].
    apply group_found; assumption.
Qed.

Lemma plan_of_ok g hg : find_group m g = Some hg -> plan_ok m g (plan_of m g hg).
Proof.
  intro Hg. assert (F : find_group m g <> None) by congruence.
  unfold plan_of. destruct (main hg) as [[v | d] |]; simpl.
  - destruct (busy m g) eqn:B; simpl; [split; [apply stuck_least_found; assumption | apply stuck_least_within; assumption] | assumption].
  - split; [assumption | apply within_refl].
  - split; [apply stuck_least_found; assumption | apply stuck_least_within; assumption].
Qed.



Lemma gone_more vs b : gone m b = true -> existsb (fun e => Nat.eqb (key_of (fst e) []) b) (vs ++ verdicts m) = true.
Proof. unfold gone. intro E. rewrite existsb_app, E, orb_true_r. reflexivity. Qed.

Lemma waiter_group g hg e : find_group m g = Some hg -> In e (awaiting m) -> fst (fst e) = g -> group_of (snd e) = up hg.
Proof.
  intros Hg He Ek. destruct e as [[a kk] t]. simpl in *. subst a.
  pose proof W as (_ & _ & _ & _ & _ & Wp & _). apply (Wp g kk t hg He Hg).
Qed.

Lemma resumed_group aw g hg r a t :
  find_group m g = Some hg -> (forall e, In e aw -> In e (awaiting m)) -> In t (resumed aw g r a) -> group_of t = up hg.
Proof.
  intros Hg Sub Ht. unfold resumed in Ht. destruct (List.find (fun e => same_path (fst (fst e)) g) aw) as [[[x kk] u] |] eqn:E; [| contradiction].
  destruct Ht as [<- | []]. simpl. apply find_some in E as [Hin Ex]. apply same_path_true in Ex. simpl in Ex.
  apply (waiter_group g hg (x, kk, u)); [assumption | apply Sub; assumption | assumption].
Qed.

Lemma group_ne_root g : find_group m g <> None -> g <> [] -> forall c, within m c g = true -> c <> [].
Proof.
  intros F N c Wc E. subst c. apply within_chain in Wc. unfold chain in Wc.
  destruct (length (groups m)) as [| n]; simpl in Wc; [destruct Wc as [E | []]; congruence |].
  pose proof T as (_ & Hr & _). rewrite Hr in Wc. simpl in Wc. destruct Wc as [E | []]. congruence.
Qed.

(* A group's plan leaves a group apart from it as it was. *)
Lemma plan_frame g hg k sa p :
  find_group m g = Some hg -> g <> [] -> plan_ok m g p -> find_group m k <> None -> k <> [] ->
  within m g k = false -> within m k g = false ->
  wf improve (apply_plan m g sa p) -> plain_shape (apply_plan m g sa p) ->
  frame_kept m (apply_plan m g sa p) k.
Proof.
  intros Hg Ng Hok Fk Nk Gk Kg W1 S1. set (m1 := apply_plan m g sa p) in *.
  pose proof P as (Pi & Px & _).
  assert (Fg : find_group m g <> None) by congruence.
  assert (Gone : forall f b n, fact_of_code f = Owned b n -> made_inside m k f = true ->
                 (forall x, within m x k = true -> find_group m1 x = find_group m x) -> gone m1 b = gone m b).
  { intros f b n E M E1. destruct (made_inside_owned m k f b n E M) as (h & Hin & Hw & Kh).
    assert (Hin1 : In h (groups m1)).
    { assert (F : find_group m (gid h) = Some h) by (apply find_group_in; assumption). rewrite <- (E1 _ Hw) in F.
      apply find_group_some in F. apply F. }
    rewrite (gone_inside m1 h b W1 S1 Hin1 Kh), (gone_inside m h b W S Hin Kh). reflexivity. }
  destruct p as [c w r | v]; simpl in Hok.
  - destruct Hok as [Fc Cg].
    destruct (ended_said_parts m sa c w r Px) as (At & Aw & Af & Av & _).
    assert (Em : m1 = ended (with_said m sa) c w r) by reflexivity. rewrite <- Em in At, Aw, Af, Av.
    destruct (apart_within_inside c g k Fc Cg Gk Kg Fk) as [Ck Kc].
    assert (Nc : c <> []) by (apply (group_ne_root g Fg Ng c Cg)).
    assert (Ce : forall x, find_group m x <> None -> within m x c = false -> chain m1 x = chain m x).
    { intros x Fx Wx. apply chain_kept; [exact T | exact (proj1 W1) | assumption |]. intros y Hy.
      assert (Fy : find_group m y <> None) by (apply (chain_found m x T Fx); assumption).
      assert (Wy : within m y c = false).
      { destruct (within m y c) eqn:E; [| reflexivity]. rewrite <- Wx. symmetry.
        apply (within_trans m x y c T Fx); [apply within_chain |]; assumption. }
      unfold up_of. rewrite !Af, Wy. split; [assumption | reflexivity]. }
    assert (Out : forall x, find_group m x <> None -> within m x k = true -> within m x c = false).
    { intros x Fx Wx. destruct (within m x c) eqn:E; [| reflexivity]. exfalso.
      apply (apart_inside g k x Fx Gk Kg); [| assumption]. apply (within_trans m x c g T Fx E Cg). }
    assert (E1 : forall x, within m x k = true -> find_group m1 x = find_group m x).
    { intros x Wx. rewrite Af. destruct (find_group m x) eqn:Ex; [| destruct (within m x c); reflexivity].
      rewrite (Out x ltac:(congruence) Wx). reflexivity. }
    split; [exact E1 |]. split.
    { intros x F1 W1x. rewrite Af in F1. destruct (within m x c) eqn:Wc; [contradiction |].
      rewrite (within_chain m1), (Ce x F1 Wc), <- within_chain in W1x. split; assumption. }
    split.
    { intros x Fx Wx. apply Ce; [| apply Out]; assumption. }
    split.
    { rewrite At, filter_app.
      rewrite (filter_none _ (resumed _ _ _ _)).
      2: { intros t Ht. destruct (find_group_found m c Fc) as [hc Hc].
           rewrite (resumed_group (awaiting m) c hc r None t Hc (fun e He => He) Ht).
           assert (Eu : up hc = up_of m c) by (unfold up_of; rewrite Hc; reflexivity). rewrite Eu.
           assert (Fu : find_group m (up_of m c) <> None) by (apply (chain_found m c T Fc); rewrite (chain_up m c T Fc Nc); right; apply chain_head).
           unfold within at 1. rewrite (Ce _ Fu (up_not_within m c T Fc Nc)). fold (within m (up_of m c) k).
           destruct (within m (up_of m c) k) eqn:E; [| reflexivity]. exfalso.
           assert (Ck' : within m c k = true) by (apply within_up; [exact T | assumption | assumption | right; assumption]). congruence. }
      simpl. rewrite (filter_compose _ _ (fun t => within m (group_of t) k)); [reflexivity |].
      intros t Ht. assert (Ft : find_group m (group_of t) <> None) by (apply (in_groups_task m W); assumption).
      destruct (within m (group_of t) c) eqn:Wc; simpl.
      - rewrite andb_false_r. destruct (within m (group_of t) k) eqn:Wk; [| reflexivity].
        rewrite (Out _ Ft Wk) in Wc. discriminate.
      - rewrite andb_true_r. unfold within at 1. rewrite (Ce _ Ft Wc). reflexivity. }
    split.
    { intros x f Hx _. assert (Fx : find_group m x <> None) by (apply (chain_found m k T Fk); assumption).
      assert (Wx : within m x c = false).
      { destruct (within m x c) eqn:E; [| reflexivity]. rewrite <- Kc. symmetry. apply (within_trans m k x c T Fk); [apply within_chain |]; assumption. }
      unfold layer_of. rewrite Af, Wx. reflexivity. }
    split.
    { intros x f c' Hx _ _. assert (Wx : within m x c = false).
      { destruct (within m x c) eqn:E; [| reflexivity]. rewrite <- Kc. symmetry. apply (within_trans m k x c T Fk); [apply within_chain |]; assumption. }
      unfold made_of. rewrite Af, Wx. reflexivity. }
    split.
    { intros b Gb. unfold gone. rewrite Av. apply gone_more. assumption. }
    intros f b n E M. apply (Gone f b n E M E1).
  - destruct (find_group_found m (up hg)) as [hu Hu].
    { pose proof T as (_ & _ & Ht & _). apply find_group_some in Hg as Hg'. destruct Hg' as [Hin Hid].
      apply (Ht hg Hin). congruence. }
    destruct (keep_parts m g v hg hu (wf_keepable m W) P Hg Ng Hu Hok) as (At & Aw & Av & _ & _ & L & Lf & Af).
    assert (Em : m1 = keep m g v) by reflexivity. rewrite <- Em in At, Aw, Av, Af.
    destruct (busy_false m g Hok) as [B1 B2].
    set (hn := Group (gid hu) (up hu) (kind hu) L (made hg ++ made hu) (main hu) (ends hu)) in Af.
    assert (Eu : up_of m g = up hg) by (unfold up_of; rewrite Hg; reflexivity).
    assert (Hgu : gid hu = up hg) by (apply find_group_some in Hu; apply Hu).
    assert (Inside : forall x, find_group m x <> None -> within m x g = true -> x = g).
    { intros x Fx Wx. destruct (list_eq_dec Nat.eq_dec x g) as [E | Ne]; [assumption |]. exfalso.
      destruct (find_group_found m x Fx) as [h Eh]. pose proof Eh as Eh'. apply find_group_some in Eh' as [Hin Hid].
      specialize (B2 h Hin). rewrite Hid in B2. assert (strictly m x g = true) by (apply strictly_iff; auto). congruence. }
    assert (Ce : forall x, find_group m x <> None -> within m x g = false -> chain m1 x = chain m x).
    { intros x Fx Wx. apply chain_kept; [exact T | exact (proj1 W1) | assumption |]. intros y Hy.
      assert (Fy : find_group m y <> None) by (apply (chain_found m x T Fx); assumption).
      assert (Ny : y <> g).
      { intro E. subst y. assert (within m x g = true) by (apply within_chain; assumption). congruence. }
      unfold up_of. rewrite !Af. destruct (same_path y g) eqn:E1; [apply same_path_true in E1; contradiction |].
      destruct (same_path y (up hg)) eqn:E2.
      + apply same_path_true in E2. subst y. rewrite Hu. split; [discriminate | reflexivity].
      + split; [assumption | reflexivity]. }
    assert (Gk' : forall x, within m x k = true -> x <> g /\ x <> up hg).
    { intros x Wx. split; intro E; subst x.
      - congruence.
      - assert (within m g k = true) by (apply within_up; [exact T | assumption | assumption | right; rewrite Eu; assumption]). congruence. }
    assert (E1 : forall x, within m x k = true -> find_group m1 x = find_group m x).
    { intros x Wx. destruct (Gk' x Wx) as [N1 N2]. rewrite Af.
      destruct (same_path x g) eqn:E; [apply same_path_true in E; contradiction |].
      destruct (same_path x (up hg)) eqn:E'; [apply same_path_true in E'; contradiction | reflexivity]. }
    assert (Outg : forall x, find_group m x <> None -> within m x k = true -> within m x g = false).
    { intros x Fx Wx. destruct (within m x g) eqn:E; [| reflexivity]. exfalso. apply (apart_inside g k x Fx Gk Kg E Wx). }
    split; [exact E1 |]. split.
    { intros x F1 W1x. rewrite Af in F1.
      destruct (same_path x g) eqn:E; [contradiction |].
      assert (Fx : find_group m x <> None).
      { destruct (same_path x (up hg)) eqn:E'; [apply same_path_true in E'; subst; congruence | assumption]. }
      assert (Wg : within m x g = false).
      { destruct (within m x g) eqn:Wg; [| reflexivity]. rewrite (Inside x Fx Wg), same_path_refl in E. discriminate. }
      rewrite (within_chain m1), (Ce x Fx Wg), <- within_chain in W1x. split; assumption. }
    split.
    { intros x Fx Wx. apply Ce; [| apply Outg]; assumption. }
    split.
    { rewrite At, filter_app.
      rewrite (filter_none _ (resumed _ _ _ _)).
      2: { intros t Ht. rewrite (resumed_group (awaiting m) g hg (Ok v) (keep_at hg) t Hg (fun e He => He) Ht).
           rewrite <- Eu. assert (Fu : find_group m (up_of m g) <> None) by (rewrite Eu, Hu; discriminate).
           unfold within at 1. rewrite (Ce _ Fu (up_not_within m g T Fg Ng)). fold (within m (up_of m g) k).
           destruct (within m (up_of m g) k) eqn:E; [| reflexivity]. exfalso.
           assert (within m g k = true) by (apply within_up; [exact T | assumption | assumption | right; assumption]). congruence. }
      simpl. rewrite (filter_ext_in _ (fun t => within m (group_of t) k)); [reflexivity |].
      intros t Ht. assert (Ft : find_group m (group_of t) <> None) by (apply (in_groups_task m W); assumption).
      unfold within at 1. rewrite (Ce _ Ft (B1 t Ht)). reflexivity. }
    split.
    { intros x f Hx R. assert (Fx : find_group m x <> None) by (apply (chain_found m k T Fk); assumption).
      assert (Nx : x <> g).
      { intro E. subst x. assert (within m k g = true) by (apply within_chain; assumption). congruence. }
      unfold layer_of. rewrite Af. destruct (same_path x g) eqn:E; [apply same_path_true in E; contradiction |].
      destruct (same_path x (up hg)) eqn:E'; [| reflexivity].
      apply same_path_true in E'. subst x. rewrite Hu. simpl. rewrite Lf.
      destruct (find (layer hg) f) eqn:Ef; [| reflexivity]. exfalso.
      rewrite (layer_apart g hg k f Hg Ng Fk Nk Gk Kg ltac:(congruence)) in R. discriminate. }
    split.
    { intros x f c Hx Ec M. assert (Nx : x <> g).
      { intro E. subst x. assert (within m k g = true) by (apply within_chain; assumption). congruence. }
      unfold made_of. rewrite Af. destruct (same_path x g) eqn:E; [apply same_path_true in E; contradiction |].
      destruct (same_path x (up hg)) eqn:E'; [| reflexivity].
      apply same_path_true in E'. subst x. rewrite Hu. simpl. rewrite in_app_iff. split; [| right; assumption].
      intros [Hc | Hc]; [| assumption]. exfalso.
      destruct (made_inside_made m k f c Ec M) as (h2 & Hin2 & W2 & C2).
      apply find_group_some in Hg as Hg'. destruct Hg' as [Hin Hid].
      pose proof W as (_ & _ & One & _).
      pose proof (One c hg h2 Hin Hin2 Hc C2) as Eh. rewrite <- Eh, Hid in W2. congruence. }
    split.
    { intros b Gb. unfold gone. rewrite Av. assumption. }
    intros f b n E M. apply (Gone f b n E M E1).
Qed.

Lemma waiter_task_found e : In e (awaiting m) -> find_group m (group_of (snd e)) <> None.
Proof.
  intro He. pose proof W as (_ & _ & _ & _ & _ & Wp & _ & Wl & _).
  destruct (find_group_found m _ (Wl e He)) as [ha Ea].
  rewrite (waiter_group (fst (fst e)) ha e Ea He eq_refl).
  pose proof Ea as Ea'. apply find_group_some in Ea' as [Hin Hid].
  destruct (list_eq_dec Nat.eq_dec (gid ha) []) as [E | Ne].
  - pose proof T as (Fr & Hr & _). assert (Fr0 : find_group m [] = Some ha) by (rewrite <- E; apply find_group_in; assumption).
    unfold up_of in Hr. rewrite Fr0 in Hr. rewrite Hr. assumption.
  - pose proof T as (_ & _ & Hu & _). apply (Hu ha Hin Ne).
Qed.

Lemma filter_all {A} (p : A -> bool) l : (forall x, In x l -> p x = true) -> filter p l = l.
Proof. induction l as [| x l IH]; intro Hp; simpl; [reflexivity |]. rewrite (Hp x (or_introl eq_refl)), IH; [reflexivity |]. intros; apply Hp; right; assumption. Qed.

Lemma ends_apart c1 c2 g1 g2 :
  find_group m c1 <> None -> within m c1 g1 = true -> find_group m c2 <> None -> within m c2 g2 = true ->
  within m g1 g2 = false -> within m g2 g1 = false -> within m c1 c2 = false /\ within m c2 c1 = false.
Proof.
  intros F1 W1 F2 W2 A B. split.
  - destruct (within m c1 c2) eqn:E; [| reflexivity]. exfalso.
    apply (apart_inside g1 g2 c1 F1 A B W1). apply (within_trans m c1 c2 g2 T F1 E W2).
  - destruct (within m c2 c1) eqn:E; [| reflexivity]. exfalso.
    apply (apart_inside g1 g2 c2 F2 A B); [apply (within_trans m c2 c1 g1 T F2 E W1) | assumption].
Qed.

(* Two groups apart that end, in either order. *)
Lemma ends_ends g1 g2 c1 w1 r1 c2 w2 r2 s1 s2 s1' s2' m1 m2 m12 m21 :
  find_group m g1 <> None -> g1 <> [] -> find_group m c1 <> None -> within m c1 g1 = true ->
  find_group m g2 <> None -> g2 <> [] -> find_group m c2 <> None -> within m c2 g2 = true ->
  within m g1 g2 = false -> within m g2 g1 = false ->
  m1 = ended (with_said m s1) c1 w1 r1 -> m2 = ended (with_said m s2') c2 w2 r2 ->
  m12 = ended (with_said m1 s2) c2 w2 r2 -> m21 = ended (with_said m2 s1') c1 w1 r1 ->
  wf improve m1 -> wf improve m2 -> plain m1 -> plain m2 -> wf improve m12 -> wf improve m21 -> plain m12 -> plain m21 ->
  alike m12 m21.
Proof.
  intros Fg1 Ng1 Fc1 C1 Fg2 Ng2 Fc2 C2 A B E1 E2 E12 E21 W1 W2 P1 P2 W12 W21 P12 P21.
  pose proof P as (_ & Px & _). pose proof P1 as (_ & Px1 & _). pose proof P2 as (_ & Px2 & _).
  destruct (ends_apart c1 c2 g1 g2 Fc1 C1 Fc2 C2 A B) as [X12 X21].
  assert (Nc1 : c1 <> []) by (apply (group_ne_root g1 Fg1 Ng1 c1 C1)).
  assert (Nc2 : c2 <> []) by (apply (group_ne_root g2 Fg2 Ng2 c2 C2)).
  destruct (ended_said_parts m s1 c1 w1 r1 Px) as (At1 & Aw1 & Af1 & Av1 & _). rewrite <- E1 in At1, Aw1, Af1, Av1.
  destruct (ended_said_parts m s2' c2 w2 r2 Px) as (At2 & Aw2 & Af2 & Av2 & _). rewrite <- E2 in At2, Aw2, Af2, Av2.
  destruct (ended_said_parts m1 s2 c2 w2 r2 Px1) as (At12 & Aw12 & Af12 & Av12 & _). rewrite <- E12 in At12, Aw12, Af12, Av12.
  destruct (ended_said_parts m2 s1' c1 w1 r1 Px2) as (At21 & Aw21 & Af21 & Av21 & _). rewrite <- E21 in At21, Aw21, Af21, Av21.
  rewrite ended_awaiting_one in Aw1, Aw2, Aw12, Aw21.
  assert (Wi1 : forall x a, find_group m x <> None -> within m x c1 = false -> within m1 x a = within m x a).
  { intros x a Fx Wx. unfold within. rewrite (chain_ends m m1 c1 x T (proj1 W1) Af1 Fx Wx). reflexivity. }
  assert (Wi2 : forall x a, find_group m x <> None -> within m x c2 = false -> within m2 x a = within m x a).
  { intros x a Fx Wx. unfold within. rewrite (chain_ends m m2 c2 x T (proj1 W2) Af2 Fx Wx). reflexivity. }
  destruct (find_group_found m c1 Fc1) as [hc1 Hc1]. destruct (find_group_found m c2 Fc2) as [hc2 Hc2].
  assert (U1 : up hc1 = up_of m c1) by (unfold up_of; rewrite Hc1; reflexivity).
  assert (U2 : up hc2 = up_of m c2) by (unfold up_of; rewrite Hc2; reflexivity).
  assert (Fu1 : find_group m (up_of m c1) <> None) by (apply (chain_found m c1 T Fc1); rewrite (chain_up m c1 T Fc1 Nc1); right; apply chain_head).
  assert (Fu2 : find_group m (up_of m c2) <> None) by (apply (chain_found m c2 T Fc2); rewrite (chain_up m c2 T Fc2 Nc2); right; apply chain_head).
  assert (Up12 : within m (up_of m c1) c2 = false).
  { destruct (within m (up_of m c1) c2) eqn:E; [| reflexivity]. rewrite <- X12. symmetry. apply within_up; auto. }
  assert (Up21 : within m (up_of m c2) c1 = false).
  { destruct (within m (up_of m c2) c1) eqn:E; [| reflexivity]. rewrite <- X21. symmetry. apply within_up; auto. }
  assert (Nc12 : c1 <> c2) by (intro E; subst; rewrite within_refl in X12; discriminate).
  (* the waiters each finds are the same *)
  assert (R2 : resumed (awaiting m1) c2 r2 None = resumed (awaiting m) c2 r2 None).
  { rewrite Aw1. apply resumed_filter. intros e He Ek. rewrite (waiter_group c2 hc2 e Hc2 He Ek), U2, Up21.
    rewrite Ek. destruct (same_path c2 c1) eqn:Es; [apply same_path_true in Es; congruence | reflexivity]. }
  assert (R1 : resumed (awaiting m2) c1 r1 None = resumed (awaiting m) c1 r1 None).
  { rewrite Aw2. apply resumed_filter. intros e He Ek. rewrite (waiter_group c1 hc1 e Hc1 He Ek), U1, Up12.
    rewrite Ek. destruct (same_path c1 c2) eqn:Es; [apply same_path_true in Es; congruence | reflexivity]. }
  assert (K1 : filter (fun t => negb (within m1 (group_of t) c2)) (resumed (awaiting m) c1 r1 None) = resumed (awaiting m) c1 r1 None).
  { apply filter_all. intros t Ht. rewrite (resumed_group _ c1 hc1 r1 None t Hc1 (fun e He => He) Ht), U1.
    rewrite (Wi1 _ c2 Fu1 (up_not_within m c1 T Fc1 Nc1)), Up12. reflexivity. }
  assert (K2 : filter (fun t => negb (within m2 (group_of t) c1)) (resumed (awaiting m) c2 r2 None) = resumed (awaiting m) c2 r2 None).
  { apply filter_all. intros t Ht. rewrite (resumed_group _ c2 hc2 r2 None t Hc2 (fun e He => He) Ht), U2.
    rewrite (Wi2 _ c1 Fu2 (up_not_within m c2 T Fc2 Nc2)), Up21. reflexivity. }
  set (both := fun t => negb (within m (group_of t) c1) && negb (within m (group_of t) c2)).
  assert (F12 : filter (fun t => negb (within m1 (group_of t) c2)) (filter (fun t => negb (within m (group_of t) c1)) (tasks m)) = filter both (tasks m)).
  { apply filter_compose. intros t Ht. subst both. cbv beta. assert (Ft : find_group m (group_of t) <> None) by (apply (in_groups_task m W); assumption).
    destruct (within m (group_of t) c1) eqn:E; simpl; [apply andb_false_r |]. rewrite andb_true_r, (Wi1 _ c2 Ft E). reflexivity. }
  assert (F21 : filter (fun t => negb (within m2 (group_of t) c1)) (filter (fun t => negb (within m (group_of t) c2)) (tasks m)) = filter both (tasks m)).
  { apply filter_compose. intros t Ht. subst both. cbv beta. assert (Ft : find_group m (group_of t) <> None) by (apply (in_groups_task m W); assumption).
    destruct (within m (group_of t) c2) eqn:E; simpl; [rewrite andb_false_r; destruct (within m (group_of t) c1); reflexivity |].
    rewrite andb_true_r, (Wi2 _ c1 Ft E). destruct (within m (group_of t) c1); reflexivity. }
  set (bothw := fun e : waiter => (negb (same_path (fst (fst e)) c1) && negb (within m (group_of (snd e)) c1)) &&
                                  (negb (same_path (fst (fst e)) c2) && negb (within m (group_of (snd e)) c2))).
  apply alike_parts; try assumption; try apply W12; try apply W21.
  - rewrite At12, At21, At1, At2, R1, R2, !filter_app, K1, K2, F12, F21. rewrite !app_assoc. apply Permutation_app_tail, Permutation_app_comm.
  - rewrite Aw12, Aw21, Aw1, Aw2.
    rewrite (filter_compose _ _ bothw), (filter_compose _ _ bothw); [reflexivity | |].
    + intros e He. subst bothw. cbv beta. pose proof (waiter_task_found e He) as Fe.
      destruct (negb (same_path (fst (fst e)) c2) && negb (within m (group_of (snd e)) c2)) eqn:E; simpl;
        [| rewrite !andb_false_r; reflexivity].
      apply andb_true_iff in E as [_ E]. apply negb_true_iff in E. rewrite (Wi2 _ c1 Fe E). rewrite andb_true_r. reflexivity.
    + intros e He. subst bothw. cbv beta. pose proof (waiter_task_found e He) as Fe.
      destruct (negb (same_path (fst (fst e)) c1) && negb (within m (group_of (snd e)) c1)) eqn:E; simpl; [| rewrite andb_false_r; reflexivity].
      apply andb_true_iff in E as [_ E]. apply negb_true_iff in E. rewrite (Wi1 _ c2 Fe E). rewrite andb_true_r. reflexivity.
  - rewrite Av12, Av21, Av1, Av2.
    assert (V1 : verdict_of m1 c2 r2 = verdict_of m c2 r2) by (unfold verdict_of, kind_of; rewrite Af1, X21; reflexivity).
    assert (V2 : verdict_of m2 c1 r1 = verdict_of m c1 r1) by (unfold verdict_of, kind_of; rewrite Af2, X12; reflexivity).
    rewrite V1, V2, !app_assoc. apply Permutation_app_tail, Permutation_app_comm.
  - intro x. rewrite Af12, Af21, Af1, Af2.
    destruct (find_group m x) as [hx |] eqn:Fx.
    + assert (Fx' : find_group m x <> None) by congruence.
      destruct (within m x c1) eqn:X1, (within m x c2) eqn:X2.
      * exfalso. apply (apart_inside c1 c2 x Fx' X12 X21 X1 X2).
      * rewrite (Wi2 x c1 Fx' X2), X1. destruct (within m1 x c2); simpl; exact I.
      * rewrite (Wi1 x c2 Fx' X1), X2. destruct (within m2 x c1); simpl; exact I.
      * rewrite (Wi1 x c2 Fx' X1), (Wi2 x c1 Fx' X2), X1, X2. apply group_alike_refl.
    + destruct (within m1 x c2), (within m x c1), (within m2 x c1), (within m x c2); exact I.
Qed.

Lemma waiter_outside_empty g e :
  find_group m g <> None -> g <> [] -> busy m g = false -> In e (awaiting m) -> fst (fst e) <> g ->
  within m (group_of (snd e)) g = false.
Proof.
  intros Fg Ng B He Ne. destruct (busy_false m g B) as [_ B2].
  pose proof W as (_ & _ & _ & _ & _ & _ & _ & Wl & _).
  destruct (find_group_found m _ (Wl e He)) as [ha Ea]. pose proof Ea as Ea'. apply find_group_some in Ea' as [Hin Hid].
  rewrite (waiter_group (fst (fst e)) ha e Ea He eq_refl).
  destruct (within m (up ha) g) eqn:E; [| reflexivity]. exfalso.
  destruct (list_eq_dec Nat.eq_dec (gid ha) []) as [E0 | N0].
  - pose proof T as (_ & Hr & _). assert (Fr0 : find_group m [] = Some ha) by (rewrite <- E0; apply find_group_in; assumption).
    unfold up_of in Hr. rewrite Fr0 in Hr. rewrite Hr in E. apply within_chain in E. unfold chain in E.
    destruct (length (groups m)); simpl in E; [destruct E as [E | []]; congruence |].
    pose proof T as (_ & Hr' & _). rewrite Hr' in E. simpl in E. destruct E as [E | []]. congruence.
  - assert (Wa : within m (gid ha) g = true).
    { apply within_up; [exact T | apply group_found; assumption | assumption |]. right. unfold up_of. rewrite (find_group_in m ha Nm Hin). assumption. }
    specialize (B2 ha Hin). assert (strictly m (gid ha) g = true) by (apply strictly_iff; split; [assumption | congruence]). congruence.
Qed.

Lemma empty_inside g x : busy m g = false -> find_group m x <> None -> within m x g = true -> x = g.
Proof.
  intros B Fx Wx. destruct (list_eq_dec Nat.eq_dec x g) as [E | Ne]; [assumption |]. exfalso.
  destruct (busy_false m g B) as [_ B2]. destruct (find_group_found m x Fx) as [h Eh].
  pose proof Eh as Eh'. apply find_group_some in Eh' as [Hin Hid]. specialize (B2 h Hin). rewrite Hid in B2.
  assert (strictly m x g = true) by (apply strictly_iff; auto). congruence.
Qed.

Lemma layers_disjoint g1 hg1 g2 hg2 f :
  find_group m g1 = Some hg1 -> g1 <> [] -> find_group m g2 = Some hg2 -> g2 <> [] ->
  within m g1 g2 = false -> within m g2 g1 = false -> find (layer hg1) f <> None -> find (layer hg2) f = None.
Proof.
  intros H1 N1 H2 N2 A B F. destruct (find (layer hg2) f) as [v |] eqn:E; [| reflexivity]. exfalso.
  pose proof (layer_apart g1 hg1 g2 f H1 N1 ltac:(congruence) N2 A B F) as R.
  apply find_group_some in H2 as H2'. destruct H2' as [Hin Hid].
  pose proof (H hg2 f v Hin ltac:(congruence) E) as M. rewrite Hid, (frame_of_plain m g2 P) in M.
  unfold relevant in R. rewrite M in R. discriminate.
Qed.

Lemma merged_swap f o a b : a = None \/ b = None -> merged f (merged f o a) b = merged f (merged f o b) a.
Proof. intros [-> | ->]; reflexivity. Qed.

(* A group that ends and one apart that is kept, in either order. *)
Lemma ends_keeps g1 g2 hg2 c1 w1 r1 v2 s1 s1' m1 m2 m12 m21 :
  find_group m g1 <> None -> g1 <> [] -> find_group m c1 <> None -> within m c1 g1 = true ->
  find_group m g2 = Some hg2 -> g2 <> [] -> busy m g2 = false ->
  within m g1 g2 = false -> within m g2 g1 = false ->
  m1 = ended (with_said m s1) c1 w1 r1 -> m2 = keep m g2 v2 ->
  m12 = keep m1 g2 v2 -> m21 = ended (with_said m2 s1') c1 w1 r1 ->
  wf improve m1 -> wf improve m2 -> plain m1 -> plain m2 -> wf improve m12 -> wf improve m21 -> plain m12 -> plain m21 ->
  busy m1 g2 = false -> alike m12 m21.
Proof.
  intros Fg1 Ng1 Fc1 C1 Hg2 Ng2 B2 A B E1 E2 E12 E21 W1 W2 P1 P2 W12 W21 P12 P21 B12.
  pose proof P as (_ & Px & _). pose proof P1 as (_ & Px1 & _). pose proof P2 as (_ & Px2 & _).
  assert (Fg2 : find_group m g2 <> None) by congruence.
  assert (Nc1 : c1 <> []) by (apply (group_ne_root g1 Fg1 Ng1 c1 C1)).
  destruct (ends_apart c1 g2 g1 g2 Fc1 C1 Fg2 (within_refl m g2) A B) as [X12 X21].
  set (u2 := up hg2).
  assert (Eu2 : up_of m g2 = u2) by (unfold up_of; rewrite Hg2; reflexivity).
  destruct (find_group_found m u2) as [hu2 Hu2].
  { pose proof T as (_ & _ & Ht & _). apply find_group_some in Hg2 as Hg2'. destruct Hg2' as [Hin Hid]. apply (Ht hg2 Hin). congruence. }
  assert (Fu2 : find_group m u2 <> None) by congruence.
  assert (U2c : within m u2 c1 = false).
  { destruct (within m u2 c1) eqn:E; [| reflexivity]. rewrite <- X21. symmetry. apply within_up; [exact T | assumption | assumption | right; rewrite Eu2; assumption]. }
  destruct (ended_said_parts m s1 c1 w1 r1 Px) as (At1 & Aw1 & Af1 & Av1 & _). rewrite <- E1 in At1, Aw1, Af1, Av1.
  rewrite ended_awaiting_one in Aw1.
  assert (H1g2 : find_group m1 g2 = Some hg2) by (rewrite Af1, X21; assumption).
  assert (H1u2 : find_group m1 u2 = Some hu2) by (rewrite Af1, U2c; assumption).
  destruct (keep_parts m g2 v2 hg2 hu2 (wf_keepable m W) P Hg2 Ng2 Hu2 B2) as (At2 & Aw2 & Av2 & _ & _ & L2 & Lf2 & Af2). rewrite <- E2 in At2, Aw2, Av2, Af2.
  destruct (keep_parts m1 g2 v2 hg2 hu2 (wf_keepable m1 W1) P1 H1g2 Ng2 H1u2 B12) as (At12 & Aw12 & Av12 & _ & _ & L12 & Lf12 & Af12).
  rewrite <- E12 in At12, Aw12, Av12, Af12.
  destruct (ended_said_parts m2 s1' c1 w1 r1 Px2) as (At21 & Aw21 & Af21 & Av21 & _). rewrite <- E21 in At21, Aw21, Af21, Av21.
  rewrite ended_awaiting_one in Aw21.
  fold u2 in Af2, Af12.
  assert (Wi1 : forall x a, find_group m x <> None -> within m x c1 = false -> within m1 x a = within m x a).
  { intros x a Fx Wx. unfold within. rewrite (chain_ends m m1 c1 x T (proj1 W1) Af1 Fx Wx). reflexivity. }
  assert (Wi2 : forall x a, find_group m x <> None -> within m x g2 = false -> within m2 x a = within m x a).
  { intros x a Fx Wx. unfold within. rewrite (chain_keeps m m2 g2 u2 hu2 (Group (gid hu2) (up hu2) (kind hu2) L2 (made hg2 ++ made hu2) (main hu2) (ends hu2)) x T (proj1 W2) Hu2 eq_refl Af2 Fx Wx). reflexivity. }
  destruct (find_group_found m c1 Fc1) as [hc1 Hc1].
  assert (U1 : up hc1 = up_of m c1) by (unfold up_of; rewrite Hc1; reflexivity).
  assert (Ng2c : g2 <> c1) by (intro E; subst; rewrite within_refl in X21; discriminate).
  assert (Up1 : within m (up_of m c1) g2 = false).
  { destruct (within m (up_of m c1) g2) eqn:E; [| reflexivity]. rewrite <- X12. symmetry. apply within_up; auto. }
  assert (Fup1 : find_group m (up_of m c1) <> None) by (apply (chain_found m c1 T Fc1); rewrite (chain_up m c1 T Fc1 Nc1); right; apply chain_head).
  assert (Gu2 : within m u2 g2 = false) by (rewrite <- Eu2; apply up_not_within; assumption).
  apply alike_parts; try assumption; try apply W12; try apply W21.
  - rewrite At12, At21, At1, At2.
    assert (R2 : resumed (filter (fun e => negb (same_path (fst (fst e)) c1) && negb (within m (group_of (snd e)) c1)) (awaiting m)) g2 (Ok v2) (keep_at hg2) =
                 resumed (awaiting m) g2 (Ok v2) (keep_at hg2)).
    { apply resumed_filter. intros e He Ek. rewrite (waiter_group g2 hg2 e Hg2 He Ek). fold u2. rewrite U2c, Ek.
      destruct (same_path g2 c1) eqn:Es; [apply same_path_true in Es; contradiction | reflexivity]. }
    assert (R1 : resumed (filter (fun e => negb (same_path (fst (fst e)) g2)) (awaiting m)) c1 r1 None = resumed (awaiting m) c1 r1 None).
    { apply resumed_filter. intros e He Ek. rewrite Ek. destruct (same_path c1 g2) eqn:Es; [apply same_path_true in Es; congruence | reflexivity]. }
    rewrite Aw1, Aw2, R1, R2, filter_app.
    rewrite (filter_all _ (resumed (awaiting m) g2 _ _)).
    2: { intros t Ht. rewrite (resumed_group _ g2 hg2 (Ok v2) _ t Hg2 (fun e He => He) Ht). fold u2.
         rewrite (Wi2 u2 c1 Fu2 Gu2), U2c. reflexivity. }
    rewrite (filter_ext_in (fun t => negb (within m2 (group_of t) c1)) (fun t => negb (within m (group_of t) c1))).
    2: { intros t Ht. assert (Ft : find_group m (group_of t) <> None) by (apply (in_groups_task m W); assumption).
         destruct (busy_false m g2 B2) as [Bt _]. rewrite (Wi2 _ c1 Ft (Bt t Ht)). reflexivity. }
    rewrite !app_assoc. apply Permutation_app_tail, Permutation_app_comm.
  - rewrite Aw12, Aw21, Aw1, Aw2.
    rewrite (filter_compose _ _ (fun e => negb (same_path (fst (fst e)) c1) && negb (within m (group_of (snd e)) c1) && negb (same_path (fst (fst e)) g2))).
    2: { intros e _. destruct (negb (same_path (fst (fst e)) c1) && _); destruct (negb _); reflexivity. }
    rewrite (filter_compose _ _ (fun e => negb (same_path (fst (fst e)) c1) && negb (within m (group_of (snd e)) c1) && negb (same_path (fst (fst e)) g2))); [reflexivity |].
    intros e He. destruct (same_path (fst (fst e)) g2) eqn:Es; simpl; [rewrite !andb_false_r; reflexivity |].
    rewrite !andb_true_r. f_equal. f_equal.
    assert (Ne : fst (fst e) <> g2) by (intro E; rewrite E, same_path_refl in Es; discriminate).
    rewrite (Wi2 _ c1 (waiter_task_found e He) (waiter_outside_empty g2 e Fg2 Ng2 B2 He Ne)). reflexivity.
  - rewrite Av12, Av21, Av1, Av2.
    assert (V : verdict_of m2 c1 r1 = verdict_of m c1 r1).
    { unfold verdict_of, kind_of. rewrite Af2. destruct (same_path c1 g2) eqn:Es; [apply same_path_true in Es; congruence |].
      destruct (same_path c1 u2) eqn:Es2; [| reflexivity]. apply same_path_true in Es2. exfalso.
      rewrite <- Es2 in U2c. rewrite within_refl in U2c. discriminate. }
    rewrite V. reflexivity.
  - intro x. rewrite Af12, Af21, Af2, Af1.
    destruct (same_path x g2) eqn:Xg.
    + apply same_path_true in Xg. subst x. destruct (within m2 g2 c1); exact I.
    + destruct (same_path x u2) eqn:Xu.
      * apply same_path_true in Xu. subst x. rewrite (Wi2 u2 c1 Fu2 Gu2), U2c. simpl.
        apply group_alike_layers; [| reflexivity]. intro f. rewrite Lf12, Lf2. reflexivity.
      * destruct (find_group m x) as [hx |] eqn:Fx; [| destruct (within m x c1), (within m2 x c1); exact I].
        assert (Fx' : find_group m x <> None) by congruence.
        assert (Xg' : within m x g2 = false).
        { destruct (within m x g2) eqn:E; [| reflexivity]. rewrite (empty_inside g2 x B2 Fx' E), same_path_refl in Xg. discriminate. }
        rewrite (Wi2 x c1 Fx' Xg'). destruct (within m x c1); [exact I | apply group_alike_refl].
Qed.

(* Two groups apart that are kept, in either order. *)
Lemma keeps_keeps g1 hg1 g2 hg2 v1 v2 m1 m2 m12 m21 :
  find_group m g1 = Some hg1 -> g1 <> [] -> busy m g1 = false ->
  find_group m g2 = Some hg2 -> g2 <> [] -> busy m g2 = false ->
  within m g1 g2 = false -> within m g2 g1 = false ->
  m1 = keep m g1 v1 -> m2 = keep m g2 v2 -> m12 = keep m1 g2 v2 -> m21 = keep m2 g1 v1 ->
  wf improve m1 -> wf improve m2 -> plain m1 -> plain m2 -> wf improve m12 -> wf improve m21 -> plain m12 -> plain m21 ->
  busy m1 g2 = false -> busy m2 g1 = false -> alike m12 m21.
Proof.
  intros Hg1 Ng1 B1 Hg2 Ng2 B2 A B E1 E2 E12 E21 W1 W2 P1 P2 W12 W21 P12 P21 B12 B21.
  assert (Fg1 : find_group m g1 <> None) by congruence. assert (Fg2 : find_group m g2 <> None) by congruence.
  set (u1 := up hg1). set (u2 := up hg2).
  assert (Eu1 : up_of m g1 = u1) by (unfold up_of; rewrite Hg1; reflexivity).
  assert (Eu2 : up_of m g2 = u2) by (unfold up_of; rewrite Hg2; reflexivity).
  pose proof T as (_ & _ & Ht & _).
  destruct (find_group_found m u1) as [hu1 Hu1].
  { apply find_group_some in Hg1 as Hg1'. destruct Hg1' as [Hin Hid]. apply (Ht hg1 Hin). congruence. }
  destruct (find_group_found m u2) as [hu2 Hu2].
  { apply find_group_some in Hg2 as Hg2'. destruct Hg2' as [Hin Hid]. apply (Ht hg2 Hin). congruence. }
  assert (N12 : g1 <> g2) by (intro E; subst; rewrite within_refl in A; discriminate).
  assert (G2u1 : g2 <> u1).
  { intro E. assert (within m g1 g2 = true) by (apply within_up; [exact T | assumption | assumption | right; rewrite Eu1, E; apply within_refl]). congruence. }
  assert (G1u2 : g1 <> u2).
  { intro E. assert (within m g2 g1 = true) by (apply within_up; [exact T | assumption | assumption | right; rewrite Eu2, E; apply within_refl]). congruence. }
  destruct (keep_parts m g1 v1 hg1 hu1 (wf_keepable m W) P Hg1 Ng1 Hu1 B1) as (At1 & Aw1 & Av1 & _ & _ & L1 & Lf1 & Af1). rewrite <- E1 in At1, Aw1, Av1, Af1.
  destruct (keep_parts m g2 v2 hg2 hu2 (wf_keepable m W) P Hg2 Ng2 Hu2 B2) as (At2 & Aw2 & Av2 & _ & _ & L2 & Lf2 & Af2). rewrite <- E2 in At2, Aw2, Av2, Af2.
  fold u1 in Af1. fold u2 in Af2.
  set (hn1 := Group (gid hu1) (up hu1) (kind hu1) L1 (made hg1 ++ made hu1) (main hu1) (ends hu1)) in Af1.
  set (hn2 := Group (gid hu2) (up hu2) (kind hu2) L2 (made hg2 ++ made hu2) (main hu2) (ends hu2)) in Af2.
  set (hu2' := if same_path u2 u1 then hn1 else hu2). set (hu1' := if same_path u1 u2 then hn2 else hu1).
  assert (H1g2 : find_group m1 g2 = Some hg2).
  { rewrite Af1. destruct (same_path g2 g1) eqn:E; [apply same_path_true in E; congruence |].
    destruct (same_path g2 u1) eqn:E'; [apply same_path_true in E'; congruence | assumption]. }
  assert (H2g1 : find_group m2 g1 = Some hg1).
  { rewrite Af2. destruct (same_path g1 g2) eqn:E; [apply same_path_true in E; congruence |].
    destruct (same_path g1 u2) eqn:E'; [apply same_path_true in E'; congruence | assumption]. }
  assert (H1u2 : find_group m1 (up hg2) = Some hu2').
  { fold u2. rewrite Af1. subst hu2'. destruct (same_path u2 g1) eqn:E; [apply same_path_true in E; congruence |].
    destruct (same_path u2 u1); [reflexivity | assumption]. }
  assert (H2u1 : find_group m2 (up hg1) = Some hu1').
  { fold u1. rewrite Af2. subst hu1'. destruct (same_path u1 g2) eqn:E; [apply same_path_true in E; congruence |].
    destruct (same_path u1 u2); [reflexivity | assumption]. }
  destruct (keep_parts m1 g2 v2 hg2 hu2' (wf_keepable m1 W1) P1 H1g2 Ng2 H1u2 B12) as (At12 & Aw12 & Av12 & _ & _ & L12 & Lf12 & Af12).
  destruct (keep_parts m2 g1 v1 hg1 hu1' (wf_keepable m2 W2) P2 H2g1 Ng1 H2u1 B21) as (At21 & Aw21 & Av21 & _ & _ & L21 & Lf21 & Af21).
  rewrite <- E12 in At12, Aw12, Av12, Af12. rewrite <- E21 in At21, Aw21, Av21, Af21. fold u2 in Af12. fold u1 in Af21.
  apply alike_parts; try assumption; try apply W12; try apply W21.
  - rewrite At12, At21, At1, At2, Aw1, Aw2.
    rewrite !resumed_filter.
    + rewrite !app_assoc. apply Permutation_app_tail, Permutation_app_comm.
    + intros e _ Ek. rewrite Ek. destruct (same_path g1 g2) eqn:E; [apply same_path_true in E; congruence | reflexivity].
    + intros e _ Ek. rewrite Ek. destruct (same_path g2 g1) eqn:E; [apply same_path_true in E; congruence | reflexivity].
  - rewrite Aw12, Aw21, Aw1, Aw2.
    rewrite (filter_compose _ _ (fun e => negb (same_path (fst (fst e)) g1) && negb (same_path (fst (fst e)) g2))).
    + rewrite (filter_compose _ _ (fun e => negb (same_path (fst (fst e)) g1) && negb (same_path (fst (fst e)) g2))); [reflexivity |].
      intros e _. reflexivity.
    + intros e _. apply andb_comm.
  - rewrite Av12, Av21, Av1, Av2. reflexivity.
  - assert (Dis : forall f, find (layer hg1) f = None \/ find (layer hg2) f = None).
    { intro f. destruct (find (layer hg1) f) eqn:E; [right | left; reflexivity].
      apply (layers_disjoint g1 hg1 g2 hg2 f Hg1 Ng1 Hg2 Ng2 A B). congruence. }
    intro x. rewrite Af12, Af21, Af1, Af2.
    destruct (same_path x g2) eqn:X2; destruct (same_path x g1) eqn:X1;
      try (apply same_path_true in X1; apply same_path_true in X2; congruence).
    + destruct (same_path x u1) eqn:Xu1; [apply same_path_true in X2, Xu1; congruence | exact I].
    + apply same_path_true in X1. subst x. destruct (same_path g1 u2) eqn:E; [apply same_path_true in E; congruence | exact I].
    + destruct (same_path x u2) eqn:Xu2, (same_path x u1) eqn:Xu1.
      * apply same_path_true in Xu2, Xu1. subst x. assert (Eu : u1 = u2) by congruence.
        subst hu2' hu1'. rewrite <- Eu, same_path_refl.
        assert (Ehu : hu1 = hu2) by (rewrite <- Eu in Hu2; congruence). subst hu2.
        unfold group_alike, layer_alike. simpl. repeat split; try reflexivity.
        -- intro f. rewrite Lf12, Lf21, <- Eu, same_path_refl. simpl. rewrite Lf1, Lf2. apply merged_swap. apply Dis.
        -- intro Hc. subst hn1 hn2. simpl in Hc |- *. rewrite !in_app_iff in Hc |- *. tauto.
        -- intro Hc. subst hn1 hn2. simpl in Hc |- *. rewrite !in_app_iff in Hc |- *. tauto.
      * apply same_path_true in Xu2. subst x. subst hu2'. rewrite Xu1. simpl.
        apply group_alike_layers; [| reflexivity]. intro f. rewrite Lf12, Lf2, Xu1. reflexivity.
      * apply same_path_true in Xu1. subst x. subst hu1'. rewrite Xu2. simpl.
        apply group_alike_layers; [| reflexivity]. intro f. rewrite Lf1, Lf21, Xu2. reflexivity.
      * apply opt_alike_refl.
Qed.

End Apart.


(* ------------------------------------------------------------ two groups *)

(* A settled group has no stable group inside it, so two groups with a
   step are never one inside the other. *)
Lemma settled_apart m g hk k :
  plain m -> settled m g = true -> settled m k = true -> In hk (groups m) -> gid hk = k -> k <> g -> within m k g = false.
Proof.
  intros P Sg Sk Hin Hid Ne. destruct (within m k g) eqn:E; [| reflexivity]. exfalso.
  unfold Machine.settled in Sg, Sk. apply andb_true_iff in Sg as [_ Sg]. apply andb_true_iff in Sk as [Sk _].
  rewrite forallb_forall in Sg. specialize (Sg hk Hin). rewrite Hid in Sg.
  assert (St : strictly m k g = true) by (apply strictly_iff; auto).
  rewrite St, Sk, (deferring_plain m hk P Hin) in Sg. discriminate.
Qed.

Lemma reached_all m :
  simple_decl declare -> reached m -> wf improve m /\ plain m /\ layers_home m /\ plain_shape m.
Proof.
  intros D R. split; [apply (reached_invariants improve final cells_of rule declare m R) |].
  split; [apply (reached_plain improve final cells_of rule declare laws kept m D R) |].
  split; [apply (reached_layers_home improve final cells_of rule declare m R) | apply reached_plain_shape; assumption].
Qed.

Lemma find_in_groups m g h : find_group m g = Some h -> In h (groups m) /\ gid h = g.
Proof. apply find_group_some. Qed.

(* A group's step from a reached machine, and what it reads. *)
Lemma group_step_reached m h m1 :
  simple_decl declare -> reached m -> In h (groups m) -> gid h <> [] -> group_step m (gid h) = Some m1 ->
  settled m (gid h) = true /\ find_group m (gid h) = Some h /\ m1 = apply_plan m (gid h) (said_of m (gid h) h) (plan_of m (gid h) h) /\
  reached m1.
Proof.
  intros D R Hin Nh G. destruct (reached_all m D R) as (W & P & _).
  pose proof (enabled_group improve final cells_of rule declare m h m1 Hin Nh G) as E.
  assert (Fh : find_group m (gid h) = Some h) by (apply find_group_in; [apply W | assumption]).
  rewrite (group_step_plain m (gid h) P) in G. destruct (settled m (gid h)) eqn:S; [| discriminate].
  rewrite Fh in G. injection G as <-. pose proof (reached_step m _ R E) as R1.
  rewrite plain_step_plan in R1 |- *. repeat split; try assumption; try reflexivity.
Qed.

(* The step of [k] after the step of [g] apart from it: the same plan. *)
Lemma group_after_group m g hg k hk m1 :
  simple_decl declare -> reached m -> find_group m g = Some hg -> g <> [] -> settled m g = true ->
  find_group m k = Some hk -> k <> [] -> settled m k = true ->
  within m g k = false -> within m k g = false ->
  m1 = apply_plan m g (said_of m g hg) (plan_of m g hg) -> reached m1 ->
  frame_kept m m1 k /\
  group_step m1 k = Some (apply_plan m1 k (said_of m1 k hk) (plan_of m k hk)) /\
  In (apply_plan m1 k (said_of m1 k hk) (plan_of m k hk)) (enabled m1).
Proof.
  intros D R Hg Ng Sg Hk Nk Sk A B E1 R1.
  destruct (reached_all m D R) as (W & P & L & S). destruct (reached_all m1 D R1) as (W1 & P1 & _ & S1).
  assert (Fk : find_group m k <> None) by congruence.
  assert (K1 : frame_kept m m1 k).
  { subst m1. apply (plan_frame m W P L S g hg k); try assumption; try congruence. apply plan_of_ok; assumption. }
  pose proof (frame_step m m1 k W W1 P P1 Fk K1 hk Hk Sk) as G.
  split; [assumption | split; [assumption |]].
  assert (Hk1 : find_group m1 k = Some hk) by (rewrite (frame_find_inside m m1 k K1 k (within_refl m k)); assumption).
  apply find_group_some in Hk1 as [Hin Hid].
  apply (enabled_group improve final cells_of rule declare m1 hk); [assumption | congruence | rewrite Hid; assumption].
Qed.

Lemma alike_sym m m' : alike m m' -> alike m' m.
Proof. apply (proj1 (proj2 (alike_equiv cells_of rule declare))). Qed.

Theorem diamond_groups_plain_proof m h k m1 m2 :
  simple_decl declare -> reached m -> gid h <> gid k ->
  In h (groups m) -> In k (groups m) -> gid h <> [] -> gid k <> [] ->
  group_step m (gid h) = Some m1 -> group_step m (gid k) = Some m2 -> meet improve final cells_of rule declare m1 m2.
Proof.
  intros D R Ne Hh Hk Nh Nk G1 G2.
  destruct (reached_all m D R) as (W & P & L & S).
  destruct (group_step_reached m h m1 D R Hh Nh G1) as (Sg & Fg & E1 & R1).
  destruct (group_step_reached m k m2 D R Hk Nk G2) as (Sk & Fk & E2 & R2).
  set (g := gid h) in *. set (kk := gid k) in *.
  assert (B : within m kk g = false) by (apply (settled_apart m g k kk P Sg Sk Hk eq_refl); congruence).
  assert (A : within m g kk = false) by (apply (settled_apart m kk h g P Sk Sg Hh eq_refl); congruence).
  destruct (group_after_group m g h kk k m1 D R Fg Nh Sg Fk Nk Sk A B E1 R1) as (K1 & G12 & E12).
  destruct (group_after_group m kk k g h m2 D R Fk Nk Sk Fg Nh Sg B A E2 R2) as (K2 & G21 & E21).
  set (m3 := apply_plan m1 kk (said_of m1 kk k) (plan_of m kk k)) in *.
  set (m4 := apply_plan m2 g (said_of m2 g h) (plan_of m g h)) in *.
  pose proof (reached_step m1 m3 R1 E12) as R3. pose proof (reached_step m2 m4 R2 E21) as R4.
  destruct (reached_all m1 D R1) as (W1 & P1 & _). destruct (reached_all m2 D R2) as (W2 & P2 & _).
  destruct (reached_all m3 D R3) as (W3 & P3 & _). destruct (reached_all m4 D R4) as (W4 & P4 & _).
  exists m3, m4. split; [right; exact E12 | split; [right; exact E21 |]].
  pose proof (plan_of_ok m W P g h Fg) as Og. pose proof (plan_of_ok m W P kk k Fk) as Ok.
  assert (Fg' : find_group m g <> None) by congruence. assert (Fk' : find_group m kk <> None) by congruence.
  subst m3 m4. rewrite E1 in *. rewrite E2 in *.
  destruct (plan_of m g h) as [c1 w1 r1 | v1] eqn:Pg, (plan_of m kk k) as [c2 w2 r2 | v2] eqn:Pk; simpl in Og, Ok |- *.
  - destruct Og as [Fc1 C1]. destruct Ok as [Fc2 C2].
    eapply (ends_ends m W P g kk c1 w1 r1 c2 w2 r2); try reflexivity; eassumption.
  - destruct Og as [Fc1 C1].
    assert (Bk : busy (apply_plan m g (said_of m g h) (Ends c1 w1 r1)) kk = false).
    { rewrite (frame_busy m _ kk W W1 K1). assumption. }
    simpl in Bk.
    eapply (ends_keeps m W P g kk k c1 w1 r1 v2); try reflexivity; eassumption.
  - destruct Ok as [Fc2 C2].
    assert (Bg : busy (apply_plan m kk (said_of m kk k) (Ends c2 w2 r2)) g = false).
    { rewrite (frame_busy m _ g W W2 K2). assumption. }
    simpl in Bg.
    apply alike_sym. eapply (ends_keeps m W P kk g h c2 w2 r2 v1); try reflexivity; eassumption.
  - assert (Bk : busy (apply_plan m g (said_of m g h) (Keeps v1)) kk = false) by (rewrite (frame_busy m _ kk W W1 K1); assumption).
    assert (Bg : busy (apply_plan m kk (said_of m kk k) (Keeps v2)) g = false) by (rewrite (frame_busy m _ g W W2 K2); assumption).
    simpl in Bk, Bg.
    eapply (keeps_keeps m W P L S g h kk k v1 v2); try reflexivity; eassumption.
Qed.


(* ------------------------------------------------------------ the order of a join *)

(* [b] is at least [a]: their join is [b]. *)
Definition below f a b := improve f a b = Some b.

Lemma up_refl f a : below f a a.
Proof. destruct laws as (Li & _). apply Li. Qed.

Lemma up_trans f a b c : below f a b -> below f b c -> below f a c.
Proof.
  unfold below. intros H1 H2. destruct laws as (_ & _ & La). specialize (La f a b c). rewrite H1, H2 in La. congruence.
Qed.

Lemma up_join_l f a b x : improve f a b = Some x -> below f a x.
Proof.
  unfold below. intro H. destruct laws as (Li & _ & La). specialize (La f a a b). rewrite Li, H in La. congruence.
Qed.

Lemma up_join_r f a b x : improve f a b = Some x -> below f b x.
Proof. intro H. destruct laws as (_ & Lc & _). rewrite Lc in H. apply (up_join_l f b a x H). Qed.

Lemma up_join_least f a b x c : improve f a b = Some x -> below f a c -> below f b c -> below f x c.
Proof.
  unfold below. intros H Ha Hb. destruct laws as (_ & _ & La). specialize (La f a b c). rewrite H, Hb, Ha in La. assumption.
Qed.

Lemma refuse_up f a b v : below f a b -> improve f a v = None -> improve f b v = None.
Proof.
  intros Hab Ha. destruct (improve f b v) as [y |] eqn:Hb; [| reflexivity]. exfalso.
  pose proof (up_join_l f b v y Hb) as By. pose proof (up_join_r f b v y Hb) as Vy.
  pose proof (up_trans f a b y Hab By) as Ay. destruct laws as (_ & _ & La). specialize (La f a v y).
  unfold below in Vy, Ay. rewrite Ha, Vy, Ay in La. discriminate.
Qed.

Lemma ask_up f a b v : improve f a v = Some a -> below f a b -> improve f b v = Some b.
Proof.
  intros Ha Hab. destruct laws as (_ & Lc & _). rewrite Lc in Ha |- *.
  apply (up_trans f v a b); [exact Ha | exact Hab].
Qed.

Lemma final_up f w w' : final f w = true -> below f w w' -> w' = w.
Proof. intros F U. apply (kept f w w' w' F U). Qed.

Lemma join_all_upper f vs w : join_all improve f vs = Some (Some w) -> forall v, In v vs -> below f v w.
Proof.
  revert w. induction vs as [| v vs IH]; intros w H u Hu; simpl in H; [discriminate |].
  destruct (join_all improve f vs) as [[w0 |] |] eqn:E; try discriminate.
  - destruct (improve f w0 v) as [x |] eqn:Ex; [injection H as <- | discriminate].
    destruct Hu as [<- | Hu]; [apply (up_join_r f w0 v x Ex) |].
    apply (up_trans f u w0 x); [apply (IH w0 eq_refl u Hu) | apply (up_join_l f w0 v x Ex)].
  - injection H as <-. destruct Hu as [<- | Hu]; [apply up_refl |].
    destruct vs as [| v' vs']; [contradiction | simpl in E; destruct (join_all improve f vs') as [[] |]; try discriminate;
      destruct (improve f _ v'); discriminate].
Qed.

Lemma join_all_least f vs w c : join_all improve f vs = Some (Some w) -> (forall v, In v vs -> below f v c) -> below f w c.
Proof.
  revert w. induction vs as [| v vs IH]; intros w H U; simpl in H; [discriminate |].
  destruct (join_all improve f vs) as [[w0 |] |] eqn:E; try discriminate.
  - destruct (improve f w0 v) as [x |] eqn:Ex; [injection H as <- | discriminate].
    apply (up_join_least f w0 v x c Ex); [apply IH; [reflexivity | intros; apply U; right; assumption] | apply U; left; reflexivity].
  - injection H as <-. apply U. left. reflexivity.
Qed.

(* Where a chain's values join before and after, and each value before is
   below one after, what the chain holds only grows. *)
Lemma held_grows m m2 gs f w :
  held_in improve m gs f = Some w ->
  join_all improve f (on_groups m gs f) <> None -> join_all improve f (on_groups m2 gs f) <> None ->
  (forall y a, In y gs -> find (layer_of m y) f = Some a -> exists b, find (layer_of m2 y) f = Some b /\ below f a b) ->
  exists w', held_in improve m2 gs f = Some w' /\ below f w w'.
Proof.
  intros Hw J J2 D.
  destruct (join_all improve f (on_groups m gs f)) as [o |] eqn:E; [| contradiction].
  rewrite (held_in_join_all m gs f o E) in Hw. subst o.
  destruct (join_all improve f (on_groups m2 gs f)) as [o2 |] eqn:E2; [| contradiction].
  rewrite (held_in_join_all m2 gs f o2 E2).
  assert (Dom : forall v, In v (on_groups m gs f) -> exists b, In b (on_groups m2 gs f) /\ below f v b).
  { intros v Hv. unfold on_groups in Hv. apply in_flat_map in Hv as [y [Hy Hv]].
    destruct (find (layer_of m y) f) as [a |] eqn:Ea; [| contradiction]. destruct Hv as [<- | []].
    destruct (D y a Hy Ea) as [b [Eb Ub]]. exists b. split; [| assumption].
    unfold on_groups. apply in_flat_map. exists y. rewrite Eb. split; [assumption | left; reflexivity]. }
  destruct o2 as [w' |].
  - exists w'. split; [reflexivity |]. apply (join_all_least f (on_groups m gs f) w w' E).
    intros v Hv. destruct (Dom v Hv) as [b [Hb Ub]]. apply (up_trans f v b w' Ub). apply (join_all_upper f _ w' E2). assumption.
  - exfalso. destruct (on_groups m gs f) as [| v vs] eqn:Eo; [simpl in E; discriminate |].
    destruct (Dom v (or_introl eq_refl)) as [b [Hb _]].
    destruct (on_groups m2 gs f) as [| b' bs]; [contradiction |]. simpl in E2.
    destruct (join_all improve f bs) as [[w1 |] |]; [destruct (improve f w1 b') | |]; discriminate.
Qed.


(* ------------------------------------------------------------ a task's step *)

(* What a task's step does, read off its own task: replace it, make a
   hole in its group, tell a fact there, end the body of a group, fail
   its attempt, leave its block, or open an attempt. Each reads the
   machine it is applied to only where the step's edit itself does. *)
Inductive tedit :=
  | Steps (ts : list task)
  | Makes (n : nat) (ts : list task)
  | Tells (c x : nat) (ts : list task)
  | Sets (y : list nat) (r : result) (p : list nat)
  | Fails (why : met)
  | Leaves (b : nat) (r : result)
  | Opens (body : prog) (k : result -> prog) (kd : gkind).

Definition made_more (h : group) n := Group (gid h) (up h) (kind h) (layer h) (n :: made h) (main h) (ends h).
Definition body_ended (h : group) r p := Group (gid h) (up h) (kind h) (layer h) (made h) (Some r) p.

Definition apply_tedit m i t e :=
  match e with
  | Steps ts => replace m i ts
  | Makes n ts => replace (match find_group m (group_of t) with Some h => set_group m (made_more h n) | None => m end) i ts
  | Tells c x ts => replace (tell_in m (group_of t) c x) i ts
  | Sets y r p => match find_group m y with Some h => set_group (replace m i []) (body_ended h r p) | None => replace m i [] end
  | Fails why => conflict m (group_of t) why
  | Leaves b r => keep (with_verdicts (replace m i []) ((b, r) :: verdicts (replace m i []))) (group_of t) 0
  | Opens body k kd => attempted m i t body k kd
  end.

(* Another task of [t]'s group runs, or a group is open inside it. *)
Definition answering_free m i t :=
  existsb (fun e => negb (Nat.eqb (fst e) i) && within m (group_of (snd e)) (group_of t)) (indexed (tasks m)) ||
  existsb (fun h => strictly m (gid h) (group_of t)) (groups m).

Definition tedit_ok m i t e :=
  match e with
  | Steps ts | Makes _ ts => Forall (fun u => group_of u = group_of t) ts
  | Tells c _ ts => Forall (fun u => group_of u = group_of t) ts /\ made_here m (group_of t) c = true
  | Sets y _ _ => y = group_of t
  | Fails _ => True
  | Leaves b _ => stack t = [BlockOf b] /\ answering_free m i t = false
  | Opens _ _ kd => kd <> Trial
  end.

(* What a task reads after another step is what it read before, or more. *)
Definition reads_more m m2 i i2 t :=
  kind_of m2 (group_of t) = kind_of m (group_of t) /\
  (forall y, within m (group_of t) y = true -> (find_group m2 y = None <-> find_group m y = None)) /\
  (forall c, made_here m (group_of t) c = true -> made_here m2 (group_of t) c = true) /\
  (forall c, made_here m2 (group_of t) c = true -> made_here m (group_of t) c = false ->
     exists n, fact_of_code c = Made n /\ is_hole n = true /\ made_around m (group_of t) c = false) /\
  (forall c, made_around m (group_of t) c = true -> made_around m2 (group_of t) c = true) /\
  (forall c v, made_here m (group_of t) c = true -> told_decision improve m2 (group_of t) c v = told_decision improve m (group_of t) c v) /\
  (forall f w, held m (group_of t) f = Some w -> exists w', held m2 (group_of t) f = Some w' /\ below f w w') /\
  (forall b, gone m b = true -> gone m2 b = true) /\
  (answering_free m i t = false -> answering_free m2 i2 t = false).

Lemma seen_more m m2 i i2 t f w :
  reads_more m m2 i i2 t -> seen improve m t f = Some w -> exists w', seen improve m2 t f = Some w' /\ below f w w'.
Proof.
  intros (_ & _ & _ & _ & _ & _ & Rh & Rg & _) Hs. unfold seen in Hs |- *.
  destruct (fact_of_code f) as [b n |].
  - destruct (Nat.eqb b (block_of t)) eqn:Eb; simpl in Hs |- *; [apply Rh; assumption |].
    destruct (gone m b) eqn:G; [| discriminate]. rewrite (Rg b G). apply Rh. assumption.
  - apply Rh. assumption.
Qed.

Lemma enter_rule_plain t q us k :
  simple_decl declare -> exists ts, Forall (fun u => group_of u = group_of t) ts /\
  forall m i, enter_rule rule declare m i t q us k = replace m i ts.
Proof.
  intros [Da _]. unfold enter_rule. destruct (view_of (scope_of t) us) as [v |].
  - destruct (find (open_of t) (key_of q v)) as [[a |] |].
    + eexists. split; [| intros; reflexivity]. repeat constructor.
    + eexists. split; [| intros; reflexivity]. repeat constructor.
    + rewrite (Da q). eexists. split; [| intros; reflexivity]. repeat constructor.
  - eexists. split; [| intros; reflexivity]. repeat constructor.
Qed.

Lemma round_kept_ordinary m h r p : plain m -> In h (groups m) -> round_kept declare (body_ended h r p) = false.
Proof.
  intros P Hin. pose proof (ordinary_in m h P Hin) as O. unfold round_kept, body_ended. simpl. destruct (kind h); try contradiction; reflexivity.
Qed.

(* A task's step is an edit read off the task; where the task reads the
   same or more after another step, the same edit is its step there. *)
Lemma task_replay m m2 i i2 t m1 :
  simple_decl declare -> wf improve m -> plain m -> plain m2 -> plain_shape m ->
  nth_error (tasks m) i = Some t -> nth_error (tasks m2) i2 = Some t ->
  reads_more m m2 i i2 t -> step_task m i t = Some m1 ->
  exists e, m1 = apply_tedit m i t e /\ step_task m2 i2 t = Some (apply_tedit m2 i2 t e) /\ tedit_ok m i t e.
Proof.
  intros D W P P2 S Hi Hi2 RM St.
  pose proof RM as (Rk & Rf & Rmh & Rmh' & Rma & Rtd & Rh & Rg & Ra).
  assert (Hin : In t (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Stg : stage_of t = 0) by (destruct P as (_ & _ & _ & Ps & _); apply Ps; assumption).
  destruct D as [Da Ds].
  unfold Machine.step_task in St |- *. cbv zeta in St |- *.
  destruct (prog_of t) as [r | q k | f v k | q us a k | pt body k | body k] eqn:Ep.
  - (* Ret *)
    unfold back_to in St |- *.
    destruct (stack t) as [| fr rest] eqn:Es.
    + injection St as <-. exists (Steps []). repeat split; constructor.
    + destruct fr as [k q sc fo op pl st | y | q a | b].
      * destruct q; injection St as <-; eexists (Steps [_]); repeat split; repeat constructor.
      * destruct (find_group m y) as [hy |] eqn:Ey.
        -- assert (Hyin : In hy (groups m)) by (apply find_group_some in Ey; apply Ey).
           assert (Fy2 : find_group m2 y <> None).
           { intro E. apply Rf in E; [congruence |]. destruct S as (_ & _ & S3 & _). rewrite (S3 t y rest Hin Es). apply within_refl. }
           destruct (find_group_found m2 y Fy2) as [hy2 Ey2]. rewrite Ey2.
           assert (Hy2in : In hy2 (groups m2)) by (apply find_group_some in Ey2; apply Ey2).
           change (Group (gid hy) (up hy) (kind hy) (layer hy) (made hy) (Some r) (place_of t)) with (body_ended hy r (place_of t)) in St.
           change (Group (gid hy2) (up hy2) (kind hy2) (layer hy2) (made hy2) (Some r) (place_of t)) with (body_ended hy2 r (place_of t)).
           rewrite (round_kept_ordinary m hy r _ P Hyin) in St. rewrite (round_kept_ordinary m2 hy2 r _ P2 Hy2in).
           exists (Sets y r (place_of t)). simpl. rewrite Ey, Ey2.
           split; [destruct r; injection St as <-; reflexivity |]. split; [destruct r; reflexivity |]. simpl. destruct S as (_ & _ & S3 & _). symmetry. apply (S3 t y rest Hin Es).
        -- assert (Ey2 : find_group m2 y = None).
           { apply Rf; [| assumption]. destruct S as (_ & _ & S3 & _). rewrite (S3 t y rest Hin Es). apply within_refl. }
           rewrite Ey2. injection St as <-. exists (Steps []). repeat split; constructor.
      * destruct (agrees declare q a r).
        -- injection St as <-. exists (Steps []). repeat split; constructor.
        -- injection St as <-. exists (Fails (Unmet q a)). repeat split.
      * destruct S as (_ & _ & _ & _ & _ & _ & S9). pose proof (S9 t b rest Hin Es) as E0. subst rest.
        pose proof P as (Pi & _). pose proof P2 as (Pi2 & _). rewrite Pi in St. rewrite Pi2.
        cbn [existsb] in St |- *. rewrite orb_false_r in St |- *.
        destruct (answering_free m i t) eqn:Af.
        { unfold answering_free in Af. rewrite Af in St. discriminate. }
        pose proof Af as Af'. unfold answering_free in Af'. rewrite Af' in St.
        injection St as <-. exists (Leaves b r).
        assert (Af2 : answering_free m2 i2 t = false) by (apply Ra; reflexivity).
        pose proof Af2 as Af2'. unfold answering_free in Af2'. rewrite Af2'.
        split; [reflexivity | split; [reflexivity | simpl; split; assumption]].
  - (* Ask *)
    destruct q as [f v | f | q us | | l | l | l | sl | kd].
    + destruct (seen improve m t (fact_code f)) as [w |] eqn:Es; [| discriminate].
      destruct (at_least improve (fact_code f) v w) eqn:Ea; [| discriminate]. injection St as <-.
      destruct (seen_more m m2 i i2 t (fact_code f) w RM Es) as [w' [Es2 U]]. rewrite Es2.
      assert (Ea2 : at_least improve (fact_code f) v w' = true).
      { apply (proj2 (at_least_reads_up improve _ _ _)). apply (proj1 (at_least_reads_up improve _ _ _)) in Ea.
        exact (up_trans _ v w w' Ea U). }
      rewrite Ea2. exists (Steps [stays t (k (Ok 0))]). repeat split; repeat constructor.
    + destruct (seen improve m t (fact_code f)) as [w |] eqn:Es; [| discriminate].
      destruct (final (fact_code f) w) eqn:Ef; [| discriminate]. injection St as <-.
      destruct (seen_more m m2 i i2 t (fact_code f) w RM Es) as [w' [Es2 U]]. rewrite Es2.
      rewrite (final_up _ w w' Ef U), Ef. exists (Steps [stays t (k (Ok w))]). repeat split; repeat constructor.
    + rewrite (Ds q) in St |- *. simpl in St |- *.
      destruct (enter_rule_plain t q us k (conj Da Ds)) as [ts [Fts Er]]. rewrite Er in St |- *.
      injection St as <-. exists (Steps ts). repeat split; assumption.
    + injection St as <-. exists (Steps [stays t (k (reading t Depth))]). repeat split; repeat constructor.
    + injection St as <-. eexists (Steps [_]). repeat split; repeat constructor.
    + injection St as <-. eexists (Steps [_]). repeat split; repeat constructor.
    + injection St as <-. eexists (Steps [_]). repeat split; repeat constructor.
    + injection St as <-. eexists (Steps [_]). repeat split; repeat constructor.
    + destruct kd.
      * destruct (find_group m (group_of t)) as [h |] eqn:Eh.
        -- assert (Fh2 : find_group m2 (group_of t) <> None) by (intro E; apply Rf in E; [congruence | apply within_refl]).
           destruct (find_group_found m2 _ Fh2) as [h2 Eh2]. rewrite Eh2.
           injection St as <-. exists (Makes (cell_name Hole (map fst (open_of t)) (place_of t)) [goes_on t (k (Ok (cell_name Hole (map fst (open_of t)) (place_of t))))]).
           simpl. rewrite Eh, Eh2. repeat split; repeat constructor.
        -- assert (Eh2 : find_group m2 (group_of t) = None) by (apply Rf; [apply within_refl | assumption]).
           rewrite Eh2. injection St as <-. eexists (Steps [_]). repeat split; repeat constructor.
      * injection St as <-. eexists (Steps [_]). repeat split; repeat constructor.
  - (* Tell *)
    destruct (holds_no_hole cells_of f v) eqn:Hn; simpl in St |- *.
    + destruct (made_here m (group_of t) (fact_code f)) eqn:Mh.
      * rewrite (Rmh _ Mh). rewrite told_in_decision in St |- *. rewrite (Rtd _ v Mh).
        destruct (told_decision improve m (group_of t) (fact_code f) v) as [[x |] |] eqn:Td; injection St as <-.
        -- exists (Tells (fact_code f) x [stays t k]). repeat split; repeat constructor. assumption.
        -- exists (Steps [stays t k]). repeat split; repeat constructor.
        -- exists (Fails (Clash (fact_code f) v)). repeat split.
      * assert (Mh2 : made_here m2 (group_of t) (fact_code f) = false).
        { destruct (made_here m2 (group_of t) (fact_code f)) eqn:E2; [| reflexivity].
          destruct (Rmh' _ E2 Mh) as (n & En & Hh & Ma). exfalso. rewrite fact_of_code_fact in En. subst f.
          cbn beta iota in St. rewrite Hh in St. cbn [negb orb] in St. rewrite Ma in St. cbn [negb] in St. discriminate. }
        rewrite Mh2.
        assert (Ib : is_block m2 (frame_of m2 (group_of t)) = is_block m (frame_of m (group_of t))).
        { rewrite (frame_of_plain m2 _ P2), (frame_of_plain m _ P). unfold is_block. rewrite Rk. reflexivity. }
        rewrite Ib.
        destruct (negb (match f with Owned b _ => Nat.eqb b (block_of t) | Made c => is_hole c end) ||
                  match f with Owned _ _ => is_block m (frame_of m (group_of t)) | Made _ => false end) eqn:Ow.
        -- injection St as <-. exists (Fails (Clash (fact_code f) v)). repeat split.
        -- destruct (made_around m (group_of t) (fact_code f)) eqn:Ma; simpl in St; [| discriminate].
           rewrite (Rma _ Ma). simpl.
           destruct (held m (group_of t) (fact_code f)) as [w |] eqn:Hw; [| discriminate].
           destruct (Rh _ w Hw) as [w' [Hw2 U]]. rewrite Hw2.
           destruct (improve (fact_code f) w v) as [u |] eqn:Iv.
           ++ destruct (Nat.eqb u w) eqn:Ew; [| discriminate]. apply Nat.eqb_eq in Ew. subst u.
              rewrite (ask_up _ w w' v Iv U), Nat.eqb_refl. injection St as <-.
              exists (Steps [stays t k]). repeat split; repeat constructor.
           ++ rewrite (refuse_up _ w w' v U Iv). injection St as <-. exists (Fails (Clash (fact_code f) v)). repeat split.
    + injection St as <-. exists (Fails (Clash (fact_code f) v)). repeat split.
  - (* Check *)
    rewrite (Ds q) in St |- *. simpl in St |- *. injection St as <-. eexists (Steps [_; _]). repeat split; repeat constructor.
  - (* Put *)
    destruct (entered_put t pt) as [[sc fo] |]; injection St as <-; eexists (Steps [_]); repeat split; repeat constructor.
  - (* Attempt *)
    rewrite Stg in St |- *. simpl in St |- *.
    assert (Ib : is_block m2 (frame_of m2 (group_of t)) = is_block m (frame_of m (group_of t))).
    { rewrite (frame_of_plain m2 _ P2), (frame_of_plain m _ P). unfold is_block. rewrite Rk. reflexivity. }
    rewrite Ib. injection St as <-.
    eexists (Opens body k _). split; [reflexivity | split; [reflexivity |]]. simpl.
    destruct (_ && _ && _); discriminate.
Qed.


(* ------------------------------------------------------------ a task beside a group's step *)

Lemma without_after m m2 i i2 t (R : list task) Q :
  nth_error (tasks m) i = Some t -> nth_error (tasks m2) i2 = Some t ->
  tasks m2 = R ++ filter Q (tasks m) -> Q t = true ->
  Permutation (without i2 (tasks m2)) (R ++ filter Q (without i (tasks m))).
Proof.
  intros Hi Hi2 Et Qt.
  apply (Permutation_cons_inv (a := t)). eapply Permutation_trans; [apply Permutation_sym, without_perm; assumption |].
  rewrite Et. eapply Permutation_trans; [apply Permutation_app_head, Permutation_filter, (without_perm _ i t Hi) |].
  simpl. rewrite Qt. apply Permutation_sym, Permutation_middle.
Qed.

Lemma others_after m m2 i i2 t (R : list task) Q (P P2 : task -> bool) :
  nth_error (tasks m) i = Some t -> nth_error (tasks m2) i2 = Some t ->
  tasks m2 = R ++ filter Q (tasks m) -> Q t = true ->
  (forall u, In u R -> P2 u = false) -> (forall u, In u (tasks m) -> Q u = true -> P2 u = P u) ->
  existsb P (without i (tasks m)) = false -> existsb P2 (without i2 (tasks m2)) = false.
Proof.
  intros Hi Hi2 Et Qt HR HQ E.
  assert (Pm : Permutation (without i2 (tasks m2)) (R ++ filter Q (without i (tasks m)))).
  { apply (Permutation_cons_inv (a := t)). eapply Permutation_trans; [apply Permutation_sym, without_perm; assumption |].
    rewrite Et. eapply Permutation_trans; [apply Permutation_app_head, Permutation_filter, (without_perm _ i t Hi) |].
    simpl. rewrite Qt. apply Permutation_sym, Permutation_middle. }
  rewrite (existsb_perm _ _ _ Pm), existsb_app.
  apply orb_false_iff. split.
  - destruct (existsb P2 R) eqn:E1; [| reflexivity]. apply existsb_exists in E1 as [u [Hu Pu]]. rewrite HR in Pu; [discriminate | assumption].
  - destruct (existsb P2 (filter Q (without i (tasks m)))) eqn:E1; [| reflexivity].
    apply existsb_exists in E1 as [u [Hu Pu]]. apply filter_In in Hu as [Hu Qu].
    rewrite (HQ u (in_without_in _ _ _ Hu) Qu) in Pu. rewrite <- E. symmetry. apply existsb_exists. exists u. auto.
Qed.

Lemma held_same m m2 x f :
  plain m -> plain m2 ->
  chain m2 x = chain m x -> (forall y, In y (chain m x) -> find (layer_of m2 y) f = find (layer_of m y) f) ->
  held m2 x f = held m x f.
Proof. intros Pm Pm2 C L. rewrite (held_plain improve final cells_of rule declare m2 x f Pm2), (held_plain improve final cells_of rule declare m x f Pm), C. apply held_in_layers. assumption. Qed.

Lemma told_decision_same m m2 x c v :
  plain m -> plain m2 -> chain m2 x = chain m x -> (forall y, In y (chain m x) -> find (layer_of m2 y) c = find (layer_of m y) c) ->
  told_decision improve m2 x c v = told_decision improve m x c v.
Proof.
  intros P P2 C L. unfold told_decision. rewrite (upto_round_plain m2 _ P2), (upto_round_plain m _ P), C.
  rewrite (held_in_layers m m2 _ c L). rewrite (L x) by apply chain_head. reflexivity.
Qed.

Section Beside.
Variables (m : machine) (t : task) (i : nat).
Hypotheses (D : simple_decl declare) (R : reached m) (Hi : nth_error (tasks m) i = Some t).

(* A group's plan that ends a group inside it leaves a task outside it to
   read the same. *)
Lemma ends_reads g c w r sa m2 :
  find_group m g <> None -> g <> [] -> find_group m c <> None -> within m c g = true ->
  within m (group_of t) g = false -> m2 = ended (with_said m sa) c w r -> wf improve m2 -> plain m2 ->
  exists i2, nth_error (tasks m2) i2 = Some t /\ reads_more m m2 i i2 t.
Proof.
  intros Fg Ng Fc Cg Xg E2 W2 P2. unfold reads_more, answering_free. set (x := group_of t) in *.
  destruct (reached_all m D R) as (W & P & L & S). pose proof W as (T & Nm & _).
  pose proof P as (_ & Px & _).
  destruct (ended_said_parts m sa c w r Px) as (At & Aw & Af & Av & _). rewrite <- E2 in At, Aw, Af, Av.
  assert (Hin : In t (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Fx : find_group m x <> None) by (apply (in_groups_task m W); assumption).
  assert (Xc : within m x c = false).
  { destruct (within m x c) eqn:E; [| reflexivity]. rewrite <- Xg. symmetry. apply (within_trans m x c g T Fx E Cg). }
  assert (Out : forall y, within m x y = true -> within m y c = false).
  { intros y Hy. destruct (within m y c) eqn:E; [| reflexivity]. rewrite <- Xc. symmetry. apply (within_trans m x y c T Fx Hy E). }
  assert (Fs : forall y, within m x y = true -> find_group m2 y = find_group m y) by (intros y Hy; rewrite Af, (Out y Hy); reflexivity).
  assert (Ch : chain m2 x = chain m x) by (apply (chain_ends m m2 c x T (proj1 W2) Af Fx Xc)).
  assert (Fs' : forall y, In y (chain m x) -> find_group m2 y = find_group m y) by (intros y Hy; apply Fs; apply within_chain; assumption).
  assert (Ht2 : In t (tasks m2)) by (rewrite At; apply in_or_app; right; apply filter_In; split; [assumption | change (negb (within m x c) = true); rewrite Xc; reflexivity]).
  apply In_nth_error in Ht2 as [i2 Hi2]. exists i2. split; [assumption |].
  assert (Mh : forall f, made_here m2 x f = made_here m x f).
  { intro f. unfold made_here. rewrite (frame_of_plain m2 x P2), (frame_of_plain m x P), (to_frame_plain m2 x P2), (to_frame_plain m x P).
    cbn [existsb]. unfold kind_of, made_of. rewrite (Fs x (within_refl m x)). reflexivity. }
  assert (Ma : forall f, made_around m2 x f = made_around m x f).
  { intro f. unfold made_around. destruct (fact_of_code f); [reflexivity |]. rewrite Ch. apply existsb_ext_in. intros y Hy.
    unfold made_of. rewrite (Fs' y Hy). reflexivity. }
  assert (Ly : forall f y, In y (chain m x) -> find (layer_of m2 y) f = find (layer_of m y) f)
    by (intros f y Hy; unfold layer_of; rewrite (Fs' y Hy); reflexivity).
  split; [unfold kind_of; rewrite (Fs x (within_refl m x)); reflexivity |].
  split; [intros y Hy; rewrite (Fs y Hy); reflexivity |].
  split; [intros f H; rewrite Mh; assumption |].
  split; [intros f H1 H2; rewrite Mh in H1; congruence |].
  split; [intros f H; rewrite Ma; assumption |].
  split; [intros f v _; apply (told_decision_same m m2 x f v P P2 Ch (Ly f)) |].
  split; [intros f w0 H; exists w0; split; [rewrite (held_same m m2 x f P P2 Ch (Ly f)); assumption | apply up_refl] |].
  split; [intros b G; unfold gone; rewrite Av; apply gone_more; assumption |].
  intro A. apply orb_false_iff in A as [A1 A2]. apply orb_false_iff. split.
  - rewrite (existsb_other_index (fun u => within m (group_of u) x) (tasks m) i) in A1.
    rewrite (existsb_other_index (fun u => within m2 (group_of u) x) (tasks m2) i2).
    apply (others_after m m2 i i2 t _ (fun u => negb (within m (group_of u) c)) (fun u => within m (group_of u) x) _ Hi Hi2 At);
      [change (negb (within m x c) = true); rewrite Xc; reflexivity | | | assumption].
    + intros u Hu. destruct (find_group_found m c Fc) as [hc Hc].
      rewrite (resumed_group m W _ c hc r None u Hc (fun e He => He) Hu).
      assert (Nc : c <> []) by (apply (group_ne_root m W g Fg Ng c Cg)).
      assert (U : up hc = up_of m c) by (unfold up_of; rewrite Hc; reflexivity). rewrite U.
      assert (Fu : find_group m (up_of m c) <> None) by (apply (chain_found m c T Fc); rewrite (chain_up m c T Fc Nc); right; apply chain_head).
      unfold within at 1. rewrite (chain_ends m m2 c _ T (proj1 W2) Af Fu (up_not_within m c T Fc Nc)). fold (within m (up_of m c) x).
      destruct (within m (up_of m c) x) eqn:E; [| reflexivity]. exfalso.
      assert (Cx : within m c x = true) by (apply within_up; auto).
      assert (Nxc : c <> x) by (intro E0; subst; rewrite within_refl in Xc; discriminate).
      destruct (find_group_found m c Fc) as [hc' Hc']. apply find_group_some in Hc' as [Hin' Hid'].
      assert (strictly m (gid hc') x = true) by (apply strictly_iff; rewrite Hid'; auto).
      assert (Ex : existsb (fun h => strictly m (gid h) x) (groups m) = true) by (apply existsb_exists; exists hc'; auto). congruence.
    + intros u Hu Qu. apply negb_true_iff in Qu. assert (Fu : find_group m (group_of u) <> None) by (apply (in_groups_task m W); assumption).
      unfold within at 1. rewrite (chain_ends m m2 c _ T (proj1 W2) Af Fu Qu). reflexivity.
  - destruct (existsb _ (groups m2)) eqn:E; [| reflexivity]. exfalso.
    apply existsb_exists in E as [h [Hh Eh]]. apply strictly_iff in Eh as [Wh Nh].
    assert (Fh2 : find_group m2 (gid h) = Some h) by (apply find_group_in; [apply W2 | assumption]).
    rewrite Af in Fh2. destruct (within m (gid h) c) eqn:Hc; [discriminate |].
    apply find_group_some in Fh2 as [Hh0 _].
    assert (Fh : find_group m (gid h) <> None) by (apply group_found; assumption).
    unfold within in Wh. rewrite (chain_ends m m2 c _ T (proj1 W2) Af Fh Hc) in Wh. fold (within m (gid h) x) in Wh.
    assert (strictly m (gid h) x = true) by (apply strictly_iff; auto).
    assert (Ex : existsb (fun h => strictly m (gid h) x) (groups m) = true) by (apply existsb_exists; exists h; auto). congruence.
Qed.

(* A fact a task tells in its group is not one a group outside it holds. *)
Lemma made_here_not_layer g hg f :
  find_group m g = Some hg -> g <> [] -> within m (group_of t) g = false ->
  made_here m (group_of t) f = true -> find (layer hg) f = None.
Proof.
  intros Hg Ng Xg M. destruct (reached_all m D R) as (W & P & L & S). pose proof W as (T & Nm & One & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [Tries Blocks] & _).
  destruct (find (layer hg) f) as [v |] eqn:Ev; [exfalso | reflexivity].
  apply find_group_some in Hg as Hg'. destruct Hg' as [Hgin Hid].
  pose proof (L hg f v Hgin ltac:(congruence) Ev) as Mg. rewrite Hid, (frame_of_plain m g P) in Mg.
  assert (Hin : In t (tasks m)) by (eapply nth_error_In; eassumption).
  destruct (find_group_found m (group_of t) (in_groups_task m W t Hin)) as [hx Hx].
  pose proof Hx as Hx'. apply find_group_some in Hx' as [Hxin Hxid].
  unfold made_here in M. rewrite (frame_of_plain m _ P), (to_frame_plain m _ P) in M. cbn [existsb] in M.
  destruct (fact_of_code f) as [b n | c] eqn:E.
  - unfold kind_of in M. rewrite Hx in M. destruct (kind hx) as [| | b' | | |] eqn:Kx; try discriminate.
    apply Nat.eqb_eq in M. subst b'.
    destruct (made_inside_owned m g f b n E Mg) as (h2 & Hin2 & W2 & K2).
    assert (F2 : find_group m (gid h2) <> None) by (apply group_found; assumption).
    destruct K2 as [K2 | [q [K2 E2]]].
    + assert (hx = h2) by (apply (unique_kind (groups m) (fun h => match kind h with Try b => [b] | _ => [] end) b); try assumption;
                           [rewrite Kx | rewrite K2]; reflexivity).
      subst h2. rewrite Hxid in W2. congruence.
    + destruct S as (_ & _ & _ & _ & _ & St & _). destruct (St hx b Hxin Kx) as (hb & q' & Hb & Kb & Eb & Wb).
      assert (q' = q) by (apply key_of_inj; congruence). subst q'.
      assert (hb = h2) by (apply (unique_kind (groups m) (fun h => match kind h with Block q => [q] | _ => [] end) q); try assumption;
                           [rewrite Kb | rewrite K2]; reflexivity).
      subst h2. rewrite Hxid in Wb. assert (within m (group_of t) g = true) by (apply (within_trans m _ (gid hb) g T (in_groups_task m W t Hin) Wb W2)).
      congruence.
  - unfold made_of in M. rewrite Hx, orb_false_r in M. apply existsb_eqb_in in M.
    destruct (made_inside_made m g f c E Mg) as (h2 & Hin2 & W2 & C2).
    pose proof (One c hx h2 Hxin Hin2 M C2) as Eh. rewrite <- Eh, Hxid in W2. congruence.
Qed.

(* A group kept, with nothing inside it, leaves a task outside it to read
   the same or more. *)
Lemma keeps_reads g hg v m2 :
  find_group m g = Some hg -> g <> [] -> busy m g = false ->
  within m (group_of t) g = false -> m2 = keep m g v -> wf improve m2 -> plain m2 ->
  exists i2, nth_error (tasks m2) i2 = Some t /\ reads_more m m2 i i2 t.
Proof.
  intros Hg Ng B Xg E2 W2 P2.
  destruct (reached_all m D R) as (W & P & L & S). pose proof W as (T & Nm & One & _).
  assert (Fg : find_group m g <> None) by congruence.
  set (u := up hg).
  assert (Eu : up_of m g = u) by (unfold up_of; rewrite Hg; reflexivity).
  destruct (find_group_found m u) as [hu Hu].
  { pose proof T as (_ & _ & Ht & _). apply find_group_some in Hg as Hg'. destruct Hg' as [Hgin Hid]. apply (Ht hg Hgin). congruence. }
  destruct (keep_parts m g v hg hu (wf_keepable m W) P Hg Ng Hu B) as (At & Aw & Av & _ & _ & Lk & Lf & Af). rewrite <- E2 in At, Aw, Av, Af.
  fold u in Af.
  set (hn := Group (gid hu) (up hu) (kind hu) Lk (made hg ++ made hu) (main hu) (ends hu)) in Af.
  unfold reads_more, answering_free. set (x := group_of t) in *.
  assert (Hin : In t (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Fx : find_group m x <> None) by (apply (in_groups_task m W); assumption).
  assert (Ch : chain m2 x = chain m x) by (apply (chain_keeps m m2 g u hu hn x T (proj1 W2) Hu eq_refl Af Fx Xg)).
  assert (Ng' : forall y, In y (chain m x) -> y <> g).
  { intros y Hy E. subst y. assert (within m x g = true) by (apply within_chain; assumption). congruence. }
  assert (Fo : forall y, y <> g -> y <> u -> find_group m2 y = find_group m y).
  { intros y N1 N2. rewrite Af. destruct (same_path y g) eqn:E; [apply same_path_true in E; contradiction |].
    destruct (same_path y u) eqn:E'; [apply same_path_true in E'; contradiction | reflexivity]. }
  assert (Fu2 : find_group m2 u = Some hn).
  { rewrite Af. destruct (same_path u g) eqn:E; [| rewrite same_path_refl; reflexivity].
    apply same_path_true in E. exfalso. rewrite <- Eu in E. pose proof (up_not_within m g T Fg Ng) as U. rewrite E, within_refl in U. discriminate. }
  assert (Kd : forall y, y <> g -> kind_of m2 y = kind_of m y).
  { intros y Ny. unfold kind_of. destruct (list_eq_dec Nat.eq_dec y u) as [-> | Nu]; [rewrite Fu2, Hu; reflexivity | rewrite (Fo y Ny Nu); reflexivity]. }
  assert (Md : forall y c, y <> g -> In c (made_of m2 y) <-> In c (made_of m y) \/ (y = u /\ In c (made hg))).
  { intros y c Ny. unfold made_of. destruct (list_eq_dec Nat.eq_dec y u) as [-> | Nu].
    - rewrite Fu2, Hu. simpl. rewrite in_app_iff. tauto.
    - rewrite (Fo y Ny Nu). split; [left; assumption | intros [H | [H _]]; [assumption | contradiction]]. }
  assert (Nxg : x <> g) by (apply Ng'; apply chain_head).
  assert (Ht2 : In t (tasks m2)) by (rewrite At; apply in_or_app; right; assumption).
  apply In_nth_error in Ht2 as [i2 Hi2]. exists i2. split; [assumption |].
  assert (Mh : forall f, made_here m x f = true -> made_here m2 x f = true).
  { intros f H. unfold made_here in H |- *. rewrite (frame_of_plain m2 x P2), (to_frame_plain m2 x P2), (Kd x Nxg).
    rewrite (frame_of_plain m x P), (to_frame_plain m x P) in H. destruct (fact_of_code f) as [b n | c]; [assumption |].
    cbn [existsb] in H |- *. rewrite orb_false_r in H |- *. apply existsb_eqb_in in H. apply existsb_eqb_in. apply (Md x c Nxg). left. assumption. }
  split; [apply Kd; assumption |].
  split.
  { intros y Hy. assert (Ny : y <> g) by (apply Ng'; apply within_chain; assumption).
    destruct (list_eq_dec Nat.eq_dec y u) as [-> | Nu]; [rewrite Fu2, Hu; split; discriminate | rewrite (Fo y Ny Nu); reflexivity]. }
  split; [exact Mh |].
  split.
  { intros f H1 H2. unfold made_here in H1, H2. rewrite (frame_of_plain m2 x P2), (to_frame_plain m2 x P2), (Kd x Nxg) in H1.
    rewrite (frame_of_plain m x P), (to_frame_plain m x P) in H2. destruct (fact_of_code f) as [b n | c] eqn:Ef; [congruence |].
    cbn [existsb] in H1, H2. rewrite orb_false_r in H1, H2. apply existsb_eqb_in in H1.
    apply (Md x c Nxg) in H1 as [H1 | [Exu Hc]]; [apply existsb_eqb_in in H1; congruence |].
    exists c. split; [reflexivity |]. apply find_group_some in Hg as Hg'. destruct Hg' as [Hgin Hid].
    split; [destruct S as (S1 & _); apply (S1 hg c Hgin Hc) |].
    unfold made_around. rewrite Ef. destruct (existsb _ (chain m x)) eqn:E; [| reflexivity]. exfalso.
    apply existsb_exists in E as [y [Hy Ey]]. apply existsb_eqb_in in Ey. unfold made_of in Ey.
    destruct (find_group m y) as [hy |] eqn:Ehy; [| contradiction]. apply find_group_some in Ehy as [Hyin Hyid].
    pose proof (One c hg hy Hgin Hyin Hc Ey) as Eh. apply (Ng' y Hy). congruence. }
  split.
  { intros f H. unfold made_around in H |- *. destruct (fact_of_code f) as [| c]; [reflexivity |]. rewrite Ch.
    apply existsb_exists in H as [y [Hy Ey]]. apply existsb_exists. exists y. split; [assumption |].
    apply existsb_eqb_in in Ey. apply existsb_eqb_in. apply (Md y c (Ng' y Hy)). left. assumption. }
  assert (Lo : forall f y, In y (chain m x) -> find (layer hg) f = None -> find (layer_of m2 y) f = find (layer_of m y) f).
  { intros f y Hy N. unfold layer_of. destruct (list_eq_dec Nat.eq_dec y u) as [-> | Nu].
    - rewrite Fu2, Hu. simpl. rewrite Lf, N. reflexivity.
    - rewrite (Fo y (Ng' y Hy) Nu). reflexivity. }
  split.
  { intros f w0 H. apply (told_decision_same m m2 x f w0 P P2 Ch). intros y Hy. apply Lo; [assumption |].
    apply (made_here_not_layer g hg f Hg Ng Xg H). }
  split.
  { intros f w0 H. pose proof W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C).
    pose proof W2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C2).
    rewrite (held_plain improve final cells_of rule declare m x f P) in H. rewrite (held_plain improve final cells_of rule declare m2 x f P2), Ch.
    apply (held_grows m m2 (chain m x) f w0 H).
    - specialize (C x f). rewrite (upto_round_plain m _ P) in C. assumption.
    - specialize (C2 x f). rewrite (upto_round_plain m2 _ P2), Ch in C2. assumption.
    - intros y a Hy Ha. destruct (list_eq_dec Nat.eq_dec y u) as [-> | Nu].
      + unfold layer_of in Ha |- *. rewrite Fu2. rewrite Hu in Ha. simpl. rewrite Lf, Ha.
        destruct (find (layer hg) f) as [ev |] eqn:Eev; simpl; [| exists a; split; [reflexivity | apply up_refl]].
        destruct (keep_joins_well m g hg hu f ev (wf_keepable m W) P Hg Ng Hu Eev) as [_ J2]. rewrite Ha in J2.
        destruct (improve f a ev) as [b |] eqn:Eb; [| contradiction]. exists b. split; [reflexivity | apply (up_join_l f a ev b Eb)].
      + unfold layer_of in Ha |- *. rewrite (Fo y (Ng' y Hy) Nu). exists a. split; [assumption | apply up_refl]. }
  split; [intros b G; unfold gone; rewrite Av; assumption |].
  intro A. apply orb_false_iff in A as [A1 A2]. apply orb_false_iff.
  assert (Ux : within m u x = false).
  { destruct (within m u x) eqn:E; [| reflexivity]. exfalso.
    assert (Gx : within m g x = true) by (apply within_up; [exact T | assumption | assumption | right; rewrite Eu; assumption]).
    apply find_group_some in Hg as Hg'. destruct Hg' as [Hgin Hid].
    assert (strictly m (gid hg) x = true) by (apply strictly_iff; rewrite Hid; split; [assumption | intro E0; apply Nxg; symmetry; assumption]).
    assert (Ex : existsb (fun h => strictly m (gid h) x) (groups m) = true) by (apply existsb_exists; exists hg; auto). congruence. }
  assert (Fu : find_group m u <> None) by congruence.
  assert (Ug : within m u g = false) by (rewrite <- Eu; apply up_not_within; assumption).
  split.
  - rewrite (existsb_other_index (fun w => within m (group_of w) x) (tasks m) i) in A1.
    rewrite (existsb_other_index (fun w => within m2 (group_of w) x) (tasks m2) i2).
    apply (others_after m m2 i i2 t (resumed (awaiting m) g (Ok v) (keep_at hg)) (fun _ => true) (fun w => within m (group_of w) x) _ Hi Hi2);
      [rewrite At, filter_all; [reflexivity | intros; reflexivity] | reflexivity | | | assumption].
    + intros w Hw. rewrite (resumed_group m W _ g hg (Ok v) _ w Hg (fun e He => He) Hw). fold u.
      unfold within at 1. rewrite (chain_keeps m m2 g u hu hn u T (proj1 W2) Hu eq_refl Af Fu Ug). fold (within m u x). assumption.
    + intros w Hw _. assert (Fw : find_group m (group_of w) <> None) by (apply (in_groups_task m W); assumption).
      destruct (busy_false m g B) as [Bt _]. unfold within at 1. rewrite (chain_keeps m m2 g u hu hn _ T (proj1 W2) Hu eq_refl Af Fw (Bt w Hw)). reflexivity.
  - destruct (existsb _ (groups m2)) eqn:E; [| reflexivity]. exfalso.
    apply existsb_exists in E as [h [Hh Eh]]. apply strictly_iff in Eh as [Wh Nh].
    assert (Fh2 : find_group m2 (gid h) = Some h) by (apply find_group_in; [apply W2 | assumption]).
    assert (Nhg : gid h <> g) by (intro E0; rewrite Af, E0, same_path_refl in Fh2; discriminate).
    destruct (list_eq_dec Nat.eq_dec (gid h) u) as [Ehu | Nhu].
    + rewrite Ehu in Wh. unfold within in Wh. rewrite (chain_keeps m m2 g u hu hn u T (proj1 W2) Hu eq_refl Af Fu Ug) in Wh.
      fold (within m u x) in Wh. congruence.
    + rewrite (Fo _ Nhg Nhu) in Fh2. apply find_group_some in Fh2 as [Hh0 _].
      assert (Fh : find_group m (gid h) <> None) by (apply group_found; assumption).
      assert (Hg' : within m (gid h) g = false).
      { destruct (within m (gid h) g) eqn:E0; [| reflexivity]. exfalso. apply Nhg. apply (empty_inside m g (gid h) B Fh E0). }
      unfold within in Wh. rewrite (chain_keeps m m2 g u hu hn _ T (proj1 W2) Hu eq_refl Af Fh Hg') in Wh. fold (within m (gid h) x) in Wh.
      assert (strictly m (gid h) x = true) by (apply strictly_iff; auto).
      assert (Ex : existsb (fun h => strictly m (gid h) x) (groups m) = true) by (apply existsb_exists; exists h; auto). congruence.
Qed.

End Beside.


(* ------------------------------------------------------------ a task's edit of its own group *)

Definition modify m z (F : group -> group) := match find_group m z with Some h => set_group m (F h) | None => m end.

Lemma modify_parts m z F :
  (forall h, gid (F h) = gid h) ->
  tasks (modify m z F) = tasks m /\ awaiting (modify m z F) = awaiting m /\ items (modify m z F) = items m /\
  aside (modify m z F) = aside m /\ verdicts (modify m z F) = verdicts m /\
  length (groups (modify m z F)) = length (groups m) /\
  (forall x, find_group (modify m z F) x = if same_path x z then option_map F (find_group m z) else find_group m x).
Proof.
  intro G. unfold modify. destruct (find_group m z) as [h |] eqn:Ez.
  - pose proof Ez as Ez'. apply find_group_some in Ez' as [Hin Hid].
    repeat split; try reflexivity; [unfold set_group, with_groups; simpl; apply length_map |].
    intro x. rewrite (find_group_set m h (F h) x (G h) Hin), Hid.
    destruct (same_path z x) eqn:E1, (same_path x z) eqn:E2; try reflexivity;
      apply same_path_true in E1 || apply same_path_true in E2; subst; rewrite same_path_refl in *; discriminate.
  - repeat split; try reflexivity. intro x. destruct (same_path x z) eqn:E; [| reflexivity].
    apply same_path_true in E. subst. rewrite Ez. reflexivity.
Qed.

(* The edits of a task that touch its own group's record only, and its
   own place in the list of tasks. *)
Definition local_of (t : task) (e : tedit) : option (option (list nat * (group -> group)) * list task) :=
  match e with
  | Steps ts => Some (None, ts)
  | Makes n ts => Some (Some (group_of t, fun h => made_more h n), ts)
  | Tells c x ts => Some (Some (group_of t, fun h => told_group h c x), ts)
  | Sets y r p => Some (Some (y, fun h => body_ended h r p), [])
  | _ => None
  end.

Definition apply_local m i (mz : option (list nat * (group -> group))) ts :=
  replace (match mz with Some (z, F) => modify m z F | None => m end) i ts.

Lemma apply_local_tedit m i t e mz ts : local_of t e = Some (mz, ts) -> apply_tedit m i t e = apply_local m i mz ts.
Proof.
  destruct e; simpl; intro E; try discriminate; injection E as <- <-; try reflexivity.
  unfold apply_local, modify. destruct (find_group m y); reflexivity.
Qed.

Lemma local_parts m i mz ts :
  (forall z F, mz = Some (z, F) -> forall h, gid (F h) = gid h) ->
  tasks (apply_local m i mz ts) = ts ++ without i (tasks m) /\ awaiting (apply_local m i mz ts) = awaiting m /\
  items (apply_local m i mz ts) = items m /\ aside (apply_local m i mz ts) = aside m /\
  verdicts (apply_local m i mz ts) = verdicts m /\ length (groups (apply_local m i mz ts)) = length (groups m) /\
  (forall x, find_group (apply_local m i mz ts) x =
             match mz with Some (z, F) => if same_path x z then option_map F (find_group m z) else find_group m x
                         | None => find_group m x end).
Proof.
  intro G. unfold apply_local. destruct mz as [[z F] |].
  - destruct (modify_parts m z F (G z F eq_refl)) as (A & B & C & D & E & L & Fd).
    unfold replace, with_tasks. simpl. rewrite A. repeat split; try assumption.
  - unfold replace, with_tasks. simpl. repeat split; reflexivity.
Qed.


Lemma same_path_false a b : a <> b -> same_path a b = false.
Proof. intro N. destruct (same_path a b) eqn:E; [apply same_path_true in E; contradiction | reflexivity]. Qed.

Lemma same_path_comm_false a b : same_path a b = false -> same_path b a = false.
Proof. intro E. destruct (same_path b a) eqn:E2; [apply same_path_true in E2; subst; rewrite same_path_refl in E; discriminate | reflexivity]. Qed.

Lemma galike_sym h h' : group_alike h h' -> group_alike h' h.
Proof.
  intros (A & B & C & E & F & G & M). unfold group_alike, layer_alike in *.
  repeat split; try congruence; try (intro f; symmetry; apply G); apply M.
Qed.

Definition merge_into (hg h : group) L := Group (gid h) (up h) (kind h) L (made hg ++ made h) (main h) (ends h).

Lemma local_shape_parts m i mz ts m1 :
  (forall z F, mz = Some (z, F) -> forall h, gid (F h) = gid h /\ up (F h) = up h /\ kind (F h) = kind h) ->
  m1 = apply_local m i mz ts ->
  tasks m1 = ts ++ without i (tasks m) /\ awaiting m1 = awaiting m /\ verdicts m1 = verdicts m /\
  (forall y, find_group m1 y = None <-> find_group m y = None) /\ (forall y, up_of m1 y = up_of m y) /\
  (forall y, kind_of m1 y = kind_of m y) /\ (forall y, chain m1 y = chain m y) /\
  (forall y, find_group m1 y = match mz with Some (z, F) => if same_path y z then option_map F (find_group m z) else find_group m y
                                          | None => find_group m y end).
Proof.
  intros G E1. destruct (local_parts m i mz ts (fun z F E h => proj1 (G z F E h))) as (At & Aw & _ & _ & Av & Al & Af).
  rewrite <- E1 in At, Aw, Av, Al, Af.
  assert (Fy : forall y, find_group m1 y = None <-> find_group m y = None).
  { intro y. rewrite Af. destruct mz as [[z F] |]; [| tauto]. destruct (same_path y z) eqn:E; [| tauto].
    apply same_path_true in E. subst. destruct (find_group m z); simpl; split; congruence. }
  assert (U : forall y, up_of m1 y = up_of m y /\ kind_of m1 y = kind_of m y).
  { intro y. unfold up_of, kind_of. rewrite Af. destruct mz as [[z F] |]; [| split; reflexivity].
    destruct (same_path y z) eqn:E; [| split; reflexivity]. apply same_path_true in E. subst y.
    destruct (find_group m z) as [h |]; simpl; [| split; reflexivity].
    destruct (G z F eq_refl h) as (_ & Gu & Gk). rewrite Gu, Gk. split; reflexivity. }
  split; [assumption | split; [assumption | split; [assumption | split; [assumption |]]]].
  split; [intro y; apply U | split; [intro y; apply U | split; [| assumption]]].
  intro y. apply chain_ups; [assumption | intro; apply U].
Qed.

Section Local.
Variables (m : machine) (t : task) (i : nat).
Hypotheses (D : simple_decl declare) (R : reached m) (Hi : nth_error (tasks m) i = Some t).

Lemma task_found : find_group m (group_of t) <> None.
Proof.
  destruct (reached_all m D R) as (W & _). apply (in_groups_task m W). eapply nth_error_In; eassumption.
Qed.



(* An edit of the task's own group's record leaves a group outside it as
   it was. *)
Lemma local_frame g mz ts m1 :
  within m (group_of t) g = false -> find_group m g <> None -> g <> [] ->
  Forall (fun u => group_of u = group_of t) ts ->
  (forall z F, mz = Some (z, F) -> z = group_of t /\ (forall h, gid (F h) = gid h /\ up (F h) = up h /\ kind (F h) = kind h) /\
     forall hz, find_group m z = Some hz ->
       (forall f, relevant m g f = true -> find (layer (F hz)) f = find (layer hz) f) /\
       (forall f c, fact_of_code f = Made c -> made_inside m g f = true -> (In c (made (F hz)) <-> In c (made hz)))) ->
  m1 = apply_local m i mz ts -> frame_kept m m1 g.
Proof.
  intros Xg Fg Ng Fts G E1.
  destruct (reached_all m D R) as (W & P & L & S). pose proof W as (T & Nm & _).
  destruct (local_shape_parts m i mz ts m1 (fun z F E => proj1 (proj2 (G z F E))) E1) as (At & Aw & Av & Fy & Uy & Ky & Cy & Af).
  assert (Hin : In t (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Wi : forall y a, within m1 y a = within m y a) by (intros y a; unfold within; rewrite Cy; reflexivity).
  assert (Same : forall y, y <> group_of t -> find_group m1 y = find_group m y).
  { intros y Ny. rewrite Af. destruct mz as [[z F] |]; [| reflexivity]. destruct (G z F eq_refl) as [Ez _]. subst z.
    destruct (same_path y (group_of t)) eqn:E; [apply same_path_true in E; contradiction | reflexivity]. }
  assert (Nxg : forall y, within m y g = true -> y <> group_of t) by (intros y Hy E; subst; congruence).
  split; [intros y Hy; apply Same, Nxg; assumption |].
  split; [intros y F1 W1; split; [intro E; apply F1, Fy, E | rewrite <- Wi; assumption] |].
  split; [intros y _ _; apply Cy |].
  split.
  { rewrite At, filter_app. rewrite (filter_none _ ts).
    2: { intros u Hu. rewrite Forall_forall in Fts. rewrite (Fts u Hu), Wi. assumption. }
    simpl. rewrite (filter_ext_in (fun u => within m1 (group_of u) g) (fun u => within m (group_of u) g)) by (intros; apply Wi).
    pose proof (filter_without (fun u => within m (group_of u) g) _ _ _ Hi) as Fw.
    destruct (within m (group_of t) g) eqn:E; [discriminate |].
    pose proof (without_perm _ i t Hi) as Pw. apply (Permutation_filter (fun u => within m (group_of u) g)) in Pw.
    simpl in Pw. rewrite E in Pw. apply Permutation_sym. exact Pw. }
  split.
  { intros y f Hy Rf. unfold layer_of. destruct (list_eq_dec Nat.eq_dec y (group_of t)) as [-> | Ny]; [| rewrite Same; auto].
    rewrite Af. destruct mz as [[z F] |]; [| reflexivity]. destruct (G z F eq_refl) as [Ez [_ Gl]]. subst z. rewrite same_path_refl.
    destruct (find_group m (group_of t)) as [hz |] eqn:Hz; [| reflexivity]. simpl. apply (proj1 (Gl hz eq_refl)). assumption. }
  split.
  { intros y f c Hy Ef M. unfold made_of. destruct (list_eq_dec Nat.eq_dec y (group_of t)) as [-> | Ny]; [| rewrite Same; [reflexivity | auto]].
    rewrite Af. destruct mz as [[z F] |]; [| reflexivity]. destruct (G z F eq_refl) as [Ez [_ Gl]]. subst z. rewrite same_path_refl.
    destruct (find_group m (group_of t)) as [hz |] eqn:Hz; [| reflexivity]. simpl. apply (proj2 (Gl hz eq_refl) f c Ef M). }
  split; [intros b Gb; unfold gone in *; rewrite Av; assumption |].
  intros f b n _ _. unfold gone. rewrite Av. reflexivity.
Qed.

(* A task's edit of its own group, and a group apart that ends a group
   inside it, in either order. *)
Lemma local_ends g c w r sa sa' mz ts m1 m2 m12 i2 m21 :
  within m (group_of t) g = false -> find_group m g <> None -> g <> [] -> find_group m c <> None -> within m c g = true ->
  Forall (fun u => group_of u = group_of t) ts ->
  (forall z F, mz = Some (z, F) -> z = group_of t /\ (forall h, gid (F h) = gid h /\ up (F h) = up h /\ kind (F h) = kind h)) ->
  m1 = apply_local m i mz ts -> m2 = ended (with_said m sa) c w r -> m12 = ended (with_said m1 sa') c w r ->
  nth_error (tasks m2) i2 = Some t -> m21 = apply_local m2 i2 mz ts ->
  wf improve m1 -> wf improve m2 -> plain m1 -> plain m2 -> wf improve m12 -> wf improve m21 -> plain m12 -> plain m21 ->
  alike m12 m21.
Proof.
  intros Xg Fg Ng Fc Cg Fts G E1 E2 E12 Hi2 E21 W1 W2 P1 P2 W12 W21 P12 P21.
  destruct (reached_all m D R) as (W & P & L & S). pose proof W as (T & Nm & _).
  pose proof P as (_ & Px & _). pose proof P1 as (_ & Px1 & _).
  assert (G' : forall z F, mz = Some (z, F) -> forall h, gid (F h) = gid h /\ up (F h) = up h /\ kind (F h) = kind h)
    by (intros z F E; apply (proj2 (G z F E))).
  destruct (local_shape_parts m i mz ts m1 G' E1) as (At1 & Aw1 & Av1 & Fy1 & Uy1 & Ky1 & Cy1 & Af1).
  destruct (ended_said_parts m sa c w r Px) as (At2 & Aw2 & Af2 & Av2 & _). rewrite <- E2 in At2, Aw2, Af2, Av2.
  destruct (ended_said_parts m1 sa' c w r Px1) as (At12 & Aw12 & Af12 & Av12 & _). rewrite <- E12 in At12, Aw12, Af12, Av12.
  destruct (local_shape_parts m2 i2 mz ts m21 G' E21) as (At21 & Aw21 & Av21 & Fy21 & Uy21 & Ky21 & Cy21 & Af21).
  rewrite ended_awaiting_one in Aw2, Aw12.
  assert (Wi1 : forall y a, within m1 y a = within m y a) by (intros y a; unfold within; rewrite Cy1; reflexivity).
  assert (Fx : find_group m (group_of t) <> None) by exact task_found.
  assert (Xc : within m (group_of t) c = false).
  { destruct (within m (group_of t) c) eqn:E; [| reflexivity]. rewrite <- Xg. symmetry. apply (within_trans m _ c g T Fx E Cg). }
  apply alike_parts; try assumption; try apply W12; try apply W21.
  - rewrite At12, At21, At1, Aw1.
    rewrite (without_after m m2 i i2 t _ (fun u => negb (within m (group_of u) c)) Hi Hi2 At2) by (rewrite Xc; reflexivity).
    rewrite filter_app. rewrite (filter_all _ ts).
    2: { intros u Hu. rewrite Forall_forall in Fts. rewrite (Fts u Hu), Wi1, Xc. reflexivity. }
    rewrite (filter_ext (fun u => negb (within m1 (group_of u) c)) (fun u => negb (within m (group_of u) c))) by (intro; rewrite Wi1; reflexivity).
    rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
  - rewrite Aw12, Aw21, Aw1, Aw2. rewrite (filter_ext (fun e => negb (same_path (fst (fst e)) c) && negb (within m1 (group_of (snd e)) c))
                                                   (fun e => negb (same_path (fst (fst e)) c) && negb (within m (group_of (snd e)) c)))
      by (intro; rewrite Wi1; reflexivity). reflexivity.
  - rewrite Av12, Av21, Av2, Av1. unfold verdict_of. rewrite Ky1. reflexivity.
  - intro y. rewrite !Af12, !Af21. destruct mz as [[z F] |].
    + destruct (G z F eq_refl) as [Ez _]. subst z. rewrite !Af1, !Af2, !Wi1.
      destruct (same_path y (group_of t)) eqn:Ey.
      * apply same_path_true in Ey. subst y. rewrite Xc. apply opt_alike_refl.
      * apply opt_alike_refl.
    + rewrite !Af1, !Af2, !Wi1. apply opt_alike_refl.
Qed.

(* A task's edit of its own group, and a group apart that is kept, in
   either order. *)
Lemma local_keeps g hg v mz ts m1 m2 m12 i2 m21 :
  find_group m g = Some hg -> g <> [] -> busy m g = false -> within m (group_of t) g = false ->
  Forall (fun u => group_of u = group_of t) ts ->
  (forall z F, mz = Some (z, F) -> z = group_of t /\ (forall h, gid (F h) = gid h /\ up (F h) = up h /\ kind (F h) = kind h)) ->
  (forall z F hu L L', mz = Some (z, F) -> z = up hg -> find_group m z = Some hu ->
     (forall f, find L f = merged f (find (layer hu) f) (find (layer hg) f)) ->
     (forall f, find L' f = merged f (find (layer (F hu)) f) (find (layer hg) f)) ->
     group_alike (F (merge_into hg hu L)) (merge_into hg (F hu) L')) ->
  m1 = apply_local m i mz ts -> m2 = keep m g v -> m12 = keep m1 g v ->
  nth_error (tasks m2) i2 = Some t -> m21 = apply_local m2 i2 mz ts ->
  wf improve m1 -> wf improve m2 -> plain m1 -> plain m2 -> wf improve m12 -> wf improve m21 -> plain m12 -> plain m21 ->
  busy m1 g = false -> alike m12 m21.
Proof.
  intros Hg Ng B Xg Fts G FK E1 E2 E12 Hi2 E21 W1 W2 P1 P2 W12 W21 P12 P21 B1.
  destruct (reached_all m D R) as (W & P & L & S). pose proof W as (T & Nm & _).
  assert (G' : forall z F, mz = Some (z, F) -> forall h, gid (F h) = gid h /\ up (F h) = up h /\ kind (F h) = kind h)
    by (intros z F E; apply (proj2 (G z F E))).
  set (u := up hg).
  destruct (find_group_found m u) as [hu Hu].
  { pose proof T as (_ & _ & Ht & _). apply find_group_some in Hg as Hg'. destruct Hg' as [Hgin Hid]. apply (Ht hg Hgin). congruence. }
  assert (Nxg : group_of t <> g) by (intro E; rewrite E, within_refl in Xg; discriminate).
  destruct (local_shape_parts m i mz ts m1 G' E1) as (At1 & Aw1 & Av1 & Fy1 & Uy1 & Ky1 & Cy1 & Af1).
  set (hu1 := match mz with Some (z, F) => if same_path u z then F hu else hu | None => hu end).
  assert (H1g : find_group m1 g = Some hg).
  { destruct mz as [[z F] |]; rewrite Af1; [| assumption]. destruct (G z F eq_refl) as [Ez _]. subst z.
    destruct (same_path g (group_of t)) eqn:E; [apply same_path_true in E; congruence | assumption]. }
  assert (H1u : find_group m1 (up hg) = Some hu1).
  { fold u. subst hu1. destruct mz as [[z F] |]; rewrite Af1; [| assumption].
    destruct (same_path u z) eqn:E; [apply same_path_true in E; subst z; rewrite Hu; reflexivity | assumption]. }
  destruct (keep_parts m g v hg hu (wf_keepable m W) P Hg Ng Hu B) as (At2 & Aw2 & Av2 & _ & _ & L2 & Lf2 & Af2).
  rewrite <- E2 in At2, Aw2, Av2, Af2.
  destruct (keep_parts m1 g v hg hu1 (wf_keepable m1 W1) P1 H1g Ng H1u B1) as (At12 & Aw12 & Av12 & _ & _ & L12 & Lf12 & Af12).
  rewrite <- E12 in At12, Aw12, Av12, Af12.
  destruct (local_shape_parts m2 i2 mz ts m21 G' E21) as (At21 & Aw21 & Av21 & Fy21 & Uy21 & Ky21 & Cy21 & Af21).
  fold u in Af2, Af12.
  apply alike_parts; try assumption; try apply W12; try apply W21.
  - rewrite At12, At21, At1, Aw1.
    assert (At2' : tasks m2 = resumed (awaiting m) g (Ok v) (keep_at hg) ++ filter (fun _ => true) (tasks m))
      by (rewrite At2, filter_all; [reflexivity | intros; reflexivity]).
    rewrite (without_after m m2 i i2 t _ (fun _ => true) Hi Hi2 At2' eq_refl).
    rewrite filter_all by (intros; reflexivity). rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
  - rewrite Aw12, Aw21, Aw1, Aw2. reflexivity.
  - rewrite Av12, Av21, Av2, Av1. reflexivity.
  - intro y. rewrite !Af12, !Af21. subst hu1.
    assert (Gx : same_path (group_of t) g = false) by (destruct (same_path (group_of t) g) eqn:E; [apply same_path_true in E; congruence | reflexivity]).
    destruct mz as [[z F] |].
    + destruct (G z F eq_refl) as [Ez _]. subst z. rewrite !Af2, !Af1.
      destruct (same_path y g) eqn:Yg.
      * apply same_path_true in Yg. subst y. rewrite (same_path_comm_false _ _ Gx). exact I.
      * destruct (same_path y u) eqn:Yu.
        -- apply same_path_true in Yu. subst y. destruct (same_path u (group_of t)) eqn:Ux.
           ++ assert (Ue : u = group_of t) by (apply same_path_true; assumption).
              assert (Gu : same_path (group_of t) u = true) by (rewrite Ue; apply same_path_refl).
              rewrite Gx, Gu. simpl.
              change (group_alike (merge_into hg (F hu) L12) (F (merge_into hg hu L2))).
              apply galike_sym.
              assert (Hux : find_group m (group_of t) = Some hu) by (rewrite <- Ue; assumption).
              assert (Lf12' : forall f, find L12 f = merged f (find (layer (F hu)) f) (find (layer hg) f))
                by (intro f; rewrite Lf12; reflexivity).
              exact (FK (group_of t) F hu L2 L12 eq_refl (eq_sym Ue) Hux Lf2 Lf12').
           ++ simpl. apply group_alike_layers; [| reflexivity]. intro f. rewrite Lf12, Lf2. reflexivity.
        -- destruct (same_path y (group_of t)) eqn:Yx.
           ++ apply same_path_true in Yx. subst y. rewrite Gx, Yu. apply opt_alike_refl.
           ++ apply opt_alike_refl.
    + rewrite !Af2, !Af1. destruct (same_path y g); [exact I |]. destruct (same_path y u); [| apply opt_alike_refl].
      simpl. apply group_alike_layers; [| reflexivity]. intro f. rewrite Lf12, Lf2. reflexivity.
Qed.

End Local.


(* ------------------------------------------------------------ a task and a group *)

(* A task that can step is outside every settled group. *)
Lemma step_outside m g t i m1 :
  plain m -> settled m g = true -> nth_error (tasks m) i = Some t -> step_task m i t = Some m1 -> within m (group_of t) g = false.
Proof.
  intros P Sg Hi St. unfold Machine.settled, Machine.stable in Sg. apply andb_true_iff in Sg as [Sg _].
  rewrite (frame_of_plain m g P) in Sg. unfold Machine.stable_in in Sg. rewrite forallb_forall in Sg.
  specialize (Sg (i, t) (nth_in_indexed _ _ _ Hi)). simpl in Sg.
  destruct (within m (group_of t) g); [| reflexivity]. simpl in Sg. unfold Machine.can_step in Sg. rewrite St in Sg. discriminate.
Qed.

Lemma conflict_plan m x why : plain m -> conflict m x why = ended (with_said m (said m)) x (Some why) (Refused taken_back).
Proof. intro P. unfold conflict, drop. rewrite (attempt_of_plain m x P), with_said_same. reflexivity. Qed.

(* A fact a task tells in its own group is none a group outside it may
   wait on. *)
Lemma made_here_irrelevant m t i g f :
  simple_decl declare -> reached m -> nth_error (tasks m) i = Some t -> within m (group_of t) g = false ->
  made_here m (group_of t) f = true -> relevant m g f = false.
Proof.
  intros D R Hi Xg M. destruct (reached_all m D R) as (W & P & L & S).
  pose proof W as (T & Nm & One & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [Tries Blocks] & _).
  assert (Hin : In t (tasks m)) by (eapply nth_error_In; eassumption).
  destruct (find_group_found m (group_of t) (in_groups_task m W t Hin)) as [hx Hx].
  pose proof Hx as Hx'. apply find_group_some in Hx' as [Hxin Hxid].
  unfold made_here in M. rewrite (frame_of_plain m _ P), (to_frame_plain m _ P) in M. cbn [existsb] in M.
  unfold relevant, has_left, untold. destruct (fact_of_code f) as [b n | c] eqn:E.
  - unfold kind_of in M. rewrite Hx in M. destruct (kind hx) as [| | b' | | |] eqn:Kx; try discriminate.
    apply Nat.eqb_eq in M. subst b'.
    rewrite (gone_inside m hx b W S Hxin (or_introl Kx)). simpl. rewrite !orb_false_r.
    destruct (made_inside m g f) eqn:Mg; [exfalso | reflexivity].
    destruct (made_inside_owned m g f b n E Mg) as (h2 & Hin2 & W2 & K2).
    destruct K2 as [K2 | [q [K2 E2]]].
    + assert (hx = h2) by (apply (unique_kind (groups m) (fun h => match kind h with Try b => [b] | _ => [] end) b); try assumption;
                           [rewrite Kx | rewrite K2]; reflexivity).
      subst h2. rewrite Hxid in W2. congruence.
    + destruct S as (_ & _ & _ & _ & _ & St & _). destruct (St hx b Hxin Kx) as (hb & q' & Hb & Kb & Eb & Wb).
      assert (q' = q) by (apply key_of_inj; congruence). subst q'.
      assert (hb = h2) by (apply (unique_kind (groups m) (fun h => match kind h with Block q => [q] | _ => [] end) q); try assumption;
                           [rewrite Kb | rewrite K2]; reflexivity).
      subst h2. rewrite Hxid in Wb. assert (within m (group_of t) g = true) by (apply (within_trans m _ (gid hb) g T (in_groups_task m W t Hin) Wb W2)).
      congruence.
  - unfold made_of in M. rewrite Hx, orb_false_r in M. apply existsb_eqb_in in M.
    assert (Hc : is_hole c = true) by (destruct S as (S1 & _); apply (S1 hx c Hxin M)). rewrite Hc. simpl. rewrite !orb_false_r.
    destruct (made_inside m g f) eqn:Mg; [exfalso | reflexivity].
    destruct (made_inside_made m g f c E Mg) as (h2 & Hin2 & W2 & C2).
    pose proof (One c hx h2 Hxin Hin2 M C2) as Eh. rewrite <- Eh, Hxid in W2. congruence.
Qed.

(* A task opening an attempt: a new group under its own, a body task in
   it, and the task waiting in its own group. *)
Definition opened_group (t : task) kd := Group (advance (place_of t)) (group_of t) kd [] [] None [].
Definition opened_body (t : task) body :=
  Task body [MainOf (advance (place_of t))] (scope_of t) (forces_of t) (open_of t) (advance (place_of t)) (advance (place_of t)) (stage_of t).
Definition opened_waiter (t : task) (k : result -> prog) : waiter :=
  (advance (place_of t), k, Task (prog_of t) (stack t) (scope_of t) (forces_of t) (open_of t) (group_of t) (advance (advance (place_of t))) (stage_of t)).

Lemma attempted_parts m i t body k kd :
  kd <> Trial ->
  tasks (attempted m i t body k kd) = opened_body t body :: without i (tasks m) /\
  awaiting (attempted m i t body k kd) = opened_waiter t k :: awaiting m /\
  verdicts (attempted m i t body k kd) = verdicts m /\
  groups (attempted m i t body k kd) = opened_group t kd :: groups m /\
  (forall y, find_group (attempted m i t body k kd) y = if same_path (advance (place_of t)) y then Some (opened_group t kd) else find_group m y).
Proof.
  intro Nk. unfold attempted. destruct kd; try contradiction; repeat split; reflexivity.
Qed.

Lemma opened_fresh m i t body k kd y :
  kd <> Trial -> names_once (attempted m i t body k kd) -> find_group m y <> None -> y <> advance (place_of t).
Proof.
  intros Nk N F E. subst y. destruct (attempted_parts m i t body k kd Nk) as (_ & _ & _ & G & _).
  unfold names_once in N. rewrite G in N. simpl in N. inversion N as [| ? ? Hn _]. apply Hn.
  destruct (find_group_found m _ F) as [h Eh]. apply find_group_some in Eh as [Hin Hid]. rewrite <- Hid. apply in_map. assumption.
Qed.

Section Opens.
Variables (m : machine) (t : task) (i : nat) (body : prog) (k : result -> prog) (kd : gkind).
Hypotheses (D : simple_decl declare) (R : reached m) (Hi : nth_error (tasks m) i = Some t) (Nk : kd <> Trial).

Lemma opened_chains m1 :
  m1 = attempted m i t body k kd -> wf improve m1 ->
  (forall y, find_group m y <> None -> chain m1 y = chain m y) /\
  chain m1 (advance (place_of t)) = advance (place_of t) :: chain m (group_of t).
Proof.
  intros E1 W1. destruct (reached_all m D R) as (W & P & _). pose proof W as (T & _).
  destruct (attempted_parts m i t body k kd Nk) as (_ & _ & _ & _ & Af). rewrite <- E1 in Af.
  assert (Fresh : forall y, find_group m y <> None -> y <> advance (place_of t)) by (intros y Fy; rewrite E1 in W1; apply (opened_fresh m i t body k kd y Nk (proj1 (proj2 W1)) Fy)).
  assert (Same : forall y, find_group m y <> None -> find_group m1 y = find_group m y).
  { intros y Fy. rewrite Af. destruct (same_path (advance (place_of t)) y) eqn:E; [apply same_path_true in E; exfalso; apply (Fresh y Fy); auto | reflexivity]. }
  assert (C : forall y, find_group m y <> None -> chain m1 y = chain m y).
  { intros y Fy. apply chain_kept; [exact T | exact (proj1 W1) | assumption |]. intros z Hz.
    assert (Fz : find_group m z <> None) by (apply (chain_found m y T Fy); assumption).
    unfold up_of. rewrite (Same z Fz). split; [assumption | reflexivity]. }
  split; [assumption |].
  assert (Hin : In t (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Fx : find_group m (group_of t) <> None) by (apply (in_groups_task m W); assumption).
  assert (Fn : find_group m1 (advance (place_of t)) = Some (opened_group t kd)) by (rewrite Af, same_path_refl; reflexivity).
  assert (Nn : advance (place_of t) <> []) by (destruct (place_of t); discriminate).
  rewrite (chain_up m1 (advance (place_of t)) (proj1 W1) ltac:(congruence) Nn). unfold up_of at 1. rewrite Fn. simpl. rewrite (C _ Fx). reflexivity.
Qed.

Lemma opens_frame_proof g m1 :
  within m (group_of t) g = false -> find_group m g <> None -> g <> [] ->
  m1 = attempted m i t body k kd -> reached m1 -> frame_kept m m1 g.
Proof.
  intros Xg Fg Ng E1 R1. destruct (reached_all m D R) as (W & P & _). pose proof W as (T & Nm & _).
  destruct (reached_all m1 D R1) as (W1 & _).
  destruct (attempted_parts m i t body k kd Nk) as (At & Aw & Av & _ & Af). rewrite <- E1 in At, Aw, Av, Af.
  destruct (opened_chains m1 E1 W1) as [C Cn].
  assert (Fresh : forall y, find_group m y <> None -> y <> advance (place_of t)) by (intros y Fy; rewrite E1 in W1; apply (opened_fresh m i t body k kd y Nk (proj1 (proj2 W1)) Fy)).
  assert (Same : forall y, find_group m y <> None -> find_group m1 y = find_group m y).
  { intros y Fy. rewrite Af. destruct (same_path (advance (place_of t)) y) eqn:E; [apply same_path_true in E; exfalso; apply (Fresh y Fy); auto | reflexivity]. }
  assert (Inside : forall y, within m y g = true -> find_group m y <> None).
  { intros y Wy. destruct (find_group m y) eqn:Fy; [discriminate |]. exfalso. apply within_chain in Wy. unfold chain in Wy.
    destruct (length (groups m)); simpl in Wy; [destruct Wy as [E | []]; subst; congruence |].
    unfold up_of in Wy. rewrite Fy in Wy. destruct (same_path [] y) eqn:E.
    - destruct Wy as [E' | []]. subst. congruence.
    - destruct Wy as [E' | Wy]; [subst; congruence |]. destruct n; simpl in Wy; [destruct Wy as [E' | []]; congruence |].
      pose proof T as (_ & Hr & _). rewrite Hr in Wy. simpl in Wy. destruct Wy as [E' | []]. congruence. }
  assert (Hin : In t (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Fx : find_group m (group_of t) <> None) by (apply (in_groups_task m W); assumption).
  assert (Ng' : within m1 (advance (place_of t)) g = false).
  { unfold within. rewrite Cn. simpl. destruct (same_path g (advance (place_of t))) eqn:E.
    - apply same_path_true in E. exfalso. apply (Fresh g Fg). assumption.
    - simpl. fold (within m (group_of t) g). assumption. }
  split; [intros y Wy; apply Same, Inside; assumption |].
  split.
  { intros y F1 W1y. rewrite Af in F1. destruct (same_path (advance (place_of t)) y) eqn:E.
    - apply same_path_true in E. subst y. congruence.
    - unfold within in W1y. rewrite (C y F1) in W1y. split; assumption. }
  split; [intros y Fy _; apply C; assumption |].
  split.
  { rewrite At. simpl. unfold opened_body at 1. simpl. rewrite Ng'. simpl.
    rewrite (filter_ext_in (fun u => within m1 (group_of u) g) (fun u => within m (group_of u) g)).
    - pose proof (without_perm _ i t Hi) as Pw. apply (Permutation_filter (fun u => within m (group_of u) g)) in Pw.
      simpl in Pw. rewrite Xg in Pw. apply Permutation_sym. exact Pw.
    - intros u Hu. apply in_without_in in Hu. unfold within. rewrite (C _ (in_groups_task m W u Hu)). reflexivity. }
  split.
  { intros y f Hy _. unfold layer_of. rewrite (Same y (chain_found m g T Fg y Hy)). reflexivity. }
  split.
  { intros y f c Hy _ _. unfold made_of. rewrite (Same y (chain_found m g T Fg y Hy)). reflexivity. }
  split; [intros b G; unfold gone in *; rewrite Av; assumption |].
  intros f b n _ _. unfold gone. rewrite Av. reflexivity.
Qed.

End Opens.

Lemma opens_frame m t i g body k kd m1 :
  simple_decl declare -> reached m -> nth_error (tasks m) i = Some t -> within m (group_of t) g = false ->
  find_group m g <> None -> g <> [] -> kd <> Trial -> m1 = attempted m i t body k kd -> reached m1 -> frame_kept m m1 g.
Proof. intros D R Hi Xg Fg Ng Nk E1 R1. apply (opens_frame_proof m t i body k kd D R Hi Nk g m1); assumption. Qed.

Lemma opens_commute m t i g hg body k kd m1 m2 i2 :
  simple_decl declare -> reached m -> nth_error (tasks m) i = Some t -> within m (group_of t) g = false ->
  find_group m g = Some hg -> g <> [] -> settled m g = true -> kd <> Trial ->
  m1 = attempted m i t body k kd -> reached m1 ->
  m2 = apply_plan m g (said_of m g hg) (plan_of m g hg) -> reached m2 -> nth_error (tasks m2) i2 = Some t ->
  reached (apply_plan m1 g (said_of m1 g hg) (plan_of m g hg)) -> reached (attempted m2 i2 t body k kd) ->
  alike (apply_plan m1 g (said_of m1 g hg) (plan_of m g hg)) (attempted m2 i2 t body k kd).
Proof.
  intros D R Hi Xg Hg Ng Sg Nk E1 R1 E2 R2 Hi2 R3 R4.
  destruct (reached_all m D R) as (W & P & L & S). pose proof W as (T & Nm & _).
  destruct (reached_all m1 D R1) as (W1 & P1 & _). destruct (reached_all m2 D R2) as (W2 & P2 & _).
  destruct (reached_all _ D R3) as (W3 & P3 & _). destruct (reached_all _ D R4) as (W4 & P4 & _).
  assert (Fg : find_group m g <> None) by congruence.
  assert (Hin : In t (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Fx : find_group m (group_of t) <> None) by (apply (in_groups_task m W); assumption).
  destruct (attempted_parts m i t body k kd Nk) as (At1 & Aw1 & Av1 & _ & Af1). rewrite <- E1 in At1, Aw1, Av1, Af1.
  destruct (attempted_parts m2 i2 t body k kd Nk) as (At4 & Aw4 & Av4 & _ & Af4).
  destruct (opened_chains m t i body k kd D R Hi Nk m1 E1 W1) as [C1 Cn].
  set (n := advance (place_of t)) in *.
  assert (Fresh : forall y, find_group m y <> None -> y <> n) by (intros y Fy; rewrite E1 in W1; apply (opened_fresh m i t body k kd y Nk (proj1 (proj2 W1)) Fy)).
  assert (Same : forall y, find_group m y <> None -> find_group m1 y = find_group m y).
  { intros y Fy. rewrite Af1. destruct (same_path n y) eqn:E; [apply same_path_true in E; exfalso; apply (Fresh y Fy); auto | reflexivity]. }
  assert (Wi1 : forall y a, find_group m y <> None -> within m1 y a = within m y a) by (intros y a Fy; unfold within; rewrite C1; auto).
  assert (K : frame_kept m m1 g) by (apply (opens_frame m t i g body k kd m1 D R Hi Xg Fg Ng Nk E1 R1)).
  pose proof (plan_of_ok m W P g hg Hg) as Og.
  destruct (plan_of m g hg) as [c w r | v] eqn:Pg; simpl in E2, Og |- *.
  - destruct Og as [Fc Cg].
    pose proof P as (_ & Px & _). pose proof P1 as (_ & Px1 & _).
    destruct (ended_said_parts m (said_of m g hg) c w r Px) as (At2 & Aw2 & Af2 & Av2 & _). rewrite <- E2 in At2, Aw2, Af2, Av2.
    destruct (ended_said_parts m1 (said_of m1 g hg) c w r Px1) as (At3 & Aw3 & Af3 & Av3 & _).
    rewrite ended_awaiting_one in Aw2, Aw3.
    assert (Xc : within m (group_of t) c = false)
      by (destruct (within m (group_of t) c) eqn:E; [rewrite <- Xg; symmetry; apply (within_trans m _ c g T Fx E Cg) | reflexivity]).
    assert (Nc : n <> c) by (intro E; apply (Fresh c Fc); symmetry; assumption).
    assert (Nnc : within m1 n c = false).
    { unfold within. rewrite Cn. simpl. destruct (same_path c n) eqn:E; [apply same_path_true in E; congruence |]. simpl. fold (within m (group_of t) c). assumption. }
    apply alike_parts; try assumption; try apply W3; try apply W4.
    + rewrite At3, At4, Aw1, At1.
      rewrite (without_after m m2 i i2 t _ (fun u => negb (within m (group_of u) c)) Hi Hi2 At2) by (rewrite Xc; reflexivity).
      assert (Rr : resumed (opened_waiter t k :: awaiting m) c r None = resumed (awaiting m) c r None).
      { unfold resumed. simpl. destruct (same_path (advance (place_of t)) c) eqn:E; [apply same_path_true in E; contradiction | reflexivity]. }
      rewrite Rr. simpl. unfold opened_body at 1. simpl. fold n. rewrite Nnc. simpl.
      rewrite (filter_ext_in (fun u => negb (within m1 (group_of u) c)) (fun u => negb (within m (group_of u) c))).
      * apply Permutation_sym, Permutation_middle.
      * intros u Hu. apply in_without_in in Hu. rewrite (Wi1 _ c (in_groups_task m W u Hu)). reflexivity.
    + rewrite Aw3, Aw4, Aw1, Aw2. simpl. unfold opened_waiter at 1. simpl. fold n.
      destruct (same_path n c) eqn:E; [apply same_path_true in E; contradiction |]. simpl.
      rewrite (Wi1 _ c Fx), Xc. simpl. apply perm_skip.
      rewrite (filter_ext_in (fun e => negb (same_path (fst (fst e)) c) && negb (within m1 (group_of (snd e)) c))
                             (fun e => negb (same_path (fst (fst e)) c) && negb (within m (group_of (snd e)) c))); [reflexivity |].
      intros e He. rewrite (Wi1 _ c (waiter_task_found m W e He)). reflexivity.
    + rewrite Av3, Av4, Av2, Av1. unfold verdict_of, kind_of. rewrite (Same c Fc). reflexivity.
    + intro y. rewrite Af3, Af4, Af2, Af1. destruct (same_path n y) eqn:E.
      * apply same_path_true in E. subst y. rewrite Nnc. apply group_alike_refl.
      * destruct (find_group m y) as [hy |] eqn:Fy; [| destruct (within m1 y c), (within m y c); exact I].
        rewrite (Wi1 y c ltac:(congruence)). apply opt_alike_refl.
  - assert (B : busy m g = false) by assumption.
    destruct (find_group_found m (up hg)) as [hu Hu].
    { pose proof T as (_ & _ & Ht & _). apply find_group_some in Hg as Hg'. destruct Hg' as [Hgin Hid]. apply (Ht hg Hgin). congruence. }
    assert (Fu : find_group m (up hg) <> None) by congruence.
    assert (H1g : find_group m1 g = Some hg) by (rewrite (Same g Fg); assumption).
    assert (H1u : find_group m1 (up hg) = Some hu) by (rewrite (Same _ Fu); assumption).
    assert (B1 : busy m1 g = false) by (rewrite (frame_busy m m1 g W W1 K); assumption).
    destruct (keep_parts m g v hg hu (wf_keepable m W) P Hg Ng Hu B) as (At2 & Aw2 & Av2 & _ & _ & L2 & Lf2 & Af2).
    rewrite <- E2 in At2, Aw2, Av2, Af2.
    destruct (keep_parts m1 g v hg hu (wf_keepable m1 W1) P1 H1g Ng H1u B1) as (At3 & Aw3 & Av3 & _ & _ & L3 & Lf3 & Af3).
    assert (Nng : n <> g) by (apply not_eq_sym, Fresh; assumption).
    assert (Nnu : n <> up hg) by (apply not_eq_sym, Fresh; assumption).
    apply alike_parts; try assumption; try apply W3; try apply W4.
    + rewrite At3, At4, Aw1, At1.
      assert (At2' : tasks m2 = resumed (awaiting m) g (Ok v) (keep_at hg) ++ filter (fun _ => true) (tasks m))
        by (rewrite At2, filter_all; [reflexivity | intros; reflexivity]).
      rewrite (without_after m m2 i i2 t _ (fun _ => true) Hi Hi2 At2' eq_refl), filter_all by (intros; reflexivity).
      assert (Rr : resumed (opened_waiter t k :: awaiting m) g (Ok v) (keep_at hg) = resumed (awaiting m) g (Ok v) (keep_at hg)).
      { unfold resumed. simpl. destruct (same_path (advance (place_of t)) g) eqn:E; [apply same_path_true in E; contradiction | reflexivity]. }
      rewrite Rr. apply Permutation_sym, Permutation_middle.
    + rewrite Aw3, Aw4, Aw1, Aw2. simpl. unfold opened_waiter at 1. simpl. fold n.
      destruct (same_path n g) eqn:E; [apply same_path_true in E; contradiction | reflexivity].
    + rewrite Av3, Av4, Av2, Av1. reflexivity.
    + intro y. rewrite Af3, Af4, Af2, Af1. destruct (same_path n y) eqn:E.
      * apply same_path_true in E. subst y. destruct (same_path n g) eqn:Eg; [apply same_path_true in Eg; contradiction |].
        destruct (same_path n (up hg)) eqn:Eu'; [apply same_path_true in Eu'; contradiction |]. apply group_alike_refl.
      * destruct (same_path y g); [exact I |]. destruct (same_path y (up hg)).
        -- simpl. apply group_alike_layers; [| reflexivity]. intro f. rewrite Lf3, Lf2. reflexivity.
        -- apply opt_alike_refl.
Qed.

Lemma same_groups_reads m m' :
  groups m' = groups m ->
  (forall y, find_group m' y = find_group m y) /\ (forall y, chain m' y = chain m y).
Proof.
  intro G. assert (F : forall y, find_group m' y = find_group m y) by (intro y; apply find_group_same_groups; assumption).
  split; [assumption |]. intro y. apply chain_ups; [rewrite G; reflexivity | intro z; unfold up_of; rewrite F; reflexivity].
Qed.

Lemma keepable_same m m' : groups m' = groups m -> awaiting m' = awaiting m -> keepable m -> keepable m'.
Proof.
  intros G A (T & N & Wp & Wl & C). destruct (same_groups_reads m m' G) as [F Ch].
  assert (Up : forall y, up_of m' y = up_of m y) by (intro y; unfold up_of; rewrite F; reflexivity).
  split; [| split; [| split; [| split]]].
  - unfold tree in *. destruct T as (T1 & T2 & T3 & T4).
    refine (conj _ (conj _ (conj _ _))).
    + rewrite F. assumption.
    + rewrite Up. assumption.
    + intros h Hin Nh. rewrite G in Hin. rewrite F. apply (T3 h Hin Nh).
    + intros h Hin. rewrite G in Hin. rewrite Ch. apply T4. assumption.
  - unfold names_once. rewrite G. assumption.
  - unfold waiter_in_parent. rewrite A. intros g kk t h He Eh. rewrite F in Eh. apply (Wp g kk t h He Eh).
  - unfold waiters_live. rewrite A. intros e He. rewrite F. apply Wl. assumption.
  - intros g f. rewrite Ch. unfold on_groups. rewrite (upto_round_kinds m m'); [| intro y; unfold kind_of; rewrite F; reflexivity].
    unfold layer_of. rewrite (flat_map_ext _ (fun h => match find (match find_group m h with Some h0 => layer h0 | None => [] end) f with Some v => [v] | None => [] end))
      by (intro h; rewrite F; reflexivity). apply C.
Qed.

(* A block's question leaving: its task goes, its verdict is given, and
   its group, with nothing else inside, is kept. *)
Lemma leaves_parts m t i b r hx hux :
  wf improve m -> plain m -> nth_error (tasks m) i = Some t -> find_group m (group_of t) = Some hx -> group_of t <> [] ->
  find_group m (up hx) = Some hux -> answering_free m i t = false ->
  tasks (apply_tedit m i t (Leaves b r)) = resumed (awaiting m) (group_of t) (Ok 0) (keep_at hx) ++ without i (tasks m) /\
  awaiting (apply_tedit m i t (Leaves b r)) = filter (fun e => negb (same_path (fst (fst e)) (group_of t))) (awaiting m) /\
  verdicts (apply_tedit m i t (Leaves b r)) = (b, r) :: verdicts m /\
  exists L, (forall f, find L f = merged f (find (layer hux) f) (find (layer hx) f)) /\
  (forall y, find_group (apply_tedit m i t (Leaves b r)) y =
             if same_path y (group_of t) then None
             else if same_path y (up hx) then Some (merge_into hx hux L) else find_group m y).
Proof.
  intros W P Hi Hx Nx Hu A. simpl.
  set (m' := with_verdicts (replace m i []) ((b, r) :: verdicts (replace m i []))).
  assert (G : groups m' = groups m) by reflexivity.
  destruct (same_groups_reads m m' G) as [F Ch].
  assert (K : keepable m') by (apply (keepable_same m m' G eq_refl (wf_keepable m W))).
  assert (P' : plain m').
  { destruct P as (Pi & Px & Pk & Pt & Pw). split; [assumption | split; [assumption | split; [assumption | split; [| assumption]]]].
    intros u Hu'. apply Pt. simpl in Hu'. apply (in_without_in _ i). assumption. }
  assert (B : busy m' (group_of t) = false).
  { unfold answering_free in A. apply orb_false_iff in A as [A1 A2].
    rewrite (existsb_other_index (fun u => within m (group_of u) (group_of t)) (tasks m) i) in A1.
    unfold busy. apply orb_false_iff. split.
    - simpl. rewrite (existsb_ext_in _ (fun u => within m (group_of u) (group_of t))) by (intros u _; unfold within; rewrite Ch; reflexivity). assumption.
    - rewrite G. rewrite (existsb_ext_in _ (fun h => strictly m (gid h) (group_of t))) by (intros h _; unfold strictly, within; rewrite Ch; reflexivity). assumption. }
  rewrite <- F in Hx, Hu.
  destruct (keep_parts m' (group_of t) 0 hx hux K P' Hx Nx Hu B) as (At & Aw & Av & _ & _ & L & Lf & Af).
  split; [exact At | split; [exact Aw | split; [exact Av |]]]. exists L. split; [assumption |].
  intro y. rewrite Af, F. reflexivity.
Qed.

Section Leaves.
Variables (m : machine) (t : task) (i : nat) (b : nat) (r : result) (g : list nat).
Hypotheses (D : simple_decl declare) (R : reached m) (Hi : nth_error (tasks m) i = Some t)
           (Xg : within m (group_of t) g = false) (Fg : find_group m g <> None) (Ng : g <> [])
           (A : answering_free m i t = false).

Lemma leaves_setup :
  exists hx hux, find_group m (group_of t) = Some hx /\ group_of t <> [] /\ find_group m (up hx) = Some hux /\
  within m g (group_of t) = false /\
  (forall y, find_group m y <> None -> within m y (group_of t) = true -> y = group_of t) /\
  (forall u, In u (without i (tasks m)) -> within m (group_of u) (group_of t) = false).
Proof.
  destruct (reached_all m D R) as (W & P & L & S). pose proof W as (T & Nm & _).
  assert (Hin : In t (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Fx : find_group m (group_of t) <> None) by (apply (in_groups_task m W); assumption).
  destruct (find_group_found m _ Fx) as [hx Hx].
  assert (Nx : group_of t <> []) by (destruct S as (_ & _ & _ & S4 & _); apply S4; assumption).
  destruct (find_group_found m (up hx)) as [hux Hux].
  { pose proof T as (_ & _ & Ht & _). apply find_group_some in Hx as Hx'. destruct Hx' as [Hxin Hid]. apply (Ht hx Hxin). congruence. }
  unfold answering_free in A. apply orb_false_iff in A as [A1 A2].
  rewrite (existsb_other_index (fun u => within m (group_of u) (group_of t)) (tasks m) i) in A1.
  assert (Inside : forall y, find_group m y <> None -> within m y (group_of t) = true -> y = group_of t).
  { intros y Fy Wy. destruct (list_eq_dec Nat.eq_dec y (group_of t)) as [E | Ne]; [assumption |]. exfalso.
    destruct (find_group_found m y Fy) as [h Eh]. apply find_group_some in Eh as [Hin' Hid].
    assert (strictly m (gid h) (group_of t) = true) by (apply strictly_iff; rewrite Hid; auto).
    assert (existsb (fun h => strictly m (gid h) (group_of t)) (groups m) = true) by (apply existsb_exists; exists h; auto). congruence. }
  exists hx, hux. split; [assumption | split; [assumption | split; [assumption | split]]].
  - destruct (within m g (group_of t)) eqn:E; [| reflexivity]. rewrite (Inside g Fg E), within_refl in Xg. discriminate.
  - split; [assumption |]. intros u Hu. destruct (within m (group_of u) (group_of t)) eqn:E; [| reflexivity].
    assert (existsb (fun u => within m (group_of u) (group_of t)) (without i (tasks m)) = true) by (apply existsb_exists; exists u; auto). congruence.
Qed.

Lemma leaves_frame_proof m1 :
  m1 = apply_tedit m i t (Leaves b r) -> reached m1 -> frame_kept m m1 g.
Proof.
  intros E1 R1. destruct (reached_all m D R) as (W & P & L & S). pose proof W as (T & Nm & _).
  destruct (reached_all m1 D R1) as (W1 & _ & _ & S1).
  destruct leaves_setup as (hx & hux & Hx & Nx & Hux & Gx & Inside & Others).
  destruct (leaves_parts m t i b r hx hux W P Hi Hx Nx Hux A) as (At & Aw & Av & L1 & Lf & Af). rewrite <- E1 in At, Aw, Av, Af.
  set (x := group_of t) in *.
  assert (Fx : find_group m x <> None) by congruence.
  assert (Eu : up_of m x = up hx) by (unfold up_of; rewrite Hx; reflexivity).
  set (hn := merge_into hx hux L1) in Af.
  assert (Ce : forall y, find_group m y <> None -> within m y x = false -> chain m1 y = chain m y).
  { intros y Fy Wy. apply (chain_keeps m m1 x (up hx) hux hn y T (proj1 W1) Hux eq_refl Af Fy Wy). }
  assert (Gk' : forall y, within m y g = true -> y <> x /\ y <> up hx).
  { intros y Wy. split; intro E; subst y.
    - congruence.
    - assert (within m x g = true) by (apply within_up; [exact T | assumption | assumption | right; rewrite Eu; assumption]). congruence. }
  assert (E1' : forall y, within m y g = true -> find_group m1 y = find_group m y).
  { intros y Wy. destruct (Gk' y Wy) as [N1 N2]. rewrite Af.
    destruct (same_path y x) eqn:E; [apply same_path_true in E; contradiction |].
    destruct (same_path y (up hx)) eqn:E'; [apply same_path_true in E'; contradiction | reflexivity]. }
  assert (Outg : forall y, find_group m y <> None -> within m y g = true -> within m y x = false).
  { intros y Fy Wy. destruct (within m y x) eqn:E; [| reflexivity]. exfalso. apply (apart_inside m W x g y Fy Xg Gx E Wy). }
  split; [exact E1' |]. split.
  { intros y F1 W1y. rewrite Af in F1.
    destruct (same_path y x) eqn:E; [contradiction |].
    assert (Fy : find_group m y <> None).
    { destruct (same_path y (up hx)) eqn:E'; [apply same_path_true in E'; subst; congruence | assumption]. }
    assert (Wg : within m y x = false).
    { destruct (within m y x) eqn:Wg; [| reflexivity]. rewrite (Inside y Fy Wg), same_path_refl in E. discriminate. }
    rewrite (within_chain m1), (Ce y Fy Wg), <- within_chain in W1y. split; assumption. }
  split.
  { intros y Fy Wy. apply Ce; [| apply Outg]; assumption. }
  split.
  { rewrite At, filter_app.
    rewrite (filter_none _ (resumed _ _ _ _)).
    2: { intros u Hu. rewrite (resumed_group m W (awaiting m) x hx (Ok 0) (keep_at hx) u Hx (fun e He => He) Hu).
         rewrite <- Eu. assert (Fu : find_group m (up_of m x) <> None) by (rewrite Eu, Hux; discriminate).
         unfold within at 1. rewrite (Ce _ Fu (up_not_within m x T Fx Nx)). fold (within m (up_of m x) g).
         destruct (within m (up_of m x) g) eqn:E; [| reflexivity]. exfalso.
         assert (within m x g = true) by (apply within_up; [exact T | assumption | assumption | right; assumption]). congruence. }
    simpl. rewrite (filter_ext_in _ (fun u => within m (group_of u) g)).
    - pose proof (without_perm _ i t Hi) as Pw. apply (Permutation_filter (fun u => within m (group_of u) g)) in Pw.
      simpl in Pw. fold x in Pw. rewrite Xg in Pw. apply Permutation_sym. exact Pw.
    - intros u Hu. assert (Fu : find_group m (group_of u) <> None) by (apply (in_groups_task m W); apply (in_without_in _ i); assumption).
      unfold within at 1. rewrite (Ce _ Fu (Others u Hu)). reflexivity. }
  split.
  { intros y f Hy Rf. assert (Fy : find_group m y <> None) by (apply (chain_found m g T Fg); assumption).
    assert (Nyx : y <> x).
    { intro E. subst y. assert (within m g x = true) by (apply within_chain; assumption). congruence. }
    unfold layer_of. rewrite Af. destruct (same_path y x) eqn:E; [apply same_path_true in E; contradiction |].
    destruct (same_path y (up hx)) eqn:E'; [| reflexivity].
    apply same_path_true in E'. subst y. rewrite Hux. simpl. rewrite Lf.
    destruct (find (layer hx) f) eqn:Ef; [| reflexivity]. exfalso.
    rewrite (layer_apart m W P L S x hx g f Hx Nx Fg Ng Xg Gx ltac:(congruence)) in Rf. discriminate. }
  split.
  { intros y f c Hy Ec M. assert (Nyx : y <> x).
    { intro E. subst y. assert (within m g x = true) by (apply within_chain; assumption). congruence. }
    unfold made_of. rewrite Af. destruct (same_path y x) eqn:E; [apply same_path_true in E; contradiction |].
    destruct (same_path y (up hx)) eqn:E'; [| reflexivity].
    apply same_path_true in E'. subst y. rewrite Hux. simpl. rewrite in_app_iff. split; [| right; assumption].
    intros [Hc | Hc]; [| assumption]. exfalso.
    destruct (made_inside_made m g f c Ec M) as (h2 & Hin2 & W2 & C2).
    apply find_group_some in Hx as Hx'. destruct Hx' as [Hxin Hid].
    pose proof W as (_ & _ & One & _).
    pose proof (One c hx h2 Hxin Hin2 Hc C2) as Eh. rewrite <- Eh, Hid in W2. congruence. }
  split.
  { intros b' Gb. unfold gone in *. rewrite Av. simpl. rewrite Gb, orb_true_r. reflexivity. }
  intros f b' n Ef M. destruct (made_inside_owned m g f b' n Ef M) as (h & Hin & Hw & Kh).
  assert (Hin1 : In h (groups m1)).
  { assert (F : find_group m (gid h) = Some h) by (apply find_group_in; assumption). rewrite <- (E1' _ Hw) in F.
    apply find_group_some in F. apply F. }
  rewrite (gone_inside m1 h b' W1 S1 Hin1 Kh), (gone_inside m h b' W S Hin Kh). reflexivity.
Qed.

Lemma waiter_not_inside e :
  wf improve m -> In e (awaiting m) -> fst (fst e) <> group_of t ->
  (forall y, find_group m y <> None -> within m y (group_of t) = true -> y = group_of t) ->
  group_of t <> [] -> within m (group_of (snd e)) (group_of t) = false.
Proof.
  intros W He Ne Inside Nx. pose proof W as (T & Nm & _ & _ & _ & _ & _ & Wl & _).
  destruct (find_group_found m _ (Wl e He)) as [ha Ea]. pose proof Ea as Ea'. apply find_group_some in Ea' as [Hin Hid].
  rewrite (waiter_group m W (fst (fst e)) ha e Ea He eq_refl).
  destruct (within m (up ha) (group_of t)) eqn:E; [| reflexivity]. exfalso.
  destruct (list_eq_dec Nat.eq_dec (gid ha) []) as [E0 | N0].
  - pose proof T as (_ & Hr & _). assert (Fr0 : find_group m [] = Some ha) by (rewrite <- E0; apply find_group_in; assumption).
    unfold up_of in Hr. rewrite Fr0 in Hr. rewrite Hr in E. apply within_chain in E. unfold chain in E.
    destruct (length (groups m)); simpl in E; [destruct E as [E | []]; congruence |].
    pose proof T as (_ & Hr' & _). rewrite Hr' in E. simpl in E. destruct E as [E | []]. congruence.
  - assert (Wa : within m (gid ha) (group_of t) = true).
    { apply within_up; [exact T | apply group_found; assumption | assumption |]. right. unfold up_of. rewrite (find_group_in m ha Nm Hin). assumption. }
    apply Ne. rewrite <- Hid. apply Inside; [apply group_found |]; assumption.
Qed.

Lemma leaves_commute_proof hg m1 m2 i2 :
  find_group m g = Some hg -> settled m g = true ->
  m1 = apply_tedit m i t (Leaves b r) -> reached m1 ->
  m2 = apply_plan m g (said_of m g hg) (plan_of m g hg) -> reached m2 -> nth_error (tasks m2) i2 = Some t ->
  answering_free m2 i2 t = false ->
  reached (apply_plan m1 g (said_of m1 g hg) (plan_of m g hg)) -> reached (apply_tedit m2 i2 t (Leaves b r)) ->
  alike (apply_plan m1 g (said_of m1 g hg) (plan_of m g hg)) (apply_tedit m2 i2 t (Leaves b r)).
Proof.
  intros Hg Sg E1 R1 E2 R2 Hi2 A2 R3 R4.
  destruct (reached_all m D R) as (W & P & L & S). pose proof W as (T & Nm & _).
  destruct (reached_all m1 D R1) as (W1 & P1 & _). destruct (reached_all m2 D R2) as (W2 & P2 & _).
  destruct (reached_all _ D R3) as (W3 & P3 & _). destruct (reached_all _ D R4) as (W4 & P4 & _).
  destruct leaves_setup as (hx & hux & Hx & Nx & Hux & Gx & Inside & Others).
  destruct (leaves_parts m t i b r hx hux W P Hi Hx Nx Hux A) as (At1 & Aw1 & Av1 & L1 & Lf1 & Af1). rewrite <- E1 in At1, Aw1, Av1, Af1.
  pose proof (leaves_frame_proof m1 E1 R1) as K.
  set (x := group_of t) in *.
  assert (Fx : find_group m x <> None) by congruence.
  assert (Eu : up_of m x = up hx) by (unfold up_of; rewrite Hx; reflexivity).
  assert (Fux : find_group m (up hx) <> None) by congruence.
  assert (Ux : within m (up hx) x = false) by (rewrite <- Eu; apply up_not_within; assumption).
  assert (Wi1 : forall y a, find_group m y <> None -> within m y x = false -> within m1 y a = within m y a).
  { intros y a Fy Wy. unfold within. rewrite (chain_keeps m m1 x (up hx) hux (merge_into hx hux L1) y T (proj1 W1) Hux eq_refl Af1 Fy Wy). reflexivity. }
  assert (Out : forall y, find_group m y <> None -> y <> x -> within m y x = false)
    by (intros y Fy Ny; destruct (within m y x) eqn:E; [exfalso; apply Ny, Inside; assumption | reflexivity]).
  assert (Nxg : x <> g) by (intro E; rewrite E, within_refl in Xg; discriminate).
  pose proof (plan_of_ok m W P g hg Hg) as Og.
  destruct (plan_of m g hg) as [c w r' | v] eqn:Pg; simpl in E2, Og.
  - change (apply_plan m1 g (said_of m1 g hg) (Ends c w r')) with (ended (with_said m1 (said_of m1 g hg)) c w r') in *.
    destruct Og as [Fc Cg].
    pose proof P as (_ & Px & _). pose proof P1 as (_ & Px1 & _).
    destruct (ended_said_parts m (said_of m g hg) c w r' Px) as (At2 & Aw2 & Af2 & Av2 & _). rewrite <- E2 in At2, Aw2, Af2, Av2.
    destruct (ended_said_parts m1 (said_of m1 g hg) c w r' Px1) as (At3 & Aw3 & Af3 & Av3 & _).
    rewrite ended_awaiting_one in Aw2, Aw3.
    destruct (ends_apart m W c x g x Fc Cg Fx (within_refl m x) Gx Xg) as [Cx Xc].
    assert (Uc : within m (up hx) c = false).
    { destruct (within m (up hx) c) eqn:E; [| reflexivity]. rewrite <- Xc. symmetry. apply within_up; [exact T | assumption | assumption | right; rewrite Eu; assumption]. }
    assert (Wi2 : forall y a, find_group m y <> None -> within m y c = false -> within m2 y a = within m y a)
      by (intros y a Fy Wy; unfold within; rewrite (chain_ends m m2 c y T (proj1 W2) Af2 Fy Wy); reflexivity).
    assert (Hx2 : find_group m2 x = Some hx) by (rewrite Af2, Xc; assumption).
    assert (Hux2 : find_group m2 (up hx) = Some hux) by (rewrite Af2, Uc; assumption).
    destruct (leaves_parts m2 t i2 b r hx hux W2 P2 Hi2 Hx2 Nx Hux2 A2) as (At4 & Aw4 & Av4 & L4 & Lf4 & Af4).
    fold x in At4, Aw4, Af4.
    apply alike_parts; try assumption; try apply W3; try apply W4.
    + rewrite At3, At4, Aw1, At1, Aw2.
      rewrite (without_after m m2 i i2 t _ (fun u => negb (within m (group_of u) c)) Hi Hi2 At2) by (fold x; rewrite Xc; reflexivity).
      rewrite !resumed_filter.
      * rewrite filter_app.
        rewrite (filter_all _ (resumed (awaiting m) x _ _)).
        2: { intros u Hu. rewrite (resumed_group m W _ x hx (Ok 0) _ u Hx (fun e He => He) Hu).
             rewrite (Wi1 _ c Fux Ux), Uc. reflexivity. }
        rewrite (filter_ext_in (fun u => negb (within m1 (group_of u) c)) (fun u => negb (within m (group_of u) c))).
        -- rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
        -- intros u Hu. rewrite (Wi1 _ c (in_groups_task m W u (in_without_in _ i u Hu)) (Others u Hu)). reflexivity.
      * intros e He Ek. rewrite Ek. destruct (find_group_found m x Fx) as [hx' Hx'].
        rewrite (waiter_group m W x hx e Hx He Ek), Uc.
        destruct (same_path x c) eqn:Es; [apply same_path_true in Es; rewrite Es, within_refl in Xc; discriminate | reflexivity].
      * intros e He Ek. rewrite Ek. destruct (same_path c x) eqn:Es; [apply same_path_true in Es; rewrite Es, within_refl in Xc; discriminate | reflexivity].
    + rewrite Aw3, Aw4, Aw1, Aw2.
      rewrite (filter_compose _ _ (fun e => negb (same_path (fst (fst e)) x) && (negb (same_path (fst (fst e)) c) && negb (within m (group_of (snd e)) c)))).
      * rewrite (filter_compose _ _ (fun e => negb (same_path (fst (fst e)) x) && (negb (same_path (fst (fst e)) c) && negb (within m (group_of (snd e)) c)))); [reflexivity |].
        intros e _. reflexivity.
      * intros e He. destruct (same_path (fst (fst e)) x) eqn:Ex; simpl; [rewrite andb_false_r; reflexivity |].
        rewrite andb_true_r. assert (Ne : fst (fst e) <> x) by (intro E; rewrite E, same_path_refl in Ex; discriminate).
        rewrite (Wi1 _ c (waiter_task_found m W e He) (waiter_not_inside e W He Ne Inside Nx)). reflexivity.
    + rewrite Av3, Av4, Av2, Av1.
      assert (V : verdict_of m1 c r' = verdict_of m c r').
      { unfold verdict_of, kind_of. rewrite Af1. destruct (same_path c x) eqn:E; [apply same_path_true in E; rewrite E, within_refl in Xc; discriminate |].
        destruct (same_path c (up hx)) eqn:E'; [apply same_path_true in E'; rewrite <- E', within_refl in Uc; discriminate | reflexivity]. }
      rewrite V. apply Permutation_sym, Permutation_middle.
    + intro y. rewrite Af3, Af4, Af2, Af1.
      destruct (same_path y x) eqn:Yx; [destruct (within m1 y c); exact I |].
      destruct (same_path y (up hx)) eqn:Yu.
      * apply same_path_true in Yu. subst y. rewrite (Wi1 _ c Fux Ux), Uc. simpl.
        apply group_alike_layers; [| reflexivity]. intro f. rewrite Lf1, Lf4. reflexivity.
      * destruct (find_group m y) as [hy |] eqn:Fy; [| destruct (within m1 y c), (within m y c); exact I].
        assert (Ny : y <> x) by (intro E; rewrite E, same_path_refl in Yx; discriminate).
        rewrite (Wi1 y c ltac:(congruence) (Out y ltac:(congruence) Ny)). apply opt_alike_refl.
  - change (apply_plan m1 g (said_of m1 g hg) (Keeps v)) with (keep m1 g v) in *.
    assert (B : busy m g = false) by assumption.
    destruct (find_group_found m (up hg)) as [hu Hu].
    { pose proof T as (_ & _ & Ht & _). apply find_group_some in Hg as Hg'. destruct Hg' as [Hgin Hid]. apply (Ht hg Hgin). congruence. }
    set (ux := up hx) in *. set (ug := up hg) in *.
    assert (Eug : up_of m g = ug) by (unfold up_of; rewrite Hg; reflexivity).
    assert (Gux : g <> ux).
    { intro E. assert (within m x g = true) by (apply within_up; [exact T | assumption | assumption | right; rewrite Eu; fold ux; rewrite <- E; apply within_refl]). congruence. }
    assert (Xug : x <> ug).
    { intro E. assert (within m g x = true) by (apply within_up; [exact T | assumption | assumption | right; rewrite Eug, <- E; apply within_refl]). congruence. }
    destruct (keep_parts m g v hg hu (wf_keepable m W) P Hg Ng Hu B) as (At2 & Aw2 & Av2 & _ & _ & L2 & Lf2 & Af2).
    rewrite <- E2 in At2, Aw2, Av2, Af2. fold ug in Af2.
    set (hn2 := Group (gid hu) (up hu) (kind hu) L2 (made hg ++ made hu) (main hu) (ends hu)) in Af2.
    set (hu1 := if same_path ug ux then merge_into hx hux L1 else hu).
    set (hux2 := if same_path ux ug then hn2 else hux).
    assert (H1g : find_group m1 g = Some hg).
    { rewrite Af1. destruct (same_path g x) eqn:E; [apply same_path_true in E; congruence |].
      destruct (same_path g ux) eqn:E'; [apply same_path_true in E'; congruence | assumption]. }
    assert (H1u : find_group m1 (up hg) = Some hu1).
    { fold ug. rewrite Af1. subst hu1. destruct (same_path ug x) eqn:E; [apply same_path_true in E; congruence |].
      destruct (same_path ug ux); [reflexivity | assumption]. }
    assert (H2x : find_group m2 x = Some hx).
    { rewrite Af2. destruct (same_path x g) eqn:E; [apply same_path_true in E; congruence |].
      destruct (same_path x ug) eqn:E'; [apply same_path_true in E'; congruence | assumption]. }
    assert (H2u : find_group m2 (up hx) = Some hux2).
    { fold ux. rewrite Af2. subst hux2. destruct (same_path ux g) eqn:E; [apply same_path_true in E; congruence |].
      destruct (same_path ux ug); [reflexivity | assumption]. }
    assert (B1 : busy m1 g = false) by (rewrite (frame_busy m m1 g W W1 K); assumption).
    destruct (keep_parts m1 g v hg hu1 (wf_keepable m1 W1) P1 H1g Ng H1u B1) as (At3 & Aw3 & Av3 & _ & _ & L3 & Lf3 & Af3).
    destruct (leaves_parts m2 t i2 b r hx hux2 W2 P2 Hi2 H2x Nx H2u A2) as (At4 & Aw4 & Av4 & L4 & Lf4 & Af4).
    fold x ux in At4, Aw4, Af4. fold ug in Af3.
    apply alike_parts; try assumption; try apply W3; try apply W4.
    + rewrite At3, At4, Aw1, At1, Aw2.
      assert (At2' : tasks m2 = resumed (awaiting m) g (Ok v) (keep_at hg) ++ filter (fun _ => true) (tasks m))
        by (rewrite At2, filter_all; [reflexivity | intros; reflexivity]).
      rewrite (without_after m m2 i i2 t _ (fun _ => true) Hi Hi2 At2' eq_refl), (filter_all (fun _ : task => true) (without i (tasks m))) by (intros; reflexivity).
      rewrite !resumed_filter.
      * rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
      * intros e _ Ek. rewrite Ek. rewrite ?(same_path_false _ _ Nxg), ?(same_path_false _ _ (not_eq_sym Nxg)). reflexivity.
      * intros e _ Ek. rewrite Ek. rewrite ?(same_path_false _ _ Nxg), ?(same_path_false _ _ (not_eq_sym Nxg)). reflexivity.
    + rewrite Aw3, Aw4, Aw1, Aw2.
      rewrite (filter_compose _ _ (fun e => negb (same_path (fst (fst e)) x) && negb (same_path (fst (fst e)) g))).
      * rewrite (filter_compose _ _ (fun e => negb (same_path (fst (fst e)) x) && negb (same_path (fst (fst e)) g))); [reflexivity |].
        intros e _. reflexivity.
      * intros e _. apply andb_comm.
    + rewrite Av3, Av4, Av2, Av1. reflexivity.
    + assert (Dis : forall f, find (layer hx) f = None \/ find (layer hg) f = None).
      { intro f. destruct (find (layer hx) f) eqn:E; [right | left; reflexivity].
        apply (layers_disjoint m W P L S x hx g hg f Hx Nx Hg Ng Xg Gx). congruence. }
      intro y. rewrite Af3, Af4, Af2, Af1.
      destruct (same_path y g) eqn:Yg; destruct (same_path y x) eqn:Yx;
        try (apply same_path_true in Yg; apply same_path_true in Yx; congruence).
      * destruct (same_path y ux) eqn:Yu; [apply same_path_true in Yg, Yu; congruence | exact I].
      * apply same_path_true in Yx. subst y. destruct (same_path x ug) eqn:E; [apply same_path_true in E; congruence | exact I].
      * destruct (same_path y ug) eqn:Yu2, (same_path y ux) eqn:Yu1.
        -- apply same_path_true in Yu2, Yu1. subst y. assert (Eu' : ux = ug) by congruence.
           subst hu1 hux2. rewrite <- Eu', same_path_refl.
           assert (Ehu : hux = hu).
           { pose proof Hux as H1. pose proof Hu as H2. change (find_group m ux = Some hux) in H1.
             change (find_group m ug = Some hu) in H2. rewrite Eu' in H1. congruence. }
           subst hu.
           unfold merge_into, group_alike, layer_alike. simpl. repeat split; try reflexivity.
           ++ intro f. rewrite Lf3, Lf4, <- Eu', same_path_refl. simpl. rewrite Lf1, Lf2. apply merged_swap. apply Dis.
           ++ intro Hc. subst hn2. simpl in Hc |- *. rewrite !in_app_iff in Hc |- *. tauto.
           ++ intro Hc. subst hn2. simpl in Hc |- *. rewrite !in_app_iff in Hc |- *. tauto.
        -- apply same_path_true in Yu2. subst y. subst hu1. rewrite Yu1. simpl.
           apply group_alike_layers; [| reflexivity]. intro f. rewrite Lf3, Lf2, Yu1. reflexivity.
        -- apply same_path_true in Yu1. subst y. subst hux2. rewrite Yu2. simpl.
           unfold merge_into. apply group_alike_layers; [| reflexivity]. intro f. rewrite Lf1, Lf4, Yu2. reflexivity.
        -- apply opt_alike_refl.
Qed.

End Leaves.

Lemma leaves_frame m t i g b r m1 :
  simple_decl declare -> reached m -> nth_error (tasks m) i = Some t -> within m (group_of t) g = false ->
  find_group m g <> None -> g <> [] -> stack t = [BlockOf b] -> answering_free m i t = false ->
  m1 = apply_tedit m i t (Leaves b r) -> reached m1 -> frame_kept m m1 g.
Proof. intros D R Hi Xg Fg Ng _ A E1 R1. apply (leaves_frame_proof m t i b r g D R Hi Xg Fg Ng A m1 E1 R1). Qed.

Lemma leaves_commute m t i g hg b r m1 m2 i2 :
  simple_decl declare -> reached m -> nth_error (tasks m) i = Some t -> within m (group_of t) g = false ->
  find_group m g = Some hg -> g <> [] -> settled m g = true -> stack t = [BlockOf b] -> answering_free m i t = false ->
  m1 = apply_tedit m i t (Leaves b r) -> reached m1 ->
  m2 = apply_plan m g (said_of m g hg) (plan_of m g hg) -> reached m2 -> nth_error (tasks m2) i2 = Some t ->
  answering_free m2 i2 t = false ->
  reached (apply_plan m1 g (said_of m1 g hg) (plan_of m g hg)) -> reached (apply_tedit m2 i2 t (Leaves b r)) ->
  alike (apply_plan m1 g (said_of m1 g hg) (plan_of m g hg)) (apply_tedit m2 i2 t (Leaves b r)).
Proof.
  intros D R Hi Xg Hg Ng Sg _ A E1 R1 E2 R2 Hi2 A2 R3 R4.
  apply (leaves_commute_proof m t i b r g D R Hi Xg ltac:(congruence) Ng A hg m1 m2 i2 Hg Sg E1 R1 E2 R2 Hi2 A2 R3 R4).
Qed.

Lemma fails_absorb m t i g hg why m2 i2 :
  simple_decl declare -> reached m -> nth_error (tasks m) i = Some t -> within m (group_of t) g = false ->
  find_group m g = Some hg -> g <> [] -> within m g (group_of t) = true ->
  m2 = apply_plan m g (said_of m g hg) (plan_of m g hg) -> reached m2 -> nth_error (tasks m2) i2 = Some t ->
  reached (conflict m (group_of t) why) -> reached (conflict m2 (group_of t) why) ->
  alike (conflict m (group_of t) why) (conflict m2 (group_of t) why).
Proof.
  intros D R Hi Xg Hg Ng Gx E2 R2 Hi2 R1 R4.
  destruct (reached_all m D R) as (W & P & L & S). pose proof W as (T & Nm & _).
  destruct (reached_all m2 D R2) as (W2 & P2 & _). destruct (reached_all _ D R1) as (W1 & P1 & _). destruct (reached_all _ D R4) as (W4 & P4 & _).
  rewrite (conflict_plan m _ why P) in W1, P1 |- *. rewrite (conflict_plan m2 _ why P2) in W4, P4 |- *.
  set (x := group_of t) in *.
  assert (Hin : In t (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Fx : find_group m x <> None) by (apply (in_groups_task m W); assumption).
  assert (Fg : find_group m g <> None) by congruence.
  assert (Nxg : x <> g) by (intro E; subst; rewrite within_refl in Xg; discriminate).
  assert (In_x : forall y, find_group m y <> None -> within m y g = true -> within m y x = true)
    by (intros y Fy Wy; apply (within_trans m y g x T Fy Wy Gx)).
  assert (Ug : within m (up_of m g) x = true).
  { apply within_up in Gx; [| exact T | assumption | assumption]. destruct Gx as [E | E]; [congruence | assumption]. }
  pose proof P as (_ & Px & _). pose proof P2 as (_ & Px2 & _).
  destruct (ended_said_parts m (said m) x (Some why) (Refused taken_back) Px) as (At1 & Aw1 & Af1 & Av1 & _).
  destruct (ended_said_parts m2 (said m2) x (Some why) (Refused taken_back) Px2) as (At4 & Aw4 & Af4 & Av4 & _).
  rewrite ended_awaiting_one in Aw1, Aw4.
  pose proof (plan_of_ok m W P g hg Hg) as Og.
  destruct (plan_of m g hg) as [c w r | v] eqn:Pg; simpl in E2, Og.
  { destruct Og as [Fc Cg].
    destruct (ended_said_parts m (said_of m g hg) c w r Px) as (At2 & Aw2 & Af2 & Av2 & _); rewrite <- E2 in At2, Aw2, Af2, Av2.
    rewrite ended_awaiting_one in Aw2.
    assert (Cx : within m c x = true) by (apply In_x; assumption).
    assert (Nc : c <> []) by (apply (group_ne_root m W g Fg Ng c Cg)).
    assert (Xc : within m x c = false) by (destruct (within m x c) eqn:E; [rewrite <- Xg; symmetry; apply (within_trans m x c g T Fx E Cg) | reflexivity]).
    assert (Wi : forall y a, find_group m y <> None -> within m y c = false -> within m2 y a = within m y a)
      by (intros y a Fy Wy; unfold within; rewrite (chain_ends m m2 c y T (proj1 W2) Af2 Fy Wy); reflexivity).
    apply alike_parts; try assumption; try apply W1; try apply W4.
  - (* tasks, a group ended *)
    rewrite At1, At4, At2, Aw2.
    rewrite resumed_filter.
    2: { intros e He Ek. rewrite Ek. destruct (same_path x c) eqn:Es; [apply same_path_true in Es; subst; rewrite within_refl in Xc; discriminate |].
         destruct (find_group_found m x Fx) as [hx Hx]. rewrite (waiter_group m W x hx e Hx He Ek).
         assert (Ux : up hx = up_of m x) by (unfold up_of; rewrite Hx; reflexivity). rewrite Ux.
         destruct (within m (up_of m x) c) eqn:E; [| reflexivity]. exfalso.
         assert (within m x c = true) by (apply within_up; [exact T | assumption | destruct S as (_ & _ & _ & S4 & _); apply S4; assumption | right; assumption]).
         congruence. }
    rewrite filter_app. rewrite (filter_none _ (resumed _ c _ _)).
    2: { intros u Hu. destruct (find_group_found m c Fc) as [hc Hc].
         rewrite (resumed_group m W _ c hc r None u Hc (fun e He => He) Hu).
         assert (U : up hc = up_of m c) by (unfold up_of; rewrite Hc; reflexivity). rewrite U.
         assert (Fu : find_group m (up_of m c) <> None) by (apply (chain_found m c T Fc); rewrite (chain_up m c T Fc Nc); right; apply chain_head).
         rewrite (Wi _ x Fu (up_not_within m c T Fc Nc)).
         apply within_up in Cx; [| exact T | assumption | assumption].
         destruct Cx as [E | E]; [subst; rewrite within_refl in Xc; discriminate | rewrite E; reflexivity]. }
    simpl. rewrite (filter_compose _ _ (fun u => negb (within m (group_of u) x))); [reflexivity |].
    intros u Hu. assert (Fu : find_group m (group_of u) <> None) by (apply (in_groups_task m W); assumption).
    destruct (within m (group_of u) c) eqn:E; simpl.
    + rewrite andb_false_r. rewrite (within_trans m _ c x T Fu E Cx). reflexivity.
    + rewrite andb_true_r, (Wi _ x Fu E). reflexivity.
  - (* waiters, a group ended *)
    rewrite Aw1, Aw4, Aw2. rewrite (filter_compose _ _ (fun e => negb (same_path (fst (fst e)) x) && negb (within m (group_of (snd e)) x))); [reflexivity |].
    intros e He. pose proof (waiter_task_found m W e He) as Fe.
    destruct (negb (same_path (fst (fst e)) c) && negb (within m (group_of (snd e)) c)) eqn:K; simpl.
    + apply andb_true_iff in K as [_ K]. apply negb_true_iff in K. rewrite (Wi _ x Fe K), andb_true_r. reflexivity.
    + rewrite andb_false_r. apply andb_false_iff in K as [K | K]; apply negb_false_iff in K.
      * apply same_path_true in K. destruct (find_group_found m c Fc) as [hc Hc].
        rewrite (waiter_group m W c hc e Hc He K).
        assert (U : up hc = up_of m c) by (unfold up_of; rewrite Hc; reflexivity). rewrite U.
        apply within_up in Cx; [| exact T | assumption | assumption].
        destruct Cx as [E | E]; [subst; rewrite within_refl in Xc; discriminate | rewrite E, andb_false_r; reflexivity].
      * rewrite (within_trans m _ c x T Fe K Cx), andb_false_r. reflexivity.
  - (* verdicts, a group ended *)
    rewrite Av1, Av4, Av2.
    assert (V : verdict_of m c r = []).
    { pose proof Cx as Cx'. apply within_up in Cx'; [| exact T | assumption | assumption].
      destruct Cx' as [E | E]; [subst; rewrite within_refl in Xc; discriminate |].
      unfold verdict_of, kind_of. destruct (find_group m c) as [hc |] eqn:Hc; [| reflexivity].
      destruct (kind hc) eqn:Kc; try reflexivity. exfalso. apply find_group_some in Hc as [Hcin Hid].
      destruct S as (_ & _ & _ & S4 & S6 & _). pose proof (S6 hc q Hcin Kc) as Uc.
      unfold up_of in E. rewrite <- Hid, (find_group_in m hc Nm Hcin), Uc in E.
      apply within_chain in E. unfold chain in E. destruct (length (groups m)); simpl in E; [destruct E as [E | []]; apply (S4 t Hin); auto |].
      pose proof T as (_ & Hr & _). rewrite Hr in E. simpl in E. destruct E as [E | []]. apply (S4 t Hin). auto. }
    assert (Vx : verdict_of m2 x (Refused taken_back) = verdict_of m x (Refused taken_back))
      by (unfold verdict_of, kind_of; rewrite Af2, Xc; reflexivity).
    rewrite V, Vx. reflexivity.
  - (* groups, a group ended *)
    intro y. rewrite Af1, Af4, Af2.
    destruct (find_group m y) as [hy |] eqn:Fy; [| destruct (within m2 y x), (within m y x), (within m y c); exact I].
    destruct (within m y c) eqn:Yc.
    + assert (Yx : within m y x = true) by (apply (within_trans m y c x T ltac:(congruence) Yc Cx)). rewrite Yx.
      destruct (within m2 y x); exact I.
    + rewrite (Wi y x ltac:(congruence) Yc). apply opt_alike_refl.
  }
  { assert (B : busy m g = false) by assumption.
    destruct (find_group_found m (up hg)) as [hu Hu].
    { pose proof T as (_ & _ & Ht & _). apply find_group_some in Hg as Hg'. destruct Hg' as [Hgin Hid]. apply (Ht hg Hgin). congruence. }
    destruct (keep_parts m g v hg hu (wf_keepable m W) P Hg Ng Hu B) as (At2 & Aw2 & Av2 & _ & _ & L2 & Lf2 & Af2).
    rewrite <- E2 in At2, Aw2, Av2, Af2.
    assert (Eu : up_of m g = up hg) by (unfold up_of; rewrite Hg; reflexivity).
    assert (Wi : forall y a, find_group m y <> None -> within m y g = false -> within m2 y a = within m y a)
      by (intros y a Fy Wy; unfold within;
          rewrite (chain_keeps m m2 g (up hg) hu (Group (gid hu) (up hu) (kind hu) L2 (made hg ++ made hu) (main hu) (ends hu)) y T (proj1 W2) Hu eq_refl Af2 Fy Wy);
          reflexivity).
    apply alike_parts; try assumption; try apply W1; try apply W4.
  - (* tasks, a group kept *)
    rewrite At1, At4, At2, Aw2.
    rewrite resumed_filter by (intros e _ Ek; rewrite Ek; destruct (same_path x g) eqn:Es; [apply same_path_true in Es; contradiction | reflexivity]).
    rewrite filter_app. rewrite (filter_none _ (resumed _ g _ _)).
    2: { intros u Hu'. rewrite (resumed_group m W _ g hg (Ok v) _ u Hg (fun e He => He) Hu'). rewrite <- Eu.
         assert (Fu : find_group m (up_of m g) <> None) by (rewrite Eu, Hu; discriminate).
         rewrite (Wi _ x Fu (up_not_within m g T Fg Ng)), Ug. reflexivity. }
    simpl. rewrite (filter_ext_in (fun u => negb (within m2 (group_of u) x)) (fun u => negb (within m (group_of u) x))); [reflexivity |].
    intros u Hu'. assert (Fu : find_group m (group_of u) <> None) by (apply (in_groups_task m W); assumption).
    destruct (busy_false m g B) as [Bt _]. rewrite (Wi _ x Fu (Bt u Hu')). reflexivity.
  - (* waiters, a group kept *)
    rewrite Aw1, Aw4, Aw2. rewrite (filter_compose _ _ (fun e => negb (same_path (fst (fst e)) x) && negb (within m (group_of (snd e)) x))); [reflexivity |].
    intros e He. pose proof (waiter_task_found m W e He) as Fe.
    destruct (same_path (fst (fst e)) g) eqn:K; simpl.
    + rewrite andb_false_r. apply same_path_true in K. rewrite (waiter_group m W g hg e Hg He K), <- Eu, Ug, andb_false_r. reflexivity.
    + rewrite andb_true_r. assert (Ne : fst (fst e) <> g) by (intro E; rewrite E, same_path_refl in K; discriminate).
      rewrite (Wi _ x Fe (waiter_outside_empty m W g e Fg Ng B He Ne)). reflexivity.
  - (* verdicts, a group kept *)
    rewrite Av1, Av4, Av2.
    assert (Vx : verdict_of m2 x (Refused taken_back) = verdict_of m x (Refused taken_back)).
    { unfold verdict_of, kind_of. rewrite Af2. destruct (same_path x g) eqn:E; [apply same_path_true in E; contradiction |].
      destruct (same_path x (up hg)) eqn:E'; [| reflexivity]. apply same_path_true in E'. rewrite E', Hu. reflexivity. }
    rewrite Vx. reflexivity.
  - (* groups, a group kept *)
    intro y. rewrite Af1, Af4, Af2.
    destruct (same_path y g) eqn:Yg.
    + apply same_path_true in Yg. subst y. rewrite Gx. destruct (within m2 g x); exact I.
    + destruct (same_path y (up hg)) eqn:Yu.
      * apply same_path_true in Yu. subst y. rewrite <- Eu, Ug.
        assert (Fu : find_group m (up_of m g) <> None) by (rewrite Eu, Hu; discriminate).
        rewrite (Wi _ x Fu (up_not_within m g T Fg Ng)), Ug. exact I.
      * destruct (find_group m y) as [hy |] eqn:Fy; [| destruct (within m2 y x), (within m y x); exact I].
        assert (Fy' : find_group m y <> None) by congruence.
        assert (Yg' : within m y g = false).
        { destruct (within m y g) eqn:E; [| reflexivity]. rewrite (empty_inside m g y B Fy' E), same_path_refl in Yg. discriminate. }
        rewrite (Wi y x Fy' Yg'). apply opt_alike_refl.
  }
Qed.

Theorem diamond_task_group_plain_proof m i t h m1 m2 :
  simple_decl declare -> reached m ->
  nth_error (tasks m) i = Some t -> step_task m i t = Some m1 ->
  In h (groups m) -> gid h <> [] -> group_step m (gid h) = Some m2 -> meet improve final cells_of rule declare m1 m2.
Proof.
  intros D R Hi St Hh Nh G2.
  destruct (reached_all m D R) as (W & P & L & S). pose proof W as (T & Nm & _).
  pose proof (enabled_task improve final cells_of rule declare m i t m1 Hi St) as E1.
  pose proof (reached_step m m1 R E1) as R1.
  destruct (group_step_reached m h m2 D R Hh Nh G2) as (Sg & Fg & E2 & R2).
  set (g := gid h) in *.
  assert (Fg' : find_group m g <> None) by congruence.
  pose proof (step_outside m g t i m1 P Sg Hi St) as Xg.
  pose proof (plan_of_ok m W P g h Fg) as Og.
  destruct (reached_all m2 D R2) as (W2 & P2 & _ & S2). destruct (reached_all m1 D R1) as (W1 & P1 & _ & S1).
  assert (RM : exists i2, nth_error (tasks m2) i2 = Some t /\ reads_more m m2 i i2 t).
  { destruct (plan_of m g h) as [c w r | v] eqn:Pg; simpl in Og.
    - destruct Og as [Fc Cg]. apply (ends_reads m t i D R Hi g c w r (said_of m g h) m2); try assumption.
    - apply (keeps_reads m t i D R Hi g h v m2); assumption. }
  destruct RM as [i2 [Hi2 RM]].
  destruct (task_replay m m2 i i2 t m1 D W P P2 S Hi Hi2 RM St) as (e & Em1 & St2 & Ok).
  pose proof (enabled_task improve final cells_of rule declare m2 i2 t _ Hi2 St2) as E4.
  pose proof (reached_step m2 _ R2 E4) as R4.
  (* the group's step after the task's, where the task's edit leaves it *)
  assert (After : frame_kept m m1 g ->
                  exists m3, In m3 (enabled m1) /\ m3 = apply_plan m1 g (said_of m1 g h) (plan_of m g h) /\ reached m3).
  { intro K. pose proof (frame_step m m1 g W W1 P P1 Fg' K h Fg Sg) as G1.
    assert (Hg1 : find_group m1 g = Some h) by (rewrite (frame_find_inside m m1 g K g (within_refl m g)); assumption).
    apply find_group_some in Hg1 as [Hin1 Hid1].
    pose proof (enabled_group improve final cells_of rule declare m1 h _ Hin1 Nh G1) as E3.
    eexists. split; [exact E3 | split; [reflexivity | apply (reached_step m1 _ R1 E3)]]. }
  unfold meet, at_most_one.
  destruct (local_of t e) as [[mz ts] |] eqn:Le.
  - (* an edit of the task's own group *)
    assert (A1 : m1 = apply_local m i mz ts) by (rewrite Em1; apply apply_local_tedit; assumption).
    assert (A4 : apply_tedit m2 i2 t e = apply_local m2 i2 mz ts) by (apply apply_local_tedit; assumption).
    assert (Fts : Forall (fun u => group_of u = group_of t) ts).
    { destruct e; simpl in Le; try discriminate; injection Le as <- <-; simpl in Ok; try tauto; constructor. }
    assert (Gs : forall z F, mz = Some (z, F) -> z = group_of t /\ (forall h, gid (F h) = gid h /\ up (F h) = up h /\ kind (F h) = kind h)).
    { intros z F E. destruct e; simpl in Le; try discriminate; injection Le as <- <-; try discriminate; injection E as <- <-;
        (split; [simpl in Ok; try tauto; reflexivity | intro; repeat split]). }
    assert (K : frame_kept m m1 g).
    { apply (local_frame m t i D R Hi g mz ts m1 Xg Fg' Nh Fts); [| assumption].
      intros z F E. destruct (Gs z F E) as [Ez GF]. split; [assumption | split; [assumption |]].
      intros hz Hz. destruct e; simpl in Le; try discriminate; injection Le as <- <-; try discriminate; injection E as <- <-.
      - (* a hole made *)
        split; [intros; reflexivity |]. intros f c Ef M. simpl. split; [intros [Ec | Hc]; [| assumption] | intro; right; assumption].
        exfalso. subst c. destruct (made_inside_made m g f n Ef M) as (h2 & Hin2 & Wh2 & C2).
        pose proof W1 as (_ & _ & One1 & _).
        assert (Nh2 : gid h2 <> group_of t) by (intro E0; rewrite E0 in Wh2; congruence).
        assert (F1 : find_group m1 (gid h2) = Some h2).
        { destruct (local_shape_parts m i _ _ m1 (fun z F E => proj2 (Gs z F E)) A1) as (_ & _ & _ & _ & _ & _ & _ & Af).
          rewrite Af. cbn beta iota. destruct (same_path (gid h2) (group_of t)) eqn:Es; [apply same_path_true in Es; contradiction |].
          apply find_group_in; [exact Nm | assumption]. }
        assert (F1x : find_group m1 (group_of t) = Some (made_more hz n)).
        { destruct (local_shape_parts m i _ _ m1 (fun z F E => proj2 (Gs z F E)) A1) as (_ & _ & _ & _ & _ & _ & _ & Af).
          rewrite Af. cbn beta iota. rewrite same_path_refl, Hz. reflexivity. }
        apply find_group_some in F1 as [In1 _]. apply find_group_some in F1x as [In1x Id1x].
        pose proof (One1 n _ _ In1x In1 (or_introl eq_refl) C2) as Eg. simpl in Id1x, Eg. congruence.
      - (* a fact told *)
        split; [| intros; reflexivity]. intros f Rf. simpl.
        destruct (Nat.eqb f c) eqn:Efc; [| reflexivity]. apply Nat.eqb_eq in Efc. subst f.
        simpl in Ok. destruct Ok as [_ Mh]. rewrite (made_here_irrelevant m t i g c D R Hi Xg Mh) in Rf. discriminate.
      - split; intros; reflexivity. }
    destruct (After K) as (m3 & E3 & Em3 & R3).
    exists m3, (apply_tedit m2 i2 t e). split; [right; exact E3 | split; [right; exact E4 |]].
    destruct (reached_all m3 D R3) as (W3 & P3 & _). destruct (reached_all _ D R4) as (W4 & P4 & _).
    rewrite A4 in W4, P4 |- *. rewrite E2 in *.
    destruct (plan_of m g h) as [c w r | v] eqn:Pg; simpl in Og.
    + destruct Og as [Fc Cg].
      apply (local_ends m t i D R Hi g c w r (said_of m g h) (said_of m1 g h) mz ts m1 _ m3 i2 _ Xg Fg' Nh Fc Cg Fts Gs A1 eq_refl Em3 Hi2 eq_refl);
        assumption.
    + assert (B : busy m g = false).
      { unfold plan_of in Pg. destruct (main h) as [[v' | d] |]; try discriminate. destruct (busy m g) eqn:B; [discriminate | reflexivity]. }
      apply (local_keeps m t i D R Hi g h v mz ts m1 (keep m g v) m3 i2 (apply_local (keep m g v) i2 mz ts) Fg Nh B Xg Fts Gs); try assumption; try reflexivity.
      * intros z F hu L1 L1' E Ez Hz Lf Lf'.
        destruct e; simpl in Le; try discriminate; injection Le as <- <-; try discriminate; injection E as <- <-.
        -- unfold merge_into, made_more, group_alike, layer_alike. simpl. repeat split; try reflexivity.
           ++ intro f. rewrite Lf, Lf'. reflexivity.
           ++ intro Hc. simpl in *. repeat rewrite in_app_iff in *. simpl in *. repeat rewrite in_app_iff in *. tauto.
           ++ intro Hc. simpl in *. repeat rewrite in_app_iff in *. simpl in *. repeat rewrite in_app_iff in *. tauto.
        -- simpl in Ok. destruct Ok as [_ Mh].
           pose proof (made_here_not_layer m t i D R Hi g h c Fg Nh Xg Mh) as Nc.
           unfold merge_into, told_group, group_alike, layer_alike. simpl. repeat split; try reflexivity; try tauto.
           intro f. rewrite Lf'. simpl. destruct (Nat.eqb f c) eqn:Efc; [apply Nat.eqb_eq in Efc; subst f; rewrite Nc; reflexivity |].
           rewrite Lf. reflexivity.
        -- unfold merge_into, body_ended, group_alike, layer_alike. simpl. repeat split; try reflexivity; try tauto.
           intro f. rewrite Lf, Lf'. reflexivity.
      * rewrite (frame_busy m m1 g W W1 K). assumption.
  - destruct e as [ | | | | why | b r | body k kd]; simpl in Le; try discriminate.
    + (* the task's attempt fails *)
      simpl in Em1, St2 |- *. destruct (within m g (group_of t)) eqn:Gx.
      * exists m1, (conflict m2 (group_of t) why). split; [left; reflexivity | split; [right; exact E4 |]].
        rewrite Em1. apply (fails_absorb m t i g h why m2 i2 D R Hi Xg Fg Nh Gx E2 R2 Hi2); [rewrite <- Em1 |]; assumption.
      * assert (Hin : In t (tasks m)) by (eapply nth_error_In; eassumption).
        assert (Fx : find_group m (group_of t) <> None) by (apply (in_groups_task m W); assumption).
        destruct (find_group_found m _ Fx) as [hx Hx].
        assert (Nx : group_of t <> []) by (destruct S as (_ & _ & _ & S4 & _); apply S4; assumption).
        rewrite (conflict_plan m _ why P) in Em1.
        assert (K : frame_kept m m1 g).
        { rewrite Em1. change (ended (with_said m (said m)) (group_of t) (Some why) (Refused taken_back))
                         with (apply_plan m (group_of t) (said m) (Ends (group_of t) (Some why) (Refused taken_back))).
          apply (plan_frame m W P L S (group_of t) hx g); try assumption; [split; [assumption | apply within_refl] | |];
            change (apply_plan m (group_of t) (said m) (Ends (group_of t) (Some why) (Refused taken_back))) with
                   (ended (with_said m (said m)) (group_of t) (Some why) (Refused taken_back)); rewrite <- Em1; assumption. }
        destruct (After K) as (m3 & E3 & Em3 & R3).
        exists m3, (conflict m2 (group_of t) why). split; [right; exact E3 | split; [right; exact E4 |]].
        destruct (reached_all m3 D R3) as (W3 & P3 & _). destruct (reached_all _ D R4) as (W4 & P4 & _).
        simpl in W4, P4. rewrite (conflict_plan m2 _ why P2) in W4, P4 |- *. rewrite E2 in *.
        destruct (plan_of m g h) as [c w r | v] eqn:Pg; simpl in Og |- *.
        -- destruct Og as [Fc Cg]. subst m3. simpl.
           eapply (ends_ends m W P (group_of t) g (group_of t) (Some why) (Refused taken_back) c w r (said m) (said_of m1 g h) _ (said_of m g h) m1);
             try reflexivity; try eassumption.
           all: try apply within_refl.
        -- assert (B : busy m g = false).
           { unfold plan_of in Pg. destruct (main h) as [[v' | d] |]; try discriminate. destruct (busy m g) eqn:B; [discriminate | reflexivity]. }
           subst m3. simpl.
           eapply (ends_keeps m W P (group_of t) g h (group_of t) (Some why) (Refused taken_back) v (said m) _ m1); try reflexivity; try eassumption.
           ++ apply within_refl.
           ++ rewrite (frame_busy m m1 g W W1 K). assumption.
    + (* a block's question leaves *)
      simpl in Ok. destruct Ok as [Es Af].
      assert (K : frame_kept m m1 g) by (apply (leaves_frame m t i g b r m1 D R Hi Xg Fg' Nh Es Af Em1 R1)).
      destruct (After K) as (m3 & E3 & Em3 & R3).
      exists m3, (apply_tedit m2 i2 t (Leaves b r)). split; [right; exact E3 | split; [right; exact E4 |]].
      assert (A2 : answering_free m2 i2 t = false) by (destruct RM as (_ & _ & _ & _ & _ & _ & _ & _ & Ra); apply Ra; assumption).
      rewrite Em3. apply (leaves_commute m t i g h b r m1 m2 i2 D R Hi Xg Fg Nh Sg Es Af Em1 R1 E2 R2 Hi2 A2); [rewrite <- Em3 |]; assumption.
    + (* an attempt opens *)
      simpl in Ok, Em1, St2 |- *.
      assert (K : frame_kept m m1 g) by (apply (opens_frame m t i g body k kd m1 D R Hi Xg Fg' Nh Ok Em1 R1)).
      destruct (After K) as (m3 & E3 & Em3 & R3).
      exists m3, (attempted m2 i2 t body k kd). split; [right; exact E3 | split; [right; exact E4 |]].
      rewrite Em3. rewrite Em1 in Em3, R1 |- *.
      apply (opens_commute m t i g h body k kd _ m2 i2 D R Hi Xg Fg Nh Sg Ok eq_refl R1 E2 R2 Hi2); [rewrite <- Em3 |]; assumption.
Qed.

End DiamondGroups.

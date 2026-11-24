(* What a machine a conductor's run comes to keeps true.

   `../Machine.v`'s steps keep these true of every machine reached from a
   conductor, and of no arbitrary machine: the order theorems
   (Independence.v and the files beside it) take them as what they rest
   on. They are stated here, admitted until proved, each by induction on
   the steps from the conductor; Axioms.v does not print them.

   - `tree`: the groups form a tree under Root: Root is a group, its own
     up, every other group's up is a group, and following ups from any
     group comes to Root.
   - `chain_same`: a group's chain is the same in two trees that give
     each group on it the same up; so a step that adds or takes away
     groups off that chain leaves it alone.
   - `names_once`: no two groups have one name.
   - `one_maker`: no hole is made by two groups.
   - `no_block_after_verdict`: a block's group is not open once the block
     has a verdict.
   - `trial_holds_frame`: while a trial is open, its frame holds no task
     and no group but the trial: everything was taken into it.
   - `waiter_in_parent`: the task waiting for an attempt is in the group
     around it.
   - `waiters_once`, `waiters_live`, `waited_for`: each group but Root
     and a block's has one waiter, and each waiter's group is open.
   - `in_groups`: every task and item is in an open group.
   - `asides_once`, `asides_live`: each open trial is set aside once,
     and only open trials are.
   - `openers_apart`, `items_apart`: the least of them is never a tie.
   - `one_try`: one try and one group for each block.
   - `consistent`: what the layers from a group out to the innermost
     round hold of a fact joins; a round meets its frame only where it is
     kept, so past a round nothing is asked.
   - `reads_join`: what a read sees of a fact joins.
   - `gives_back_inside`: what a trial gives back, where it fails, lands
     inside its frame. *)
From Stdlib Require Import List Arith Bool.
From Proof Require Import Design Machine.
Import ListNotations.

Section Invariants.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable whole : nat -> option nat.
Variable cells_of : nat -> list nat.
Variable shape_of : nat -> shape.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Local Abbreviation enabled := (enabled improve final whole cells_of shape_of rule declare).

(* A step of a task or of a group, whether or not a frozen fact has moved:
   the machine's step where none has. *)
Definition stepped (m m1 : machine) :=
  (exists i t, nth_error (tasks m) i = Some t /\ step_task improve final cells_of shape_of rule declare m i t = Some m1) \/
  (exists h, In h (groups m) /\ gid h <> [] /\ group_step improve final whole cells_of shape_of rule declare m (gid h) = Some m1).

(* Steps taken in any order, the fault included: where a write has moved
   a fact a group froze, the only step enabled is the fault, which leaves
   Root alone, as a run whose blocks have all left. What is kept true is
   kept by the steps of tasks and groups there too (`reaches_past`). *)
Inductive reaches : machine -> machine -> Prop :=
  | reaches_here m : reaches m m
  | reaches_step m m1 m2 : In m1 (enabled m) -> reaches m1 m2 -> reaches m m2
  | reaches_past m m1 m2 : stepped m m1 -> reaches m1 m2 -> reaches m m2.

(* What a conductor is given: facts of blocks that have answered, as the
   store holds them. A cell is never given: it is made by the run. *)
Definition given_left (given : list (nat * nat)) (answered : list (nat * result)) :=
  forall f v, In (f, v) given -> exists b n, fact_of_code f = Owned b n /\ existsb (fun e => Nat.eqb (key_of (fst e) []) b) answered = true.

(* A machine a conductor's run comes to; a conductor asks each block
   once. *)
Definition reached (m : machine) :=
  exists blocks given answered, given_left given answered /\ reaches (conductor blocks given answered) m.

Definition tree (m : machine) :=
  find_group m [] <> None /\ up_of m [] = [] /\
  (forall h, In h (groups m) -> gid h <> [] -> find_group m (up h) <> None /\ up h <> gid h) /\
  (forall h, In h (groups m) -> In [] (chain m (gid h))).

(* The chain of [g] in a tree is read off the ups along it, whatever the
   other groups are. *)
Lemma same_path_true a b : same_path a b = true <-> a = b.
Proof.
  revert b; induction a as [| x a IH]; intros [| y b]; simpl; split; intro H; try discriminate; try reflexivity.
  - apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H1. apply IH in H2. subst. reflexivity.
  - injection H as -> ->. rewrite Nat.eqb_refl. apply IH. reflexivity.
Qed.

Lemma find_group_some m g h : find_group m g = Some h -> In h (groups m) /\ gid h = g.
Proof.
  unfold find_group. intro H. apply find_some in H as [H1 H2]. apply same_path_true in H2. auto.
Qed.

(* Past Root, more fuel climbs no further. *)
Lemma climb_stable n k m g : In [] (climb n m g) -> up_of m [] = [] -> climb (n + k) m g = climb n m g.
Proof.
  intros Hin Hroot; revert g Hin; induction n as [| n IH]; intros g Hin.
  - simpl in Hin. destruct Hin as [Heq | []]; subst g. destruct k; simpl; [reflexivity | rewrite Hroot; reflexivity].
  - simpl in *. destruct (same_path (up_of m g) g) eqn:E; [reflexivity |].
    destruct Hin as [Heq | Hin]; [subst g; rewrite Hroot in E; discriminate |]. rewrite IH; auto.
Qed.

(* A climb reads only the ups along it. *)
Lemma climb_agree n m m' g : (forall x, In x (climb n m g) -> up_of m' x = up_of m x) -> climb n m' g = climb n m g.
Proof.
  revert g; induction n as [| n IH]; intros g H; simpl; [reflexivity |].
  assert (Hg : up_of m' g = up_of m g) by (apply H; simpl; destruct (same_path (up_of m g) g); left; reflexivity).
  rewrite Hg. destruct (same_path (up_of m g) g) eqn:E; [reflexivity |].
  f_equal. apply IH. intros x Hx. apply H. simpl. rewrite E. right. assumption.
Qed.

Lemma tree_root_in m g : tree m -> find_group m g <> None -> In [] (chain m g).
Proof.
  intros (_ & _ & _ & Hall) Hg. destruct (find_group m g) as [h |] eqn:E; [| contradiction].
  apply find_group_some in E as [Hin Heq]. subst g. apply Hall. assumption.
Qed.

Lemma chain_head m g : In g (chain m g).
Proof. unfold chain. destruct (length (groups m)); simpl; [left; reflexivity | destruct (same_path _ _); left; reflexivity]. Qed.

Lemma chain_same m m' g :
  tree m -> tree m' -> find_group m g <> None ->
  (forall x, In x (chain m g) -> up_of m' x = up_of m x /\ (find_group m' x <> None)) ->
  chain m' g = chain m g.
Proof.
  intros Tm Tm' Hg H.
  assert (Hg' : find_group m' g <> None) by (apply (H g (chain_head m g))).
  pose proof (tree_root_in m g Tm Hg) as R. pose proof (tree_root_in m' g Tm' Hg') as R'.
  assert (Root : up_of m [] = []) by apply Tm. assert (Root' : up_of m' [] = []) by apply Tm'.
  unfold chain in *. set (N := length (groups m)) in *. set (N' := length (groups m')) in *.
  rewrite <- (climb_stable N' N m' g R' Root').
  rewrite (climb_agree (N' + N) m m' g).
  - rewrite Nat.add_comm. apply climb_stable; assumption.
  - intros x Hx. rewrite Nat.add_comm, (climb_stable N N' m g R Root) in Hx. apply H. assumption.
Qed.

Definition names_once (m : machine) := NoDup (map gid (groups m)).

Definition one_maker (m : machine) :=
  forall c h1 h2, In h1 (groups m) -> In h2 (groups m) -> In c (made h1) -> In c (made h2) -> gid h1 = gid h2.

Definition no_block_after_verdict (m : machine) :=
  forall h q, In h (groups m) -> kind h = Block q -> ~ In q (map fst (verdicts m)).

Definition trial_holds_frame (m : machine) :=
  forall h, In h (groups m) -> kind h = Trial ->
  (forall t, In t (tasks m) -> group_of t <> up h) /\
  (forall x, In x (groups m) -> up x = up h -> gid x <> up h -> gid x = gid h) /\
  (forall e, In e (items m) -> fst (fst e) <> up h).

(* The waiter of each group other than Root and a block's: one, in the
   group around it. *)
Definition waiter_in_parent (m : machine) :=
  forall g k t h, In (g, k, t) (awaiting m) -> find_group m g = Some h -> group_of t = up h.
Definition waiters_once (m : machine) := NoDup (map (fun e => fst (fst e)) (awaiting m)).
Definition waiters_live (m : machine) := forall e, In e (awaiting m) -> find_group m (fst (fst e)) <> None.
Definition waited_for (m : machine) :=
  forall h, In h (groups m) -> match kind h with Root | Block _ => True | _ => In (gid h) (map (fun e => fst (fst e)) (awaiting m)) end.

(* Every task and item is in a group. *)
Definition in_groups (m : machine) :=
  (forall t, In t (tasks m) -> find_group m (group_of t) <> None) /\
  (forall e, In e (items m) -> find_group m (fst (fst e)) <> None /\ find_group m (group_of (snd e)) <> None).

(* Each open trial set aside once, and only open trials. *)
Definition asides_once (m : machine) := NoDup (map trial_of (aside m)).
Definition asides_live (m : machine) :=
  (forall e, In e (aside m) -> exists h, find_group m (trial_of e) = Some h /\ kind h = Trial) /\
  (forall h, In h (groups m) -> kind h = Trial -> In (gid h) (map trial_of (aside m))).

(* What a trial set aside holds no waiter for the trial itself: the
   trial's name was new when it opened. *)
Definition asides_fresh (m : machine) :=
  forall x ts gs ws its xs, In (Aside x (Saved ts gs ws its xs)) (aside m) -> forall e, In e ws -> fst (fst e) <> x.

(* What the least of them picks is never a tie: openers in a group, and
   items, are at distinct places. *)
Definition openers_apart (m : machine) :=
  NoDup (map (fun t => (group_of t, place_of t)) (filter opener (tasks m))).
Definition items_apart (m : machine) := NoDup (map (fun e => (snd (fst e), place_of (snd e))) (items m)).

(* One try and one group for each block. *)
Definition one_try (m : machine) :=
  NoDup (flat_map (fun h => match kind h with Try b => [b] | _ => [] end) (groups m)) /\
  NoDup (flat_map (fun h => match kind h with Block q => [q] | _ => [] end) (groups m)).

(* What the layers along [gs] hold of [f], all joined; None where a join
   refuses. Pairwise is not enough: three values may join two by two
   and not all together. *)
Fixpoint join_all (f : nat) (vs : list nat) : option (option nat) :=
  match vs with
  | [] => Some None
  | v :: rest =>
      match join_all f rest with
      | Some None => Some (Some v)
      | Some (Some w) => match improve f w v with Some x => Some (Some x) | None => None end
      | None => None
      end
  end.
(* What the layers of [gs] hold of a fact a block owns. A hole's layers
   hold equations, whose join is unification (`layers_agree`). *)
Definition on_groups (m : machine) (gs : list (list nat)) f : list nat :=
  flat_map (fun h => match find (owned_part (layer_of m h)) f with Some v => [v] | None => [] end) gs.

(* A tell is judged against the groups out to the innermost round, so
   no such stretch holds what its join refuses. *)
Definition consistent (m : machine) := forall g f, join_all f (on_groups m (upto_round m (chain m g)) f) <> None.

(* Everything the order theorems take of a machine a conductor reaches;
   the search checks each of them on every state it reaches
   (../search/wide.ml, `check_invariants`). *)
Definition wf (m : machine) :=
  tree m /\ names_once m /\ one_maker m /\ no_block_after_verdict m /\ trial_holds_frame m /\
  waiter_in_parent m /\ waiters_once m /\ waiters_live m /\ waited_for m /\ in_groups m /\
  asides_once m /\ asides_live m /\ asides_fresh m /\ openers_apart m /\ items_apart m /\ one_try m /\
  consistent m.

Theorem reached_invariants m : reached m -> wf m.
Admitted.

(* Every block's fact in a group's layer, Root's aside, was made inside
   the group's frame: a tell of it stands only on a fact made in the
   frame, and a kept group brings its facts with its layer. So two groups
   apart hold block's facts apart. An equation of the holes stands in the
   teller's group whichever holes it names (`equations_around` says
   where they are made). The search checks it on every state reached. *)
Definition layers_home (m : machine) :=
  forall h f v b n, In h (groups m) -> gid h <> [] -> find (layer h) f = Some v -> fact_of_code f = Owned b n ->
  made_inside m (frame_of m (gid h)) f = true.

Theorem reached_layers_home m : reached m -> layers_home m.
Admitted.

(* Three facts of a reached machine's shape: Root is of kind Root, an
   item is kept in its task's group, and a block's group is right under
   Root. *)
Definition shaped (m : machine) :=
  kind_of m [] = Root /\
  (forall e, In e (items m) -> fst (fst e) = group_of (snd e)) /\
  (forall h q, In h (groups m) -> kind h = Block q -> up h = []).

(* What makes a fact: a hole is made by the group that made it, a block's
   facts by its try and its group. *)
Definition makes (x : group) (f : nat) : bool :=
  match fact_of_code f with
  | Made c => existsb (Nat.eqb c) (made x)
  | Owned b _ => match kind x with Try b' => Nat.eqb b b' | Block q => Nat.eqb b (key_of q []) | _ => false end
  end.

(* Stronger than layers_home: every block's fact in a group's layer,
   Root's aside, was made on the group's own way up to its frame. *)
Definition layers_on_way (m : machine) :=
  forall h f v b n, In h (groups m) -> gid h <> [] -> find (layer h) f = Some v -> fact_of_code f = Owned b n ->
  existsb (fun x => match find_group m x with Some y => makes y f | None => false end) (to_frame m (gid h)) = true.

Theorem reached_shaped m : reached m -> shaped m.
Admitted.

(* While a block's try is open, every layer that holds a fact the block
   owns is inside the try: the block's facts are told only in its try,
   and leave it only when the try is kept. The search checks it on every
   state reached. *)
Definition owned_in_try (m : machine) :=
  forall ht b h f v n, In ht (groups m) -> kind ht = Try b -> In h (groups m) -> find (layer h) f = Some v ->
  fact_of_code f = Owned b n -> within m (gid h) (gid ht) = true.

Theorem reached_owned_in_try m : reached m -> owned_in_try m.
Admitted.

(* Root holds a cell only where Root made it: it is given no cell, and a
   block's group kept into it brings the cells it made. So Root holds no
   cell another group makes. The search checks it on every state
   reached. *)
Definition root_cells_home (m : machine) :=
  forall f v c, find (layer_of m []) f = Some v -> fact_of_code f = Made c -> In c (made_of m []).

Theorem reached_root_cells_home m : reached m -> root_cells_home m.
Admitted.

(* Right under Root are only the blocks' groups: every other group opens
   inside a group a task runs in, and a block's group is kept into Root
   only once nothing is inside it. The search checks it on every state
   reached. *)
Definition only_blocks_under_root (m : machine) :=
  forall h, In h (groups m) -> gid h <> [] -> up h = [] -> exists q, kind h = Block q.

Theorem reached_only_blocks_under_root m : reached m -> only_blocks_under_root m.
Admitted.

(* A value a round's read sees, of a block's fact made inside the round,
   stands on a group on the layer's way out that is inside the round and
   makes the fact: a tell in the round is of a fact made on its way, and
   a kept group brings its cells with its layer. So a drop beside the
   layer leaves what the read sees. A hole is read through the bindings
   of the reader's chain (`store_at`), never through `held`, and stands
   in every group that made it, on the reader's way or beside it. The
   search checks it on every state reached. *)
Definition inner_makers_on_way (m : machine) :=
  forall h f v r b n, In h (groups m) -> find (layer h) f = Some v -> fact_of_code f = Owned b n ->
  round_around m (gid h) = Some r -> made_inside m r f = true ->
  existsb (fun x => within m x r && match find_group m x with Some y => makes y f | None => false end) (chain m (gid h)) = true.

Theorem reached_inner_makers_on_way m : reached m -> inner_makers_on_way m.
Admitted.

(* Nothing beside an open trial steps: a trial opens as a step of its
   attempt, which was settled, so everything inside the trial's frame but
   outside the trial's group around is blocked and stays so until the
   trial ends. The search checks it on every state reached
   (`still_beside_trials`). *)
Definition still_beside_trials (m : machine) :=
  forall h, In h (groups m) -> kind h = Trial ->
  (forall i t, nth_error (tasks m) i = Some t -> within m (group_of t) (frame_of m (gid h)) = true ->
               within m (group_of t) (up h) = false -> step_task improve final cells_of shape_of rule declare m i t = None) /\
  (forall x, In x (groups m) -> gid x <> [] -> within m (gid x) (frame_of m (gid h)) = true ->
             within m (gid x) (up h) = false -> group_step improve final whole cells_of shape_of rule declare m (gid x) = None).

Theorem reached_still_beside_trials m : reached m -> still_beside_trials m.
Admitted.

(* A round whose rule answered and moved nothing is kept as it answers:
   a round that holds an answer throws its work away. The search checks it
   on every state reached (`rounds_throw`). *)
Definition rounds_throw (m : machine) :=
  forall h q key x s v, In h (groups m) -> kind h = Round q key x s -> main h = Some (Ok v) ->
  match join_of (declare q) x v with Some y => y <> x | None => True end.

Theorem reached_rounds_throw m : reached m -> rounds_throw m.
Admitted.

Theorem reached_layers_on_way m : reached m -> layers_on_way m.
Admitted.

(* Where tasks run and what they answer: no task runs in Root; a block's
   question answers alone on its frame; a group's body runs in it, or in
   a trial inside it that took it, and only one task answers a group. The
   search checks it on every state reached. *)
Definition bodies (m : machine) :=
  (forall t, In t (tasks m) -> group_of t <> []) /\
  (forall t b rest, In t (tasks m) -> stack t = BlockOf b :: rest -> rest = []) /\
  (forall t g rest, In t (tasks m) -> stack t = MainOf g :: rest -> within m (group_of t) g = true) /\
  (forall i j t u g r1 r2, i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
                           stack t = MainOf g :: r1 -> stack u = MainOf g :: r2 -> False).

Theorem reached_bodies m : reached m -> bodies m.
Admitted.

(* Cells and tries: a cell made is a hole, and a block's try is open
   only before the block has left, inside the block's group. The search
   checks it on every state reached. *)
Definition tries (m : machine) :=
  (forall h c, In h (groups m) -> In c (made h) -> is_hole c = true) /\
  (forall h b, In h (groups m) -> kind h = Try b -> gone m b = false) /\
  (forall h b, In h (groups m) -> kind h = Try b ->
     exists hb q, In hb (groups m) /\ kind hb = Block q /\ key_of q [] = b /\ within m (gid h) (gid hb) = true).

Theorem reached_tries m : reached m -> tries m.
Admitted.

(* What a read sees of a fact: the layers from Root in to the group, but
   those a round keeps provisional (Machine.v `held`). They join: a tell
   stands only on a fact made in its frame, so the layers holding a fact
   lie on one stretch of the way out from its maker. The search checks it
   on every state reached (`reads join`), and so does `Machine::audit`
   at every step. *)
Definition visible (m : machine) g f :=
  filter (fun h => match round_around m h with Some r => made_inside m r f | None => true end) (chain m g).
Definition reads_join (m : machine) := forall g f, join_all f (on_groups m (visible m g f) f) <> None.

Theorem reached_reads_join m : reached m -> reads_join m.
Admitted.

(* What a trial gives back, where it fails, lands inside its frame: what
   it set aside was inside the frame when it opened. The search checks it
   on every state reached. *)
Definition gives_back_inside (m : machine) :=
  forall x ts gs ws its xs, In (Aside x (Saved ts gs ws its xs)) (aside m) ->
  let inside g := within (drop m x None) g (up_of m x) = true in
  let strictly g := inside g /\ g <> up_of m x in
  (forall h, In h gs -> strictly (gid h)) /\ (forall t, In t ts -> inside (group_of t)) /\
  (forall e, In e ws -> strictly (fst (fst e)) /\ inside (group_of (snd e))) /\
  (forall e, In e its -> inside (fst (fst e)) /\ inside (group_of (snd e))) /\
  (forall e, In e xs -> strictly (trial_of e)).

Theorem reached_gives_back_inside m : reached m -> gives_back_inside m.
Admitted.

(* Of the holes. Each equation of a layer names only holes made around
   it: a tell of one waits until they are, and a kept group brings its
   holes with its layer. The search checks it on every state reached
   (`equations around`). *)
Definition equations_around (m : machine) :=
  forall h x v, In h (groups m) -> In (x, v) (equations (layer h)) ->
  made_around m (gid h) (hole_key x) = true /\
  exists hs, holes_of shape_of v = Some hs /\ forall y, In y hs -> made_around m (gid h) (hole_key y) = true.

(* The layers of every group's chain have a unifier as a step ends: the
   group reads and is judged against them, and a group whose layer the
   store around refutes fails at the end of the step (`refuted`). The
   search checks it on every state reached (`layers agree`). *)
Definition layers_agree (m : machine) :=
  forall h, In h (groups m) ->
  let eqs := map (fun e => equation (fst e) (snd e)) (flat_map (fun x => equations (layer_of m x)) (chain m (gid h))) in
  exists s, unify shape_of (unify_fuel shape_of [] eqs) (depth_of m) [] eqs = Solved s.

End Invariants.

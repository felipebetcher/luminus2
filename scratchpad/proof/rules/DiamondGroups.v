(* The diamond in its two cases with a group's step, for every rule.

   A group with a step is settled: every task inside it is blocked, and
   two groups with a step are never one inside the other. Its step is a
   plan (`plan_of`): open a trial for its least opener, choose its least
   item, end a group inside it (its body's refusal, or the least stuck
   group refused), be kept, freeze a fact read whole (`freeze`), or, a
   round whose answer moved what it assumed, start again (`again`). A
   round that defers takes no step. A
   frame's home (`home`) is the frame, or for a trial the frame around it:
   what a step leaves outside a group's home it leaves alone, and nothing
   beside an open trial steps (`still_beside_trials`). A task with a step is outside every
   settled group (`step_outside`).

   An edit that leaves a group's frame as it was, and what the group
   reads around it at the facts it may wait on (`kept_for`), keeps what
   the group's step reads (`reads_kept`); an edit that keeps that leaves
   the group settled with the same plan (`frame_step_reads`). A task's step, and
   another group's plan, are such edits (`kept_simple`, `kept_ended`,
   `kept_keep`, `kept_plan`). The other way, a plan only grows what a task
   outside it reads (`grown`), so the task decides the same edit after it
   (`task_after_plan`). Each pair of edits then commutes, read as the
   tasks, the waiters, the items, the asides, the verdicts and each group
   found by its name (`alike_by_find`, Respect.v); a drop takes a plan
   inside the group it drops with it (`drop_absorbs_plan`). A refusal of a
   stuck group logs what its tasks waited on (`said`); no step reads the
   log and `alike` does not compare it (`said_kept_for`, `ended_unsaid`).

   The case of a round kept as its rule answers, beside a group's step,
   is taken as given (section `Kept`); DiamondRounds.v states it.

   Beyond `wf`, the proof uses `shaped`, `bodies`, `tries`, `reads_join`,
   `layers_home`, `layers_on_way`, `gives_back_inside`,
   `still_beside_trials`, `rounds_throw`, `only_blocks_under_root` and
   `inner_makers_on_way` (Invariants.v), all of a reached machine. *)
From Stdlib Require Import List Arith Bool Permutation Lia Cantor.
From Proof Require Import Design Machine Invariants Independence Alike Respect Diamond Unrounded DiamondTasks.
Import ListNotations.

Section DiamondGroups.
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

(* What a group holds of a fact read whole follows what it holds of it,
   and is a value wherever the fact is read whole. *)
Lemma held_whole_eq m m1 g c : held m1 g c = held m g c -> held_whole m1 g c = held_whole m g c.
Proof. intro E. unfold Machine.held_whole. rewrite E. reflexivity. Qed.

Lemma held_whole_some m g c : whole c <> None -> held_whole m g c <> None.
Proof. unfold Machine.held_whole. destruct (held m g c); [discriminate | exact id]. Qed.
Local Abbreviation decide := (decide improve final cells_of shape_of rule declare).
Local Abbreviation resolve := (resolve improve declare).
Local Abbreviation sees := (sees improve).
Local Abbreviation do_edit := (do_edit improve).
Local Abbreviation grown := (grown improve).
Local Abbreviation simple_from := (simple_from improve).
Local Abbreviation change_ok := (change_ok improve).

(* ------------------------------------------------------------ the least *)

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

Section LeastSpec.
Variables (T K : Type) (key : T -> K) (ltk : K -> K -> bool).
Hypothesis S : strict K ltk.
Hypothesis key_dec : forall a b : K, {a = b} + {a <> b}.

(* What the least of those [ok] is: one of them, below every other key. *)
Lemma least_at_spec (ok : T -> bool) l :
  match least_at ok (fun a b => ltk (key a) (key b)) l with
  | Some i => exists x, nth_error l i = Some x /\ ok x = true /\
                        forall y, In y l -> ok y = true -> key y <> key x -> ltk (key x) (key y) = true
  | None => forall y, In y l -> ok y = false
  end.
Proof.
  unfold least_at, least. set (key2 := fun e : nat * T => key (snd e)).
  change (fun acc x => match acc with Some y => if ltk (key (snd x)) (key (snd y)) then Some x else acc | None => Some x end)
    with (least_step (nat * T) K key2 ltk).
  destruct (fold_left (least_step _ _ key2 ltk) (filter (fun e => ok (snd e)) (indexed l)) None) as [[i x] |] eqn:E; simpl.
  - destruct (least_low _ _ key2 ltk S key_dec _ None _ E) as [Low [D | Mx]]; [discriminate |].
    apply filter_In in Mx as [Mx Ox]. simpl in Ox. apply in_indexed in Mx.
    exists x. split; [assumption | split; [assumption |]]. intros y Hy Oy Ny.
    apply In_nth_error in Hy as [j Ej].
    exact (Low (j, y) (or_intror (proj2 (filter_In _ _ _) (conj (nth_in_indexed _ _ _ Ej) Oy))) Ny).
  - apply least_none in E as [_ E]. intros y Hy. exact (filter_indexed_nil T ok l E y Hy).
Qed.

(* Two lists whose members [ok] are the same, keyed once: the least is one. *)
Lemma least_at_same (ok ok' : T -> bool) l l' :
  Permutation (filter ok l) (filter ok' l') -> NoDup (map key (filter ok l)) ->
  match least_at ok (fun a b => ltk (key a) (key b)) l, least_at ok' (fun a b => ltk (key a) (key b)) l' with
  | Some i, Some i' => exists x, nth_error l i = Some x /\ nth_error l' i' = Some x /\ ok x = true
  | None, None => True | _, _ => False end.
Proof.
  intros P N. pose proof S as [Asym Tot Tr].
  pose proof (least_at_spec ok l) as A. pose proof (least_at_spec ok' l') as B.
  assert (In1 : forall y, In y l -> ok y = true -> In y l' /\ ok' y = true).
  { intros y Hy Oy. apply filter_In. apply (Permutation_in _ P). apply filter_In. auto. }
  assert (In2 : forall y, In y l' -> ok' y = true -> In y l /\ ok y = true).
  { intros y Hy Oy. apply filter_In. apply (Permutation_in _ (Permutation_sym P)). apply filter_In. auto. }
  destruct (least_at ok _ l) as [i |], (least_at ok' _ l') as [i' |].
  - destruct A as (x & Ex & Ox & Lx). destruct B as (x' & Ex' & Ox' & Lx').
    pose proof (nth_error_In _ _ Ex) as Hx. pose proof (nth_error_In _ _ Ex') as Hx'.
    destruct (In2 x' Hx' Ox') as [Hx'l Ox'l]. destruct (In1 x Hx Ox) as [Hxl' Oxl'].
    assert (Ek : key x = key x').
    { destruct (key_dec (key x) (key x')) as [Ek | Nk]; [assumption | exfalso].
      pose proof (Lx x' Hx'l Ox'l (fun e => Nk (eq_sym e))) as L1. pose proof (Lx' x Hxl' Oxl' Nk) as L2.
      rewrite (Asym _ _ L1) in L2. discriminate. }
    assert (x = x') as <-.
    { apply (key_inj T K key (filter ok l)); [assumption | apply filter_In; auto | apply filter_In; auto | assumption]. }
    exists x. auto.
  - destruct A as (x & Ex & Ox & _). destruct (In1 x (nth_error_In _ _ Ex) Ox) as [H1 H2]. rewrite (B x H1) in H2. discriminate.
  - destruct B as (x & Ex & Ox & _). destruct (In2 x (nth_error_In _ _ Ex) Ox) as [H1 H2]. rewrite (A x H1) in H2. discriminate.
  - exact Logic.I.
Qed.
End LeastSpec.

(* ------------------------------------------------------------ a group's step *)

Lemma stuck_inside_cons m g : exists c l, stuck_inside m g = c :: l.
Proof.
  unfold stuck_inside. destruct (through m g); [eexists; eexists; reflexivity |].
  destruct (filter _ _) as [| c l]; eexists; eexists; reflexivity.
Qed.

(* The stuck group a group with nothing else to do refuses. *)
Definition stuck_least m g := match least (fun a b => earlier a b) (stuck_inside m g) with Some c => c | None => g end.

Definition busy m g := existsb (fun t => within m (group_of t) g) (tasks m) || existsb (fun x => strictly m (gid x) g) (groups m).

(* What a group's step does: open a trial for a task of it, choose an
   item, end a group inside it (itself, or one refused as stuck), be kept,
   or start a round again. *)
Inductive plan :=
  | pOpen (i : nat) (t : task) (body : prog) (k : result -> prog)
  | pChoose (j : nat) (t : task)
  | pEnd (sa : list (nat * met)) (c : list nat) (w : option met) (r : result)
  | pKeep (v : nat)
  | pAgain (q key y : nat) (start : task)
  | pFreeze (c : nat).

Definition do_plan m g p :=
  match p with
  | pOpen i t body k => attempted m i t body k Trial
  | pChoose j t => with_items (with_tasks m (t :: tasks m)) (without j (items m))
  | pEnd sa c w r => ended (with_said m sa) c w r
  | pKeep v => keep m g v
  | pAgain q key y start => again m g q key y start
  | pFreeze c => freeze improve whole m g c
  end.

Definition opener_at m g := least_at (fun t => same_path (attempt_of m (group_of t)) g && opener t) before_opener (tasks m).
Definition item_at m g := least_at (fun e => same_path (attempt_of m (fst (fst e))) g) before_item (items m).
Definition stuck m g := pEnd (waited m (stuck_least m g) ++ said m) (stuck_least m g) None (Refused taken_back).
(* The last step but a refusal: a fact read whole frozen, where no item is
   left; else the stuck refused. *)
Definition refusal m g :=
  match (if existsb (fun e => same_path (attempt_of m (fst (fst e))) g) (items m) then None
         else to_freeze whole m g) with
  | Some c => pFreeze c
  | None => stuck m g
  end.

Definition chosen m g :=
  match item_at m g with
  | Some j => match nth_error (items m) j with Some (_, _, t) => Some (pChoose j t) | None => None end
  | None => None
  end.

Definition or_else (a b : option plan) := match a with Some _ => a | None => b end.

Definition plan_of (m : machine) g (h : group) : option plan :=
  if deferring m h then None else
  match opener_at m g with
  | Some i => match nth_error (tasks m) i with
              | Some t => match prog_of t with Attempt body k => Some (pOpen i t body k) | _ => None end
              | None => None end
  | None =>
      match main h, kind h with
      | Some (Refused d), _ => Some (pEnd (said m) g (Some (Gave d)) (Refused d))
      | Some (Ok v), Trial => Some (pKeep v)
      | Some (Ok v), Round q key x start =>
          match join_of (declare q) x v with
          | Some y => Some (pAgain q key y start)
          | None => Some (pEnd (said m) g None (Refused asks_itself))
          end
      | _, Trial => or_else (chosen m g) (Some (refusal m g))
      | _, Round _ _ _ _ => None
      | None, Block _ => or_else (chosen m g) (Some (refusal m g))
      | Some (Ok v), _ => or_else (chosen m g) (Some (if busy m g then refusal m g else pKeep v))
      | _, _ => Some (refusal m g)
      end
  end.

Lemma with_said_same m : with_said m (said m) = m.
Proof. destruct m; reflexivity. Qed.

Lemma group_step_plan m g :
  group_step m g = if settled m g then match find_group m g with
                                       | Some h => option_map (do_plan m g) (plan_of m g h)
                                       | None => None end
                   else None.
Proof.
  unfold Machine.group_step. destruct (settled m g); simpl; [| reflexivity].
  destruct (find_group m g) as [h |] eqn:Eh; [| reflexivity].
  unfold plan_of. destruct (deferring m h); [reflexivity |].
  unfold opener_at, chosen, item_at, refusal, stuck.
  destruct (least_at _ before_opener (tasks m)) as [i |].
  { destruct (nth_error (tasks m) i) as [t |]; [| reflexivity]. destruct (prog_of t); reflexivity. }
  destruct (existsb (fun e => same_path (attempt_of m (fst (fst e))) g) (items m));
    [| destruct (to_freeze whole m g) as [cf |]].
  all: destruct (stuck_inside_cons m g) as (c0 & l0 & Es);
    destruct (least_some (fun a b => earlier a b) c0 l0) as [c Ec];
    assert (Er : stuck_least m g = c) by (unfold stuck_least; rewrite Es, Ec; reflexivity);
    unfold busy; rewrite ?Er, ?Es, ?Ec;
    destruct (least_at (fun e => same_path (attempt_of m (fst (fst e))) g) before_item (items m)) as [j |];
    [ destruct (nth_error (items m) j) as [[[x s] t] |] | ];
    destruct (main h) as [[v | d] |], (kind h) eqn:Ek; simpl; try reflexivity; try (rewrite with_said_same; reflexivity);
    try (destruct (join_of _ _ _); simpl; try rewrite with_said_same; reflexivity);
    destruct (existsb (fun t => within m (group_of t) g) (tasks m) || existsb (fun x => strictly m (gid x) g) (groups m));
    simpl; try rewrite with_said_same; reflexivity.
Qed.

(* ------------------------------------------------------------ the line from a group to its frame *)

Lemma to_frame_cons m g : tree m -> found m g -> g <> [] ->
  to_frame m g = if through m g then g :: to_frame m (up_of m g) else [g].
Proof. intros T F N. unfold to_frame. rewrite (chain_cons m g T F N). reflexivity. Qed.

Lemma hd_default {A} (a b : A) l : l <> [] -> hd a l = hd b l.
Proof. destruct l; [contradiction | reflexivity]. Qed.

(* With Root seen through by no one, every chain meets a frame. *)
Lemma frame_filter m g : tree m -> through m [] = false -> found m g -> filter (fun h => negb (through m h)) (chain m g) <> [].
Proof.
  intros T R F E. assert (H : In [] (filter (fun h => negb (through m h)) (chain m g))).
  { apply filter_In. split; [apply tree_root_in; assumption | rewrite R; reflexivity]. }
  rewrite E in H. contradiction.
Qed.

Lemma frame_of_cons m g : tree m -> through m [] = false -> found m g -> g <> [] ->
  frame_of m g = if through m g then frame_of m (up_of m g) else g.
Proof.
  intros T R F N. unfold frame_of. rewrite (chain_cons m g T F N). simpl. destruct (through m g); simpl; [| reflexivity].
  apply hd_default. apply frame_filter; [assumption | assumption | apply found_up; assumption].
Qed.

Lemma frame_of_root m : tree m -> through m [] = false -> frame_of m [] = [].
Proof. intros T R. unfold frame_of. rewrite (chain_root m T). simpl. rewrite R. reflexivity. Qed.

Lemma to_frame_head m g : In g (to_frame m g).
Proof. unfold to_frame. destruct (chain_hd m g) as [r E]. rewrite E. simpl. destruct (through m g); left; reflexivity. Qed.

(* The line from a group to its frame lies inside the frame. *)
Lemma line_within m g : tree m -> through m [] = false -> found m g ->
  forall x, In x (to_frame m g) -> within m x (frame_of m g) = true.
Proof.
  intros T R. apply (tree_ind m (fun g => forall x, In x (to_frame m g) -> within m x (frame_of m g) = true) T).
  - intros x Hx. unfold to_frame in Hx. rewrite (chain_root m T) in Hx. simpl in Hx. rewrite R in Hx.
    destruct Hx as [<- | []]. rewrite (frame_of_root m T R). apply within_refl.
  - intros y Fy Ny IH x Hx. rewrite (to_frame_cons m y T Fy Ny) in Hx. rewrite (frame_of_cons m y T R Fy Ny).
    destruct (through m y) eqn:Ty.
    + destruct Hx as [<- | Hx]; [| apply IH; assumption].
      rewrite (within_step m y _ T Fy Ny). apply orb_true_iff. right. apply IH. apply to_frame_head.
    + destruct Hx as [<- | []]. apply within_refl.
Qed.

(* A group inside [g] has its frame inside [g]'s frame. *)
Lemma frame_inner m g : tree m -> through m [] = false -> found m g ->
  forall x, found m x -> within m x g = true -> within m (frame_of m x) (frame_of m g) = true.
Proof.
  intros T R Fg. apply (tree_ind m (fun x => within m x g = true -> within m (frame_of m x) (frame_of m g) = true) T).
  - intro H. apply within_iff in H. rewrite (chain_root m T) in H. destruct H as [<- | []].
    rewrite (frame_of_root m T R). apply within_refl.
  - intros x Fx Nx IH H. rewrite (frame_of_cons m x T R Fx Nx). destruct (list_eq_dec Nat.eq_dec x g) as [-> | Ne].
    + rewrite <- (frame_of_cons m g T R Fx Nx). apply within_refl.
    + assert (Hu : within m (up_of m x) g = true) by (apply within_up_of; assumption).
      destruct (through m x); [apply IH; assumption |].
      apply (within_trans m x g); [assumption | assumption | assumption |].
      apply within_iff. apply frame_of_in.
Qed.

Lemma frame_not_through m y : tree m -> through m [] = false -> found m y -> through m (frame_of m y) = false.
Proof.
  intros T R. revert y. apply (tree_ind m (fun y => through m (frame_of m y) = false) T).
  - rewrite (frame_of_root m T R). exact R.
  - intros y Fy Ny IH. rewrite (frame_of_cons m y T R Fy Ny). destruct (through m y) eqn:Ty; [exact IH | exact Ty].
Qed.

(* On the line from [g] to its frame, only the frame is not seen through. *)
Lemma line_frame m g : tree m -> through m [] = false -> found m g ->
  forall x, In x (to_frame m g) -> through m x = false -> x = frame_of m g.
Proof.
  intros T R. apply (tree_ind m (fun g => forall x, In x (to_frame m g) -> through m x = false -> x = frame_of m g) T).
  - intros x Hx _. unfold to_frame in Hx. rewrite (chain_root m T) in Hx. simpl in Hx. rewrite R in Hx.
    destruct Hx as [<- | []]. rewrite (frame_of_root m T R). reflexivity.
  - intros y Fy Ny IH x Hx Tx. rewrite (to_frame_cons m y T Fy Ny) in Hx. rewrite (frame_of_cons m y T R Fy Ny).
    destruct (through m y) eqn:Ty.
    + destruct Hx as [<- | Hx]; [congruence | apply IH; assumption].
    + destruct Hx as [<- | []]. reflexivity.
Qed.

(* ------------------------------------------------------------ a group's step after an edit outside it *)

(* What a task inside a stable group may wait on: made inside the
   group's frame, or a fact of a block that has left, or one no step
   tells. *)
Definition relevant m F f := made_inside m F f || has_left m f || untold f.

(* What a settled group's step reads around it: a trial's frame, which
   holds nothing beside the trial that can step (`still_beside_trials`);
   any other group itself, since a round steps only where nothing outside
   it can wake it (`deferring`). *)
Definition home (m : machine) g := match kind_of m g with Trial => frame_of m g | _ => g end.

(* An edit of [m] into [m1] that leaves what is inside [g] as it was,
   the way out of [g] of the same shape, and what [g] reads on that way at
   the facts it may wait on: those made inside its home, of a block that
   has left, or untold. *)
Definition kept_for (m m1 : machine) (g : list nat) :=
  let H := home m g in
  (forall x, found m x -> within m x g = true -> find_group m1 x = find_group m x) /\
  (forall x, found m1 x -> within m1 x g = true -> found m x /\ within m x g = true) /\
  (forall x, In x (chain m g) -> up_of m1 x = up_of m x /\ kind_of m1 x = kind_of m x /\ found m1 x) /\
  Permutation (filter (fun t => within m1 (group_of t) g) (tasks m1)) (filter (fun t => within m (group_of t) g) (tasks m)) /\
  Permutation (filter (fun e => within m1 (fst (fst e)) g) (items m1)) (filter (fun e => within m (fst (fst e)) g) (items m)) /\
  (forall x f, In x (chain m g) -> relevant m H f = true -> find (layer_of m1 x) f = find (layer_of m x) f) /\
  (forall x f c, In x (chain m g) -> fact_of_code f = Made c -> made_inside m H f = true ->
                 (In c (made_of m1 x) <-> In c (made_of m x))) /\
  (forall b, gone m b = true -> gone m1 b = true) /\
  (forall f b n, fact_of_code f = Owned b n -> made_inside m H f = true -> gone m1 b = gone m b) /\
  Permutation (filter (fun e => strictly m1 (fst (fst e)) g) (awaiting m1)) (filter (fun e => strictly m (fst (fst e)) g) (awaiting m)) /\
  Permutation (filter (fun e => strictly m1 (trial_of e) g) (aside m1)) (filter (fun e => strictly m (trial_of e) g) (aside m)) /\
  (forall r f, In r (chain m g) -> relevant m H f = true -> made_inside m1 r f = made_inside m r f).


(* What the step of a settled [g] reads, the same after an edit of [m]
   into [m1]: the groups strictly inside [g], and [g] itself but for where
   it hangs; the shape inside [g]; the frames and attempts of the groups
   inside it; its tasks and items; and, at the facts it may wait on, what
   is made around it, which blocks have left, and what its tasks see and
   tell. An edit that keeps [g]'s way out keeps all this
   (`kept_for_reads`); so does a round kept above [g]'s home. *)
Record reads_kept (m m1 : machine) (g : list nat) : Prop := {
  reads_inner : forall x, found m x -> strictly m x g = true -> find_group m1 x = find_group m x;
  reads_self : forall h, find_group m g = Some h ->
    exists h1, find_group m1 g = Some h1 /\ gid h1 = gid h /\ kind h1 = kind h /\ main h1 = main h /\ (up h1 = [] -> up h = []);
  reads_back : forall x, found m1 x -> within m1 x g = true -> found m x /\ within m x g = true;
  reads_within : forall x a, found m x -> within m x g = true -> found m a -> within m a g = true -> within m1 x a = within m x a;
  reads_frame : forall x, found m x -> within m x g = true ->
    frame_of m1 x = frame_of m x /\ attempt_of m1 x = attempt_of m x /\ kind_of m1 (frame_of m x) = kind_of m (frame_of m x);
  reads_tasks : Permutation (filter (fun t => within m1 (group_of t) g) (tasks m1)) (filter (fun t => within m (group_of t) g) (tasks m));
  reads_items : Permutation (filter (fun e => within m1 (fst (fst e)) g) (items m1)) (filter (fun e => within m (fst (fst e)) g) (items m));
  reads_made_inside : forall z f, found m z -> (within m z g = true \/ (In z (chain m g) /\ through m z = false)) ->
    relevant m (home m g) f = true -> made_inside m1 z f = made_inside m z f;
  reads_gone : forall b, gone m b = true -> gone m1 b = true;
  reads_gone_owned : forall f b n, fact_of_code f = Owned b n -> made_inside m (home m g) f = true -> gone m1 b = gone m b;
  reads_held : forall x f, found m x -> within m x g = true -> relevant m (home m g) f = true -> held m1 x f = held m x f;
  reads_made_here : forall x f, found m x -> within m x g = true ->
    (forall c, fact_of_code f = Made c -> made_inside m (home m g) f = true) -> made_here m1 x f = made_here m x f;
  reads_made_around : forall x f c, found m x -> within m x g = true -> fact_of_code f = Made c -> made_inside m (home m g) f = true ->
    made_around m1 x f = made_around m x f
}.
Lemma group_found m h : names_once m -> In h (groups m) -> found m (gid h).
Proof. intros N H. unfold found. rewrite (find_group_in m h N H). discriminate. Qed.

Lemma existsb_filter_self {A} (p : A -> bool) l : existsb p l = existsb (fun _ => true) (filter p l).
Proof. induction l as [| x l IH]; simpl; [reflexivity |]. destruct (p x); simpl; [reflexivity | assumption]. Qed.

Lemma filter_sub {A} (p q : A -> bool) l : (forall x, p x = true -> q x = true) -> filter p (filter q l) = filter p l.
Proof.
  intro H. induction l as [| x l IH]; simpl; [reflexivity |]. destruct (q x) eqn:Q; simpl.
  - destruct (p x); rewrite IH; reflexivity.
  - destruct (p x) eqn:P; [rewrite (H x P) in Q; discriminate | assumption].
Qed.

Lemma filter_sub_in {A} (p q : A -> bool) l : (forall x, In x l -> p x = true -> q x = true) -> filter p (filter q l) = filter p l.
Proof.
  intro H. induction l as [| x l IH]; simpl; [reflexivity |]. destruct (q x) eqn:Q; simpl.
  - destruct (p x); rewrite IH by (intros; apply H; [right |]; assumption); reflexivity.
  - destruct (p x) eqn:P; [rewrite (H x (or_introl eq_refl) P) in Q; discriminate | apply IH; intros; apply H; [right |]; assumption].
Qed.

Lemma forallb_false_exists {A} (p : A -> bool) l : forallb p l = false -> exists x, In x l /\ p x = false.
Proof.
  induction l as [| x l IH]; simpl; [discriminate |]. intro H. apply andb_false_iff in H as [H | H].
  - exists x. auto.
  - destruct (IH H) as [y [Hy E]]. exists y. auto.
Qed.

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

Lemma filter_without {A} (Q : A -> bool) l j u :
  nth_error l j = Some u -> Q u = true -> Permutation (filter Q l) (u :: filter Q (without j l)).
Proof.
  intros Hj Hq. pose proof (without_perm l j u Hj) as Pm. apply (Permutation_filter Q) in Pm. simpl in Pm. rewrite Hq in Pm. exact Pm.
Qed.

Lemma through_root m : kind_of m [] = Root -> through m [] = false.
Proof. intro R. unfold through. rewrite R. reflexivity. Qed.

Lemma tasks_in m t : wf improve m -> In t (tasks m) -> found m (group_of t).
Proof. intros W H. apply (tasks_found m t); [apply W | exact H]. Qed.

Ltac finish_none :=
  repeat match goal with
         | |- context [match ?x with Some _ => _ | None => _ end] => destruct x
         | |- context [if ?b then _ else _] => destruct b
         end; first [reflexivity | discriminate].

Lemma held_in_layers m m1 gs f :
  (forall y, In y gs -> find (layer_of m1 y) f = find (layer_of m y) f) -> held_in improve m1 gs f = held_in improve m gs f.
Proof.
  intro H. unfold held_in. induction gs as [| y gs IH]; simpl; [reflexivity |].
  rewrite H by (left; reflexivity). rewrite IH by (intros; apply H; right; assumption). reflexivity.
Qed.

(* Made inside a group: made inside every group around it. *)
Lemma made_inside_mono m x y f : tree m -> names_once m -> within m x y = true -> made_inside m x f = true -> made_inside m y f = true.
Proof.
  intros T N Wxy H. unfold made_inside in *. destruct (fact_of_code f) as [b n | c]; apply existsb_exists in H as [h [Hin Hp]];
    apply existsb_exists; exists h; split; try exact Hin.
  - destruct (kind h); try discriminate; apply andb_true_iff in Hp as [Eb Hw]; rewrite Eb; simpl;
      apply (within_trans m _ x y T (group_found m h N Hin) Hw Wxy).
  - apply andb_true_iff in Hp as [Hw Hc]. rewrite Hc, andb_true_r. apply (within_trans m _ x y T (group_found m h N Hin) Hw Wxy).
Qed.

Lemma attempt_in_chain m x : In (attempt_of m x) (chain m x).
Proof.
  unfold attempt_of. destruct (filter _ (chain m x)) as [| a l] eqn:E; simpl; [apply chain_head |].
  assert (H : In a (filter (fun x0 => match kind_of m x0 with Round _ _ _ _ => false | _ => true end) (chain m x))) by (rewrite E; left; reflexivity).
  apply filter_In in H. apply H.
Qed.

Lemma attempt_of_within m x : within m x (attempt_of m x) = true.
Proof. apply within_iff. apply attempt_in_chain. Qed.

Lemma key_of_inj q q' : key_of q [] = key_of q' [] -> q = q'.
Proof. unfold key_of. intro E. apply (f_equal Cantor.of_nat) in E. rewrite !Cantor.cancel_of_to in E. injection E as E. assumption. Qed.

(* A fact of a block that has left, or a cell that is no hole, is made
   inside no group. *)
Lemma relevant_off_made m x f :
  wf improve m -> tries m -> (has_left m f || untold f) = true -> made_inside m x f = false.
Proof.
  intros W (Th & Tg & _) H. pose proof W as (_ & _ & _ & Nb & _).
  unfold made_inside, has_left, untold in *. destruct (fact_of_code f) as [b n | c].
  - simpl in H. rewrite orb_false_r in H. apply not_true_iff_false. intro E. apply existsb_exists in E as [h [Hin Hp]].
    destruct (kind h) as [| q | b' | | | q k0 x0 s0] eqn:Kh; try discriminate; apply andb_true_iff in Hp as [Eb _]; apply Nat.eqb_eq in Eb.
    + subst b. apply existsb_exists in H as [e [He Ee]]. apply Nat.eqb_eq in Ee. apply (key_of_inj (fst e) q) in Ee. subst q.
      apply (Nb h (fst e) Hin Kh). apply in_map. exact He.
    + subst b. rewrite (Tg h b' Hin Kh) in H. discriminate.
  - simpl in H. apply negb_true_iff in H. apply not_true_iff_false. intro E. apply existsb_exists in E as [h [Hin Hp]].
    apply andb_true_iff in Hp as [_ Hc]. apply existsb_eqb_in in Hc. rewrite (Th h c Hin Hc) in H. discriminate.
Qed.

(* What a group on [g]'s way out has made, of a fact made inside [F] on
   that way, of a block that has left, or untold, is the same where the
   groups inside [F] are. *)
Lemma made_inside_kept m m1 g F r f :
  wf improve m -> wf improve m1 -> tries m -> tries m1 -> (forall b, gone m b = true -> gone m1 b = true) -> found m g ->
  In F (chain m g) -> In r (chain m g) ->
  (forall h, In h (groups m) -> within m (gid h) F = true -> In h (groups m1)) ->
  (forall h, In h (groups m1) -> within m1 (gid h) F = true -> In h (groups m) /\ within m (gid h) F = true) ->
  (forall x a, found m x -> within m x F = true -> within m1 x a = within m x a) ->
  relevant m F f = true -> made_inside m1 r f = made_inside m r f.
Proof.
  intros W W1 Tr Tr1 Gn Fg HF Hr In1 In0 Ws Rf. pose proof W as (T & Nm & _). pose proof W1 as (T1 & Nm1 & _).
  unfold relevant in Rf. apply orb_true_iff in Rf as [Rf | Rf]; [apply orb_true_iff in Rf as [Rf | Rf] |].
  3: { rewrite (relevant_off_made m r f W Tr) by (rewrite Rf, orb_true_r; reflexivity).
       apply (relevant_off_made m1 r f W1 Tr1). rewrite Rf, orb_true_r. reflexivity. }
  2: { assert (Hl1 : has_left m1 f = true).
       { unfold has_left in *. destruct (fact_of_code f); [apply Gn; exact Rf | discriminate]. }
       rewrite (relevant_off_made m r f W Tr) by (rewrite Rf; reflexivity).
       apply (relevant_off_made m1 r f W1 Tr1). rewrite Hl1. reflexivity. }
  assert (FF : found m F) by (apply (chain_found m g F T Fg HF)).
  assert (Fr : found m r) by (apply (chain_found m g r T Fg Hr)).
  assert (M1F : made_inside m1 F f = true).
  { destruct (made_inside_maker m F f Rf) as (h & Inh & Wh & Mh).
    apply (made_inside_of_maker m1 F (gid h) h f); [apply find_group_in; [exact Nm1 | apply In1; assumption] | | exact Mh].
    rewrite Ws; [exact Wh | apply group_found; assumption | exact Wh]. }
  destruct (comparable_within m g F r T Fg (proj2 (within_iff m g F) HF) (proj2 (within_iff m g r) Hr)) as [C | C].
  - rewrite (made_inside_mono m F r f T Nm C Rf). apply (made_inside_mono m1 F r f T1 Nm1); [| exact M1F].
    rewrite Ws; [exact C | exact FF | apply within_refl].
  - destruct (made_inside m r f) eqn:E0, (made_inside m1 r f) eqn:E1; try reflexivity; exfalso.
    + destruct (made_inside_maker m r f E0) as (h & Inh & Wh & Mh).
      assert (WhF : within m (gid h) F = true) by (apply (within_trans m _ r F T (group_found m h Nm Inh) Wh C)).
      assert (Wh1 : within m1 (gid h) r = true) by (rewrite Ws; [exact Wh | apply group_found; assumption | exact WhF]).
      rewrite (made_inside_of_maker m1 r (gid h) h f (find_group_in m1 h Nm1 (In1 h Inh WhF)) Wh1 Mh) in E1. discriminate.
    + destruct (made_inside_maker m1 r f E1) as (h & Inh & Wh & Mh).
      assert (WhF : within m1 (gid h) F = true).
      { apply (within_trans m1 _ r F T1 (group_found m1 h Nm1 Inh) Wh). rewrite Ws; [exact C | exact Fr | exact C]. }
      destruct (In0 h Inh WhF) as [Inh0 WhF0].
      assert (Wh0 : within m (gid h) r = true) by (rewrite <- (Ws (gid h) r (group_found m h Nm Inh0) WhF0); exact Wh).
      rewrite (made_inside_of_maker m r (gid h) h f (find_group_in m h Nm Inh0) Wh0 Mh) in E0. discriminate.
Qed.

Lemma home_in m0 x : In (home m0 x) (chain m0 x).
Proof. unfold home. destruct (kind_of m0 x); try apply chain_head. apply frame_of_in. Qed.

Lemma forallb_negb_existsb {A} (p : A -> bool) l : forallb p l = negb (existsb (fun x => negb (p x)) l).
Proof. induction l as [| x l IH]; simpl; [reflexivity |]. rewrite IH. destruct (p x); reflexivity. Qed.

Section Frame.
Local Set Default Proof Using "All".
Variables (m m1 : machine) (g : list nat).
Hypotheses (W : wf improve m) (W1 : wf improve m1)
           (Rt : kind_of m [] = Root) (Fg : found m g) (K : kept_for m m1 g).

Let T : tree m := proj1 W.
Let T1 : tree m1 := proj1 W1.
Let Nm : names_once m := proj1 (proj2 W).
Let Nm1 : names_once m1 := proj1 (proj2 W1).
Let F := home m g.
Let R : through m [] = false := through_root m Rt.

Lemma g_in_F : within m g F = true.
Proof. apply within_iff. apply home_in. Qed.

Lemma F_found : found m F.
Proof. apply (chain_found m g); [exact T | exact Fg | apply home_in]. Qed.

Lemma inner_in_F x : found m x -> within m x g = true -> within m x F = true.
Proof. intros Fx H. apply (within_trans m x g F T Fx H g_in_F). Qed.

Lemma frame_find x : found m x -> within m x g = true -> find_group m1 x = find_group m x.
Proof. apply K. Qed.

(* The way out of a group inside [g]: groups inside [g], then [g]'s way out. *)
Lemma inner_chain x y : found m x -> within m x g = true -> In y (chain m x) -> within m y g = true \/ In y (chain m g).
Proof.
  intros Fx Hx Hy. apply within_iff in Hy. destruct (comparable_within m x y g T Fx Hy Hx) as [H | H]; [left; exact H |].
  right. apply within_iff. exact H.
Qed.

Lemma frame_chain x : found m x -> within m x g = true -> chain m1 x = chain m x.
Proof.
  intros Fx Hx. apply chain_same; [exact T | exact T1 | exact Fx |]. intros y Hy.
  pose proof (chain_found m x y T Fx Hy) as Fy.
  destruct (inner_chain x y Fx Hx Hy) as [Iy | Cy].
  - unfold up_of, found in *. rewrite (frame_find y Fy Iy). destruct (find_group m y); [split; [reflexivity | discriminate] | contradiction].
  - destruct K as (_ & _ & Ck & _). destruct (Ck y Cy) as (Uy & _ & Fy1). split; [exact Uy | exact Fy1].
Qed.

Lemma frame_within x a : found m x -> within m x g = true -> within m1 x a = within m x a.
Proof. intros Fx H. unfold within. rewrite (frame_chain x Fx H). reflexivity. Qed.

Lemma frame_found x : found m x -> within m x g = true -> found m1 x.
Proof. intros Fx H. unfold found. rewrite (frame_find x Fx H). exact Fx. Qed.

Lemma frame_kind x : found m x -> (within m x g = true \/ In x (chain m g)) -> kind_of m1 x = kind_of m x.
Proof.
  intros Fx [H | H]; [unfold kind_of; rewrite (frame_find x Fx H); reflexivity |].
  destruct K as (_ & _ & Ck & _). apply (Ck x H).
Qed.

Lemma frame_made_of x : found m x -> within m x g = true -> made_of m1 x = made_of m x.
Proof. intros Fx H. unfold made_of. rewrite (frame_find x Fx H). reflexivity. Qed.

Lemma frame_through x : found m x -> (within m x g = true \/ In x (chain m g)) -> through m1 x = through m x.
Proof. intros Fx H. unfold through. rewrite (frame_kind x Fx H). reflexivity. Qed.

(* The line from a group inside [g] to its frame is the same. *)
Lemma upto_same l : (forall x, In x (upto_frame m l) -> through m1 x = through m x) ->
  upto_frame m1 l = upto_frame m l /\
  forall d, hd d (filter (fun h => negb (through m1 h)) l) = hd d (filter (fun h => negb (through m h)) l).
Proof.
  induction l as [| y l IH]; intro H; simpl in *; [split; reflexivity |].
  rewrite (H y (ltac:(destruct (through m y); left; reflexivity))).
  destruct (through m y) eqn:Ty; simpl; [| split; reflexivity].
  destruct (IH (fun x Hx => H x (or_intror Hx))) as [E1 E2]. rewrite E1. split; [reflexivity | exact E2].
Qed.

Lemma frame_line x : found m x -> within m x g = true -> to_frame m1 x = to_frame m x /\ frame_of m1 x = frame_of m x.
Proof.
  intros Fx Hx.
  assert (L : forall y, In y (upto_frame m (chain m x)) -> through m1 y = through m y).
  { intros y Hy. pose proof (to_frame_chain m x y Hy) as Cy.
    apply frame_through; [apply (chain_found m x y T Fx Cy) | apply (inner_chain x y Fx Hx Cy)]. }
  destruct (upto_same (chain m x) L) as [E1 E2]. unfold to_frame, frame_of. rewrite (frame_chain x Fx Hx), E1, E2.
  split; reflexivity.
Qed.

Lemma frame_of_same : frame_of m1 g = frame_of m g.
Proof. apply (frame_line g Fg (within_refl m g)). Qed.

Lemma line_region x y : found m x -> within m x g = true -> In y (to_frame m x) -> within m y g = true \/ In y (chain m g).
Proof. intros Fx Hx Hy. apply (inner_chain x y Fx Hx (to_frame_chain m x y Hy)). Qed.

(* Where a fact is made, as a task inside [g] reads it: the same, for a
   fact made inside the home. *)
Lemma frame_made_here x f : found m x -> within m x g = true ->
  (forall c, fact_of_code f = Made c -> made_inside m F f = true) -> made_here m1 x f = made_here m x f.
Proof.
  intros Fx Hx Mf. destruct (frame_line x Fx Hx) as [E1 E2]. unfold made_here. rewrite E1, E2.
  assert (Ff : found m (frame_of m x)) by (apply (chain_found m x); [exact T | exact Fx | apply frame_of_in]).
  rewrite (frame_kind (frame_of m x) Ff (line_region x _ Fx Hx (frame_of_to_frame m x))).
  destruct (fact_of_code f) as [b n | c] eqn:Ef; [reflexivity |]. apply existsb_ext_in. intros y Hy.
  pose proof (chain_found m x y T Fx (to_frame_chain m x y Hy)) as Fy.
  destruct (line_region x y Fx Hx Hy) as [Iy | Cy]; [rewrite (frame_made_of y Fy Iy); reflexivity |].
  destruct K as (_ & _ & _ & _ & _ & _ & Km & _). specialize (Km y f c Cy Ef (Mf c eq_refl)).
  destruct (existsb (Nat.eqb c) (made_of m y)) eqn:E0, (existsb (Nat.eqb c) (made_of m1 y)) eqn:E1'; try reflexivity.
  - apply existsb_eqb_in in E0. apply (proj2 Km) in E0. apply existsb_eqb_in in E0. congruence.
  - apply existsb_eqb_in in E1'. apply (proj1 Km) in E1'. apply existsb_eqb_in in E1'. congruence.
Qed.

Lemma frame_is_block x : found m x -> within m x g = true -> is_block m1 (frame_of m1 x) = is_block m (frame_of m x).
Proof.
  intros Fx Hx. destruct (frame_line x Fx Hx) as [_ E2]. rewrite E2. unfold is_block.
  assert (Ff : found m (frame_of m x)) by (apply (chain_found m x); [exact T | exact Fx | apply frame_of_in]).
  rewrite (frame_kind (frame_of m x) Ff (line_region x _ Fx Hx (frame_of_to_frame m x))). reflexivity.
Qed.

Lemma frame_layer x y f : found m x -> within m x g = true -> In y (chain m x) -> relevant m F f = true ->
  find (layer_of m1 y) f = find (layer_of m y) f.
Proof.
  intros Fx Hx Hy Rf. destruct (inner_chain x y Fx Hx Hy) as [H | H].
  - unfold layer_of. rewrite (frame_find y (chain_found m x y T Fx Hy) H). reflexivity.
  - apply K; assumption.
Qed.

Lemma frame_made_around x f c : found m x -> within m x g = true -> fact_of_code f = Made c -> made_inside m F f = true ->
  made_around m1 x f = made_around m x f.
Proof.
  intros Fx Hx E M. unfold made_around. rewrite E. rewrite (frame_chain x Fx Hx).
  apply existsb_ext_in. intros y Hy.
  destruct (inner_chain x y Fx Hx Hy) as [Hk | Hk].
  - rewrite (frame_made_of y (chain_found m x y T Fx Hy) Hk). reflexivity.
  - destruct K as (_ & _ & _ & _ & _ & _ & Mo & _). specialize (Mo y f c Hk E M).
    destruct (existsb (Nat.eqb c) (made_of m y)) eqn:E1.
    + apply existsb_eqb_in in E1. apply existsb_eqb_in. apply Mo. assumption.
    + destruct (existsb (Nat.eqb c) (made_of m1 y)) eqn:E2; [| reflexivity].
      apply existsb_eqb_in in E2. apply Mo in E2. apply existsb_eqb_in in E2. congruence.
Qed.

Lemma frame_task_in t : In t (tasks m) -> within m (group_of t) g = true -> In t (tasks m1).
Proof.
  intros Hin Hw. destruct K as (_ & _ & _ & Pt & _).
  assert (H : In t (filter (fun t => within m (group_of t) g) (tasks m))) by (apply filter_In; auto).
  apply (Permutation_in _ (Permutation_sym Pt)) in H. apply filter_In in H. apply H.
Qed.

Lemma frame_task_in1 t : In t (tasks m1) -> within m1 (group_of t) g = true -> In t (tasks m) /\ within m (group_of t) g = true.
Proof.
  intros Hin Hw. destruct K as (_ & _ & _ & Pt & _).
  assert (H : In t (filter (fun t => within m1 (group_of t) g) (tasks m1))) by (apply filter_In; auto).
  apply (Permutation_in _ Pt) in H. apply filter_In in H. apply H.
Qed.

Lemma frame_item_in e : In e (items m) -> within m (fst (fst e)) g = true -> In e (items m1).
Proof.
  intros Hin Hw. destruct K as (_ & _ & _ & _ & Pi & _).
  assert (H : In e (filter (fun e => within m (fst (fst e)) g) (items m))) by (apply filter_In; auto).
  apply (Permutation_in _ (Permutation_sym Pi)) in H. apply filter_In in H. apply H.
Qed.

Lemma frame_item_in1 e : In e (items m1) -> within m1 (fst (fst e)) g = true -> In e (items m) /\ within m (fst (fst e)) g = true.
Proof.
  intros Hin Hw. destruct K as (_ & _ & _ & _ & Pi & _).
  assert (H : In e (filter (fun e => within m1 (fst (fst e)) g) (items m1))) by (apply filter_In; auto).
  apply (Permutation_in _ Pi) in H. apply filter_In in H. apply H.
Qed.

Lemma frame_in_groups h : In h (groups m) -> within m (gid h) g = true -> In h (groups m1).
Proof.
  intros Hin Hw. assert (E : find_group m (gid h) = Some h) by (apply find_group_in; assumption).
  rewrite <- (frame_find _ (group_found m h Nm Hin) Hw) in E. apply find_group_some in E. apply E.
Qed.

Lemma frame_in_groups1 h : In h (groups m1) -> within m1 (gid h) g = true -> In h (groups m) /\ within m (gid h) g = true.
Proof.
  intros Hin Hw. assert (E : find_group m1 (gid h) = Some h) by (apply find_group_in; assumption).
  destruct K as (_ & E2 & _). destruct (E2 (gid h) ltac:(unfold found; congruence) Hw) as [Fh Wm].
  rewrite (frame_find _ Fh Wm) in E. apply find_group_some in E. split; [apply E | assumption].
Qed.

Lemma frame_existsb_groups (Q1 Q0 : group -> bool) :
  (forall h, In h (groups m1) -> Q1 h = true -> within m1 (gid h) g = true) ->
  (forall h, In h (groups m) -> Q0 h = true -> within m (gid h) g = true) ->
  (forall h, In h (groups m) -> within m (gid h) g = true -> Q1 h = Q0 h) ->
  existsb Q1 (groups m1) = existsb Q0 (groups m).
Proof.
  intros H1 H0 E. destruct (existsb Q0 (groups m)) eqn:E0.
  - apply existsb_exists in E0 as [h [Hin Hp]]. apply existsb_exists. exists h.
    pose proof (H0 h Hin Hp) as Wh. split; [apply frame_in_groups; [assumption | assumption] | rewrite E; assumption].
  - destruct (existsb Q1 (groups m1)) eqn:E1; [| reflexivity].
    apply existsb_exists in E1 as [h [Hin Hp]]. destruct (frame_in_groups1 h Hin (H1 h Hin Hp)) as [Hin0 Wh].
    rewrite <- E0. symmetry. apply existsb_exists. exists h. split; [assumption | rewrite <- E; assumption].
Qed.

Lemma frame_made_inside x f : found m x -> within m x g = true -> made_inside m1 x f = made_inside m x f.
Proof.
  intros Fx Hx. assert (Hx1 : within m1 x g = true) by (rewrite frame_within; [| |]; assumption).
  assert (In1 : forall h, In h (groups m1) -> within m1 (gid h) x = true -> within m1 (gid h) g = true)
    by (intros h Hin Hw; apply (within_trans m1 _ x g T1 (group_found m1 h Nm1 Hin) Hw Hx1)).
  assert (In0 : forall h, In h (groups m) -> within m (gid h) x = true -> within m (gid h) g = true)
    by (intros h Hin Hw; apply (within_trans m _ x g T (group_found m h Nm Hin) Hw Hx)).
  assert (Ew : forall h, In h (groups m) -> within m (gid h) g = true -> within m1 (gid h) x = within m (gid h) x)
    by (intros h Hin Hw; apply frame_within; [apply group_found; assumption | exact Hw]).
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

Lemma frame_made_inside_chain x r f : found m x -> within m x g = true -> In r (chain m x) -> relevant m F f = true ->
  made_inside m1 r f = made_inside m r f.
Proof.
  intros Fx Hx Hr Rf. destruct (inner_chain x r Fx Hx Hr) as [H | H].
  - apply frame_made_inside; [apply (chain_found m x r T Fx Hr) | exact H].
  - destruct K as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Mi). apply (Mi r f H Rf).
Qed.

(* What a task inside [g] reads on its way out is inside [g] or on [g]'s
   way out, and there it is the same. *)
Lemma region_up y z : found m y -> (within m y g = true \/ In y (chain m g)) -> In z (chain m y) ->
  within m z g = true \/ In z (chain m g).
Proof.
  intros Fy [Hy | Hy] Hz; [apply (inner_chain y z Fy Hy Hz) |]. right.
  destruct (chain_suffix m g y T Fg Hy) as [p Ep]. rewrite Ep. apply in_or_app. right. exact Hz.
Qed.

Lemma region_chain y : found m y -> (within m y g = true \/ In y (chain m g)) -> chain m1 y = chain m y.
Proof.
  intros Fy [Hy | Hy]; [apply (frame_chain y Fy Hy) |].
  apply chain_same; [exact T | exact T1 | exact Fy |]. intros z Hz.
  destruct (region_up y z Fy (or_intror Hy) Hz) as [Iz | Cz].
  - pose proof (chain_found m y z T Fy Hz) as Fz. unfold up_of, found in *. rewrite (frame_find z Fz Iz).
    destruct (find_group m z); [split; [reflexivity | discriminate] | contradiction].
  - destruct K as (_ & _ & Ck & _). destruct (Ck z Cz) as (Uz & _ & Fz1). split; [exact Uz | exact Fz1].
Qed.

Lemma region_round_around y : found m y -> (within m y g = true \/ In y (chain m g)) -> round_around m1 y = round_around m y.
Proof.
  intros Fy Ry. unfold round_around. rewrite (region_chain y Fy Ry). apply find_ext_in. intros z Hz.
  unfold is_round. rewrite (frame_kind z (chain_found m y z T Fy Hz) (region_up y z Fy Ry Hz)). reflexivity.
Qed.

Lemma frame_held x f : found m x -> within m x g = true -> relevant m F f = true -> held m1 x f = held m x f.
Proof.
  intros Fx Hx Rf. unfold held.
  assert (V : filter (fun h => match round_around m1 h with Some r => made_inside m1 r f | None => true end) (chain m1 x) =
              filter (fun h => match round_around m h with Some r => made_inside m r f | None => true end) (chain m x)).
  { rewrite (frame_chain x Fx Hx). apply filter_ext_in. intros y Hy.
    pose proof (chain_found m x y T Fx Hy) as Fy.
    rewrite (region_round_around y Fy (inner_chain x y Fx Hx Hy)).
    destruct (round_around m y) as [r |] eqn:Er; [| reflexivity].
    apply (frame_made_inside_chain x r f Fx Hx); [| exact Rf].
    destruct (round_around_spec m y r Er) as [Hr _].
    destruct (chain_suffix m x y T Fx Hy) as [p Ep]. rewrite Ep. apply in_or_app. right. exact Hr. }
  rewrite V. apply held_in_layers. intros y Hy. apply filter_In in Hy as [Hy _]. apply (frame_layer x); assumption.
Qed.

Lemma frame_gone f b n : fact_of_code f = Owned b n -> relevant m F f = true -> gone m1 b = gone m b.
Proof.
  intros E Rf. unfold relevant, has_left, untold in Rf. rewrite E in Rf. rewrite orb_false_r in Rf.
  apply orb_true_iff in Rf as [Rf | Rf].
  - destruct K as (_ & _ & _ & _ & _ & _ & _ & _ & G & _). apply (G f b n E Rf).
  - destruct K as (_ & _ & _ & _ & _ & _ & _ & G & _). rewrite Rf. apply G. assumption.
Qed.

Lemma frame_seen u f : found m (group_of u) -> within m (group_of u) g = true -> relevant m F f = true ->
  seen improve m1 u f = seen improve m u f.
Proof.
  intros Fu H Rf. unfold seen. destruct (fact_of_code f) as [b n | c] eqn:E.
  - rewrite (frame_gone f b n E Rf). destruct (_ || gone m b); [apply frame_held |]; auto.
  - apply frame_held; assumption.
Qed.

Lemma frame_made_inside_F f : made_inside m F f = true -> made_inside m1 F f = true.
Proof.
  intro H. destruct K as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Mi). unfold F in *.
  rewrite (Mi (home m g) f (home_in m g) ltac:(unfold relevant; rewrite H; reflexivity)). exact H.
Qed.


(* Whose attempt a group inside [g] is in is the same. *)
Lemma frame_attempt x : found m x -> within m x g = true -> attempt_of m1 x = attempt_of m x.
Proof.
  intros Fx Hx. apply attempt_of_same; [apply (frame_chain x Fx Hx) |].
  intros y Hy. apply frame_kind; [apply (chain_found m x y T Fx Hy) | apply (inner_chain x y Fx Hx Hy)].
Qed.

Lemma kept_for_reads : reads_kept m m1 g.
Proof.
  pose proof K as (_ & Back & _ & Pt & Pi & _ & _ & Gn & Go & _ & _ & Mi).
  split.
  - intros x Fx Sx. apply strictly_iff in Sx as [Wx _]. apply frame_find; assumption.
  - intros h Hg. exists h. rewrite (frame_find g Fg (within_refl m g)). auto.
  - exact Back.
  - intros x a Fx Wx _ _. apply frame_within; assumption.
  - intros x Fx Wx. destruct (frame_line x Fx Wx) as [_ E]. split; [exact E | split; [apply frame_attempt; assumption |]].
    apply frame_kind; [apply (chain_found m x); [exact T | exact Fx | apply frame_of_in] | apply (line_region x _ Fx Wx (frame_of_to_frame m x))].
  - exact Pt.
  - exact Pi.
  - intros z f Fz [Wz | [Cz _]] Rf; [apply frame_made_inside; assumption | apply (Mi z f Cz Rf)].
  - exact Gn.
  - exact Go.
  - intros x f Fx Wx Rf. apply frame_held; assumption.
  - intros x f Fx Wx Mf. apply frame_made_here; assumption.
  - intros x f c Fx Wx E M. apply (frame_made_around x f c); assumption.
Qed.

End Frame.

(* Strictly inside a group inside [a]: strictly inside [a]. *)
Lemma strictly_within mm x y a : tree mm -> found mm x -> strictly mm x y = true -> within mm y a = true -> strictly mm x a = true.
Proof.
  intros Tm Fx S Wya. apply strictly_iff in S as [Wxy Nxy]. apply strictly_iff. split; [apply (within_trans mm x y a Tm Fx Wxy Wya) |].
  intro E. subst a. apply Nxy. apply (within_antisym mm x y Tm Fx Wxy Wya).
Qed.

(* A fact told on a group's line to its frame is made inside the frame. *)
Lemma made_here_frame m g c : tree m -> through m [] = false -> found m g -> made_here m g c = true ->
  made_inside m (frame_of m g) c = true.
Proof.
  intros T R Fg M. unfold made_here, made_inside in *. destruct (fact_of_code c) as [b n | c'].
  - unfold kind_of in M. destruct (find_group m (frame_of m g)) as [h |] eqn:Eh; [| discriminate].
    apply find_group_some in Eh as [Hin Gh]. apply existsb_exists. exists h. split; [exact Hin |].
    destruct (kind h); try discriminate. rewrite M, Gh, within_refl. reflexivity.
  - apply existsb_exists in M as [y [Hy My]]. unfold made_of in My.
    destruct (find_group m y) as [hy |] eqn:Ey; [| discriminate]. apply find_group_some in Ey as [Hin Gy].
    apply existsb_exists. exists hy. split; [exact Hin |]. rewrite Gy, (line_within m g T R Fg y Hy). exact My.
Qed.

Lemma frame_of_not_through m x : tree m -> through m [] = false -> found m x -> through m x = false -> frame_of m x = x.
Proof.
  intros T R F Tx. destruct (list_eq_dec Nat.eq_dec x []) as [-> | N]; [apply (frame_of_root m T R) |].
  rewrite (frame_of_cons m x T R F N), Tx. reflexivity.
Qed.

Lemma existsb_filter_sub {A} (p q : A -> bool) l : (forall x, In x l -> p x = true -> q x = true) -> existsb p (filter q l) = existsb p l.
Proof.
  induction l as [| x l IH]; intro H; simpl; [reflexivity |].
  destruct (q x) eqn:Q; simpl; [rewrite IH; [reflexivity | intros; apply H; [right |]; assumption] |].
  destruct (p x) eqn:P; [rewrite (H x (or_introl eq_refl) P) in Q; discriminate |]. simpl. apply IH. intros; apply H; [right |]; assumption.
Qed.

Lemma existsb_perm {A} (p : A -> bool) l l' : Permutation l l' -> existsb p l = existsb p l'.
Proof.
  induction 1 as [| x l l' _ IH | x y l | l l' l'' _ IH1 _ IH2]; simpl; try congruence.
  rewrite !orb_assoc, (orb_comm (p y)). reflexivity.
Qed.

Lemma list_max_perm l l' : Permutation l l' -> list_max l = list_max l'.
Proof. induction 1; unfold list_max in *; simpl; lia. Qed.

Lemma flat_map_filter_none {A B} (f : A -> list B) (q : A -> bool) l :
  (forall x, In x l -> q x = false -> f x = []) -> flat_map f (filter q l) = flat_map f l.
Proof.
  induction l as [| x l IH]; intro H; simpl; [reflexivity |].
  destruct (q x) eqn:Q; simpl; rewrite IH by (intros; apply H; [right |]; assumption); [reflexivity |].
  rewrite (H x (or_introl eq_refl) Q). reflexivity.
Qed.

Lemma flat_map_ext_in {A B} (f g : A -> list B) l : (forall x, In x l -> f x = g x) -> flat_map f l = flat_map g l.
Proof.
  induction l as [| x l IH]; intro H; simpl; [reflexivity |].
  rewrite (H x (or_introl eq_refl)), IH; [reflexivity |]. intros y Hy. apply H. right. exact Hy.
Qed.

(* ------------------------------------------------------------ a group's step where what it reads is kept *)

Section Reads.
Local Set Default Proof Using "All".
Variables (m m1 : machine) (g : list nat).
Hypotheses (W : wf improve m) (W1 : wf improve m1)
           (Rt : kind_of m [] = Root) (Fg : found m g) (K : reads_kept m m1 g).

Let T : tree m := proj1 W.
Let T1 : tree m1 := proj1 W1.
Let Nm : names_once m := proj1 (proj2 W).
Let Nm1 : names_once m1 := proj1 (proj2 W1).
Let F := home m g.
Let R : through m [] = false := through_root m Rt.

Lemma read_find x : found m x -> strictly m x g = true -> find_group m1 x = find_group m x.
Proof. apply (reads_inner _ _ _ K). Qed.

Lemma read_within x a : found m x -> within m x g = true -> found m a -> within m a g = true -> within m1 x a = within m x a.
Proof. apply (reads_within _ _ _ K). Qed.

Lemma read_within_g x : found m x -> within m x g = true -> within m1 x g = true.
Proof. intros Fx Wx. rewrite (read_within x g Fx Wx Fg (within_refl m g)). exact Wx. Qed.

Lemma read_strictly x a : found m x -> within m x g = true -> found m a -> within m a g = true -> strictly m1 x a = strictly m x a.
Proof. intros Fx Wx Fa Wa. unfold strictly. rewrite (read_within x a Fx Wx Fa Wa). reflexivity. Qed.

Lemma read_kind x : found m x -> within m x g = true -> kind_of m1 x = kind_of m x.
Proof.
  intros Fx Wx. destruct (list_eq_dec Nat.eq_dec x g) as [-> | N].
  - unfold kind_of. destruct (find_group m g) as [h |] eqn:Hg; [| contradiction].
    destruct (reads_self _ _ _ K h Hg) as (h1 & Hg1 & _ & Kd & _). rewrite Hg1. exact Kd.
  - unfold kind_of. rewrite read_find; [reflexivity | exact Fx | apply strictly_iff; split; assumption].
Qed.

Lemma read_through x : found m x -> within m x g = true -> through m1 x = through m x.
Proof. intros Fx Wx. unfold through. rewrite (read_kind x Fx Wx). reflexivity. Qed.

(* A group inside [g] that hangs under a group still does. *)
Lemma read_up x : found m x -> within m x g = true -> up_of m x <> [] -> up_of m1 x <> [].
Proof.
  intros Fx Wx Nu. destruct (list_eq_dec Nat.eq_dec x g) as [-> | N].
  - unfold up_of in *. destruct (find_group m g) as [h |] eqn:Hg; [| contradiction].
    destruct (reads_self _ _ _ K h Hg) as (h1 & Hg1 & _ & _ & _ & Up). rewrite Hg1. intro E. apply Nu, Up, E.
  - unfold up_of. rewrite read_find; [exact Nu | exact Fx | apply strictly_iff; split; assumption].
Qed.

Lemma read_line x : found m x -> within m x g = true -> frame_of m1 x = frame_of m x.
Proof. intros Fx Wx. apply (reads_frame _ _ _ K x Fx Wx). Qed.

Lemma read_attempt x : found m x -> within m x g = true -> attempt_of m1 x = attempt_of m x.
Proof. intros Fx Wx. apply (reads_frame _ _ _ K x Fx Wx). Qed.

Lemma read_is_block x : found m x -> within m x g = true -> is_block m1 (frame_of m1 x) = is_block m (frame_of m x).
Proof.
  intros Fx Wx. rewrite (read_line x Fx Wx). unfold is_block. destruct (reads_frame _ _ _ K x Fx Wx) as (_ & _ & E). rewrite E. reflexivity.
Qed.

Lemma read_inner_chain x y : found m x -> within m x g = true -> In y (chain m x) -> within m y g = true \/ In y (chain m g).
Proof.
  intros Fx Hx Hy. apply within_iff in Hy. destruct (comparable_within m x y g T Fx Hy Hx) as [H | H]; [left; exact H |].
  right. apply within_iff. exact H.
Qed.

Lemma read_task_in t : In t (tasks m) -> within m (group_of t) g = true -> In t (tasks m1).
Proof.
  intros Hin Hw. pose proof (reads_tasks _ _ _ K) as Pt.
  assert (H : In t (filter (fun t => within m (group_of t) g) (tasks m))) by (apply filter_In; auto).
  apply (Permutation_in _ (Permutation_sym Pt)) in H. apply filter_In in H. apply H.
Qed.

Lemma read_task_in1 t : In t (tasks m1) -> within m1 (group_of t) g = true -> In t (tasks m) /\ within m (group_of t) g = true.
Proof.
  intros Hin Hw. pose proof (reads_tasks _ _ _ K) as Pt.
  assert (H : In t (filter (fun t => within m1 (group_of t) g) (tasks m1))) by (apply filter_In; auto).
  apply (Permutation_in _ Pt) in H. apply filter_In in H. apply H.
Qed.

Lemma read_item_in e : In e (items m) -> within m (fst (fst e)) g = true -> In e (items m1).
Proof.
  intros Hin Hw. pose proof (reads_items _ _ _ K) as Pi.
  assert (H : In e (filter (fun e => within m (fst (fst e)) g) (items m))) by (apply filter_In; auto).
  apply (Permutation_in _ (Permutation_sym Pi)) in H. apply filter_In in H. apply H.
Qed.

Lemma read_in_groups h : In h (groups m) -> strictly m (gid h) g = true -> In h (groups m1).
Proof.
  intros Hin Hs. assert (E : find_group m (gid h) = Some h) by (apply find_group_in; assumption).
  rewrite <- (read_find _ (group_found m h Nm Hin) Hs) in E. apply find_group_some in E. apply E.
Qed.

Lemma read_in_groups1 h : In h (groups m1) -> strictly m1 (gid h) g = true -> In h (groups m) /\ strictly m (gid h) g = true.
Proof.
  intros Hin Hs. assert (E : find_group m1 (gid h) = Some h) by (apply find_group_in; assumption).
  apply strictly_iff in Hs as [Hw Ne].
  destruct (reads_back _ _ _ K (gid h) ltac:(unfold found; congruence) Hw) as [Fh Wm].
  assert (Sm : strictly m (gid h) g = true) by (apply strictly_iff; split; assumption).
  rewrite (read_find _ Fh Sm) in E. apply find_group_some in E. split; [apply E | exact Sm].
Qed.

Lemma read_existsb_groups (Q1 Q0 : group -> bool) :
  (forall h, In h (groups m1) -> Q1 h = true -> strictly m1 (gid h) g = true) ->
  (forall h, In h (groups m) -> Q0 h = true -> strictly m (gid h) g = true) ->
  (forall h, In h (groups m) -> strictly m (gid h) g = true -> Q1 h = Q0 h) ->
  existsb Q1 (groups m1) = existsb Q0 (groups m).
Proof.
  intros H1 H0 E. destruct (existsb Q0 (groups m)) eqn:E0.
  - apply existsb_exists in E0 as [h [Hin Hp]]. apply existsb_exists. exists h.
    pose proof (H0 h Hin Hp) as Wh. split; [apply read_in_groups; assumption | rewrite E; assumption].
  - destruct (existsb Q1 (groups m1)) eqn:E1; [| reflexivity].
    apply existsb_exists in E1 as [h [Hin Hp]]. destruct (read_in_groups1 h Hin (H1 h Hin Hp)) as [Hin0 Wh].
    rewrite <- E0. symmetry. apply existsb_exists. exists h. split; [assumption | rewrite <- E; assumption].
Qed.

(* The home of [g] is inside [g], or on its way out and not seen through. *)
Lemma read_home_region : within m F g = true \/ (In F (chain m g) /\ through m F = false).
Proof.
  unfold F, home. destruct (kind_of m g); try (left; apply within_refl).
  right. split; [apply frame_of_in | apply (frame_not_through m g T R Fg)].
Qed.

Lemma read_made_inside z f : found m z -> (within m z g = true \/ (In z (chain m g) /\ through m z = false)) ->
  relevant m F f = true -> made_inside m1 z f = made_inside m z f.
Proof. apply (reads_made_inside _ _ _ K). Qed.

Lemma read_made_inside_F f : made_inside m F f = true -> made_inside m1 F f = true.
Proof.
  intro H. rewrite (read_made_inside F f); [exact H | apply (chain_found m g); [exact T | exact Fg | apply home_in] | apply read_home_region |].
  unfold relevant. rewrite H. reflexivity.
Qed.

Lemma read_gone f b n : fact_of_code f = Owned b n -> relevant m F f = true -> gone m1 b = gone m b.
Proof.
  intros E Rf. unfold relevant, has_left, untold in Rf. rewrite E in Rf. rewrite orb_false_r in Rf.
  apply orb_true_iff in Rf as [Rf | Rf]; [apply (reads_gone_owned _ _ _ K f b n E Rf) |].
  rewrite Rf. apply (reads_gone _ _ _ K). exact Rf.
Qed.

Lemma read_held x f : found m x -> within m x g = true -> relevant m F f = true -> held m1 x f = held m x f.
Proof. apply (reads_held _ _ _ K). Qed.

Lemma read_made_here x f : found m x -> within m x g = true ->
  (forall c, fact_of_code f = Made c -> made_inside m F f = true) -> made_here m1 x f = made_here m x f.
Proof. apply (reads_made_here _ _ _ K). Qed.

Lemma read_made_around x f c : found m x -> within m x g = true -> fact_of_code f = Made c -> made_inside m F f = true ->
  made_around m1 x f = made_around m x f.
Proof. apply (reads_made_around _ _ _ K). Qed.

Lemma read_seen u f : found m (group_of u) -> within m (group_of u) g = true -> relevant m F f = true ->
  seen improve m1 u f = seen improve m u f.
Proof.
  intros Fu H Rf. unfold seen. destruct (fact_of_code f) as [b n | c] eqn:E.
  - rewrite (read_gone f b n E Rf). destruct (_ || gone m b); [apply read_held |]; auto.
  - apply read_held; assumption.
Qed.

(* The frame of a group inside [g] is inside [g], or is [g]'s frame. *)
Lemma frame_of_inner_or y : found m y -> within m y g = true -> within m (frame_of m y) g = true \/ frame_of m y = frame_of m g.
Proof.
  revert y. apply (tree_ind m (fun y => within m y g = true -> within m (frame_of m y) g = true \/ frame_of m y = frame_of m g) T).
  - intro Wr. apply within_iff in Wr. rewrite (chain_root m T) in Wr. destruct Wr as [E | []]. right. rewrite E. reflexivity.
  - intros y Fy Ny IH Wy. destruct (list_eq_dec Nat.eq_dec y g) as [-> | Nyg]; [right; reflexivity |].
    rewrite (frame_of_cons m y T R Fy Ny). destruct (through m y); [| left; exact Wy].
    apply IH. rewrite (within_step m y g T Fy Ny) in Wy. apply orb_true_iff in Wy as [E | E]; [| exact E].
    apply same_path_true in E. congruence.
Qed.

Lemma frame_others u i j gu :
  nth_error (tasks m) j = Some u -> nth_error (tasks m1) i = Some u -> within m (group_of u) g = true ->
  found m gu -> within m gu g = true ->
  existsb (fun t => within m (group_of t) gu) (without j (tasks m)) = true ->
  existsb (fun t => within m1 (group_of t) gu) (without i (tasks m1)) = true.
Proof.
  intros Hj Hi Hu Fgu Hg E.
  pose proof (reads_tasks _ _ _ K) as Pt.
  assert (Fu : found m (group_of u)) by (apply (tasks_in m u W); eapply nth_error_In; eassumption).
  assert (Hu1 : within m1 (group_of u) g = true) by (apply read_within_g; assumption).
  pose proof (filter_without (fun t => within m (group_of t) g) _ _ _ Hj Hu) as A.
  pose proof (filter_without (fun t => within m1 (group_of t) g) _ _ _ Hi Hu1) as A1.
  assert (Pr : Permutation (filter (fun t => within m1 (group_of t) g) (without i (tasks m1)))
                           (filter (fun t => within m (group_of t) g) (without j (tasks m)))).
  { apply (Permutation_cons_inv (a := u)). eapply Permutation_trans; [apply Permutation_sym, A1 |].
    eapply Permutation_trans; [exact Pt | exact A]. }
  apply existsb_exists in E as [t [Ht Et]].
  assert (Ft : found m (group_of t)) by (apply (tasks_in m t W); eapply in_without_in; eassumption).
  assert (Tk : within m (group_of t) g = true) by (apply (within_trans m _ gu g T Ft Et Hg)).
  assert (In1 : In t (filter (fun t => within m1 (group_of t) g) (without i (tasks m1)))).
  { apply (Permutation_in _ (Permutation_sym Pr)). apply filter_In. split; assumption. }
  apply filter_In in In1 as [In1 _]. apply existsb_exists. exists t. split; [assumption |].
  rewrite read_within; assumption.
Qed.

(* A task inside [g] blocked on what it may wait on stays blocked. *)
Lemma frame_blocked u i j :
  nth_error (tasks m) j = Some u -> nth_error (tasks m1) i = Some u -> within m (group_of u) g = true ->
  (opener u = true \/ answering u = true \/ relevant m F (waits_on u) = true) ->
  step_task m j u = None -> step_task m1 i u = None.
Proof.
  intros Hj Hi Hk Hw H.
  assert (Fu : found m (group_of u)) by (apply (tasks_in m u W); eapply nth_error_In; eassumption).
  unfold Machine.step_task in H |- *. cbv zeta in H |- *.
  unfold opener, answering, waits_on in Hw.
  destruct (prog_of u) as [r | q kk | f v kk | q us a kk | pt body kk | body kk] eqn:Ep.
  - destruct (stack u) as [| [] [|]] eqn:Es; try discriminate.
    all: try (destruct (same_path (group_of u) _) eqn:E; [discriminate | reflexivity]).
    match type of H with context [if ?b then _ else _] => destruct b eqn:E; [| discriminate] end.
    rewrite (existsb_other_index (fun t => within m (group_of t) (group_of u)) (tasks m) j) in E.
    rewrite (existsb_other_index (fun t => within m1 (group_of t) (group_of u)) (tasks m1) i).
    apply orb_true_iff in E as [E | E].
    2: { assert (U1 : negb (same_path (up_of m1 (group_of u)) []) = true).
         { apply negb_true_iff. destruct (same_path (up_of m1 (group_of u)) []) eqn:E1; [| reflexivity].
           apply same_path_true in E1. exfalso. revert E1. apply read_up; [assumption | assumption |].
           intro E0. rewrite E0, same_path_refl in E. discriminate. }
         rewrite U1, !orb_true_r. reflexivity. }
    apply orb_true_iff in E as [E | E]; [apply orb_true_iff in E as [E | E] |].
    + rewrite (frame_others u i j (group_of u) Hj Hi Hk Fu Hk E). reflexivity.
    + apply existsb_exists in E as [h [Hh Eh]].
      assert (Wh : within m (gid h) g = true)
        by (apply strictly_iff in Eh; apply (within_trans m _ (group_of u)); [exact T | apply group_found; assumption | apply Eh | assumption]).
      assert (Hh1 : In h (groups m1))
        by (apply read_in_groups; [assumption | apply (strictly_within m (gid h) (group_of u) g T (group_found m h Nm Hh) Eh Hk)]).
      assert (B1 : existsb (fun h => strictly m1 (gid h) (group_of u)) (groups m1) = true).
      { apply existsb_exists. exists h. split; [assumption |].
        rewrite read_strictly; [exact Eh | apply group_found; assumption | assumption | assumption | assumption]. }
      rewrite B1, orb_true_r. reflexivity.
    + apply existsb_exists in E as [e [He Ee]].
      assert (Fe : found m (fst (fst e))) by (apply W; assumption).
      assert (We : within m (fst (fst e)) g = true) by (apply (within_trans m _ (group_of u) g T Fe Ee Hk)).
      assert (B1 : existsb (fun e => within m1 (fst (fst e)) (group_of u)) (items m1) = true).
      { apply existsb_exists. exists e. split; [apply read_item_in; assumption |].
        rewrite read_within; [exact Ee | assumption | assumption | assumption | assumption]. }
      rewrite B1, !orb_true_r. reflexivity.
  - destruct Hw as [Hw | [Hw | Hw]]; [discriminate | discriminate |].
    destruct q; try discriminate; simpl in Hw; rewrite (read_seen u); try assumption;
      (destruct (seen improve m u (fact_code f)) as [w |]; [| reflexivity];
       match goal with |- (if ?b then _ else _) = None => destruct b; [discriminate | reflexivity] end).
  - destruct Hw as [Hw | [Hw | Hw]]; [discriminate | discriminate |]. simpl in Hw.
    destruct (holds_no_hole cells_of f v); simpl in H |- *; [| discriminate].
    destruct f as [b n | c].
    + rewrite (read_made_here (group_of u) (fact_code (Owned b n)) Fu Hk) by (intros c E; rewrite fact_of_code_code in E; discriminate).
      destruct (made_here m (group_of u) (fact_code (Owned b n))); [destruct (told_in improve shape_of m (group_of u) (fact_code (Owned b n)) v); discriminate |].
      rewrite (read_is_block (group_of u) Fu Hk).
      destruct (negb (Nat.eqb b (block_of u)) || is_block m (frame_of m (group_of u))); [discriminate |].
      unfold made_around in H |- *. rewrite fact_of_code_code in H |- *. simpl in H |- *.
      rewrite read_held; try assumption. finish_none.
    + destruct (is_hole c) eqn:Hc.
      * assert (M : made_inside m F (fact_code (Made c)) = true).
        { unfold relevant, has_left, untold in Hw. rewrite fact_of_code_code, Hc in Hw. simpl in Hw. rewrite !orb_false_r in Hw. assumption. }
        rewrite (read_made_here (group_of u) (fact_code (Made c)) Fu Hk) by (intros c' _; exact M).
        destruct (made_here m (group_of u) (fact_code (Made c))); [destruct (told_in improve shape_of m (group_of u) (fact_code (Made c)) v); discriminate |].
        cbn beta iota in H |- *. cbn [negb orb] in H |- *.
        rewrite (read_made_around (group_of u) (fact_code (Made c)) c Fu Hk (fact_of_code_code _) M).
        rewrite read_held; try assumption. finish_none.
      * exfalso. destruct (made_here m (group_of u) (fact_code (Made c))); [destruct (told_in improve shape_of m (group_of u) (fact_code (Made c)) v); discriminate |].
        cbn beta iota in H. discriminate.
  - destruct (Nat.eqb _ 0); discriminate.
  - destruct (entered_put u pt) as [[] |]; discriminate.
  - destruct (Nat.ltb 0 (stage_of u)); [reflexivity | discriminate].
Qed.

(* What a task inside a stable [g] is: blocked, and waiting on what is
   relevant, or to open a trial, or to answer. *)
Lemma waits_kept t j :
  nth_error (tasks m) j = Some t -> within m (group_of t) g = true -> stable_in m g F = true ->
  can_step m j t = false /\ (opener t = true \/ answering t = true \/ relevant m F (waits_on t) = true).
Proof.
  intros Hj Hw S. unfold Machine.stable_in in S. rewrite forallb_forall in S.
  specialize (S (j, t) (nth_in_indexed _ _ _ Hj)). simpl in S. rewrite Hw in S. simpl in S.
  apply andb_true_iff in S as [S1 S2]. apply negb_true_iff in S1. split; [assumption |].
  unfold relevant. repeat rewrite orb_true_iff in S2. repeat rewrite orb_true_iff. tauto.
Qed.

Lemma frame_stable : stable_in m g F = true -> stable_in m1 g F = true.
Proof.
  intro S. unfold Machine.stable_in. apply forallb_forall. intros [i t] Hin. simpl.
  destruct (within m1 (group_of t) g) eqn:Wt; [simpl | reflexivity].
  apply in_indexed in Hin. destruct (read_task_in1 t (nth_error_In _ _ Hin) Wt) as [Ht Wt0].
  apply In_nth_error in Ht as [j Hj].
  destruct (waits_kept t j Hj Wt0 S) as [Cs Wc].
  assert (B : step_task m1 i t = None).
  { apply (frame_blocked t i j Hj Hin Wt0 Wc). unfold Machine.can_step in Cs. destruct (step_task m j t); [discriminate | reflexivity]. }
  unfold Machine.can_step. rewrite B. simpl.
  assert (Ft : found m (group_of t)) by (apply (tasks_in m t W); eapply nth_error_In; eassumption).
  destruct Wc as [Wc | [Wc | Wc]]; [rewrite Wc; reflexivity | rewrite Wc, orb_true_r; reflexivity |].
  unfold relevant in Wc.
  apply orb_true_iff in Wc as [Wc | Wc]; [apply orb_true_iff in Wc as [Wc | Wc] |].
  - rewrite (read_made_inside_F _ Wc). rewrite !orb_true_r. reflexivity.
  - unfold has_left in Wc |- *. destruct (fact_of_code (waits_on t)); [| discriminate].
    rewrite (reads_gone _ _ _ K _ Wc). rewrite !orb_true_r. reflexivity.
  - rewrite Wc. rewrite !orb_true_r. reflexivity.
Qed.

(* A group inside [g] that is not stable stays so. *)
Lemma frame_unstable y : stable_in m g F = true -> found m y -> within m y g = true ->
  stable_in m y (frame_of m y) = false -> stable_in m1 y (frame_of m1 y) = false.
Proof.
  intros S Fy Wy Sy. rewrite (read_line y Fy Wy).
  pose proof (frame_inner m g T R Fg y Fy Wy) as Hfy.
  assert (Ffy : found m (frame_of m y)) by (apply (chain_found m y); [exact T | exact Fy | apply frame_of_in]).
  unfold Machine.stable_in in Sy. apply forallb_false_exists in Sy as [[j u] [Hin Hu]].
  simpl in Hu. apply orb_false_iff in Hu as [Hu1 Hu2]. apply negb_false_iff in Hu1.
  apply in_indexed in Hin.
  assert (Fu : found m (group_of u)) by (apply (tasks_in m u W); eapply nth_error_In; eassumption).
  assert (Wu : within m (group_of u) g = true) by (apply (within_trans m _ y g T Fu Hu1 Wy)).
  destruct (waits_kept u j Hin Wu S) as [Cs Wc].
  rewrite Cs in Hu2. simpl in Hu2.
  apply orb_false_iff in Hu2 as [Hu2 Hl]. apply orb_false_iff in Hu2 as [Hu2 Hm].
  apply orb_false_iff in Hu2 as [Hu2 Hun]. apply orb_false_iff in Hu2 as [Ho Ha].
  destruct Wc as [Wc | [Wc | Wc]]; [congruence | congruence |].
  assert (Mk : made_inside m F (waits_on u) = true).
  { unfold relevant in Wc. rewrite Hl, Hun in Wc. rewrite !orb_false_r in Wc. assumption. }
  pose proof (read_task_in u (nth_error_In _ _ Hin) Wu) as Hu1'. apply In_nth_error in Hu1' as [i Hi].
  unfold Machine.stable_in. apply forallb_false_exists_intro with (i, u); [apply nth_in_indexed; assumption |].
  simpl. rewrite (read_within (group_of u) y Fu Wu Fy Wy), Hu1. simpl.
  rewrite Ho, Ha, Hun. simpl.
  assert (Hm1 : made_inside m1 (frame_of m y) (waits_on u) = false).
  { destruct (frame_of_inner_or y Fy Wy) as [Hy | Hy].
    - rewrite (read_made_inside (frame_of m y) (waits_on u) Ffy (or_introl Hy) Wc). exact Hm.
    - exfalso. rewrite Hy in Hm. apply not_true_iff_false in Hm. apply Hm.
      apply (made_inside_mono m F (frame_of m g) _ T Nm); [| exact Mk].
      unfold F, home. destruct (kind_of m g); try apply within_refl; apply within_iff, frame_of_in. }
  rewrite Hm1. simpl.
  assert (Hl1 : has_left m1 (waits_on u) = false).
  { unfold has_left in Hl |- *. destruct (fact_of_code (waits_on u)) as [b n |] eqn:E; [| reflexivity].
    rewrite (read_gone (waits_on u) b n E); [assumption |]. unfold relevant. rewrite Mk. reflexivity. }
  rewrite Hl1. rewrite andb_false_r. reflexivity.
Qed.

(* What a blocked task inside [g] waits on reads the same around any
   group inside [g] or on [g]'s way out. *)
Lemma frame_waitcond t j z :
  stable_in m g F = true -> nth_error (tasks m) j = Some t -> within m (group_of t) g = true -> found m z ->
  (within m z g = true \/ (In z (chain m g) /\ through m z = false)) ->
  (opener t || answering t || untold (waits_on t) || made_inside m1 z (waits_on t) || has_left m1 (waits_on t)) =
  (opener t || answering t || untold (waits_on t) || made_inside m z (waits_on t) || has_left m (waits_on t)).
Proof.
  intros S Hj Hw Fz Rz. destruct (waits_kept t j Hj Hw S) as [_ [Wc | [Wc | Wc]]]; [rewrite Wc; reflexivity | rewrite Wc, orb_true_r; reflexivity |].
  assert (Mz : made_inside m1 z (waits_on t) = made_inside m z (waits_on t)).
  { apply (read_made_inside z _ Fz Rz Wc). }
  assert (Hl : has_left m1 (waits_on t) = has_left m (waits_on t)).
  { unfold has_left. destruct (fact_of_code (waits_on t)) as [b n |] eqn:E; [| reflexivity]. apply (read_gone _ b n E Wc). }
  rewrite Mz, Hl. reflexivity.
Qed.

(* Whether a group inside [g] is stable against a group inside [g] or on
   its way out is the same: every task inside [g] stays blocked. *)
Lemma frame_stable_in y z :
  stable_in m g F = true -> found m y -> within m y g = true -> found m z ->
  (within m z g = true \/ (In z (chain m g) /\ through m z = false)) ->
  stable_in m1 y z = stable_in m y z.
Proof.
  intros S Fy Wy Fz Rz. unfold Machine.stable_in.
  destruct (forallb _ (indexed (tasks m))) eqn:E0, (forallb _ (indexed (tasks m1))) eqn:E1; try reflexivity; exfalso.
  - apply forallb_false_exists in E1 as [[i t] [Hin Ht]]. simpl in Ht. apply orb_false_iff in Ht as [Ht1 Ht2].
    apply negb_false_iff in Ht1. apply in_indexed in Hin.
    assert (Wt1 : within m1 (group_of t) g = true).
    { apply (within_trans m1 _ y g T1); [apply (tasks_in m1 t W1); eapply nth_error_In; eassumption | exact Ht1 |].
      apply read_within_g; assumption. }
    destruct (read_task_in1 t (nth_error_In _ _ Hin) Wt1) as [Ht0 Wt]. apply In_nth_error in Ht0 as [j Hj].
    assert (Ft : found m (group_of t)) by (apply (tasks_in m t W); eapply nth_error_In; eassumption).
    rewrite forallb_forall in E0. specialize (E0 (j, t) (nth_in_indexed _ _ _ Hj)). simpl in E0.
    rewrite (read_within (group_of t) y Ft Wt Fy Wy) in Ht1. rewrite Ht1 in E0. simpl in E0.
    apply andb_true_iff in E0 as [C0 Q0]. apply negb_true_iff in C0.
    destruct (waits_kept t j Hj Wt S) as [_ Wc].
    assert (C1 : can_step m1 i t = false).
    { unfold Machine.can_step in C0 |- *. rewrite (frame_blocked t i j Hj Hin Wt Wc); [reflexivity |].
      destruct (step_task m j t); [discriminate | reflexivity]. }
    rewrite C1 in Ht2. simpl in Ht2. rewrite (frame_waitcond t j z S Hj Wt Fz Rz) in Ht2. congruence.
  - apply forallb_false_exists in E0 as [[j t] [Hin Ht]]. simpl in Ht. apply orb_false_iff in Ht as [Ht1 Ht2].
    apply negb_false_iff in Ht1. apply in_indexed in Hin.
    assert (Ft : found m (group_of t)) by (apply (tasks_in m t W); eapply nth_error_In; eassumption).
    assert (Wt : within m (group_of t) g = true) by (apply (within_trans m _ y g T Ft Ht1 Wy)).
    pose proof (read_task_in t (nth_error_In _ _ Hin) Wt) as Hi. apply In_nth_error in Hi as [i Hi].
    rewrite forallb_forall in E1. specialize (E1 (i, t) (nth_in_indexed _ _ _ Hi)). simpl in E1.
    rewrite (read_within (group_of t) y Ft Wt Fy Wy), Ht1 in E1. simpl in E1.
    apply andb_true_iff in E1 as [_ Q1].
    destruct (waits_kept t j Hin Wt S) as [C0 _]. rewrite C0 in Ht2. simpl in Ht2.
    rewrite (frame_waitcond t j z S Hin Wt Fz Rz) in Q1. congruence.
Qed.

Lemma frame_stable_inner y : stable_in m g F = true -> found m y -> within m y g = true -> stable m1 y = stable m y.
Proof.
  intros S Fy Wy. unfold Machine.stable. rewrite (read_line y Fy Wy).
  apply frame_stable_in; try assumption; [apply (chain_found m y); [exact T | exact Fy | apply frame_of_in] |].
  destruct (read_inner_chain y _ Fy Wy (frame_of_in m y)) as [H | H]; [left; exact H |].
  right. split; [exact H | apply (frame_not_through m y T R Fy)].
Qed.

(* Whether a round inside [g] defers is the same. *)
Lemma frame_deferring h1 : stable_in m g F = true -> In h1 (groups m) -> within m (gid h1) g = true -> deferring m1 h1 = deferring m h1.
Proof.
  intros S Hin Wh. assert (Fh : found m (gid h1)) by (apply group_found; assumption).
  unfold Machine.deferring. destruct (kind h1), (main h1); try reflexivity. f_equal. f_equal. f_equal.
  - unfold Machine.stable_alone. apply frame_stable_in; try assumption. left. exact Wh.
  - rewrite !forallb_negb_existsb. f_equal. apply read_existsb_groups.
    + intros x0 Hx E. apply negb_true_iff in E. apply orb_false_iff in E as [E _]. apply negb_false_iff in E.
      apply (strictly_within m1 (gid x0) (gid h1) g T1 (group_found m1 x0 Nm1 Hx) E). apply read_within_g; assumption.
    + intros x0 Hx E. apply negb_true_iff in E. apply orb_false_iff in E as [E _]. apply negb_false_iff in E.
      apply (strictly_within m (gid x0) (gid h1) g T (group_found m x0 Nm Hx) E Wh).
    + intros x0 Hx Sx. pose proof Sx as Wx. apply strictly_iff in Wx as [Wx _].
      unfold strictly. rewrite (read_within (gid x0) (gid h1) (group_found m x0 Nm Hx) Wx Fh Wh).
      rewrite (frame_stable_inner (gid x0) S (group_found m x0 Nm Hx) Wx). reflexivity.
Qed.

Lemma frame_busy : busy m1 g = busy m g.
Proof.
  unfold busy. f_equal.
  - rewrite !(existsb_filter_self (fun t => within _ (group_of t) g)). apply existsb_perm. apply (reads_tasks _ _ _ K).
  - apply read_existsb_groups.
    + intros h Hin H. exact H.
    + intros h Hin H. exact H.
    + intros h Hin Hs. apply strictly_iff in Hs as [Hw _].
      apply read_strictly; [apply group_found; assumption | exact Hw | exact Fg | apply within_refl].
Qed.

Lemma frame_inner_perm :
  Permutation (filter (fun h => strictly m1 (gid h) g) (groups m1)) (filter (fun h => strictly m (gid h) g) (groups m)).
Proof.
  apply NoDup_Permutation.
  - apply NoDup_filter. apply (NoDup_map_inv gid). apply Nm1.
  - apply NoDup_filter. apply (NoDup_map_inv gid). apply Nm.
  - intro h. rewrite !filter_In. split.
    + intros [Hin Hs]. apply (read_in_groups1 h Hin Hs).
    + intros [Hin Hs]. pose proof Hs as Hs'. apply strictly_iff in Hs' as [Hw _].
      split; [apply read_in_groups; assumption |].
      rewrite read_strictly; [exact Hs | apply group_found; assumption | exact Hw | exact Fg | apply within_refl].
Qed.

Lemma frame_stuck_inside : Permutation (stuck_inside m1 g) (stuck_inside m g).
Proof.
  unfold stuck_inside. cbv zeta. rewrite (read_through g Fg (within_refl m g)). destruct (through m g); [apply Permutation_refl |].
  pose proof frame_inner_perm as Pin.
  set (in1 := filter (fun h => strictly m1 (gid h) g) (groups m1)) in *.
  set (in0 := filter (fun h => strictly m (gid h) g) (groups m)) in *.
  assert (Mem : forall x, In x in0 -> found m (gid x) /\ within m (gid x) g = true).
  { intros x Hx. apply filter_In in Hx as [Hin Hs]. apply strictly_iff in Hs as [Hw _].
    split; [apply group_found; assumption | assumption]. }
  assert (Mem1 : forall y, In y (map gid in1) -> found m y /\ within m y g = true).
  { intros y Hy. apply in_map_iff in Hy as [x [<- Hx]]. apply Mem. apply (Permutation_in _ Pin). assumption. }
  assert (Ex : forall (P1 P0 : group -> bool), (forall x, In x in0 -> P1 x = P0 x) -> existsb P1 in1 = existsb P0 in0).
  { intros P1 P0 E. rewrite (existsb_perm _ _ _ Pin). apply existsb_ext_in. assumption. }
  rewrite (filter_ext_in _ (fun h => (through m h || negb (existsb (fun x => strictly m (gid x) h) in0)) &&
                                   negb (existsb (fun x => through m (gid x) && strictly m h (gid x)) in0))).
  2: { intros y Hy. destruct (Mem1 y Hy) as [Fy HyF]. rewrite (read_through y Fy HyF).
       rewrite (Ex _ (fun x => strictly m (gid x) y)).
       2: { intros x Hx. destruct (Mem x Hx) as [Fx HxF]. unfold strictly. rewrite (read_within (gid x) y Fx HxF Fy HyF). reflexivity. }
       rewrite (Ex _ (fun x => through m (gid x) && strictly m y (gid x))); [reflexivity |].
       intros x Hx. destruct (Mem x Hx) as [Fx HxF]. unfold strictly. rewrite (read_through (gid x) Fx HxF), (read_within y (gid x) Fy HyF Fx HxF).
       reflexivity. }
  assert (Pf : Permutation (filter (fun h => (through m h || negb (existsb (fun x => strictly m (gid x) h) in0)) &&
                                   negb (existsb (fun x => through m (gid x) && strictly m h (gid x)) in0)) (map gid in1))
                           (filter (fun h => (through m h || negb (existsb (fun x => strictly m (gid x) h) in0)) &&
                                   negb (existsb (fun x => through m (gid x) && strictly m h (gid x)) in0)) (map gid in0))).
  { apply Permutation_filter. apply Permutation_map. assumption. }
  destruct (filter _ (map gid in1)) as [| a l], (filter _ (map gid in0)) as [| b l'].
  - apply Permutation_refl.
  - apply Permutation_nil in Pf. discriminate.
  - apply Permutation_sym, Permutation_nil in Pf. discriminate.
  - assumption.
Qed.

Lemma frame_stuck_least : stuck_least m1 g = stuck_least m g.
Proof.
  unfold stuck_least, least.
  change (fun acc x => match acc with Some y => if earlier x y then Some x else acc | None => Some x end)
    with (least_step (list nat) (list nat) (fun x => x) earlier).
  rewrite (least_perm _ _ (fun x => x) earlier earlier_strict (list_eq_dec Nat.eq_dec) _ _ frame_stuck_inside); [reflexivity |].
  rewrite map_id. destruct (stuck_inside_alike m1 m1 g) as [_ N]; [| assumption].
  apply machines_alike_refl; [exact whole | exact cells_of | exact rule | exact declare | exact Nm1].
Qed.


Lemma attempt_inside mm x : tree mm -> found mm x -> same_path (attempt_of mm x) g = true -> within mm x g = true.
Proof. intros T0 F0 E. apply same_path_true in E. apply within_iff. rewrite <- E. apply attempt_in_chain. Qed.

Lemma frame_opener :
  match opener_at m1 g, opener_at m g with
  | Some i1, Some i => exists t, nth_error (tasks m1) i1 = Some t /\ nth_error (tasks m) i = Some t
  | None, None => True | _, _ => False end.
Proof.
  unfold opener_at. rewrite !(least_at_ext _ before_opener (fun a b => opener_lt (opener_key a) (opener_key b))) by reflexivity.
  set (ok1 := fun t => same_path (attempt_of m1 (group_of t)) g && opener t).
  set (ok := fun t => same_path (attempt_of m (group_of t)) g && opener t).
  assert (Sub : forall mm, wf improve mm -> forall okk : task -> bool, (forall t, okk t = true -> same_path (attempt_of mm (group_of t)) g = true) ->
                filter okk (filter (fun t => within mm (group_of t) g) (tasks mm)) = filter okk (tasks mm)).
  { intros mm Wm okk Hk. apply filter_sub_in. intros t Ht H. apply (attempt_inside mm); [apply Wm | apply (tasks_in mm t Wm Ht) | apply Hk, H]. }
  assert (P : Permutation (filter ok1 (tasks m1)) (filter ok (tasks m))).
  { rewrite <- (Sub m1 W1 ok1), <- (Sub m W ok) by (intros t E; apply andb_true_iff in E; apply E).
    eapply Permutation_trans; [apply Permutation_filter; apply (reads_tasks _ _ _ K) |].
    replace (filter ok1 (filter (fun t => within m (group_of t) g) (tasks m))) with (filter ok (filter (fun t => within m (group_of t) g) (tasks m)));
      [apply Permutation_refl |].
    apply filter_ext_in. intros t Ht. apply filter_In in Ht as [Ht Hw]. unfold ok, ok1.
    rewrite (read_attempt (group_of t) (tasks_in m t W Ht) Hw). reflexivity. }
  assert (N : NoDup (map opener_key (filter ok1 (tasks m1)))).
  { apply (openers_keys ok1 (tasks m1)); [intros t E; apply andb_true_iff in E; apply E | apply W1]. }
  pose proof (least_at_same task (list nat * list nat) opener_key opener_lt opener_lt_strict pair_lists_dec ok1 ok
                (tasks m1) (tasks m) P N) as L.
  destruct (least_at ok1 _ (tasks m1)), (least_at ok _ (tasks m)); try contradiction; [| exact Logic.I].
  destruct L as (t & E1 & E & _). exists t. auto.
Qed.

Lemma frame_item :
  match item_at m1 g, item_at m g with
  | Some j1, Some j => exists e, nth_error (items m1) j1 = Some e /\ nth_error (items m) j = Some e
  | None, None => True | _, _ => False end.
Proof.
  unfold item_at. rewrite !(least_at_ext _ before_item (fun a b => item_lt (item_key a) (item_key b))) by apply before_item_key.
  set (ok1 := fun e : item => same_path (attempt_of m1 (fst (fst e))) g).
  set (ok := fun e : item => same_path (attempt_of m (fst (fst e))) g).
  change (fun e : list nat * nat * task => same_path (attempt_of m1 (fst (fst e))) g) with ok1.
  change (fun e : list nat * nat * task => same_path (attempt_of m (fst (fst e))) g) with ok.
  assert (Sub : forall mm, wf improve mm -> forall okk : item -> bool, (forall e, okk e = true -> same_path (attempt_of mm (fst (fst e))) g = true) ->
                filter okk (filter (fun e => within mm (fst (fst e)) g) (items mm)) = filter okk (items mm)).
  { intros mm Wm okk Hk. apply filter_sub_in. intros e He H. apply (attempt_inside mm); [apply Wm | apply Wm; exact He | apply Hk, H]. }
  assert (P : Permutation (filter ok1 (items m1)) (filter ok (items m))).
  { rewrite <- (Sub m1 W1 ok1), <- (Sub m W ok) by (intros e E; exact E).
    eapply Permutation_trans; [apply Permutation_filter; apply (reads_items _ _ _ K) |].
    replace (filter ok1 (filter (fun e => within m (fst (fst e)) g) (items m))) with (filter ok (filter (fun e => within m (fst (fst e)) g) (items m)));
      [apply Permutation_refl |].
    apply filter_ext_in. intros e He. apply filter_In in He as [He Hw]. unfold ok, ok1.
    rewrite (read_attempt (fst (fst e)) ltac:(apply W; exact He) Hw). reflexivity. }
  assert (N : NoDup (map item_key (filter ok1 (items m1)))) by (apply nodup_filter_map; apply W1).
  pose proof (least_at_same item (nat * list nat) item_key item_lt item_lt_strict pair_dec ok1 ok (items m1) (items m) P N) as L.
  destruct (least_at ok1 (fun a b => item_lt (item_key a) (item_key b)) (items m1)),
           (least_at ok (fun a b => item_lt (item_key a) (item_key b)) (items m)); try contradiction; [| exact Logic.I].
  destruct L as (e & E1 & E & _). exists e. auto.
Qed.


(* What a group's freeze reads: whether an item of it is left, the tasks
   inside it that wait to read a fact read whole, and what it holds of
   those facts and where they are made. For a group that is no round and
   is stable against its frame, each of those facts is one a task inside
   it may wait on (`stable_in`), so an edit that keeps what the group
   reads keeps each of them. A round never freezes. *)
Lemma frame_freezing : no_round (kind_of m g) -> stable_in m g F = true -> kind_of m1 [] = Root ->
  (if existsb (fun e => same_path (attempt_of m1 (fst (fst e))) g) (items m1) then None else to_freeze whole m1 g) =
  (if existsb (fun e => same_path (attempt_of m (fst (fst e))) g) (items m) then None else to_freeze whole m g).
Proof.
  intros Kg S Rt1.
  assert (HF : F = frame_of m g).
  { unfold F, home. destruct (kind_of m g) eqn:Kd; cbn in Kg; try contradiction; try reflexivity.
    all: symmetry; apply (frame_of_not_through m g T R Fg); unfold through; rewrite Kd; reflexivity. }
  assert (FF : found m F) by (apply (chain_found m g F T Fg), home_in).
  assert (Fg1 : found m1 g).
  { destruct (find_group m g) as [h0 |] eqn:E0; [| contradiction].
    destruct (reads_self _ _ _ K h0 E0) as (h1 & E1 & _). unfold found. rewrite E1. discriminate. }
  (* an item of the group's attempt is left alike *)
  assert (Ei : existsb (fun e => same_path (attempt_of m1 (fst (fst e))) g) (items m1) =
               existsb (fun e => same_path (attempt_of m (fst (fst e))) g) (items m)).
  { rewrite <- (existsb_filter_sub _ (fun e => within m1 (fst (fst e)) g) (items m1))
      by (intros e He E; apply (attempt_inside m1); [exact T1 | apply W1; exact He | exact E]).
    rewrite <- (existsb_filter_sub _ (fun e => within m (fst (fst e)) g) (items m))
      by (intros e He E; apply (attempt_inside m); [exact T | apply W; exact He | exact E]).
    rewrite (existsb_perm (fun e => same_path (attempt_of m1 (fst (fst e))) g) _ _ (reads_items _ _ _ K)). apply existsb_ext_in. intros e He. apply filter_In in He as [He Hw].
    rewrite (read_attempt (fst (fst e)) ltac:(apply W; exact He) Hw). reflexivity. }
  rewrite Ei. destruct (existsb (fun e => same_path (attempt_of m (fst (fst e))) g) (items m)); [reflexivity |].
  (* each task inside the group reads whole alike *)
  assert (RW : forall t, In t (tasks m) -> within m (group_of t) g = true ->
                 reads_whole whole m1 g t = reads_whole whole m g t).
  { intros t Ht Wt. unfold reads_whole. destruct (prog_of t) as [| [] k | | | |] eqn:Pt; try reflexivity.
    assert (Ft : found m (group_of t)) by (apply (tasks_in m t W Ht)).
    rewrite (read_within (group_of t) g Ft Wt Fg (within_refl m g)), Wt.
    assert (Rel : relevant m F (fact_code f) = true).
    { apply In_nth_error in Ht as [i Hi]. unfold Machine.stable_in in S. rewrite forallb_forall in S.
      specialize (S (i, t) (nth_in_indexed _ _ _ Hi)). cbn beta iota in S. rewrite Wt in S. cbn [negb orb] in S.
      apply andb_true_iff in S as [_ S]. unfold opener, answering, waits_on in S. rewrite Pt in S. cbn [orb] in S.
      unfold relevant. destruct (untold (fact_code f)), (made_inside m F (fact_code f)), (has_left m (fact_code f)); auto. }
    assert (Mh : made_here m1 g (fact_code f) = made_here m g (fact_code f)).
    { destruct (fact_of_code (fact_code f)) as [b n | c'] eqn:Ec.
      - apply (reads_made_here _ _ _ K g _ Fg (within_refl m g)). intros c'' E. rewrite Ec in E. discriminate.
      - destruct (made_inside m F (fact_code f)) eqn:Mi.
        + apply (reads_made_here _ _ _ K g _ Fg (within_refl m g)). intros; exact Mi.
        + (* made nowhere in the frame: on neither side *)
          assert (M0 : made_here m g (fact_code f) = false).
          { destruct (made_here m g (fact_code f)) eqn:E; [| reflexivity].
            rewrite HF, (made_here_frame m g _ T R Fg E) in Mi. discriminate. }
          rewrite M0. destruct (made_here m1 g (fact_code f)) eqn:E1; [| reflexivity]. exfalso.
          pose proof (made_here_frame m1 g _ T1 (through_root m1 Rt1) Fg1 E1) as M1.
          rewrite (read_line g Fg (within_refl m g)), <- HF in M1.
          rewrite (reads_made_inside _ _ _ K F _ FF read_home_region Rel) in M1. congruence. }
    rewrite Mh. reflexivity. }
  set (L := fun mm t => match reads_whole whole mm g t with Some c => [c] | None => [] end).
  assert (Off : forall mm, forall t, within mm (group_of t) g = false -> L mm t = []).
  { intros mm t E. unfold L, reads_whole. destruct (prog_of t) as [| [] | | | |]; try reflexivity.
    destruct (whole _); [rewrite E |]; reflexivity. }
  assert (P : Permutation (flat_map (L m1) (tasks m1)) (flat_map (L m) (tasks m))).
  { rewrite <- (flat_map_filter_none (L m1) (fun t => within m1 (group_of t) g) (tasks m1)) by (intros t _ E; apply Off, E).
    rewrite <- (flat_map_filter_none (L m) (fun t => within m (group_of t) g) (tasks m)) by (intros t _ E; apply Off, E).
    eapply Permutation_trans; [apply Permutation_flat_map, (reads_tasks _ _ _ K) |].
    apply Permutation_refl'. apply flat_map_ext_in. intros t Ht. apply filter_In in Ht as [Ht Wt].
    unfold L. rewrite (RW t Ht Wt). reflexivity. }
  unfold to_freeze. fold (L m1) (L m).
  destruct (flat_map (L m) (tasks m)) as [| c cs] eqn:E.
  - apply Permutation_sym, Permutation_nil in P. rewrite P. reflexivity.
  - destruct (flat_map (L m1) (tasks m1)) as [| c1 cs1] eqn:E1; [apply Permutation_nil in P; discriminate |].
    rewrite (list_max_perm _ _ P). reflexivity.
Qed.

End Reads.

(* What makes two plans the same step: the same task opens a trial, the
   same item is chosen, the same group ends, or the group is kept. *)
Definition plan_like (m m1 : machine) (p p1 : plan) :=
  match p, p1 with
  | pOpen i t b k, pOpen i1 t1 b1 k1 => t1 = t /\ b1 = b /\ k1 = k /\ nth_error (tasks m) i = Some t /\ nth_error (tasks m1) i1 = Some t
  | pChoose j t, pChoose j1 t1 => t1 = t /\ exists e, nth_error (items m) j = Some e /\ nth_error (items m1) j1 = Some e /\ snd e = t
  | pEnd _ c w r, pEnd _ c1 w1 r1 => c1 = c /\ w1 = w /\ r1 = r
  | pKeep v, pKeep v1 => v1 = v
  | pAgain q k y st, pAgain q1 k1 y1 st1 => q1 = q /\ k1 = k /\ y1 = y /\ st1 = st
  | pFreeze c, pFreeze c1 => c1 = c
  | _, _ => False
  end.



(* A settled group is stable against its home: a trial against its frame;
   a round, which steps only where it does not defer, against itself. *)
Lemma settled_home m g h :
  tree m -> kind_of m [] = Root -> rounds_throw declare m -> found m g -> find_group m g = Some h ->
  settled m g = true -> deferring m h = false -> stable_in m g (home m g) = true.
Proof.
  intros T Rt Rth Fg Hg S Dh. unfold Machine.settled, Machine.stable in S. apply andb_true_iff in S as [S0 _].
  pose proof Hg as Hg'. apply find_group_some in Hg' as [Hin Gh].
  unfold home, kind_of. rewrite Hg. destruct (kind h) eqn:Kh;
    try (rewrite (frame_of_not_through m g T (through_root m Rt) Fg) in S0 by (unfold through, kind_of; rewrite Hg, Kh; reflexivity); exact S0).
  - exact S0.
  - unfold Machine.deferring in Dh. rewrite Kh in Dh. destruct (main h) as [r |] eqn:Mh; [| discriminate].
    assert (Th : throws declare h = true).
    { unfold throws. rewrite Kh, Mh. destruct r as [v | d]; [| reflexivity].
      pose proof (Rth h q key x start v Hin Kh Mh) as Rv. destruct (join_of (declare q) x v) as [y |]; [| reflexivity].
      apply negb_true_iff. apply Nat.eqb_neq. exact Rv. }
    rewrite Th in Dh. simpl in Dh. apply negb_false_iff in Dh. apply andb_true_iff in Dh as [Sa _].
    unfold Machine.stable_alone in Sa. rewrite Gh in Sa. exact Sa.
Qed.

(* The plan of a group reads its name, kind and answer. *)
Lemma plan_of_fields m g h h1 : gid h1 = gid h -> kind h1 = kind h -> main h1 = main h -> plan_of m g h1 = plan_of m g h.
Proof.
  intros G Kd Mn. unfold plan_of.
  replace (deferring m h1) with (deferring m h) by (unfold Machine.deferring, Machine.throws; rewrite G, Kd, Mn; reflexivity).
  rewrite Kd, Mn. reflexivity.
Qed.

(* A settled group's step after an edit that keeps what it reads: settled
   still, and the same plan. *)
Lemma frame_step_reads m m1 g h p :
  wf improve m -> wf improve m1 -> kind_of m [] = Root -> kind_of m1 [] = Root -> rounds_throw declare m -> found m g -> reads_kept m m1 g ->
  settled m g = true -> find_group m g = Some h -> plan_of m g h = Some p ->
  settled m1 g = true /\ exists h1, find_group m1 g = Some h1 /\ gid h1 = gid h /\
  exists p1, plan_of m1 g h1 = Some p1 /\ plan_like m m1 p p1.
Proof.
  intros W W1 Rt Rt1 Rth Fg K S Hg Pg.
  pose proof Hg as Hg'. apply find_group_some in Hg' as [Hin Gh].
  assert (Dh : deferring m h = false) by (unfold plan_of in Pg; destruct (deferring m h); [discriminate | reflexivity]).
  pose proof (settled_home m g h (proj1 W) Rt Rth Fg Hg S Dh) as HS.
  assert (Hwg : within m (gid h) g = true) by (rewrite Gh; apply within_refl).
  assert (S1 : settled m1 g = true).
  { rewrite <- S. unfold Machine.settled.
    rewrite (frame_stable_inner m m1 g W W1 Rt Fg K g HS Fg (within_refl m g)). f_equal.
    rewrite !forallb_negb_existsb. f_equal. apply (read_existsb_groups m m1 g W W1 Rt Fg K).
    - intros x Hx E. apply negb_true_iff in E. apply orb_false_iff in E as [E _]. apply orb_false_iff in E as [E _].
      apply negb_false_iff in E. exact E.
    - intros x Hx E. apply negb_true_iff in E. apply orb_false_iff in E as [E _]. apply orb_false_iff in E as [E _].
      apply negb_false_iff in E. exact E.
    - intros x Hx Sx. pose proof (group_found m x (proj1 (proj2 W)) Hx) as Fx. pose proof Sx as Wx. apply strictly_iff in Wx as [Wx _].
      rewrite (read_strictly m m1 g W W1 Rt Fg K (gid x) g Fx Wx Fg (within_refl m g)),
              (frame_stable_inner m m1 g W W1 Rt Fg K (gid x) HS Fx Wx),
              (frame_deferring m m1 g W W1 Rt Fg K x HS Hx Wx). reflexivity. }
  split; [exact S1 |].
  destruct (reads_self _ _ _ K h Hg) as (h1 & Hg1 & Gid & Kd & Mn & _).
  exists h1. split; [exact Hg1 | split; [exact Gid |]].
  rewrite (plan_of_fields m1 g h h1 Gid Kd Mn).
  pose proof (frame_opener m m1 g W W1 Rt Fg K) as Op.
  unfold plan_of in Pg |- *. rewrite (frame_deferring m m1 g W W1 Rt Fg K h HS Hin Hwg), Dh in *.
  destruct (opener_at m1 g) as [i1 |], (opener_at m g) as [i |]; try contradiction.
  - destruct Op as (t & E1 & E). rewrite E in Pg. rewrite E1. destruct (prog_of t); try discriminate.
    injection Pg as <-. eexists. split; [reflexivity |]. simpl. auto.
  - pose proof (frame_item m m1 g W W1 Rt Fg K) as It.
    assert (Ch : match chosen m g with
                 | Some p => exists p1, chosen m1 g = Some p1 /\ plan_like m m1 p p1
                 | None => chosen m1 g = None end).
    { unfold chosen. destruct (item_at m1 g) as [j1 |], (item_at m g) as [j |]; try contradiction; [| reflexivity].
      destruct It as (e & E1 & E). rewrite E, E1. destruct e as [[x s] t]. eexists. split; [reflexivity |].
      simpl. split; [reflexivity |]. exists (x, s, t). auto. }
    assert (Fz : no_round (kind h) ->
      (if existsb (fun e => same_path (attempt_of m1 (fst (fst e))) g) (items m1) then None else to_freeze whole m1 g) =
      (if existsb (fun e => same_path (attempt_of m (fst (fst e))) g) (items m) then None else to_freeze whole m g)).
    { intro Kn. apply (frame_freezing m m1 g W W1 Rt Fg K); [unfold kind_of; rewrite Hg; exact Kn | exact HS | exact Rt1]. }
    unfold refusal, stuck in *. rewrite (frame_busy m m1 g W W1 Rt Fg K), (frame_stuck_least m m1 g W W1 Rt Fg K).
    destruct (kind h) as [| | | | | q key x st] eqn:Kh.
    6: { (* a round never refuses *)
         destruct (main h) as [[v | d] |]; try discriminate;
         try (destruct (join_of (declare q) x v); injection Pg as <-; eexists; (split; [reflexivity | simpl; repeat split]));
         try (injection Pg as <-; eexists; split; [reflexivity | simpl; auto]). }
    all: rewrite (Fz ltac:(exact Logic.I)).
    all: destruct (if existsb (fun e => same_path (attempt_of m (fst (fst e))) g) (items m) then None
              else to_freeze whole m g) as [cf |].
    all: destruct (main h) as [[v | d] |]; try discriminate;
      try (destruct (join_of _ _ _); injection Pg as <-; eexists; split; [reflexivity | simpl; repeat split]);
      try (injection Pg as <-; eexists; split; [reflexivity | simpl; auto]);
      unfold or_else in *; destruct (chosen m g) as [pc |];
      try (destruct Ch as (p1 & Ec & Lp); rewrite Ec; injection Pg as <-; eexists; split; [reflexivity | exact Lp]);
      try (rewrite Ch; destruct (busy m g); injection Pg as <-; eexists; split; [reflexivity | simpl; auto]);
      try (rewrite Ch; injection Pg as <-; eexists; split; [reflexivity | simpl; auto]);
      destruct (busy m g); simpl; auto.
  all: try (destruct (join_of (declare q) x v); injection Pg as <-; eexists; (split; [reflexivity | simpl; repeat split])).
Qed.

(* A settled group's step after an edit outside it: settled still, and
   the same plan. *)
Lemma frame_step m m1 g h p :
  wf improve m -> wf improve m1 -> kind_of m [] = Root -> rounds_throw declare m -> found m g -> kept_for m m1 g ->
  settled m g = true -> find_group m g = Some h -> plan_of m g h = Some p ->
  settled m1 g = true /\ find_group m1 g = Some h /\ exists p1, plan_of m1 g h = Some p1 /\ plan_like m m1 p p1.
Proof.
  intros W W1 Rt Rth Fg K S Hg Pg.
  assert (Rt1 : kind_of m1 [] = Root)
    by (destruct K as (_ & _ & K3 & _); rewrite (proj1 (proj2 (K3 [] (tree_root_in m g (proj1 W) Fg)))); exact Rt).
  destruct (frame_step_reads m m1 g h p W W1 Rt Rt1 Rth Fg (kept_for_reads m m1 g W W1 Rt Fg K) S Hg Pg)
    as (S1 & h1 & Hg1 & _ & p1 & Pl1 & Lk).
  rewrite (frame_find m m1 g W W1 Rt Fg K g Fg (within_refl m g)), Hg in Hg1. injection Hg1 as <-.
  split; [exact S1 | split; [rewrite (frame_find m m1 g W W1 Rt Fg K g Fg (within_refl m g)); exact Hg | exists p1; split; assumption]].
Qed.


(* ------------------------------------------------------------ an edit outside a group *)

Lemma unique_kind (l : list group) (sel : group -> list nat) a x y :
  NoDup (flat_map sel l) -> In x l -> In y l -> sel x = [a] -> sel y = [a] -> x = y.
Proof.
  induction l as [| z l IH]; intros N Hx Hy Sx Sy; [contradiction |]. simpl in N.
  destruct Hx as [<- | Hx], Hy as [<- | Hy]; try reflexivity.
  - rewrite Sx in N. inversion N as [| ? ? Hn _]. exfalso. apply Hn. apply in_flat_map. exists y. rewrite Sy. split; [assumption | left; reflexivity].
  - rewrite Sy in N. inversion N as [| ? ? Hn _]. exfalso. apply Hn. apply in_flat_map. exists x. rewrite Sx. split; [assumption | left; reflexivity].
  - apply IH; try assumption. apply NoDup_app_remove_l in N. assumption.
Qed.

(* A fact made where a group outside [F'] tells it is none a task inside
   [F'] may wait on. *)
Lemma made_here_irrelevant m x c F' :
  wf improve m -> tries m -> found m x -> within m x F' = false -> made_here m x c = true -> relevant m F' c = false.
Proof.
  intros W Tr Fx Out M. pose proof W as (T & Nm & One & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & OT & _).
  destruct Tr as (Th & Tg & Tb).
  assert (Inx : forall y, within m y F' = true -> within m x y = true -> False).
  { intros y Hy Hxy. apply not_true_iff_false in Out. apply Out. apply (within_trans m x y F' T Fx Hxy Hy). }
  unfold made_here in M. unfold relevant, made_inside, has_left, untold.
  destruct (fact_of_code c) as [b n | c'] eqn:Ec.
  - unfold kind_of in M. destruct (find_group m (frame_of m x)) as [ht |] eqn:Eht; [| discriminate].
    pose proof Eht as Eht'. apply find_group_some in Eht' as [Hint Gt].
    destruct (kind ht) as [| q0 | b' | | | ] eqn:Kt; try discriminate. apply Nat.eqb_eq in M. subst b'.
    assert (Wxt : within m x (gid ht) = true) by (rewrite Gt; apply within_iff, frame_of_in).
    rewrite (Tg ht b Hint Kt), orb_false_r, orb_false_r.
    apply not_true_iff_false. intro E. apply existsb_exists in E as [h [Hin Hp]].
    destruct (kind h) as [| q | b'' | | | ] eqn:Kh; try discriminate; apply andb_true_iff in Hp as [Eb Hw]; apply Nat.eqb_eq in Eb.
    + destruct (Tb ht b Hint Kt) as (hb & q' & Hinb & Kb & Eq' & Wtb). rewrite Eb in Eq'. apply key_of_inj in Eq'. subst q'.
      assert (E : hb = h).
      { apply (unique_kind (groups m) (fun h => match kind h with Block q => [q] | _ => [] end) q); try assumption.
        - apply OT.
        - rewrite Kb. reflexivity.
        - rewrite Kh. reflexivity. }
      subst hb. apply (Inx (gid h) Hw). apply (within_trans m x (gid ht) (gid h) T Fx Wxt Wtb).
    + subst b''. assert (E : h = ht).
      { apply (unique_kind (groups m) (fun h => match kind h with Try b => [b] | _ => [] end) b); try assumption.
        - apply OT.
        - rewrite Kh. reflexivity.
        - rewrite Kt. reflexivity. }
      subst h. apply (Inx (gid ht) Hw Wxt).
  - apply existsb_exists in M as [y [Hy Ey]]. apply existsb_eqb_in in Ey.
    unfold made_of in Ey. destruct (find_group m y) as [hy |] eqn:Ehy; [| contradiction].
    apply find_group_some in Ehy as [Hiny Gy].
    rewrite (Th hy c' Hiny Ey). simpl. rewrite !orb_false_r.
    apply not_true_iff_false. intro E. apply existsb_exists in E as [h [Hin Hp]].
    apply andb_true_iff in Hp as [Hw Hc]. apply existsb_eqb_in in Hc.
    pose proof (One c' h hy Hin Hiny Hc Ey) as Eg. rewrite Eg, Gy in Hw.
    apply (Inx y Hw). apply within_iff. apply to_frame_chain. exact Hy.
Qed.

(* Inside a trial's group around: the trial, or the group around itself. *)
Lemma inside_trial_up m hg x :
  wf improve m -> In hg (groups m) -> kind hg = Trial -> found m x -> within m x (up hg) = true -> x <> up hg -> within m x (gid hg) = true.
Proof.
  intros W Hin Kh Fx Wx Nx. pose proof W as (T & N & _ & _ & Th & _).
  destruct (child_on_chain m x (up hg) T Fx Wx Nx) as (c & Hc & Fc & Nc & Uc).
  destruct (Th hg Hin Kh) as (_ & Only & _).
  destruct (find_group m c) as [hc |] eqn:Ec; [| contradiction]. pose proof Ec as Ec'. apply find_group_some in Ec' as [Inc Gc].
  assert (Uh : up hc = up hg) by (rewrite <- Uc, <- Gc; symmetry; apply up_of_member; assumption).
  assert (Ec2 : gid hc = gid hg).
  { apply (Only hc Inc Uh). rewrite Gc. intro E. pose proof (up_not_within m c T Fc Nc) as Nw. rewrite Uc, <- E, within_refl in Nw. discriminate. }
  apply within_iff. rewrite <- Ec2, Gc. exact Hc.
Qed.

(* A task that can step, outside a settled group, is outside its home: a
   trial's home is its frame, where nothing beside the trial steps. *)
Lemma task_off_line m g i t :
  wf improve m -> still_beside_trials improve final whole cells_of shape_of rule declare m -> found m g ->
  nth_error (tasks m) i = Some t -> step_task m i t <> None -> within m (group_of t) g = false ->
  within m (group_of t) (home m g) = false.
Proof.
  intros W Sb Fg Hi St Out. unfold home. destruct (kind_of m g) eqn:Kg; try exact Out.
  apply not_true_iff_false. intro Hf.
  destruct (find_group m g) as [hg |] eqn:Eg; [| contradiction]. pose proof Eg as Eg'. apply find_group_some in Eg' as [Hin Gg].
  assert (Kh : kind hg = Trial) by (unfold kind_of in Kg; rewrite Eg in Kg; exact Kg).
  assert (Ft : found m (group_of t)) by (apply (tasks_in m t W); eapply nth_error_In; eassumption).
  pose proof W as (T & N & _ & _ & Th & _).
  destruct (within m (group_of t) (up hg)) eqn:Wu.
  - destruct (list_eq_dec Nat.eq_dec (group_of t) (up hg)) as [E | Ne].
    + destruct (Th hg Hin Kh) as (Nt & _). apply (Nt t (nth_error_In _ _ Hi) E).
    + rewrite <- Gg, (inside_trial_up m hg (group_of t) W Hin Kh Ft Wu Ne) in Out. discriminate.
  - destruct (Sb hg Hin Kh) as [Bt _]. apply St. apply (Bt i t Hi); [rewrite Gg; exact Hf | exact Wu].
Qed.

Lemma kept_simple m i t ts gn k ng nw ni g :
  let m1 := do_edit m i (Simple ts gn k ng nw ni) in
  wf improve m -> wf improve m1 -> still_beside_trials improve final whole cells_of shape_of rule declare m -> tries m -> tries m1 ->
  kind_of m [] = Root -> nth_error (tasks m) i = Some t -> step_task m i t <> None ->
  simple_from m t ts gn k ng nw ni -> found m g -> within m (group_of t) g = false ->
  kept_for m m1 g.
Proof.
  intros m1 W W1 Sb Tr Tr1 Rt Hi St Sf Fg Out.
  pose proof W as (T & Nm & One & _). pose proof W1 as (T1 & Nm1 & One1 & _).
  assert (Ht : In t (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Ft : found m (group_of t)) by (apply (tasks_in m t W Ht)).
  pose proof (simple_fresh improve m t ts gn k ng nw ni Sf) as Fr.
  pose proof Sf as (Sts & Sng & Snw & Sk & Sok & Stold & Smain & Sni).
  set (F := home m g).
  assert (OutF : within m (group_of t) F = false) by (apply (task_off_line m g i t W Sb Fg Hi St Out)).
  assert (gF : within m g F = true) by (apply within_iff; apply home_in).
  assert (HF : In F (chain m g)) by (apply home_in).
  assert (Fx1 : forall x, found m x -> find_group m1 x = option_map (at_name gn k) (find_group m x))
    by (intros x Fx; subst m1; apply find_group_simple_old; assumption).
  assert (Wx1 : forall x a, found m x -> within m1 x a = within m x a)
    by (intros x a Fx; subst m1; apply within_simple; assumption).
  (* a group inside the frame is not the task's own *)
  assert (NotGn : forall x, found m x -> within m x F = true -> k = gNone \/ x <> gn).
  { intros x Fx Hx. destruct Sk as [Ek | Eg]; [left; exact Ek | right]. subst gn. intro E. subst x. congruence. }
  assert (AtSame : forall x h, found m x -> within m x F = true -> find_group m x = Some h -> at_name gn k h = h).
  { intros x h Fx Hx Eh. apply find_group_some in Eh as [_ Gh]. destruct (NotGn x Fx Hx) as [Ek | Ne].
    - subst k. apply at_name_none.
    - unfold at_name. rewrite Gh. destruct (same_path x gn) eqn:E; [apply same_path_true in E; contradiction | reflexivity]. }
  (* the new group, if any, is not inside [g] *)
  assert (NewOut : forall h, ng = [h] -> within m1 (gid h) g = false).
  { intros h E. subst ng. destruct Sng as [E' | [h' [E' [Hu Fh]]]]; [discriminate |]. injection E' as <-.
    subst m1. rewrite within_new; try assumption; [| rewrite Hu; assumption].
    rewrite Hu, Out. destruct (same_path g (gid h)) eqn:E; [| reflexivity]. apply same_path_true in E. subst g.
    exfalso. apply Fg. exact Fh. }
  assert (TsOut : forall w, In w ts -> within m1 (group_of w) g = false).
  { intros w Hw. destruct (Sts w Hw) as [E | (h & E & Ew)]; [rewrite E, Wx1 by assumption; exact Out | rewrite Ew; apply NewOut; exact E]. }
  assert (G1 : forall w, In w (without i (tasks m)) -> within m1 (group_of w) g = within m (group_of w) g).
  { intros w Hw. apply Wx1. apply (tasks_in m w W). eapply in_without_in. eassumption. }
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]]]]].
  - intros x Fx Hx. rewrite (Fx1 x Fx). destruct (find_group m x) as [h |] eqn:Eh; [| reflexivity]. simpl.
    rewrite (AtSame x h Fx (within_trans m x g F T Fx Hx gF) Eh). reflexivity.
  - intros x Fx1' Hx. subst m1. destruct (find_group m x) as [hx |] eqn:Ex.
    + assert (Fx : found m x) by (unfold found; congruence). split; [exact Fx |]. rewrite <- (Wx1 x g Fx). exact Hx.
    + exfalso. unfold found in Fx1'. rewrite find_group_simple in Fx1'. rewrite Ex in Fx1'.
      destruct (List.find (fun h => same_path (gid h) x) ng) as [h |] eqn:Eng; [| apply Fx1'; reflexivity].
      apply find_some in Eng as [Hng Eg]. apply same_path_true in Eg. subst x.
      destruct Sng as [-> | [h' [-> _]]]; [contradiction | destruct Hng as [<- | []]].
      rewrite (NewOut h' eq_refl) in Hx. discriminate.
  - intros x Hx. assert (Fx : found m x) by (apply (chain_found m g x T Fg Hx)).
    unfold up_of, kind_of, found. rewrite (Fx1 x Fx). unfold found in Fx. destruct (find_group m x) as [h |] eqn:Eh; [| contradiction]. simpl.
    unfold at_name. destruct (same_path (gid h) gn); [| split; [reflexivity | split; [reflexivity | discriminate]]].
    destruct k; simpl; (split; [reflexivity | split; [reflexivity | discriminate]]).
  - subst m1. simpl. rewrite filter_app. rewrite (filter_none_in _ ts) by (intros w Hw; apply TsOut; exact Hw). simpl.
    rewrite (filter_ext_in _ (fun w => within m (group_of w) g)) by (intros w Hw; apply G1; exact Hw).
    pose proof (without_perm (tasks m) i t Hi) as P. apply (Permutation_filter (fun w => within m (group_of w) g)) in P.
    simpl in P. rewrite Out in P. apply Permutation_sym. exact P.
  - subst m1. simpl. rewrite filter_app.
    rewrite (filter_none_in _ ni) by (intros e He; destruct (Sni e He) as [E _]; rewrite E, Wx1 by assumption; exact Out). simpl.
    match goal with |- Permutation (filter ?p (items m)) _ => rewrite (filter_ext_in p (fun e => within m (fst (fst e)) g)) end;
      [apply Permutation_refl |].
    intros e He. apply Wx1. apply W. exact He.
  - intros x f Hx Rf. change (home m g) with F in Rf. assert (Fx : found m x) by (apply (chain_found m g x T Fg Hx)).
    subst m1. rewrite layer_of_simple by assumption. unfold layer_of. destruct (find_group m x) as [h |] eqn:Eh; [| reflexivity].
    apply find_layer_at_name. intros v Ek. apply find_group_some in Eh as [_ Gh]. rewrite Gh.
    destruct Sk as [Ek' | Eg]; [rewrite Ek in Ek'; discriminate | subst gn].
    destruct (same_path x (group_of t)) eqn:E; [| reflexivity]. apply same_path_true in E. subst x. exfalso.
    pose proof (Stold f v Ek) as Mh. assert (Wtf : within m (group_of t) F = false) by exact OutF.
    rewrite (made_here_irrelevant m (group_of t) f F W Tr Ft OutF Mh) in Rf. discriminate.
  - intros x f c Hx Ec Mi. change (home m g) with F in Mi. assert (Fx : found m x) by (apply (chain_found m g x T Fg Hx)).
    unfold m1. rewrite made_of_simple by assumption. unfold made_of. destruct (find_group m x) as [h |] eqn:Eh; [| reflexivity].
    unfold at_name. destruct (same_path (gid h) gn) eqn:Eg; [| reflexivity].
    destruct k as [| n | c' v | r p]; simpl; try reflexivity.
    split; [intros [En | Hc]; [| exact Hc] | intro Hc; right; exact Hc]. subst n. exfalso.
    unfold made_inside in Mi. rewrite Ec in Mi. apply existsb_exists in Mi as [h2 [Hin2 Hp2]]. apply andb_true_iff in Hp2 as [Wh2 C2].
    apply existsb_eqb_in in C2.
    destruct Sk as [Ek | Egn]; [discriminate | subst gn].
    apply find_group_some in Eh as [Hinh Gh]. apply same_path_true in Eg.
    assert (Fh2 : found m (gid h2)) by (apply group_found; [exact Nm | exact Hin2]).
    assert (E2 : find_group m1 (gid h2) = Some h2).
    { rewrite (Fx1 _ Fh2), (find_group_in m h2 Nm Hin2). simpl. f_equal. apply (AtSame (gid h2) h2 Fh2 Wh2). apply find_group_in; assumption. }
    assert (E1 : find_group m1 (group_of t) = Some (with_made c h)).
    { rewrite (Fx1 _ Ft). rewrite <- Eg. rewrite (find_group_in m h Nm Hinh). simpl. unfold at_name. rewrite same_path_refl. reflexivity. }
    apply find_group_some in E2 as [In2 _]. apply find_group_some in E1 as [In1 Id1].
    pose proof (One1 c _ _ In1 In2 (or_introl eq_refl) C2) as Eq. simpl in Id1, Eq. rewrite <- Eq, Id1 in Wh2. congruence.
  - intros b E. subst m1. exact E.
  - intros f b n E M. subst m1. reflexivity.
  - change (awaiting m1) with (nw ++ awaiting m). rewrite filter_app.
    rewrite (filter_none_in _ nw) by (intros e He; destruct (Snw e He) as [_ (h & Eh & Ee)]; unfold strictly; rewrite Ee, (NewOut h Eh); reflexivity).
    simpl. match goal with |- Permutation (filter ?p (awaiting m)) _ => rewrite (filter_ext_in p (fun e => strictly m (fst (fst e)) g)) end;
      [apply Permutation_refl |].
    intros e He. unfold strictly. rewrite Wx1; [reflexivity |]. apply W. exact He.
  - change (aside m1) with (aside m).
    match goal with |- Permutation (filter ?p (aside m)) _ => rewrite (filter_ext_in p (fun e => strictly m (trial_of e) g)) end;
      [apply Permutation_refl |].
    intros e He. unfold strictly. rewrite Wx1; [reflexivity |]. destruct W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [Al _] & _).
    destruct (Al e He) as (h & Eh & _). unfold found. rewrite Eh. discriminate.
  - intros r f Hr Rf. apply (made_inside_kept m m1 g F r f W W1 Tr Tr1 (fun b E => E) Fg HF Hr); [| | | exact Rf].
    + intros h Hin Hw. subst m1. simpl. apply in_or_app. right. unfold edit_groups. apply in_map_iff. exists h. split; [| exact Hin].
      pose proof (AtSame (gid h) h (group_found m h Nm Hin) Hw (find_group_in m h Nm Hin)) as A. unfold at_name in A.
      destruct (same_path (gid h) gn); [exact A | reflexivity].
    + intros h Hin Hw. subst m1. simpl in Hin. apply in_app_or in Hin as [Hin | Hin].
      * exfalso. destruct Sng as [-> | (h' & -> & Hu & Fh)]; [contradiction | destruct Hin as [<- | []]].
        assert (FF : found m F) by (apply (chain_found m g F T Fg HF)).
        rewrite within_new in Hw; try assumption; [| rewrite Hu; exact Ft].
        apply orb_true_iff in Hw as [E | E].
        -- apply same_path_true in E. rewrite <- E in Fh. contradiction.
        -- rewrite Hu, OutF in E. discriminate.
      * unfold edit_groups in Hin. apply in_map_iff in Hin as [h0 [<- Hin0]].
        assert (Fh0 : found m (gid h0)) by (apply group_found; assumption).
        assert (G0 : gid (if same_path (gid h0) gn then gapply k h0 else h0) = gid h0) by (destruct (same_path (gid h0) gn); [apply gapply_gid | reflexivity]).
        rewrite G0, (Wx1 (gid h0) F Fh0) in Hw.
        pose proof (AtSame (gid h0) h0 Fh0 Hw (find_group_in m h0 Nm Hin0)) as A. unfold at_name in A.
        destruct (same_path (gid h0) gn); [rewrite A |]; split; assumption.
    + intros x a Fx Hx. apply Wx1. exact Fx.
Qed.

Lemma back_nonempty_tasks m c x : In x (back_tasks (back_of m c)) -> back_of m c <> Saved [] [] [] [] [].
Proof. destruct (back_of m c); simpl; intros H E; injection E as -> -> -> -> ->; contradiction. Qed.
Lemma back_nonempty_groups m c x : In x (back_groups (back_of m c)) -> back_of m c <> Saved [] [] [] [] [].
Proof. destruct (back_of m c); simpl; intros H E; injection E as -> -> -> -> ->; contradiction. Qed.
Lemma back_nonempty_waiters m c x : In x (back_waiters (back_of m c)) -> back_of m c <> Saved [] [] [] [] [].
Proof. destruct (back_of m c); simpl; intros H E; injection E as -> -> -> -> ->; contradiction. Qed.
Lemma back_nonempty_asides m c x : In x (back_asides (back_of m c)) -> back_of m c <> Saved [] [] [] [] [].
Proof. destruct (back_of m c); simpl; intros H E; injection E as -> -> -> -> ->; contradiction. Qed.
Lemma back_nonempty_items m c x : In x (back_items (back_of m c)) -> back_of m c <> Saved [] [] [] [] [].
Proof. destruct (back_of m c); simpl; intros H E; injection E as -> -> -> -> ->; contradiction. Qed.

(* A group ended apart from [g], and off the line from [g] to its frame. *)
Lemma kept_ended m c w r g :
  let m1 := ended m c w r in
  wf improve m -> wf improve m1 -> gives_back_inside m -> tries m -> tries m1 -> kind_of m [] = Root ->
  found m g -> found m c -> c <> [] -> within m c (home m g) = false -> within m g c = false ->
  kept_for m m1 g.
Proof.
  intros m1 W W1 I Tr Tr1 Rt Fg Fc Nc OcF Ogc. pose proof Tr as Tr0.
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _ & _ & OT & _).
  pose proof W1 as (T1 & Nm1 & _ & _ & _ & _ & _ & _ & _ & G1 & _).
  destruct Tr as (_ & _ & Tb).
  set (F := home m g) in *.
  assert (HF : In F (chain m g)) by (apply home_in).
  assert (FF : found m F) by (apply (chain_found m g); [exact T | exact Fg | exact HF]).
  assert (GF : within m g F = true) by (apply within_iff, home_in).
  assert (Ocg : within m c g = false).
  { destruct (within m c g) eqn:E; [| reflexivity]. rewrite (within_trans m c g F T Fc E GF) in OcF. discriminate. }
  assert (InF : forall x, found m x -> within m x F = true -> within m x c = false).
  { intros x Fx Hx. destruct (within m x c) eqn:E; [| reflexivity]. exfalso.
    destruct (comparable_within m x c F T Fx E Hx) as [H | H]; [congruence |].
    rewrite (within_trans m g F c T Fg GF H) in Ogc. discriminate. }
  assert (InG : forall x, found m x -> within m x g = true -> within m x c = false)
    by (intros x Fx Hx; apply InF; [exact Fx | apply (within_trans m x g F T Fx Hx GF)]).
  assert (InG' : forall x, found m x -> within m x c = true -> within m x g = false)
    by (intros x Fx Hx; destruct (within m x g) eqn:E; [rewrite (InG x Fx E) in Hx; discriminate | reflexivity]).
  assert (OnF : forall x, In x (chain m g) -> found m x /\ within m x c = false).
  { intros x Hx. assert (Fx : found m x) by (apply (chain_found m g x T Fg Hx)). split; [exact Fx |].
    destruct (within m x c) eqn:E; [| reflexivity]. exfalso. apply within_iff in Hx.
    rewrite (within_trans m g x c T Fg Hx E) in Ogc. discriminate. }
  assert (Ch : forall x, found m x -> within m x c = false -> chain m1 x = chain m x)
    by (intros x Fx Ox; subst m1; apply chain_drop; [exact A | apply W1 | exact T | exact T1 | exact Fx | exact Ox]).
  assert (Wi : forall x a, found m x -> within m x c = false -> within m1 x a = within m x a)
    by (intros x a Fx Ox; unfold within; rewrite (Ch x Fx Ox); reflexivity).
  assert (Fx1 : forall x, found m x -> within m x c = false -> find_group m1 x = find_group m x)
    by (intros x Fx Ox; subst m1; apply find_group_drop; [exact A | apply W1 | exact Fx | exact Ox]).
  assert (Fu : found m (up_of m c)) by (apply found_up; assumption).
  assert (Ouc : within m (up_of m c) c = false) by (apply up_not_within; assumption).
  assert (Oug : within m (up_of m c) g = false).
  { destruct (within m (up_of m c) g) eqn:E; [| reflexivity]. rewrite (within_step m c g T Fc Nc), E, orb_true_r in Ocg. discriminate. }
  assert (BackOut : forall x, back_of m c <> Saved [] [] [] [] [] -> found m1 x -> within m1 x (up_of m c) = true -> within m1 x g = false)
    by (intros x B Fx Wx; apply (back_not_within improve m c w r g x W W1 Fc Nc (back_trial m c Al B) Fg Ocg Ogc Fx Wx)).
  pose proof (back_inside m c w r A I) as (Bg & Bt & Bw & Bi & Bx). cbv zeta in Bg, Bt, Bw, Bi, Bx. fold m1 in Bg, Bt, Bw, Bi, Bx.
  destruct (drop_fields m c w r A) as (Dt & Dg & Dw & Di & Dx & Dv). fold m1 in Dt, Dg, Dw, Di, Dx, Dv.
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]]]]].
  - intros x Fx Hx. apply Fx1; [exact Fx | apply InG; assumption].
  - intros x Fx Hx. unfold found in Fx. subst m1. rewrite (find_group_drop_all m c w r x A Nm) in Fx.
    destruct (List.find (fun h => same_path (gid h) x) (back_groups (back_of m c))) as [h |] eqn:Eb.
    + exfalso. apply find_some in Eb as [Hb Eh]. apply same_path_true in Eh. subst x.
      destruct (Bg h Hb) as [Wh _].
      assert (Fh1 : found (ended m c w r) (gid h)) by (apply group_found; [exact Nm1 | rewrite Dg; apply in_or_app; left; exact Hb]).
      rewrite (BackOut (gid h) (back_nonempty_groups m c h Hb) Fh1 Wh) in Hx. discriminate.
    + destruct (find_group m x) as [hx |] eqn:Ex; [| contradiction]. destruct (notin m c x) eqn:En; [| contradiction].
      assert (Fx0 : found m x) by (unfold found; congruence). unfold notin in En. apply negb_true_iff in En.
      split; [exact Fx0 |]. rewrite <- (Wi x g Fx0 En). exact Hx.
  - intros x Hx. destruct (OnF x Hx) as [Fx Ox]. unfold up_of, kind_of, found. rewrite (Fx1 x Fx Ox). unfold found in Fx.
    destruct (find_group m x); [split; [reflexivity | split; [reflexivity | discriminate]] | contradiction].
  - rewrite Dt. rewrite !filter_app.
    rewrite (filter_none_in _ (woken (awaiting m) c r None)).
    2: { intros x Hx. rewrite (woken_group m c r None x Wp Hx Fc). rewrite (Wi _ g Fu Ouc). exact Oug. }
    rewrite (filter_none_in _ (back_tasks (back_of m c))).
    2: { intros x Hx. apply (BackOut _ (back_nonempty_tasks m c x Hx)); [| apply Bt; exact Hx].
         apply (tasks_in m1 x W1). rewrite Dt. apply in_or_app. right. apply in_or_app. left. exact Hx. }
    simpl. rewrite filter_filter_and.
    match goal with |- Permutation (filter ?p (tasks m)) _ => rewrite (filter_ext_in p (fun x => within m (group_of x) g)) end;
      [apply Permutation_refl |].
    intros x Hx. assert (Fx : found m (group_of x)) by (apply (tasks_in m x W Hx)).
    unfold notin. destruct (within m (group_of x) c) eqn:E; simpl.
    + destruct (within m (group_of x) g) eqn:E2; [rewrite (InG _ Fx E2) in E; discriminate | reflexivity].
    + apply Wi; assumption.
  - rewrite Di. rewrite !filter_app.
    rewrite (filter_none_in _ (back_items (back_of m c))).
    2: { intros e He. apply (BackOut _ (back_nonempty_items m c e He)); [| apply Bi; exact He].
         apply G1. rewrite Di. apply in_or_app. left. exact He. }
    simpl. rewrite filter_filter_and.
    match goal with |- Permutation (filter ?p (items m)) _ => rewrite (filter_ext_in p (fun e => within m (fst (fst e)) g)) end;
      [apply Permutation_refl |].
    intros e He. assert (Fx : found m (fst (fst e))) by (apply G; exact He).
    unfold notin. destruct (within m (fst (fst e)) c) eqn:E; simpl.
    + destruct (within m (fst (fst e)) g) eqn:E2; [rewrite (InG _ Fx E2) in E; discriminate | reflexivity].
    + apply Wi; assumption.
  - intros x f Hx _. destruct (OnF x Hx) as [Fx Ox]. unfold layer_of. rewrite (Fx1 x Fx Ox). reflexivity.
  - intros x f c' Hx _ _. destruct (OnF x Hx) as [Fx Ox]. unfold made_of. rewrite (Fx1 x Fx Ox). reflexivity.
  - intros b E. unfold gone in *. rewrite Dv. unfold dropped_verdicts. destruct (kind_of m c); try exact E. simpl. rewrite E. apply orb_true_r.
  - intros f b n Ef Mi. change (home m g) with F in Mi. unfold gone. rewrite Dv. unfold dropped_verdicts. destruct (kind_of m c) eqn:Kc; try reflexivity. simpl.
    destruct (Nat.eqb (key_of q []) b) eqn:Eb; [| reflexivity]. apply Nat.eqb_eq in Eb. exfalso.
    unfold kind_of in Kc. destruct (find_group m c) as [hc |] eqn:Ehc; [| discriminate].
    apply find_group_some in Ehc as [Hinc Gc].
    unfold made_inside in Mi. rewrite Ef in Mi. apply existsb_exists in Mi as [h [Hin Hp]].
    destruct (kind h) as [| q' | b' | | | ] eqn:Kh; try discriminate; apply andb_true_iff in Hp as [Eb' Hw]; apply Nat.eqb_eq in Eb'.
    + rewrite <- Eb in Eb'. apply key_of_inj in Eb'. subst q'.
      assert (E : h = hc).
      { apply (unique_kind (groups m) (fun h => match kind h with Block q => [q] | _ => [] end) q); try assumption.
        - apply OT.
        - rewrite Kh. reflexivity.
        - rewrite Kc. reflexivity. }
      subst h. rewrite Gc in Hw. congruence.
    + subst b'. destruct (Tb h b Hin Kh) as (hb & q'' & Hinb & Kb & Eq'' & Whb). rewrite <- Eb in Eq''. apply key_of_inj in Eq''. subst q''.
      assert (E : hb = hc).
      { apply (unique_kind (groups m) (fun h => match kind h with Block q => [q] | _ => [] end) q); try assumption.
        - apply OT.
        - rewrite Kb. reflexivity.
        - rewrite Kc. reflexivity. }
      subst hb. rewrite Gc in Whb.
      assert (Fh : found m (gid h)) by (apply group_found; assumption).
      destruct (comparable_within m (gid h) c F T Fh Whb Hw) as [H | H]; [congruence |].
      rewrite (within_trans m g F c T Fg GF H) in Ogc. discriminate.
  - rewrite Dw. unfold unwaited. rewrite filter_app, filter_app.
    rewrite (filter_none_in _ (filter _ (back_waiters (back_of m c)))).
    2: { intros e He. apply filter_In in He as [He _]. destruct (Bw e He) as [[Wx _] _]. unfold strictly.
         assert (Fx : found m1 (fst (fst e))).
         { pose proof W1 as (_ & _ & _ & _ & _ & _ & _ & Wl1 & _). apply Wl1. rewrite Dw. unfold unwaited. apply filter_In.
           split; [apply in_or_app; left; exact He | rewrite (back_fresh m c A e He); reflexivity]. }
         rewrite (BackOut _ (back_nonempty_waiters m c e He) Fx Wx). reflexivity. }
    simpl. rewrite !filter_filter_and.
    match goal with |- Permutation (filter ?p (awaiting m)) _ => rewrite (filter_ext_in p (fun e => strictly m (fst (fst e)) g)) end;
      [apply Permutation_refl |].
    intros e He. assert (Fe : found m (fst (fst e))) by (apply Wl; exact He).
    assert (Ue : found m (fst (fst e)) -> group_of (snd e) = up_of m (fst (fst e))) by (intro; apply (waiter_up m e (fst (fst e)) Wp He eq_refl); assumption).
    unfold notin. destruct (within m (fst (fst e)) c) eqn:Ec.
    + assert (Pf : strictly m (fst (fst e)) g = false) by (unfold strictly; rewrite (InG' _ Fe Ec); reflexivity).
      rewrite Pf. destruct (same_path (fst (fst e)) c) eqn:Es; simpl; [reflexivity |].
      assert (Ut : within m (group_of (snd e)) c = true).
      { rewrite (Ue Fe). apply within_up_of; [exact T | exact Fe | exact Ec |]. intro E. rewrite E, same_path_refl in Es. discriminate. }
      rewrite Ut. reflexivity.
    + assert (Es : same_path (fst (fst e)) c = false) by (destruct (same_path (fst (fst e)) c) eqn:E; [apply same_path_true in E; rewrite E, within_refl in Ec; discriminate | reflexivity]).
      rewrite Es. simpl.
      assert (Ut : within m (group_of (snd e)) c = false).
      { rewrite (Ue Fe). destruct (within m (up_of m (fst (fst e))) c) eqn:E; [| reflexivity].
        destruct (list_eq_dec Nat.eq_dec (fst (fst e)) []) as [E0 | N0].
        - exfalso. rewrite E0 in Ec. apply not_true_iff_false in Ec. apply Ec. apply within_iff. rewrite (chain_root m T).
          rewrite E0 in E. pose proof T as (_ & Ru & _). rewrite Ru in E. apply within_iff in E. rewrite (chain_root m T) in E. exact E.
        - rewrite (within_step m (fst (fst e)) c T Fe N0), E, orb_true_r in Ec. discriminate. }
      rewrite Ut. simpl. unfold strictly. rewrite (Wi _ g Fe Ec). reflexivity.
  - rewrite Dx. rewrite filter_app.
    rewrite (filter_none_in _ (back_asides (back_of m c))).
    2: { intros e He. destruct (Bx e He) as [Wx _]. unfold strictly.
         assert (Fx : found m1 (trial_of e)).
         { pose proof W1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [Al1 _] & _). destruct (Al1 e) as (h & Eh & _).
           - rewrite Dx. apply in_or_app. left. exact He.
           - unfold found. rewrite Eh. discriminate. }
         rewrite (BackOut _ (back_nonempty_asides m c e He) Fx Wx). reflexivity. }
    simpl. rewrite filter_filter_and.
    match goal with |- Permutation (filter ?p (aside m)) _ => rewrite (filter_ext_in p (fun e => strictly m (trial_of e) g)) end;
      [apply Permutation_refl |].
    intros e He. assert (Fe : found m (trial_of e)) by (destruct (proj1 Al e He) as (h & Eh & _); unfold found; rewrite Eh; discriminate).
    unfold notin. destruct (within m (trial_of e) c) eqn:Ec.
    + simpl. unfold strictly. rewrite (InG' _ Fe Ec). reflexivity.
    + simpl. unfold strictly. rewrite (Wi _ g Fe Ec). reflexivity.
  - intros r0 f Hr Rf. apply (made_inside_kept m m1 g F r0 f W W1 Tr0 Tr1); [| exact Fg | exact HF | exact Hr | | | | exact Rf].
    + intros b E. unfold gone in *. rewrite Dv. unfold dropped_verdicts. destruct (kind_of m c); try exact E. simpl. rewrite E. apply orb_true_r.
    + intros h Hin Hw. change (home m g) with F in Hw. rewrite Dg. apply in_or_app. right. apply filter_In. split; [exact Hin |].
      unfold notin. rewrite (InF (gid h) (group_found m h Nm Hin) Hw). reflexivity.
    + intros h Hin Hw. change (home m g) with F in Hw. rewrite Dg in Hin. apply in_app_or in Hin as [Hin | Hin].
      * exfalso. destruct (Bg h Hin) as [Wh _].
        assert (Fh1 : found m1 (gid h)) by (apply group_found; [exact Nm1 | rewrite Dg; apply in_or_app; left; exact Hin]).
        pose proof (back_not_within improve m c w r F (gid h) W W1 Fc Nc (back_trial m c Al (back_nonempty_groups m c h Hin)) FF OcF
                   ltac:(destruct (within m F c) eqn:E; [rewrite (within_trans m g F c T Fg GF E) in Ogc; discriminate | reflexivity]) Fh1 Wh) as Bn.
        change (within m1 (gid h) F = false) in Bn. congruence.
      * apply filter_In in Hin as [Hin Hn]. unfold notin in Hn. apply negb_true_iff in Hn.
        split; [exact Hin |]. rewrite <- (Wi (gid h) F (group_found m h Nm Hin) Hn). exact Hw.
    + intros x a0 Fx Hx. apply Wi; [exact Fx | apply InF; assumption].
Qed.

(* ------------------------------------------------------------ a layer joined *)

Lemma chain_ups m m1 x :
  length (groups m1) = length (groups m) -> (forall y, up_of m1 y = up_of m y) -> chain m1 x = chain m x.
Proof. intros L U. unfold chain. rewrite L. apply climb_agree. intros y _. apply U. Qed.

Lemma upto_round_kinds m m1 l : (forall y, kind_of m1 y = kind_of m y) -> upto_round m1 l = upto_round m l.
Proof. intro K. induction l as [| y l IH]; simpl; [reflexivity |]. rewrite K, IH. reflexivity. Qed.

(* What a fact holds after a value is joined into what was held. *)
Definition merged f (o w : option nat) : option nat :=
  match w with None => o | Some v => match o with None => Some v | Some o => improve f o v end end.

Definition with_layer (h : group) l := Group (gid h) (up h) (kind h) l (made h) (main h) (ends h) (frozen h).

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
Lemma upto_round_hd m x : exists rest, upto_round m (chain m x) = x :: rest.
Proof. destruct (chain_hd m x) as [r E]. rewrite E. simpl. destruct (kind_of m x); eexists; reflexivity. Qed.

(* A layer of a group that is no round joined into the group around,
   where the machine's chains join: no join refuses. A round's layer may
   refuse: what it holds was judged against the round only. *)
Lemma keep_joins_well m g hg hu f v :
  keepable m -> no_round (kind hg) -> find_group m g = Some hg -> g <> [] -> find_group m (up hg) = Some hu ->
  find (layer hg) f = Some v -> joins_well m (up hg) hu f v.
Proof.
  intros W P Hg Ng Hu Hv. pose proof W as (T & _ & _ & _ & C).
  destruct laws as (_ & _ & La).
  assert (Fg : find_group m g <> None) by congruence.
  assert (Eu : up_of m g = up hg) by (unfold up_of; rewrite Hg; reflexivity).
  specialize (C g f). rewrite (chain_cons m g T Fg Ng), Eu in C. simpl in C.
  assert (Kg : kind_of m g = kind hg) by (unfold kind_of; rewrite Hg; reflexivity).
  replace (match kind_of m g with Round _ _ _ _ => [g] | _ => g :: upto_round m (chain m (up hg)) end)
    with (g :: upto_round m (chain m (up hg))) in C by (rewrite Kg; destruct (kind hg); try reflexivity; contradiction).
  unfold on_groups in C. cbn [flat_map] in C. fold (on_groups m (upto_round m (chain m (up hg))) f) in C.
  assert (Lg : layer_of m g = layer hg) by (unfold layer_of; rewrite Hg; reflexivity).
  rewrite Lg, Hv in C. simpl in C.
  destruct (join_all improve f (on_groups m (upto_round m (chain m (up hg))) f)) as [o |] eqn:Ej; [| contradiction].
  split.
  - rewrite (held_in_join improve m _ f o Ej).
    destruct o as [w |]; [| exact I]. destruct (improve f w v); [discriminate | contradiction].
  - destruct (find (layer hu) f) as [o' |] eqn:Eo; [| exact I].
    destruct (upto_round_hd m (up hg)) as [rest Er]. rewrite Er in Ej. unfold on_groups in Ej. cbn [flat_map] in Ej.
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
  destruct (view_layer_spec improve final whole cells_of shape_of rule declare l) as [N M]. unfold keys in N.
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


(* ------------------------------------------------------------ a group kept *)

Lemma find_map_gid_w g u (l : list waiter) :
  List.find (fun e => same_path (fst (fst e)) g) (map (fun e => let '(a, k, t) := e in (a, k, moved t (if same_path (group_of t) g then u else group_of t))) l) =
  option_map (fun e => let '(a, k, t) := e in (a, k, moved t (if same_path (group_of t) g then u else group_of t)))
             (List.find (fun e => same_path (fst (fst e)) g) l).
Proof. induction l as [| [[a k] t] l IH]; simpl; [reflexivity |]. destruct (same_path a g); [reflexivity | assumption]. Qed.

Lemma find_group_filter_gid gs (P : list nat -> bool) x :
  List.find (fun h => same_path (gid h) x) (filter (fun h => negb (P (gid h))) gs) =
  if P x then None else List.find (fun h => same_path (gid h) x) gs.
Proof.
  induction gs as [| y gs IH]; simpl; [destruct (P x); reflexivity |].
  destruct (P (gid y)) eqn:Ey; simpl.
  - rewrite IH. destruct (same_path (gid y) x) eqn:E; [| reflexivity]. apply same_path_true in E. subst. rewrite Ey. reflexivity.
  - destruct (same_path (gid y) x) eqn:E; [| assumption]. apply same_path_true in E. subst. rewrite Ey. reflexivity.
Qed.


Lemma same_groups_reads m m' :
  groups m' = groups m ->
  (forall y, find_group m' y = find_group m y) /\ (forall y, chain m' y = chain m y).
Proof.
  intro G. assert (F : forall y, find_group m' y = find_group m y) by (intro y; unfold find_group; rewrite G; reflexivity).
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

Definition keep_at (hg : group) := match kind hg with Frame | Try _ => Some (ends hg) | _ => None end.
Definition into (g u y : list nat) := if same_path y g then u else y.
Definition rehome_task g u (t : task) := moved t (into g u (group_of t)).
Definition rehome_waiter g u (e : waiter) := let '(a, k, t) := e in (a, k, rehome_task g u t).
Definition rehome_item g u (e : item) := let '(h, s, t) := e in (into g u h, s, rehome_task g u t).
Definition reup g u (h : group) := Group (gid h) (into g u (up h)) (kind h) (layer h) (made h) (main h) (ends h) (frozen h).

Lemma find_rehome_waiters g n c (l : list waiter) :
  List.find (fun e => same_path (fst (fst e)) c) (map (rehome_waiter g n) l) =
  option_map (rehome_waiter g n) (List.find (fun e => same_path (fst (fst e)) c) l).
Proof. induction l as [| [[a k] t] l IH]; simpl; [reflexivity |]. destruct (same_path a c); [reflexivity | exact IH]. Qed.

Lemma rehome_task_same g u t : group_of t <> g -> rehome_task g u t = t.
Proof. intro N. unfold rehome_task, into. destruct (same_path (group_of t) g) eqn:E; [apply same_path_true in E; contradiction |]. unfold moved. apply task_eta. Qed.

Lemma reup_same g u h : up h <> g -> reup g u h = h.
Proof. intro N. unfold reup, into. destruct (same_path (up h) g) eqn:E; [apply same_path_true in E; contradiction |]. apply group_eta. Qed.

Lemma same_path_ne a b : a <> b -> same_path a b = false.
Proof. intro N. destruct (same_path a b) eqn:E; [apply same_path_true in E; contradiction | reflexivity]. Qed.

(* What a group [g] kept leaves, [K] from [m]: the tasks [ts] that stay
   (all of them for a group's keep, all but the body for a round's) moved
   out of [g], with the task that waited for [g] given its answer; the
   waiters, items and asides of [g] gone or moved out; and [g]'s layer
   joined into the group around, its cells made there. *)
Definition kept_as (m K : machine) g (hg hu : group) v (a : option (list nat)) (ts : list task) :=
  tasks K = woken (awaiting m) g (Ok v) a ++ map (rehome_task g (up hg)) ts /\
  awaiting K = unwaited (map (rehome_waiter g (up hg)) (awaiting m)) g /\
  items K = map (rehome_item g (up hg)) (items m) /\
  aside K = filter (fun e => negb (same_path (trial_of e) g)) (aside m) /\
  verdicts K = verdicts m /\
  exists L, (forall f, find L f = merged f (find (layer hu) f) (find (layer hg) f)) /\
  (forall x, find_group K x =
     if same_path x g then None
     else if same_path x (up hg) then Some (Group (gid hu) (up hu) (kind hu) L (made hg ++ made hu) (main hu) (ends hu) (frozen hu))
     else option_map (reup g (up hg)) (find_group m x)).

(* A group kept: its layer joined into the group around, its cells
   there, what was in it moved there, its trial's aside forgotten, and its
   waiter going on. *)
Lemma keep_fields_joined m g v hg hu :
  keepable m -> (forall f w, find (layer hg) f = Some w -> joins_well m (up hg) hu f w) ->
  find_group m g = Some hg -> g <> [] -> find_group m (up hg) = Some hu ->
  kept_as m (keep m g v) g hg hu v (keep_at hg) (tasks m).
Proof.
  unfold kept_as.
  intros W U Hg Ng Hu.
  pose proof W as (T & Nm & Wp & Wl & _).
  assert (Eu : up_of m g = up hg) by (unfold up_of; rewrite Hg; reflexivity).
  assert (Lg : layer_of m g = layer hg) by (unfold layer_of; rewrite Hg; reflexivity).
  pose proof Hu as Hu'. apply find_group_some in Hu' as [Huin Hgu].
  pose proof Hg as Hg'. apply find_group_some in Hg' as [Hgin Hgg].
  assert (Fg : found m g) by (unfold found; congruence).
  assert (Nug : up hg <> g).
  { intro E. pose proof (up_not_within m g T Fg Ng) as Nw. rewrite Eu, E, within_refl in Nw. discriminate. }
  assert (Nuu : up hu <> g).
  { intro E. destruct (list_eq_dec Nat.eq_dec (up hg) []) as [E0 | N0].
    - pose proof T as (_ & Ru & _). unfold up_of in Ru. rewrite <- E0, Hu in Ru. congruence.
    - assert (Fu : found m (up hg)) by (unfold found; congruence).
      pose proof (up_not_within m (up hg) T Fu N0) as Nw. unfold up_of in Nw. rewrite Hu, E in Nw.
      rewrite (within_step m g (up hg) T Fg Ng), Eu, within_refl, orb_true_r in Nw. discriminate. }
  destruct (view_layer_spec improve final whole cells_of shape_of rule declare (layer hg)) as [Nv Mv]. unfold keys in Nv.
  assert (Nx : NoDup (map fst (rev (view_layer (layer hg))))) by (rewrite map_rev; apply NoDup_rev; assumption).
  destruct (joins_spec m (up hg) hu (rev (view_layer (layer hg))) Hu Nx) as (m1 & L & J & At & Aw & Ai & Ax & Av & Al & Fg1 & Fl).
  { intros f w Hin. rewrite <- in_rev in Hin. apply Mv in Hin.
    apply U, Hin. }
  assert (Mg : made_of m g = made hg) by (unfold made_of; rewrite Hg; reflexivity).
  assert (F1u : find_group m1 (up hg) = Some (with_layer hu L)) by (rewrite Fg1, same_path_refl; reflexivity).
  set (hn := Group (gid hu) (up hu) (kind hu) L (made hg ++ made hu) (main hu) (ends hu) (frozen hu)).
  set (m2 := set_group m1 hn).
  assert (In1 : In (with_layer hu L) (groups m1)) by (apply find_group_some in F1u; apply F1u).
  assert (F2 : forall x, find_group m2 x = if same_path x (up hg) then Some hn else find_group m x).
  { intro x. subst m2. rewrite (find_group_set m1 (with_layer hu L) hn x eq_refl In1). simpl. rewrite Hgu.
    rewrite Fg1. destruct (same_path (up hg) x) eqn:E1, (same_path x (up hg)) eqn:E2; try reflexivity;
      apply same_path_true in E1 || apply same_path_true in E2; subst; rewrite same_path_refl in *; discriminate. }
  set (m3 := rehomed m2 g (up hg)).
  assert (R3g : forall x, find_group m3 x = if same_path x (up hg) then Some hn else option_map (reup g (up hg)) (find_group m x)).
  { intro x. unfold find_group at 1. subst m3. unfold rehomed. cbn [groups].
    rewrite (find_map_gid (fun h => Group (gid h) (if same_path (up h) g then up hg else up h) (kind h) (layer h) (made h) (main h) (ends h) (frozen h)))
      by reflexivity.
    fold (find_group m2 x). rewrite F2.
    destruct (same_path x (up hg)) eqn:Exu; [simpl; f_equal; subst hn; simpl; destruct (same_path (up hu) g) eqn:E;
                                              [apply same_path_true in E; contradiction | reflexivity] |].
    destruct (find_group m x); reflexivity. }
  unfold Machine.keep. rewrite Eu, Lg.
  change (join_into improve shape_of m (up hg) (layer hg)) with (joins improve m (up hg) (rev (view_layer (layer hg)))).
  rewrite J. cbv zeta. rewrite F1u, Mg. cbn beta iota.
  change (set_group m1 _) with m2. fold m3.
  assert (Ek : kind_of m g = kind hg) by (unfold kind_of; rewrite Hg; reflexivity).
  assert (Ee : ends_of m g = ends hg) by (unfold ends_of; rewrite Hg; reflexivity).
  rewrite Ek, Ee.
  match goal with |- context [resume ?M g (Ok v) ?A] => set (m4 := M); destruct (resume_fields m4 g (Ok v) A) as (Rt & Rg & Rw & Ri & Rx & Rv) end.
  rewrite Rt, Rw, Ri, Rx, Rv.
  assert (E4w : awaiting m4 = map (rehome_waiter g (up hg)) (awaiting m)) by (subst m4 m3 m2; unfold rehomed, set_group; cbn; rewrite Aw; reflexivity).
  assert (Wk : woken (awaiting m4) g (Ok v) (match kind hg with Frame | Try _ => Some (ends hg) | _ => None end) =
               woken (awaiting m) g (Ok v) (keep_at hg)).
  { rewrite E4w. unfold woken, rehome_waiter, rehome_task, into.
    rewrite (find_map_gid_w g (up hg)). destruct (List.find (fun e => same_path (fst (fst e)) g) (awaiting m)) as [[[a k] t] |] eqn:E;
      [| reflexivity]. simpl.
    apply find_some in E as [He Ea]. simpl in Ea. apply same_path_true in Ea. subst a.
    rewrite (Wp g k t hg He Hg). destruct (same_path (up hg) g) eqn:E; [apply same_path_true in E; contradiction |]. reflexivity. }
  rewrite Wk, E4w.
  split; [subst m4 m3 m2; unfold rehomed, set_group; cbn; rewrite At; reflexivity |].
  split; [reflexivity |].
  split; [subst m4 m3 m2; unfold rehomed, set_group; cbn; rewrite Ai; reflexivity |].
  split; [subst m4 m3 m2; unfold rehomed, set_group; cbn; rewrite Ax; reflexivity |].
  split; [subst m4 m3 m2; unfold rehomed, set_group; cbn; rewrite Av; reflexivity |].
  exists L. split.
  - intro f. rewrite Fl, find_view. unfold merged. destruct (find (layer hg) f); reflexivity.
  - intro x. unfold find_group at 1. rewrite Rg. subst m4. cbn [groups].
    rewrite (find_group_filter_gid _ (fun y => same_path y g)).
    destruct (same_path x g) eqn:Exg; [reflexivity |]. fold (find_group m3 x). apply R3g.
Qed.

Lemma keep_fields m g v hg hu :
  keepable m -> no_round (kind hg) -> find_group m g = Some hg -> g <> [] -> find_group m (up hg) = Some hu ->
  kept_as m (keep m g v) g hg hu v (keep_at hg) (tasks m).
Proof.
  intros W U Hg Ng Hu. apply keep_fields_joined; try assumption.
  intros f w Hw. apply (keep_joins_well m g hg hu f w W U Hg Ng Hu Hw).
Qed.

(* Each layer of a group that is no round joins the group around whole. *)
Lemma keep_joins_layers m g hg hu f o a :
  keepable m -> no_round (kind hg) -> find_group m g = Some hg -> g <> [] -> find_group m (up hg) = Some hu ->
  find (layer hu) f = Some o -> find (layer hg) f = Some a -> improve f o a <> None.
Proof.
  intros Kp U Hg Ng Hu Eo Ea. pose proof (proj2 (keep_joins_well m g hg hu f a Kp U Hg Ng Hu Ea)) as J. rewrite Eo in J. exact J.
Qed.

(* ------------------------------------------------------------ groups apart *)

(* A group with a step, apart from [g], is outside [g]'s home: beside a
   trial nothing steps. *)
Lemma off_frame m g k :
  wf improve m -> still_beside_trials improve final whole cells_of shape_of rule declare m -> kind_of m [] = Root -> found m g -> found m k -> k <> [] ->
  group_step m k <> None -> within m k g = false -> within m g k = false -> within m k (home m g) = false.
Proof.
  intros W Sb Rt Fg Fk Nk Sk Okg Ogk. unfold home. destruct (kind_of m g) eqn:Kg; try exact Okg.
  apply not_true_iff_false. intro H. pose proof W as (T & Nm & _).
  destruct (find_group m g) as [hg |] eqn:Eg; [| contradiction]. pose proof Eg as Eg'. apply find_group_some in Eg' as [Hin Gg].
  assert (Kh : kind hg = Trial) by (unfold kind_of in Kg; rewrite Eg in Kg; exact Kg).
  destruct (within m k (up hg)) eqn:Wu.
  - destruct (list_eq_dec Nat.eq_dec k (up hg)) as [E | Ne].
    + assert (Ng : g <> []) by (intro E0; rewrite E0, Rt in Kg; discriminate).
      rewrite (within_step m g k T Fg Ng) in Ogk. unfold up_of in Ogk. rewrite Eg, <- E, within_refl, orb_true_r in Ogk. discriminate.
    + rewrite <- Gg, (inside_trial_up m hg k W Hin Kh Fk Wu Ne) in Okg. discriminate.
  - destruct (Sb hg Hin Kh) as [_ Bg]. destruct (find_group m k) as [hk |] eqn:Ek; [| contradiction].
    pose proof Ek as Ek'. apply find_group_some in Ek' as [Ink Gk].
    apply Sk. rewrite <- Gk. apply (Bg hk Ink); rewrite Gk; [exact Nk | rewrite Gg; exact H | exact Wu].
Qed.

(* The group around one with a step, apart from [g], is outside [g]'s home
   too. *)
Lemma up_off_line m g k :
  wf improve m -> still_beside_trials improve final whole cells_of shape_of rule declare m -> kind_of m [] = Root -> found m g -> found m k -> k <> [] ->
  group_step m k <> None -> within m k g = false -> within m g k = false -> within m (up_of m k) (home m g) = false.
Proof.
  intros W Sb Rt Fg Fk Nk Sk Okg Ogk. pose proof W as (T & _). apply not_true_iff_false. intro H.
  pose proof (off_frame m g k W Sb Rt Fg Fk Nk Sk Okg Ogk) as O. apply not_true_iff_false in O. apply O.
  rewrite (within_step m k _ T Fk Nk), H, orb_true_r. reflexivity.
Qed.

(* A block with a try or a group open has not left. *)
Lemma gone_open m h b :
  wf improve m -> tries m -> In h (groups m) ->
  (kind h = Try b \/ exists q, kind h = Block q /\ key_of q [] = b) -> gone m b = false.
Proof.
  intros W (_ & Tg & _) Hin [Hk | [q [Hk Eb]]].
  - apply (Tg h b Hin Hk).
  - destruct W as (_ & _ & _ & Nb & _). specialize (Nb h q Hin Hk). unfold gone.
    destruct (existsb _ (verdicts m)) eqn:E; [| reflexivity]. apply existsb_exists in E as [[q' r] [Hv Eq]]. simpl in Eq.
    apply Nat.eqb_eq in Eq. rewrite <- Eb in Eq. apply key_of_inj in Eq. subst q'. exfalso. apply Nb.
    apply (in_map fst) in Hv. assumption.
Qed.

(* A block's facts made inside two groups: some group of the block is
   inside both. *)
Lemma owned_meet m b a1 a2 :
  wf improve m -> tries m -> In a1 (groups m) -> In a2 (groups m) ->
  (kind a1 = Try b \/ exists q, kind a1 = Block q /\ key_of q [] = b) ->
  (kind a2 = Try b \/ exists q, kind a2 = Block q /\ key_of q [] = b) ->
  exists a, (a = gid a1 \/ a = gid a2) /\ within m a (gid a1) = true /\ within m a (gid a2) = true.
Proof.
  intros W (_ & _ & Tb) H1 H2 K1 K2. pose proof W as (T & Nm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & OT & _).
  assert (Ut : forall x y, In x (groups m) -> In y (groups m) -> kind x = Try b -> kind y = Try b -> x = y).
  { intros x y Hx Hy Kx Ky. apply (unique_kind (groups m) (fun h => match kind h with Try b => [b] | _ => [] end) b);
      try assumption; [apply OT | rewrite Kx | rewrite Ky]; reflexivity. }
  assert (Ub : forall x y q q', In x (groups m) -> In y (groups m) -> kind x = Block q -> kind y = Block q' ->
               key_of q [] = b -> key_of q' [] = b -> x = y).
  { intros x y q q' Hx Hy Kx Ky Eq Eq'. rewrite <- Eq' in Eq. apply key_of_inj in Eq. subst q'.
    apply (unique_kind (groups m) (fun h => match kind h with Block q => [q] | _ => [] end) q);
      try assumption; [apply OT | rewrite Kx | rewrite Ky]; reflexivity. }
  assert (F1 : found m (gid a1)) by (apply group_found; assumption).
  assert (F2 : found m (gid a2)) by (apply group_found; assumption).
  destruct K1 as [K1 | (q1 & K1 & E1)], K2 as [K2 | (q2 & K2 & E2)].
  - rewrite (Ut a1 a2 H1 H2 K1 K2). exists (gid a2). split; [right; reflexivity | split; apply within_refl].
  - destruct (Tb a1 b H1 K1) as (hb & q & Hb & Kb & Eq & W1). rewrite (Ub hb a2 q q2 Hb H2 Kb K2 Eq E2) in W1.
    exists (gid a1). split; [left; reflexivity | split; [apply within_refl | exact W1]].
  - destruct (Tb a2 b H2 K2) as (hb & q & Hb & Kb & Eq & W2). rewrite (Ub hb a1 q q1 Hb H1 Kb K1 Eq E1) in W2.
    exists (gid a2). split; [right; reflexivity | split; [exact W2 | apply within_refl]].
  - rewrite (Ub a1 a2 q1 q2 H1 H2 K1 K2 E1 E2). exists (gid a2). split; [right; reflexivity | split; apply within_refl].
Qed.

(* Facts made inside two groups apart are none of the same. *)
Lemma made_apart m F1 F2 f :
  wf improve m -> tries m -> found m F1 -> found m F2 -> within m F1 F2 = false -> within m F2 F1 = false ->
  made_inside m F1 f = true -> made_inside m F2 f = false.
Proof.
  intros W Tr Fa Fb O12 O21 M1. pose proof W as (T & Nm & One & _).
  assert (Both : forall a, found m a -> within m a F1 = true -> within m a F2 = true -> False).
  { intros a Fx H1 H2. destruct (comparable_within m a F1 F2 T Fx H1 H2); congruence. }
  apply not_true_iff_false. intro M2. unfold made_inside in M1, M2.
  destruct (fact_of_code f) as [b n | c].
  - apply existsb_exists in M1 as [a1 [H1 P1]]. apply existsb_exists in M2 as [a2 [H2 P2]].
    assert (K : forall a F, (match kind a with Try b' => Nat.eqb b b' && within m (gid a) F
                                             | Block q => Nat.eqb b (key_of q []) && within m (gid a) F | _ => false end) = true ->
                (kind a = Try b \/ exists q, kind a = Block q /\ key_of q [] = b) /\ within m (gid a) F = true).
    { intros a F P. destruct (kind a); try discriminate; apply andb_true_iff in P as [E Hw]; apply Nat.eqb_eq in E; subst;
        split; auto; right; eexists; split; reflexivity. }
    destruct (K a1 F1 P1) as [K1 W1]. destruct (K a2 F2 P2) as [K2 W2].
    destruct (owned_meet m b a1 a2 W Tr H1 H2 K1 K2) as (a & Ea & Wa1 & Wa2).
    assert (Fa' : found m a) by (destruct Ea as [-> | ->]; apply group_found; assumption).
    apply (Both a Fa'); [apply (within_trans m a (gid a1) F1 T Fa' Wa1 W1) | apply (within_trans m a (gid a2) F2 T Fa' Wa2 W2)].
  - apply existsb_exists in M1 as [a1 [H1 P1]]. apply existsb_exists in M2 as [a2 [H2 P2]].
    apply andb_true_iff in P1 as [W1 C1], P2 as [W2 C2]. apply existsb_eqb_in in C1, C2.
    pose proof (One c a1 a2 H1 H2 C1 C2) as E. rewrite E in W1.
    apply (Both (gid a2)); [apply group_found; assumption | exact W1 | exact W2].
Qed.

(* What a group apart from [g] holds in its layer is none of what a task
   inside [g] may wait on. *)
Lemma layer_irrelevant m g k f w :
  wf improve m -> layers_home m -> tries m -> found m g -> found m k -> k <> [] ->
  within m (frame_of m k) (home m g) = false -> within m (home m g) (frame_of m k) = false ->
  find (layer_of m k) f = Some w -> relevant m (home m g) f = false.
Proof.
  intros W L Tr Fg Fk Nk A1 A2 Hw. pose proof W as (T & Nm & _).
  unfold layer_of in Hw. destruct (find_group m k) as [hk |] eqn:Ek; [| discriminate].
  pose proof Ek as Ek'. apply find_group_some in Ek' as [Hin Gk].
  pose proof (L hk f w Hin ltac:(congruence) Hw) as Mk. rewrite Gk in Mk.
  assert (FF : found m (home m g)) by (apply (chain_found m g); [exact T | exact Fg | apply home_in]).
  assert (FFk : found m (frame_of m k)) by (apply (chain_found m k); [exact T | exact Fk | apply frame_of_in]).
  unfold relevant. rewrite (made_apart m (frame_of m k) (home m g) f W Tr FFk FF A1 A2 Mk). simpl.
  unfold has_left, untold. unfold made_inside in Mk. destruct (fact_of_code f) as [b n | c].
  - apply existsb_exists in Mk as [a [Ha Pa]]. rewrite orb_false_r.
    apply (gone_open m a b W Tr Ha). destruct (kind a); try discriminate; apply andb_true_iff in Pa as [E _]; apply Nat.eqb_eq in E; subst;
      [right; eexists; split; reflexivity | left; reflexivity].
  - apply existsb_exists in Mk as [a [Ha Pa]]. apply andb_true_iff in Pa as [_ C]. apply existsb_eqb_in in C.
    destruct Tr as (Th & _). rewrite (Th a c Ha C). reflexivity.
Qed.

(* A group apart from [g] kept, after its own tasks and verdicts change
   outside [g]. *)
Lemma keep_within_joined m k v hk hu a :
  let mK := keep m k v in
  keepable m -> (forall f w, find (layer hk) f = Some w -> joins_well m (up hk) hu f w) ->
  tree mK -> find_group m k = Some hk -> k <> [] -> find_group m (up hk) = Some hu ->
  found m a -> a <> k -> forall x, found m x -> x <> k -> within mK x a = within m x a.
Proof.
  intros mK Kp U TK Hk Nk Hu Fa Nak. pose proof Kp as (T & Nm & _).
  destruct (keep_fields_joined m k v hk hu Kp U Hk Nk Hu) as (_ & _ & _ & _ & _ & L & _ & Kf). fold mK in Kf.
  pose proof Hk as Hk'. apply find_group_some in Hk' as [Hink Gk].
  assert (Eu : up_of m k = up hk) by (unfold up_of; rewrite Hk; reflexivity).
  assert (Nuk : up hk <> k).
  { intro E. pose proof (up_not_within m k T ltac:(unfold found; congruence) Nk) as Nw. rewrite Eu, E, within_refl in Nw. discriminate. }
  assert (Up : forall x, found m x -> x <> k -> found mK x /\ up_of mK x = into k (up hk) (up_of m x)).
  { intros x Fx Nxk. unfold found, up_of. rewrite Kf. destruct (same_path x k) eqn:E1; [apply same_path_true in E1; contradiction |].
    destruct (same_path x (up hk)) eqn:E2.
    - apply same_path_true in E2. subst x. rewrite Hu. split; [discriminate |]. cbn [up]. unfold into.
      destruct (same_path (up hu) k) eqn:E; [| reflexivity]. apply same_path_true in E. exfalso.
      destruct (list_eq_dec Nat.eq_dec (up hk) []) as [E0 | N0].
      + pose proof T as (_ & Ru & _). unfold up_of in Ru. rewrite <- E0, Hu in Ru. rewrite Ru, E0 in E. apply Nk. symmetry. exact E.
      + assert (Fuk : found m (up hk)) by (unfold found; congruence).
        pose proof (up_not_within m (up hk) T Fuk N0) as Nw. unfold up_of in Nw. rewrite Hu, E in Nw.
        rewrite (within_step m k (up hk) T ltac:(unfold found; congruence) Nk), Eu, within_refl, orb_true_r in Nw. discriminate.
    - destruct (find_group m x) as [hx |] eqn:Ex; [| exfalso; exact (Fx Ex)]. cbn [option_map]. split; [discriminate | reflexivity]. }
  intros x Fx Nxk. pose proof (proj1 (Up x Fx Nxk)) as FxK. revert x FxK Fx Nxk.
  apply (tree_ind mK (fun x => found m x -> x <> k -> within mK x a = within m x a) TK).
  - intros _ _. unfold within. rewrite (chain_root mK TK), (chain_root m T). reflexivity.
  - intros x FxK Nx IH Fx Nxk. destruct (Up x Fx Nxk) as [_ Ux].
    rewrite (within_step mK x a TK FxK Nx), (within_step m x a T Fx Nx). f_equal.
    destruct (same_path (up_of m x) k) eqn:E.
    + apply same_path_true in E.
      assert (Ex : up_of mK x = up hk) by (rewrite Ux, E; unfold into; rewrite same_path_refl; reflexivity).
      rewrite Ex in IH |- *. rewrite IH; [| unfold found; congruence | exact Nuk].
      rewrite E. rewrite (within_step m k a T ltac:(unfold found; congruence) Nk), Eu.
      destruct (same_path a k) eqn:Ea; [apply same_path_true in Ea; contradiction | reflexivity].
    + assert (Ex : up_of mK x = up_of m x) by (rewrite Ux; unfold into; rewrite E; reflexivity).
      rewrite Ex in IH |- *. apply IH; [apply found_up; assumption |]. intro E'. rewrite E', same_path_refl in E. discriminate.
Qed.

Lemma keep_within m k v hk hu a :
  let mK := keep m k v in
  keepable m -> no_round (kind hk) -> tree mK -> find_group m k = Some hk -> k <> [] -> find_group m (up hk) = Some hu ->
  found m a -> a <> k -> forall x, found m x -> x <> k -> within mK x a = within m x a.
Proof.
  intros mK Kp U TK Hk Nk Hu. apply (keep_within_joined m k v hk hu a); try assumption.
  intros f w Hw. apply (keep_joins_well m k hk hu f w Kp U Hk Nk Hu Hw).
Qed.

Lemma kept_keep m ts vs k v g :
  let m' := Machine ts (groups m) (awaiting m) (items m) (aside m) vs (said m) (steps m) in
  let m1 := keep m' k v in
  wf improve m -> wf improve m1 -> no_round (kind_of m k) -> layers_home m -> tries m -> kind_of m [] = Root ->
  found m g -> g <> [] -> found m k -> k <> [] -> within m k g = false -> within m g k = false ->
  within m k (home m g) = false -> within m (home m g) (frame_of m k) = false ->
  (forall e, In e (items m) -> fst (fst e) = group_of (snd e)) ->
  (forall t, In t ts -> found m (group_of t)) ->
  Permutation (filter (fun t => within m (group_of t) g) ts) (filter (fun t => within m (group_of t) g) (tasks m)) ->
  (forall b, gone m b = true -> gone m' b = true) -> tries m1 ->
  kept_for m m1 g.
Proof.
  intros m' m1 W W1 U L Tr Rt Fg Ng Fk Nk Okg Ogk OkF OFk Sh Hts Pts Gv Tr1.
  pose proof W as (T & Nm & One & _ & _ & Wp & _ & Wl & _ & G & _). pose proof W1 as (T1 & Nm1 & _).
  destruct (find_group m k) as [hk |] eqn:Ek; [| contradiction].
  pose proof Ek as Ek'. apply find_group_some in Ek' as [Hink Gk].
  assert (Eu : up_of m k = up hk) by (unfold up_of; rewrite Ek; reflexivity).
  assert (Fu : found m (up hk)) by (rewrite <- Eu; apply found_up; assumption).
  destruct (find_group m (up hk)) as [hu |] eqn:Eu'; [| contradiction].
  assert (Kp : keepable m') by (apply (keepable_same m m'); [reflexivity | reflexivity | apply wf_keepable; exact W]).
  assert (Up : no_round (kind hk)) by (unfold kind_of in U; rewrite Ek in U; exact U).
  destruct (keep_fields m' k v hk hu Kp Up Ek Nk Eu') as (Kt & Kw & Ki & Kx & Kv & L0 & FL & Kf).
  fold m1 in Kt, Kw, Ki, Kx, Kv, Kf.
  set (F := home m g) in *.
  assert (GF : within m g F = true) by (apply within_iff, home_in).
  assert (OuF : within m (up hk) F = false).
  { apply not_true_iff_false. intro E. apply not_true_iff_false in OkF. apply OkF.
    rewrite (within_step m k F T Fk Nk), Eu, E, orb_true_r. reflexivity. }
  assert (Ouk : within m (up hk) k = false) by (rewrite <- Eu; apply up_not_within; assumption).
  assert (Oug : within m (up hk) g = false).
  { destruct (within m (up hk) g) eqn:E; [| reflexivity]. rewrite (within_step m k g T Fk Nk), Eu, E, orb_true_r in Okg. discriminate. }
  assert (NotK : forall x, found m x -> within m x F = true -> within m x k = false).
  { intros x Fx Hx. destruct (within m x k) eqn:E; [| reflexivity]. exfalso.
    destruct (comparable_within m x k F T Fx E Hx) as [H | H]; [congruence |].
    rewrite (within_trans m g F k T Fg GF H) in Ogk. discriminate. }
  assert (Kf1 : forall x, found m x -> within m x k = false -> x <> up hk -> find_group m1 x = find_group m x).
  { intros x Fx Ox Nu. rewrite Kf.
    assert (Nxk : x <> k) by (intro E; subst x; rewrite within_refl in Ox; discriminate).
    destruct (same_path x k) eqn:E1; [apply same_path_true in E1; contradiction |].
    destruct (same_path x (up hk)) eqn:E2; [apply same_path_true in E2; contradiction |].
    change (find_group m' x) with (find_group m x).
    destruct (find_group m x) as [hx |] eqn:Ex; [| reflexivity]. simpl. f_equal. apply reup_same.
    intro E. pose proof Ex as Ex'. apply find_group_some in Ex' as [Hx Gx].
    assert (Wxk : within m x k = true).
    { destruct (list_eq_dec Nat.eq_dec x []) as [E0 | N0].
      - exfalso. apply Nk. pose proof T as (_ & Ru & _). unfold up_of in Ru. rewrite <- E0, Ex in Ru. congruence.
      - rewrite (within_step m x k T Fx N0). unfold up_of. rewrite Ex, E, within_refl, orb_true_r. reflexivity. }
    congruence. }
  assert (Ups : forall y, found m y -> within m y k = false -> found m1 y /\ up_of m1 y = up_of m y).
  { intros y Fy Oy. destruct (list_eq_dec Nat.eq_dec y (up hk)) as [-> | Ny].
    - unfold found, up_of. rewrite Kf. destruct (same_path (up hk) k) eqn:E1; [apply same_path_true in E1; rewrite E1, within_refl in Ouk; discriminate |].
      rewrite same_path_refl. split; [discriminate |]. rewrite Eu'. reflexivity.
    - unfold found, up_of. rewrite (Kf1 y Fy Oy Ny). split; [exact Fy | reflexivity]. }
  assert (Ch : forall x, found m x -> within m x k = false -> chain m1 x = chain m x).
  { intros x Fx Ox. apply chain_same; [exact T | exact T1 | exact Fx |]. intros y Hy.
    assert (Fy : found m y) by (apply (chain_found m x y T Fx Hy)).
    assert (Oy : within m y k = false).
    { destruct (within m y k) eqn:E; [| reflexivity].
      rewrite (within_trans m x y k T Fx (proj2 (within_iff m x y) Hy) E) in Ox. discriminate. }
    destruct (Ups y Fy Oy) as [A B]. split; [exact B | exact A]. }
  (* whatever is inside [g] after was inside [g] before *)
  assert (In1 : forall x, found m1 x -> within m1 x g = true -> found m x /\ within m x g = true).
  { apply (tree_ind m1 (fun x => within m1 x g = true -> found m x /\ within m x g = true) T1).
    - intro H. apply within_iff in H. rewrite (chain_root m1 T1) in H. destruct H as [E | []]. symmetry in E. contradiction.
    - intros x Fx Nx IH H. rewrite (within_step m1 x g T1 Fx Nx) in H. destruct (same_path g x) eqn:Egx.
      + apply same_path_true in Egx. subst x. split; [exact Fg | apply within_refl].
      + simpl in H. destruct (IH H) as [Fux Hux].
        assert (Nk' : x <> k) by (intro E; subst x; unfold found in Fx; rewrite Kf, same_path_refl in Fx; apply Fx; reflexivity).
        destruct (list_eq_dec Nat.eq_dec x (up hk)) as [Ex | Nxu].
        * exfalso. subst x. unfold up_of in Hux. rewrite Kf in Hux.
          destruct (same_path (up hk) k) eqn:E1; [apply same_path_true in E1; rewrite E1, within_refl in Ouk; discriminate |].
          rewrite same_path_refl in Hux. simpl in Hux.
          assert (Hu' : within m (up hk) g = true).
          { rewrite (within_step m (up hk) g T Fu Nx). unfold up_of. rewrite Eu', Hux, orb_true_r. reflexivity. }
          congruence.
        * unfold found in Fx. rewrite Kf in Fx. destruct (same_path x k) eqn:E1; [contradiction |].
          destruct (same_path x (up hk)) eqn:E2; [apply same_path_true in E2; contradiction |].
          change (find_group m' x) with (find_group m x) in Fx.
          destruct (find_group m x) as [hx |] eqn:Ex; [| contradiction]. simpl in Fx.
          assert (Fx0 : found m x) by (unfold found; congruence). split; [exact Fx0 |].
          unfold up_of in Hux. rewrite Kf, E1, E2 in Hux. change (find_group m' x) with (find_group m x) in Hux. rewrite Ex in Hux. simpl in Hux.
          unfold into in Hux. destruct (same_path (up hx) k) eqn:E3.
          -- exfalso. assert (Hu' : within m (up hk) g = true) by exact Hux. congruence.
          -- rewrite (within_step m x g T Fx0 Nx). unfold up_of. rewrite Ex, Hux, orb_true_r. reflexivity. }
  assert (Wg1 : forall x, found m x -> x <> k -> within m1 x g = within m x g).
  { intros x Fx Nxk. destruct (within m x k) eqn:E.
    - assert (Hg : within m x g = false).
      { destruct (within m x g) eqn:E2; [| reflexivity]. exfalso.
        destruct (comparable_within m x k g T Fx E E2) as [H | H]; congruence. }
      rewrite Hg. destruct (within m1 x g) eqn:E1; [| reflexivity].
      assert (Fx1 : found m1 x).
      { unfold found. rewrite Kf. destruct (same_path x k) eqn:E3; [apply same_path_true in E3; contradiction |].
        destruct (same_path x (up hk)); [discriminate |]. change (find_group m' x) with (find_group m x).
        destruct (find_group m x) eqn:Ex; [discriminate | exfalso; exact (Fx Ex)]. }
      destruct (In1 x Fx1 E1) as [_ H]. congruence.
    - unfold within. rewrite (Ch x Fx E). reflexivity. }
  assert (Wu1 : within m1 (up hk) g = false) by (rewrite (Wg1 (up hk) Fu); [exact Oug | intro E; rewrite E, within_refl in Ouk; discriminate]).
  assert (OnF : forall x, In x (chain m g) -> found m x /\ within m x k = false).
  { intros x Hx. assert (Fx : found m x) by (apply (chain_found m g x T Fg Hx)). split; [exact Fx |].
    destruct (within m x k) eqn:E; [| reflexivity]. exfalso. apply within_iff in Hx.
    rewrite (within_trans m g x k T Fg Hx E) in Ogk. discriminate. }
  assert (A1 : within m (frame_of m k) F = false).
  { apply not_true_iff_false. intro E. apply not_true_iff_false in OkF. apply OkF.
    apply (within_trans m k (frame_of m k) F T Fk); [apply within_iff, frame_of_in | exact E]. }
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]]]]].
  - intros x Fx Hx. apply Kf1; [exact Fx | apply NotK; [exact Fx | apply (within_trans m x g F T Fx Hx GF)] |].
    intro E. subst x. rewrite Oug in Hx. discriminate.
  - intros x Fx Hx. exact (In1 x Fx Hx).
  - intros x Hx. destruct (OnF x Hx) as [Fx Ox]. destruct (Ups x Fx Ox) as [F1 U1]. split; [exact U1 | split; [| exact F1]].
    unfold kind_of. destruct (list_eq_dec Nat.eq_dec x (up hk)) as [-> | Nxu].
    + rewrite Kf. destruct (same_path (up hk) k) eqn:E1; [apply same_path_true in E1; rewrite E1, within_refl in Ouk; discriminate |].
      rewrite same_path_refl, Eu'. reflexivity.
    + rewrite (Kf1 x Fx Ox Nxu). reflexivity.
  - rewrite Kt. rewrite filter_app.
    rewrite (filter_none_in _ (woken (awaiting m') k (Ok v) (keep_at hk))).
    2: { intros x Hx. rewrite (woken_group m' k (Ok v) (keep_at hk) x Wp Hx Fk). change (up_of m' k) with (up_of m k). rewrite Eu. exact Wu1. }
    simpl. rewrite filter_map_swap.
    rewrite (filter_ext_in _ (fun t => within m (group_of t) g)).
    + rewrite map_id_in; [exact Pts |]. intros t Ht. apply filter_In in Ht as [_ Ht].
      apply rehome_task_same. intro E. rewrite E in Ht. congruence.
    + intros t Ht. unfold rehome_task, into. simpl. destruct (same_path (group_of t) k) eqn:E.
      * apply same_path_true in E. rewrite E, Okg. exact Wu1.
      * apply Wg1; [apply Hts; exact Ht | intro E'; rewrite E', same_path_refl in E; discriminate].
  - rewrite Ki. rewrite filter_map_swap.
    change (items m') with (items m). match goal with |- Permutation (map ?f (filter ?p (items m))) _ => rewrite (filter_ext_in p (fun e => within m (fst (fst e)) g)) end.
    + rewrite map_id_in; [apply Permutation_refl |]. intros [[h0 s0] t0] He. apply filter_In in He as [He Hg0]. simpl in Hg0.
      unfold rehome_item, into. destruct (same_path h0 k) eqn:E; [apply same_path_true in E; subst h0; congruence |].
      pose proof (Sh _ He) as Eg0. simpl in Eg0. rewrite rehome_task_same; [reflexivity |]. rewrite <- Eg0. intro E'.
      rewrite E', same_path_refl in E. discriminate.
    + intros [[h0 s0] t0] He. unfold rehome_item, into. simpl. destruct (same_path h0 k) eqn:E.
      * apply same_path_true in E. subst h0. rewrite Okg. exact Wu1.
      * apply Wg1; [apply G in He; exact (proj1 He) | intro E'; subst; rewrite same_path_refl in E; discriminate].
  - intros x f Hx Rf. try (change (home m g) with F in Rf). destruct (OnF x Hx) as [Fx Ox]. unfold layer_of. destruct (list_eq_dec Nat.eq_dec x (up hk)) as [-> | Nxu].
    + rewrite Kf. destruct (same_path (up hk) k) eqn:E1; [apply same_path_true in E1; rewrite E1, within_refl in Ouk; discriminate |].
      rewrite same_path_refl, Eu'. simpl. rewrite FL. unfold merged.
      destruct (find (layer hk) f) as [w |] eqn:Ew; [| reflexivity]. exfalso.
      assert (Lk : find (layer_of m k) f = Some w) by (unfold layer_of; rewrite Ek; exact Ew).
      pose proof (layer_irrelevant m g k f w W L Tr Fg Fk Nk A1 OFk Lk) as Ir. change (relevant m F f = false) in Ir. congruence.
    + rewrite (Kf1 x Fx Ox Nxu). reflexivity.
  - intros x f c Hx Ec Mi. try (change (home m g) with F in Mi). destruct (OnF x Hx) as [Fx Ox]. unfold made_of. destruct (list_eq_dec Nat.eq_dec x (up hk)) as [-> | Nxu].
    + rewrite Kf. destruct (same_path (up hk) k) eqn:E1; [apply same_path_true in E1; rewrite E1, within_refl in Ouk; discriminate |].
      rewrite same_path_refl, Eu'. simpl. rewrite in_app_iff. split; [intros [Hc | Hc]; [| exact Hc] | intro Hc; right; exact Hc].
      exfalso. unfold made_inside in Mi. rewrite Ec in Mi. apply existsb_exists in Mi as [h2 [Hin2 P2]].
      apply andb_true_iff in P2 as [W2 C2]. apply existsb_eqb_in in C2.
      pose proof (One c hk h2 Hink Hin2 Hc C2) as E. rewrite <- E, Gk in W2. congruence.
    + rewrite (Kf1 x Fx Ox Nxu). reflexivity.
  - intros b E. unfold gone. rewrite Kv. apply Gv. exact E.
  - intros f b n Ef Mi. try (change (home m g) with F in Mi). unfold made_inside in Mi. rewrite Ef in Mi. apply existsb_exists in Mi as [h [Hin Hp]].
    assert (Kh : kind h = Try b \/ exists q, kind h = Block q /\ key_of q [] = b).
    { destruct (kind h); try discriminate; apply andb_true_iff in Hp as [E _]; apply Nat.eqb_eq in E; subst;
        [right; eexists; split; reflexivity | left; reflexivity]. }
    assert (Hw : within m (gid h) F = true) by (destruct (kind h); try discriminate; apply andb_true_iff in Hp as [_ Hw]; exact Hw).
    assert (Fh : found m (gid h)) by (apply group_found; assumption).
    assert (Nhu : gid h <> up hk) by (intro E; rewrite E in Hw; congruence).
    assert (Hin1 : In h (groups m1)).
    { assert (E : find_group m (gid h) = Some h) by (apply find_group_in; assumption).
      rewrite <- (Kf1 (gid h) Fh (NotK _ Fh Hw) Nhu) in E. apply find_group_some in E. apply E. }
    rewrite (gone_open m1 h b W1 Tr1 Hin1 Kh), (gone_open m h b W Tr Hin Kh). reflexivity.
  - rewrite Kw. unfold unwaited. rewrite filter_filter_and. change (awaiting m') with (awaiting m). rewrite filter_map_swap.
    match goal with |- Permutation (map ?f (filter ?p (awaiting m))) _ => rewrite (filter_ext_in p (fun e => strictly m (fst (fst e)) g)) end.
    + rewrite map_id_in; [apply Permutation_refl |]. intros [[a0 k0] t0] He. apply filter_In in He as [He Pe]. simpl in Pe.
      unfold rehome_waiter. rewrite rehome_task_same; [reflexivity |].
      assert (Fa : found m a0) by (apply (Wl _ He)).
      apply strictly_iff in Pe as [Pa Nag]. destruct (find_group m a0) as [ha |] eqn:Ea; [| contradiction].
      rewrite (Wp a0 k0 t0 ha He Ea). intro E. apply not_true_iff_false in Okg. apply Okg.
      pose proof (within_up_of m a0 g T Fa Pa Nag) as Wu. rewrite <- E. unfold up_of in Wu. rewrite Ea in Wu. exact Wu.
    + intros [[a0 k0] t0] He. simpl. assert (Fa : found m a0) by (apply (Wl _ He)).
      destruct (same_path a0 k) eqn:E; simpl.
      * apply same_path_true in E. subst a0. unfold strictly. rewrite Okg. reflexivity.
      * unfold strictly. rewrite (Wg1 a0 Fa); [reflexivity |]. intro E'. rewrite E', same_path_refl in E. discriminate.
  - rewrite Kx. change (aside m') with (aside m). rewrite filter_filter_and.
    match goal with |- Permutation (filter ?p (aside m)) _ => rewrite (filter_ext_in p (fun e => strictly m (trial_of e) g)) end;
      [apply Permutation_refl |].
    intros e He. pose proof W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [Al _] & _).
    assert (Fe : found m (trial_of e)) by (destruct (Al e He) as (h & Eh & _); unfold found; rewrite Eh; discriminate).
    destruct (same_path (trial_of e) k) eqn:E; simpl.
    + apply same_path_true in E. rewrite E. unfold strictly. rewrite Okg. reflexivity.
    + unfold strictly. rewrite (Wg1 _ Fe); [reflexivity |]. intro E'. rewrite E', same_path_refl in E. discriminate.
  - assert (Ws : forall x a, found m x -> within m x F = true -> within m1 x a = within m x a).
    { intros x a Fx Hx. unfold within. rewrite (Ch x Fx (NotK x Fx Hx)). reflexivity. }
    intros r0 f Hr Rf. apply (made_inside_kept m m1 g F r0 f W W1 Tr Tr1); [| exact Fg | apply home_in | exact Hr | | | exact Ws | exact Rf].
    + intros b E. unfold gone. rewrite Kv. apply Gv. exact E.
    + intros h Hin Hw. assert (Fh : found m (gid h)) by (apply group_found; assumption).
      assert (Nhu : gid h <> up hk) by (intro E; rewrite E in Hw; congruence).
      assert (E : find_group m (gid h) = Some h) by (apply find_group_in; assumption).
      rewrite <- (Kf1 (gid h) Fh (NotK _ Fh Hw) Nhu) in E. apply find_group_some in E. apply E.
    + intros h Hin Hw. try (change (home m g) with F in Hw).
      assert (E1 : find_group m1 (gid h) = Some h) by (apply find_group_in; assumption).
      pose proof E1 as E1'. rewrite Kf in E1'.
      destruct (same_path (gid h) k) eqn:Ek0; [discriminate |].
      destruct (same_path (gid h) (up hk)) eqn:Eu0.
      * exfalso. apply same_path_true in Eu0. rewrite Eu0 in Hw. unfold within in Hw, OuF. rewrite (Ch (up hk) Fu Ouk) in Hw.
        congruence.
      * change (find_group m' (gid h)) with (find_group m (gid h)) in E1'.
        destruct (find_group m (gid h)) as [h0 |] eqn:Eh0; [| discriminate].
        assert (Fh : found m (gid h)) by (unfold found; rewrite Eh0; discriminate).
        assert (Ngk : gid h <> k) by (intro E2; rewrite E2, same_path_refl in Ek0; discriminate).
        assert (NFk : F <> k) by (intro E2; rewrite <- E2, within_refl in OkF; discriminate).
        assert (FF : found m F) by (apply (chain_found m g F T Fg); apply home_in).
        assert (Hw0 : within m (gid h) F = true).
        { pose proof (keep_within m' k v hk hu F Kp Up T1 Ek Nk Eu' FF NFk (gid h) Fh Ngk) as Kw0.
          assert (Wm' : within m' (gid h) F = within m (gid h) F) by (unfold within; rewrite (chain_ups m m'); reflexivity).
          rewrite Wm' in Kw0. fold m1 in Kw0. rewrite <- Kw0. exact Hw. }
        assert (Ohk : within m (gid h) k = false) by (apply NotK; assumption).
        rewrite (Kf1 (gid h) Fh Ohk) in E1 by (intro E2; rewrite E2, same_path_refl in Eu0; discriminate).
        apply find_group_some in E1 as [Hin0 _]. split; [exact Hin0 | exact Hw0].
Qed.

(* An item of a group apart from [g] chosen. *)
Lemma kept_choose m j e g :
  let m1 := with_items (with_tasks m (snd e :: tasks m)) (without j (items m)) in
  wf improve m -> found m g -> nth_error (items m) j = Some e -> fst (fst e) = group_of (snd e) ->
  within m (fst (fst e)) g = false -> kept_for m m1 g.
Proof.
  intros m1 W Fg Hj Ee Out. pose proof W as (T & Nm & _).
  assert (Fs : forall x, find_group m1 x = find_group m x) by reflexivity.
  assert (Cs : forall x, chain m1 x = chain m x) by (intro x; apply chain_ups; reflexivity).
  assert (Ws : forall x a, within m1 x a = within m x a) by (intros x a; unfold within; rewrite Cs; reflexivity).
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]]]]].
  - intros x _ _. reflexivity.
  - intros x Fx Hx. rewrite Ws in Hx. split; [exact Fx | exact Hx].
  - intros x Hx. split; [reflexivity | split; [reflexivity | apply (chain_found m g x T Fg Hx)]].
  - unfold m1. simpl. rewrite Ws, <- Ee, Out.
    rewrite (filter_ext_in (fun t => within (with_items (with_tasks m (snd e :: tasks m)) (without j (items m))) (group_of t) g)
                           (fun t => within m (group_of t) g)) by (intros; apply Ws).
    apply Permutation_refl.
  - unfold m1. simpl.
    rewrite (filter_ext_in (fun e0 => within (with_items (with_tasks m (snd e :: tasks m)) (without j (items m))) (fst (fst e0)) g)
                           (fun e0 => within m (fst (fst e0)) g)) by (intros; apply Ws).
    pose proof (without_perm (items m) j e Hj) as P. apply (Permutation_filter (fun e0 => within m (fst (fst e0)) g)) in P.
    simpl in P. rewrite Out in P. apply Permutation_sym. exact P.
  - intros x f _ _. reflexivity.
  - intros x f c _ _ _. reflexivity.
  - intros b E. exact E.
  - intros f b n _ _. reflexivity.
  - unfold m1. simpl. rewrite (filter_ext (fun e0 => strictly (with_items (with_tasks m (snd e :: tasks m)) (without j (items m))) (fst (fst e0)) g)
                                         (fun e0 => strictly m (fst (fst e0)) g)) by (intro; unfold strictly; rewrite Ws; reflexivity).
    apply Permutation_refl.
  - unfold m1. simpl. rewrite (filter_ext (fun e0 => strictly (with_items (with_tasks m (snd e :: tasks m)) (without j (items m))) (trial_of e0) g)
                                         (fun e0 => strictly m (trial_of e0) g)) by (intro; unfold strictly; rewrite Ws; reflexivity).
    apply Permutation_refl.
  - intros r f _ _. unfold made_inside. destruct (fact_of_code f); apply existsb_ext_in; intros h _; rewrite Ws; reflexivity.
Qed.

(* ------------------------------------------------------------ a trial opened *)

Definition opened_task (t : task) body :=
  let n := advance (place_of t) in Task body [MainOf n] (scope_of t) (forces_of t) (open_of t) n (0 :: n) (stage_of t).
Definition trial_waiter (t : task) k : waiter :=
  let n := advance (place_of t) in
  (n, k, Task (prog_of t) (stack t) (scope_of t) (forces_of t) (open_of t) (group_of t) (advance n) (stage_of t)).

Lemma open_fields m i t body k :
  let g := group_of t in let n := advance (place_of t) in
  let m1 := attempted m i t body k Trial in
  tasks m1 = opened_task t body :: map (rehome_task g n) (without i (tasks m)) /\
  groups m1 = Group n g Trial [] [] None [] [] :: map (reup g n) (groups m) /\
  awaiting m1 = trial_waiter t k :: map (rehome_waiter g n) (awaiting m) /\
  items m1 = map (rehome_item g n) (items m) /\
  (exists s, aside m1 = Aside n s :: aside m) /\
  verdicts m1 = verdicts m.
Proof.
  intros g n m1. subst m1. unfold attempted. cbv zeta. simpl.
  repeat split; try reflexivity. eexists. reflexivity.
Qed.

Lemma find_group_open m i t body k x :
  find_group (attempted m i t body k Trial) x =
  if same_path (advance (place_of t)) x then Some (Group (advance (place_of t)) (group_of t) Trial [] [] None [] [])
  else option_map (reup (group_of t) (advance (place_of t))) (find_group m x).
Proof.
  unfold find_group at 1. rewrite (proj1 (proj2 (open_fields m i t body k))). simpl.
  destruct (same_path (advance (place_of t)) x); [reflexivity |].
  apply find_map_gid. reflexivity.
Qed.

(* A trial opened in a group apart from [g]. *)
(* Outside a trial opened, every group is as it was, and so is every way
   out not through the trial's frame's inside. *)
Lemma open_outside m i t body k :
  tree m -> tree (attempted m i t body k Trial) -> names_once (attempted m i t body k Trial) ->
  found m (group_of t) -> group_of t <> [] ->
  (forall y, found m y -> within m y (group_of t) = false -> find_group (attempted m i t body k Trial) y = find_group m y) /\
  (forall y, found m y -> (y = group_of t \/ within m y (group_of t) = false) -> chain (attempted m i t body k Trial) y = chain m y) /\
  find_group m (advance (place_of t)) = None.
Proof.
  intros T T1 Nm1 Fk Nk. set (kk := group_of t) in *. set (n := advance (place_of t)). set (m1 := attempted m i t body k Trial) in *.
  destruct (open_fields m i t body k) as (_ & Og & _). fold kk n m1 in Og.
  assert (Fn : find_group m n = None).
  { unfold names_once in Nm1. rewrite Og in Nm1. simpl in Nm1. inversion Nm1 as [| ? ? Hn _].
    apply find_group_none_names. intro Hm. apply Hn. rewrite map_map. unfold reup. simpl. exact Hm. }
  assert (Nfn : forall x, found m x -> x <> n) by (intros x Fx E; subst x; apply Fx; exact Fn).
  assert (Fm1 : forall x, find_group m1 x = if same_path n x then Some (Group n kk Trial [] [] None [] []) else option_map (reup kk n) (find_group m x))
    by (intro x; apply find_group_open).
  assert (UpNot : forall y, found m y -> y <> kk -> within m y kk = false -> up_of m y <> kk).
  { intros y Fy Nyk Oy E. destruct (list_eq_dec Nat.eq_dec y []) as [-> | Ny].
    - pose proof T as (_ & Ru & _). rewrite Ru in E. apply Nk. symmetry. exact E.
    - rewrite (within_step m y kk T Fy Ny), E, within_refl, orb_true_r in Oy. discriminate. }
  assert (UpK : up_of m kk <> kk).
  { intro E. pose proof (up_not_within m kk T Fk Nk) as Nw. rewrite E, within_refl in Nw. discriminate. }
  assert (Same : forall y, found m y -> up_of m y <> kk -> find_group m1 y = find_group m y).
  { intros y Fy Ne. rewrite Fm1. destruct (same_path n y) eqn:E; [apply same_path_true in E; symmetry in E; contradiction (Nfn y Fy E) |].
    destruct (find_group m y) as [hy |] eqn:Ey; [| reflexivity]. simpl. f_equal. apply reup_same.
    unfold up_of in Ne. rewrite Ey in Ne. exact Ne. }
  split; [| split; [| exact Fn]].
  - intros y Fy Oy. apply Same; [exact Fy |]. apply UpNot; [exact Fy | intro E; subst y; rewrite within_refl in Oy; discriminate | exact Oy].
  - intros x Fx Hx. apply chain_same; [exact T | exact T1 | exact Fx |]. intros y Hy.
    assert (Fy : found m y) by (apply (chain_found m x y T Fx Hy)).
    assert (Uy : up_of m y <> kk).
    { destruct (list_eq_dec Nat.eq_dec y kk) as [-> | Nyk]; [exact UpK |].
      apply UpNot; [exact Fy | exact Nyk |]. destruct (within m y kk) eqn:E; [| reflexivity]. exfalso.
      destruct Hx as [-> | Ox].
      + apply Nyk. apply (within_antisym m y kk T Fy E). apply within_iff. exact Hy.
      + rewrite (within_trans m x y kk T Fx (proj2 (within_iff m x y) Hy) E) in Ox. discriminate. }
    unfold found, up_of. rewrite (Same y Fy Uy). split; [reflexivity | exact Fy].
Qed.

Lemma open_within m i t b k x a :
  let mO := attempted m i t b k Trial in
  tree m -> tree mO -> names_once mO -> found m (group_of t) -> group_of t <> [] -> found m a ->
  found m x -> within mO x a = within m x a.
Proof.
  intros mO T TO NO Fg Ng Fa. set (g := group_of t) in *. set (n := advance (place_of t)).
  destruct (open_outside m i t b k T TO NO Fg Ng) as (_ & Ch & Fn). fold mO g n in Ch, Fn.
  assert (Fm : forall y, find_group mO y = if same_path n y then Some (Group n g Trial [] [] None [] []) else option_map (reup g n) (find_group m y))
    by (intro y; apply find_group_open).
  assert (Nan : a <> n) by (intro E; subst a; apply Fa; exact Fn).
  revert x. apply (tree_ind m (fun x => within mO x a = within m x a) T).
  - unfold within. rewrite (chain_root mO TO), (chain_root m T). reflexivity.
  - intros x Fx Nx IH.
    assert (Nxn : x <> n) by (intro E; subst x; apply Fx; exact Fn).
    assert (Fx1 : found mO x) by (unfold found; rewrite Fm; destruct (same_path n x) eqn:E; [discriminate |];
                                   destruct (find_group m x) eqn:Ex; [discriminate | exfalso; exact (Fx Ex)]).
    rewrite (within_step mO x a TO Fx1 Nx), (within_step m x a T Fx Nx). f_equal.
    unfold up_of at 1. rewrite Fm. destruct (same_path n x) eqn:E; [apply same_path_true in E; symmetry in E; contradiction |].
    unfold up_of in IH |- *. destruct (find_group m x) as [hx |] eqn:Ex; [| contradiction]. cbn [option_map]. unfold reup. cbn [up]. unfold into.
    destruct (same_path (up hx) g) eqn:Eu; [| exact IH].
    apply same_path_true in Eu. rewrite Eu.
    assert (Fn1 : found mO n) by (unfold found; rewrite Fm, same_path_refl; discriminate).
    assert (Nn : n <> []) by (unfold n; destruct (place_of t); discriminate).
    rewrite (within_step mO n a TO Fn1 Nn). unfold up_of at 1. rewrite Fm, same_path_refl. cbn [up].
    destruct (same_path a n) eqn:Ea; [apply same_path_true in Ea; contradiction |]. simpl.
    unfold within. rewrite (Ch g Fg (or_introl eq_refl)). reflexivity.
Qed.

Lemma kept_open m i t body k g :
  let m1 := attempted m i t body k Trial in
  wf improve m -> wf improve m1 -> tries m -> tries m1 -> kind_of m [] = Root ->
  (forall e, In e (items m) -> fst (fst e) = group_of (snd e)) ->
  nth_error (tasks m) i = Some t -> group_of t <> [] ->
  found m g -> g <> [] -> within m (group_of t) g = false -> within m g (group_of t) = false ->
  within m (group_of t) (home m g) = false ->
  kept_for m m1 g.
Proof.
  intros m1 W W1 Tr Tr1 Rt Sh Hi Nk Fg Ng Okg Ogk OkF.
  pose proof W as (T & Nm & One & _ & _ & Wp & _ & Wl & _ & G & _). pose proof W1 as (T1 & Nm1 & _).
  set (kk := group_of t) in *. set (n := advance (place_of t)).
  assert (Ht : In t (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Fk : found m kk) by (apply (tasks_in m t W Ht)).
  destruct (open_fields m i t body k) as (Ot & Og & Ow & Oi & Oa & Ov). fold kk n m1 in Ot, Og, Ow, Oi, Oa, Ov.
  assert (Fn : find_group m n = None).
  { unfold names_once in Nm1. fold m1 in Nm1. rewrite Og in Nm1. simpl in Nm1. inversion Nm1 as [| ? ? Hn _].
    apply find_group_none_names. intro Hm. apply Hn. rewrite map_map. unfold reup. simpl. exact Hm. }
  assert (Nfn : forall x, found m x -> x <> n) by (intros x Fx E; subst x; apply Fx; exact Fn).
  assert (Fm1 : forall x, find_group m1 x = if same_path n x then Some (Group n kk Trial [] [] None [] []) else option_map (reup kk n) (find_group m x))
    by (intro x; apply find_group_open).
  set (F := home m g) in *.
  assert (GF : within m g F = true) by (apply within_iff, home_in).
  assert (NotK : forall x, found m x -> within m x F = true -> within m x kk = false).
  { intros x Fx Hx. destruct (within m x kk) eqn:E; [| reflexivity]. exfalso.
    destruct (comparable_within m x kk F T Fx E Hx) as [H | H]; [congruence |].
    rewrite (within_trans m g F kk T Fg GF H) in Ogk. discriminate. }
  (* a group not strictly inside [kk] keeps its up *)
  assert (UpK : forall x, found m x -> within m x kk = true -> x <> kk -> False -> True) by tauto.
  assert (Up1 : forall x, found m x -> up_of m x <> kk -> found m1 x /\ up_of m1 x = up_of m x).
  { intros x Fx Ne. unfold found, up_of. rewrite Fm1. destruct (same_path n x) eqn:E; [apply same_path_true in E; symmetry in E; contradiction (Nfn x Fx E) |].
    destruct (find_group m x) as [hx |] eqn:Ex; [| contradiction]. simpl. split; [discriminate |].
    unfold reup, into. simpl. unfold up_of in Ne. rewrite Ex in Ne. destruct (same_path (up hx) kk) eqn:E2; [apply same_path_true in E2; contradiction | reflexivity]. }
  assert (UpNot : forall y, found m y -> y <> kk -> within m y kk = false -> up_of m y <> kk).
  { intros y Fy Nyk Oy E. destruct (list_eq_dec Nat.eq_dec y []) as [-> | Ny].
    - pose proof T as (_ & Ru & _). rewrite Ru in E. apply Nk. symmetry. exact E.
    - rewrite (within_step m y kk T Fy Ny), E, within_refl, orb_true_r in Oy. discriminate. }
  assert (Ch : forall x, found m x -> (x = kk \/ within m x kk = false) -> chain m1 x = chain m x).
  { intros x Fx Hx. apply chain_same; [exact T | exact T1 | exact Fx |]. intros y Hy.
    assert (Fy : found m y) by (apply (chain_found m x y T Fx Hy)).
    assert (Uy : up_of m y <> kk).
    { destruct (list_eq_dec Nat.eq_dec y kk) as [-> | Nyk].
      - intro E. pose proof (up_not_within m kk T Fk) as Nw. destruct (list_eq_dec Nat.eq_dec kk []) as [E0 | N0].
        + pose proof T as (_ & Ru & _). rewrite E0 in E. rewrite Ru in E. congruence.
        + specialize (Nw N0). rewrite E, within_refl in Nw. discriminate.
      - apply UpNot; [exact Fy | exact Nyk |]. destruct (within m y kk) eqn:E; [| reflexivity]. exfalso.
        destruct Hx as [-> | Ox].
        + apply within_iff in Hy. pose proof (within_trans m kk y kk T Fk Hy E) as _.
          apply Nyk. apply (within_antisym m y kk T Fy E Hy).
        + rewrite (within_trans m x y kk T Fx (proj2 (within_iff m x y) Hy) E) in Ox. discriminate. }
    destruct (Up1 y Fy Uy) as [A B]. split; [exact B | exact A]. }
  assert (Nwn : within m1 n g = false).
  { assert (Fn1 : found m1 n) by (unfold found; rewrite Fm1, same_path_refl; discriminate).
    assert (Nn : n <> []) by (unfold n; destruct (place_of t); discriminate).
    rewrite (within_step m1 n g T1 Fn1 Nn). unfold up_of at 1. rewrite Fm1, same_path_refl. simpl.
    destruct (same_path g n) eqn:E; [apply same_path_true in E; subst; exfalso; apply (Nfn n Fg eq_refl) |].
    unfold within. rewrite (Ch kk Fk (or_introl eq_refl)). exact Okg. }
  assert (In1 : forall x, found m1 x -> within m1 x g = true -> found m x /\ within m x g = true).
  { apply (tree_ind m1 (fun x => within m1 x g = true -> found m x /\ within m x g = true) T1).
    - intro H. apply within_iff in H. rewrite (chain_root m1 T1) in H. destruct H as [E | []]. symmetry in E. contradiction.
    - intros x Fx Nx IH H. destruct (list_eq_dec Nat.eq_dec x n) as [-> | Nxn]; [congruence |].
      rewrite (within_step m1 x g T1 Fx Nx) in H. destruct (same_path g x) eqn:Egx.
      + apply same_path_true in Egx. subst x. split; [exact Fg | apply within_refl].
      + simpl in H. destruct (IH H) as [Fux Hux].
        unfold found in Fx. rewrite Fm1 in Fx. destruct (same_path n x) eqn:E1; [apply same_path_true in E1; symmetry in E1; contradiction |].
        destruct (find_group m x) as [hx |] eqn:Ex; [| contradiction]. simpl in Fx.
        assert (Fx0 : found m x) by (unfold found; congruence). split; [exact Fx0 |].
        unfold up_of in Fux, Hux. rewrite Fm1, E1, Ex in Fux, Hux. simpl in Fux, Hux. unfold reup, into in Fux, Hux. simpl in Fux, Hux.
        destruct (same_path (up hx) kk) eqn:E3; [exfalso; apply Fux; exact Fn |].
        rewrite (within_step m x g T Fx0 Nx). unfold up_of. rewrite Ex, Hux, orb_true_r. reflexivity. }
  assert (Wg1 : forall x, found m x -> within m1 x g = within m x g).
  { intros x Fx. destruct (within m x kk) eqn:E.
    - destruct (list_eq_dec Nat.eq_dec x kk) as [-> | Nxk]; [unfold within; rewrite (Ch kk Fk (or_introl eq_refl)); reflexivity |].
      assert (Hg : within m x g = false).
      { destruct (within m x g) eqn:E2; [| reflexivity]. exfalso.
        destruct (comparable_within m x kk g T Fx E E2) as [H | H]; congruence. }
      rewrite Hg. destruct (within m1 x g) eqn:E1; [| reflexivity].
      assert (Fx1 : found m1 x) by (unfold found; rewrite Fm1; destruct (same_path n x) eqn:E3; [discriminate |];
                                     destruct (find_group m x) eqn:Ex; [discriminate | exfalso; exact (Fx Ex)]).
      destruct (In1 x Fx1 E1) as [_ H]. congruence.
    - unfold within. rewrite (Ch x Fx (or_intror E)). reflexivity. }
  assert (Wk1 : within m1 kk g = false) by (rewrite Wg1; assumption).
  assert (OnF : forall x, In x (chain m g) -> found m x /\ within m x kk = false).
  { intros x Hx. assert (Fx : found m x) by (apply (chain_found m g x T Fg Hx)). split; [exact Fx |].
    destruct (within m x kk) eqn:E; [| reflexivity]. exfalso. apply within_iff in Hx.
    rewrite (within_trans m g x kk T Fg Hx E) in Ogk. discriminate. }
  assert (Same : forall x, found m x -> within m x kk = false -> find_group m1 x = find_group m x).
  { intros x Fx Ox. rewrite Fm1. destruct (same_path n x) eqn:E; [apply same_path_true in E; symmetry in E; contradiction (Nfn x Fx E) |].
    destruct (find_group m x) as [hx |] eqn:Ex; [| reflexivity]. simpl. f_equal. apply reup_same.
    assert (Nxk : x <> kk) by (intro E'; subst x; rewrite within_refl in Ox; discriminate).
    pose proof (UpNot x Fx Nxk Ox) as Ne. unfold up_of in Ne. rewrite Ex in Ne. exact Ne. }
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]]]]].
  - intros x Fx Hx. apply Same; [exact Fx | apply NotK; [exact Fx | apply (within_trans m x g F T Fx Hx GF)]].
  - intros x Fx Hx. exact (In1 x Fx Hx).
  - intros x Hx. destruct (OnF x Hx) as [Fx Ox]. unfold up_of, kind_of, found. rewrite (Same x Fx Ox). unfold found in Fx.
    destruct (find_group m x); [split; [reflexivity | split; [reflexivity | discriminate]] | contradiction].
  - assert (Eo : within m1 (group_of (opened_task t body)) g = false) by exact Nwn.
    rewrite Ot. cbn [filter]. rewrite Eo. rewrite filter_map_swap.
    rewrite (filter_ext_in _ (fun w => within m (group_of w) g)).
    + rewrite map_id_in.
      * pose proof (without_perm (tasks m) i t Hi) as P. apply (Permutation_filter (fun w => within m (group_of w) g)) in P.
        simpl in P. fold kk in P. rewrite Okg in P. apply Permutation_sym. exact P.
      * intros w Hw. apply filter_In in Hw as [_ Hw]. apply rehome_task_same. intro E. rewrite E in Hw. congruence.
    + intros w Hw. unfold rehome_task, into. simpl. destruct (same_path (group_of w) kk) eqn:E; [rewrite Nwn; apply same_path_true in E; rewrite E; symmetry; exact Okg |].
      apply Wg1. apply (tasks_in m w W). eapply in_without_in. exact Hw.
  - rewrite Oi. rewrite filter_map_swap.
    match goal with |- Permutation (map ?f (filter ?p (items m))) _ => rewrite (filter_ext_in p (fun e => within m (fst (fst e)) g)) end.
    + rewrite map_id_in; [apply Permutation_refl |]. intros [[h0 s0] t0] He. apply filter_In in He as [He Hg0]. simpl in Hg0.
      unfold rehome_item, into. destruct (same_path h0 kk) eqn:E; [apply same_path_true in E; subst h0; congruence |].
      pose proof (Sh _ He) as Eg0. simpl in Eg0. rewrite rehome_task_same; [reflexivity |]. rewrite <- Eg0. intro E'.
      rewrite E', same_path_refl in E. discriminate.
    + intros [[h0 s0] t0] He. unfold rehome_item, into. simpl. destruct (same_path h0 kk) eqn:E.
      * apply same_path_true in E. subst h0. rewrite Okg. exact Nwn.
      * apply Wg1. apply G in He. exact (proj1 He).
  - intros x f Hx _. destruct (OnF x Hx) as [Fx Ox]. unfold layer_of. rewrite (Same x Fx Ox). reflexivity.
  - intros x f c Hx _ _. destruct (OnF x Hx) as [Fx Ox]. unfold made_of. rewrite (Same x Fx Ox). reflexivity.
  - intros b E. unfold gone. rewrite Ov. exact E.
  - intros f b n0 _ _. unfold gone. rewrite Ov. reflexivity.
  - rewrite Ow. cbn [filter]. unfold trial_waiter at 1. simpl fst.
    replace (strictly m1 (advance (place_of t)) g) with false by (unfold strictly; fold n; rewrite Nwn; reflexivity).
    rewrite filter_map_swap.
    match goal with |- Permutation (map ?f (filter ?p (awaiting m))) _ => rewrite (filter_ext_in p (fun e => strictly m (fst (fst e)) g)) end.
    + rewrite map_id_in; [apply Permutation_refl |]. intros [[a0 k0] t0] He. apply filter_In in He as [He Pe]. simpl in Pe.
      unfold rehome_waiter. rewrite rehome_task_same; [reflexivity |].
      assert (Fa : found m a0) by (apply (Wl _ He)).
      apply strictly_iff in Pe as [Pa Nag]. destruct (find_group m a0) as [ha |] eqn:Ea; [| contradiction].
      rewrite (Wp a0 k0 t0 ha He Ea). intro E. apply not_true_iff_false in Okg. apply Okg.
      pose proof (within_up_of m a0 g T Fa Pa Nag) as Wu. fold kk. rewrite <- E. unfold up_of in Wu. rewrite Ea in Wu. exact Wu.
    + intros [[a0 k0] t0] He. simpl. assert (Fa : found m a0) by (apply (Wl _ He)). unfold strictly. rewrite (Wg1 a0 Fa). reflexivity.
  - destruct Oa as [sv Oa]. rewrite Oa. cbn [filter trial_of].
    replace (strictly m1 n g) with false by (unfold strictly; rewrite Nwn; reflexivity).
    match goal with |- Permutation (filter ?p (aside m)) _ => rewrite (filter_ext_in p (fun e => strictly m (trial_of e) g)) end;
      [apply Permutation_refl |].
    intros e He. pose proof W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [Al _] & _).
    assert (Fe : found m (trial_of e)) by (destruct (Al e He) as (h & Eh & _); unfold found; rewrite Eh; discriminate).
    unfold strictly. rewrite (Wg1 _ Fe). reflexivity.
  - assert (Ws : forall x a, found m x -> within m x F = true -> within m1 x a = within m x a).
    { intros x a Fx Hx. unfold within. rewrite (Ch x Fx (or_intror (NotK x Fx Hx))). reflexivity. }
    intros r0 f Hr Rf. apply (made_inside_kept m m1 g F r0 f W W1 Tr Tr1); [| exact Fg | apply home_in | exact Hr | | | exact Ws | exact Rf].
    + intros b E. unfold gone. rewrite Ov. exact E.
    + intros h Hin Hw. assert (Fh : found m (gid h)) by (apply group_found; assumption).
      assert (E : find_group m (gid h) = Some h) by (apply find_group_in; assumption).
      rewrite <- (Same (gid h) Fh (NotK _ Fh Hw)) in E. apply find_group_some in E. apply E.
    + intros h Hin Hw. try (change (home m g) with F in Hw).
      assert (E1 : find_group m1 (gid h) = Some h) by (apply find_group_in; assumption).
      pose proof E1 as E1'. rewrite Fm1 in E1'.
      assert (FF : found m F) by (apply (chain_found m g F T Fg); apply home_in).
      destruct (same_path n (gid h)) eqn:En.
      * exfalso. injection E1' as Eh. rewrite <- Eh in Hw. cbn [gid] in Hw.
        assert (Wn : within m1 n F = true) by exact Hw.
        rewrite (within_step m1 n F T1) in Wn; [| unfold found; rewrite Fm1, same_path_refl; discriminate | ].
        2: { intro E0. apply (Nfn [] (proj1 T)). exact (eq_sym E0). }
        unfold up_of in Wn. rewrite Fm1, same_path_refl in Wn. cbn [up] in Wn.
        apply orb_true_iff in Wn as [Wn | Wn].
        -- apply same_path_true in Wn. apply (Nfn F FF). exact Wn.
        -- pose proof (open_within m i t body k kk F T T1 Nm1 Fk Nk FF Fk) as Ow0. fold m1 in Ow0. rewrite Ow0 in Wn. congruence.
      * destruct (find_group m (gid h)) as [h0 |] eqn:Eh0; [| discriminate]. injection E1' as Eh.
        assert (Fh : found m (gid h)) by (unfold found; rewrite Eh0; discriminate).
        assert (Hw0 : within m (gid h) F = true).
        { pose proof (open_within m i t body k (gid h) F T T1 Nm1 Fk Nk FF Fh) as Ow0. fold m1 in Ow0. rewrite <- Ow0. exact Hw. }
        rewrite (Same (gid h) Fh (NotK _ Fh Hw0)), Eh0 in E1. injection E1 as <-.
        apply find_group_some in Eh0 as [Hin0 _]. split; [exact Hin0 | exact Hw0].
Qed.

(* ------------------------------------------------------------ the log is read by no step *)

(* A group refused as stuck logs what its tasks waited on; nothing a step
   reads is the log, so what holds of a machine holds of it with another
   log. *)
Lemma said_chain m s x : chain (with_said m s) x = chain m x.
Proof. apply chain_ups; [reflexivity | intro; reflexivity]. Qed.

Lemma said_within m s x a : within (with_said m s) x a = within m x a.
Proof. unfold within. rewrite said_chain. reflexivity. Qed.

Lemma said_tree m s : tree m -> tree (with_said m s).
Proof. intros (A & B & C & D). split; [exact A |]. split; [exact B |]. split; [exact C |]. intros h Hh. rewrite said_chain. exact (D h Hh). Qed.

Lemma said_consistent m s : consistent improve m -> consistent improve (with_said m s).
Proof. intros C g f. rewrite said_chain, (upto_round_kinds m (with_said m s)) by reflexivity. exact (C g f). Qed.

Lemma said_wf m s : wf improve m -> wf improve (with_said m s).
Proof.
  intros (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17).
  exact (conj (said_tree m s A1) (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A7 (conj A8 (conj A9 (conj A10
          (conj A11 (conj A12 (conj A13 (conj A14 (conj A15 (conj A16 (said_consistent m s A17))))))))))))))))).
Qed.

Lemma said_made_inside m s r f : made_inside (with_said m s) r f = made_inside m r f.
Proof. unfold made_inside. destruct (fact_of_code f); apply existsb_ext_in; intros h _; rewrite said_within; reflexivity. Qed.

Lemma said_round_around m s h : round_around (with_said m s) h = round_around m h.
Proof. unfold round_around. rewrite said_chain. reflexivity. Qed.

Lemma said_visible m s g f : visible (with_said m s) g f = visible m g f.
Proof.
  unfold visible. rewrite said_chain. apply filter_ext_in. intros x _. rewrite said_round_around.
  destruct (round_around m x); [apply said_made_inside | reflexivity].
Qed.

Lemma said_reads_join m s : reads_join improve m -> reads_join improve (with_said m s).
Proof. intros J g f. unfold reads_join in J. rewrite said_visible. exact (J g f). Qed.

Lemma said_sees m s : sees m -> sees (with_said m s).
Proof.
  intros (J & I & Ub & R & Mk). split; [apply said_reads_join; exact J | split; [exact I | split; [exact Ub | split; [exact R |]]]].
  intros h f v r Hin E Er Mi. rewrite said_round_around in Er. rewrite said_made_inside in Mi.
  rewrite said_chain. rewrite <- (Mk h f v r Hin E Er Mi). apply existsb_ext_in. intros x _. rewrite said_within. reflexivity.
Qed.

Lemma said_frame_of m s g : frame_of (with_said m s) g = frame_of m g.
Proof. unfold frame_of. rewrite said_chain. reflexivity. Qed.

Lemma said_layers_home m s : layers_home m -> layers_home (with_said m s).
Proof. intros L h f v Hh Nh Hv. rewrite said_frame_of, said_made_inside. exact (L h f v Hh Nh Hv). Qed.

Lemma said_tries m s : tries m -> tries (with_said m s).
Proof.
  intros (A & B & C). split; [exact A | split; [exact B |]]. intros h b Hh Kh.
  destruct (C h b Hh Kh) as (hb & q & H1 & H2 & H3 & H4). exists hb, q. rewrite said_within. auto.
Qed.

Lemma said_ended m s c w r :
  asides_fresh m ->
  tasks (ended (with_said m s) c w r) = tasks (ended m c w r) /\ groups (ended (with_said m s) c w r) = groups (ended m c w r) /\
  awaiting (ended (with_said m s) c w r) = awaiting (ended m c w r) /\ items (ended (with_said m s) c w r) = items (ended m c w r) /\
  aside (ended (with_said m s) c w r) = aside (ended m c w r) /\ verdicts (ended (with_said m s) c w r) = verdicts (ended m c w r).
Proof.
  intro A. destruct (drop_fields (with_said m s) c w r A) as (A1 & A2 & A3 & A4 & A5 & A6).
  destruct (drop_fields m c w r A) as (B1 & B2 & B3 & B4 & B5 & B6).
  rewrite A1, A2, A3, A4, A5, A6, B1, B2, B3, B4, B5, B6.
  assert (N : forall x, notin (with_said m s) c x = notin m c x) by (intro x; unfold notin; rewrite said_within; reflexivity).
  split; [f_equal; f_equal; apply filter_ext; intro; rewrite N; reflexivity |].
  split; [f_equal; apply filter_ext; intro; rewrite N; reflexivity |].
  split; [f_equal; f_equal; apply filter_ext; intro; rewrite N; reflexivity |].
  split; [f_equal; apply filter_ext; intro; rewrite N; reflexivity |].
  split; [f_equal; apply filter_ext; intro; rewrite N; reflexivity | reflexivity].
Qed.

Lemma said_gives_back_inside m s : asides_fresh m -> gives_back_inside m -> gives_back_inside (with_said m s).
Proof.
  intros A G x ts gs ws its xs H. cbv zeta.
  assert (E : forall y a, within (drop (with_said m s) x None) y a = within (drop m x None) y a).
  { intros y a. unfold within, drop. f_equal. apply chain_ups.
    - rewrite (proj1 (proj2 (said_ended m s x None (Refused taken_back) A))). reflexivity.
    - intro z. unfold up_of, find_group. rewrite (proj1 (proj2 (said_ended m s x None (Refused taken_back) A))). reflexivity. }
  destruct (G x ts gs ws its xs H) as (G1 & G2 & G3 & G4 & G5). cbv zeta in G1, G2, G3, G4, G5.
  change (up_of (with_said m s) x) with (up_of m x).
  split; [intros h Hh; rewrite E; exact (G1 h Hh) | split; [intros t Ht; rewrite E; exact (G2 t Ht) | split; [| split]]].
  - intros e He. rewrite !E. exact (G3 e He).
  - intros e He. rewrite !E. exact (G4 e He).
  - intros e He. rewrite !E. exact (G5 e He).
Qed.

Lemma with_said_back m s : with_said (with_said m s) (said m) = m.
Proof. destruct m; reflexivity. Qed.

Lemma said_grown m s m' g : grown m m' g -> grown (with_said m s) m' g.
Proof.
  intros (T & F & J & J' & Ck & Lk & Mk & Mn & Rk & Gk).
  split; [apply said_tree; exact T |]. split; [exact F |]. split; [apply said_reads_join; assumption |]. split; [exact J' |].
  split; [intros x Hx; rewrite said_chain in Hx |- *; exact (Ck x Hx) |].
  split; [intros x c v Hx; rewrite said_chain in Hx; exact (Lk x c v Hx) |].
  split; [intros x c Hx; rewrite said_chain in Hx; exact (Mk x c Hx) |].
  split; [intros x c Hx Hc; rewrite said_chain in Hx; destruct (Mn x c Hx Hc) as [H | [H1 H2]]; [left; exact H | right; split; [exact H1 |]];
          intros y Hy; rewrite said_chain in Hy; exact (H2 y Hy) |].
  split; [intros y f v r Hy E Er Mi; rewrite said_chain in Hy; rewrite said_round_around in Er; rewrite said_made_inside in Mi;
          exact (Rk y f v r Hy E Er Mi) | exact Gk].
Qed.

Lemma grown_unsaid m s m' g : grown (with_said m s) m' g -> grown m m' g.
Proof. intros G. rewrite <- (with_said_back m s). apply said_grown. exact G. Qed.

(* ------------------------------------------------------------ a task after a group's step outside it *)

(* After a trial opened, an item chosen, or a group kept, all of it
   inside [g] or at the group around: a task outside [g] reads its way
   out as it was, but grown. *)
(* What reads see depends only on the groups. *)
Lemma groups_made_inside m m1 x f : groups m1 = groups m -> made_inside m1 x f = made_inside m x f.
Proof.
  intro E. assert (Fg : forall x, find_group m1 x = find_group m x) by (intro y; unfold find_group; rewrite E; reflexivity).
  assert (Cs : forall x, chain m1 x = chain m x).
  { intro y. apply chain_ups; [rewrite E; reflexivity | intro z; unfold up_of; rewrite Fg; reflexivity]. }
  unfold made_inside. rewrite E. destruct (fact_of_code f); apply existsb_ext_in; intros h _; unfold within; rewrite Cs; reflexivity.
Qed.

Lemma groups_visible m m1 g f : groups m1 = groups m -> visible m1 g f = visible m g f.
Proof.
  intro E. assert (Fg : forall x, find_group m1 x = find_group m x) by (intro x; unfold find_group; rewrite E; reflexivity).
  assert (Cs : forall x, chain m1 x = chain m x).
  { intro x. apply chain_ups; [rewrite E; reflexivity | intro y; unfold up_of; rewrite Fg; reflexivity]. }
  assert (Ws : forall x a, within m1 x a = within m x a) by (intros x a; unfold within; rewrite Cs; reflexivity).
  unfold visible. rewrite Cs. apply filter_ext_in. intros y _.
  assert (Ra : round_around m1 y = round_around m y).
  { unfold round_around. rewrite Cs. apply find_ext_in. intros z _. unfold is_round, kind_of. rewrite Fg. reflexivity. }
  rewrite Ra. destruct (round_around m y) as [r |]; [| reflexivity].
  unfold made_inside. rewrite E. destruct (fact_of_code f); apply existsb_ext_in; intros h _; rewrite Ws; reflexivity.
Qed.

Lemma grown_choose m j (e : item) x :
  reads_join improve m -> tree m -> found m x ->
  grown m (with_items (with_tasks m (snd e :: tasks m)) (without j (items m))) x.
Proof.
  intros J T Fx. assert (Cs : forall y, chain (with_items (with_tasks m (snd e :: tasks m)) (without j (items m))) y = chain m y)
    by (intro y; apply chain_ups; [reflexivity | intro; reflexivity]).
  split; [exact T |]. split; [exact Fx |]. split; [exact J |].
  split; [intros g f; unfold reads_join in J; rewrite (groups_visible m) by reflexivity; exact (J g f) |].
  split; [intros y1 _; split; [apply Cs | reflexivity] |].
  split; [intros y2 c v _ E; exists v; split; [exact E | apply up_refl; exact laws] |].
  split; [intros y3 c _ H; exact H |].
  split; [intros y4 c _ H; left; exact H |].
  split; [intros y5 f v r _ _ _ H; rewrite (groups_made_inside m) by reflexivity; exact H | intros b E; exact E].
Qed.

(* Outside a group kept, every group is as it was, but the group around
   it; and every way out not through it is as it was. *)
Lemma keep_outside_joined m k v hk hu :
  keepable m -> (forall f w, find (layer hk) f = Some w -> joins_well m (up hk) hu f w) ->
  tree (keep m k v) -> find_group m k = Some hk -> k <> [] -> find_group m (up hk) = Some hu ->
  (forall y, found m y -> within m y k = false -> y <> up hk -> find_group (keep m k v) y = find_group m y) /\
  (forall y, found m y -> within m y k = false -> chain (keep m k v) y = chain m y) /\
  (forall y, found m y -> within m y k = false -> kind_of (keep m k v) y = kind_of m y).
Proof.
  intros Kp U T1 Ek Nk Eu'. pose proof Kp as (T & Nm & _).
  pose proof Ek as Ek'. apply find_group_some in Ek' as [Hink Gk].
  assert (Fk : found m k) by (unfold found; congruence).
  assert (Eu : up_of m k = up hk) by (unfold up_of; rewrite Ek; reflexivity).
  assert (Fu : found m (up hk)) by (unfold found; congruence).
  assert (Ouk : within m (up hk) k = false) by (rewrite <- Eu; apply up_not_within; assumption).
  destruct (keep_fields_joined m k v hk hu Kp U Ek Nk Eu') as (_ & _ & _ & _ & _ & L0 & _ & Kf).
  assert (Kf1 : forall x, found m x -> within m x k = false -> x <> up hk -> find_group (keep m k v) x = find_group m x).
  { intros x Fx Ox Nu. rewrite Kf.
    assert (Nxk : x <> k) by (intro E; subst x; rewrite within_refl in Ox; discriminate).
    destruct (same_path x k) eqn:E1; [apply same_path_true in E1; contradiction |].
    destruct (same_path x (up hk)) eqn:E2; [apply same_path_true in E2; contradiction |].
    destruct (find_group m x) as [hx |] eqn:Ex; [| reflexivity]. simpl. f_equal. apply reup_same.
    intro E. assert (Wxk : within m x k = true).
    { destruct (list_eq_dec Nat.eq_dec x []) as [E0 | N0].
      - exfalso. apply Nk. pose proof T as (_ & Ru & _). unfold up_of in Ru. rewrite <- E0, Ex in Ru. congruence.
      - rewrite (within_step m x k T Fx N0). unfold up_of. rewrite Ex, E, within_refl, orb_true_r. reflexivity. }
    congruence. }
  assert (Ups : forall y, found m y -> within m y k = false -> found (keep m k v) y /\ up_of (keep m k v) y = up_of m y /\
                                                              kind_of (keep m k v) y = kind_of m y).
  { intros y Fy Oy. destruct (list_eq_dec Nat.eq_dec y (up hk)) as [-> | Ny].
    - unfold found, up_of, kind_of. rewrite Kf. destruct (same_path (up hk) k) eqn:E1; [apply same_path_true in E1; rewrite E1, within_refl in Ouk; discriminate |].
      rewrite same_path_refl, Eu'. split; [discriminate | split; reflexivity].
    - unfold found, up_of, kind_of. rewrite (Kf1 y Fy Oy Ny). split; [exact Fy | split; reflexivity]. }
  split; [exact Kf1 |]. split.
  - intros x Fx Ox. apply chain_same; [exact T | exact T1 | exact Fx |]. intros y Hy.
    assert (Fy : found m y) by (apply (chain_found m x y T Fx Hy)).
    assert (Oy : within m y k = false).
    { destruct (within m y k) eqn:E; [| reflexivity].
      rewrite (within_trans m x y k T Fx (proj2 (within_iff m x y) Hy) E) in Ox. discriminate. }
    destruct (Ups y Fy Oy) as (A & B & _). split; [exact B | exact A].
  - intros y Fy Oy. apply (Ups y Fy Oy).
Qed.

Lemma keep_outside m k v hk hu :
  keepable m -> no_round (kind hk) -> tree (keep m k v) -> find_group m k = Some hk -> k <> [] -> find_group m (up hk) = Some hu ->
  (forall y, found m y -> within m y k = false -> y <> up hk -> find_group (keep m k v) y = find_group m y) /\
  (forall y, found m y -> within m y k = false -> chain (keep m k v) y = chain m y) /\
  (forall y, found m y -> within m y k = false -> kind_of (keep m k v) y = kind_of m y).
Proof.
  intros Kp U T1 Ek Nk Eu'. apply (keep_outside_joined m k v hk hu Kp); try assumption.
  intros f w Hw. apply (keep_joins_well m k hk hu f w Kp U Ek Nk Eu' Hw).
Qed.

(* Outside a round started again, every group is as it was, and so is
   every way out. *)
Lemma again_outside m g q key y st :
  let m1 := again m g q key y st in
  tree m -> tree m1 -> g <> [] ->
  (forall x, found m x -> within m x g = false -> find_group m1 x = find_group m x) /\
  (forall x, found m x -> within m x g = false -> chain m1 x = chain m x).
Proof.
  intros m1 T T1 Ng.
  assert (Fx1 : forall x, within m x g = false -> find_group m1 x = find_group m x).
  { intros x Ox. unfold m1, again, find_group. cbn [groups List.find gid]. unfold cleared. cbn [groups].
    destruct (same_path g x) eqn:E; [apply same_path_true in E; subst x; rewrite within_refl in Ox; discriminate |].
    rewrite (find_group_filter_gid (groups m) (fun z => within m z g) x), Ox. reflexivity. }
  split; [intros x _ Ox; apply Fx1; exact Ox |].
  intros x Fx Ox. apply chain_same; [exact T | exact T1 | exact Fx |]. intros z Hz.
  assert (Oz : within m z g = false).
  { destruct (within m z g) eqn:E; [| reflexivity]. rewrite (within_trans m x z g T Fx (proj2 (within_iff m x z) Hz) E) in Ox. discriminate. }
  pose proof (chain_found m x z T Fx Hz) as Fz. unfold up_of, found in *. rewrite (Fx1 z Oz).
  destruct (find_group m z); [split; [reflexivity | discriminate] | contradiction].
Qed.

Definition begun_task g key y (st : task) :=
  Task (prog_of st) (stack st) (scope_of st) (forces_of st) ((key, Some y) :: tl (open_of st)) g (place_of st) (stage_of st).

(* What a round started again holds: its new start and group, and all of
   the machine but what was inside it, its waiter kept. *)
Lemma again_fields m g q key y st :
  let m1 := again m g q key y st in
  tasks m1 = begun_task g key y st :: filter (fun t => notin m g (group_of t)) (tasks m) /\
  groups m1 = Group g (up_of m g) (Round q key y (begun_task g key y st)) [] [] None [] [] :: filter (fun h => notin m g (gid h)) (groups m) /\
  awaiting m1 = filter (fun e => same_path (fst (fst e)) g || notin m g (group_of (snd e))) (awaiting m) /\
  items m1 = filter (fun e => notin m g (fst (fst e))) (items m) /\
  aside m1 = filter (fun e => notin m g (trial_of e)) (aside m) /\
  verdicts m1 = verdicts m.
Proof. repeat split; reflexivity. Qed.

(* After a round started again, what is outside it reads as before, and so
   does the round itself on its way out. *)
Lemma again_within m g q key y st x a :
  tree m -> tree (again m g q key y st) -> found m g -> g <> [] -> found m x -> (x = g \/ within m x g = false) ->
  within (again m g q key y st) x a = within m x a.
Proof.
  intros T T1 Fg Ng Fx Hx. destruct (again_outside m g q key y st T T1 Ng) as (Sm & Ch).
  destruct Hx as [-> | Ox]; [| unfold within; rewrite (Ch x Fx Ox); reflexivity].
  assert (Cg : chain (again m g q key y st) g = chain m g).
  { apply chain_same; [exact T | exact T1 | exact Fg |]. intros z Hz.
    destruct (list_eq_dec Nat.eq_dec z g) as [-> | Nz].
    - assert (E1 : find_group (again m g q key y st) g = Some (Group g (up_of m g) (Round q key y (begun_task g key y st)) [] [] None [] [])).
      { unfold again, find_group at 1. cbn [groups List.find gid]. rewrite same_path_refl. reflexivity. }
      unfold up_of at 1. rewrite E1. split; [reflexivity | discriminate].
    - assert (Fz : found m z) by (apply (chain_found m g z T Fg Hz)).
      assert (Oz : within m z g = false).
      { destruct (within m z g) eqn:E; [| reflexivity]. exfalso. apply Nz.
        apply (within_antisym m z g T Fz E). apply within_iff. exact Hz. }
      unfold up_of. rewrite (Sm z Fz Oz). unfold found in Fz. destruct (find_group m z); [split; [reflexivity | discriminate] | contradiction]. }
  unfold within. rewrite Cg. reflexivity.
Qed.

(* What a round's read sees stands on a maker on the way out; where that
   way is kept, so is what it sees. *)
Lemma makers_survive m m1 x :
  inner_makers_on_way m -> tree m -> found m x ->
  (forall z, In z (chain m x) -> find_group m1 z = find_group m z /\ chain m1 z = chain m z) ->
  forall y f v r, In y (chain m x) -> find (layer_of m y) f = Some v -> round_around m y = Some r ->
  made_inside m r f = true -> made_inside m1 r f = true.
Proof.
  intros Im T Fx Same y f v r Hy E Er Mi. pose proof (chain_found m x y T Fx Hy) as Fy.
  unfold layer_of in E. destruct (find_group m y) as [hy |] eqn:Ey; [| discriminate].
  pose proof Ey as Ey'. apply find_group_some in Ey' as [Iny Gy].
  pose proof (Im hy f v r Iny E ltac:(rewrite Gy; exact Er) Mi) as Mk. rewrite Gy in Mk.
  apply existsb_exists in Mk as [z [Hz Mz]]. apply andb_true_iff in Mz as [Wz Mz].
  assert (Hzx : In z (chain m x)) by (destruct (chain_suffix m x y T Fx Hy) as [p Ep]; rewrite Ep; apply in_or_app; right; exact Hz).
  destruct (Same z Hzx) as [Fz Cz]. destruct (find_group m z) as [hz |] eqn:Ez; [| discriminate].
  apply (made_inside_of_maker m1 r z hz f); [rewrite Fz; reflexivity | unfold within; rewrite Cz; exact Wz | exact Mz].
Qed.

Lemma grown_open m i t body k x :
  let m1 := attempted m i t body k Trial in
  inner_makers_on_way m -> reads_join improve m -> reads_join improve m1 -> tree m -> tree m1 -> names_once m1 ->
  found m (group_of t) -> group_of t <> [] -> found m x -> within m x (group_of t) = false -> grown m m1 x.
Proof.
  intros m1 U J J1 T T1 N1 Fk Nk Fx Ox.
  destruct (open_outside m i t body k T T1 N1 Fk Nk) as (Sm & Ch & _). fold m1 in Sm, Ch.
  assert (OnX : forall y, In y (chain m x) -> found m y /\ within m y (group_of t) = false).
  { intros y Hy. assert (Fy : found m y) by (apply (chain_found m x y T Fx Hy)). split; [exact Fy |].
    destruct (within m y (group_of t)) eqn:E; [| reflexivity].
    rewrite (within_trans m x y _ T Fx (proj2 (within_iff m x y) Hy) E) in Ox. discriminate. }
  split; [exact T |]. split; [exact Fx |]. split; [exact J |]. split; [exact J1 |].
  split; [intros y Hy; destruct (OnX y Hy) as [Fy Oy]; split; [apply Ch; [exact Fy | right; exact Oy] | unfold kind_of; rewrite (Sm y Fy Oy); reflexivity] |].
  split; [intros y c v Hy E; destruct (OnX y Hy) as [Fy Oy]; exists v; split; [unfold layer_of; rewrite (Sm y Fy Oy); exact E | apply up_refl; exact laws] |].
  split; [intros y c Hy H; destruct (OnX y Hy) as [Fy Oy]; unfold made_of; rewrite (Sm y Fy Oy); exact H |].
  split; [intros y c Hy H; destruct (OnX y Hy) as [Fy Oy]; left; unfold made_of in H; rewrite (Sm y Fy Oy) in H; exact H |].
  split; [apply (makers_survive m m1 x U T Fx); intros z Hz; destruct (OnX z Hz) as [Fz Oz]; split; [apply Sm; assumption | apply Ch; [exact Fz | right; exact Oz]] |].
  intros b E. unfold gone, m1. rewrite (proj2 (proj2 (proj2 (proj2 (proj2 (open_fields m i t body k)))))). exact E.
Qed.

Lemma grown_again m g q key y st x :
  let m1 := again m g q key y st in
  inner_makers_on_way m -> reads_join improve m -> reads_join improve m1 -> tree m -> tree m1 ->
  g <> [] -> found m x -> within m x g = false -> grown m m1 x.
Proof.
  intros m1 Im J J1 T T1 Ng Fx Ox.
  destruct (again_outside m g q key y st T T1 Ng) as (Sm & Ch). fold m1 in Sm, Ch.
  assert (OnX : forall z, In z (chain m x) -> found m z /\ within m z g = false).
  { intros z Hz. assert (Fz : found m z) by (apply (chain_found m x z T Fx Hz)). split; [exact Fz |].
    destruct (within m z g) eqn:E; [| reflexivity].
    rewrite (within_trans m x z _ T Fx (proj2 (within_iff m x z) Hz) E) in Ox. discriminate. }
  split; [exact T |]. split; [exact Fx |]. split; [exact J |]. split; [exact J1 |].
  split; [intros z Hz; destruct (OnX z Hz) as [Fz Oz]; split; [apply Ch; assumption | unfold kind_of; rewrite (Sm z Fz Oz); reflexivity] |].
  split; [intros z c v Hz E; destruct (OnX z Hz) as [Fz Oz]; exists v; split; [unfold layer_of; rewrite (Sm z Fz Oz); exact E | apply up_refl; exact laws] |].
  split; [intros z c Hz H; destruct (OnX z Hz) as [Fz Oz]; unfold made_of; rewrite (Sm z Fz Oz); exact H |].
  split; [intros z c Hz H; destruct (OnX z Hz) as [Fz Oz]; left; unfold made_of in H; rewrite (Sm z Fz Oz) in H; exact H |].
  split; [apply (makers_survive m m1 x Im T Fx); intros z Hz; destruct (OnX z Hz) as [Fz Oz]; split; [apply Sm; assumption | apply Ch; assumption] |].
  intros b E. exact E.
Qed.

(* A group kept, a trial or a round: what a group apart from it reads
   only grew, the layer around taking the kept one's whole. *)
Lemma grown_kept_as m K g h hu v a ts y0 :
  wf improve m -> tries m -> inner_makers_on_way m -> reads_join improve m -> reads_join improve K ->
  find_group m g = Some h -> g <> [] -> find_group m (up h) = Some hu ->
  kept_as m K g h hu v a ts ->
  (forall y, found m y -> within m y g = false -> y <> up h -> find_group K y = find_group m y) ->
  (forall y, found m y -> within m y g = false -> chain K y = chain m y) ->
  (forall y, found m y -> within m y g = false -> kind_of K y = kind_of m y) ->
  (forall c w w', find (layer hu) c = Some w -> find (layer h) c = Some w' -> improve c w w' <> None) ->
  found m y0 -> within m y0 g = false -> grown m K y0.
Proof.
  intros W Tr Im J J1 Ek Nk Eu' KA Sm Ch Kd Jw0 Fx Ox. set (m1 := K) in *.
  pose proof W as (T & Nm & One & _).
  pose proof Ek as Ek'. apply find_group_some in Ek' as [Hink Gk].
  assert (Fk : found m g) by (unfold found; congruence).
  assert (Eu : up_of m g = up h) by (unfold up_of; rewrite Ek; reflexivity).
  destruct KA as (_ & _ & _ & _ & Kv & L & FL & Kf).
  assert (Fh : find_group m1 (up h) = Some (Group (gid hu) (up hu) (kind hu) L (made h ++ made hu) (main hu) (ends hu) (frozen hu))).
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
      destruct (find (layer h) c) as [w' |] eqn:Ew'; [| exists w; split; [reflexivity | apply (up_refl improve laws)]].
      pose proof (Jw0 c w w' E Ew') as Jw.
      destruct (improve c w w') as [z |] eqn:Ez; [| contradiction]. exists z. split; [reflexivity |].
      apply (proj1 (join_upper improve laws c w w' z Ez)).
    - exists w. split; [unfold layer_of; rewrite (Sm y Fy Oy Ny); exact E | apply (up_refl improve laws)]. }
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

Lemma grown_keep m k v x :
  let m1 := keep m k v in
  wf improve m -> no_round (kind_of m k) -> inner_makers_on_way m -> reads_join improve m -> reads_join improve m1 -> tree m1 -> tries m ->
  found m k -> k <> [] -> found m x -> within m x k = false -> grown m m1 x.
Proof.
  intros m1 W U0 Im J J1 T1 Tr Fk Nk Fx Ox. pose proof W as (T & _).
  destruct (find_group m k) as [hk |] eqn:Ek; [| contradiction].
  assert (Eu : up_of m k = up hk) by (unfold up_of; rewrite Ek; reflexivity).
  assert (Fu : found m (up hk)) by (rewrite <- Eu; apply found_up; assumption).
  destruct (find_group m (up hk)) as [hu |] eqn:Eu'; [| contradiction].
  pose proof (wf_keepable m W) as Kp.
  assert (U : no_round (kind hk)) by (unfold kind_of in U0; rewrite Ek in U0; exact U0).
  destruct (keep_outside m k v hk hu Kp U T1 Ek Nk Eu') as (Sm & Ch & Kd). fold m1 in Sm, Ch, Kd.
  apply (grown_kept_as m m1 k hk hu v (keep_at hk) (tasks m) x W Tr Im J J1 Ek Nk Eu' (keep_fields m k v hk hu Kp U Ek Nk Eu') Sm Ch Kd);
    [intros c w w'; apply (keep_joins_layers m k hk hu c w w' Kp U Ek Nk Eu') | exact Fx | exact Ox].
Qed.

Lemma said_relevant m s F f : relevant (with_said m s) F f = relevant m F f.
Proof. unfold relevant. rewrite said_made_inside. reflexivity. Qed.

Lemma said_home m s g : home (with_said m s) g = home m g.
Proof. unfold home. rewrite said_frame_of. reflexivity. Qed.

Lemma said_tries_back m s : tries (with_said m s) -> tries m.
Proof.
  intros (A & B & C). split; [exact A | split; [exact B |]]. intros h b Hh Kh.
  destruct (C h b Hh Kh) as (hb & q & H1 & H2 & H3 & H4). exists hb, q. rewrite said_within in H4. auto.
Qed.

Lemma said_kept_for m s x g : kept_for (with_said m s) x g -> kept_for m x g.
Proof.
  unfold kept_for. cbv zeta. rewrite !said_home.
  intros (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12).
  split; [intros y Fy Hy; rewrite <- said_within with (s := s) in Hy; exact (K1 y Fy Hy) |].
  split; [intros y Fy Hy; destruct (K2 y Fy Hy) as [A B]; rewrite said_within in B; exact (conj A B) |].
  split; [intros y Hy; rewrite <- (said_chain m s) in Hy; exact (K3 y Hy) |].
  split; [rewrite (filter_ext (fun t => within (with_said m s) (group_of t) g) (fun t => within m (group_of t) g)) in K4
            by (intro; apply said_within); exact K4 |].
  split; [rewrite (filter_ext (fun e => within (with_said m s) (fst (fst e)) g) (fun e => within m (fst (fst e)) g)) in K5
            by (intro; apply said_within); exact K5 |].
  split; [intros y f Hy Rf; rewrite <- (said_chain m s) in Hy; rewrite <- (said_relevant m s) in Rf; exact (K6 y f Hy Rf) |].
  split; [intros y f c Hy Ec Mi; rewrite <- (said_chain m s) in Hy; rewrite <- (said_made_inside m s) in Mi; exact (K7 y f c Hy Ec Mi) |].
  split; [exact K8 |]. split; [intros f b n Ef Mi; rewrite <- (said_made_inside m s) in Mi; exact (K9 f b n Ef Mi) |].
  split; [| split].
  - rewrite (filter_ext (fun e => strictly (with_said m s) (fst (fst e)) g) (fun e => strictly m (fst (fst e)) g)) in K10
      by (intro; unfold strictly; rewrite said_within; reflexivity). exact K10.
  - rewrite (filter_ext (fun e => strictly (with_said m s) (trial_of e) g) (fun e => strictly m (trial_of e) g)) in K11
      by (intro; unfold strictly; rewrite said_within; reflexivity). exact K11.
  - intros r f Hr Rf. rewrite <- (said_chain m s) in Hr. rewrite <- (said_relevant m s) in Rf.
    rewrite (K12 r f Hr Rf). apply said_made_inside.
Qed.

(* A block's question alone in its group stays alone after an edit that
   keeps what its group reads. *)
Lemma block_alone_kept m m2 j j2 u :
  names_once m -> names_once m2 -> kept_for m m2 (group_of u) ->
  nth_error (tasks m) j = Some u -> nth_error (tasks m2) j2 = Some u ->
  block_alone m j (group_of u) = true -> block_alone m2 j2 (group_of u) = true.
Proof.
  intros N N2 K Hj Hj2 B. set (gu := group_of u) in *.
  destruct K as (_ & K2 & _ & K4 & K5 & _).
  apply (block_alone_iff whole cells_of shape_of rule declare) in B as (B1 & B2 & B3). rewrite (block_alone_iff whole cells_of shape_of rule declare).
  assert (Pm : Permutation (filter (fun t => within m (group_of t) gu) (tasks m)) [u]).
  { pose proof (filter_without (fun t => within m (group_of t) gu) (tasks m) j u Hj (within_refl m gu)) as P.
    rewrite (filter_none_in _ (without j (tasks m))) in P by exact B1. exact P. }
  pose proof (filter_without (fun t => within m2 (group_of t) gu) (tasks m2) j2 u Hj2 (within_refl m2 gu)) as P2.
  assert (E : filter (fun t => within m2 (group_of t) gu) (without j2 (tasks m2)) = []).
  { assert (Pl : Permutation (u :: filter (fun t => within m2 (group_of t) gu) (without j2 (tasks m2))) [u])
      by (eapply Permutation_trans; [apply Permutation_sym, P2 | eapply Permutation_trans; [exact K4 | exact Pm]]).
    apply Permutation_length in Pl. simpl in Pl. injection Pl as Pl. apply length_zero_iff_nil. exact Pl. }
  split; [| split].
  - intros w Hw. destruct (within m2 (group_of w) gu) eqn:Ew; [| reflexivity].
    assert (In w (filter (fun t => within m2 (group_of t) gu) (without j2 (tasks m2)))) by (apply filter_In; auto).
    rewrite E in H. contradiction.
  - intros h Hh. destruct (strictly m2 (gid h) gu) eqn:Es; [| reflexivity]. exfalso.
    apply strictly_iff in Es as [Hw Ne].
    destruct (K2 (gid h) (group_found m2 h N2 Hh) Hw) as [Fh Hw0].
    unfold found in Fh. destruct (find_group m (gid h)) as [h0 |] eqn:E0; [| contradiction].
    apply find_group_some in E0 as [H0 G0].
    pose proof (B2 h0 H0) as S. rewrite G0 in S. unfold strictly in S. rewrite Hw0 in S.
    destruct (same_path (gid h) gu) eqn:Esp; [apply same_path_true in Esp; contradiction | discriminate].
  - intros e He. destruct (within m2 (fst (fst e)) gu) eqn:Ew; [| reflexivity]. exfalso.
    assert (Hi : In e (filter (fun e => within m2 (fst (fst e)) gu) (items m2))) by (apply filter_In; auto).
    apply (Permutation_in _ K5) in Hi. apply filter_In in Hi as [Hi1 Hi2]. rewrite (B3 e Hi1) in Hi2. discriminate.
Qed.

(* ------------------------------------------------------------ what a plan is *)

Lemma least_in {A} (lt : A -> A -> bool) l c : least lt l = Some c -> In c l.
Proof.
  unfold least. assert (G : forall acc, fold_left (fun acc x => match acc with Some y => if lt x y then Some x else acc | None => Some x end) l acc = Some c ->
                              acc = Some c \/ In c l).
  { induction l as [| x l IH]; intros acc H; simpl in H; [left; assumption |].
    destruct (IH _ H) as [E | E]; [| right; right; assumption].
    destruct acc as [y |]; [destruct (lt x y) |]; injection E as <-; [right; left; reflexivity | left; reflexivity | right; left; reflexivity]. }
  intro H. destruct (G None H) as [E | E]; [discriminate | assumption].
Qed.

Lemma least_at_some {A} (ok : A -> bool) lt l i : least_at ok lt l = Some i -> exists x, nth_error l i = Some x /\ ok x = true.
Proof.
  unfold least_at. destruct (least _ (filter (fun e => ok (snd e)) (indexed l))) as [[i' x] |] eqn:E; simpl; [| discriminate].
  intro H. injection H as <-. apply least_in in E. apply filter_In in E as [E Ox]. apply in_indexed in E. exists x. auto.
Qed.

Lemma stuck_inside_within m g c : tree m -> In c (stuck_inside m g) -> within m c g = true.
Proof.
  intros T H. unfold stuck_inside in H. destruct (through m g); [destruct H as [<- | []]; apply within_refl |].
  destruct (filter _ _) as [| x l] eqn:E.
  - destruct H as [<- | []]. apply within_refl.
  - rewrite <- E in H. apply filter_In in H as [H _]. apply in_map_iff in H as [h [<- H]].
    apply filter_In in H as [_ H]. apply strictly_iff in H. apply H.
Qed.

Lemma stuck_least_within m g : tree m -> within m (stuck_least m g) g = true.
Proof.
  intro T. unfold stuck_least. destruct (least _ (stuck_inside m g)) as [c |] eqn:E; [| apply within_refl].
  apply (stuck_inside_within m g c T). eapply least_in. eassumption.
Qed.

Lemma list_max_in l : l <> [] -> In (list_max l) l.
Proof.
  induction l as [| x l IH]; intro N; [contradiction |]. unfold list_max in *. simpl.
  destruct l as [| y l']; [simpl; left; lia |].
  destruct (Nat.max_spec x (fold_right Nat.max 0 (y :: l'))) as [[_ E] | [_ E]]; rewrite E;
    [right; apply IH; discriminate | left; reflexivity].
Qed.

(* The fact a freeze freezes: one a task inside the group waits to read
   whole, told on the group's line to its frame. *)
Lemma to_freeze_spec m g c : to_freeze whole m g = Some c ->
  exists t, In t (tasks m) /\ reads_whole whole m g t = Some c.
Proof.
  unfold to_freeze. set (l := flat_map (fun t => match reads_whole whole m g t with Some c => [c] | None => [] end) (tasks m)).
  intro H. assert (Hin : In c l).
  { destruct l as [| x l']; [discriminate |]. injection H as <-. exact (list_max_in (x :: l') ltac:(discriminate)). }
  unfold l in Hin. apply in_flat_map in Hin as [t [Ht Hc]]. exists t. split; [exact Ht |].
  destruct (reads_whole whole m g t); [destruct Hc as [<- | []]; reflexivity | destruct Hc].
Qed.

Lemma reads_whole_spec m g t c : reads_whole whole m g t = Some c ->
  within m (group_of t) g = true /\ made_here m g c = true /\ whole c <> None /\
  exists f k, prog_of t = Ask (Final f) k /\ fact_code f = c.
Proof.
  unfold reads_whole. destruct (prog_of t) as [| [] k | | | |] eqn:P; try discriminate.
  destruct (within m (group_of t) g) eqn:W, (whole (fact_code f)) eqn:Hd, (made_here m g (fact_code f)) eqn:M;
    simpl; try discriminate.
  intro E. injection E as <-. split; [reflexivity | split; [exact M | split; [congruence | exists f, k; auto]]].
Qed.

Lemma freezing_spec m g c :
  (if existsb (fun e => same_path (attempt_of m (fst (fst e))) g) (items m) then None else to_freeze whole m g) = Some c ->
  existsb (fun e => same_path (attempt_of m (fst (fst e))) g) (items m) = false /\
  exists t, In t (tasks m) /\ reads_whole whole m g t = Some c.
Proof.
  destruct (existsb _ _); [discriminate |]. intro E. split; [reflexivity | apply to_freeze_spec; exact E].
Qed.

(* What each plan of [g] is made of. *)
Lemma plan_facts m g h p :
  tree m -> found m g -> plan_of m g h = Some p ->
  match p with
  | pOpen i t b k => nth_error (tasks m) i = Some t /\ prog_of t = Attempt b k /\ attempt_of m (group_of t) = g /\ opener t = true
  | pChoose j t => exists e, nth_error (items m) j = Some e /\ snd e = t /\ attempt_of m (fst (fst e)) = g
  | pEnd _ c _ _ => within m c g = true /\ found m c
  | pKeep _ => no_round (kind h)
  | pAgain _ _ _ _ => True
  | pFreeze c => no_round (kind h) /\ made_here m g c = true /\ held_whole m g c <> None
  end.
Proof.
  intros T Fg P. unfold plan_of in P. destruct (deferring m h); [discriminate |]. destruct (opener_at m g) as [i |] eqn:Eo.
  - destruct (nth_error (tasks m) i) as [t |] eqn:Et; [| discriminate]. destruct (prog_of t) eqn:Ep; try discriminate.
    injection P as <-. unfold opener_at in Eo. destruct (least_at_some _ _ _ _ Eo) as (x & Ex & Ox).
    rewrite Et in Ex. injection Ex as <-. apply andb_true_iff in Ox as [Eg Op]. apply same_path_true in Eg. auto.
  - assert (Ch : forall q, chosen m g = Some q -> match q with pChoose j t => exists e, nth_error (items m) j = Some e /\ snd e = t /\ attempt_of m (fst (fst e)) = g | _ => False end).
    { intros q Q. unfold chosen in Q. destruct (item_at m g) as [j |] eqn:Ei; [| discriminate].
      destruct (nth_error (items m) j) as [[[a sx] t] |] eqn:Ej; [| discriminate]. injection Q as <-.
      unfold item_at in Ei. destruct (least_at_some _ _ _ _ Ei) as (x & Ex & Ox).
      assert (Hx : Some x = Some (a, sx, t)) by (rewrite <- Ex; exact Ej). injection Hx as ->.
      apply same_path_true in Ox. exists (a, sx, t). auto. }
    assert (Rf : within m (stuck_least m g) g = true /\ found m (stuck_least m g)).
    { split; [apply stuck_least_within; exact T |]. unfold stuck_least.
      destruct (least _ (stuck_inside m g)) as [c |] eqn:E; [| exact Fg]. apply least_in in E.
      unfold stuck_inside in E. destruct (through m g); [destruct E as [<- | []]; exact Fg |].
      destruct (filter _ _) as [| x l] eqn:Ef; [destruct E as [<- | []]; exact Fg |].
      rewrite <- Ef in E. apply filter_In in E as [E _]. apply in_map_iff in E as [h0 [<- E]].
      apply filter_In in E as [E _]. apply found_iff. exists h0. auto. }
    assert (Rg : within m g g = true /\ found m g) by (split; [apply within_refl | exact Fg]).
    unfold refusal, stuck, or_else in P.
    destruct (if existsb (fun e => same_path (attempt_of m (fst (fst e))) g) (items m) then None
              else to_freeze whole m g) as [cf |] eqn:Ef.
    1: destruct (freezing_spec m g cf Ef) as (_ & t & _ & Rt); destruct (reads_whole_spec m g t cf Rt) as (_ & Mh & Hh & _);
       apply (held_whole_some m g cf) in Hh.
    all: destruct (main h) as [[v | d] |], (kind h);
      try (injection P as <-; first [exact Rf | exact Rg | exact Logic.I | exact (conj Logic.I (conj Mh Hh))]); try discriminate;
      try (destruct (join_of _ _ _); injection P as <-; first [exact Rg | exact Logic.I]);
      destruct (chosen m g) as [pq |] eqn:Eq;
      try (injection P as Ep; subst p; pose proof (Ch pq eq_refl) as Cq; destruct pq; first [contradiction | exact Cq]);
      try (destruct (busy m g); injection P as <-; first [exact Rf | exact Logic.I | exact (conj Logic.I (conj Mh Hh))]);
      try (injection P as <-; first [exact Rf | exact (conj Logic.I (conj Mh Hh))]).
Qed.

Local Abbreviation told_decision := (told_decision improve).

Lemma machine_eta m : Machine (tasks m) (groups m) (awaiting m) (items m) (aside m) (verdicts m) (said m) (steps m) = m.
Proof. destruct m; reflexivity. Qed.

Lemma home_frame m g : no_round (kind_of m g) -> tree m -> through m [] = false -> found m g -> home m g = frame_of m g.
Proof.
  intros K T R F. unfold home. destruct (kind_of m g) eqn:Kg; try contradiction; try reflexivity;
    symmetry; apply (frame_of_not_through m g T R F); unfold through; rewrite Kg; reflexivity.
Qed.

(* A tell of a task outside [g] that can step, of a fact made where the
   task is, is decided alike after [g]'s step. *)
(* A freeze edits only what a group froze and the tasks inside it. *)
Lemma find_group_with_tasks m ts y : find_group (with_tasks m ts) y = find_group m y.
Proof. reflexivity. Qed.

Lemma freeze_find m g c y : names_once m ->
  option_map (fun h => (gid h, up h, kind h, layer h, made h, main h, ends h)) (find_group (freeze improve whole m g c) y) =
  option_map (fun h => (gid h, up h, kind h, layer h, made h, main h, ends h)) (find_group m y).
Proof.
  intro N. unfold freeze. destruct (find_group m g) as [h |] eqn:Eh; [| reflexivity]. destruct (held_whole m g c) as [n |]; [| reflexivity].
  apply find_group_some in Eh as [Hin Gh]. rewrite find_group_with_tasks.
  rewrite (find_group_set m h (Group (gid h) (up h) (kind h) (layer h) (made h) (main h) (ends h) ((c, n) :: frozen h)) y eq_refl Hin).
  destruct (same_path (gid h) y) eqn:E; [| reflexivity].
  apply same_path_true in E. subst y. rewrite (find_group_in m h N Hin). reflexivity.
Qed.

Lemma freeze_length m g c : length (groups (freeze improve whole m g c)) = length (groups m).
Proof.
  unfold freeze. destruct (find_group m g) as [h |]; [| reflexivity]. destruct (held_whole m g c); [| reflexivity].
  simpl. apply map_length.
Qed.

Lemma freeze_reads m g c y : names_once m ->
  up_of (freeze improve whole m g c) y = up_of m y /\ kind_of (freeze improve whole m g c) y = kind_of m y /\
  layer_of (freeze improve whole m g c) y = layer_of m y /\ made_of (freeze improve whole m g c) y = made_of m y.
Proof.
  intro N. pose proof (freeze_find m g c y N) as F. unfold up_of, kind_of, layer_of, made_of.
  destruct (find_group (freeze improve whole m g c) y) as [a |], (find_group m y) as [b |]; simpl in F; try discriminate; [| auto].
  injection F as Eg Eu Ek El Em _ _. rewrite Eu, Ek, El, Em. auto.
Qed.

Lemma freeze_chain m g c y : names_once m -> chain (freeze improve whole m g c) y = chain m y.
Proof. intro N. apply chain_ups; [apply freeze_length | intro z; apply (freeze_reads m g c z N)]. Qed.

Lemma freeze_within m g c x a : names_once m -> within (freeze improve whole m g c) x a = within m x a.
Proof. intro N. unfold within. rewrite freeze_chain by exact N. reflexivity. Qed.

Lemma freeze_found m g c x : names_once m -> (find_group (freeze improve whole m g c) x <> None <-> find_group m x <> None).
Proof.
  intro N. pose proof (freeze_find m g c x N) as F.
  destruct (find_group (freeze improve whole m g c) x), (find_group m x); simpl in F; try discriminate; split; congruence.
Qed.

Lemma freeze_other m g c x : x <> g -> find_group (freeze improve whole m g c) x = find_group m x.
Proof.
  intro Ne. unfold freeze. destruct (find_group m g) as [h |] eqn:Eh; [| reflexivity]. destruct (held_whole m g c) as [n |]; [| reflexivity].
  apply find_group_some in Eh as [Hin Gh]. rewrite find_group_with_tasks.
  rewrite (find_group_set m h (Group (gid h) (up h) (kind h) (layer h) (made h) (main h) (ends h) ((c, n) :: frozen h)) x eq_refl Hin).
  destruct (same_path (gid h) x) eqn:E; [| reflexivity]. apply same_path_true in E. congruence.
Qed.

(* What a freeze leaves as it was: all but one group's frozen facts and
   the tasks inside that group. *)
Lemma freeze_parts m g c :
  awaiting (freeze improve whole m g c) = awaiting m /\ items (freeze improve whole m g c) = items m /\ aside (freeze improve whole m g c) = aside m /\
  verdicts (freeze improve whole m g c) = verdicts m /\ said (freeze improve whole m g c) = said m /\
  (tasks (freeze improve whole m g c) = tasks m \/ exists v, tasks (freeze improve whole m g c) = map (answered m g c v) (tasks m)).
Proof.
  unfold freeze. destruct (find_group m g) as [h |]; [| auto 10]. destruct (held_whole m g c) as [n |]; [| auto 10].
  simpl. repeat split; try reflexivity. right. exists n. reflexivity.
Qed.

Lemma answered_group m g c v t : group_of (answered m g c v t) = group_of t.
Proof. unfold answered. destruct (prog_of t) as [| [] | | | |]; try reflexivity. destruct (_ && _); reflexivity. Qed.

Lemma answered_off m g c v t : within m (group_of t) g = false -> answered m g c v t = t.
Proof. intro O. unfold answered. destruct (prog_of t) as [| [] | | | |]; try reflexivity. rewrite O. reflexivity. Qed.

(* Two machines that place a task alike answer it alike. *)
Lemma answered_same m m' g c v t : within m' (group_of t) g = within m (group_of t) g -> answered m' g c v t = answered m g c v t.
Proof. intro E. unfold answered. destruct (prog_of t) as [| [] | | | |]; try reflexivity. rewrite E. reflexivity. Qed.

(* A task moved to another group, answered: answered, then moved, where
   both places answer alike. *)
Lemma answered_moved m m' g c v t y :
  within m' y g = within m (group_of t) g -> answered m' g c v (moved t y) = moved (answered m g c v t) y.
Proof.
  intro E. destruct t as [p0 s0 sc0 fo0 op0 g0 pl0 st0]. unfold answered, moved in *. cbn in *.
  destruct p0 as [| [] | | | |]; try reflexivity. rewrite E. destruct (_ && _); reflexivity.
Qed.

(* A group with a fact it froze. *)
Definition froze (h : group) c v := Group (gid h) (up h) (kind h) (layer h) (made h) (main h) (ends h) ((c, v) :: frozen h).

Lemma freeze_eq m g c h v : find_group m g = Some h -> held_whole m g c = Some v ->
  freeze improve whole m g c = with_tasks (set_group m (froze h c v)) (map (answered m g c v) (tasks m)).
Proof. intros Eh Ev. unfold freeze. rewrite Eh, Ev. reflexivity. Qed.

Lemma freeze_fields m g c h v : find_group m g = Some h -> held_whole m g c = Some v ->
  tasks (freeze improve whole m g c) = map (answered m g c v) (tasks m) /\
  (forall y, find_group (freeze improve whole m g c) y = if same_path g y then Some (froze h c v) else find_group m y) /\
  groups (freeze improve whole m g c) = map (fun x => if same_path (gid x) g then froze h c v else x) (groups m) /\
  awaiting (freeze improve whole m g c) = awaiting m /\ items (freeze improve whole m g c) = items m /\ aside (freeze improve whole m g c) = aside m /\
  verdicts (freeze improve whole m g c) = verdicts m.
Proof.
  intros Eh Ev. rewrite (freeze_eq m g c h v Eh Ev). pose proof Eh as Eh'. apply find_group_some in Eh' as [Hin Gh].
  split; [reflexivity |]. split; [| split; [unfold set_group, with_groups; simpl; rewrite <- Gh; reflexivity | repeat split]].
  intro y. rewrite find_group_with_tasks, (find_group_set m h (froze h c v) y eq_refl Hin), Gh. reflexivity.
Qed.

(* The tasks of a freeze, read where it does not answer. *)
Lemma freeze_tasks_off m g c (q : list nat -> bool) :
  (forall t, In t (tasks m) -> q (group_of t) = true -> within m (group_of t) g = false) ->
  filter (fun t => q (group_of t)) (tasks (freeze improve whole m g c)) = filter (fun t => q (group_of t)) (tasks m).
Proof.
  intro H. destruct (proj2 (proj2 (proj2 (proj2 (proj2 (freeze_parts m g c)))))) as [-> | [v ->]]; [reflexivity |].
  induction (tasks m) as [| t l IH]; simpl; [reflexivity |]. rewrite answered_group.
  destruct (q (group_of t)) eqn:Pt.
  - rewrite (answered_off m g c v t (H t (or_introl eq_refl) Pt)). f_equal. apply IH. intros; apply H; [right |]; assumption.
  - apply IH. intros; apply H; [right |]; assumption.
Qed.

Lemma existsb_mapped {A B} (p : B -> bool) (f : A -> B) l : existsb p (map f l) = existsb (fun x => p (f x)) l.
Proof. induction l as [| x l IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma freeze_made_inside m g c r f : names_once m -> made_inside (freeze improve whole m g c) r f = made_inside m r f.
Proof.
  intro N. unfold freeze. destruct (find_group m g) as [h |] eqn:Eh; [| reflexivity]. destruct (held_whole m g c) as [n |] eqn:En; [| reflexivity].
  pose proof (freeze_within m g c) as Ws. unfold freeze in Ws. rewrite Eh, En in Ws.
  apply find_group_some in Eh as [Hin Gh].
  unfold made_inside, set_group, with_groups, with_tasks. simpl.
  destruct (fact_of_code f); rewrite existsb_mapped; apply existsb_ext_in; intros x Hx;
    destruct (same_path (gid x) (gid h)) eqn:E;
    try (apply same_path_true in E; assert (x = h) as -> by (apply (names_in_eq m x h N Hx Hin E)); simpl);
    rewrite ?(Ws (gid _) r N); reflexivity.
Qed.

Lemma freeze_visible m g c x f : names_once m -> visible (freeze improve whole m g c) x f = visible m x f.
Proof.
  intro N. unfold visible. rewrite freeze_chain by exact N. apply filter_ext_in. intros y _.
  assert (Ra : round_around (freeze improve whole m g c) y = round_around m y).
  { unfold round_around. rewrite freeze_chain by exact N. apply find_ext_in. intros z _. unfold is_round.
    rewrite (proj1 (proj2 (freeze_reads m g c z N))). reflexivity. }
  rewrite Ra. destruct (round_around m y); [apply freeze_made_inside, N | reflexivity].
Qed.

Lemma freeze_reads_join m g c : names_once m -> reads_join improve m -> reads_join improve (freeze improve whole m g c).
Proof.
  intros N J x f. rewrite freeze_visible by exact N. unfold on_groups.
  rewrite (flat_map_ext _ (fun h => match find (layer_of m h) f with Some v => [v] | None => [] end))
    by (intro y; rewrite (proj1 (proj2 (proj2 (freeze_reads m g c y N)))); reflexivity).
  apply J.
Qed.

Lemma grown_freeze m g c x : names_once m -> reads_join improve m -> tree m -> found m x -> grown m (freeze improve whole m g c) x.
Proof.
  intros N J T Fx. pose proof (freeze_reads m g c) as Fr.
  split; [exact T |]. split; [exact Fx |]. split; [exact J |].
  split; [apply freeze_reads_join; assumption |].
  split; [intros y _; split; [apply freeze_chain, N | apply (Fr y N)] |].
  split; [intros y c' v _ E; exists v; split; [rewrite (proj1 (proj2 (proj2 (Fr y N)))); exact E | apply up_refl; exact laws] |].
  split; [intros y c' _ H; rewrite (proj2 (proj2 (proj2 (Fr y N)))); exact H |].
  split; [intros y c' _ H; left; rewrite (proj2 (proj2 (proj2 (Fr y N)))) in H; exact H |].
  split; [intros y f v r _ _ _ H; rewrite freeze_made_inside by exact N; exact H |].
  intros b E. unfold gone in *. rewrite (proj1 (proj2 (proj2 (proj2 (freeze_parts m g c))))). exact E.
Qed.



Lemma kept_freeze m g c G :
  wf improve m -> found m g -> found m G -> within m g G = false -> within m G g = false -> kept_for m (freeze improve whole m g c) G.
Proof.
  intros W Fg FG Ogu Ou. pose proof W as (T & Nm & _).
  set (m1 := freeze improve whole m g c).
  assert (Ws : forall x a, within m1 x a = within m x a) by (intros; apply freeze_within, Nm).
  assert (Fd : forall x, found m1 x <-> found m x) by (intro; apply freeze_found, Nm).
  assert (Off : forall x, found m x -> within m x G = true -> within m x g = false).
  { intros x Fx Wx. destruct (within m x g) eqn:E; [| reflexivity].
    destruct (comparable_within m x G g T Fx Wx E) as [C | C]; congruence. }
  assert (Oth : forall x, found m x -> within m x G = true -> x <> g).
  { intros x Fx Wx E. subst x. congruence. }
  destruct (freeze_parts m g c) as (Aw & It & Xs & Vs & _ & _).
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]]]]].
  - intros x Fx Wx. unfold m1. apply freeze_other, (Oth x Fx Wx).
  - intros x Fx Wx. rewrite Ws in Wx. split; [apply Fd; exact Fx | exact Wx].
  - intros x Hx. destruct (freeze_reads m g c x Nm) as (U & K & _). unfold m1. split; [exact U | split; [exact K |]].
    apply Fd. apply (chain_found m G x T FG Hx).
  - rewrite (filter_ext (fun t => within m1 (group_of t) G) (fun t => within m (group_of t) G)) by (intro; apply Ws).
    unfold m1. rewrite (freeze_tasks_off m g c (fun x => within m x G)); [apply Permutation_refl |].
    intros t Ht Wt. apply (Off _ (tasks_in m t W Ht) Wt).
  - unfold m1. rewrite It. rewrite (filter_ext (fun e => within (freeze improve whole m g c) (fst (fst e)) G) (fun e => within m (fst (fst e)) G))
      by (intro; apply Ws). apply Permutation_refl.
  - intros x f _ _. unfold m1. rewrite (proj1 (proj2 (proj2 (freeze_reads m g c x Nm)))). reflexivity.
  - intros x f c' _ _ _. unfold m1. rewrite (proj2 (proj2 (proj2 (freeze_reads m g c x Nm)))). reflexivity.
  - intros b E. unfold gone in *. unfold m1. rewrite Vs. exact E.
  - intros f b n _ _. unfold gone, m1. rewrite Vs. reflexivity.
  - unfold m1. rewrite Aw. rewrite (filter_ext (fun e => strictly (freeze improve whole m g c) (fst (fst e)) G) (fun e => strictly m (fst (fst e)) G))
      by (intro; unfold strictly; rewrite Ws; reflexivity). apply Permutation_refl.
  - unfold m1. rewrite Xs. rewrite (filter_ext (fun e => strictly (freeze improve whole m g c) (trial_of e) G) (fun e => strictly m (trial_of e) G))
      by (intro; unfold strictly; rewrite Ws; reflexivity). apply Permutation_refl.
  - intros r f _ _. unfold m1. apply freeze_made_inside, Nm.
Qed.

Lemma told_after_plan m g h p gu c v :
  let m2 := do_plan m g p in
  wf improve m -> wf improve m2 -> sees m -> sees m2 -> layers_home m -> tries m -> kind_of m [] = Root ->
  still_beside_trials improve final whole cells_of shape_of rule declare m ->
  find_group m g = Some h -> g <> [] -> plan_of m g h = Some p ->
  found m gu -> within m gu g = false ->
  (exists i t, nth_error (tasks m) i = Some t /\ step_task m i t <> None /\ group_of t = gu) -> made_here m gu c = true ->
  told_decision m2 gu c v = told_decision m gu c v.
Proof.
  intros m2 W W2 P P2 L Tr Rt Sb Hg Ng Pl Fu Ou (i0 & t0 & Hi0 & St0 & Gt0) Mh.
  pose proof W as (T & Nm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A & _). pose proof W2 as (T2 & Nm2 & _).
  assert (Fg : found m g) by (unfold found; congruence).
  assert (OnU : forall y, In y (chain m gu) -> found m y /\ within m y g = false).
  { intros y Hy. assert (Fy : found m y) by (apply (chain_found m gu y T Fu Hy)). split; [exact Fy |].
    destruct (within m y g) eqn:E; [| reflexivity].
    rewrite (within_trans m gu y g T Fu (proj2 (within_iff m gu y) Hy) E) in Ou. discriminate. }
  assert (Same : (forall y, found m y -> within m y g = false -> find_group m2 y = find_group m y) -> chain m2 gu = chain m gu ->
                 told_decision m2 gu c v = told_decision m gu c v).
  { intros Sm Ec. apply told_decision_same; [exact Ec | |].
    - intros x Hx. destruct (OnU x Hx) as [Fx Ox]. unfold kind_of. rewrite (Sm x Fx Ox). reflexivity.
    - intros x Hx. destruct (OnU x (upto_round_within m _ x Hx)) as [Fx Ox]. unfold layer_of. rewrite (Sm x Fx Ox). reflexivity. }
  pose proof (plan_facts m g h p T Fg Pl) as Pf. subst m2.
  destruct p as [i t b k | j t | sa c' w r | v' | q key y st | cf].
  - destruct Pf as (Hi & Ep & Gt & Op). simpl.
    assert (Ft : found m (group_of t)) by (apply (tasks_in m t W); eapply nth_error_In; eassumption).
    assert (Wt : within m (group_of t) g = true) by (rewrite <- Gt; apply attempt_of_within).
    assert (Nt : group_of t <> []).
    { intro E. rewrite E in Wt. apply within_iff in Wt. rewrite chain_root in Wt by exact T. destruct Wt as [E' | []]. apply Ng. symmetry. exact E'. }
    destruct (open_outside m i t b k T T2 Nm2 Ft Nt) as (Sm & Ch & _).
    assert (Okt : forall y, found m y -> within m y g = false -> within m y (group_of t) = false).
    { intros y Fy Oy. destruct (within m y (group_of t)) eqn:E; [| reflexivity].
      rewrite (within_trans m y (group_of t) g T Fy E Wt) in Oy. discriminate. }
    apply Same; [intros y Fy Oy; apply Sm; [exact Fy | apply Okt; assumption] | apply Ch; [exact Fu | right; apply Okt; assumption]].
  - simpl. apply told_decision_same; [apply chain_ups; [reflexivity | intro; reflexivity] | intros; reflexivity | intros; reflexivity].
  - simpl. simpl in Pf. destruct Pf as [Pf _].
    assert (Oc : within m gu c' = false).
    { destruct (within m gu c') eqn:E; [| reflexivity]. rewrite (within_trans m gu c' g T Fu E Pf) in Ou. discriminate. }
    rewrite (told_after_drop improve (with_said m sa) c' w r gu c v); try assumption.
    + apply told_decision_same; [apply said_chain | intros; reflexivity | intros; reflexivity].
    + apply said_sees; exact P.
    + apply said_tree; exact T.
    + rewrite said_within. exact Oc.
  - simpl. pose proof Hg as Hg'. apply find_group_some in Hg' as [Hin Gh].
    assert (Fu' : found m (up h)) by (unfold up_of in *; rewrite <- Gh in Ng; destruct T as (_ & _ & Tu & _); apply (Tu h Hin Ng)).
    destruct (find_group m (up h)) as [hu |] eqn:Eu'; [| contradiction].
    pose proof (wf_keepable m W) as Kp.
    destruct (keep_outside m g v' h hu Kp Pf T2 Hg Ng Eu') as (Sm & Ch & _).
    destruct (keep_fields m g v' h hu Kp Pf Hg Ng Eu') as (_ & _ & _ & _ & _ & Lk & FL & Kf).
    apply told_decision_same; [apply Ch; [exact Fu | exact Ou] | |].
    + intros x Hx. destruct (OnU x Hx) as [Fx Ox]. apply (proj2 (proj2 (keep_outside m g v' h hu Kp Pf T2 Hg Ng Eu')) x Fx Ox).
    + intros y Hy. destruct (OnU y (upto_round_within m _ y Hy)) as [Fy Oy]. destruct (list_eq_dec Nat.eq_dec y (up h)) as [-> | Ny].
      * unfold layer_of. rewrite Kf. destruct (same_path (up h) g) eqn:E1.
        -- apply same_path_true in E1. exfalso. pose proof (up_not_within m g T Fg Ng) as Nw. unfold up_of in Nw. rewrite Hg, E1, within_refl in Nw. discriminate.
        -- rewrite same_path_refl, Eu'. simpl. rewrite FL. unfold merged.
           destruct (find (layer h) c) as [x |] eqn:Ex; [| reflexivity]. exfalso.
           pose proof (L h c x Hin ltac:(rewrite Gh; exact Ng) Ex) as Mi. rewrite Gh in Mi.
           assert (Kg : no_round (kind_of m g)) by (unfold kind_of; rewrite Hg; exact Pf).
           rewrite <- (home_frame m g Kg T (through_root m Rt) Fg) in Mi.
           assert (Off : within m gu (home m g) = false) by (rewrite <- Gt0; apply (task_off_line m g i0 t0 W Sb Fg Hi0 St0); rewrite Gt0; exact Ou).
           pose proof (made_here_irrelevant m gu c (home m g) W Tr Fu Off Mh) as Ir. unfold relevant in Ir. rewrite Mi in Ir. discriminate.
      * unfold layer_of. rewrite (Sm y Fy Oy Ny). reflexivity.
  - simpl. destruct (again_outside m g q key y st T T2 Ng) as (Sm & Ch). apply Same; [exact Sm | apply Ch; [exact Fu | exact Ou]].
  - simpl. apply told_decision_same; [apply freeze_chain, Nm | intros x _; apply (freeze_reads m g cf x Nm) |].
    intros x _. rewrite (proj1 (proj2 (proj2 (freeze_reads m g cf x Nm)))). reflexivity.
Qed.

Lemma resolve_same m m' u e :
  attempt_of m' (group_of u) = attempt_of m (group_of u) ->
  (forall g r p, e = eMain g r p -> kind_of m' g = kind_of m g) ->
  (forall c v ts, e = eTell c v ts -> told_decision m' (group_of u) c v = told_decision m (group_of u) c v) ->
  resolve m' u e = resolve m u e.
Proof.
  intros A K H. destruct e as [ts | n ts | c v ts | g r p | body k kd | why | b r | it ts | start rg w]; simpl; try reflexivity.
  - rewrite (H c v ts eq_refl), A. reflexivity.
  - rewrite (keeps_round_same declare m m' g r p (K g r p eq_refl)). reflexivity.
  - rewrite A. reflexivity.
Qed.

(* What a machine reached keeps true, for this file. *)
Lemma gctx m : reached m ->
  wf improve m /\ sees m /\ extra m /\ layers_home m /\ tries m /\ gives_back_inside m /\ kind_of m [] = Root /\
  (forall e, In e (items m) -> fst (fst e) = group_of (snd e)).
Proof.
  intro R. destruct (ctx improve final whole cells_of shape_of rule declare m R) as (W & P & X).
  pose proof (reached_shaped improve final whole cells_of shape_of rule declare m R) as (Rt & Sh & _).
  split; [exact W | split; [exact P | split; [exact X |]]].
  split; [apply (reached_layers_home improve final whole cells_of shape_of rule declare m R) |].
  split; [apply (reached_tries improve final whole cells_of shape_of rule declare m R) |].
  split; [apply (reached_gives_back_inside improve final whole cells_of shape_of rule declare m R) |].
  split; [exact Rt | exact Sh].
Qed.

(* Two more facts of a machine reached: nothing beside a trial steps, and a
   round that holds an answer throws. *)
Lemma gctx_rounds m : reached m ->
  still_beside_trials improve final whole cells_of shape_of rule declare m /\ rounds_throw declare m /\ layers_on_way m.
Proof.
  intro R. split; [apply (reached_still_beside_trials improve final whole cells_of shape_of rule declare m R) |].
  split; [apply (reached_rounds_throw improve final whole cells_of shape_of rule declare m R) | apply (reached_layers_on_way improve final whole cells_of shape_of rule declare m R)].
Qed.

Lemma within_root_found m g x : tree m -> found m g -> g <> [] -> within m x g = true -> x <> [].
Proof.
  intros T Fg Ng H E. subst x. apply within_iff in H. rewrite (chain_root m T) in H. destruct H as [E | []]. symmetry in E. contradiction.
Qed.

(* Two groups, one inside a third and the other apart from the third,
   are apart. *)
Lemma apart_inside m c g x :
  tree m -> found m c -> found m x -> within m c g = true -> within m x g = false -> within m g x = false ->
  within m c x = false /\ within m x c = false.
Proof.
  intros T Fc Fx Cg Oxg Ogx. split.
  - destruct (within m c x) eqn:E; [| reflexivity]. exfalso.
    destruct (comparable_within m c g x T Fc Cg E) as [H | H]; congruence.
  - destruct (within m x c) eqn:E; [| reflexivity]. rewrite (within_trans m x c g T Fx E Cg) in Oxg. discriminate.
Qed.

(* A group's step keeps what any group apart from it reads. *)
(* A round started again apart from [g] leaves what [g] reads. *)
Lemma kept_again m g q key y st G :
  let m2 := again m g q key y st in
  wf improve m -> wf improve m2 -> tries m -> tries m2 -> found m G -> found m g -> g <> [] ->
  within m g G = false -> within m G g = false -> within m g (home m G) = false -> kept_for m m2 G.
Proof.
  intros m2 W W2 Tr Tr2 FG Fg Ng Ogu Ou H1. pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & Gi & _ & Al & _).
  pose proof W2 as (T2 & Nm2 & _).
  destruct (again_outside m g q key y st T T2 Ng) as (Sm & Ch). fold m2 in Sm, Ch.
  assert (Ap : forall x, found m x -> within m x G = true -> within m x g = false).
  { intros x Fx Hx. destruct (within m x g) eqn:E; [| reflexivity]. exfalso.
    destruct (comparable_within m x g G T Fx E Hx) as [C | C]; congruence. }
  assert (Wi : forall x a, found m x -> within m x g = false -> within m2 x a = within m x a)
    by (intros x a Fx Ox; unfold within; rewrite (Ch x Fx Ox); reflexivity).
  assert (Fg2 : forall x, x <> g -> find_group m2 x = if within m x g then None else find_group m x).
  { intros x Nx. unfold m2, again, find_group at 1. cbn [groups List.find gid].
    destruct (same_path g x) eqn:E; [apply same_path_true in E; congruence |].
    unfold cleared. cbn [groups]. rewrite (find_group_filter_gid (groups m) (fun z => within m z g) x). reflexivity. }
  assert (Fgg : exists hn, find_group m2 g = Some hn /\ gid hn = g /\ up hn = up_of m g).
  { eexists. unfold m2, again, find_group. cbn [groups List.find gid]. rewrite same_path_refl. split; [reflexivity | split; reflexivity]. }
  assert (Gg2 : within m2 g G = false).
  { destruct Fgg as (hn & En & Gn & Un).
    destruct (within m2 g G) eqn:E; [| reflexivity]. exfalso.
    assert (Fg2' : found m2 g) by (unfold found; rewrite En; discriminate).
    rewrite (within_step m2 g G T2 Fg2' Ng) in E. unfold up_of in E. rewrite En, Un in E.
    apply orb_true_iff in E as [E | E].
    - apply same_path_true in E. rewrite E, within_refl in Ou. discriminate.
    - assert (Fu : found m (up_of m g)) by (apply found_up; assumption).
      rewrite (Wi _ G Fu (up_not_within m g T Fg Ng)) in E.
      rewrite (within_step m g G T Fg Ng), E, orb_true_r in Ogu. discriminate. }
  assert (Nxg : forall x, found m x -> within m x G = true -> x <> g) by (intros x Fx Hx E; subst x; congruence).
  assert (OnG : forall x, In x (chain m G) -> found m x /\ within m x g = false).
  { intros x Hx. assert (Fx : found m x) by (apply (chain_found m G x T FG Hx)). split; [exact Fx |].
    destruct (within m x g) eqn:E; [| reflexivity]. rewrite (within_trans m G x g T FG (proj2 (within_iff m G x) Hx) E) in Ou. discriminate. }
  assert (HF : In (home m G) (chain m G)) by apply home_in.
  assert (FF : found m (home m G)) by (apply (chain_found m G _ T FG HF)).
  assert (GF : within m G (home m G) = true) by (apply within_iff; exact HF).
  assert (ApF : forall x, found m x -> within m x (home m G) = true -> within m x g = false).
  { intros x Fx Hx. destruct (within m x g) eqn:E; [| reflexivity]. exfalso.
    destruct (comparable_within m x g (home m G) T Fx E Hx) as [C | C]; [congruence |].
    rewrite (within_trans m G _ g T FG GF C) in Ou. discriminate. }
  assert (Back : forall x, found m2 x -> x <> g -> found m x /\ within m x g = false).
  { intros x Fx Nx. unfold found in Fx. rewrite (Fg2 x Nx) in Fx. destruct (within m x g) eqn:E; [contradiction |].
    split; [exact Fx | reflexivity]. }
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]]]]].
  - intros x Fx Hx. rewrite (Fg2 x (Nxg x Fx Hx)), (Ap x Fx Hx). reflexivity.
  - intros x Fx Hx. destruct (list_eq_dec Nat.eq_dec x g) as [-> | Nx]; [congruence |].
    destruct (Back x Fx Nx) as [Fx0 Ox]. split; [exact Fx0 |]. rewrite <- (Wi x G Fx0 Ox). exact Hx.
  - intros x Hx. destruct (OnG x Hx) as [Fx Ox]. unfold up_of, kind_of, found. rewrite (Sm x Fx Ox). unfold found in Fx.
    destruct (find_group m x); [split; [reflexivity | split; [reflexivity | discriminate]] | contradiction].
  - change (tasks m2) with (Task (prog_of st) (stack st) (scope_of st) (forces_of st) ((key, Some y) :: tl (open_of st)) g (place_of st) (stage_of st)
                             :: filter (fun t => negb (within m (group_of t) g)) (tasks m)).
    cbn [filter group_of]. rewrite Gg2. rewrite filter_filter_and.
    apply Permutation_refl' ; apply filter_ext_in. intros t Ht.
    destruct (within m (group_of t) G) eqn:E.
    + assert (Ft : found m (group_of t)) by (apply (tasks_in m t W Ht)). rewrite (Ap _ Ft E). simpl. rewrite (Wi _ G Ft (Ap _ Ft E)). exact E.
    + destruct (within m (group_of t) g) eqn:E2; simpl; [reflexivity |]. rewrite Wi; [exact E | apply (tasks_in m t W Ht) | exact E2].
  - change (items m2) with (filter (fun e => negb (within m (fst (fst e)) g)) (items m)). rewrite filter_filter_and.
    apply Permutation_refl'; apply filter_ext_in. intros e He. assert (Fe : found m (fst (fst e))) by (apply W; exact He).
    destruct (within m (fst (fst e)) G) eqn:E.
    + rewrite (Ap _ Fe E). simpl. rewrite (Wi _ G Fe (Ap _ Fe E)). exact E.
    + destruct (within m (fst (fst e)) g) eqn:E2; simpl; [reflexivity |]. rewrite (Wi _ G Fe E2). exact E.
  - intros x f Hx _. destruct (OnG x Hx) as [Fx Ox]. unfold layer_of. rewrite (Sm x Fx Ox). reflexivity.
  - intros x f c Hx _ _. destruct (OnG x Hx) as [Fx Ox]. unfold made_of. rewrite (Sm x Fx Ox). reflexivity.
  - intros b E. exact E.
  - intros f b n _ _. reflexivity.
  - change (awaiting m2) with (filter (fun e => same_path (fst (fst e)) g || negb (within m (group_of (snd e)) g)) (awaiting m)).
    rewrite filter_filter_and. apply Permutation_refl'; apply filter_ext_in. intros e He.
    assert (Fe : found m (fst (fst e))) by (apply Wl; exact He).
    destruct (strictly m (fst (fst e)) G) eqn:E.
    + pose proof E as E'. apply strictly_iff in E' as [Wf Nae]. pose proof (Ap _ Fe Wf) as Oe.
      assert (Ne : same_path (fst (fst e)) g = false) by (destruct (same_path (fst (fst e)) g) eqn:Es; [apply same_path_true in Es; rewrite Es, within_refl in Oe; discriminate | reflexivity]).
      unfold strictly in E |- *. rewrite Wi by assumption. rewrite E, Ne. simpl.
      destruct (within m (group_of (snd e)) g) eqn:Eg; [| reflexivity]. exfalso.
      destruct (find_group m (fst (fst e))) as [he |] eqn:Ehe; [| contradiction].
      destruct e as [[a0 k0] t0]. cbn [fst snd] in *. pose proof (Wp a0 k0 t0 he He Ehe) as Up0.
      pose proof (within_up_of m a0 G T Fe Wf Nae) as Wu. unfold up_of in Wu. rewrite Ehe, <- Up0 in Wu.
      assert (Ft0 : found m (group_of t0)) by (rewrite Up0; pose proof (found_up m a0 T Fe) as Fu0; unfold up_of in Fu0; rewrite Ehe in Fu0; exact Fu0).
      rewrite (Ap _ Ft0 Wu) in Eg. discriminate.
    + destruct (within m (fst (fst e)) g) eqn:Ew.
      * destruct (same_path (fst (fst e)) g) eqn:Es.
        -- apply same_path_true in Es. unfold strictly. rewrite Es, Gg2. simpl. reflexivity.
        -- rewrite orb_false_l. destruct e as [[a0 k0] t0]. cbn [fst snd] in *.
           destruct (find_group m a0) as [he |] eqn:Ehe; [| contradiction]. pose proof (Wp a0 k0 t0 he He Ehe) as Up0.
           assert (Na : a0 <> g) by (intro E0; subst a0; rewrite same_path_refl in Es; discriminate).
           pose proof (within_up_of m a0 g T Fe Ew Na) as Wu. unfold up_of in Wu. rewrite Ehe, <- Up0 in Wu. rewrite Wu. reflexivity.
      * unfold strictly in E |- *. rewrite (Wi _ G Fe Ew), E. rewrite andb_false_r. reflexivity.
  - change (aside m2) with (filter (fun e => negb (within m (trial_of e) g)) (aside m)). rewrite filter_filter_and.
    apply Permutation_refl'; apply filter_ext_in. intros e He.
    assert (Fe : found m (trial_of e)) by (destruct (proj1 Al e He) as (h & Eh & _); unfold found; rewrite Eh; discriminate).
    destruct (strictly m (trial_of e) G) eqn:E.
    + pose proof E as E'. apply strictly_iff in E' as [Wf _]. rewrite (Ap _ Fe Wf). simpl. unfold strictly in E |- *. rewrite Wi by (try exact Fe; apply (Ap _ Fe Wf)). exact E.
    + destruct (within m (trial_of e) g) eqn:E2; simpl; [reflexivity |]. unfold strictly in E |- *. rewrite Wi by assumption. exact E.
  - intros r0 f Hr Rf. apply (made_inside_kept m m2 G (home m G) r0 f W W2 Tr Tr2 (fun b E => E) FG HF Hr); [| | | exact Rf].
    + intros h Hin Hw. assert (Fh : found m (gid h)) by (apply group_found; assumption).
      change (groups m2) with (Group g (up_of m g) (Round q key y (Task (prog_of st) (stack st) (scope_of st) (forces_of st) ((key, Some y) :: tl (open_of st)) g (place_of st) (stage_of st))) [] [] None [] []
                               :: filter (fun h => negb (within m (gid h) g)) (groups m)).
      right. apply filter_In. split; [exact Hin | rewrite (ApF _ Fh Hw); reflexivity].
    + intros h Hin Hw. try (change (home m G) with (home m G) in Hw).
      assert (E1 : find_group m2 (gid h) = Some h) by (apply find_group_in; assumption).
      destruct (list_eq_dec Nat.eq_dec (gid h) g) as [Eg | Nh].
      * exfalso. rewrite Eg in Hw.
        destruct Fgg as (hn & En & Gn & Un).
        assert (Fg2' : found m2 g) by (unfold found; rewrite En; discriminate).
        rewrite (within_step m2 g _ T2 Fg2' Ng) in Hw. unfold up_of in Hw. rewrite En, Un in Hw.
        apply orb_true_iff in Hw as [Hw | Hw].
        -- apply same_path_true in Hw. rewrite <- Hw, within_refl in H1. discriminate.
        -- assert (Fu : found m (up_of m g)) by (apply found_up; assumption).
           rewrite (Wi _ _ Fu (up_not_within m g T Fg Ng)) in Hw.
           rewrite (within_step m g _ T Fg Ng), Hw, orb_true_r in H1. discriminate.
      * destruct (Back (gid h) ltac:(unfold found; rewrite E1; discriminate) Nh) as [Fh Oh].
        rewrite (Fg2 _ Nh), Oh in E1. apply find_group_some in E1 as [Hin0 _].
        split; [exact Hin0 | rewrite <- (Wi _ _ Fh Oh); exact Hw].
    + intros x a0 Fx Hx. apply Wi; [exact Fx | apply ApF; assumption].
Qed.

Lemma inside_off_home m a g G :
  tree m -> found m a -> found m G -> within m a g = true -> within m G g = false -> within m g (home m G) = false ->
  within m a (home m G) = false.
Proof.
  intros T Fa FG Wa Ou H1. destruct (within m a (home m G)) eqn:E; [| reflexivity]. exfalso.
  destruct (comparable_within m a g (home m G) T Fa Wa E) as [C | C]; [congruence |].
  assert (Wg : within m G g = true) by (apply (within_trans m G (home m G) g T FG); [apply within_iff, home_in | exact C]).
  congruence.
Qed.

Lemma kept_plan m g h p G :
  let m2 := do_plan m g p in
  reached m -> reached m2 -> find_group m g = Some h -> g <> [] -> plan_of m g h = Some p ->
  found m G -> G <> [] -> within m g G = false -> within m G g = false ->
  within m g (home m G) = false -> (kind_of m g = Trial -> within m (home m G) (frame_of m g) = false) ->
  kept_for m m2 G.
Proof.
  intros m2 R R2 Hg Ng Pl FG NG Ogu Ou H1 H2.
  destruct (gctx m R) as (W & P & X & L & Tr & I & Rt & Sh).
  destruct (gctx m2 R2) as (W2 & P2 & _ & _ & Tr2 & _).
  pose proof W as (T & Nm & _).
  assert (Fg : found m g) by (unfold found; congruence).
  pose proof (plan_facts m g h p T Fg Pl) as Pf.
  subst m2. destruct p as [i t b0 k | j' t | sa c w r0 | v | q key y st | cf]; simpl.
  - destruct Pf as (Hi & Ep & Gt & Op).
    assert (Ft : found m (group_of t)) by (apply (tasks_in m t W); eapply nth_error_In; eassumption).
    assert (Wt : within m (group_of t) g = true) by (rewrite <- Gt; apply attempt_of_within).
    assert (Nt : group_of t <> []) by (apply X; eapply nth_error_In; eassumption).
    destruct (apart_inside m (group_of t) g G T Ft FG Wt Ou Ogu) as [Otu Out].
    apply (kept_open m i t b0 k G W W2 Tr Tr2 Rt Sh Hi Nt FG NG Otu Out (inside_off_home m _ g G T Ft FG Wt Ou H1)).
  - destruct Pf as (e' & Ej & Et & Eg). rewrite <- Et.
    assert (Fe : found m (fst (fst e'))) by (apply W; eapply nth_error_In; eassumption).
    assert (We : within m (fst (fst e')) g = true) by (rewrite <- Eg; apply attempt_of_within).
    destruct (apart_inside m (fst (fst e')) g G T Fe FG We Ou Ogu) as [Oeu _].
    apply (kept_choose m j' e' G W FG Ej); [apply Sh; eapply nth_error_In; eassumption | exact Oeu].
  - simpl in Pf. destruct Pf as [Cg Fc]. apply (said_kept_for m sa).
    destruct (apart_inside m c g G T Fc FG Cg Ou Ogu) as [Ocu Ouc].
    assert (Nc : c <> []) by (apply (within_root_found m g c T Fg Ng Cg)).
    apply kept_ended; [apply said_wf; exact W | exact W2 | apply said_gives_back_inside; [apply W | exact I] |
                       apply said_tries; exact Tr | exact Tr2 | exact Rt | exact FG | exact Fc | exact Nc | | ].
    + rewrite said_within, said_home. apply (inside_off_home m c g G T Fc FG Cg Ou H1).
    + rewrite said_within. exact Ouc.
  - assert (W2' : wf improve (keep (Machine (tasks m) (groups m) (awaiting m) (items m) (aside m) (verdicts m) (said m) (steps m)) g v))
      by (rewrite machine_eta; exact W2).
    assert (Tr2' : tries (keep (Machine (tasks m) (groups m) (awaiting m) (items m) (aside m) (verdicts m) (said m) (steps m)) g v))
      by (rewrite machine_eta; exact Tr2).
    assert (Kg : no_round (kind_of m g)) by (unfold kind_of; rewrite Hg; exact Pf).
    assert (OFk : within m (home m G) (frame_of m g) = false).
    { destruct (kind_of m g) eqn:Kg'; try contradiction; try (apply H2; reflexivity);
        rewrite (frame_of_not_through m g T (through_root m Rt) Fg) by (unfold through; rewrite Kg'; reflexivity);
        (destruct (within m (home m G) g) eqn:E; [| reflexivity]); exfalso;
        assert (WG : within m G g = true) by (apply (within_trans m G (home m G) g T FG); [apply within_iff, home_in | exact E]); congruence. }
    pose proof (kept_keep m (tasks m) (verdicts m) g v G W W2' Kg L Tr Rt FG NG Fg Ng Ogu Ou H1 OFk Sh
                  (fun t Ht => tasks_in m t W Ht) (Permutation_refl _) (fun b0 E => E) Tr2') as K.
    rewrite machine_eta in K. exact K.
  - apply (kept_again m g q key y st G W W2 Tr Tr2 FG Fg Ng Ogu Ou H1).
  - apply (kept_freeze m g cf G W Fg FG Ogu Ou).
Qed.

(* A group's frame is never Root: right under Root are only blocks' groups,
   which are frames. *)
Lemma frame_not_root m g : sees m -> tree m -> found m g -> g <> [] -> frame_of m g <> [].
Proof.
  intros P T. revert g. apply (tree_ind m (fun g => g <> [] -> frame_of m g <> []) T); [intro N; contradiction |].
  intros y Fy Ny IH _. rewrite (frame_of_cons m y T (through_root m (sees_root improve m P)) Fy Ny).
  destruct (through m y) eqn:Ty; [| exact Ny]. apply IH. intro Eu.
  destruct (find_group m y) as [hy |] eqn:Ey; [| contradiction]. pose proof Ey as Ey'. apply find_group_some in Ey' as [Iny Gy].
  destruct (sees_under improve m P hy Iny ltac:(rewrite Gy; exact Ny) ltac:(unfold up_of in Eu; rewrite Ey in Eu; exact Eu)) as [q Kq].
  unfold through, kind_of in Ty. rewrite Ey, Kq in Ty. discriminate.
Qed.

(* After a group's step, a task outside the group decides and does the
   same step. *)
Lemma task_after_plan m g h p j u e j2 :
  let m2 := do_plan m g p in
  reached m -> reached m2 -> find_group m g = Some h -> g <> [] -> plan_of m g h = Some p ->
  nth_error (tasks m) j = Some u -> step_task m j u <> None -> within m (group_of u) g = false -> nth_error (tasks m2) j2 = Some u ->
  decide m j u = Some e -> decide m2 j2 u = Some e /\ resolve m2 u e = resolve m u e.
Proof.
  intros m2 R R2 Hg Ng Pl Hj Su Ou Hj2 D.
  destruct (gctx m R) as (W & P & X & L & Tr & I & Rt & Sh). destruct (gctx_rounds m R) as (Sb & Rth & Lw).
  destruct (gctx m2 R2) as (W2 & P2 & _).
  pose proof W as (T & Nm & _ & _ & _ & _ & _ & _ & _ & G & _ & _ & A & _). pose proof W2 as (T2 & Nm2 & _).
  set (gu := group_of u) in *.
  assert (Hu : In u (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Fu : found m gu) by (apply (tasks_in m u W Hu)).
  assert (Fg : found m g) by (unfold found; congruence).
  assert (Nu : gu <> []) by (apply X; exact Hu).
  pose proof (plan_facts m g h p T Fg Pl) as Pf.
  assert (Gr : grown m m2 gu).
  { subst m2. destruct p as [i t b k | j' t | sa c w r | v | q key y st | cf]; simpl.
    - destruct Pf as (Hi & Ep & Gt & Op).
      assert (Ft : found m (group_of t)) by (apply (tasks_in m t W); eapply nth_error_In; eassumption).
      assert (Wt : within m (group_of t) g = true) by (rewrite <- Gt; apply attempt_of_within).
      assert (Nt : group_of t <> []) by (apply X; eapply nth_error_In; eassumption).
      apply (grown_open m i t b k gu (sees_makers improve m P) (sees_reads improve m P) (sees_reads improve _ P2) T T2 Nm2 Ft Nt Fu).
      destruct (within m gu (group_of t)) eqn:E; [| reflexivity]. rewrite (within_trans m gu _ g T Fu E Wt) in Ou. discriminate.
    - destruct Pf as (e' & Ej & Et & Eg). rewrite <- Et. apply grown_choose; [exact (sees_reads improve m P) | exact T | exact Fu].
    - simpl in Pf. destruct Pf as [Cg Fc]. apply (grown_unsaid m sa).
      assert (Ouc : within m gu c = false).
      { destruct (within m gu c) eqn:E; [| reflexivity]. rewrite (within_trans m gu c g T Fu E Cg) in Ou. discriminate. }
      apply (grown_drop improve laws (with_said m sa) c w r gu); [apply said_reads_join; exact (sees_reads improve m P) |
        exact (sees_reads improve _ P2) | exact (sees_makers improve _ (said_sees m sa P)) | exact A | exact Nm2 | apply said_tree; exact T | exact T2 | exact Fu |].
      rewrite said_within. exact Ouc.
    - apply grown_keep; [exact W | unfold kind_of; rewrite Hg; exact Pf | exact (sees_makers improve m P) | exact (sees_reads improve m P) |
                         exact (sees_reads improve _ P2) | exact T2 | exact Tr | exact Fg | exact Ng | exact Fu | exact Ou].
    - apply (grown_again m g q key y st gu (sees_makers improve m P) (sees_reads improve m P) (sees_reads improve _ P2) T T2 Ng Fu Ou).
    - apply (grown_freeze m g cf gu Nm (sees_reads improve m P) T Fu). }
  assert (Ba : forall b r, e = eLeave b r -> block_alone m j gu = true -> up_of m gu = [] ->
                           block_alone m2 j2 gu = true /\ up_of m2 gu = []).
  { intros b r E0 B Uu.
    assert (Uu2 : up_of m2 gu = up_of m gu).
    { pose proof W2 as (T2' & _ & _ & _ & _ & _ & _ & _ & _ & G2 & _).
      apply (grown_up_of improve m m2 gu Gr T2'); [apply (tasks_found m2 u G2); eapply nth_error_In; eassumption | exact Nu]. }
    split; [| rewrite Uu2; exact Uu].
    assert (Ogu : within m g gu = false).
    { pose proof B as B'. apply (block_alone_iff whole cells_of shape_of rule declare) in B' as (_ & B2 & _).
      pose proof Hg as Hg'. apply find_group_some in Hg' as [Hin Gh].
      pose proof (B2 h Hin) as S. rewrite Gh in S. unfold strictly in S.
      destruct (within m g gu) eqn:E; [| reflexivity]. destruct (same_path g gu) eqn:Es; [| discriminate].
      apply same_path_true in Es. rewrite Es, within_refl in Ou. discriminate. }
    apply (block_alone_kept m m2 j j2 u Nm Nm2); [| exact Hj | exact Hj2 | exact B].
    destruct (find_group m gu) as [hgu |] eqn:Egu; [| contradiction]. pose proof Egu as Egu'. apply find_group_some in Egu' as [Ingu Ggu].
    assert (Uh : up hgu = []) by (fold gu in Uu; unfold up_of in Uu; rewrite Egu in Uu; exact Uu).
    destruct (sees_under improve m P hgu Ingu ltac:(rewrite Ggu; exact Nu) Uh) as [q Kq].
    assert (Hgu : home m gu = gu) by (unfold home, kind_of; rewrite Egu, Kq; reflexivity).
    apply (kept_plan m g h p gu R R2 Hg Ng Pl Fu Nu Ogu Ou); rewrite Hgu; [exact Ogu |].
    intro Kt. destruct (within m gu (frame_of m g)) eqn:E; [| reflexivity]. exfalso.
    apply within_iff in E. rewrite (chain_under_root m gu T Fu Nu Uu) in E. destruct E as [E | [E | []]].
    - rewrite E in Ogu. rewrite (proj2 (within_iff m g (frame_of m g)) (frame_of_in m g)) in Ogu. discriminate.
    - apply (frame_not_root m g P T Fg Ng). symmetry. exact E. }
  split.
  - apply (decide_grown improve final whole cells_of shape_of rule declare laws kept m m2 j j2 u e Gr Ba D).
  - apply resolve_same.
    + apply (attempt_of_grown improve m m2 gu Gr).
    + intros g' r p' E. subst e. destruct (decide_main improve final cells_of shape_of rule declare m j u g' r p' D) as [rest Su'].
      rewrite <- (decide_main_group improve final cells_of shape_of rule declare m j u g' r p' D). fold gu.
      pose proof Gr as (_ & _ & _ & _ & Ck & _). apply (proj2 (Ck gu (chain_head m gu))).
    + intros c v ts E. subst e.
      destruct (decide_tell improve final cells_of shape_of rule declare m j u c v ts D) as [Mh _].
      apply (told_after_plan m g h p gu c v W W2 P P2 L Tr Rt Sb Hg Ng Pl Fu Ou); [exists j, u; split; [exact Hj | split; [exact Su | reflexivity]] | exact Mh].
Qed.

(* ------------------------------------------------------------ a task and a group *)

Lemma reached_next m m' : reached m -> does improve final whole cells_of shape_of rule declare m m' -> reached m'.
Proof. apply reached_does. Qed.

(* A task that steps is outside every settled group. *)
Lemma step_outside m g j u m1 :
  settled m g = true -> nth_error (tasks m) j = Some u -> step_task m j u = Some m1 -> within m (group_of u) g = false.
Proof.
  intros S Hj St. unfold Machine.settled, Machine.stable, Machine.stable_in in S. apply andb_true_iff in S as [S _].
  rewrite forallb_forall in S. specialize (S (j, u) (nth_in_indexed _ _ _ Hj)). simpl in S.
  destruct (within m (group_of u) g); [| reflexivity]. simpl in S. unfold Machine.can_step in S. rewrite St in S. discriminate.
Qed.

(* A task outside [g] is there after [g]'s step. *)
Lemma task_in_plan m g h p u :
  wf improve m -> find_group m g = Some h -> g <> [] -> plan_of m g h = Some p ->
  In u (tasks m) -> within m (group_of u) g = false -> In u (tasks (do_plan m g p)).
Proof.
  intros W Hg Ng Pl Hu Ou. pose proof W as (T & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A & _).
  assert (Fg : found m g) by (unfold found; congruence).
  assert (Nug : group_of u <> g) by (intro E; rewrite E, within_refl in Ou; discriminate).
  pose proof (plan_facts m g h p T Fg Pl) as Pf. destruct p as [i t b k | j t | sa c w r | v | q key y st | cf]; unfold do_plan.
  - destruct Pf as (Hi & _ & Gt & _).
    assert (Wt : within m (group_of t) g = true) by (rewrite <- Gt; apply attempt_of_within).
    assert (Nut : group_of u <> group_of t) by (intro E; rewrite E, Wt in Ou; discriminate).
    rewrite (proj1 (open_fields m i t b k)). right. apply in_map_iff. exists u.
    split; [apply rehome_task_same; exact Nut |].
    apply In_nth_error in Hu as [j' Hj']. destruct (Nat.eq_dec i j') as [<- | Ne].
    + rewrite Hi in Hj'. injection Hj' as <-. contradiction.
    + apply (in_without _ _ _ _ Ne Hj').
  - right. exact Hu.
  - destruct Pf as [Cg _]. apply (in_drop_tasks (with_said m sa) c w r u A Hu). rewrite said_within.
    destruct (within m (group_of u) c) eqn:E; [| reflexivity].
    rewrite (within_trans m _ c g T (tasks_in m u W Hu) E Cg) in Ou. discriminate.
  - pose proof Hg as Hg'. apply find_group_some in Hg' as [Hin Gh].
    assert (Fu' : found m (up h)) by (destruct T as (_ & _ & Tu & _); apply (Tu h Hin); rewrite Gh; exact Ng).
    destruct (find_group m (up h)) as [hu |] eqn:Eu; [| contradiction].
    rewrite (proj1 (keep_fields m g v h hu (wf_keepable m W) Pf Hg Ng Eu)). apply in_or_app. right.
    apply in_map_iff. exists u. split; [apply rehome_task_same; exact Nug | exact Hu].
  - unfold again, cleared. cbn [tasks]. right. apply filter_In. split; [exact Hu | rewrite Ou; reflexivity].
  - destruct (proj2 (proj2 (proj2 (proj2 (proj2 (freeze_parts m g cf)))))) as [-> | [v ->]]; [exact Hu |].
    apply in_map_iff. exists u. split; [apply answered_off; exact Ou | exact Hu].
Qed.

Local Abbreviation leave_ok := (leave_ok improve).


(* The step of a group, where an edit keeps what it reads, is still
   enabled after the edit, as the same plan. *)
Lemma group_after_reads m m1 g h p :
  reached m -> reached m1 -> reads_kept m m1 g -> find_group m g = Some h -> g <> [] -> settled m g = true -> plan_of m g h = Some p ->
  exists p1, plan_like m m1 p p1 /\ does improve final whole cells_of shape_of rule declare m1 (do_plan m1 g p1).
Proof.
  intros R R1 K Hg Ng Sg Pl.
  destruct (gctx m R) as (W & P & _ & _ & _ & _ & Rt & _). destruct (gctx m1 R1) as (W1 & P1 & _ & _ & _ & _ & Rt1 & _).
  destruct (gctx_rounds m R) as (_ & Rth & _).
  assert (Fg : found m g) by (unfold found; congruence).
  destruct (frame_step_reads m m1 g h p W W1 Rt Rt1 Rth Fg K Sg Hg Pl) as (S1 & h1 & Hg1 & Gid & p1 & Pl1 & Lk).
  exists p1. split; [exact Lk |].
  pose proof Hg1 as Hg1'. apply find_group_some in Hg1' as [Hin1 Gh1].
  pose proof Hg as Hg'. apply find_group_some in Hg' as [_ Gh].
  apply (does_group improve final whole cells_of shape_of rule declare m1 h1); [exact Hin1 | rewrite Gid, Gh; exact Ng |].
  rewrite Gid, Gh, (group_step_plan m1 g), S1, Hg1, Pl1. reflexivity.
Qed.

(* The step of a group, where an edit outside it keeps what it reads, is
   still enabled after the edit, as the same plan. *)
Lemma group_after m m1 g h p :
  reached m -> reached m1 -> kept_for m m1 g -> find_group m g = Some h -> g <> [] -> settled m g = true -> plan_of m g h = Some p ->
  exists p1, plan_like m m1 p p1 /\ does improve final whole cells_of shape_of rule declare m1 (do_plan m1 g p1).
Proof.
  intros R R1 K Hg Ng Sg Pl.
  destruct (gctx m R) as (W & _ & _ & _ & _ & _ & Rt & _). destruct (gctx m1 R1) as (W1 & _).
  assert (Fg : found m g) by (unfold found; congruence).
  apply (group_after_reads m m1 g h p R R1 (kept_for_reads m m1 g W W1 Rt Fg K) Hg Ng Sg Pl).
Qed.


(* ------------------------------------------------------------ two groups *)

(* A settled group has no stable group inside it but a round that defers,
   so two groups with a step are never one inside the other. *)
Lemma settled_apart m g k hk :
  deferring m hk = false -> settled m g = true -> settled m k = true -> In hk (groups m) -> gid hk = k -> k <> g -> within m k g = false.
Proof.
  intros Dk Sg Sk Hin Hid Ne. destruct (within m k g) eqn:E; [| reflexivity]. exfalso.
  unfold Machine.settled in Sg, Sk. apply andb_true_iff in Sg as [_ Sg]. apply andb_true_iff in Sk as [Sk _].
  rewrite forallb_forall in Sg. specialize (Sg hk Hin). rewrite Hid in Sg.
  assert (St : strictly m k g = true) by (apply strictly_iff; auto).
  rewrite St, Sk, Dk in Sg. discriminate.
Qed.


(* A group's step from a reached machine, as its plan. *)
Lemma group_step_reached m h m1 :
  reached m -> In h (groups m) -> gid h <> [] -> group_step m (gid h) = Some m1 ->
  settled m (gid h) = true /\ find_group m (gid h) = Some h /\ exists p, plan_of m (gid h) h = Some p /\ m1 = do_plan m (gid h) p.
Proof.
  intros R Hin Nh G. destruct (gctx m R) as (W & P & _).
  assert (Hg : find_group m (gid h) = Some h) by (apply find_group_in; [apply W | exact Hin]).
  rewrite (group_step_plan m (gid h)) in G. destruct (settled m (gid h)) eqn:S; [| discriminate].
  rewrite Hg in G. destruct (plan_of m (gid h) h) as [p |] eqn:Pl; [| discriminate]. injection G as <-.
  split; [reflexivity | split; [exact Hg | exists p; split; reflexivity]].
Qed.


(* ------------------------------------------------------------ steps that commute: an item chosen *)

Definition chose m j (e : item) := with_items (with_tasks m (snd e :: tasks m)) (without j (items m)).

Lemma perm_without_cons {A} (l : list A) i x y :
  nth_error l i = Some x -> Permutation (y :: l) (x :: y :: without i l).
Proof. intro H. eapply Permutation_trans; [apply perm_skip, (without_perm _ _ _ H) | apply perm_swap]. Qed.

Lemma perm_without_app {A} (a l : list A) i x : nth_error l i = Some x -> Permutation (a ++ l) (x :: a ++ without i l).
Proof. intro H. eapply Permutation_trans; [apply Permutation_app_head, (without_perm _ _ _ H) | apply Permutation_sym, Permutation_middle]. Qed.

(* An item chosen, and a simple step of a task. *)
Lemma choose_simple_alike m j0 (e : item) j1 j u ts gn k ng nw ni j2 :
  let mS := do_edit m j (Simple ts gn k ng nw ni) in
  names_once mS ->
  nth_error (items m) j0 = Some e -> nth_error (items mS) j1 = Some e ->
  nth_error (tasks m) j = Some u -> nth_error (tasks (chose m j0 e)) j2 = Some u ->
  alike (chose mS j1 e) (do_edit (chose m j0 e) j2 (Simple ts gn k ng nw ni)).
Proof.
  intros mS N Hj0 Hj1 Hj Hj2.
  apply alike_by_find; [exact N | exact N | | apply Permutation_refl | | apply up_to_refl, aside_alike_refl | apply Permutation_refl |
                        intro x; apply opt_alike_refl].
  - simpl. assert (Pw : Permutation (without j2 (snd e :: tasks m)) (snd e :: without j (tasks m)))
      by (apply (without_of_perm _ _ j2 u Hj2); apply perm_without_cons; exact Hj).
    rewrite Pw. apply Permutation_middle.
  - simpl. apply (without_of_perm _ _ j1 e Hj1). apply perm_without_app. exact Hj0.
Qed.

Lemma groups_within m m1 x a : groups m1 = groups m -> within m1 x a = within m x a.
Proof. intro E. unfold within. rewrite (proj2 (same_groups_reads m m1 E)). reflexivity. Qed.

Lemma groups_held m m1 g f : groups m1 = groups m -> held m1 g f = held m g f.
Proof.
  intro E. change (held m1 g f) with (held_in improve m1 (visible m1 g f) f). change (held m g f) with (held_in improve m (visible m g f) f).
  rewrite (groups_visible m m1 g f E). unfold held_in. f_equal. apply map_ext. intro y. unfold layer_of, find_group. rewrite E. reflexivity.
Qed.

Lemma groups_held_whole m m1 g f : groups m1 = groups m -> held_whole m1 g f = held_whole m g f.
Proof. intro E. apply held_whole_eq, groups_held, E. Qed.

Lemma notin_same_groups m m' c x : groups m' = groups m -> notin m' c x = notin m c x.
Proof. intro G. unfold notin, within. rewrite (proj2 (same_groups_reads m m' G)). reflexivity. Qed.

(* An item chosen, and a group apart from it ended. *)
Lemma choose_ended_alike m j0 (e : item) j1 c w r :
  asides_fresh m -> names_once (ended m c w r) ->
  nth_error (items m) j0 = Some e -> nth_error (items (ended m c w r)) j1 = Some e ->
  within m (fst (fst e)) c = false -> within m (group_of (snd e)) c = false ->
  alike (chose (ended m c w r) j1 e) (ended (chose m j0 e) c w r).
Proof.
  intros A N Hj0 Hj1 O1 O2.
  destruct (drop_fields m c w r A) as (Dt & Dg & Dw & Di & Dx & Dv).
  destruct (drop_fields (chose m j0 e) c w r A) as (Et & Eg & Ew & Ei & Ex & Ev).
  assert (Nt : forall x, notin (chose m j0 e) c x = notin m c x) by (intro x; apply notin_same_groups; reflexivity).
  change (back_of (chose m j0 e) c) with (back_of m c) in *. change (awaiting (chose m j0 e)) with (awaiting m) in *.
  change (aside (chose m j0 e)) with (aside m) in *. change (dropped_verdicts (chose m j0 e) c r) with (dropped_verdicts m c r) in Ev.
  change (groups (chose m j0 e)) with (groups m) in Eg.
  rewrite (filter_ext (fun h => notin (chose m j0 e) c (gid h)) (fun h => notin m c (gid h))) in Eg by (intro; apply Nt).
  rewrite (filter_ext (fun e0 => same_path (fst (fst e0)) c || notin (chose m j0 e) c (group_of (snd e0)))
                      (fun e0 => same_path (fst (fst e0)) c || notin m c (group_of (snd e0)))) in Ew by (intro; rewrite Nt; reflexivity).
  rewrite (filter_ext (fun e0 => notin (chose m j0 e) c (trial_of e0)) (fun e0 => notin m c (trial_of e0))) in Ex by (intro; apply Nt).
  assert (Ng : groups (ended (chose m j0 e) c w r) = groups (ended m c w r)) by (rewrite Eg, Dg; reflexivity).
  apply alike_by_find.
  - exact N.
  - unfold names_once. rewrite Ng. exact N.
  - unfold chose at 1. simpl. rewrite Dt, Et. simpl.
    rewrite (filter_ext (fun t => notin (chose m j0 e) c (group_of t)) (fun t => notin m c (group_of t))) by (intro; apply Nt).
    rewrite Nt. replace (notin m c (group_of (snd e))) with true by (unfold notin; rewrite O2; reflexivity). rewrite !app_assoc. apply Permutation_middle.
  - unfold chose at 1. simpl. rewrite Dw, Ew. apply Permutation_refl.
  - unfold chose at 1. simpl. rewrite Di, Ei.
    rewrite (filter_ext (fun e0 => notin (chose m j0 e) c (fst (fst e0))) (fun e0 => notin m c (fst (fst e0)))) by (intro; apply Nt).
    apply (without_of_perm _ _ j1 e); [rewrite <- Di; exact Hj1 |].
    eapply Permutation_trans; [apply Permutation_app_head |].
    + pose proof (without_perm _ _ _ Hj0) as P. apply (Permutation_filter (fun e0 => notin m c (fst (fst e0)))) in P. simpl in P.
      replace (notin m c (fst (fst e))) with true in P by (unfold notin; rewrite O1; reflexivity). exact P.
    + apply Permutation_sym, Permutation_middle.
  - unfold chose at 1. simpl. rewrite Dx, Ex. apply up_to_refl, aside_alike_refl.
  - unfold chose at 1. simpl. rewrite Dv, Ev. apply Permutation_refl.
  - intro x. unfold find_group. unfold chose at 1. simpl. rewrite Ng. apply opt_alike_refl.
Qed.

Lemma keepable_chose m j e : keepable m -> keepable (chose m j e).
Proof. apply keepable_same; reflexivity. Qed.

(* An item chosen beside a group kept, a trial or a round: the tasks
   that stay after the choice are those before it and the chosen one. *)
Lemma choose_kept_as m j0 (e : item) j1 K K' k hk hu v a ts ts' :
  kept_as m K k hk hu v a ts -> kept_as (chose m j0 e) K' k hk hu v a ts' -> Permutation ts' (snd e :: ts) ->
  names_once (chose K j1 e) -> names_once K' ->
  nth_error (items m) j0 = Some e -> nth_error (items K) j1 = Some e ->
  fst (fst e) <> k -> group_of (snd e) <> k ->
  alike (chose K j1 e) K'.
Proof.
  intros (Kt & Kw & Ki & Kx & Kv & L & FL & Kf) (Ct & Cw & Ci & Cx & Cv & L' & FL' & Cf) P N1 N2 Hj0 Hj1 E1 E2.
  assert (Re : rehome_item k (up hk) e = e).
  { destruct e as [[a0 sx] t]. simpl in *. unfold rehome_item, into. destruct (same_path a0 k) eqn:E; [apply same_path_true in E; contradiction |].
    rewrite rehome_task_same by exact E2. reflexivity. }
  apply alike_by_find; [exact N1 | exact N2 | | | | | |].
  - unfold chose at 1. cbn [tasks with_items with_tasks]. rewrite Kt, Ct.
    eapply Permutation_trans; [| apply Permutation_app_head, Permutation_map, Permutation_sym, P]. cbn [map].
    rewrite (rehome_task_same k (up hk) (snd e) E2). apply Permutation_middle.
  - unfold chose at 1. cbn [awaiting with_items with_tasks]. rewrite Kw, Cw. apply Permutation_refl.
  - unfold chose at 1. cbn [items with_items with_tasks]. rewrite Ki, Ci. change (items (chose m j0 e)) with (without j0 (items m)).
    apply (without_of_perm _ _ j1 e); [rewrite <- Ki; exact Hj1 |].
    apply Permutation_trans with (map (rehome_item k (up hk)) (e :: without j0 (items m))).
    + apply Permutation_map. apply without_perm. exact Hj0.
    + simpl. rewrite Re. apply Permutation_refl.
  - unfold chose at 1. cbn [aside with_items with_tasks]. rewrite Kx, Cx. apply up_to_refl, aside_alike_refl.
  - unfold chose at 1. cbn [verdicts with_items with_tasks]. rewrite Kv, Cv. apply Permutation_refl.
  - intro x. unfold chose at 1. change (find_group (with_items (with_tasks K (snd e :: tasks K)) (without j1 (items K))) x)
      with (find_group K x). rewrite Kf, Cf.
    destruct (same_path x k); [exact Logic.I |]. destruct (same_path x (up hk)).
    + simpl. unfold group_alike, layer_alike. simpl. repeat split; try reflexivity; try tauto. intro f. rewrite FL, FL'. reflexivity.
    + apply opt_alike_refl.
Qed.

(* An item chosen, and a group apart from it kept. *)
Lemma choose_keep_alike m j0 (e : item) j1 k v hk hu :
  keepable m -> no_round (kind hk) -> find_group m k = Some hk -> k <> [] -> find_group m (up hk) = Some hu ->
  names_once (chose (keep m k v) j1 e) -> names_once (keep (chose m j0 e) k v) ->
  nth_error (items m) j0 = Some e -> nth_error (items (keep m k v)) j1 = Some e ->
  fst (fst e) <> k -> group_of (snd e) <> k ->
  alike (chose (keep m k v) j1 e) (keep (chose m j0 e) k v).
Proof.
  intros Kp U Hk Nk Hu N1 N2 Hj0 Hj1 E1 E2.
  apply (choose_kept_as m j0 e j1 (keep m k v) (keep (chose m j0 e) k v) k hk hu v (keep_at hk) (tasks m) (tasks (chose m j0 e))
           (keep_fields m k v hk hu Kp U Hk Nk Hu) (keep_fields (chose m j0 e) k v hk hu (keepable_chose m j0 e Kp) U Hk Nk Hu)
           (Permutation_refl _) N1 N2 Hj0 Hj1 E1 E2).
Qed.

(* Two items chosen in two groups. *)
Lemma choose_choose_alike m j0 (e0 : item) j1 (e1 : item) j1' j0' :
  names_once m -> j0 <> j1 ->
  nth_error (items m) j0 = Some e0 -> nth_error (items m) j1 = Some e1 ->
  nth_error (items (chose m j0 e0)) j1' = Some e1 -> nth_error (items (chose m j1 e1)) j0' = Some e0 ->
  alike (chose (chose m j0 e0) j1' e1) (chose (chose m j1 e1) j0' e0).
Proof.
  intros N Ne H0 H1 H1' H0'. destruct (two_positions (items m) j0 j1 e0 e1 Ne H0 H1) as (R & P0 & P1).
  apply alike_by_find; [exact N | exact N | simpl; apply perm_swap | apply Permutation_refl | | apply up_to_refl, aside_alike_refl |
                        apply Permutation_refl | intro x; apply opt_alike_refl].
  simpl. eapply Permutation_trans; [apply (without_of_perm _ _ j1' e1 H1' P0) |].
  apply Permutation_sym. apply (without_of_perm _ _ j0' e0 H0' P1).
Qed.

(* A group ended around an item chosen: the end alone. *)
Lemma ended_absorbs_choose m j0 (e : item) c w r :
  asides_fresh m -> names_once (ended m c w r) ->
  nth_error (items m) j0 = Some e -> within m (fst (fst e)) c = true -> within m (group_of (snd e)) c = true ->
  alike (ended (chose m j0 e) c w r) (ended m c w r).
Proof.
  intros A N Hj0 W1 W2.
  destruct (drop_fields m c w r A) as (Dt & Dg & Dw & Di & Dx & Dv).
  destruct (drop_fields (chose m j0 e) c w r A) as (Et & Eg & Ew & Ei & Ex & Ev).
  assert (Nt : forall x, notin (chose m j0 e) c x = notin m c x) by (intro x; apply notin_same_groups; reflexivity).
  change (back_of (chose m j0 e) c) with (back_of m c) in *. change (awaiting (chose m j0 e)) with (awaiting m) in *.
  change (aside (chose m j0 e)) with (aside m) in *. change (dropped_verdicts (chose m j0 e) c r) with (dropped_verdicts m c r) in Ev.
  change (groups (chose m j0 e)) with (groups m) in Eg.
  rewrite (filter_ext (fun h => notin (chose m j0 e) c (gid h)) (fun h => notin m c (gid h))) in Eg by (intro; apply Nt).
  rewrite (filter_ext (fun e0 => same_path (fst (fst e0)) c || notin (chose m j0 e) c (group_of (snd e0)))
                      (fun e0 => same_path (fst (fst e0)) c || notin m c (group_of (snd e0)))) in Ew by (intro; rewrite Nt; reflexivity).
  rewrite (filter_ext (fun e0 => notin (chose m j0 e) c (trial_of e0)) (fun e0 => notin m c (trial_of e0))) in Ex by (intro; apply Nt).
  assert (Ng : groups (ended (chose m j0 e) c w r) = groups (ended m c w r)) by (rewrite Eg, Dg; reflexivity).
  apply alike_by_find.
  - unfold names_once. rewrite Ng. exact N.
  - exact N.
  - rewrite Dt, Et. simpl.
    rewrite (filter_ext (fun t => notin (chose m j0 e) c (group_of t)) (fun t => notin m c (group_of t))) by (intro; apply Nt).
    simpl. rewrite Nt. replace (notin m c (group_of (snd e))) with false by (unfold notin; rewrite W2; reflexivity). apply Permutation_refl.
  - rewrite Dw, Ew. apply Permutation_refl.
  - rewrite Di, Ei. simpl.
    rewrite (filter_ext (fun e0 => notin (chose m j0 e) c (fst (fst e0))) (fun e0 => notin m c (fst (fst e0)))) by (intro; apply Nt).
    apply Permutation_app_head. pose proof (without_perm _ _ _ Hj0) as P. apply (Permutation_filter (fun e0 => notin m c (fst (fst e0)))) in P.
    simpl in P. replace (notin m c (fst (fst e))) with false in P by (unfold notin; rewrite W1; reflexivity). apply Permutation_sym. exact P.
  - rewrite Dx, Ex. apply up_to_refl, aside_alike_refl.
  - rewrite Dv, Ev. apply Permutation_refl.
  - intro x. unfold find_group. rewrite Ng. apply opt_alike_refl.
Qed.

(* ------------------------------------------------------------ steps that commute: a trial opened *)

(* What a trial takes from its frame, set aside. *)
Definition opened_saved m i (t : task) :=
  let g := group_of t in
  Saved (filter (fun u => within m (group_of u) g) (without i (tasks m))) (filter (fun h => strictly m (gid h) g) (groups m))
        (filter (fun e => strictly m (fst (fst e)) g) (awaiting m)) (filter (fun e => within m (fst (fst e)) g) (items m))
        (filter (fun e => strictly m (trial_of e) g) (aside m)).

Lemma open_aside m i t body k : aside (attempted m i t body k Trial) = Aside (advance (place_of t)) (opened_saved m i t) :: aside m.
Proof.
  assert (Wr : forall x a, within (replace m i []) x a = within m x a)
    by (intros x a; unfold within; rewrite (chain_ups m (replace m i [])); reflexivity).
  unfold attempted. simpl. f_equal. unfold opened_saved. f_equal. f_equal; apply filter_ext; intro; unfold strictly; rewrite ?Wr; reflexivity.
Qed.

(* What a trial opened in [g] sets aside: the tasks, groups, waiters,
   items and asides inside [g]. *)
Definition inside_kept m m1 g :=
  Permutation (filter (fun u => within m1 (group_of u) g) (tasks m1)) (filter (fun u => within m (group_of u) g) (tasks m)) /\
  Permutation (filter (fun h => strictly m1 (gid h) g) (groups m1)) (filter (fun h => strictly m (gid h) g) (groups m)) /\
  Permutation (filter (fun e => strictly m1 (fst (fst e)) g) (awaiting m1)) (filter (fun e => strictly m (fst (fst e)) g) (awaiting m)) /\
  Permutation (filter (fun e => within m1 (fst (fst e)) g) (items m1)) (filter (fun e => within m (fst (fst e)) g) (items m)) /\
  Permutation (filter (fun e => strictly m1 (trial_of e) g) (aside m1)) (filter (fun e => strictly m (trial_of e) g) (aside m)).

Lemma kept_for_inside m m1 g :
  wf improve m -> wf improve m1 -> kind_of m [] = Root -> found m g -> kept_for m m1 g -> inside_kept m m1 g.
Proof.
  intros W W1 Rt Fg K. pose proof K as (_ & _ & _ & K4 & K5 & _ & _ & _ & _ & K10 & K11 & _).
  split; [exact K4 | split; [apply (frame_inner_perm m m1 g W W1 Rt Fg (kept_for_reads m m1 g W W1 Rt Fg K)) | split; [exact K10 | split; [exact K5 | exact K11]]]].
Qed.

(* A trial opened after an edit that keeps what is inside its group sets
   aside alike. *)
Lemma saved_inside m m1 i i1 t :
  inside_kept m m1 (group_of t) -> nth_error (tasks m) i = Some t -> nth_error (tasks m1) i1 = Some t ->
  saved_alike (opened_saved m1 i1 t) (opened_saved m i t).
Proof.
  intros (K4 & Kg & K10 & K5 & K11) Hi Hi1.
  unfold opened_saved. constructor.
  - apply perm_up_to. apply (Permutation_cons_inv (a := t)).
    eapply Permutation_trans; [apply Permutation_sym, (filter_without _ _ _ _ Hi1 (within_refl m1 _)) |].
    eapply Permutation_trans; [exact K4 | apply (filter_without _ _ _ _ Hi (within_refl m _))].
  - apply perm_up_to_alike. exact Kg.
  - apply perm_up_to. exact K10.
  - apply perm_up_to. exact K5.
  - apply perm_up_to_aside. exact K11.
Qed.

Lemma saved_kept m m1 i i1 t :
  wf improve m -> wf improve m1 -> kind_of m [] = Root -> found m (group_of t) ->
  kept_for m m1 (group_of t) -> nth_error (tasks m) i = Some t -> nth_error (tasks m1) i1 = Some t ->
  saved_alike (opened_saved m1 i1 t) (opened_saved m i t).
Proof. intros W W1 Rt Fg K. apply saved_inside, (kept_for_inside m m1 _ W W1 Rt Fg K). Qed.


Lemma reup_at_name g n gn kc h : reup g n (at_name gn kc h) = at_name gn kc (reup g n h).
Proof. unfold reup, at_name. simpl. destruct (same_path (gid h) gn); [destruct kc |]; reflexivity. Qed.

Lemma map_id_in_eq {A} (f : A -> A) l : (forall x, In x l -> f x = x) -> map f l = l.
Proof. apply map_id_in. Qed.

(* A trial opened, and a simple step of a task outside its frame. *)
Lemma open_simple_alike m i t b k j u ts gn kc ng nw ni i1 j2 :
  let mS := do_edit m j (Simple ts gn kc ng nw ni) in
  let mO := attempted m i t b k Trial in
  wf improve m -> wf improve mS -> wf improve mO -> kind_of m [] = Root ->
  names_once (attempted mS i1 t b k Trial) -> names_once (do_edit mO j2 (Simple ts gn kc ng nw ni)) ->
  nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u -> nth_error (tasks mS) i1 = Some t -> nth_error (tasks mO) j2 = Some u ->
  simple_from m u ts gn kc ng nw ni -> found m (group_of t) -> group_of t <> [] -> within m (group_of u) (group_of t) = false ->
  kept_for m mS (group_of t) ->
  alike (attempted mS i1 t b k Trial) (do_edit mO j2 (Simple ts gn kc ng nw ni)).
Proof.
  intros mS mO W WS WO Rt NA NB Hi Hj Hi1 Hj2 Sf Fg Ng Ou K.
  pose proof W as (T & Nm & _). pose proof WS as (TS & NmS & _). pose proof WO as (TO & NmO & _).
  set (g := group_of t) in *. set (n := advance (place_of t)).
  pose proof (simple_fresh improve m u ts gn kc ng nw ni Sf) as Fr.
  pose proof Sf as (Sts & Sng & Snw & Sk & _ & _ & _ & Sni).
  assert (Hu : In u (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Fu : found m (group_of u)) by (apply (tasks_in m u W Hu)).
  assert (Nug : group_of u <> g) by (intro E; rewrite E, within_refl in Ou; discriminate).
  assert (Nij : i <> j) by (intro E; subst j; rewrite Hi in Hj; injection Hj as <-; contradiction).
  destruct (open_outside m i t b k T TO NmO Fg Ng) as (_ & _ & Fn). fold n in Fn.
  (* what the simple step adds is outside the frame *)
  assert (Gts : forall w, In w ts -> group_of w <> g).
  { intros w Hw. destruct (Sts w Hw) as [E | (h & E & Ew)]; rewrite ?E, ?Ew; [exact Nug |].
    intro E'. destruct Sng as [E0 | [h' [E0 [_ Fh]]]]; [rewrite E0 in E; discriminate |]. rewrite E in E0. injection E0 as <-.
    apply Fg. fold g. rewrite <- E'. exact Fh. }
  assert (Rts : map (rehome_task g n) ts = ts) by (apply map_id_in; intros w Hw; apply rehome_task_same; apply Gts; exact Hw).
  assert (Rnw : map (rehome_waiter g n) nw = nw).
  { apply map_id_in. intros [[a0 k0] w0] He. unfold rehome_waiter. rewrite rehome_task_same; [reflexivity |].
    destruct (Snw _ He) as [E _]. simpl in E. rewrite E. exact Nug. }
  assert (Rni : map (rehome_item g n) ni = ni).
  { apply map_id_in. intros [[a0 s0] w0] He. destruct (Sni _ He) as [E1 E2]. simpl in E1, E2. unfold rehome_item, into.
    rewrite E1. destruct (same_path (group_of u) g) eqn:E; [apply same_path_true in E; contradiction |].
    rewrite rehome_task_same; [reflexivity | rewrite E2; exact Nug]. }
  destruct (open_fields mS i1 t b k) as (At & Ag & Aw & Ai & _ & Av). fold g n in At, Ag, Aw, Ai, Av.
  destruct (open_fields m i t b k) as (Bt & Bg & Bw & Bi & _ & Bv). fold g n mO in Bt, Bg, Bw, Bi, Bv.
  destruct (two_positions (tasks m) i j t u Nij Hi Hj) as (R & Pi & Pj).
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - (* tasks *)
    rewrite At. change (tasks (do_edit mO j2 (Simple ts gn kc ng nw ni))) with (ts ++ without j2 (tasks mO)). rewrite Bt.
    assert (P1 : Permutation (without i1 (ts ++ without j (tasks m))) (ts ++ R)).
    { apply (without_of_perm _ _ i1 t Hi1). eapply Permutation_trans; [apply Permutation_app_head, Pj | apply Permutation_sym, Permutation_middle]. }
    assert (P2 : Permutation (without j2 (opened_task t b :: map (rehome_task g n) (without i (tasks m)))) (opened_task t b :: map (rehome_task g n) R)).
    { rewrite <- Bt. apply (without_of_perm _ _ j2 u Hj2). rewrite Bt.
      eapply Permutation_trans; [apply perm_skip, Permutation_map, Pi |]. simpl. rewrite (rehome_task_same g n u Nug). apply perm_swap. }
    eapply Permutation_trans; [apply perm_skip, Permutation_map, P1 |]. rewrite map_app, Rts.
    eapply Permutation_trans; [| apply Permutation_app_head, Permutation_sym, P2]. apply Permutation_middle.
  - rewrite Aw. change (awaiting (do_edit mO j2 (Simple ts gn kc ng nw ni))) with (nw ++ awaiting mO). rewrite Bw.
    change (awaiting mS) with (nw ++ awaiting m). rewrite map_app, Rnw. apply Permutation_middle.
  - rewrite Ai. change (items (do_edit mO j2 (Simple ts gn kc ng nw ni))) with (ni ++ items mO). rewrite Bi.
    change (items mS) with (ni ++ items m). rewrite map_app, Rni. apply Permutation_refl.
  - rewrite (open_aside mS i1 t b k). change (aside (do_edit mO j2 (Simple ts gn kc ng nw ni))) with (aside mO).
    unfold mO. rewrite (open_aside m i t b k). change (aside mS) with (aside m).
    apply up_to_app with (a := [_]) (a' := [_]); [| apply up_to_refl, aside_alike_refl].
    exists [Aside n (opened_saved mS i1 t)]. split; [apply Permutation_refl |]. constructor; [| constructor].
    constructor. apply (saved_kept m mS i i1 t W WS Rt Fg K Hi Hi1).
  - rewrite Av. change (verdicts (do_edit mO j2 (Simple ts gn kc ng nw ni))) with (verdicts mO). rewrite Bv. apply Permutation_refl.
  - intro x. rewrite find_group_open. unfold mS. rewrite !find_group_simple. unfold mO. rewrite find_group_open. fold g n.
    destruct (List.find (fun h => same_path (gid h) x) ng) as [h |] eqn:Eh.
    + apply find_some in Eh as [Hh Ex]. apply same_path_true in Ex. subst x.
      destruct (same_path n (gid h)) eqn:Enh.
      * exfalso. apply same_path_true in Enh. unfold names_once in NA. rewrite Ag in NA. simpl in NA. inversion NA as [| ? ? Hn _].
        apply Hn. rewrite Enh. simpl. rewrite map_map, map_app. apply in_or_app. left. apply in_map_iff. exists h. auto.
      * cbn [option_map]. rewrite reup_same; [apply opt_alike_refl |].
        destruct Sng as [E0 | [h' [E0 [Hu' _]]]]; [rewrite E0 in Hh; contradiction |]. rewrite E0 in Hh. destruct Hh as [<- | []].
        rewrite Hu'. exact Nug.
    + destruct (same_path n x) eqn:Enx.
      * apply same_path_true in Enx. subst x. cbn [option_map]. unfold at_name. cbn [gid].
        destruct (same_path n gn) eqn:Eg; [| apply opt_alike_refl].
        apply same_path_true in Eg. destruct Sk as [-> | Egn]; [apply opt_alike_refl |].
        exfalso. rewrite Egn in Eg. apply Fu. rewrite <- Eg. exact Fn.
      * destruct (find_group m x) as [hx |]; [cbn [option_map]; rewrite reup_at_name; apply opt_alike_refl | exact Logic.I].
Qed.

(* An item chosen, and a trial opened in a group apart. *)
Lemma choose_open_alike m j0 (e : item) j1 i i1 t b k :
  let mC := chose m j0 e in
  wf improve m -> kind_of m [] = Root -> wf improve mC ->
  names_once (attempted mC i1 t b k Trial) -> names_once (chose (attempted m i t b k Trial) j1 e) ->
  nth_error (items m) j0 = Some e -> nth_error (items (attempted m i t b k Trial)) j1 = Some e ->
  nth_error (tasks m) i = Some t -> nth_error (tasks mC) i1 = Some t ->
  fst (fst e) = group_of (snd e) -> found m (group_of t) -> within m (fst (fst e)) (group_of t) = false ->
  alike (attempted mC i1 t b k Trial) (chose (attempted m i t b k Trial) j1 e).
Proof.
  intros mC W Rt WC NA NB Hj0 Hj1 Hi Hi1 Ee Fg Out.
  set (g := group_of t) in *. set (n := advance (place_of t)).
  assert (Ne : group_of (snd e) <> g) by (rewrite <- Ee; intro E; rewrite E, within_refl in Out; discriminate).
  assert (Re : rehome_item g n e = e).
  { destruct e as [[a sx] w]. simpl in *. unfold rehome_item, into. subst a.
    destruct (same_path (group_of w) g) eqn:E; [apply same_path_true in E; contradiction |]. rewrite rehome_task_same by exact Ne. reflexivity. }
  destruct (open_fields mC i1 t b k) as (At & Ag & Aw & Ai & _ & Av). fold g n in At, Ag, Aw, Ai, Av.
  destruct (open_fields m i t b k) as (Bt & Bg & Bw & Bi & _ & Bv). fold g n in Bt, Bg, Bw, Bi, Bv.
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite At. unfold chose. cbn [tasks with_items with_tasks]. rewrite Bt.
    assert (P : Permutation (without i1 (snd e :: tasks m)) (snd e :: without i (tasks m)))
      by (apply (without_of_perm _ _ i1 t Hi1); apply perm_without_cons; exact Hi).
    eapply Permutation_trans; [apply perm_skip, Permutation_map, P |]. simpl. rewrite (rehome_task_same g n (snd e) Ne). apply perm_swap.
  - rewrite Aw. unfold chose. cbn [awaiting with_items with_tasks]. rewrite Bw. apply Permutation_refl.
  - rewrite Ai. unfold chose. cbn [items with_items with_tasks]. rewrite Bi. change (items mC) with (without j0 (items m)).
    apply Permutation_sym. apply (without_of_perm _ _ j1 e); [rewrite <- Bi; exact Hj1 |].
    apply Permutation_trans with (map (rehome_item g n) (e :: without j0 (items m))).
    + apply Permutation_map. apply without_perm. exact Hj0.
    + simpl. rewrite Re. apply Permutation_refl.
  - rewrite (open_aside mC i1 t b k). unfold chose. cbn [aside with_items with_tasks]. rewrite (open_aside m i t b k).
    change (aside mC) with (aside m).
    apply up_to_app with (a := [_]) (a' := [_]); [| apply up_to_refl, aside_alike_refl].
    exists [Aside n (opened_saved mC i1 t)]. split; [apply Permutation_refl |]. constructor; [| constructor].
    constructor. apply (saved_kept m mC i i1 t W WC Rt Fg); [| exact Hi | exact Hi1].
    apply (kept_choose m j0 e g W Fg Hj0 Ee Out).
  - rewrite Av. unfold chose. cbn [verdicts with_items with_tasks]. rewrite Bv. apply Permutation_refl.
  - intro x. rewrite find_group_open. unfold chose. change (find_group (with_items (with_tasks (attempted m i t b k Trial)
      (snd e :: tasks (attempted m i t b k Trial))) (without j1 (items (attempted m i t b k Trial)))) x)
      with (find_group (attempted m i t b k Trial) x). rewrite find_group_open. apply opt_alike_refl.
Qed.

(* Opening a trial changes no group's place among the groups there were. *)
(* A trial opened, and a group apart from its frame's inside ended. *)
Lemma open_ended_alike m i t b k i1 c w r :
  let mE := ended m c w r in let mO := attempted m i t b k Trial in
  wf improve m -> wf improve mE -> wf improve mO -> kind_of m [] = Root -> gives_back_inside m ->
  names_once (attempted mE i1 t b k Trial) -> names_once (ended mO c w r) ->
  nth_error (tasks m) i = Some t -> nth_error (tasks mE) i1 = Some t ->
  found m (group_of t) -> group_of t <> [] -> found m c -> c <> [] ->
  within m (group_of t) c = false -> within m c (group_of t) = false -> kept_for m mE (group_of t) ->
  alike (attempted mE i1 t b k Trial) (ended mO c w r).
Proof.
  intros mE mO W WE WO Rt I NA NB Hi Hi1 Fg Ng Fc Nc Ogc Ocg K.
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _).
  pose proof WE as (TE & NmE & _). pose proof WO as (TO & NmO & _).
  set (g := group_of t) in *. set (n := advance (place_of t)).
  destruct (open_outside m i t b k T TO NmO Fg Ng) as (Sm & Ch & Fn). fold mO g n in Sm, Ch, Fn.
  assert (Fm : forall y, find_group mO y = if same_path n y then Some (Group n g Trial [] [] None [] []) else option_map (reup g n) (find_group m y))
    by (intro y; apply find_group_open).
  assert (Ow : forall x a, found m a -> found m x -> within mO x a = within m x a)
    by (intros x a Fa Fx; apply (open_within m i t b k x a T TO NmO Fg Ng Fa Fx)).
  assert (Ncn : c <> n) by (intro E; apply Fc; rewrite E; exact Fn).
  assert (Nt : forall x, found m x -> notin mO c x = notin m c x) by (intros x Fx; unfold notin; rewrite (Ow x c Fc Fx); reflexivity).
  assert (Fn1 : found mO n) by (unfold found; rewrite Fm, same_path_refl; discriminate).
  assert (Nn : n <> []) by (unfold n; destruct (place_of t); discriminate).
  assert (Wn : within mO n c = within m g c).
  { rewrite (within_step mO n c TO Fn1 Nn). unfold up_of. rewrite Fm, same_path_refl. cbn [up].
    destruct (same_path c n) eqn:E; [apply same_path_true in E; contradiction |]. simpl. apply Ow; assumption. }
  assert (Nnc : notin mO c n = true) by (unfold notin; rewrite Wn, Ogc; reflexivity).
  assert (Ngc : notin m c g = true) by (unfold notin; rewrite Ogc; reflexivity).
  (* rehoming into the new trial leaves who is inside c alone *)
  assert (Ntg : forall x, found m x -> notin mO c (into g n x) = notin m c x).
  { intros x Fx. unfold into. destruct (same_path x g) eqn:E; [apply same_path_true in E; subst x; rewrite Nnc, Ngc; reflexivity | apply Nt; exact Fx]. }
  assert (Ug : up_of m c <> g).
  { intro E. apply not_true_iff_false in Ocg. apply Ocg. rewrite (within_step m c g T Fc Nc), E, within_refl, orb_true_r. reflexivity. }
  (* what c gives back is outside g *)
  assert (Bo : forall x, back_of m c <> Saved [] [] [] [] [] -> found mE x -> within mE x (up_of m c) = true -> within mE x g = false)
    by (intros x B Fx Wx; apply (back_apart improve m c w r g x W WE Fc Nc Fg Ocg Ogc B Fx Wx)).
  pose proof (back_inside m c w r A I) as (Bg & Bt & Bw & Bi & Bx). cbv zeta in Bg, Bt, Bw, Bi, Bx. fold mE in Bg, Bt, Bw, Bi, Bx.
  assert (BtG : forall x, In x (back_tasks (back_of m c)) -> group_of x <> g).
  { intros x Hx E. pose proof (Bo (group_of x) (back_nonempty_tasks m c x Hx)) as H.
    rewrite E in H. rewrite within_refl in H. apply diff_false_true. symmetry. apply H; [| rewrite <- E; apply Bt; exact Hx].
    rewrite <- E. apply (tasks_in mE x WE). destruct (drop_fields m c w r A) as (Dt & _). fold mE in Dt. rewrite Dt.
    apply in_or_app. right. apply in_or_app. left. exact Hx. }
  assert (BgU : forall h, In h (back_groups (back_of m c)) -> up h <> g).
  { intros h Hh E. destruct (Bg h Hh) as [Wh Nh].
    destruct (drop_fields m c w r A) as (_ & Dg & _). fold mE in Dg.
    assert (Hin : In h (groups mE)) by (rewrite Dg; apply in_or_app; left; exact Hh).
    assert (Fh : found mE (gid h)) by (apply group_found; assumption).
    assert (Nh0 : gid h <> []).
    { intro E0. apply Nh. rewrite E0 in Wh |- *. apply within_iff in Wh. rewrite (chain_root mE TE) in Wh. destruct Wh as [E1 | []]. exact E1. }
    pose proof (Bo (gid h) (back_nonempty_groups m c h Hh) Fh Wh) as O.
    rewrite (within_step mE (gid h) g TE Fh Nh0) in O. unfold up_of in O. rewrite (find_group_in mE h NmE Hin), E, within_refl, orb_true_r in O.
    discriminate. }
  assert (BwG : forall e, In e (back_waiters (back_of m c)) -> group_of (snd e) <> g).
  { intros e He E. destruct (Bw e He) as [_ Wy].
    destruct (drop_fields m c w r A) as (_ & _ & Dw & _). fold mE in Dw.
    assert (Ie : In e (awaiting mE)) by (rewrite Dw; unfold unwaited; apply filter_In; split;
                                          [apply in_or_app; left; exact He | rewrite (back_fresh m c A e He); reflexivity]).
    pose proof WE as (_ & _ & _ & _ & _ & WpE & _ & WlE & _).
    pose proof (Bo _ (back_nonempty_waiters m c e He) (waiter_found mE e TE WlE WpE Ie) Wy) as O. rewrite E, within_refl in O. discriminate. }
  assert (BiG : forall e, In e (back_items (back_of m c)) -> fst (fst e) <> g /\ group_of (snd e) <> g).
  { intros e He. destruct (Bi e He) as [Wx Wy].
    destruct (drop_fields m c w r A) as (_ & _ & _ & Di & _). fold mE in Di.
    assert (Ie : In e (items mE)) by (rewrite Di; apply in_or_app; left; exact He).
    pose proof WE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & [_ GE] & _). destruct (GE e Ie) as [F1 F2].
    split; intro E.
    - pose proof (Bo _ (back_nonempty_items m c e He) F1 Wx) as O. rewrite E, within_refl in O. discriminate.
    - pose proof (Bo _ (back_nonempty_items m c e He) F2 Wy) as O. rewrite E, within_refl in O. discriminate. }
  assert (Bk : back_of mO c = back_of m c).
  { unfold back_of. unfold mO. rewrite open_aside. simpl. fold n. destruct (same_path n c) eqn:E; [apply same_path_true in E; symmetry in E; contradiction | reflexivity]. }
  assert (Wk : woken (awaiting mO) c r None = woken (awaiting m) c r None).
  { unfold mO. rewrite (proj1 (proj2 (proj2 (open_fields m i t b k)))). fold g n. unfold woken. cbn [List.find trial_waiter fst].
    fold n. destruct (same_path n c) eqn:E; [apply same_path_true in E; symmetry in E; contradiction |].
    rewrite find_rehome_waiters. destruct (List.find (fun e => same_path (fst (fst e)) c) (awaiting m)) as [[[a k0] t0] |] eqn:Ef; [| reflexivity].
    simpl. apply find_some in Ef as [He Ea]. simpl in Ea. apply same_path_true in Ea. subst a.
    destruct (find_group m c) as [hc |] eqn:Ec; [| contradiction].
    assert (Gt0 : group_of t0 = up_of m c) by (rewrite (Wp c k0 t0 hc He Ec); unfold up_of; rewrite Ec; reflexivity).
    unfold into. rewrite Gt0. destruct (same_path (up_of m c) g) eqn:Eu; [apply same_path_true in Eu; contradiction | reflexivity]. }
  assert (Kc : kind_of mO c = kind_of m c).
  { unfold kind_of. rewrite Fm. destruct (same_path n c) eqn:E; [apply same_path_true in E; symmetry in E; contradiction |].
    destruct (find_group m c); reflexivity. }
  assert (AO : asides_fresh mO) by apply WO.
  destruct (drop_fields m c w r A) as (Dt & Dg & Dw & Di & Dx & Dv). fold mE in Dt, Dg, Dw, Di, Dx, Dv.
  destruct (drop_fields mO c w r AO) as (Et & Eg & Ew & Ei & Ex & Ev).
  rewrite Bk in Et, Eg, Ew, Ei, Ex. rewrite Wk in Et.
  destruct (open_fields mE i1 t b k) as (At & Ag & Aw & Ai & _ & Av). fold g n in At, Ag, Aw, Ai, Av.
  destruct (open_fields m i t b k) as (Ot & Og & Ow' & Oi & _ & Ov). fold g n mO in Ot, Og, Ow', Oi, Ov.
  assert (Hti : In t (tasks m)) by (eapply nth_error_In; eassumption).
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - (* tasks *)
    rewrite At, Et, Dt, Ot. cbn [filter]. unfold opened_task at 2. cbn [group_of]. fold n. rewrite Nnc.
    rewrite filter_map_swap.
    rewrite (filter_ext_in (fun x => notin mO c (group_of (rehome_task g n x))) (fun x => notin m c (group_of x))).
    2: { intros x Hx. unfold rehome_task. cbn [group_of moved]. apply Ntg. apply (tasks_in m x W). eapply in_without_in. exact Hx. }
    assert (P1 : Permutation (without i1 (woken (awaiting m) c r None ++ back_tasks (back_of m c) ++ filter (fun x => notin m c (group_of x)) (tasks m)))
                             (woken (awaiting m) c r None ++ back_tasks (back_of m c) ++ filter (fun x => notin m c (group_of x)) (without i (tasks m)))).
    { rewrite <- Dt. apply (without_of_perm _ _ i1 t Hi1). rewrite Dt. rewrite !app_assoc.
      eapply Permutation_trans; [apply Permutation_app_head | apply Permutation_sym, Permutation_middle].
      pose proof (without_perm _ _ _ Hi) as P. apply (Permutation_filter (fun x => notin m c (group_of x))) in P. simpl in P.
      fold g in P. rewrite Ngc in P. exact P. }
    eapply Permutation_trans; [apply perm_skip, Permutation_map, P1 |]. rewrite !map_app.
    rewrite (map_id_in (rehome_task g n) (woken (awaiting m) c r None)).
    2: { intros x Hx. apply rehome_task_same. rewrite (woken_group m c r None x Wp Hx Fc). exact Ug. }
    rewrite (map_id_in (rehome_task g n) (back_tasks (back_of m c))) by (intros x Hx; apply rehome_task_same; apply BtG; exact Hx).
    rewrite app_assoc, (app_assoc (woken (awaiting m) c r None)). apply Permutation_middle.
  - (* waiters *)
    rewrite Aw, Ew, Dw, Ow'.
    set (Q := fun e : waiter => same_path (fst (fst e)) c || notin m c (group_of (snd e))).
    set (Q' := fun e : waiter => same_path (fst (fst e)) c || notin mO c (group_of (snd e))).
    set (nc := fun e : waiter => negb (same_path (fst (fst e)) c)).
    change (filter (fun e => same_path (fst (fst e)) c || notin mO c (group_of (snd e)))) with (filter Q').
    change (filter (fun e => same_path (fst (fst e)) c || notin m c (group_of (snd e)))) with (filter Q).
    unfold unwaited. change (filter (fun e => negb (same_path (fst (fst e)) c))) with (filter nc).
    assert (Hq : filter Q' (trial_waiter t k :: map (rehome_waiter g n) (awaiting m)) = trial_waiter t k :: map (rehome_waiter g n) (filter Q (awaiting m))).
    { cbn [filter]. replace (Q' (trial_waiter t k)) with true.
      - f_equal. rewrite filter_map_swap. f_equal. apply filter_ext_in. intros [[a0 k0] w0] He. unfold Q, Q', rehome_waiter, rehome_task. cbn.
        rewrite Ntg; [reflexivity |]. apply (waiter_found m ((a0, k0), w0) T Wl Wp He).
      - unfold Q', trial_waiter. cbn. fold g. rewrite (Nt g Fg), Ngc, orb_true_r. reflexivity. }
    rewrite Hq. rewrite !filter_app. cbn [filter].
    replace (nc (trial_waiter t k)) with true by (unfold nc, trial_waiter; cbn; fold n; destruct (same_path n c) eqn:E;
                                                  [apply same_path_true in E; symmetry in E; contradiction | reflexivity]).
    assert (Hu : forall X, filter nc (map (rehome_waiter g n) X) = map (rehome_waiter g n) (filter nc X)).
    { intro X. rewrite filter_map_swap. f_equal. apply filter_ext. intros [[a0 k0] w0]. reflexivity. }
    rewrite Hu, map_app.
    match goal with |- Permutation (_ :: map ?f ?l ++ _) _ => assert (Hb : map f l = l); [| rewrite Hb] end.
    { apply map_id_in. intros [[a0 k0] w0] He. apply filter_In in He as [He _]. unfold rehome_waiter. rewrite rehome_task_same; [reflexivity |].
      apply (BwG _ He). }
    apply Permutation_middle.
  - (* items *)
    rewrite Ai, Ei, Di, Oi. rewrite map_app.
    match goal with |- Permutation (map ?f ?l ++ _) _ => assert (Hb : map f l = l); [| rewrite Hb] end.
    { apply map_id_in. intros [[a0 s0] w0] He. destruct (BiG _ He) as [E1 E2]. simpl in E1, E2. unfold rehome_item, into.
      destruct (same_path a0 g) eqn:E; [apply same_path_true in E; contradiction |]. rewrite rehome_task_same by exact E2. reflexivity. }
    apply Permutation_app_head. rewrite filter_map_swap.
    match goal with |- Permutation _ (map ?f (filter ?p ?l)) => rewrite (filter_ext_in p (fun x => notin m c (fst (fst x)))) end;
      [apply Permutation_refl |].
    intros [[a0 s0] w0] He. unfold rehome_item. cbn. apply Ntg. destruct G as [_ Gi]. apply (proj1 (Gi _ He)).
  - (* asides *)
    rewrite (open_aside mE i1 t b k), Ex, Dx. fold n.
    replace (aside mO) with (Aside n (opened_saved m i t) :: aside m) by (unfold mO; symmetry; apply open_aside).
    cbn [filter trial_of]. rewrite Nnc.
    match goal with |- up_to _ _ (_ ++ _ :: filter ?p (aside m)) => rewrite (filter_ext_in p (fun e => notin m c (trial_of e))) end.
    2: { intros e He. apply Nt. destruct (proj1 Al e He) as (h & Eh & _). unfold found. rewrite Eh. discriminate. }
    exists (back_asides (back_of m c) ++ Aside n (opened_saved mE i1 t) :: filter (fun e => notin m c (trial_of e)) (aside m)).
    split; [apply Permutation_middle |]. apply Forall2_app; [apply forall2_refl_in; intros; apply aside_alike_refl |].
    constructor; [constructor; apply (saved_kept m mE i i1 t W WE Rt Fg K Hi Hi1) |].
    apply forall2_refl_in; intros; apply aside_alike_refl.
  - rewrite Av, Ev, Dv. unfold dropped_verdicts. rewrite Kc, Ov. apply Permutation_refl.
  - (* groups *)
    intro x. rewrite find_group_open. fold n g. rewrite (find_group_drop_all mO c w r x AO NmO), Bk.
    unfold mE. rewrite (find_group_drop_all m c w r x A Nm).
    destruct (List.find (fun h => same_path (gid h) x) (back_groups (back_of m c))) as [h |] eqn:Eb.
    + apply find_some in Eb as [Hh Ex0]. apply same_path_true in Ex0. subst x.
      destruct (same_path n (gid h)) eqn:Enh.
      * exfalso. apply same_path_true in Enh. unfold names_once in NA. rewrite Ag in NA. simpl in NA. inversion NA as [| ? ? Hn _].
        apply Hn. rewrite Enh, map_map. fold mE. rewrite Dg. rewrite map_app. apply in_or_app. left. apply in_map_iff. exists h. auto.
      * cbn [option_map]. rewrite reup_same; [apply opt_alike_refl | apply BgU; exact Hh].
    + destruct (same_path n x) eqn:Enx.
      * apply same_path_true in Enx. subst x. rewrite Fm, same_path_refl. rewrite Nnc. apply opt_alike_refl.
      * rewrite Fm, Enx. destruct (find_group m x) as [hx |] eqn:Ex0; [| exact Logic.I]. cbn [option_map].
        assert (Fx : found m x) by (unfold found; congruence). rewrite (Nt x Fx).
        destruct (notin m c x); [apply opt_alike_refl | exact Logic.I].
Qed.

Lemma into_comm g n k u y : g <> k -> n <> k -> u <> g -> into g n (into k u y) = into k u (into g n y).
Proof.
  intros Ngk Nnk Nug. unfold into.
  destruct (same_path y k) eqn:E1; destruct (same_path y g) eqn:E2;
    repeat match goal with
           | |- context [same_path u g] => let E := fresh in destruct (same_path u g) eqn:E; [apply same_path_true in E; contradiction |]
           | |- context [same_path n k] => let E := fresh in destruct (same_path n k) eqn:E; [apply same_path_true in E; contradiction |]
           end; try reflexivity; try (rewrite ?E1, ?E2; reflexivity).
  apply same_path_true in E1, E2. congruence.
Qed.

Lemma reup_comm g n k u h : g <> k -> n <> k -> u <> g -> reup g n (reup k u h) = reup k u (reup g n h).
Proof. intros. unfold reup. simpl. f_equal. apply into_comm; assumption. Qed.

Lemma rehome_task_comm g n k u t : g <> k -> n <> k -> u <> g ->
  rehome_task g n (rehome_task k u t) = rehome_task k u (rehome_task g n t).
Proof. intros. unfold rehome_task, moved. simpl. f_equal. apply into_comm; assumption. Qed.

Lemma rehome_waiter_comm g n k u e : g <> k -> n <> k -> u <> g ->
  rehome_waiter g n (rehome_waiter k u e) = rehome_waiter k u (rehome_waiter g n e).
Proof. intros. destruct e as [[a b] t]. unfold rehome_waiter. rewrite rehome_task_comm by assumption. reflexivity. Qed.

Lemma rehome_item_comm g n k u e : g <> k -> n <> k -> u <> g ->
  rehome_item g n (rehome_item k u e) = rehome_item k u (rehome_item g n e).
Proof. intros. destruct e as [[a b] t]. unfold rehome_item. rewrite into_comm, rehome_task_comm by assumption. reflexivity. Qed.

(* Two trials opened in groups apart. *)
Lemma open_open_alike m i1 t1 b1 k1 i2 t2 b2 k2 i1' i2' :
  let m1 := attempted m i1 t1 b1 k1 Trial in let m2 := attempted m i2 t2 b2 k2 Trial in
  wf improve m -> wf improve m1 -> wf improve m2 -> kind_of m [] = Root ->
  (forall e, In e (items m) -> fst (fst e) = group_of (snd e)) ->
  names_once (attempted m2 i1' t1 b1 k1 Trial) -> names_once (attempted m1 i2' t2 b2 k2 Trial) ->
  nth_error (tasks m) i1 = Some t1 -> nth_error (tasks m) i2 = Some t2 ->
  nth_error (tasks m2) i1' = Some t1 -> nth_error (tasks m1) i2' = Some t2 ->
  found m (group_of t1) -> group_of t1 <> [] -> found m (group_of t2) -> group_of t2 <> [] ->
  within m (group_of t1) (group_of t2) = false -> within m (group_of t2) (group_of t1) = false ->
  tries m -> tries m1 -> tries m2 ->
  within m (group_of t1) (home m (group_of t2)) = false -> within m (group_of t2) (home m (group_of t1)) = false ->
  alike (attempted m2 i1' t1 b1 k1 Trial) (attempted m1 i2' t2 b2 k2 Trial).
Proof.
  intros m1 m2 W W1 W2 Rt Sh NA NB H1 H2 H1' H2' F1 N1 F2 N2 O12 O21 Tr Tr1 Tr2 H12 H21.
  pose proof W as (T & Nm & _). pose proof W1 as (T1 & Nm1 & _). pose proof W2 as (T2 & Nm2 & _).
  set (g1 := group_of t1) in *. set (g2 := group_of t2) in *.
  set (n1 := advance (place_of t1)). set (n2 := advance (place_of t2)).
  destruct (open_outside m i1 t1 b1 k1 T T1 Nm1 F1 N1) as (_ & _ & Fn1). fold m1 g1 n1 in Fn1.
  destruct (open_outside m i2 t2 b2 k2 T T2 Nm2 F2 N2) as (_ & _ & Fn2). fold m2 g2 n2 in Fn2.
  assert (Ng : g1 <> g2) by (intro E; rewrite E, within_refl in O21; discriminate).
  assert (N1g : n1 <> g2) by (intro E; apply F2; rewrite <- E; exact Fn1).
  assert (N2g : n2 <> g1) by (intro E; apply F1; rewrite <- E; exact Fn2).
  assert (Ng' : g2 <> g1) by congruence.
  assert (Nij : i1 <> i2) by (intro E; subst i2; rewrite H1 in H2; injection H2 as <-; contradiction).
  destruct (open_fields m2 i1' t1 b1 k1) as (At & Ag & Aw & Ai & _ & Av). fold g1 n1 in At, Ag, Aw, Ai, Av.
  destruct (open_fields m1 i2' t2 b2 k2) as (Bt & Bg & Bw & Bi & _ & Bv). fold g2 n2 in Bt, Bg, Bw, Bi, Bv.
  destruct (open_fields m i1 t1 b1 k1) as (Ct & Cg & Cw & Ci & _ & Cv). fold g1 n1 m1 in Ct, Cg, Cw, Ci, Cv.
  destruct (open_fields m i2 t2 b2 k2) as (Dt & Dg & Dw & Di & _ & Dv). fold g2 n2 m2 in Dt, Dg, Dw, Di, Dv.
  assert (Nn : n1 <> n2).
  { intro E. unfold names_once in NA. rewrite Ag, Dg in NA. simpl in NA. inversion NA as [| ? ? Hn _]. apply Hn. left. symmetry. exact E. }
  destruct (two_positions (tasks m) i1 i2 t1 t2 Nij H1 H2) as (R & P1 & P2).
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite At, Bt, Dt, Ct.
    assert (Q1 : Permutation (without i1' (opened_task t2 b2 :: map (rehome_task g2 n2) (without i2 (tasks m))))
                             (opened_task t2 b2 :: map (rehome_task g2 n2) R)).
    { rewrite <- Dt. apply (without_of_perm _ _ i1' t1 H1'). rewrite Dt.
      eapply Permutation_trans; [apply perm_skip, Permutation_map, P2 |]. simpl. rewrite (rehome_task_same g2 n2 t1 Ng). apply perm_swap. }
    assert (Q2 : Permutation (without i2' (opened_task t1 b1 :: map (rehome_task g1 n1) (without i1 (tasks m))))
                             (opened_task t1 b1 :: map (rehome_task g1 n1) R)).
    { rewrite <- Ct. apply (without_of_perm _ _ i2' t2 H2'). rewrite Ct.
      eapply Permutation_trans; [apply perm_skip, Permutation_map, P1 |]. simpl. rewrite (rehome_task_same g1 n1 t2 Ng'). apply perm_swap. }
    eapply Permutation_trans; [apply perm_skip, Permutation_map, Q1 |].
    eapply Permutation_trans; [| apply perm_skip, Permutation_map, Permutation_sym, Q2]. simpl.
    rewrite (rehome_task_same g1 n1 (opened_task t2 b2)) by exact N2g. rewrite (rehome_task_same g2 n2 (opened_task t1 b1)) by exact N1g.
    eapply Permutation_trans; [apply perm_swap |]. apply perm_skip, perm_skip. rewrite !map_map.
    rewrite (map_ext (fun x => rehome_task g1 n1 (rehome_task g2 n2 x)) (fun x => rehome_task g2 n2 (rehome_task g1 n1 x)));
      [apply Permutation_refl |]. intro x. apply rehome_task_comm; congruence.
  - rewrite Aw, Bw, Dw, Cw. cbn [map].
    assert (E1 : rehome_waiter g1 n1 (trial_waiter t2 k2) = trial_waiter t2 k2) by (unfold trial_waiter, rehome_waiter; rewrite rehome_task_same; [reflexivity | exact Ng']).
    assert (E2 : rehome_waiter g2 n2 (trial_waiter t1 k1) = trial_waiter t1 k1) by (unfold trial_waiter, rehome_waiter; rewrite rehome_task_same; [reflexivity | exact Ng]).
    rewrite E1, E2. eapply Permutation_trans; [apply perm_swap |]. apply perm_skip, perm_skip. rewrite !map_map.
    rewrite (map_ext (fun x => rehome_waiter g1 n1 (rehome_waiter g2 n2 x)) (fun x => rehome_waiter g2 n2 (rehome_waiter g1 n1 x)));
      [apply Permutation_refl |]. intro x. apply rehome_waiter_comm; congruence.
  - rewrite Ai, Bi, Di, Ci. rewrite !map_map.
    rewrite (map_ext (fun x => rehome_item g1 n1 (rehome_item g2 n2 x)) (fun x => rehome_item g2 n2 (rehome_item g1 n1 x)));
      [apply Permutation_refl |]. intro x. apply rehome_item_comm; congruence.
  - rewrite (open_aside m2 i1' t1 b1 k1), (open_aside m1 i2' t2 b2 k2). fold n1 n2.
    replace (aside m2) with (Aside n2 (opened_saved m i2 t2) :: aside m) by (unfold m2; symmetry; apply open_aside).
    replace (aside m1) with (Aside n1 (opened_saved m i1 t1) :: aside m) by (unfold m1; symmetry; apply open_aside).
    assert (S1 : saved_alike (opened_saved m1 i2' t2) (opened_saved m i2 t2)).
    { apply (saved_kept m m1 i2 i2' t2 W W1 Rt F2); [| exact H2 | exact H2'].
      apply (kept_open m i1 t1 b1 k1 g2 W W1 Tr Tr1 Rt Sh H1 N1 F2 N2 O12 O21 H12). }
    assert (S2 : saved_alike (opened_saved m2 i1' t1) (opened_saved m i1 t1)).
    { apply (saved_kept m m2 i1 i1' t1 W W2 Rt F1); [| exact H1 | exact H1'].
      apply (kept_open m i2 t2 b2 k2 g1 W W2 Tr Tr2 Rt Sh H2 N2 F1 N1 O21 O12 H21). }
    exists (Aside n2 (opened_saved m i2 t2) :: Aside n1 (opened_saved m2 i1' t1) :: aside m). split; [apply perm_swap |].
    constructor; [constructor; apply (saved_alike_sym whole cells_of shape_of rule declare _ _ S1) |].
    constructor; [constructor; exact S2 |].
    apply forall2_refl_in; intros; apply aside_alike_refl.
  - rewrite Av, Bv, Dv, Cv. apply Permutation_refl.
  - intro x. rewrite !find_group_open. fold g1 g2 n1 n2. unfold m1, m2. rewrite !find_group_open. fold g1 g2 n1 n2.
    destruct (same_path n1 x) eqn:E1, (same_path n2 x) eqn:E2.
    + apply same_path_true in E1, E2. congruence.
    + cbn [option_map]. rewrite reup_same by (cbn [up]; congruence). apply opt_alike_refl.
    + cbn [option_map]. rewrite reup_same by (cbn [up]; congruence). apply opt_alike_refl.
    + destruct (find_group m x) as [h |]; [cbn [option_map]; rewrite reup_comm by congruence; apply opt_alike_refl | exact Logic.I].
Qed.

(* A group ended around a trial opened: the end alone. *)
Lemma ended_absorbs_open m i t b k c w r :
  let mO := attempted m i t b k Trial in
  wf improve m -> wf improve mO -> (forall e, In e (items m) -> fst (fst e) = group_of (snd e)) ->
  names_once (ended mO c w r) -> names_once (ended m c w r) ->
  nth_error (tasks m) i = Some t -> found m (group_of t) -> group_of t <> [] -> found m c -> c <> [] ->
  within m (group_of t) c = true -> group_of t <> c ->
  alike (ended mO c w r) (ended m c w r).
Proof.
  intros mO W WO Sh NA NB Hi Fg Ng Fc Nc Wgc Ngc.
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _). pose proof WO as (TO & NmO & _).
  set (g := group_of t) in *. set (n := advance (place_of t)).
  destruct (open_outside m i t b k T TO NmO Fg Ng) as (Sm & Ch & Fn). fold mO g n in Sm, Ch, Fn.
  assert (Fm : forall y, find_group mO y = if same_path n y then Some (Group n g Trial [] [] None [] []) else option_map (reup g n) (find_group m y))
    by (intro y; apply find_group_open).
  assert (Ow : forall x a, found m a -> found m x -> within mO x a = within m x a)
    by (intros x a Fa Fx; apply (open_within m i t b k x a T TO NmO Fg Ng Fa Fx)).
  assert (Ncn : c <> n) by (intro E; apply Fc; rewrite E; exact Fn).
  assert (Nt : forall x, found m x -> notin mO c x = notin m c x) by (intros x Fx; unfold notin; rewrite (Ow x c Fc Fx); reflexivity).
  assert (Fn1 : found mO n) by (unfold found; rewrite Fm, same_path_refl; discriminate).
  assert (Nn : n <> []) by (unfold n; destruct (place_of t); discriminate).
  assert (Nnc : notin mO c n = false).
  { unfold notin. rewrite (within_step mO n c TO Fn1 Nn). unfold up_of. rewrite Fm, same_path_refl. cbn [up].
    rewrite (Ow g c Fc Fg), Wgc, orb_true_r. reflexivity. }
  assert (Ngc' : notin m c g = false) by (unfold notin; rewrite Wgc; reflexivity).
  assert (Ntg : forall x, found m x -> notin mO c (into g n x) = notin m c x).
  { intros x Fx. unfold into. destruct (same_path x g) eqn:E; [apply same_path_true in E; subst x; rewrite Nnc, Ngc'; reflexivity | apply Nt; exact Fx]. }
  assert (Kept : forall x, found m x -> notin m c x = true -> x <> g) by (intros x Fx E1 E2; rewrite E2, Ngc' in E1; discriminate).
  assert (Ug : up_of m c <> g).
  { intro E. apply Ngc. apply (within_antisym m g c T Fg Wgc). rewrite (within_step m c g T Fc Nc), E, within_refl, orb_true_r. reflexivity. }
  assert (Bk : back_of mO c = back_of m c).
  { unfold back_of. unfold mO. rewrite open_aside. simpl. fold n. destruct (same_path n c) eqn:E; [apply same_path_true in E; symmetry in E; contradiction | reflexivity]. }
  assert (Wk : woken (awaiting mO) c r None = woken (awaiting m) c r None).
  { unfold mO. rewrite (proj1 (proj2 (proj2 (open_fields m i t b k)))). fold g n. unfold woken. cbn [List.find trial_waiter fst].
    fold n. destruct (same_path n c) eqn:E; [apply same_path_true in E; symmetry in E; contradiction |].
    rewrite find_rehome_waiters. destruct (List.find (fun e => same_path (fst (fst e)) c) (awaiting m)) as [[[a k0] t0] |] eqn:Ef; [| reflexivity].
    simpl. apply find_some in Ef as [He Ea]. simpl in Ea. apply same_path_true in Ea. subst a.
    destruct (find_group m c) as [hc |] eqn:Ec; [| contradiction].
    assert (Gt0 : group_of t0 = up_of m c) by (rewrite (Wp c k0 t0 hc He Ec); unfold up_of; rewrite Ec; reflexivity).
    unfold into. rewrite Gt0. destruct (same_path (up_of m c) g) eqn:Eu; [apply same_path_true in Eu; contradiction | reflexivity]. }
  assert (Kc : kind_of mO c = kind_of m c).
  { unfold kind_of. rewrite Fm. destruct (same_path n c) eqn:E; [apply same_path_true in E; symmetry in E; contradiction |].
    destruct (find_group m c); reflexivity. }
  assert (AO : asides_fresh mO) by apply WO.
  destruct (drop_fields m c w r A) as (Dt & Dg & Dw & Di & Dx & Dv).
  destruct (drop_fields mO c w r AO) as (Et & Eg & Ew & Ei & Ex & Ev).
  rewrite Bk in Et, Eg, Ew, Ei, Ex. rewrite Wk in Et.
  destruct (open_fields m i t b k) as (Ot & Og & Ow' & Oi & _ & Ov). fold g n mO in Ot, Og, Ow', Oi, Ov.
  assert (EG : groups (ended mO c w r) = groups (ended m c w r)).
  { rewrite Eg, Dg, Og. f_equal. cbn [filter gid]. rewrite Nnc. rewrite filter_map_swap.
    rewrite (filter_ext_in (fun x => notin mO c (gid (reup g n x))) (fun h => notin m c (gid h))).
    - apply map_id_in. intros h Hh. apply filter_In in Hh as [Hh Kh]. apply reup_same. intro E.
      assert (Fh : found m (gid h)) by (apply group_found; assumption).
      unfold notin in Kh. apply negb_true_iff in Kh.
      assert (Wh : within m (gid h) g = true).
      { destruct (list_eq_dec Nat.eq_dec (gid h) []) as [E0 | N0].
        - pose proof T as (_ & Ru & _). unfold up_of in Ru. rewrite <- E0, (find_group_in m h Nm Hh) in Ru. rewrite Ru, E0 in E.
          exfalso. apply Ng. symmetry. exact E.
        - rewrite (within_step m (gid h) g T Fh N0). unfold up_of. rewrite (find_group_in m h Nm Hh), E, within_refl, orb_true_r. reflexivity. }
      rewrite (within_trans m (gid h) g c T Fh Wh Wgc) in Kh. discriminate.
    - intros h Hh. unfold reup. cbn [gid]. apply Nt. apply group_found; assumption. }
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite Et, Dt, Ot. cbn [filter]. unfold opened_task at 1. cbn [group_of]. fold n. rewrite Nnc.
    rewrite filter_map_swap.
    rewrite (filter_ext_in (fun x => notin mO c (group_of (rehome_task g n x))) (fun x => notin m c (group_of x))).
    2: { intros x Hx. unfold rehome_task. cbn [group_of moved]. apply Ntg. apply (tasks_in m x W). eapply in_without_in. exact Hx. }
    rewrite map_id_in.
    2: { intros x Hx. apply filter_In in Hx as [Hx Kx]. apply rehome_task_same. apply Kept; [| exact Kx].
         apply (tasks_in m x W). eapply in_without_in. exact Hx. }
    apply Permutation_app_head, Permutation_app_head.
    pose proof (without_perm _ _ _ Hi) as P. apply (Permutation_filter (fun x => notin m c (group_of x))) in P. simpl in P.
    fold g in P. rewrite Ngc' in P. apply Permutation_sym. exact P.
  - rewrite Ew, Dw, Ow'. cbn [filter]. unfold trial_waiter. cbn [fst snd group_of]. fold n g.
    destruct (same_path n c) eqn:E; [apply same_path_true in E; symmetry in E; contradiction |]. rewrite (Nt g Fg), Ngc'. cbn [orb].
    rewrite filter_map_swap.
    rewrite (filter_ext_in (fun x => same_path (fst (fst (rehome_waiter g n x))) c || notin mO c (group_of (snd (rehome_waiter g n x))))
                           (fun e => same_path (fst (fst e)) c || notin m c (group_of (snd e)))).
    2: { intros [[a0 k0] w0] He. unfold rehome_waiter, rehome_task. cbn. rewrite Ntg; [reflexivity |].
         apply (waiter_found m ((a0, k0), w0) T Wl Wp He). }
    rewrite map_id_in; [apply Permutation_refl |].
    intros [[a0 k0] w0] He. apply filter_In in He as [He Ke]. unfold rehome_waiter. rewrite rehome_task_same; [reflexivity |].
    cbn in Ke. destruct (same_path a0 c) eqn:Ea.
    + apply same_path_true in Ea. subst a0. destruct (find_group m c) as [hc |] eqn:Ec; [| contradiction].
      rewrite (Wp c k0 w0 hc He Ec). unfold up_of in Ug. rewrite Ec in Ug. exact Ug.
    + simpl in Ke. apply Kept; [apply (waiter_found m ((a0, k0), w0) T Wl Wp He) | exact Ke].
  - rewrite Ei, Di, Oi. apply Permutation_app_head. rewrite filter_map_swap.
    rewrite (filter_ext_in (fun x => notin mO c (fst (fst (rehome_item g n x)))) (fun e => notin m c (fst (fst e)))).
    2: { intros [[a0 s0] w0] He. unfold rehome_item. cbn. apply Ntg. destruct G as [_ Gi]. apply (proj1 (Gi _ He)). }
    rewrite map_id_in; [apply Permutation_refl |]. intros [[a0 s0] w0] He. apply filter_In in He as [He Ke]. cbn in Ke.
    assert (Fa : found m a0) by (destruct G as [_ Gi]; apply (proj1 (Gi _ He))).
    pose proof (Kept a0 Fa Ke) as Na. pose proof (Sh _ He) as Ea. simpl in Ea. unfold rehome_item, into.
    destruct (same_path a0 g) eqn:E; [apply same_path_true in E; contradiction |]. rewrite rehome_task_same; [reflexivity | rewrite <- Ea; exact Na].
  - rewrite Ex, Dx. unfold mO. rewrite open_aside. cbn [filter trial_of]. fold n.
    change (attempted m i t b k Trial) with mO. rewrite Nnc.
    rewrite (filter_ext_in (fun e => notin mO c (trial_of e)) (fun e => notin m c (trial_of e))); [apply up_to_refl, aside_alike_refl |].
    intros e He. apply Nt. destruct (proj1 Al e He) as (h & Eh & _). unfold found. rewrite Eh. discriminate.
  - rewrite Ev, Dv. unfold dropped_verdicts. rewrite Kc, Ov. apply Permutation_refl.
  - intro x. unfold find_group. rewrite EG. apply opt_alike_refl.
Qed.

(* ------------------------------------------------------------ steps that commute: a block leaves *)

Lemma root_after_alike m m' g L L' hr :
  made_of m' g = made_of m g -> (forall f, find L f = find L' f) -> group_alike (root_after m g L hr) (root_after m' g L' hr).
Proof.
  intros M E. unfold root_after, group_alike, layer_alike. simpl. rewrite M. repeat split; try reflexivity; try tauto; apply E.
Qed.

(* A block leaves, and an item apart from it is chosen. *)
Lemma leave_choose_alike m j u b r j0 (e : item) j1 j2 :
  leave_ok m j u -> leave_ok (chose m j0 e) j2 u ->
  names_once (chose (do_edit m j (Leave (group_of u) b r)) j1 e) -> names_once (do_edit (chose m j0 e) j2 (Leave (group_of u) b r)) ->
  nth_error (items m) j0 = Some e -> nth_error (items (do_edit m j (Leave (group_of u) b r))) j1 = Some e ->
  alike (chose (do_edit m j (Leave (group_of u) b r)) j1 e) (do_edit (chose m j0 e) j2 (Leave (group_of u) b r)).
Proof.
  intros L1 L2 NA NB Hj0 Hj1.
  pose proof L1 as (P & N & T & C & Wp & Wl & Hj & Nu & Fu & Uu & Bu).
  destruct (leave_obs improve final whole cells_of shape_of rule declare m j u b r P N T C Wp Wl Hj Nu Fu Uu Bu) as (L & hr & Er & EL & Et & Eg & Ew & Ei & Ex & Ev).
  pose proof L2 as (P2 & N2 & T2 & C2 & Wp2 & Wl2 & Hj2 & Nu2 & Fu2 & Uu2 & Bu2).
  destruct (leave_obs improve final whole cells_of shape_of rule declare (chose m j0 e) j2 u b r P2 N2 T2 C2 Wp2 Wl2 Hj2 Nu2 Fu2 Uu2 Bu2) as (L' & hr' & Er' & EL' & Et' & Eg' & Ew' & Ei' & Ex' & Ev').
  change (find_group (chose m j0 e) []) with (find_group m []) in Er'. rewrite Er in Er'. injection Er' as <-.
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - unfold chose at 1. cbn [tasks with_items with_tasks]. rewrite Et, Et'. change (awaiting (chose m j0 e)) with (awaiting m).
    change (leave_at (chose m j0 e) (group_of u)) with (leave_at m (group_of u)). change (tasks (chose m j0 e)) with (snd e :: tasks m).
    assert (P0 : Permutation (without j2 (snd e :: tasks m)) (snd e :: without j (tasks m)))
      by (apply (without_of_perm _ _ j2 u Hj2); apply perm_without_cons; exact Hj).
    eapply Permutation_trans; [| apply Permutation_app_head, Permutation_sym, P0]. apply Permutation_middle.
  - unfold chose at 1. cbn [awaiting with_items with_tasks]. rewrite Ew, Ew'. apply Permutation_refl.
  - unfold chose at 1. cbn [items with_items with_tasks]. rewrite Ei'. change (items (chose m j0 e)) with (without j0 (items m)).
    apply (without_of_perm _ _ j1 e Hj1). rewrite Ei. apply without_perm. exact Hj0.
  - unfold chose at 1. cbn [aside with_items with_tasks]. rewrite Ex, Ex'. apply up_to_refl, aside_alike_refl.
  - unfold chose at 1. cbn [verdicts with_items with_tasks]. rewrite Ev, Ev'. apply Permutation_refl.
  - intro x. unfold chose at 1. change (find_group (with_items (with_tasks (do_edit m j (Leave (group_of u) b r)) (snd e :: tasks (do_edit m j (Leave (group_of u) b r))))
      (without j1 (items (do_edit m j (Leave (group_of u) b r))))) x) with (find_group (do_edit m j (Leave (group_of u) b r)) x).
    rewrite Eg, Eg'. destruct (same_path x (group_of u)); [exact Logic.I |]. destruct (same_path x []); [| apply opt_alike_refl].
    apply root_after_alike; [reflexivity |]. intro f. rewrite EL, EL'. reflexivity.
Qed.

(* A block leaves, and a trial apart from it is opened. *)
Lemma leave_open_alike m j u b0 r0 i t b k i1 j2 :
  let mL := do_edit m j (Leave (group_of u) b0 r0) in
  let mO := attempted m i t b k Trial in
  wf improve m -> wf improve mL -> wf improve mO -> kind_of m [] = Root ->
  leave_ok m j u -> leave_ok mO j2 u ->
  names_once (attempted mL i1 t b k Trial) -> names_once (do_edit mO j2 (Leave (group_of u) b0 r0)) ->
  nth_error (tasks m) i = Some t -> nth_error (tasks mL) i1 = Some t ->
  found m (group_of t) -> group_of t <> [] -> within m (group_of u) (group_of t) = false ->
  kept_for m mL (group_of t) ->
  alike (attempted mL i1 t b k Trial) (do_edit mO j2 (Leave (group_of u) b0 r0)).
Proof.
  intros mL mO W WL WO Rt L1 L2 NA NB Hi Hi1 Fg Ng Oug K.
  pose proof W as (T & Nm & _). pose proof WO as (TO & NmO & _).
  pose proof L1 as (P & N & T' & C & Wp & Wl & Hj & Nu & Fu & Uu & Bu).
  destruct (leave_obs improve final whole cells_of shape_of rule declare m j u b0 r0 P N T' C Wp Wl Hj Nu Fu Uu Bu) as (L & hr & Er & EL & Et & Eg & Ew & Ei & Ex & Ev).
  fold mL in Et, Eg, Ew, Ei, Ex, Ev.
  pose proof L2 as (P2 & N2 & T2 & C2 & Wp2 & Wl2 & Hj2 & Nu2 & Fu2 & Uu2 & Bu2).
  destruct (leave_obs improve final whole cells_of shape_of rule declare mO j2 u b0 r0 P2 N2 T2 C2 Wp2 Wl2 Hj2 Nu2 Fu2 Uu2 Bu2)
    as (L' & hr' & Er' & EL' & Et' & Eg' & Ew' & Ei' & Ex' & Ev').
  set (g := group_of t) in *. set (gu := group_of u) in *. set (n := advance (place_of t)).
  destruct (open_outside m i t b k T TO NmO Fg Ng) as (Sm & _ & Fn). fold mO g n in Sm, Fn.
  assert (Fm : forall y, find_group mO y = if same_path n y then Some (Group n g Trial [] [] None [] []) else option_map (reup g n) (find_group m y))
    by (intro y; apply find_group_open).
  assert (Ngu : g <> gu) by (intro E; rewrite <- E, within_refl in Oug; discriminate).
  assert (Nun : gu <> n) by (intro E; apply Fu; rewrite E; exact Fn).
  assert (Nrn : [] <> n) by (unfold n; destruct (place_of t); discriminate).
  assert (Nr : ([] : list nat) <> g) by (intro E; apply Ng; symmetry; exact E).
  assert (Hr' : hr' = hr).
  { rewrite Fm in Er'. destruct (same_path n []) eqn:E; [apply same_path_true in E; symmetry in E; contradiction |].
    rewrite Er in Er'. cbn [option_map] in Er'. injection Er' as <-. apply reup_same. apply find_group_some in Er as [Hin Gr].
    pose proof T as (_ & Ru & _). unfold up_of in Ru. rewrite <- Gr, (find_group_in m hr Nm Hin) in Ru. rewrite Ru, Gr. exact Nr. }
  subst hr'.
  assert (Nij : i <> j) by (intro E; subst j; rewrite Hi in Hj; injection Hj as <-; fold g in Ngu; contradiction).
  assert (Wk : woken (awaiting mO) gu (Ok 0) (leave_at mO gu) = woken (awaiting m) gu (Ok 0) (leave_at m gu)).
  { assert (La : leave_at mO gu = leave_at m gu).
    { unfold leave_at, kind_of, ends_of. rewrite Fm. destruct (same_path n gu) eqn:E; [apply same_path_true in E; symmetry in E; contradiction |].
      destruct (find_group m gu); reflexivity. }
    rewrite La. unfold mO. rewrite (proj1 (proj2 (proj2 (open_fields m i t b k)))). fold g n. unfold woken. cbn [List.find trial_waiter fst].
    fold n. destruct (same_path n gu) eqn:E; [apply same_path_true in E; symmetry in E; contradiction |].
    rewrite find_rehome_waiters. destruct (List.find (fun e => same_path (fst (fst e)) gu) (awaiting m)) as [[[a k0] t0] |] eqn:Ef; [| reflexivity].
    simpl. apply find_some in Ef as [He Ea]. simpl in Ea. apply same_path_true in Ea. subst a.
    destruct (find_group m gu) as [hc |] eqn:Ec; [| contradiction].
    assert (Gt0 : group_of t0 = []) by (rewrite (Wp gu k0 t0 hc He Ec); unfold up_of in Uu; rewrite Ec in Uu; exact Uu).
    unfold into. rewrite Gt0. destruct (same_path [] g) eqn:Eu; [apply same_path_true in Eu; contradiction | reflexivity]. }
  destruct (open_fields mL i1 t b k) as (At & Ag & Aw & Ai & _ & Av). fold g n in At, Ag, Aw, Ai, Av.
  destruct (open_fields m i t b k) as (Ot & Og & Ow & Oi & _ & Ov). fold g n mO in Ot, Og, Ow, Oi, Ov.
  destruct (two_positions (tasks m) i j t u Nij Hi Hj) as (R & Pi & Pj).
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite At, Et, Et', Wk, Ot.
    assert (Q1 : Permutation (without i1 (woken (awaiting m) gu (Ok 0) (leave_at m gu) ++ without j (tasks m)))
                             (woken (awaiting m) gu (Ok 0) (leave_at m gu) ++ R)).
    { rewrite <- Et. apply (without_of_perm _ _ i1 t Hi1). rewrite Et.
      eapply Permutation_trans; [apply Permutation_app_head, Pj | apply Permutation_sym, Permutation_middle]. }
    assert (Q2 : Permutation (without j2 (opened_task t b :: map (rehome_task g n) (without i (tasks m)))) (opened_task t b :: map (rehome_task g n) R)).
    { rewrite <- Ot. apply (without_of_perm _ _ j2 u Hj2). rewrite Ot.
      eapply Permutation_trans; [apply perm_skip, Permutation_map, Pi |]. simpl.
      rewrite (rehome_task_same g n u) by (intro E; apply Ngu; symmetry; exact E). apply perm_swap. }
    eapply Permutation_trans; [apply perm_skip, Permutation_map, Q1 |]. rewrite map_app.
    rewrite (map_id_in (rehome_task g n) (woken (awaiting m) gu (Ok 0) (leave_at m gu))).
    2: { intros x Hx. apply rehome_task_same. rewrite (woken_group m gu (Ok 0) (leave_at m gu) x Wp Hx Fu), Uu. exact Nr. }
    eapply Permutation_trans; [| apply Permutation_app_head, Permutation_sym, Q2]. apply Permutation_middle.
  - rewrite Aw, Ew, Ew', Ow. unfold unwaited. cbn [filter].
    replace (negb (same_path (fst (fst (trial_waiter t k))) gu)) with true
      by (unfold trial_waiter; cbn; fold n; destruct (same_path n gu) eqn:E; [apply same_path_true in E; symmetry in E; contradiction | reflexivity]).
    rewrite filter_map_swap.
    rewrite (filter_ext (fun x => negb (same_path (fst (fst (rehome_waiter g n x))) gu)) (fun e => negb (same_path (fst (fst e)) gu)))
      by (intros [[a0 k0] w0]; reflexivity).
    apply Permutation_refl.
  - rewrite Ai, Ei, Ei', Oi. apply Permutation_refl.
  - rewrite (open_aside mL i1 t b k), Ex, Ex'. fold n.
    replace (aside mO) with (Aside n (opened_saved m i t) :: aside m) by (unfold mO; symmetry; apply open_aside).
    cbn [filter trial_of]. destruct (same_path n gu) eqn:E; [apply same_path_true in E; symmetry in E; contradiction |]. cbn [negb].
    exists (Aside n (opened_saved mL i1 t) :: filter (fun e => negb (same_path (trial_of e) gu)) (aside m)). split; [apply Permutation_refl |].
    constructor; [constructor; apply (saved_kept m mL i i1 t W WL Rt Fg K Hi Hi1) |].
    apply forall2_refl_in; intros; apply aside_alike_refl.
  - rewrite Av, Ev, Ev', Ov. apply Permutation_refl.
  - intro x. rewrite find_group_open. fold g n. rewrite Eg, Eg'. rewrite Fm.
    destruct (same_path n x) eqn:Enx.
    + apply same_path_true in Enx. subst x. destruct (same_path n gu) eqn:E1; [apply same_path_true in E1; symmetry in E1; contradiction |].
      destruct (same_path n []) eqn:E2; [apply same_path_true in E2; symmetry in E2; contradiction |]. apply opt_alike_refl.
    + destruct (same_path x gu) eqn:E1; [exact Logic.I |]. destruct (same_path x []) eqn:E2.
      * cbn [option_map]. rewrite reup_same.
        -- apply root_after_alike.
           ++ unfold made_of. rewrite Fm. destruct (same_path n gu) eqn:E; [apply same_path_true in E; symmetry in E; contradiction |].
              destruct (find_group m gu); reflexivity.
           ++ intro f. rewrite EL, EL'. unfold root_joined. unfold layer_of. rewrite !Fm.
              destruct (same_path n gu) eqn:E; [apply same_path_true in E; symmetry in E; contradiction |].
              destruct (same_path n []) eqn:E'; [apply same_path_true in E'; symmetry in E'; contradiction |].
              destruct (find_group m gu), (find_group m []); reflexivity.
        -- unfold root_after. cbn [up]. apply find_group_some in Er as [Hin Gr]. pose proof T as (_ & Ru & _). unfold up_of in Ru.
           rewrite <- Gr, (find_group_in m hr Nm Hin) in Ru. rewrite Ru, Gr. exact Nr.
      * apply opt_alike_refl.
Qed.

(* ------------------------------------------------------------ steps that commute: a group kept *)

(* Keeping a group changes no other group's place among the others. *)
(* A group dropped around a group kept, a trial or a round: the drop
   takes the keep with it. *)
Lemma ended_absorbs_kept_as m K k hk hu v a ts c w r :
  wf improve m -> wf improve K -> (forall e, In e (items m) -> fst (fst e) = group_of (snd e)) ->
  find_group m k = Some hk -> k <> [] -> find_group m (up hk) = Some hu ->
  kept_as m K k hk hu v a ts ->
  (forall y, found m y -> y <> k -> within K y c = within m y c) -> (forall x, In x ts -> found m (group_of x)) ->
  filter (fun x => notin m c (group_of x)) ts = filter (fun x => notin m c (group_of x)) (tasks m) ->
  found m c -> c <> [] -> within m k c = true -> k <> c ->
  names_once (ended K c w r) -> names_once (ended m c w r) ->
  alike (ended K c w r) (ended m c w r).
Proof.
  intros W WK Sh Hk Nk Hu KA Wi Fts Qts Fc Nc0 Wkc Nkc NA NB.
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _).
  pose proof WK as (TK & NmK & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AK & _).
  destruct KA as (Kt & Kw & Ki & Kx & Kv & L & FL & Kf).
  set (u0 := up hk) in *. fold u0 in Kt, Kw, Ki, Kf.
  assert (Fk : found m k) by (unfold found; rewrite Hk; discriminate).
  assert (Eu : up_of m k = u0) by (unfold up_of; rewrite Hk; reflexivity).
  assert (Fu : found m u0) by (rewrite <- Eu; apply found_up; assumption).
  assert (Wuc : within m u0 c = true) by (rewrite <- Eu; apply within_up_of; assumption).
  assert (Nuk : u0 <> k).
  { intro E. pose proof (up_not_within m k T Fk Nk) as Nw. rewrite Eu, E, within_refl in Nw. discriminate. }
  assert (Nck : c <> k) by (intro E; apply Nkc; symmetry; exact E).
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
    2: { intros x0 Hx. rewrite (woken_group m k (Ok v) a x0 Wp Hx ltac:(rewrite Hk; discriminate)), Eu. exact Nu0. }
    cbn [app]. rewrite filter_map_swap.
    rewrite (filter_ext_in (fun x0 => notin K c (group_of (rehome_task k u0 x0))) (fun x0 => notin m c (group_of x0))).
    2: { intros x0 Hx. unfold rehome_task. cbn [group_of moved]. apply Nt, Fts, Hx. }
    rewrite Qts.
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
    destruct (same_path (trial_of e) k) eqn:E; cbn.
    + apply same_path_true in E. rewrite E, Ngk. reflexivity.
    + unfold notin. rewrite Wi; [reflexivity | unfold found; rewrite Eh; discriminate |]. intro E'. rewrite E', same_path_refl in E. discriminate.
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

(* A group ended around a group kept: the end alone. *)
Lemma ended_absorbs_keep m k v hk hu c w r :
  let mK := keep m k v in
  wf improve m -> wf improve mK -> (forall e, In e (items m) -> fst (fst e) = group_of (snd e)) ->
  no_round (kind hk) -> find_group m k = Some hk -> k <> [] -> find_group m (up hk) = Some hu ->
  names_once (ended mK c w r) -> names_once (ended m c w r) ->
  found m c -> c <> [] -> within m k c = true -> k <> c ->
  alike (ended mK c w r) (ended m c w r).
Proof.
  intros mK W WK Sh U Hk Nk Hu NA NB Fc Nc Wkc Nkc.
  pose proof W as (T & _). pose proof WK as (TK & _). pose proof (wf_keepable m W) as Kp.
  apply (ended_absorbs_kept_as m mK k hk hu v (keep_at hk) (tasks m) c w r W WK Sh Hk Nk Hu (keep_fields m k v hk hu Kp U Hk Nk Hu));
    [intros y Fy Ny; apply (keep_within m k v hk hu c Kp U TK Hk Nk Hu Fc (fun E => Nkc (eq_sym E)) y Fy Ny) |
     intros x Hx; apply (tasks_in m x W Hx) | reflexivity | exact Fc | exact Nc | exact Wkc | exact Nkc | exact NA | exact NB].
Qed.

(* What a group apart from another gives back when it ends is not that
   other group. *)
Lemma back_not_apart m c w r k :
  wf improve m -> wf improve (ended m c w r) -> found m c -> c <> [] -> found m k -> within m c k = false -> within m k c = false ->
  back_of m c <> Saved [] [] [] [] [] -> forall x, found (ended m c w r) x -> within (ended m c w r) x (up_of m c) = true -> x <> k.
Proof.
  intros W WE Fc Nc Fk Ock Okc B x Fx Wx E. subst x.
  pose proof (back_apart improve m c w r k k W WE Fc Nc Fk Ock Okc B Fx Wx) as O. rewrite within_refl in O. discriminate.
Qed.

(* What a group inside another gives back when it ends is not that other
   group, where a task runs in it: a trial takes all its frame holds. *)
Lemma back_not_holder m c w r k t :
  wf improve m -> wf improve (ended m c w r) -> found m c -> In t (tasks m) -> group_of t = k ->
  within m c k = true -> within m k c = false ->
  back_of m c <> Saved [] [] [] [] [] -> forall x, found (ended m c w r) x -> within (ended m c w r) x (up_of m c) = true -> x <> k.
Proof.
  intros W WE Fc Ht Gt Wck Okc B x Fx Wx E. subst x.
  pose proof W as (T & _ & _ & _ & Th & _ & _ & _ & _ & _ & _ & Al & A & _). pose proof WE as (TE & NmE & _).
  pose proof (back_trial m c Al B) as Kc.
  assert (Fk : found m k) by (rewrite <- Gt; apply (tasks_in m t W Ht)).
  assert (Nck : c <> k) by (intro E; rewrite E, within_refl in Okc; discriminate).
  assert (Nc : c <> []).
  { intro E. rewrite E in Wck, Nck. apply within_iff in Wck. rewrite (chain_root m T) in Wck. destruct Wck as [E' | []]. exact (Nck E'). }
  unfold kind_of in Kc. destruct (find_group m c) as [hc |] eqn:Ec; [| discriminate].
  pose proof Ec as Ec'. apply find_group_some in Ec' as [Inc Gc].
  destruct (Th hc Inc Kc) as (Nt & _ & _).
  assert (Uc : up_of m c = up hc) by (unfold up_of; rewrite Ec; reflexivity).
  assert (W1 : within m (up hc) k = true).
  { rewrite (within_step m c k T Fc Nc), (same_path_ne k c (fun E => Nck (eq_sym E))), Uc in Wck. exact Wck. }
  assert (W2 : within m k (up hc) = true).
  { unfold within in Wx |- *. rewrite (chain_drop m c w r k A NmE T TE Fk Okc), Uc in Wx. exact Wx. }
  assert (Fu : found m (up hc)) by (rewrite <- Uc; apply found_up; assumption).
  apply (Nt t Ht). rewrite Gt. apply (within_antisym m k (up hc) T Fk W2 W1).
Qed.

(* A group ended beside a group kept, a trial or a round, where the end
   gives back nothing into the kept group: the tasks that stay after the
   end are those the end gives back and those outside it. *)
Lemma ended_kept_as m c w r K K' k hk hu v a ts ts' :
  let mE := ended m c w r in
  wf improve m -> wf improve mE -> wf improve K -> gives_back_inside m ->
  (forall e, In e (items m) -> fst (fst e) = group_of (snd e)) ->
  find_group m k = Some hk -> k <> [] -> find_group m (up hk) = Some hu ->
  kept_as m K k hk hu v a ts -> kept_as mE K' k hk hu v a ts' ->
  (forall x, found m x -> x <> k -> within K x c = within m x c) -> (forall x, In x ts -> found m (group_of x)) ->
  Permutation ts' (woken (awaiting m) c r None ++ back_tasks (back_of m c) ++ filter (fun x => notin m c (group_of x)) ts) ->
  names_once K' -> names_once (ended K c w r) ->
  found m c -> c <> [] -> within m k c = false ->
  (back_of m c <> Saved [] [] [] [] [] -> forall x, found mE x -> within mE x (up_of m c) = true -> x <> k) ->
  alike K' (ended K c w r).
Proof.
  intros mE W WE WK I Sh Hk Nk Hu KA KB Wi Fts Pts NA NB Fc Nc Okc Bo.
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _).
  pose proof WE as (TE & NmE & _). pose proof WK as (TK & NK & _).
  pose proof Hk as Hk'. apply find_group_some in Hk' as [Hink Gk].
  assert (Fk : found m k) by (unfold found; congruence).
  assert (Eu : up_of m k = up hk) by (unfold up_of; rewrite Hk; reflexivity).
  assert (Fu : found m (up hk)) by (unfold found; congruence).
  assert (Ouc : within m (up hk) c = false).
  { destruct (within m (up hk) c) eqn:E; [| reflexivity]. rewrite (within_step m k c T Fk Nk), Eu, E, orb_true_r in Okc. discriminate. }
  assert (Nuk : up hk <> k).
  { intro E. pose proof (up_not_within m k T Fk Nk) as Nw. rewrite Eu, E, within_refl in Nw. discriminate. }
  assert (Ck : c <> k) by (intro E; rewrite E, within_refl in Okc; discriminate).
  assert (Fx1 : forall x, found m x -> within m x c = false -> find_group mE x = find_group m x)
    by (intros x Fx Ox; unfold mE; apply find_group_drop; [exact A | exact NmE | exact Fx | exact Ox]).
  assert (HkE : find_group mE k = Some hk) by (rewrite Fx1; [exact Hk | exact Fk | exact Okc]).
  assert (HuE : find_group mE (up hk) = Some hu) by (rewrite Fx1; [exact Hu | exact Fu | exact Ouc]).
  destruct KA as (Kt & Kw & Ki & Kx & Kv & L & FL & Kf).
  destruct KB as (Lt & Lw & Li & Lx & Lv & L' & FL' & Lf).
  assert (Nt : forall x, found m x -> x <> k -> notin K c x = notin m c x)
    by (intros x0 Fx Nx; unfold notin; rewrite (Wi x0 Fx Nx); reflexivity).
  assert (Nu' : notin K c (up hk) = true) by (rewrite (Nt _ Fu Nuk); unfold notin; rewrite Ouc; reflexivity).
  assert (Nk' : notin m c k = true) by (unfold notin; rewrite Okc; reflexivity).
  assert (Ntk : forall y, found m y -> notin K c (into k (up hk) y) = notin m c y).
  { intros y Fy. unfold into. destruct (same_path y k) eqn:E; [apply same_path_true in E; subst y; rewrite Nu', Nk'; reflexivity | ].
    apply Nt; [exact Fy |]. intro E'. rewrite E', same_path_refl in E. discriminate. }
  pose proof (back_inside m c w r A I) as (Bg & Bt & Bw & Bi & Bx). cbv zeta in Bg, Bt, Bw, Bi, Bx. fold mE in Bg, Bt, Bw, Bi, Bx.
  destruct (drop_fields m c w r A) as (Dt & Dg & Dw & Di & Dx & Dv). fold mE in Dt, Dg, Dw, Di, Dx, Dv.
  assert (BtK : forall x, In x (back_tasks (back_of m c)) -> group_of x <> k).
  { intros x Hx. apply (Bo (back_nonempty_tasks m c x Hx) (group_of x)); [| apply Bt; exact Hx].
    apply (tasks_in mE x WE). rewrite Dt. apply in_or_app. right. apply in_or_app. left. exact Hx. }
  assert (BwK : forall e, In e (back_waiters (back_of m c)) -> fst (fst e) <> k /\ group_of (snd e) <> k).
  { intros e He. destruct (Bw e He) as [[Wx _] Wy].
    assert (Ie : In e (awaiting mE)) by (rewrite Dw; unfold unwaited; apply filter_In; split;
                                          [apply in_or_app; left; exact He | rewrite (back_fresh m c A e He); reflexivity]).
    pose proof WE as (_ & _ & _ & _ & _ & WpE & _ & WlE & _).
    split; [exact (Bo (back_nonempty_waiters m c e He) _ (WlE _ Ie) Wx) | exact (Bo (back_nonempty_waiters m c e He) _ (waiter_found mE e TE WlE WpE Ie) Wy)]. }
  assert (BiK : forall e, In e (back_items (back_of m c)) -> fst (fst e) <> k /\ group_of (snd e) <> k).
  { intros e He. destruct (Bi e He) as [Wx Wy].
    assert (Ie : In e (items mE)) by (rewrite Di; apply in_or_app; left; exact He).
    pose proof WE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & [_ GE] & _). destruct (GE e Ie) as [F1 F2].
    split; [exact (Bo (back_nonempty_items m c e He) _ F1 Wx) | exact (Bo (back_nonempty_items m c e He) _ F2 Wy)]. }
  assert (BxK : forall e, In e (back_asides (back_of m c)) -> trial_of e <> k).
  { intros e He. destruct (Bx e He) as [Wx _].
    assert (Ie : In e (aside mE)) by (rewrite Dx; apply in_or_app; left; exact He).
    pose proof WE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [AlE _] & _). destruct (AlE e Ie) as (h & Eh & _).
    exact (Bo (back_nonempty_asides m c e He) _ ltac:(unfold found; rewrite Eh; discriminate) Wx). }
  assert (Bk : back_of K c = back_of m c).
  { unfold back_of. rewrite Kx. rewrite find_filter_keep_in; [reflexivity |]. intros e _ Ee. apply same_path_true in Ee. rewrite Ee.
    destruct (same_path c k) eqn:E; [apply same_path_true in E; contradiction | reflexivity]. }
  assert (Wkc : woken (awaiting K) c r None = map (rehome_task k (up hk)) (woken (awaiting m) c r None)).
  { rewrite Kw. unfold woken, unwaited. rewrite find_filter_keep_in.
    - rewrite find_rehome_waiters. destruct (List.find (fun e => same_path (fst (fst e)) c) (awaiting m)) as [[[a1 k0] t0] |]; reflexivity.
    - intros e _ Ee. apply same_path_true in Ee. rewrite Ee. destruct (same_path c k) eqn:E; [apply same_path_true in E; contradiction | reflexivity]. }
  assert (Wkk : woken (awaiting mE) k (Ok v) a = woken (awaiting m) k (Ok v) a).
  { rewrite Dw. unfold woken, unwaited. rewrite find_filter_keep_in.
    - rewrite find_app, find_none_intro.
      + rewrite find_filter_keep_in; [reflexivity |]. intros e He Ee. apply same_path_true in Ee.
        rewrite (waiter_up m e k Wp He Ee Fk), Eu. apply orb_true_iff. right. unfold notin. rewrite Ouc. reflexivity.
      + intros e He. destruct (same_path (fst (fst e)) k) eqn:E; [| reflexivity]. apply same_path_true in E. exfalso. exact (proj1 (BwK e He) E).
    - intros e _ Ee. apply same_path_true in Ee. rewrite Ee. destruct (same_path k c) eqn:E; [apply same_path_true in E; congruence | reflexivity]. }
  assert (Kc : kind_of K c = kind_of m c).
  { unfold kind_of. rewrite Kf. destruct (same_path c k) eqn:E1; [apply same_path_true in E1; contradiction |].
    destruct (same_path c (up hk)) eqn:E2; [apply same_path_true in E2; subst c; rewrite within_refl in Ouc; discriminate |].
    destruct (find_group m c); reflexivity. }
  assert (AK : asides_fresh K) by apply WK.
  destruct (drop_fields K c w r AK) as (Et & Eg & Ew & Ei & Ex & Ev).
  rewrite Bk in Et, Eg, Ew, Ei, Ex. rewrite Wkc in Et.
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite Lt, Wkk, Et, Kt. rewrite filter_app.
    rewrite (filter_none_true _ (woken (awaiting m) k (Ok v) a)).
    2: { intros x0 Hx. rewrite (woken_group m k (Ok v) a x0 Wp Hx Fk), Eu. exact Nu'. }
    rewrite filter_map_swap.
    rewrite (filter_ext_in (fun x0 => notin K c (group_of (rehome_task k (up hk) x0))) (fun x0 => notin m c (group_of x0))).
    2: { intros x0 Hx. unfold rehome_task. cbn [group_of moved]. apply Ntk, Fts, Hx. }
    eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, Pts |]. rewrite !map_app.
    rewrite (map_id_in (rehome_task k (up hk)) (back_tasks (back_of m c))) by (intros x0 Hx; apply rehome_task_same; apply BtK; exact Hx).
    match goal with |- Permutation (?A ++ ?B ++ ?C ++ ?D) (?B ++ ?C ++ ?A ++ ?D) =>
      rewrite (app_assoc B C (A ++ D)), (app_assoc B C D); apply Permutation_app_swap_app end.
  - rewrite Lw, Dw, Ew, Kw. unfold unwaited.
    set (nk := fun e : waiter => negb (same_path (fst (fst e)) k)). set (nc := fun e : waiter => negb (same_path (fst (fst e)) c)).
    set (Q := fun e : waiter => same_path (fst (fst e)) c || notin m c (group_of (snd e))).
    set (QK := fun e : waiter => same_path (fst (fst e)) c || notin K c (group_of (snd e))).
    change (filter (fun e => negb (same_path (fst (fst e)) k))) with (filter nk).
    change (filter (fun e => negb (same_path (fst (fst e)) c))) with (filter nc).
    change (filter (fun e => same_path (fst (fst e)) c || notin m c (group_of (snd e)))) with (filter Q).
    change (filter (fun e => same_path (fst (fst e)) c || notin K c (group_of (snd e)))) with (filter QK).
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
                           (fun e => negb (same_path (trial_of e) k) && notin K c (trial_of e))); [apply up_to_refl, aside_alike_refl |].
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
    intro x. rewrite Lf. rewrite (find_group_drop_all K c w r x AK NK), Bk.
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
           destruct (Bg h Hh) as [Wh Nh]. assert (Nh0 : gid h <> []).
           { intro E0. apply Nh. rewrite E0 in Wh |- *. apply within_iff in Wh. rewrite (chain_root mE TE) in Wh. destruct Wh as [E1' | []]. exact E1'. }
           rewrite (within_step mE (gid h) (up_of m c) TE Fh Nh0), (same_path_ne (up_of m c) (gid h) (fun E => Nh (eq_sym E))) in Wh.
           unfold up_of at 1 in Wh. rewrite (find_group_in mE h NmE Hin) in Wh.
           apply (Bo (back_nonempty_groups m c h Hh) (up h)); [| exact Wh].
           pose proof (found_up mE (gid h) TE Fh) as Fu'. unfold up_of in Fu'. rewrite (find_group_in mE h NmE Hin) in Fu'. exact Fu'.
        -- rewrite Kf, E1, E2. destruct (find_group m x) as [hx |] eqn:Ex0; [| exact Logic.I]. cbn [option_map].
           assert (Fx : found m x) by (unfold found; congruence). assert (Nxk : x <> k) by (intro E; rewrite E, same_path_refl in E1; discriminate).
           rewrite (Nt x Fx Nxk). destruct (notin m c x); [apply opt_alike_refl | exact Logic.I].
Qed.

(* A group ended, and a group apart from it kept. *)
Lemma ended_keep_alike m c w r k v hk hu :
  let mE := ended m c w r in let mK := keep m k v in
  wf improve m -> wf improve mE -> wf improve mK -> gives_back_inside m ->
  (forall e, In e (items m) -> fst (fst e) = group_of (snd e)) ->
  no_round (kind hk) -> find_group m k = Some hk -> k <> [] -> find_group m (up hk) = Some hu ->
  names_once (keep mE k v) -> names_once (ended mK c w r) ->
  found m c -> c <> [] -> within m c k = false -> within m k c = false ->
  alike (keep mE k v) (ended mK c w r).
Proof.
  intros mE mK W WE WK I Sh U Hk Nk Hu NA NB Fc Nc Ock Okc.
  pose proof W as (T & Nm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A & _). pose proof WE as (TE & NmE & _). pose proof WK as (TK & _).
  pose proof (wf_keepable m W) as Kp. pose proof (wf_keepable mE WE) as KpE.
  assert (Fk : found m k) by (unfold found; rewrite Hk; discriminate).
  assert (Fu : found m (up hk)) by (unfold found; rewrite Hu; discriminate).
  assert (Ouc : within m (up hk) c = false).
  { destruct (within m (up hk) c) eqn:E; [| reflexivity].
    rewrite (within_step m k c T Fk Nk) in Okc. unfold up_of in Okc. rewrite Hk, E, orb_true_r in Okc. discriminate. }
  assert (Ck : c <> k) by (intro E; rewrite E, within_refl in Ock; discriminate).
  assert (HkE : find_group mE k = Some hk) by (unfold mE; rewrite find_group_drop; [exact Hk | exact A | exact NmE | exact Fk | exact Okc]).
  assert (HuE : find_group mE (up hk) = Some hu) by (unfold mE; rewrite find_group_drop; [exact Hu | exact A | exact NmE | exact Fu | exact Ouc]).
  apply (ended_kept_as m c w r mK (keep mE k v) k hk hu v (keep_at hk) (tasks m) (tasks mE) W WE WK I Sh Hk Nk Hu
           (keep_fields m k v hk hu Kp U Hk Nk Hu) (keep_fields mE k v hk hu KpE U HkE Nk HuE));
    [intros x Fx Nx; apply (keep_within m k v hk hu c Kp U TK Hk Nk Hu Fc Ck x Fx Nx) | intros x Hx; apply (tasks_in m x W Hx) |
     apply Permutation_refl'; exact (proj1 (drop_fields m c w r A)) | exact NA | exact NB | exact Fc | exact Nc | exact Okc |
     apply (back_not_apart m c w r k W WE Fc Nc Fk Ock Okc)].
Qed.

(* Two groups apart hold no fact in common in their layers. *)
Lemma layers_apart m k1 hk1 k2 hk2 f v :
  wf improve m -> layers_home m -> tries m ->
  find_group m k1 = Some hk1 -> k1 <> [] -> find_group m k2 = Some hk2 -> k2 <> [] ->
  within m (frame_of m k2) (frame_of m k1) = false -> within m (frame_of m k1) (frame_of m k2) = false ->
  find (layer hk1) f = Some v -> find (layer hk2) f = None.
Proof.
  intros W L Tr H1 N1 H2 N2 A1 A2 Hv. pose proof W as (T & Nm & _).
  apply find_group_some in H1 as [In1 G1]. apply find_group_some in H2 as [In2 G2].
  destruct (find (layer hk2) f) as [v2 |] eqn:E2; [| reflexivity]. exfalso.
  pose proof (L hk1 f v In1 ltac:(congruence) Hv) as M1. pose proof (L hk2 f v2 In2 ltac:(congruence) E2) as M2.
  rewrite G1 in M1. rewrite G2 in M2.
  assert (F1 : found m k1) by (rewrite <- G1; apply group_found; assumption).
  assert (F2 : found m k2) by (rewrite <- G2; apply group_found; assumption).
  assert (FF1 : found m (frame_of m k1)) by (apply (chain_found m k1); [exact T | exact F1 | apply frame_of_in]).
  assert (FF2 : found m (frame_of m k2)) by (apply (chain_found m k2); [exact T | exact F2 | apply frame_of_in]).
  rewrite (made_apart m (frame_of m k1) (frame_of m k2) f W Tr FF1 FF2 A2 A1 M1) in M2. discriminate.
Qed.

(* The waiter of a group, after another group apart is kept, is as it was. *)
(* A group kept wakes no waiter of another group but its own. *)
Lemma woken_kept_as m K k hk hu v a0 ts g r a :
  kept_as m K k hk hu v a0 ts -> waiter_in_parent m -> found m g -> g <> k -> up_of m g <> k ->
  woken (awaiting K) g r a = woken (awaiting m) g r a.
Proof.
  intros (_ & Kw & _) Wp Fg Ngk Ug. rewrite Kw.
  unfold woken, unwaited. rewrite find_filter_keep_in.
  - rewrite find_rehome_waiters. destruct (List.find (fun e => same_path (fst (fst e)) g) (awaiting m)) as [[[a1 k0] t0] |] eqn:Ef; [| reflexivity].
    simpl. apply find_some in Ef as [He Ea]. simpl in Ea. apply same_path_true in Ea. subst a1.
    destruct (find_group m g) as [hg |] eqn:Eg; [| contradiction].
    assert (Gt0 : group_of t0 = up_of m g) by (rewrite (Wp g k0 t0 hg He Eg); unfold up_of; rewrite Eg; reflexivity).
    unfold into. rewrite Gt0. destruct (same_path (up_of m g) k) eqn:E; [apply same_path_true in E; contradiction | reflexivity].
  - intros e _ Ee. apply same_path_true in Ee. rewrite Ee. destruct (same_path g k) eqn:E; [apply same_path_true in E; contradiction | reflexivity].
Qed.

Lemma woken_keep m k v hk hu g r a :
  keepable m -> no_round (kind hk) -> find_group m k = Some hk -> k <> [] -> find_group m (up hk) = Some hu ->
  found m g -> g <> k -> up_of m g <> k ->
  woken (awaiting (keep m k v)) g r a = woken (awaiting m) g r a.
Proof.
  intros Kp U Hk Nk Hu. pose proof Kp as (_ & _ & Wp & _). apply (woken_kept_as m _ k hk hu v _ _ g r a (keep_fields m k v hk hu Kp U Hk Nk Hu) Wp).
Qed.

(* Two values joined into a third in either order give one value. *)
Lemma merged_comm c o a w :
  (forall o' a', o = Some o' -> a = Some a' -> improve c o' a' <> None) -> (forall o' w', o = Some o' -> w = Some w' -> improve c o' w' <> None) ->
  merged c (merged c o a) w = merged c (merged c o w) a.
Proof.
  intros N1 N2. unfold merged. pose proof laws as (_ & Cm & As).
  destruct a as [v |]; [| destruct w; [destruct o; reflexivity | reflexivity]].
  destruct o as [o' |], w as [w' |]; cbn.
  - specialize (N1 o' v eq_refl eq_refl). specialize (N2 o' w' eq_refl eq_refl).
    destruct (improve c o' v) as [x |] eqn:Ea; [| contradiction]. destruct (improve c o' w') as [y |] eqn:Eb; [| contradiction].
    pose proof (As c o' v w') as A1. pose proof (As c o' w' v) as A2. rewrite Ea in A1. rewrite Eb in A2. rewrite A1, A2, Cm. reflexivity.
  - destruct (improve c o' v); reflexivity.
  - apply Cm.
  - reflexivity.
Qed.

(* Two groups apart kept, each after the other, a trial's keep or a
   round's: the tasks that stay each side are the same [R], and each
   layer joins the group around whole, so where both are kept into one
   group the joins meet in either order. *)
Lemma kept_kept_as m K1 K2 A B k1 hk1 hu1 v1 a1 ts1 ts1' k2 hk2 hu2 v2 a2 ts2 ts2' R :
  tree m -> waiter_in_parent m ->
  find_group m k1 = Some hk1 -> k1 <> [] -> find_group m (up hk1) = Some hu1 ->
  find_group m k2 = Some hk2 -> k2 <> [] -> find_group m (up hk2) = Some hu2 ->
  within m k1 k2 = false -> within m k2 k1 = false ->
  kept_as m K1 k1 hk1 hu1 v1 a1 ts1 -> kept_as m K2 k2 hk2 hu2 v2 a2 ts2 ->
  (forall hb, find_group K2 (up hk1) = Some hb -> kept_as K2 A k1 hk1 hb v1 a1 ts1') ->
  (forall hb, find_group K1 (up hk2) = Some hb -> kept_as K1 B k2 hk2 hb v2 a2 ts2') ->
  Permutation ts1' (woken (awaiting m) k2 (Ok v2) a2 ++ map (rehome_task k2 (up hk2)) R) ->
  Permutation ts2' (woken (awaiting m) k1 (Ok v1) a1 ++ map (rehome_task k1 (up hk1)) R) ->
  (forall f o a, find (layer hu1) f = Some o -> find (layer hk1) f = Some a -> improve f o a <> None) ->
  (forall f o a, find (layer hu2) f = Some o -> find (layer hk2) f = Some a -> improve f o a <> None) ->
  names_once A -> names_once B -> alike A B.
Proof.
  intros T Wp H1 N1 Hu1 H2 N2 Hu2 O12 O21 KA1 KA2 KB1 KB2 PA PB J1 J2 NA NB.
  pose proof H1 as H1'. apply find_group_some in H1' as [In1 G1]. pose proof H2 as H2'. apply find_group_some in H2' as [In2 G2].
  assert (F1 : found m k1) by (unfold found; congruence). assert (F2 : found m k2) by (unfold found; congruence).
  assert (E1 : up_of m k1 = up hk1) by (unfold up_of; rewrite H1; reflexivity).
  assert (E2 : up_of m k2 = up hk2) by (unfold up_of; rewrite H2; reflexivity).
  assert (N12 : k1 <> k2) by (intro E; rewrite E, within_refl in O21; discriminate).
  assert (U12 : up hk1 <> k2) by (intro E; rewrite (within_step m k1 k2 T F1 N1), E1, E, within_refl, orb_true_r in O12; discriminate).
  assert (U21 : up hk2 <> k1) by (intro E; rewrite (within_step m k2 k1 T F2 N2), E2, E, within_refl, orb_true_r in O21; discriminate).
  pose proof KA1 as (K1t & K1w & K1i & K1x & K1v & L1 & FL1 & K1f).
  pose proof KA2 as (K2t & K2w & K2i & K2x & K2v & L2 & FL2 & K2f).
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
                                                then Group (gid hu2) (up hu2) (kind hu2) L2 (made hk2 ++ made hu2) (main hu2) (ends hu2) (frozen hu2) else hu1)).
  { rewrite K2f. destruct (same_path (up hk1) k2) eqn:E; [apply same_path_true in E; contradiction |].
    destruct (same_path (up hk1) (up hk2)) eqn:E'; [reflexivity |]. rewrite Hu1. cbn. rewrite reup_same; [reflexivity | exact Uu1]. }
  assert (Hu2b : find_group K1 (up hk2) = Some (if same_path (up hk2) (up hk1)
                                                then Group (gid hu1) (up hu1) (kind hu1) L1 (made hk1 ++ made hu1) (main hu1) (ends hu1) (frozen hu1) else hu2)).
  { rewrite K1f. destruct (same_path (up hk2) k1) eqn:E; [apply same_path_true in E; contradiction |].
    destruct (same_path (up hk2) (up hk1)) eqn:E'; [reflexivity |]. rewrite Hu2. cbn. rewrite reup_same; [reflexivity | exact Uu2]. }
  destruct (KB1 _ Hu1b) as (At & Aw & Ai & Ax & Av & LA & FLA & Af).
  destruct (KB2 _ Hu2b) as (Bt & Bw & Bi & Bx & Bv & LB & FLB & Bf).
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
              apply merged_comm; intros o' a' Eo Ea; first [ exact (J1 f o' a' Eo Ea) | exact (J2 f o' a' Eo Ea) ].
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

(* A group no keep touches, found as it was. *)
Lemma kept_as_found m K k hk hu v a ts y hy :
  kept_as m K k hk hu v a ts -> find_group m y = Some hy -> y <> k -> y <> up hk -> up hy <> k -> find_group K y = Some hy.
Proof.
  intros (_ & _ & _ & _ & _ & L & _ & Kf) Hy N1 N2 N3. rewrite Kf, (same_path_ne y k N1), (same_path_ne y (up hk) N2), Hy. cbn.
  rewrite reup_same; [reflexivity | exact N3].
Qed.


(* Two groups apart kept. *)
Lemma keep_keep_alike m k1 v1 hk1 hu1 k2 v2 hk2 hu2 :
  let m1 := keep m k1 v1 in let m2 := keep m k2 v2 in
  wf improve m -> wf improve m1 -> wf improve m2 ->
  no_round (kind hk1) -> no_round (kind hk2) -> find_group m k1 = Some hk1 -> k1 <> [] -> find_group m (up hk1) = Some hu1 ->
  find_group m k2 = Some hk2 -> k2 <> [] -> find_group m (up hk2) = Some hu2 ->
  names_once (keep m2 k1 v1) -> names_once (keep m1 k2 v2) ->
  within m k1 k2 = false -> within m k2 k1 = false ->
  alike (keep m2 k1 v1) (keep m1 k2 v2).
Proof.
  intros m1 m2 W W1 W2 U1 U2 H1 N1 Hu1 H2 N2 Hu2 NA NB O12 O21.
  pose proof W as (T & _ & _ & _ & _ & Wp & _).
  pose proof (wf_keepable m W) as Kp. pose proof (wf_keepable m1 W1) as Kp1. pose proof (wf_keepable m2 W2) as Kp2.
  assert (F1 : found m k1) by (unfold found; rewrite H1; discriminate). assert (F2 : found m k2) by (unfold found; rewrite H2; discriminate).
  assert (E1 : up_of m k1 = up hk1) by (unfold up_of; rewrite H1; reflexivity).
  assert (E2 : up_of m k2 = up hk2) by (unfold up_of; rewrite H2; reflexivity).
  assert (N12 : k1 <> k2) by (intro E; rewrite E, within_refl in O21; discriminate).
  assert (U12 : up hk1 <> k2) by (intro E; rewrite (within_step m k1 k2 T F1 N1), E1, E, within_refl, orb_true_r in O12; discriminate).
  assert (U21 : up hk2 <> k1) by (intro E; rewrite (within_step m k2 k1 T F2 N2), E2, E, within_refl, orb_true_r in O21; discriminate).
  pose proof (keep_fields m k1 v1 hk1 hu1 Kp U1 H1 N1 Hu1) as KA1. pose proof (keep_fields m k2 v2 hk2 hu2 Kp U2 H2 N2 Hu2) as KA2.
  fold m1 in KA1. fold m2 in KA2.
  pose proof (kept_as_found m m2 k2 hk2 hu2 v2 _ _ k1 hk1 KA2 H1 N12 (fun E => U21 (eq_sym E)) U12) as H1b.
  pose proof (kept_as_found m m1 k1 hk1 hu1 v1 _ _ k2 hk2 KA1 H2 (fun E => N12 (eq_sym E)) (fun E => U12 (eq_sym E)) U21) as H2b.
  apply (kept_kept_as m m1 m2 (keep m2 k1 v1) (keep m1 k2 v2) k1 hk1 hu1 v1 (keep_at hk1) (tasks m) (tasks m2)
           k2 hk2 hu2 v2 (keep_at hk2) (tasks m) (tasks m1) (tasks m) T Wp H1 N1 Hu1 H2 N2 Hu2 O12 O21 KA1 KA2);
    [intros hb Hb; apply (keep_fields m2 k1 v1 hk1 hb Kp2 U1 H1b N1 Hb) | intros hb Hb; apply (keep_fields m1 k2 v2 hk2 hb Kp1 U2 H2b N2 Hb) |
     rewrite (proj1 KA2); apply Permutation_refl | rewrite (proj1 KA1); apply Permutation_refl |
     intros f o a; apply (keep_joins_layers m k1 hk1 hu1 f o a Kp U1 H1 N1 Hu1) | intros f o a; apply (keep_joins_layers m k2 hk2 hu2 f o a Kp U2 H2 N2 Hu2) |
     exact NA | exact NB].
Qed.

(* A fact a task tells in its group is none a group apart from it holds:
   the group's facts were made inside its frame, which the task is outside. *)
Lemma told_not_kept m j u c k hk :
  wf improve m -> layers_home m -> tries m -> kind_of m [] = Root -> still_beside_trials improve final whole cells_of shape_of rule declare m ->
  nth_error (tasks m) j = Some u -> step_task m j u <> None -> made_here m (group_of u) c = true ->
  find_group m k = Some hk -> no_round (kind hk) -> k <> [] -> within m (group_of u) k = false ->
  find (layer hk) c = None.
Proof.
  intros W L Tr Rt Sb Hj St Mh Hk Uk Nk Ou. destruct (find (layer hk) c) as [x |] eqn:E; [| reflexivity]. exfalso.
  pose proof W as (T & _). pose proof Hk as Hk'. apply find_group_some in Hk' as [Hin Gk].
  pose proof (L hk c x Hin ltac:(congruence) E) as Mi. rewrite Gk in Mi.
  assert (Fk : found m k) by (unfold found; congruence).
  assert (Kk : no_round (kind_of m k)) by (unfold kind_of; rewrite Hk; exact Uk).
  rewrite <- (home_frame m k Kk T (through_root m Rt) Fk) in Mi.
  assert (Off : within m (group_of u) (home m k) = false) by (apply (task_off_line m k j u W Sb Fk Hj St Ou)).
  pose proof (made_here_irrelevant m (group_of u) c (home m k) W Tr (tasks_in m u W (nth_error_In _ _ Hj)) Off Mh) as Ir.
  unfold relevant in Ir. rewrite Mi in Ir. discriminate.
Qed.

(* The group around a round kept, where a simple step changes it alike
   before the keep and after it: it tells nothing the round holds. *)
Lemma kept_at_name_alike gn kc hu hk LA L :
  (forall f, find LA f = merged f (find (layer (at_name gn kc hu)) f) (find (layer hk) f)) ->
  (forall f, find L f = merged f (find (layer hu) f) (find (layer hk) f)) ->
  (forall c0 x0, kc = gTold c0 x0 -> gn = gid hu -> find (layer hk) c0 = None) ->
  opt_alike (Some (Group (gid (at_name gn kc hu)) (up (at_name gn kc hu)) (kind (at_name gn kc hu)) LA (made hk ++ made (at_name gn kc hu))
                         (main (at_name gn kc hu)) (ends (at_name gn kc hu)) (frozen (at_name gn kc hu))))
            (Some (at_name gn kc (Group (gid hu) (up hu) (kind hu) L (made hk ++ made hu) (main hu) (ends hu) (frozen hu)))).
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

(* A simple step of a task beside a group kept, a trial or a round: the
   tasks that stay are the same [R] each side; the step changes the group
   around the kept one alike before the keep and after it ([Hu0]), and no
   other group but as it did ([Hoth]). *)
Lemma simple_kept_as m j u ts gn kc gn' kc' ng nw ni K Ks k hk hu v a tsK tsA j2 R :
  let mS := do_edit m j (Simple ts gn kc ng nw ni) in
  wf improve m -> wf improve mS ->
  nth_error (tasks m) j = Some u -> simple_from m u ts gn kc ng nw ni ->
  find_group m k = Some hk -> k <> [] -> find_group m (up hk) = Some hu -> group_of u <> k ->
  kept_as m K k hk hu v a tsK -> kept_as mS Ks k hk (at_name gn kc hu) v a tsA ->
  Permutation tsA (ts ++ R) -> Permutation (without j2 (tasks K)) (woken (awaiting m) k (Ok v) a ++ map (rehome_task k (up hk)) R) ->
  (forall h0, gid h0 <> up hk -> at_name gn' kc' h0 = at_name gn kc h0) ->
  (forall LA L, (forall f, find LA f = merged f (find (layer (at_name gn kc hu)) f) (find (layer hk) f)) ->
                (forall f, find L f = merged f (find (layer hu) f) (find (layer hk) f)) ->
     opt_alike (Some (Group (gid (at_name gn kc hu)) (up (at_name gn kc hu)) (kind (at_name gn kc hu)) LA (made hk ++ made (at_name gn kc hu))
                            (main (at_name gn kc hu)) (ends (at_name gn kc hu)) (frozen (at_name gn kc hu))))
               (Some (at_name gn' kc' (Group (gid hu) (up hu) (kind hu) L (made hk ++ made hu) (main hu) (ends hu) (frozen hu))))) ->
  names_once Ks -> names_once (do_edit K j2 (Simple ts gn' kc' ng nw ni)) ->
  alike Ks (do_edit K j2 (Simple ts gn' kc' ng nw ni)).
Proof.
  intros mS W WS Hj Sf Hk Nk Hu Nuk KA KB PA PB Hoth Hu0 NA NB.
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _).
  pose proof WS as (TS & NmS & _).
  pose proof (simple_fresh improve m u ts gn kc ng nw ni Sf) as Fr.
  pose proof Sf as (Sts & Sng & Snw & Sk & _ & Stold & _ & Sni).
  assert (Hun : In u (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Fu : found m (group_of u)) by (apply (tasks_in m u W Hun)).
  pose proof Hk as Hk'. apply find_group_some in Hk' as [Hink Gk].
  assert (Fk : found m k) by (unfold found; congruence).
  assert (Ngk : forall h, ng = [h] -> gid h <> k).
  { intros h Eh E. destruct Sng as [E0 | [h' [E0 [_ Fh]]]]; [rewrite E0 in Eh; discriminate |]. rewrite E0 in Eh. injection Eh as <-.
    apply Fk. rewrite <- E. exact Fh. }
  assert (Gk' : gn = group_of u \/ kc = gNone) by (destruct Sk as [E | E]; [right; exact E | left; exact E]).
  assert (HkS : find_group mS k = Some hk).
  { unfold mS. rewrite (find_group_simple_old improve m j ts gn kc ng nw ni k Fr Fk), Hk. cbn. unfold at_name.
    destruct (same_path (gid hk) gn) eqn:E; [| reflexivity]. apply same_path_true in E. rewrite Gk in E.
    destruct Gk' as [Eg | Ek]; [subst gn; exfalso; apply Nuk; symmetry; exact E | subst kc; reflexivity]. }
  assert (Fu' : found m (up hk)) by (unfold found; congruence).
  assert (HuS : find_group mS (up hk) = Some (at_name gn kc hu))
    by (unfold mS; rewrite (find_group_simple_old improve m j ts gn kc ng nw ni (up hk) Fr Fu'), Hu; reflexivity).
  destruct KB as (At & Aw & Ai & Ax & Av & LA & FLA & Af).
  destruct KA as (Kt & Kw & Ki & Kx & Kv & L0 & FL & Kf).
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
  - rewrite At. change (tasks (do_edit K j2 (Simple ts gn' kc' ng nw ni))) with (ts ++ without j2 (tasks K)).
    change (awaiting mS) with (nw ++ awaiting m). rewrite woken_app by exact Fnw.
    eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, PA |].
    eapply Permutation_trans; [| apply Permutation_app_head, Permutation_sym, PB].
    rewrite map_app, Rts. apply Permutation_app_swap_app.
  - rewrite Aw. change (awaiting (do_edit K j2 (Simple ts gn' kc' ng nw ni))) with (nw ++ awaiting K). rewrite Kw.
    change (awaiting mS) with (nw ++ awaiting m). unfold unwaited. rewrite map_app, filter_app, Rnw.
    rewrite (filter_none_true _ nw) by (intros e He; rewrite (Fnw e He); reflexivity). apply Permutation_refl.
  - rewrite Ai. change (items (do_edit K j2 (Simple ts gn' kc' ng nw ni))) with (ni ++ items K). rewrite Ki.
    change (items mS) with (ni ++ items m). rewrite map_app, Rni. apply Permutation_refl.
  - rewrite Ax. change (aside (do_edit K j2 (Simple ts gn' kc' ng nw ni))) with (aside K). rewrite Kx. apply up_to_refl, aside_alike_refl.
  - rewrite Av. change (verdicts (do_edit K j2 (Simple ts gn' kc' ng nw ni))) with (verdicts K). rewrite Kv. apply Permutation_refl.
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

(* A simple step of a task, and a group apart from the task kept. *)
Lemma simple_keep_alike m j u ts gn kc ng nw ni k v hk hu j2 :
  let mS := do_edit m j (Simple ts gn kc ng nw ni) in let mK := keep m k v in
  wf improve m -> wf improve mS -> wf improve mK -> layers_home m -> tries m -> kind_of m [] = Root ->
  still_beside_trials improve final whole cells_of shape_of rule declare m ->
  nth_error (tasks m) j = Some u -> step_task m j u <> None -> simple_from m u ts gn kc ng nw ni ->
  no_round (kind hk) -> find_group m k = Some hk -> k <> [] -> find_group m (up hk) = Some hu -> within m (group_of u) k = false ->
  names_once (keep mS k v) -> names_once (do_edit mK j2 (Simple ts gn kc ng nw ni)) -> nth_error (tasks mK) j2 = Some u ->
  alike (keep mS k v) (do_edit mK j2 (Simple ts gn kc ng nw ni)).
Proof.
  intros mS mK W WS WK L Tr Rt Sb Hj St Sf U Hk Nk Hu Ou NA NB Hj2.
  pose proof W as (T & _). pose proof WS as (TS & _).
  pose proof (simple_fresh improve m u ts gn kc ng nw ni Sf) as Fr.
  pose proof Sf as (_ & _ & _ & Sk & _ & Stold & _).
  assert (Hun : In u (tasks m)) by (eapply nth_error_In; eassumption).
  pose proof Hk as Hk'. apply find_group_some in Hk' as [Hink Gk].
  assert (Fk : found m k) by (unfold found; congruence).
  assert (Nuk : group_of u <> k) by (intro E; rewrite E, within_refl in Ou; discriminate).
  assert (Gk' : gn = group_of u \/ kc = gNone) by (destruct Sk as [E | E]; [right; exact E | left; exact E]).
  assert (HkS : find_group mS k = Some hk).
  { unfold mS. rewrite (find_group_simple_old improve m j ts gn kc ng nw ni k Fr Fk), Hk. cbn. unfold at_name.
    destruct (same_path (gid hk) gn) eqn:E; [| reflexivity]. apply same_path_true in E. rewrite Gk in E.
    destruct Gk' as [Eg | Ek]; [subst gn; exfalso; apply Nuk; symmetry; exact E | subst kc; reflexivity]. }
  assert (Fu' : found m (up hk)) by (unfold found; congruence).
  assert (HuS : find_group mS (up hk) = Some (at_name gn kc hu))
    by (unfold mS; rewrite (find_group_simple_old improve m j ts gn kc ng nw ni (up hk) Fr Fu'), Hu; reflexivity).
  pose proof (wf_keepable m W) as Kp. pose proof (wf_keepable mS WS) as KpS.
  pose proof (keep_fields m k v hk hu Kp U Hk Nk Hu) as KA. fold mK in KA.
  apply (simple_kept_as m j u ts gn kc gn kc ng nw ni mK (keep mS k v) k hk hu v (keep_at hk) (tasks m) (tasks mS) j2 (without j (tasks m))
           W WS Hj Sf Hk Nk Hu Nuk KA (keep_fields mS k v hk (at_name gn kc hu) KpS U HkS Nk HuS) (Permutation_refl _));
    [| intros; reflexivity | | exact NA | exact NB].
  - apply (without_of_perm _ _ j2 u Hj2). rewrite (proj1 KA).
    eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, without_perm, Hj |]. simpl.
    rewrite (rehome_task_same k (up hk) u Nuk). apply Permutation_sym, Permutation_middle.
  - intros LA L0 FA FB. apply kept_at_name_alike; [exact FA | exact FB |].
    intros c0 x0 Ek _. subst kc. apply (told_not_kept m j u c0 k hk W L Tr Rt Sb Hj St (Stold c0 x0 eq_refl) Hk U Nk Ou).
Qed.

(* A trial opened beside a group kept, a trial or a round, the kept group
   not inside the trial's group: the tasks that stay each side are the
   same [R], the opener's moved into its trial. *)
Lemma open_kept_as m i t b kk i1 K K' c hc hu v a ts ts' R :
  let mO := attempted m i t b kk Trial in
  wf improve m -> wf improve K -> wf improve mO -> kind_of m [] = Root ->
  find_group m c = Some hc -> c <> [] -> find_group m (up hc) = Some hu ->
  kept_as m K c hc hu v a ts -> kept_as mO K' c hc hu v a ts' ->
  Permutation (without i1 (tasks K)) (woken (awaiting m) c (Ok v) a ++ map (rehome_task c (up hc)) R) ->
  Permutation ts' (opened_task t b :: map (rehome_task (group_of t) (advance (place_of t))) R) ->
  names_once (attempted K i1 t b kk Trial) -> names_once K' ->
  nth_error (tasks m) i = Some t -> nth_error (tasks K) i1 = Some t ->
  found m (group_of t) -> group_of t <> [] -> within m c (group_of t) = false ->
  inside_kept m K (group_of t) ->
  alike (attempted K i1 t b kk Trial) K'.
Proof.
  intros mO W WK WO Rt Hc Nc Hu KA KB P1 P2 NA NB Hi Hi1 Fg Ng Okg K0.
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _). pose proof WO as (TO & NmO & _).
  set (g := group_of t) in *. set (n := advance (place_of t)) in *.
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
  destruct KA as (Kt & Kw & Ki & Kx & Kv & L1 & FL1 & Kf). fold u0 in Kt, Kw, Ki, Kf.
  destruct KB as (Bt & Bw & Bi & Bx & Bv & L2 & FL2 & Bf). fold u0 in Bt, Bw, Bi, Bf.
  destruct (open_fields K i1 t b kk) as (At & Ag & Aw & Ai & _ & Av). fold g n in At, Ag, Aw, Ai, Av.
  destruct (open_fields m i t b kk) as (Ot & Og & Ow & Oi & _ & Ov). fold g n mO in Ot, Og, Ow, Oi, Ov.
  assert (Wk : woken (awaiting mO) c (Ok v) a = woken (awaiting m) c (Ok v) a).
  { rewrite Ow. unfold woken. cbn [List.find trial_waiter fst]. fold n.
    destruct (same_path n c) eqn:E; [apply same_path_true in E; contradiction |].
    rewrite find_rehome_waiters. destruct (List.find (fun e => same_path (fst (fst e)) c) (awaiting m)) as [[[a0 k0] t0] |] eqn:Ef; [| reflexivity].
    simpl. apply find_some in Ef as [He Ea]. simpl in Ea. apply same_path_true in Ea. subst a0.
    assert (Gt0 : group_of t0 = u0) by (rewrite (Wp c k0 t0 hc He Hc); reflexivity).
    unfold into. rewrite Gt0. destruct (same_path u0 g) eqn:Eu'; [apply same_path_true in Eu'; contradiction | reflexivity]. }
  assert (Rt_k : rehome_task c u0 t = t) by (apply rehome_task_same; exact (fun E => Nkg (eq_sym E))).
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite At, Bt, Wk.
    set (Wc := woken (awaiting m) c (Ok v) a) in *.
    eapply Permutation_trans; [apply perm_skip, Permutation_map, P1 |].
    eapply Permutation_trans; [| apply Permutation_app_head, Permutation_map, Permutation_sym, P2].
    cbn [map]. rewrite (rehome_task_same c u0 (opened_task t b)) by (cbn; exact Nnk).
    rewrite map_app, map_map.
    rewrite (map_id_in (rehome_task g n) Wc).
    2: { intros x Hx. apply rehome_task_same. rewrite (woken_group m c (Ok v) a x Wp Hx Fc), Eu. exact Ukg. }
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
  - rewrite (open_aside K i1 t b kk), Bx. fold n.
    replace (aside mO) with (Aside n (opened_saved m i t) :: aside m) by (unfold mO; symmetry; apply open_aside).
    cbn [filter trial_of]. destruct (same_path n c) eqn:E; [apply same_path_true in E; contradiction |]. cbn [negb]. rewrite Kx.
    exists (Aside n (opened_saved K i1 t) :: filter (fun e => negb (same_path (trial_of e) c)) (aside m)). split; [apply Permutation_refl |].
    constructor; [constructor; apply (saved_inside m K i i1 t K0 Hi Hi1) |].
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

(* A trial opened, and a group apart from its frame kept. *)
Lemma open_keep_alike m i t b kk i1 k v hk hu :
  let mK := keep m k v in let mO := attempted m i t b kk Trial in
  wf improve m -> wf improve mK -> wf improve mO -> layers_home m -> tries m -> tries mK -> kind_of m [] = Root ->
  (forall e, In e (items m) -> fst (fst e) = group_of (snd e)) ->
  no_round (kind hk) -> find_group m k = Some hk -> k <> [] -> find_group m (up hk) = Some hu ->
  names_once (attempted mK i1 t b kk Trial) -> names_once (keep mO k v) ->
  nth_error (tasks m) i = Some t -> nth_error (tasks mK) i1 = Some t ->
  found m (group_of t) -> group_of t <> [] -> within m (group_of t) k = false -> within m k (group_of t) = false ->
  within m k (home m (group_of t)) = false -> within m (home m (group_of t)) (frame_of m k) = false ->
  alike (attempted mK i1 t b kk Trial) (keep mO k v).
Proof.
  intros mK mO W WK WO L Tr TrK Rt Sh U Hk Nk Hu NA NB Hi Hi1 Fg Ng Ogk Okg OkH OHk.
  pose proof W as (T & _). pose proof WO as (TO & NmO & _).
  pose proof (wf_keepable m W) as Kp. pose proof (wf_keepable mO WO) as KpO.
  set (g := group_of t) in *. set (n := advance (place_of t)).
  destruct (open_outside m i t b kk T TO NmO Fg Ng) as (Sm & _ & _). fold mO g n in Sm.
  assert (Fk : found m k) by (unfold found; rewrite Hk; discriminate).
  assert (Eu : up_of m k = up hk) by (unfold up_of; rewrite Hk; reflexivity).
  assert (Nkg : k <> g) by (intro E; rewrite E, within_refl in Okg; discriminate).
  assert (Ouk : within m (up hk) g = false).
  { destruct (within m (up hk) g) eqn:E; [| reflexivity]. rewrite (within_step m k g T Fk Nk), Eu, E, orb_true_r in Okg. discriminate. }
  assert (HkO : find_group mO k = Some hk) by (rewrite (Sm k Fk Okg); exact Hk).
  assert (HuO : find_group mO (up hk) = Some hu) by (rewrite (Sm (up hk) ltac:(unfold found; rewrite Hu; discriminate) Ouk); exact Hu).
  pose proof (keep_fields m k v hk hu Kp U Hk Nk Hu) as KA. fold mK in KA.
  assert (Rt_k : rehome_task k (up hk) t = t) by (apply rehome_task_same; exact (fun E => Nkg (eq_sym E))).
  assert (W2' : wf improve (keep (Machine (tasks m) (groups m) (awaiting m) (items m) (aside m) (verdicts m) (said m) (steps m)) k v))
    by (rewrite machine_eta; exact WK).
  assert (Tr2' : tries (keep (Machine (tasks m) (groups m) (awaiting m) (items m) (aside m) (verdicts m) (said m) (steps m)) k v))
    by (rewrite machine_eta; exact TrK).
  assert (Uk : no_round (kind_of m k)) by (unfold kind_of; rewrite Hk; exact U).
  pose proof (kept_keep m (tasks m) (verdicts m) k v g W W2' Uk L Tr Rt Fg Ng Fk Nk Okg Ogk OkH OHk Sh
                (fun t0 Ht => tasks_in m t0 W Ht) (Permutation_refl _) (fun b0 E => E) Tr2') as K0.
  rewrite machine_eta in K0. fold mK in K0.
  apply (open_kept_as m i t b kk i1 mK (keep mO k v) k hk hu v (keep_at hk) (tasks m) (tasks mO) (without i (tasks m))
           W WK WO Rt Hk Nk Hu KA (keep_fields mO k v hk hu KpO U HkO Nk HuO)); try assumption; try (apply kept_for_inside; assumption).
  - apply (without_of_perm _ _ i1 t Hi1). rewrite (proj1 KA).
    eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, (without_perm _ i t Hi) |]. cbn [map]. rewrite Rt_k.
    apply Permutation_sym, Permutation_middle.
  - apply Permutation_refl'. exact (proj1 (open_fields m i t b kk)).
Qed.

(* A block leaves beside a group apart from it kept, a trial or a round:
   the tasks that stay are the same [R] each side. Where the kept group
   is right under Root, the block's layer and its own hold no fact in
   common ([Dj]). *)
Lemma leave_kept_as m j u b0 r0 K A k hk hu v a tsK tsA j2 R :
  let mL := do_edit m j (Leave (group_of u) b0 r0) in
  wf improve m -> wf improve mL -> wf improve K ->
  leave_ok m j u -> leave_ok K j2 u ->
  find_group m k = Some hk -> k <> [] -> find_group m (up hk) = Some hu ->
  within m k (group_of u) = false -> within m (group_of u) k = false ->
  kept_as m K k hk hu v a tsK -> (forall huL, find_group mL (up hk) = Some huL -> kept_as mL A k hk huL v a tsA) ->
  Permutation tsA (woken (awaiting m) (group_of u) (Ok 0) (leave_at m (group_of u)) ++ R) ->
  Permutation (without j2 (tasks K)) (woken (awaiting m) k (Ok v) a ++ map (rehome_task k (up hk)) R) ->
  (up hk = [] -> forall hg f, find_group m (group_of u) = Some hg -> find (layer hg) f <> None -> find (layer hk) f = None) ->
  names_once A -> names_once (do_edit K j2 (Leave (group_of u) b0 r0)) ->
  alike A (do_edit K j2 (Leave (group_of u) b0 r0)).
Proof.
  intros mL W WL WK L1 L2 Hk Nk Hu Okg Ogk KA KB PA PB Dj NA NB.
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A0 & _).
  pose proof WL as (TL & NmL & _). pose proof WK as (TK & NmK & _).
  pose proof L1 as (P & N & T' & C & Wp' & Wl' & Hj & Nu & Fu & Uu & Bu).
  destruct (leave_obs improve final whole cells_of shape_of rule declare m j u b0 r0 P N T' C Wp' Wl' Hj Nu Fu Uu Bu) as (LL & hr & Er & ELL & Et & Eg & Ew & Ei & Ex & Ev).
  fold mL in Et, Eg, Ew, Ei, Ex, Ev.
  pose proof L2 as (P2 & N2 & T2 & C2 & Wp2 & Wl2 & Hj2 & Nu2 & Fu2 & Uu2 & Bu2).
  destruct (leave_obs improve final whole cells_of shape_of rule declare K j2 u b0 r0 P2 N2 T2 C2 Wp2 Wl2 Hj2 Nu2 Fu2 Uu2 Bu2)
    as (LL' & hr' & Er' & ELL' & Et' & Eg' & Ew' & Ei' & Ex' & Ev').
  set (gu := group_of u) in *.
  pose proof Hk as Hk'. apply find_group_some in Hk' as [Hink Gk].
  assert (Fk : found m k) by (unfold found; congruence).
  assert (Eu : up_of m k = up hk) by (unfold up_of; rewrite Hk; reflexivity).
  assert (Nkg : k <> gu) by (intro E; rewrite E, within_refl in Ogk; discriminate).
  assert (Uk : up hk <> gu) by (intro E; rewrite (within_step m k gu T Fk Nk), Eu, E, within_refl, orb_true_r in Okg; discriminate).
  assert (Nr : ([] : list nat) <> k) by (intro E; apply Nk; symmetry; exact E).
  assert (Ngr : gu <> []) by exact Nu.
  destruct KA as (Kt & Kw & Ki & Kx & Kv & LK & FLK & Kf).
  assert (HkL : find_group mL k = Some hk).
  { rewrite Eg. destruct (same_path k gu) eqn:E; [apply same_path_true in E; contradiction |].
    destruct (same_path k []) eqn:E'; [apply same_path_true in E'; symmetry in E'; contradiction | exact Hk]. }
  set (huL := if same_path (up hk) [] then root_after m gu LL hr else hu).
  assert (HuL : find_group mL (up hk) = Some huL).
  { unfold huL. rewrite Eg. destruct (same_path (up hk) gu) eqn:E; [apply same_path_true in E; contradiction |].
    destruct (same_path (up hk) []) eqn:E'; [apply same_path_true in E'; rewrite E' in Hu; rewrite Er in Hu; injection Hu as <-; reflexivity | exact Hu]. }
  destruct (KB huL HuL) as (At & Aw & Ai & Ax & Av & LA & FLA & Af).
  assert (Wkk : woken (awaiting mL) k (Ok v) a = woken (awaiting m) k (Ok v) a).
  { rewrite Ew. unfold woken, unwaited. rewrite find_filter_keep_in; [reflexivity |].
    intros e _ Ee. apply same_path_true in Ee. rewrite Ee. destruct (same_path k gu) eqn:E; [apply same_path_true in E; contradiction | reflexivity]. }
  assert (Lgu : leave_at K gu = leave_at m gu).
  { unfold leave_at, kind_of, ends_of. rewrite Kf. destruct (same_path gu k) eqn:E; [apply same_path_true in E; congruence |].
    destruct (same_path gu (up hk)) eqn:E'; [apply same_path_true in E'; congruence |]. destruct (find_group m gu); reflexivity. }
  assert (Wgu : woken (awaiting K) gu (Ok 0) (leave_at K gu) = woken (awaiting m) gu (Ok 0) (leave_at m gu)).
  { rewrite Lgu. apply (woken_kept_as m K k hk hu v a tsK gu (Ok 0) (leave_at m gu) (conj Kt (conj Kw (conj Ki (conj Kx (conj Kv (ex_intro _ LK (conj FLK Kf))))))) Wp Fu); [congruence | rewrite Uu; exact Nr]. }
  assert (Hr' : find_group K [] = Some (if same_path (up hk) [] then Group (gid hu) (up hu) (kind hu) LK (made hk ++ made hu) (main hu) (ends hu) (frozen hu) else hr)).
  { rewrite Kf. destruct (same_path [] k) eqn:E; [apply same_path_true in E; contradiction |].
    destruct (same_path (up hk) []) eqn:E1; rewrite same_path_sym, E1; [reflexivity |]. rewrite Er. cbn. rewrite reup_same; [reflexivity |].
    apply find_group_some in Er as [Hin Gr]. pose proof T as (_ & Ru & _). unfold up_of in Ru. rewrite <- Gr, (find_group_in m hr Nm Hin) in Ru.
    rewrite Ru, Gr. exact Nr. }
  rewrite Hr' in Er'. injection Er' as Ehr'. subst hr'.
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite At, Wkk, Et', Wgu.
    eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, PA |].
    eapply Permutation_trans; [| apply Permutation_app_head, Permutation_sym, PB].
    rewrite map_app.
    rewrite (map_id_in (rehome_task k (up hk)) (woken (awaiting m) gu (Ok 0) (leave_at m gu))).
    2: { intros x Hx. apply rehome_task_same. rewrite (woken_group m gu (Ok 0) (leave_at m gu) x Wp Hx Fu), Uu. exact Nr. }
    apply Permutation_app_swap_app.
  - rewrite Aw, Ew, Ew', Kw. unfold unwaited.
    match goal with |- Permutation ?Lw ?Rw' =>
      assert (EL : Lw = map (rehome_waiter k (up hk)) (filter (fun e => negb (same_path (fst (fst e)) gu) && negb (same_path (fst (fst e)) k)) (awaiting m)));
      [| assert (ER : Rw' = map (rehome_waiter k (up hk)) (filter (fun e => negb (same_path (fst (fst e)) gu) && negb (same_path (fst (fst e)) k)) (awaiting m)));
         [| rewrite EL, ER; apply Permutation_refl]] end.
    + rewrite filter_map_swap, filter_filter_and. f_equal. apply filter_ext. intros [[a0 b1] t0]. reflexivity.
    + rewrite !filter_map_swap, filter_filter_and. f_equal. apply filter_ext. intros [[a0 b1] t0]. simpl. apply andb_comm.
  - rewrite Ai, Ei, Ei', Ki. apply Permutation_refl.
  - rewrite Ax, Ex, Ex', Kx. rewrite filter_comm2. apply up_to_refl, aside_alike_refl.
  - rewrite Av, Ev, Ev', Kv. apply Permutation_refl.
  - intro x. rewrite Af, Eg', Kf. unfold huL in *.
    destruct (same_path x gu) eqn:Egu.
    + apply same_path_true in Egu. subst x. destruct (same_path gu k) eqn:E; [apply same_path_true in E; congruence |].
      destruct (same_path gu (up hk)) eqn:E'; [apply same_path_true in E'; congruence |]. rewrite Eg, same_path_refl. exact Logic.I.
    + destruct (same_path x k) eqn:Ek.
      * apply same_path_true in Ek. subst x. destruct (same_path k []) eqn:E; [apply same_path_true in E; symmetry in E; contradiction |].
        exact Logic.I.
      * destruct (same_path x []) eqn:Er0.
        -- apply same_path_true in Er0. subst x. destruct (same_path [] (up hk)) eqn:E1.
           ++ apply same_path_true in E1. rewrite <- E1, same_path_refl. rewrite <- E1 in Hu. rewrite Er in Hu. injection Hu as <-.
              unfold root_after. cbn. unfold group_alike, layer_alike. cbn. repeat split; try reflexivity.
              ** intro f. rewrite FLA, ELL'. rewrite <- E1, same_path_refl. cbn. rewrite ELL, !root_joined_opt. unfold layer_of. rewrite Hr', Kf.
                 rewrite <- E1, same_path_refl. cbn. rewrite FLK.
                 destruct (same_path gu k) eqn:E; [apply same_path_true in E; congruence |].
                 destruct (same_path gu []) eqn:E'; [apply same_path_true in E'; contradiction |].
                 rewrite Er. destruct (find_group m gu) as [hg |] eqn:Eg0; [| contradiction]. cbn.
                 unfold merged, opt_join.
                 destruct (find (layer hg) f) as [a1 |] eqn:Ea1, (find (layer hk) f) as [a2 |] eqn:Ea2; try reflexivity.
                 exfalso. rewrite (Dj (eq_sym E1) hg f eq_refl ltac:(rewrite Ea1; discriminate)) in Ea2. discriminate.
              ** intro Hc. unfold made_of in Hc |- *. rewrite Kf in |- *.
                 destruct (same_path gu k) eqn:E; [apply same_path_true in E; congruence |].
                 destruct (same_path gu (up hk)) eqn:E'; [apply same_path_true in E'; congruence |].
                 destruct (find_group m gu) as [hg |]; cbn in *; rewrite !in_app_iff in *; tauto.
              ** intro Hc. unfold made_of in Hc |- *. rewrite Kf in Hc.
                 destruct (same_path gu k) eqn:E; [apply same_path_true in E; congruence |].
                 destruct (same_path gu (up hk)) eqn:E'; [apply same_path_true in E'; congruence |].
                 destruct (find_group m gu) as [hg |]; cbn in *; rewrite !in_app_iff in *; tauto.
           ++ rewrite same_path_sym, E1. rewrite Eg, same_path_refl.
              destruct (same_path [] gu) eqn:E2; [apply same_path_true in E2; symmetry in E2; contradiction |].
              cbn [option_map]. rewrite reup_same.
              ** apply root_after_alike.
                 --- unfold made_of. rewrite Kf. destruct (same_path gu k) eqn:E; [apply same_path_true in E; congruence |].
                     destruct (same_path gu (up hk)) eqn:E'; [apply same_path_true in E'; congruence |].
                     destruct (find_group m gu); reflexivity.
                 --- intro f. rewrite ELL, ELL', !root_joined_opt. unfold layer_of. rewrite Hr', Kf.
                     rewrite same_path_sym, E1. destruct (same_path gu k) eqn:E; [apply same_path_true in E; congruence |].
                     destruct (same_path gu (up hk)) eqn:E'; [apply same_path_true in E'; congruence |].
                     rewrite Er. destruct (find_group m gu); reflexivity.
              ** unfold root_after. cbn. apply find_group_some in Er as [Hin Gr]. pose proof T as (_ & Ru & _). unfold up_of in Ru.
                 rewrite <- Gr, (find_group_in m hr Nm Hin) in Ru. rewrite Ru, Gr. exact Nr.
        -- rewrite Eg, Egu, Er0. destruct (same_path x (up hk)) eqn:Eu'.
           ++ apply same_path_true in Eu'. subst x. destruct (same_path (up hk) []) eqn:E; [try discriminate; congruence |].
              unfold group_alike, layer_alike. cbn. repeat split; try reflexivity; try tauto. intro f. rewrite FLA, FLK. reflexivity.
           ++ apply opt_alike_refl.
Qed.

(* A block leaves, and a group apart from it kept. *)
Lemma leave_keep_alike m j u b0 r0 k v hk hu j2 :
  let mL := do_edit m j (Leave (group_of u) b0 r0) in let mK := keep m k v in
  wf improve m -> wf improve mL -> wf improve mK -> layers_home m -> tries m -> kind_of m [] = Root ->
  leave_ok m j u -> leave_ok mK j2 u ->
  no_round (kind hk) -> find_group m k = Some hk -> k <> [] -> find_group m (up hk) = Some hu ->
  within m k (group_of u) = false -> within m (group_of u) k = false ->
  within m (frame_of m k) (frame_of m (group_of u)) = false -> within m (frame_of m (group_of u)) (frame_of m k) = false ->
  names_once (keep mL k v) -> names_once (do_edit mK j2 (Leave (group_of u) b0 r0)) ->
  alike (keep mL k v) (do_edit mK j2 (Leave (group_of u) b0 r0)).
Proof.
  intros mL mK W WL WK Lh Tr Rt L1 L2 U Hk Nk Hu Okg Ogk Akg Agk NA NB.
  pose proof W as (T & _). pose proof (wf_keepable m W) as Kp. pose proof (wf_keepable mL WL) as KpL.
  pose proof L1 as (P & N & T' & C & Wp' & Wl' & Hj & Nu & Fu & Uu & Bu).
  destruct (leave_obs improve final whole cells_of shape_of rule declare m j u b0 r0 P N T' C Wp' Wl' Hj Nu Fu Uu Bu) as (LL & hr & Er & ELL & Et & Eg & _).
  fold mL in Et, Eg.
  set (gu := group_of u) in *.
  pose proof Hk as Hk'. apply find_group_some in Hk' as [Hink Gk].
  assert (Nkg : k <> gu) by (intro E; rewrite E, within_refl in Ogk; discriminate).
  assert (HkL : find_group mL k = Some hk).
  { rewrite Eg. destruct (same_path k gu) eqn:E; [apply same_path_true in E; contradiction |].
    destruct (same_path k []) eqn:E'; [apply same_path_true in E'; exact (False_ind _ (Nk E')) | exact Hk]. }
  pose proof (keep_fields m k v hk hu Kp U Hk Nk Hu) as KA. fold mK in KA.
  pose proof L2 as (_ & _ & _ & _ & _ & _ & Hj2 & _).
  apply (leave_kept_as m j u b0 r0 mK (keep mL k v) k hk hu v (keep_at hk) (tasks m) (tasks mL) j2 (without j (tasks m))
           W WL WK L1 L2 Hk Nk Hu Okg Ogk KA (fun huL HuL => keep_fields mL k v hk huL KpL U HkL Nk HuL));
    [rewrite Et; apply Permutation_refl | | | exact NA | exact NB].
  - apply (without_of_perm _ _ j2 u Hj2). rewrite (proj1 KA).
    eapply Permutation_trans; [apply Permutation_app_head, Permutation_map, without_perm, Hj |]. simpl.
    rewrite (rehome_task_same k (up hk) u) by (fold gu; exact (fun E => Nkg (eq_sym E))). apply Permutation_sym, Permutation_middle.
  - intros _ hg f Eg0 Hf. destruct (find (layer hg) f) as [a1 |] eqn:Ea1; [| exfalso; apply Hf; reflexivity].
    apply (layers_apart m gu hg k hk f a1 W Lh Tr Eg0 Nu Hk Nk Akg Agk Ea1).
Qed.

(* ------------------------------------------------------------ the two diamonds *)

Lemma alike_sym' a b : alike a b -> alike b a.
Proof. apply (proj1 (proj2 (alike_equiv whole cells_of shape_of rule declare))). Qed.

Lemma alike_trans' a b c : alike a b -> alike b c -> alike a c.
Proof. apply (proj2 (proj2 (alike_equiv whole cells_of shape_of rule declare))). Qed.

(* Two machines with the same parts, but the log, are alike. *)
Lemma alike_fields x y :
  names_once x -> tasks x = tasks y -> groups x = groups y -> awaiting x = awaiting y -> items x = items y ->
  aside x = aside y -> verdicts x = verdicts y -> alike x y.
Proof.
  intros N Et Eg Ew Ei Ex Ev. apply alike_by_find; [exact N | unfold names_once; rewrite <- Eg; exact N | | | | | |].
  - rewrite Et. apply Permutation_refl.
  - rewrite Ew. apply Permutation_refl.
  - rewrite Ei. apply Permutation_refl.
  - rewrite Ex. apply up_to_refl, aside_alike_refl.
  - rewrite Ev. apply Permutation_refl.
  - intro z. unfold find_group. rewrite Eg. apply opt_alike_refl.
Qed.

Lemma ended_unsaid x s c w r : asides_fresh x -> names_once (ended x c w r) -> alike (ended (with_said x s) c w r) (ended x c w r).
Proof.
  intros A N. destruct (said_ended x s c w r A) as (Et & Eg & Ew & Ei & Ex & Ev).
  apply alike_fields; try assumption. unfold names_once. rewrite Eg. exact N.
Qed.

Lemma simple_unsaid x s c w r j ts gn k ng nw ni :
  asides_fresh x -> names_once (do_edit (ended x c w r) j (Simple ts gn k ng nw ni)) ->
  alike (do_edit (ended (with_said x s) c w r) j (Simple ts gn k ng nw ni)) (do_edit (ended x c w r) j (Simple ts gn k ng nw ni)).
Proof.
  intros A N. destruct (said_ended x s c w r A) as (Et & Eg & Ew & Ei & Ex & Ev).
  apply alike_fields; cbn [do_edit tasks groups awaiting items aside verdicts]; try (rewrite ?Et, ?Eg, ?Ew, ?Ei, ?Ex, ?Ev; reflexivity).
  unfold names_once in N |- *. cbn [do_edit groups] in N |- *. rewrite Eg. exact N.
Qed.

Lemma steps_ended x c w r : steps (ended x c w r) = steps x.
Proof.
  unfold ended, cleared, resume. cbv zeta.
  destruct (kind_of x c), w; destruct (List.find (fun e => same_path (trial_of e) c) (aside x)) as [[y [ts gs ws its xs]] |];
    simpl; repeat match goal with |- context [match ?t with _ => _ end] => destruct t as [[[? ?] ?] |] end; reflexivity.
Qed.

Lemma ended_said_eq m s c w r :
  asides_fresh m -> ended (with_said m s) c w r = with_said (ended m c w r) (said (ended (with_said m s) c w r)).
Proof.
  intro A. destruct (said_ended m s c w r A) as (Et & Eg & Ew & Ei & Ex & Ev).
  rewrite (machine_eq (ended (with_said m s) c w r) (tasks (ended m c w r)) (groups (ended m c w r)) (awaiting (ended m c w r))
                      (items (ended m c w r)) (aside (ended m c w r)) (verdicts (ended m c w r)) (said (ended (with_said m s) c w r))
                      (steps (ended m c w r))) at 1; try assumption; try reflexivity.
  rewrite !steps_ended. reflexivity.
Qed.

Lemma wf_unsaid y s : wf improve (with_said y s) -> wf improve y.
Proof. intro W. rewrite <- (with_said_back y s). apply said_wf. exact W. Qed.

Lemma alike_names a b : alike a b -> names_once a -> names_once b.
Proof.
  intros (_ & (l1 & P & F) & _) N. unfold names_once in *.
  assert (E : map gid l1 = map gid (groups b)) by (clear -F; induction F as [| x y l l' Hxy _ IH]; simpl; [reflexivity | destruct Hxy as [Hg _]; rewrite Hg, IH; reflexivity]).
  rewrite <- E. apply (Permutation_NoDup (Permutation_map gid P) N).
Qed.

Lemma block_alone_said y s j g : block_alone (with_said y s) j g = block_alone y j g.
Proof.
  unfold block_alone. f_equal. f_equal; [f_equal |].
  - apply existsb_ext_in. intros x _. rewrite said_within. reflexivity.
  - apply existsb_ext_in. intros x _. unfold strictly. rewrite said_within. reflexivity.
  - apply existsb_ext_in. intros x _. rewrite said_within. reflexivity.
Qed.

Lemma leave_ok_said y s j u : leave_ok y j u -> leave_ok (with_said y s) j u.
Proof.
  intros (P & N & T & C & Wp & Wl & Hj & Nu & Fu & Uu & B).
  split; [apply said_sees; exact P |]. split; [exact N |]. split; [apply said_tree; exact T |].
  split; [apply said_consistent; exact C |]. split; [exact Wp |]. split; [exact Wl |]. split; [exact Hj |].
  split; [exact Nu |]. split; [exact Fu |]. split; [exact Uu |]. rewrite block_alone_said. exact B.
Qed.

Lemma leave_ok_unsaid y s j u : leave_ok (with_said y s) j u -> leave_ok y j u.
Proof. intro H. rewrite <- (with_said_back y s). apply leave_ok_said. exact H. Qed.

Lemma ended_alike' x x' c w r : wf improve x -> names_once x' -> alike x x' -> alike (ended x c w r) (ended x' c w r).
Proof.
  intros W N' H. pose proof W as (_ & N & _ & _ & _ & _ & Wo & _ & _ & _ & Xo & _ & Fr & _).
  apply ended_alike; [split; [exact H | split; assumption] | tauto | apply nodup_filter_one; exact Wo | apply nodup_filter_one; exact Xo | exact Fr].
Qed.

Lemma keep_alike' x x' k v : wf improve x -> names_once x' -> alike x x' -> alike (keep x k v) (keep x' k v).
Proof.
  intros W N' H. pose proof W as (_ & N & _ & _ & _ & _ & Wo & _ & _ & _ & Xo & _ & Fr & _).
  apply (keep_alike improve final whole cells_of shape_of rule declare); [split; [exact H | split; assumption] | split; [exact Wo | split; [exact Xo | exact Fr]]].
Qed.

(* The log a group's refusal writes is read by no later step. *)
Lemma unsaid_alike x s : names_once x -> alike (with_said x s) x.
Proof. intro N. apply alike_fields; try reflexivity. exact N. Qed.

Lemma leave_alike' x x' j j' u b r :
  wf improve x -> names_once x' -> alike x x' -> nth_error (tasks x) j = Some u -> nth_error (tasks x') j' = Some u ->
  alike (do_edit x j (Leave (group_of u) b r)) (do_edit x' j' (Leave (group_of u) b r)).
Proof.
  intros W N' H Hj Hj'. pose proof W as (_ & N & _ & _ & _ & _ & Wo & _ & _ & _ & Xo & _ & Fr & _).
  simpl. apply (keep_alike improve final whole cells_of shape_of rule declare); [| split; [exact Wo | split; [exact Xo | exact Fr]]].
  split; [| split; [exact N | exact N']].
  apply alike_verdicts; [apply (replace_alike x x' j j' u []); assumption |].
  apply perm_up_to. simpl. apply perm_skip. apply up_to_eq. apply H.
Qed.



Lemma filter_map_gid (p : list nat -> bool) (f : group -> group) l :
  (forall x, gid (f x) = gid x) -> filter (fun h => p (gid h)) (map f l) = map f (filter (fun h => p (gid h)) l).
Proof. intro H. induction l as [| x l IH]; simpl; [reflexivity |]. rewrite H. destruct (p (gid x)); simpl; rewrite IH; reflexivity. Qed.

(* A round started again beside a simple step outside it. *)
Lemma again_simple_alike m g q key y st j u ts gn k ng nw ni j2 :
  let mS := do_edit m j (Simple ts gn k ng nw ni) in let mA := again m g q key y st in
  wf improve m -> wf improve mS -> wf improve mA -> g <> [] -> found m g ->
  nth_error (tasks m) j = Some u -> simple_from m u ts gn k ng nw ni -> within m (group_of u) g = false ->
  names_once (again mS g q key y st) -> names_once (do_edit mA j2 (Simple ts gn k ng nw ni)) -> nth_error (tasks mA) j2 = Some u ->
  alike (again mS g q key y st) (do_edit mA j2 (Simple ts gn k ng nw ni)).
Proof.
  intros mS mA W WS WA Ng Fg Hj Sf Ou NA NB Hj2.
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & _). pose proof WS as (TS & _).
  pose proof (simple_fresh improve m u ts gn k ng nw ni Sf) as Fr.
  pose proof Sf as (Sts & Sng & Snw & Sk & _ & _ & _ & Sni).
  assert (Hu : In u (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Fu : found m (group_of u)) by (apply (tasks_in m u W Hu)).
  assert (Tr : forall x, found m x -> notin mS g x = notin m g x) by (intros x Fx; unfold notin, mS; rewrite within_simple by assumption; reflexivity).
  assert (Pu : notin m g (group_of u) = true) by (unfold notin; rewrite Ou; reflexivity).
  assert (Pn : forall h, ng = [h] -> notin mS g (gid h) = true).
  { intros h E. subst ng. destruct Sng as [E' | (h' & E' & Uh & Fh)]; [discriminate |]. injection E' as <-.
    unfold notin, mS. rewrite within_new; try assumption; [| rewrite Uh; exact Fu].
    rewrite Uh, Ou. destruct (same_path g (gid h)) eqn:E; [| reflexivity]. apply same_path_true in E. subst g. exfalso. apply Fg. exact Fh. }
  assert (Pts : forall w, In w ts -> notin mS g (group_of w) = true).
  { intros w Hw. destruct (Sts w Hw) as [E | (h & E & Ew)]; [rewrite E, Tr by exact Fu; exact Pu | rewrite Ew; apply Pn; exact E]. }
  destruct (again_fields m g q key y st) as (Gt & Gg & Gw & Gi & Gx & Gv). fold mA in Gt, Gg, Gw, Gi, Gx, Gv.
  destruct (again_fields mS g q key y st) as (At & Ag & Aw & Ai & Ax & Av).
  assert (Uo : up_of mS g = up_of m g).
  { unfold up_of, mS. rewrite find_group_simple_old by assumption. destruct (find_group m g) as [hg |]; [apply at_name_up | reflexivity]. }
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite At. change (tasks mS) with (ts ++ without j (tasks m)). change (tasks (do_edit mA j2 (Simple ts gn k ng nw ni))) with (ts ++ without j2 (tasks mA)).
    rewrite Gt in Hj2 |- *. rewrite filter_app, (filter_none_true _ ts Pts).
    rewrite (filter_ext_in (fun t => notin mS g (group_of t)) (fun t => notin m g (group_of t)) (without j (tasks m)))
      by (intros t Ht; apply Tr; apply (tasks_in m t W); eapply in_without_in; exact Ht).
    assert (Pw : Permutation (without j2 (begun_task g key y st :: filter (fun t => notin m g (group_of t)) (tasks m)))
                             (begun_task g key y st :: filter (fun t => notin m g (group_of t)) (without j (tasks m)))).
    { apply (without_of_perm _ _ j2 u Hj2). eapply Permutation_trans; [| apply perm_swap]. apply perm_skip.
      pose proof (without_perm _ _ _ Hj) as P. apply (Permutation_filter (fun t => notin m g (group_of t))) in P. simpl in P. rewrite Pu in P. exact P. }
    eapply Permutation_trans; [| apply Permutation_app_head; apply Permutation_sym; exact Pw]. apply Permutation_middle.
  - rewrite Aw. change (awaiting mS) with (nw ++ awaiting m). change (awaiting (do_edit mA j2 (Simple ts gn k ng nw ni))) with (nw ++ awaiting mA).
    rewrite Gw, filter_app. rewrite (filter_none_true _ nw) by (intros e He; destruct (Snw e He) as [E _]; rewrite E, Tr by exact Fu; rewrite Pu; apply orb_true_r).
    apply Permutation_app_head. apply Permutation_refl'. apply filter_ext_in. intros e He. f_equal.
    pose proof (Wl e He) as Fa. destruct e as [[a0 k0] t0]. cbn [fst snd] in *.
    destruct (find_group m a0) as [ha |] eqn:Ea; [| contradiction]. pose proof (Wp a0 k0 t0 ha He Ea) as Up0.
    apply Tr. rewrite Up0. pose proof (found_up m a0 T ltac:(unfold found; rewrite Ea; discriminate)) as F0. unfold up_of in F0. rewrite Ea in F0. exact F0.
  - rewrite Ai. change (items mS) with (ni ++ items m). change (items (do_edit mA j2 (Simple ts gn k ng nw ni))) with (ni ++ items mA).
    rewrite Gi, filter_app. rewrite (filter_none_true _ ni) by (intros e He; destruct (Sni e He) as [E _]; rewrite E, Tr by exact Fu; exact Pu).
    apply Permutation_app_head. apply Permutation_refl'. apply filter_ext_in. intros e He. apply Tr. apply (proj1 (proj2 G e He)).
  - rewrite Ax. change (aside mS) with (aside m). change (aside (do_edit mA j2 (Simple ts gn k ng nw ni))) with (aside mA). rewrite Gx.
    rewrite (filter_ext_in (fun e => notin mS g (trial_of e)) (fun e => notin m g (trial_of e)))
      by (intros e He; apply Tr; destruct (proj1 Al e He) as (h & Eh & _); unfold found; rewrite Eh; discriminate).
    apply up_to_refl, aside_alike_refl.
  - rewrite Av. change (verdicts (do_edit mA j2 (Simple ts gn k ng nw ni))) with (verdicts mA). rewrite Gv. apply Permutation_refl.
  - intro x. unfold find_group.
    assert (Pg : Permutation (groups (again mS g q key y st)) (groups (do_edit mA j2 (Simple ts gn k ng nw ni)))).
    { rewrite Ag, Uo. change (groups mS) with (ng ++ edit_groups gn k (groups m)).
      change (groups (do_edit mA j2 (Simple ts gn k ng nw ni))) with (ng ++ edit_groups gn k (groups mA)). rewrite Gg.
      unfold edit_groups. cbn [map gid]. rewrite filter_app.
      rewrite (filter_none_true _ ng) by (intros h Hh; destruct Sng as [-> | (h' & -> & _)]; [contradiction | destruct Hh as [<- | []]; apply Pn; reflexivity]).
      assert (Hgn : same_path g gn = false \/ k = gNone).
      { destruct Sk as [Ek | Egn]; [right; exact Ek | left; subst gn]. destruct (same_path g (group_of u)) eqn:E; [| reflexivity].
        apply same_path_true in E. rewrite <- E, within_refl in Ou. discriminate. }
      assert (Hd : (if same_path g gn then gapply k (Group g (up_of m g) (Round q key y (begun_task g key y st)) [] [] None [] []) else
                     Group g (up_of m g) (Round q key y (begun_task g key y st)) [] [] None [] []) = Group g (up_of m g) (Round q key y (begun_task g key y st)) [] [] None [] []).
      { destruct Hgn as [-> | ->]; [reflexivity | destruct (same_path g gn); reflexivity]. }
      rewrite Hd.
      rewrite (filter_map_gid (fun x0 => notin mS g x0) (fun x0 => if same_path (gid x0) gn then gapply k x0 else x0))
        by (intro x0; destruct (same_path (gid x0) gn); [apply gapply_gid | reflexivity]).
      rewrite (filter_ext_in (fun h => notin mS g (gid h)) (fun h => notin m g (gid h)) (groups m))
        by (intros h Hh; apply Tr; apply (group_found m h Nm Hh)).
      apply Permutation_middle. }
    rewrite (find_perm_names _ _ x NA Pg). apply opt_alike_refl.
Qed.

(* A task's step beside a freeze of a group it is outside. *)
Lemma map_without_perm {A} (f : A -> A) l j j2 u :
  nth_error l j = Some u -> f u = u -> nth_error (map f l) j2 = Some u ->
  Permutation (without j2 (map f l)) (map f (without j l)).
Proof.
  intros Hj Fu Hj2. apply (without_of_perm _ _ j2 u Hj2).
  rewrite <- Fu at 1. change (f u :: map f (without j l)) with (map f (u :: without j l)).
  apply Permutation_map, without_perm, Hj.
Qed.

Lemma simple_freeze_alike m g c j u ts gn k ng nw ni j2 :
  let m1 := do_edit m j (Simple ts gn k ng nw ni) in
  wf improve m -> wf improve m1 -> kind_of m [] = Root -> found m g -> g <> [] -> kept_for m m1 g ->
  relevant m (home m g) c = true ->
  nth_error (tasks m) j = Some u -> within m (group_of u) g = false -> simple_from m u ts gn k ng nw ni ->
  nth_error (tasks (freeze improve whole m g c)) j2 = Some u ->
  names_once (freeze improve whole m1 g c) -> names_once (do_edit (freeze improve whole m g c) j2 (Simple ts gn k ng nw ni)) ->
  alike (freeze improve whole m1 g c) (do_edit (freeze improve whole m g c) j2 (Simple ts gn k ng nw ni)).
Proof.
  intros m1 W W1 Rt Fg Ng K Rel Hj Ou Sf Hj2 N3 N4.
  pose proof W as (T & Nm & _). pose proof W1 as (T1 & Nm1 & _).
  destruct Sf as (Ts & Ngs & _ & Kg & _).
  assert (Fr : fresh m ng) by (destruct Ngs as [-> | (h' & -> & _ & Fh')]; intros x Hx; [destruct Hx | destruct Hx as [<- | []]; exact Fh']).
  assert (Hu : In u (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Fu : found m (group_of u)) by (apply (tasks_in m u W Hu)).
  assert (F1 : forall x, found m x -> found m1 x).
  { intros x Fx. unfold found. unfold m1. rewrite (find_group_simple_old improve m j ts gn k ng nw ni x Fr Fx).
    destruct (find_group m x) eqn:E; [discriminate | exfalso; exact (Fx E)]. }
  assert (Back : forall x, found m1 x -> within m1 x g = true -> within m x g = true)
    by (intros x Fx Wx; exact (proj2 (proj1 (proj2 K) x Fx Wx))).
  assert (Wm : forall x, found m x -> within m1 x g = within m x g).
  { intros x Fx. destruct (within m x g) eqn:E.
    - rewrite (frame_within m m1 g W W1 Rt Fg K x g Fx E). exact E.
    - destruct (within m1 x g) eqn:E1; [| reflexivity]. rewrite (Back x (F1 x Fx) E1) in E. discriminate. }
  assert (Wts : forall t, In t ts -> within m1 (group_of t) g = false).
  { intros t Ht. destruct (Ts t Ht) as [E | (h' & -> & E)]; rewrite E; [rewrite (Wm _ Fu); exact Ou |].
    destruct Ngs as [D | (h'' & D & Uh & Fh)]; [discriminate |]. injection D as <-.
    assert (Fh1 : find_group m1 (gid h') = Some h').
    { unfold m1. rewrite find_group_simple. simpl. rewrite same_path_refl. reflexivity. }
    assert (Nh : gid h' <> []) by (intro E0; rewrite E0 in Fh; destruct T as (Tr & _); congruence).
    destruct (within m1 (gid h') g) eqn:E1; [| reflexivity]. exfalso.
    apply within_iff in E1. rewrite (chain_cons m1 (gid h') T1 ltac:(unfold found; congruence) Nh) in E1.
    unfold up_of in E1. rewrite Fh1, Uh in E1. destruct E1 as [E1 | E1].
    - rewrite E1 in Fh. exact (Fg Fh).
    - assert (Wu : within m1 (group_of u) g = true) by (apply within_iff; exact E1).
      rewrite (Wm _ Fu), Ou in Wu. discriminate. }
  assert (Hg1 : find_group m1 g = find_group m g) by (apply (proj1 K g Fg), within_refl).
  assert (Hd1 : held_whole m1 g c = held_whole m g c) by (apply held_whole_eq, (frame_held m m1 g W W1 Rt Fg K g c Fg (within_refl m g) Rel)).
  assert (Ng' : g <> group_of u) by (intro E; rewrite <- E, within_refl in Ou; discriminate).
  unfold freeze in N3, N4, Hj2 |- *. rewrite Hg1, Hd1 in N3 |- *.
  destruct (find_group m g) as [h |] eqn:Eh; [destruct (held_whole m g c) as [v |] eqn:Ev |].
  2, 3: apply alike_by_find; [exact N3 | exact N4 | simpl; apply Permutation_app_head, Permutation_sym; apply (without_of_perm _ _ j2 u Hj2), without_perm, Hj
                             | apply Permutation_refl | apply Permutation_refl | apply up_to_refl, aside_alike_refl | apply Permutation_refl
                             | intro x; apply opt_alike_refl].
  pose proof Eh as Eh'. apply find_group_some in Eh' as [Hin Gh].
  set (hF := Group (gid h) (up h) (kind h) (layer h) (made h) (main h) (ends h) ((c, v) :: frozen h)).
  assert (Hin1 : In h (groups m1)) by (destruct (find_group_some m1 g h Hg1) as [? _]; assumption).
  fold hF in Hj2, N3, N4 |- *. simpl in Hj2.
  apply alike_by_find; [exact N3 | exact N4 | | apply Permutation_refl | apply Permutation_refl | apply up_to_refl, aside_alike_refl
                        | apply Permutation_refl | ].
  - simpl. rewrite map_app.
    rewrite (map_ext_in (answered m1 g c v) (fun t => t) ts) by (intros t Ht; apply answered_off, Wts, Ht).
    rewrite map_id. apply Permutation_app_head.
    rewrite (map_ext_in (answered m1 g c v) (answered m g c v) (without j (tasks m))).
    + apply Permutation_sym, (map_without_perm _ (tasks m) j j2 u Hj); [apply answered_off; exact Ou | exact Hj2].
    + intros t Ht. unfold answered. destruct (prog_of t) as [| [] | | | |]; try reflexivity.
      rewrite (Wm _ (tasks_in m t W (in_without_in _ _ _ Ht))). reflexivity.
  - intro x. rewrite find_group_with_tasks, (find_group_set m1 h hF x eq_refl Hin1).
    rewrite find_group_simple, find_group_with_tasks, (find_group_set m h hF x eq_refl Hin).
    destruct (same_path (gid h) x) eqn:Ex.
    + apply same_path_true in Ex. subst x.
      destruct (List.find (fun h0 => same_path (gid h0) (gid h)) ng) as [h' |] eqn:En.
      * exfalso. apply find_some in En as [Hn En]. apply same_path_true in En.
        pose proof (Fr h' Hn) as F0. rewrite En, Gh, Eh in F0. discriminate.
      * cbn [option_map]. unfold at_name. destruct (same_path (gid hF) gn) eqn:Eg; [| apply opt_alike_refl].
        destruct Kg as [-> | Eg']; [apply opt_alike_refl |]. apply same_path_true in Eg. exfalso. apply Ng'. rewrite <- Gh. simpl in Eg. congruence.
    + unfold m1. rewrite find_group_simple. apply opt_alike_refl.
Qed.

Lemma simple_plan_alike m g h p j u ts gn k ng nw ni p1 j2 :
  let m1 := do_edit m j (Simple ts gn k ng nw ni) in
  let m2 := do_plan m g p in
  reached m -> reached m1 -> reached m2 -> reached (do_plan m1 g p1) -> reached (do_edit m2 j2 (Simple ts gn k ng nw ni)) ->
  find_group m g = Some h -> g <> [] -> plan_of m g h = Some p ->
  nth_error (tasks m) j = Some u -> step_task m j u <> None -> within m (group_of u) g = false -> simple_from m u ts gn k ng nw ni ->
  plan_like m m1 p p1 -> nth_error (tasks m2) j2 = Some u ->
  alike (do_plan m1 g p1) (do_edit m2 j2 (Simple ts gn k ng nw ni)).
Proof.
  intros m1 m2 R R1 R2 R3 R4 Hg Ng Pl Hj St Ou Sf Lk Hj2.
  destruct (gctx m R) as (W & P & X & L & Tr & I & Rt & Sh). destruct (gctx_rounds m R) as (Sb & _ & _).
  destruct (gctx m1 R1) as (W1 & P1 & _ & _ & Tr1 & _). destruct (gctx m2 R2) as (W2 & P2 & _).
  destruct (gctx _ R3) as (W3 & _). destruct (gctx _ R4) as (W4 & _).
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _).
  assert (Fg : found m g) by (unfold found; congruence).
  pose proof (plan_facts m g h p T Fg Pl) as Pf.
  subst m2. destruct p as [i t b kk | j0 t | sa c w r | v | q key y st | cf];
    destruct p1 as [i1 t1 b1 kk1 | j1 t1 | sa1 c1 w1 r1 | v1 | q1 key1 y1 st1 | cf1];
    simpl in Lk; try contradiction.
  - destruct Lk as (-> & -> & -> & _ & Hi1). destruct Pf as (Hi & _ & Gt & _). simpl.
    assert (Ft : found m (group_of t)) by (apply (tasks_in m t W); eapply nth_error_In; eassumption).
    assert (Wt : within m (group_of t) g = true) by (rewrite <- Gt; apply attempt_of_within).
    assert (Nt : group_of t <> []) by (apply X; eapply nth_error_In; eassumption).
    assert (Out : within m (group_of u) (group_of t) = false).
    { destruct (within m (group_of u) (group_of t)) eqn:E; [| reflexivity].
      rewrite (within_trans m _ _ g T (tasks_in m u W ltac:(eapply nth_error_In; eassumption)) E Wt) in Ou. discriminate. }
    assert (K : kept_for m m1 (group_of t)) by (apply (kept_simple m j u ts gn k ng nw ni (group_of t) W W1 Sb Tr Tr1 Rt Hj St Sf Ft Out)).
    apply (open_simple_alike m i t b kk j u ts gn k ng nw ni i1 j2 W W1 W2 Rt ltac:(apply W3) ltac:(apply W4)
                             Hi Hj Hi1 Hj2 Sf Ft Nt Out K).
  - destruct Lk as (-> & e & Ej0 & Ej1 & Et). destruct Pf as (e' & Ej0' & Et' & Eg').
    rewrite Ej0 in Ej0'. injection Ej0' as <-. simpl. rewrite <- Et.
    apply (choose_simple_alike m j0 e j1 j u ts gn k ng nw ni j2 ltac:(apply W1) Ej0 Ej1 Hj); unfold chose; rewrite Et; exact Hj2.
  - destruct Lk as (-> & -> & ->). destruct Pf as [Cg Fc]. simpl.
    assert (Ouc : within m (group_of u) c = false).
    { destruct (within m (group_of u) c) eqn:E; [| reflexivity].
      rewrite (within_trans m _ c g T (tasks_in m u W ltac:(eapply nth_error_In; eassumption)) E Cg) in Ou. discriminate. }
    destruct (said_ended m sa c w r A) as (Et & Eg & _).
    destruct (said_ended m1 sa1 c w r ltac:(apply W1)) as (Et1 & Eg1 & _).
    assert (Ne : names_once (ended m c w r)) by (unfold names_once; rewrite <- Eg; apply W2).
    assert (Ne1 : names_once (ended m1 c w r)) by (unfold names_once; rewrite <- Eg1; apply W3).
    assert (Hj2' : nth_error (tasks (ended m c w r)) j2 = Some u) by (rewrite <- Et; exact Hj2).
    eapply alike_trans'; [apply ended_unsaid; [apply W1 | exact Ne1] |].
    eapply alike_trans'; [apply (drop_simple_alike improve m j u ts gn k ng nw ni c w r j2); try assumption |].
    + apply W1.
    + apply alike_sym'. apply simple_unsaid; [exact A |]. destruct (said_ended m sa c w r A) as (_ & Eg' & _).
      pose proof W4 as (_ & N4 & _). unfold names_once in N4 |- *. cbn [do_edit groups] in N4 |- *. rewrite <- Eg'. exact N4.
  - subst v1. simpl.
    pose proof Hg as Hg'. apply find_group_some in Hg' as [Hin Gh].
    assert (Fu : found m (up h)) by (destruct T as (_ & _ & Tu & _); apply (Tu h Hin); rewrite Gh; exact Ng).
    destruct (find_group m (up h)) as [hu |] eqn:Hu; [| contradiction].
    apply (simple_keep_alike m j u ts gn k ng nw ni g v h hu j2 W W1 W2 L Tr Rt Sb Hj St Sf Pf Hg Ng Hu Ou);
      [apply W3 | apply W4 | exact Hj2].
  - destruct Lk as (-> & -> & -> & ->). simpl.
    apply (again_simple_alike m g q key y st j u ts gn k ng nw ni j2 W W1 W2 Ng Fg Hj Sf Ou); [apply W3 | apply W4 | exact Hj2].
  - subst cf1. destruct Pf as (Kn & Mh & _). simpl.
    assert (Kg : no_round (kind_of m g)) by (unfold kind_of; rewrite Hg; exact Kn).
    assert (Rel : relevant m (home m g) cf = true).
    { unfold relevant. rewrite (home_frame m g Kg T (through_root m Rt) Fg), (made_here_frame m g cf T (through_root m Rt) Fg Mh).
      reflexivity. }
    assert (K : kept_for m m1 g) by (apply (kept_simple m j u ts gn k ng nw ni g W W1 Sb Tr Tr1 Rt Hj St Sf Fg Ou)).
    apply (simple_freeze_alike m g cf j u ts gn k ng nw ni j2 W W1 Rt Fg Ng K Rel Hj Ou Sf Hj2); [apply W3 | apply W4].
Qed.

Lemma find_filter_true {A} (p q : A -> bool) l : (forall x, In x l -> p x = true -> q x = true) -> List.find p (filter q l) = List.find p l.
Proof.
  induction l as [| x l IH]; intro H; simpl; [reflexivity |].
  destruct (q x) eqn:Q; simpl.
  - destruct (p x); [reflexivity | apply IH; intros; apply H; [right |]; assumption].
  - destruct (p x) eqn:P; [rewrite (H x (or_introl eq_refl) P) in Q; discriminate | apply IH; intros; apply H; [right |]; assumption].
Qed.

(* A round started again beside a drop of a group apart from it. *)
Lemma again_ended_alike m g q key y st c w r :
  let mA := again m g q key y st in let mE := ended m c w r in
  wf improve m -> wf improve mA -> wf improve mE -> gives_back_inside m -> g <> [] -> found m g -> found m c -> c <> [] ->
  within m g c = false -> within m c g = false ->
  names_once (again mE g q key y st) -> names_once (ended mA c w r) ->
  alike (again mE g q key y st) (ended mA c w r).
Proof.
  intros mA mE W WA WE I Ng Fg Fc Nc Ogc Ocg NL NR.
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _).
  pose proof WA as (TA & NmA & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AA & _).
  pose proof WE as (TE & NmE & _ & _ & _ & WpE & _ & WlE & _ & GE & _ & AlE & _ & _).
  destruct (again_fields m g q key y st) as (At & Ag & Aw & Ai & Ax & Av). fold mA in At, Ag, Aw, Ai, Ax, Av.
  destruct (again_fields mE g q key y st) as (Lt & Lg & Lw & Li & Lx & Lv).
  destruct (drop_fields m c w r A) as (Et & Eg & Ew & Ei & Ex & Ev). fold mE in Et, Eg, Ew, Ei, Ex, Ev.
  destruct (drop_fields mA c w r AA) as (Rt & Rg & Rw & Ri & Rx & Rv).
  assert (Ne : forall x, found m x -> within m x c = false -> within mE x g = within m x g)
    by (intros x Fx Ox; unfold within; subst mE; rewrite chain_drop by assumption; reflexivity).
  assert (Na : forall x, found m x -> within m x g = false -> within mA x c = within m x c)
    by (intros x Fx Ox; apply (again_within m g q key y st x c T TA Fg Ng Fx (or_intror Ox))).
  assert (Ka : forall x, found m x -> notin m c x && notin mE g x = notin m c x && notin m g x).
  { intros x Fx. unfold notin. destruct (within m x c) eqn:E; [reflexivity |]. simpl. rewrite Ne by assumption. reflexivity. }
  assert (Kb : forall x, found m x -> notin m g x && notin mA c x = notin m c x && notin m g x).
  { intros x Fx. unfold notin. destruct (within m x g) eqn:E; [rewrite andb_false_r; reflexivity |]. simpl.
    rewrite Na by assumption. rewrite andb_true_r. reflexivity. }
  assert (Gin : notin mA c g = true).
  { unfold notin. pose proof (again_within m g q key y st g c T TA Fg Ng Fg (or_introl eq_refl)) as E. fold mA in E. rewrite E, Ogc. reflexivity. }
  assert (Uo : up_of mE g = up_of m g) by (unfold up_of; subst mE; rewrite find_group_drop by assumption; reflexivity).
  assert (Bk : back_of mA c = back_of m c).
  { unfold back_of. rewrite Ax. rewrite find_filter_true; [reflexivity |]. intros e He Ee. apply same_path_true in Ee.
    unfold notin. rewrite Ee, Ocg. reflexivity. }
  pose proof (back_inside m c w r A I) as (Bg & Bt & Bw & Bi & Bx). cbv zeta in Bg, Bt, Bw, Bi, Bx. fold mE in Bg, Bt, Bw, Bi, Bx.
  assert (Out : forall x, back_of m c <> Saved [] [] [] [] [] -> found mE x -> within mE x (up_of m c) = true -> notin mE g x = true).
  { intros x B Fx Wx. pose proof (back_apart improve m c w r g x W WE Fc Nc Fg Ocg Ogc B Fx Wx) as E. fold mE in E.
    unfold notin. rewrite E. reflexivity. }
  assert (Wk : woken (awaiting mA) c r None = woken (awaiting m) c r None).
  { unfold woken. rewrite Aw, find_filter_true; [reflexivity |]. intros e He Es. apply orb_true_iff. right.
    unfold notin. rewrite (waiter_up m e c Wp He (proj1 (same_path_true _ _) Es) Fc), (up_outside m c g T Fc Nc Ocg). reflexivity. }
  assert (KW : forall x, In x (woken (awaiting m) c r None) -> notin mE g (group_of x) = true).
  { intros x Hx. unfold notin. rewrite (woken_group m c _ _ x Wp Hx Fc).
    rewrite Ne by (try apply found_up; try apply up_not_within; assumption). rewrite (up_outside m c g T Fc Nc Ocg). reflexivity. }
  apply alike_by_find; [exact NL | exact NR | | | | | |].
  - rewrite Lt, Et, Rt, Bk, Wk, At. cbn [filter group_of begun_task]. rewrite Gin. rewrite !filter_app.
    rewrite (filter_none_true _ (woken _ _ _ _)) by exact KW.
    rewrite (filter_none_true _ (back_tasks (back_of m c))).
    2: { intros x Hx. apply Out; [intro E; rewrite E in Hx; contradiction | | apply Bt, Hx].
         apply (tasks_found mE x GE). rewrite Et. apply in_or_app. right. apply in_or_app. left. exact Hx. }
    rewrite !filter_filter_and.
    match goal with |- Permutation _ (_ ++ _ ++ _ :: filter ?q (tasks m)) =>
      match goal with |- Permutation (_ :: _ ++ _ ++ filter ?p (tasks m)) _ =>
        replace (filter q (tasks m)) with (filter p (tasks m)); [| apply filter_ext_in] end end.
    + rewrite !app_assoc. apply Permutation_middle.
    + intros x Hx. rewrite Ka, <- Kb by (apply (tasks_found m x G Hx)). reflexivity.
  - rewrite Lw, Ew, Rw, Bk, Aw. unfold unwaited. rewrite !filter_app.
    rewrite (filter_none_true _ (back_waiters (back_of m c))) by (intros e He; rewrite (back_fresh m c A e He); reflexivity).
    rewrite (filter_none_true _ (back_waiters (back_of m c))).
    2: { intros e He. assert (Ina : In e (awaiting mE)) by (rewrite Ew; unfold unwaited; apply filter_In; split;
                                                          [apply in_or_app; left; exact He | rewrite (back_fresh m c A e He); reflexivity]).
         rewrite (Out (group_of (snd e)) ltac:(intro E; rewrite E in He; contradiction) (waiter_found mE e TE WlE WpE Ina) (proj2 (Bw e He))).
         apply orb_true_r. }
    rewrite !filter_filter_and. apply Permutation_app_head. apply Permutation_refl'. apply filter_ext_in. intros e He.
    pose proof (waiter_found m e T Wl Wp He) as Fe.
    destruct (same_path (fst (fst e)) c) eqn:Kc; simpl; [rewrite ?andb_false_r; reflexivity |].
    rewrite !andb_true_r. destruct (same_path (fst (fst e)) g) eqn:Kg; simpl.
    + rewrite (waiter_up m e g Wp He (proj1 (same_path_true _ _) Kg) Fg). unfold notin.
      rewrite Na by (try apply found_up; try apply up_not_within; assumption). rewrite (up_outside m g c T Fg Ng Ogc). reflexivity.
    + rewrite Ka, Kb by exact Fe. reflexivity.
  - rewrite Li, Ei, Ri, Bk, Ai, filter_app.
    rewrite (filter_none_true _ (back_items (back_of m c))).
    2: { intros e He. apply Out; [intro E; rewrite E in He; contradiction | | apply (proj1 (Bi e He))].
         apply (proj1 (proj2 GE e ltac:(rewrite Ei; apply in_or_app; left; exact He))). }
    rewrite !filter_filter_and. apply Permutation_app_head. apply Permutation_refl'. apply filter_ext_in. intros e He.
    rewrite Ka, Kb by exact (proj1 (proj2 G e He)). reflexivity.
  - rewrite Lx, Ex, Rx, Bk, Ax, filter_app.
    rewrite (filter_none_true _ (back_asides (back_of m c))).
    2: { intros e He. apply Out; [intro E; rewrite E in He; contradiction | | apply (proj1 (Bx e He))].
         destruct (proj1 AlE e) as (h & Eh & _); [rewrite Ex; apply in_or_app; left; exact He |]. unfold found. rewrite Eh. discriminate. }
    apply up_to_app; [apply up_to_refl, aside_alike_refl |].
    rewrite !filter_filter_and.
    match goal with |- up_to _ (filter ?p (aside m)) (filter ?q (aside m)) => replace (filter q (aside m)) with (filter p (aside m)) end.
    + apply up_to_refl, aside_alike_refl.
    + apply filter_ext_in. intros e He. destruct (proj1 Al e He) as (h & Eh & _).
      assert (Fe : found m (trial_of e)) by (unfold found; rewrite Eh; discriminate). rewrite Ka, Kb by exact Fe. reflexivity.
  - rewrite Lv, Ev, Rv. unfold dropped_verdicts, kind_of. destruct (again_outside m g q key y st T TA Ng) as (Sm & _). fold mA in Sm.
    rewrite (Sm c Fc Ocg), Av. apply Permutation_refl.
  - intro x. unfold find_group.
    assert (P : Permutation (groups (again mE g q key y st)) (groups (ended mA c w r))).
    { rewrite Lg, Eg, Rg, Bk, Ag, Uo. cbn [filter gid]. rewrite Gin. rewrite !filter_app.
      rewrite (filter_none_true _ (back_groups (back_of m c))).
      2: { intros h Hh. apply Out; [intro E; rewrite E in Hh; contradiction | | apply (proj1 (Bg h Hh))].
           apply found_iff. exists h. split; [rewrite Eg; apply in_or_app; left; exact Hh | reflexivity]. }
      rewrite !filter_filter_and.
      match goal with |- Permutation _ (_ ++ _ :: filter ?q (groups m)) =>
        match goal with |- Permutation (_ :: _ ++ filter ?p (groups m)) _ =>
          replace (filter q (groups m)) with (filter p (groups m)); [| apply filter_ext_in] end end.
      + apply Permutation_middle.
      + intros h Hh. rewrite Ka, <- Kb by (apply (group_found m h Nm Hh)). reflexivity. }
    rewrite (find_perm_names _ _ x NL P). apply opt_alike_refl.
Qed.

(* A freeze beside a drop of a group apart from it. *)
Lemma freeze_ended_alike m g c D w r :
  let mE := ended m D w r in
  wf improve m -> wf improve mE -> gives_back_inside m -> found m g -> found m D -> D <> [] ->
  within m g D = false -> within m D g = false -> held_whole mE g c = held_whole m g c ->
  names_once (freeze improve whole mE g c) -> names_once (ended (freeze improve whole m g c) D w r) ->
  alike (freeze improve whole mE g c) (ended (freeze improve whole m g c) D w r).
Proof.
  intros mE W WE I Fg FD ND Ogd Odg Hd N1 N2.
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & _ & _ & _ & _ & _ & A & _).
  pose proof WE as (TE & NmE & _ & _ & _ & _ & _ & _ & _ & GE & _).
  destruct (freeze_parts m g c) as (Aw & It & Xs & Vs & _ & _).
  assert (AF : asides_fresh (freeze improve whole m g c)) by (unfold asides_fresh; rewrite Xs; exact A).
  destruct (drop_fields m D w r A) as (Et & Eg & Ew & Ei & Ex & Ev). fold mE in Et, Eg, Ew, Ei, Ex, Ev.
  destruct (drop_fields (freeze improve whole m g c) D w r AF) as (Ft & Fg' & Fw & Fi & Fxs & Fv).
  assert (Bk : back_of (freeze improve whole m g c) D = back_of m D) by (unfold back_of; rewrite Xs; reflexivity).
  assert (Ni : forall x, notin (freeze improve whole m g c) D x = notin m D x) by (intro; unfold notin; rewrite freeze_within by exact Nm; reflexivity).
  assert (Dv : dropped_verdicts (freeze improve whole m g c) D r = dropped_verdicts m D r)
    by (unfold dropped_verdicts; rewrite (proj1 (proj2 (freeze_reads m g c D Nm))), Vs; reflexivity).
  rewrite Bk in Ft, Fg', Fw, Fi, Fxs. rewrite Dv in Fv. rewrite Aw in Fw, Ft. rewrite It in Fi. rewrite Xs in Fxs.
  assert (Hg : find_group mE g = find_group m g) by (apply (find_group_drop m D w r g A NmE Fg Ogd)).
  assert (Wd : forall x, found m x -> within m x D = false -> within mE x g = within m x g)
    by (intros x Fx Ox; unfold within, mE; rewrite (chain_drop m D w r x A NmE T TE Fx Ox); reflexivity).
  assert (Ff : forall l, filter (fun t => notin (freeze improve whole m g c) D (group_of t)) l = filter (fun t => notin m D (group_of t)) l)
    by (intro l; apply filter_ext; intro t; apply Ni).
  assert (Fh : forall l, filter (fun h => notin (freeze improve whole m g c) D (gid h)) l = filter (fun h => notin m D (gid h)) l)
    by (intro l; apply filter_ext; intro t; apply Ni).
  rewrite Ff in Ft. rewrite Fh in Fg'.
  unfold freeze in N1. unfold freeze at 1. rewrite Hg, Hd in N1 |- *.
  destruct (find_group m g) as [h |] eqn:Eh; [destruct (held_whole m g c) as [v |] eqn:Ev' |].
  2, 3: assert (Fz : freeze improve whole m g c = m) by (unfold freeze; rewrite Eh; try rewrite Ev'; reflexivity);
        rewrite Fz in N2 |- *; apply alike_by_find; [exact N1 | exact N2 | apply Permutation_refl | apply Permutation_refl
          | apply Permutation_refl | apply up_to_refl, aside_alike_refl | apply Permutation_refl | intro x; apply opt_alike_refl].
  pose proof Eh as Eh'. apply find_group_some in Eh' as [Hin Gh].
  set (hF := Group (gid h) (up h) (kind h) (layer h) (made h) (main h) (ends h) ((c, v) :: frozen h)) in *.
  assert (Tf : tasks (freeze improve whole m g c) = map (answered m g c v) (tasks m)) by (unfold freeze; rewrite Eh, Ev'; reflexivity).
  assert (Gf : groups (freeze improve whole m g c) = map (fun x => if same_path (gid x) (gid hF) then hF else x) (groups m))
    by (unfold freeze; rewrite Eh, Ev'; reflexivity).
  rewrite Tf in Ft. rewrite Gf in Fg'.
  assert (Ug : within mE (up_of m D) g = false).
  { rewrite (Wd _ (found_up m D T FD) (up_not_within m D T FD ND)). apply (up_outside m D g T FD ND Odg). }
  assert (Back : forall x, back_of m D <> Saved [] [] [] [] [] -> found mE x -> within mE x (up_of m D) = true -> within mE x g = false)
    by (intros x B Fx Wx; apply (back_apart improve m D w r g x W WE FD ND Fg Odg Ogd B Fx Wx)).
  pose proof (back_inside m D w r A I) as (Bg & Bt & _). cbv zeta in Bg, Bt. fold mE in Bg, Bt.
  apply alike_by_find; [exact N1 | exact N2 | | | | | |].
  - cbn [tasks with_tasks]. unfold set_group, with_groups. cbn [tasks]. rewrite Et, Ft, !map_app.
    apply Permutation_refl'. f_equal; [| f_equal].
    + apply map_id_in. intros t Ht. apply answered_off.
      rewrite (woken_group m D r None t Wp Ht FD). exact Ug.
    + apply map_id_in. intros t Ht. apply answered_off.
      assert (B : back_of m D <> Saved [] [] [] [] []) by (intro E; rewrite E in Ht; destruct Ht).
      apply (Back _ B); [| exact (Bt t Ht)]. apply (tasks_found mE t GE). rewrite Et. apply in_or_app. right. apply in_or_app. left. exact Ht.
    + rewrite filter_map_swap. rewrite (filter_ext (fun a => notin m D (group_of (answered m g c v a))) (fun t => notin m D (group_of t)))
        by (intro t; rewrite answered_group; reflexivity).
      apply map_ext_in. intros t Ht. apply filter_In in Ht as [Ht Hn]. unfold answered.
      destruct (prog_of t) as [| [] | | | |]; try reflexivity.
      unfold notin in Hn. apply negb_true_iff in Hn. rewrite (Wd _ (tasks_in m t W Ht) Hn). reflexivity.
  - cbn [awaiting with_tasks]. unfold set_group, with_groups. cbn [awaiting]. rewrite Ew, Fw.
    apply Permutation_refl'. f_equal. f_equal. apply filter_ext. intro e. rewrite Ni. reflexivity.
  - cbn [items with_tasks]. unfold set_group, with_groups. cbn [items]. rewrite Ei, Fi.
    apply Permutation_refl'. f_equal. apply filter_ext. intro e. rewrite Ni. reflexivity.
  - cbn [aside with_tasks]. unfold set_group, with_groups. cbn [aside]. rewrite Ex, Fxs.
    rewrite (filter_ext (fun e => notin (freeze improve whole m g c) D (trial_of e)) (fun e => notin m D (trial_of e))) by (intro; apply Ni).
    apply up_to_refl, aside_alike_refl.
  - cbn [verdicts with_tasks]. unfold set_group, with_groups. cbn [verdicts]. rewrite Ev, Fv. apply Permutation_refl.
  - intro x. unfold find_group. cbn [groups with_tasks]. unfold set_group, with_groups. cbn [groups]. rewrite Eg, Fg', map_app.
    rewrite (filter_map_gid (notin m D)) by (intro y; destruct (same_path (gid y) (gid hF)) eqn:E; [apply same_path_true in E; symmetry; exact E | reflexivity]).
    rewrite (map_id_in _ (back_groups (back_of m D))); [apply opt_alike_refl |].
    intros y Hy. destruct (same_path (gid y) (gid hF)) eqn:Ey; [| reflexivity]. exfalso.
    apply same_path_true in Ey. cbn [gid hF] in Ey.
    assert (Nd : NoDup (map gid (groups mE))) by exact NmE. rewrite Eg, map_app in Nd.
    apply (nodup_app_apart _ _ (gid y) Nd); [apply in_map, Hy |].
    rewrite Ey. apply in_map, filter_In. split; [exact Hin | unfold notin; rewrite Gh, Ogd; reflexivity].
Qed.

Lemma drop_plan_alike m g h p j u why p1 j2 :
  let D := attempt_of m (group_of u) in
  let m1 := do_edit m j (Drop D why) in
  let m2 := do_plan m g p in
  reached m -> reached m1 -> reached m2 -> reached (do_plan m1 g p1) -> names_once (do_edit m2 j2 (Drop D why)) ->
  find_group m g = Some h -> g <> [] -> plan_of m g h = Some p ->
  nth_error (tasks m) j = Some u -> step_task m j u <> None -> within m D g = false -> within m g D = false ->
  plan_like m m1 p p1 -> nth_error (tasks m2) j2 = Some u ->
  alike (do_plan m1 g p1) (do_edit m2 j2 (Drop D why)).
Proof.
  intros D m1 m2 R R1 R2 R3 N4 Hg Ng Pl Hj St Ou Og Lk Hj2.
  destruct (gctx m R) as (W & P & X & L & Tr & I & Rt & Sh). destruct (gctx_rounds m R) as (Sb & _ & _).
  destruct (gctx m1 R1) as (W1 & P1 & _ & _ & Tr1 & _). destruct (gctx m2 R2) as (W2 & P2 & _).
  destruct (gctx _ R3) as (W3 & _).
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _).
  assert (Fg : found m g) by (unfold found; congruence).
  assert (Hu : In u (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Fu : found m (group_of u)) by (apply (tasks_in m u W Hu)).
  assert (Nu : group_of u <> []) by (apply X; exact Hu).
  destruct (attempt_of_props improve m (group_of u) T P Fu) as (WD & FD & KD & ND & LD). fold D in WD, FD, KD, ND, LD.
  specialize (ND Nu).
  assert (Ouu : within m (group_of u) g = false).
  { destruct (within m (group_of u) g) eqn:E; [| reflexivity]. exfalso.
    destruct (comparable_within m (group_of u) g D T Fu E WD) as [C | C]; congruence. }
  assert (OuH : within m (group_of u) (home m g) = false) by (apply (task_off_line m g j u W Sb Fg Hj St Ouu)).
  assert (ODH : within m D (home m g) = false).
  { destruct (within m D (home m g)) eqn:E; [| reflexivity]. rewrite (within_trans m _ D _ T Fu WD E) in OuH. discriminate. }
  pose proof (plan_facts m g h p T Fg Pl) as Pf.
  assert (K : kept_for m m1 g).
  { unfold m1. simpl. apply kept_ended; [exact W | exact W1 | exact I | exact Tr | exact Tr1 | exact Rt | exact Fg | exact FD | exact ND | exact ODH | exact Og]. }
  subst m2. destruct p as [i t b kk | j0 t | sa c w r | v | q key y st | cf]; destruct p1 as [i1 t1 b1 kk1 | j1 t1 | sa1 c1 w1 r1 | v1 | q1 key1 y1 st1 | cf1];
    simpl in Lk; try contradiction.
  - destruct Lk as (-> & -> & -> & _ & Hi1). destruct Pf as (Hi & _ & Gt & _). simpl. unfold m1 in *. simpl in *.
    assert (Ft : found m (group_of t)) by (apply (tasks_in m t W); eapply nth_error_In; eassumption).
    assert (Wt : within m (group_of t) g = true) by (rewrite <- Gt; apply attempt_of_within).
    assert (Nt : group_of t <> []) by (apply X; eapply nth_error_In; eassumption).
    destruct (apart_inside m (group_of t) g D T Ft FD Wt Ou Og) as [OtD ODt].
    assert (ODHt : within m D (home m (group_of t)) = false).
    { unfold home. destruct (kind_of m (group_of t)) eqn:Kt; try exact ODt.
      rewrite (attempt_of_cons m (group_of t) T Rt Ft Nt), Kt in Gt. rewrite Gt in Kt |- *. unfold home in ODH. rewrite Kt in ODH. exact ODH. }
    assert (Kt : kept_for m (ended m D (Some why) (Refused taken_back)) (group_of t)).
    { apply kept_ended; [exact W | exact W1 | exact I | exact Tr | exact Tr1 | exact Rt | exact Ft | exact FD | exact ND | exact ODHt | exact OtD]. }
    apply (open_ended_alike m i t b kk i1 D (Some why) (Refused taken_back) W W1 W2 Rt I);
      [apply W3 | exact N4 | exact Hi | exact Hi1 | exact Ft | exact Nt | exact FD | exact ND | exact OtD | exact ODt | exact Kt].
  - destruct Lk as (-> & e & Ej0 & Ej1 & Et). destruct Pf as (e' & Ej0' & Et' & Eg').
    rewrite Ej0 in Ej0'. injection Ej0' as <-. simpl. rewrite <- Et. unfold m1 in *. simpl in *.
    assert (Fe : found m (fst (fst e))) by (apply W; eapply nth_error_In; eassumption).
    assert (We : within m (fst (fst e)) g = true) by (rewrite <- Eg'; apply attempt_of_within).
    destruct (apart_inside m (fst (fst e)) g D T Fe FD We Ou Og) as [OeD _].
    apply (choose_ended_alike m j0 e j1 D (Some why) (Refused taken_back) A); [apply W1 | exact Ej0 | exact Ej1 | exact OeD |].
    rewrite <- (Sh e (nth_error_In _ _ Ej0)). exact OeD.
  - destruct Lk as (-> & -> & ->). destruct Pf as [Cg Fc]. simpl. unfold m1 in *. simpl in *.
    destruct (apart_inside m c g D T Fc FD Cg Ou Og) as [Ocu Ouc].
    assert (Nc : c <> []) by (apply (within_root_found m g c T Fg Ng Cg)).
    set (mE := ended m D (Some why) (Refused taken_back)) in *.
    destruct (said_ended mE sa1 c w r ltac:(apply W1)) as (Et1 & Eg1 & _).
    destruct (said_ended m sa c w r A) as (Et & Eg & _).
    assert (Ne1 : names_once (ended mE c w r)) by (unfold names_once; rewrite <- Eg1; apply W3).
    assert (Ne : names_once (ended m c w r)) by (unfold names_once; rewrite <- Eg; apply W2).
    assert (Wb : wf improve (ended m c w r)) by (apply (wf_unsaid _ (said (ended (with_said m sa) c w r))); rewrite <- (ended_said_eq m sa c w r A); exact W2).
    eapply alike_trans'; [apply ended_unsaid; [apply W1 | exact Ne1] |].
    eapply alike_trans'; [apply (drop_drop_alike improve m D c (Some why) w (Refused taken_back) r W W1 Wb I FD Fc ND Nc Ouc Ocu) |].
    apply ended_alike'; [exact Wb | apply W2 |]. apply alike_sym'. apply ended_unsaid; [exact A | exact Ne].
  - subst v1. simpl. unfold m1 in *. simpl in *.
    pose proof Hg as Hg'. apply find_group_some in Hg' as [Hin Gh].
    assert (Fu' : found m (up h)) by (destruct T as (_ & _ & Tu & _); apply (Tu h Hin); rewrite Gh; exact Ng).
    destruct (find_group m (up h)) as [hu |] eqn:Hu'; [| contradiction].
    apply (ended_keep_alike m D (Some why) (Refused taken_back) g v h hu W W1 W2 I Sh Pf Hg Ng Hu');
      [apply W3 | exact N4 | exact FD | exact ND | exact Ou | exact Og].
  - destruct Lk as (-> & -> & -> & ->). simpl. unfold m1 in *. simpl in *.
    apply (again_ended_alike m g q key y st D (Some why) (Refused taken_back) W W2 W1 I Ng Fg FD ND Og Ou); [apply W3 | exact N4].
  - subst cf1. destruct Pf as (Kn & Mh & _). simpl. unfold m1 in *. simpl in *.
    assert (Kg : no_round (kind_of m g)) by (unfold kind_of; rewrite Hg; exact Kn).
    assert (Rel : relevant m (home m g) cf = true).
    { unfold relevant. rewrite (home_frame m g Kg T (through_root m Rt) Fg), (made_here_frame m g cf T (through_root m Rt) Fg Mh).
      reflexivity. }
    apply (freeze_ended_alike m g cf D (Some why) (Refused taken_back) W W1 I Fg FD ND Og Ou);
      [apply held_whole_eq, (frame_held m _ g W W1 Rt Fg K g cf Fg (within_refl m g) Rel) | apply W3 | exact N4].
Qed.

(* A block's leave keeps what a group apart from the block reads. *)
Lemma kept_leave m j u b r G :
  reached m -> reached (do_edit m j (Leave (group_of u) b r)) -> leave_ok m j u ->
  found m G -> G <> [] -> within m (group_of u) G = false -> within m G (group_of u) = false ->
  kept_for m (do_edit m j (Leave (group_of u) b r)) G.
Proof.
  intros R R1 Lo FG NG Ou Og.
  destruct (gctx m R) as (W & P & X & L & Tr & I & Rt & Sh). destruct (gctx _ R1) as (W1 & _ & _ & _ & Tr1 & _).
  pose proof W as (T & Nm & _).
  pose proof Lo as (_ & _ & _ & _ & _ & _ & Hj & Ngu & Fgu & Ugu & _).
  destruct (find_group m (group_of u)) as [hgu |] eqn:Egu; [| contradiction].
  pose proof Egu as Egu'. apply find_group_some in Egu' as [Ingu Ggu].
  assert (Uh : up hgu = []) by (unfold up_of in Ugu; rewrite Egu in Ugu; exact Ugu).
  destruct (sees_under improve m P hgu Ingu ltac:(rewrite Ggu; exact Ngu) Uh) as [q Kq].
  assert (Kgu : kind_of m (group_of u) = Block q) by (unfold kind_of; rewrite Egu, Kq; reflexivity).
  assert (Fr : frame_of m (group_of u) = group_of u)
    by (apply (frame_of_not_through m _ T (through_root m Rt) Fgu); unfold through; rewrite Kgu; reflexivity).
  assert (FH : found m (home m G)) by (apply (chain_found m G _ T FG); apply home_in).
  assert (OH : within m (group_of u) (home m G) = false).
  { destruct (within m (group_of u) (home m G)) eqn:E; [| reflexivity]. exfalso.
    apply within_iff in E. rewrite (chain_under_root m _ T Fgu Ngu Ugu) in E. destruct E as [E | [E | []]].
    - assert (WG : within m G (group_of u) = true) by (rewrite E; apply within_iff, home_in). congruence.
    - unfold home in E. destruct (kind_of m G) eqn:KG; try (apply NG; symmetry; exact E).
      apply (frame_not_root m G P T FG NG). symmetry. exact E. }
  assert (HO : within m (home m G) (frame_of m (group_of u)) = false).
  { rewrite Fr. destruct (within m (home m G) (group_of u)) eqn:E; [| reflexivity].
    assert (WG : within m G (group_of u) = true) by (apply (within_trans m G (home m G) _ T FG); [apply within_iff, home_in | exact E]).
    congruence. }
  simpl. apply (kept_keep m (without j (tasks m)) ((b, r) :: verdicts m) (group_of u) 0 G W W1 ltac:(rewrite Kgu; exact Logic.I)
                  L Tr Rt FG NG Fgu Ngu Ou Og OH HO Sh).
  - intros t Ht. apply (tasks_in m t W). eapply in_without_in. exact Ht.
  - pose proof (without_perm (tasks m) j u Hj) as Pm. apply (Permutation_filter (fun t => within m (group_of t) G)) in Pm.
    simpl in Pm. rewrite Ou in Pm. apply Permutation_sym. exact Pm.
  - intros b' E. unfold gone in *. simpl. rewrite E, orb_true_r. reflexivity.
  - exact Tr1.
Qed.

(* A group found after a round started again: the round anew, nothing
   inside it, the rest as it was. *)
Lemma find_again m g q key y st x :
  find_group (again m g q key y st) x =
  if same_path x g then Some (Group g (up_of m g) (Round q key y (begun_task g key y st)) [] [] None [] [])
  else if within m x g then None else find_group m x.
Proof.
  unfold again, find_group at 1. cbn [groups List.find gid]. rewrite same_path_sym.
  destruct (same_path x g); [reflexivity |]. unfold cleared. cbn [groups].
  rewrite (find_group_filter_gid (groups m) (fun z => within m z g) x). reflexivity.
Qed.

(* Nothing but the block's own group is inside a block that leaves. *)
Lemma leave_not_inside m j u x : leave_ok m j u -> found m x -> x <> group_of u -> within m x (group_of u) = false.
Proof.
  intros (_ & N & _ & _ & _ & _ & _ & _ & _ & _ & Bu) Fx Nx. apply (block_alone_iff whole cells_of shape_of rule declare) in Bu as (_ & Bg & _).
  apply found_iff in Fx as (h & Hh & <-). pose proof (Bg h Hh) as S. unfold strictly in S.
  destruct (same_path (gid h) (group_of u)) eqn:E; [apply same_path_true in E; contradiction |].
  cbn [negb] in S. rewrite andb_true_r in S. exact S.
Qed.

(* A round started again beside a block that leaves, apart from it. *)
Lemma again_leave_alike m g q key y st j u b r j2 :
  let mL := do_edit m j (Leave (group_of u) b r) in let mA := again m g q key y st in
  wf improve m -> wf improve mL -> wf improve mA -> g <> [] -> found m g ->
  leave_ok m j u -> leave_ok mA j2 u -> within m g (group_of u) = false -> within m (group_of u) g = false ->
  names_once (again mL g q key y st) -> names_once (do_edit mA j2 (Leave (group_of u) b r)) ->
  alike (again mL g q key y st) (do_edit mA j2 (Leave (group_of u) b r)).
Proof.
  intros mL mA W WL WA Ng Fg L1 L2 Ogu Oug NL NR.
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _).
  pose proof WL as (TL & _). pose proof WA as (TA & _).
  pose proof L1 as (P & N & T' & C & Wp' & Wl' & Hj & Nu & Fu & Uu & Bu).
  destruct (leave_obs improve final whole cells_of shape_of rule declare m j u b r P N T' C Wp' Wl' Hj Nu Fu Uu Bu) as (LL & hr & Er & ELL & Et & Eg & Ew & Ei & Ex & Ev).
  fold mL in Et, Eg, Ew, Ei, Ex, Ev.
  pose proof L2 as (P2 & N2 & T2 & C2 & Wp2 & Wl2 & Hj2 & Nu2 & Fu2 & Uu2 & Bu2).
  destruct (leave_obs improve final whole cells_of shape_of rule declare mA j2 u b r P2 N2 T2 C2 Wp2 Wl2 Hj2 Nu2 Fu2 Uu2 Bu2)
    as (LL' & hr' & Er' & ELL' & Et' & Eg' & Ew' & Ei' & Ex' & Ev').
  set (gu := group_of u) in *.
  destruct (again_fields m g q key y st) as (At & Ag & Aw & Ai & Ax & Av). fold mA in At, Ag, Aw, Ai, Ax, Av.
  destruct (again_fields mL g q key y st) as (Lt & Lg & Lw & Li & Lx & Lv).
  destruct (again_outside m g q key y st T TA Ng) as (Sm & _). fold mA in Sm.
  assert (Fr : found m []) by (destruct T as (F0 & _); exact F0).
  assert (Rg : within m [] g = false) by (apply within_root_only; assumption).
  assert (Ngu : g <> gu) by (intro E; rewrite E, within_refl in Ogu; discriminate).
  assert (Wi : forall x, found m x -> x <> gu -> within mL x g = within m x g).
  { intros x Fx Nx. unfold within. subst mL gu. rewrite (chain_leave improve final whole cells_of shape_of rule declare m j u b r x L1 TL Fx (leave_not_inside m j u x L1 Fx Nx)). reflexivity. }
  assert (Ki : forall x, found m x -> x <> gu -> notin mL g x = notin m g x) by (intros x Fx Nx; unfold notin; rewrite Wi by assumption; reflexivity).
  assert (Kr : notin mL g [] = true) by (unfold notin; rewrite within_root_only by assumption; reflexivity).
  assert (Fgu : find_group mA gu = find_group m gu) by (apply Sm; assumption).
  assert (Lgu : leave_at mA gu = leave_at m gu) by (unfold leave_at, kind_of, ends_of; rewrite Fgu; reflexivity).
  assert (Wk : woken (awaiting mA) gu (Ok 0) (leave_at mA gu) = woken (awaiting m) gu (Ok 0) (leave_at m gu)).
  { rewrite Lgu. unfold woken. rewrite Aw, find_filter_true; [reflexivity |]. intros e He Es. apply orb_true_iff. right.
    unfold notin. rewrite (waiter_up m e gu Wp He (proj1 (same_path_true _ _) Es) Fu), Uu, Rg. reflexivity. }
  assert (KW : forall x, In x (woken (awaiting m) gu (Ok 0) (leave_at m gu)) -> notin mL g (group_of x) = true).
  { intros x Hx. rewrite (woken_group m gu _ _ x Wp Hx Fu), Uu. exact Kr. }
  assert (Nj : forall t, In t (without j (tasks m)) -> found m (group_of t) /\ group_of t <> gu).
  { intros t Ht. split; [apply (tasks_found m t G), (in_without_in _ j), Ht |].
    intro E. apply (block_alone_iff whole cells_of shape_of rule declare) in Bu as (Bt & _). pose proof (Bt t Ht) as O. fold gu in O. rewrite E, within_refl in O. discriminate. }
  apply alike_by_find; [exact NL | exact NR | | | | | |].
  - rewrite Lt, Et, Et', Wk, At. rewrite filter_app, (filter_none_true _ (woken _ _ _ _)) by exact KW.
    rewrite (filter_ext_in _ (fun t => notin m g (group_of t)) (without j (tasks m))) by (intros t Ht; destruct (Nj t Ht); apply Ki; assumption).
    assert (Pw : Permutation (without j2 (begun_task g key y st :: filter (fun t => notin m g (group_of t)) (tasks m)))
                             (begun_task g key y st :: filter (fun t => notin m g (group_of t)) (without j (tasks m)))).
    { rewrite <- At. apply (without_of_perm _ _ j2 u Hj2). rewrite At.
      pose proof (without_perm (tasks m) j u Hj) as Pm. apply (Permutation_filter (fun t => notin m g (group_of t))) in Pm.
      cbn [filter] in Pm. replace (notin m g (group_of u)) with true in Pm by (unfold notin; fold gu; rewrite Oug; reflexivity).
      eapply Permutation_trans; [apply perm_skip, Pm | apply perm_swap]. }
    eapply Permutation_trans; [| apply Permutation_app_head, Permutation_sym, Pw]. apply Permutation_middle.
  - rewrite Lw, Ew, Ew', Aw. unfold unwaited. rewrite !filter_filter_and. apply Permutation_refl'. apply filter_ext_in. intros e He.
    destruct (same_path (fst (fst e)) gu) eqn:Eu; simpl; [rewrite andb_false_r; reflexivity |]. rewrite andb_true_r.
    f_equal. pose proof (Wl e He) as Fa. destruct e as [[a0 k0] t0]. cbn [fst snd] in *.
    pose proof (waiter_up m _ a0 Wp He eq_refl Fa) as Up0. cbn [fst snd] in Up0. rewrite Up0.
    destruct (list_eq_dec Nat.eq_dec a0 []) as [-> | Na0].
    + destruct T as (_ & Ur & _). rewrite Ur. rewrite Kr. unfold notin. rewrite Rg. reflexivity.
    + apply Ki; [apply found_up; assumption |]. intro E.
      assert (Ia : within m a0 gu = true) by (rewrite <- E; rewrite (within_step m a0 (up_of m a0) T Fa Na0), within_refl, orb_true_r; reflexivity).
      assert (Na : a0 <> gu) by (intro E'; rewrite E', same_path_refl in Eu; discriminate).
      pose proof (leave_not_inside m j u a0 L1 Fa Na) as O. fold gu in O. congruence.
  - rewrite Li, Ei, Ei', Ai. apply Permutation_refl'. apply filter_ext_in. intros e He.
    apply (block_alone_iff whole cells_of shape_of rule declare) in Bu as (_ & _ & Bi). apply Ki; [exact (proj1 (proj2 G e He)) |].
    intro E. pose proof (Bi e He) as O. fold gu in O. rewrite E, within_refl in O. discriminate.
  - rewrite Lx, Ex, Ex', Ax. rewrite !filter_filter_and.
    match goal with |- up_to _ (filter ?p ?l) (filter ?q ?l) => replace (filter q l) with (filter p l); [apply up_to_refl, aside_alike_refl |] end.
    apply filter_ext_in. intros e He. destruct (same_path (trial_of e) gu) eqn:Eu; simpl; [rewrite andb_false_r; reflexivity |].
    rewrite andb_true_r. destruct (proj1 Al e He) as (h & Eh & _). apply Ki; [unfold found; rewrite Eh; discriminate |].
    intro E. rewrite E, same_path_refl in Eu. discriminate.
  - rewrite Lv, Ev, Ev', Av. apply Permutation_refl.
  - intro x. rewrite find_again, Eg, Eg'. assert (Fr' : find_group mA [] = find_group m []) by (apply Sm; assumption). rewrite Fr', Er in Er'. injection Er' as <-. unfold mA. rewrite find_again. fold mA.
    destruct (same_path x g) eqn:Exg.
    + apply same_path_true in Exg. subst x.
      destruct (same_path g gu) eqn:E1; [apply same_path_true in E1; contradiction |].
      destruct (same_path g []) eqn:E2; [apply same_path_true in E2; contradiction |].
      assert (Up : up_of mL g = up_of m g) by (unfold up_of; rewrite Eg, E1, E2; reflexivity). rewrite Up. apply opt_alike_refl.
    + destruct (same_path x gu) eqn:Exu.
      * destruct (within mL x g); exact Logic.I.
      * destruct (same_path x []) eqn:Exr.
        -- apply same_path_true in Exr. subst x. rewrite within_root_only by assumption.
           apply root_after_alike; [unfold made_of; fold mA; rewrite Fgu; reflexivity |].
           intro f. rewrite ELL, ELL'. unfold root_joined, layer_of. fold mA. rewrite Fgu, Fr'. reflexivity.
        -- destruct (find_group m x) as [hx |] eqn:Ex0.
           ++ rewrite Wi; [destruct (within m x g); [exact Logic.I | apply opt_alike_refl] | unfold found; rewrite Ex0; discriminate |].
              intro E. rewrite E, same_path_refl in Exu. discriminate.
           ++ destruct (within mL x g), (within m x g); exact Logic.I.
Qed.

(* A freeze beside a block's leave, apart from it. *)
Lemma freeze_leave_alike m j u b r g c h v j2 :
  let mL := do_edit m j (Leave (group_of u) b r) in
  let mF := freeze improve whole m g c in
  wf improve m -> wf improve mL -> leave_ok m j u -> leave_ok mF j2 u ->
  find_group m g = Some h -> held_whole m g c = Some v -> g <> [] -> within m (group_of u) g = false -> within m g (group_of u) = false ->
  held_whole mL g c = held_whole m g c ->
  names_once (freeze improve whole mL g c) -> names_once (do_edit mF j2 (Leave (group_of u) b r)) ->
  alike (freeze improve whole mL g c) (do_edit mF j2 (Leave (group_of u) b r)).
Proof.
  intros mL mF W WL L1 L2 Hg Hv Ng Oug Ogu Hd NA NB.
  pose proof W as (T & Nm & _). pose proof WL as (TL & NmL & _).
  pose proof L1 as (P & N & T' & C & Wp & Wl & Hj & Nu & Fu & Uu & Bu).
  destruct (leave_obs improve final whole cells_of shape_of rule declare m j u b r P N T' C Wp Wl Hj Nu Fu Uu Bu) as (L & hr & Er & EL & Et & Eg & Ew & Ei & Ex & Ev).
  fold mL in Et, Eg, Ew, Ei, Ex, Ev.
  pose proof L2 as (P2 & N2 & T2 & C2 & Wp2 & Wl2 & Hj2 & Nu2 & Fu2 & Uu2 & Bu2).
  destruct (leave_obs improve final whole cells_of shape_of rule declare mF j2 u b r P2 N2 T2 C2 Wp2 Wl2 Hj2 Nu2 Fu2 Uu2 Bu2)
    as (L' & hr' & Er' & EL' & Et' & Eg' & Ew' & Ei' & Ex' & Ev').
  set (gu := group_of u) in *.
  assert (Ngu : g <> gu) by (intro E; rewrite E, within_refl in Ogu; discriminate).
  assert (Nr : [] <> g) by (intro E; apply Ng; symmetry; exact E).
  assert (Fo : forall y, y <> g -> find_group mF y = find_group m y) by (intros y Ny; apply freeze_other, Ny).
  rewrite (Fo [] Nr), Er in Er'. injection Er' as <-.
  destruct (freeze_parts m g c) as (Aw & It & Xs & Vs & _ & _). fold mF in Aw, It, Xs, Vs.
  pose proof Hg as Hg'. apply find_group_some in Hg' as [Hin Gh].
  assert (HgL : find_group mL g = Some h).
  { rewrite Eg. rewrite (same_path_ne g gu Ngu), (same_path_ne g [] (fun E => Nr (eq_sym E))). exact Hg. }
  set (hF := Group (gid h) (up h) (kind h) (layer h) (made h) (main h) (ends h) ((c, v) :: frozen h)).
  assert (Tf : tasks mF = map (answered m g c v) (tasks m)) by (unfold mF, freeze; rewrite Hg, Hv; reflexivity).
  assert (Gf : forall y, find_group mF y = if same_path (gid h) y then Some hF else find_group m y).
  { intro y. unfold mF, freeze. rewrite Hg, Hv. rewrite find_group_with_tasks. apply (find_group_set m h hF y eq_refl Hin). }
  assert (Ff : freeze improve whole mL g c = with_tasks (set_group mL hF) (map (answered mL g c v) (tasks mL)))
    by (unfold freeze; rewrite HgL, Hd, Hv; reflexivity).
  assert (HinL : In h (groups mL)) by (apply find_group_some in HgL as [I0 _]; exact I0).
  rewrite Ff in NA |- *.
  assert (La : leave_at mF gu = leave_at m gu) by (unfold leave_at, kind_of, ends_of; rewrite (Fo gu (fun E => Ngu (eq_sym E))); reflexivity).
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - cbn [tasks with_tasks]. unfold set_group, with_groups. cbn [tasks]. rewrite Et, Et', La, Aw, Tf, map_app.
    rewrite (map_id_in _ (woken (awaiting m) gu (Ok 0) (leave_at m gu))).
    2: { intros x Hx. apply answered_off. rewrite (woken_group m gu (Ok 0) (leave_at m gu) x Wp Hx Fu), Uu.
         apply (within_root_only mL g TL Ng). }
    apply Permutation_app_head.
    assert (Hj2' : nth_error (map (answered m g c v) (tasks m)) j2 = Some u) by (rewrite <- Tf; exact Hj2).
    eapply Permutation_trans; [| apply Permutation_sym, (map_without_perm _ (tasks m) j j2 u Hj (answered_off m g c v u Oug) Hj2')].
    apply Permutation_refl'. apply map_ext_in. intros t Ht. unfold answered.
    destruct (prog_of t) as [| [] | | | |]; try reflexivity.
    apply (block_alone_iff whole cells_of shape_of rule declare) in Bu as (Bt & _).
    unfold within at 1, mL, gu. rewrite (chain_leave improve final whole cells_of shape_of rule declare m j u b r (group_of t) L1 TL (tasks_in m t W (in_without_in _ _ _ Ht)) (Bt t Ht)). reflexivity.
  - cbn [awaiting with_tasks]. unfold set_group, with_groups. cbn [awaiting]. rewrite Ew, Ew', Aw. apply Permutation_refl.
  - cbn [items with_tasks]. unfold set_group, with_groups. cbn [items]. rewrite Ei, Ei', It. apply Permutation_refl.
  - cbn [aside with_tasks]. unfold set_group, with_groups. cbn [aside]. rewrite Ex, Ex', Xs. apply up_to_refl, aside_alike_refl.
  - cbn [verdicts with_tasks]. unfold set_group, with_groups. cbn [verdicts]. rewrite Ev, Ev', Vs. apply Permutation_refl.
  - intro x. rewrite find_group_with_tasks, (find_group_set mL h hF x eq_refl HinL), Eg, Eg', Gf, Gh.
    destruct (same_path x gu) eqn:Ex1.
    + apply same_path_true in Ex1. subst x. rewrite (same_path_ne g gu Ngu). exact Logic.I.
    + destruct (same_path x []) eqn:Ex2.
      * apply same_path_true in Ex2. subst x. rewrite (same_path_ne g [] (fun E => Nr (eq_sym E))).
        apply root_after_alike; [unfold made_of; rewrite (Fo gu (fun E => Ngu (eq_sym E))); reflexivity |].
        intro f. rewrite EL, EL'. unfold root_joined, mF.
        rewrite (proj1 (proj2 (proj2 (freeze_reads m g c gu Nm)))), (proj1 (proj2 (proj2 (freeze_reads m g c [] Nm)))). reflexivity.
      * destruct (same_path g x); apply opt_alike_refl.
Qed.

Lemma leave_plan_alike m g h p j u b r p1 j2 :
  let m1 := do_edit m j (Leave (group_of u) b r) in
  let m2 := do_plan m g p in
  reached m -> reached m1 -> reached m2 -> reached (do_plan m1 g p1) -> reached (do_edit m2 j2 (Leave (group_of u) b r)) ->
  find_group m g = Some h -> g <> [] -> plan_of m g h = Some p ->
  leave_ok m j u -> step_task m j u <> None -> within m (group_of u) g = false -> within m g (group_of u) = false ->
  plan_like m m1 p p1 -> nth_error (tasks m2) j2 = Some u -> leave_ok m2 j2 u ->
  alike (do_plan m1 g p1) (do_edit m2 j2 (Leave (group_of u) b r)).
Proof.
  intros m1 m2 R R1 R2 R3 R4 Hg Ng Pl Lo St Ou Og Lk Hj2 Lo2.
  destruct (gctx m R) as (W & P & X & L & Tr & I & Rt & Sh). destruct (gctx_rounds m R) as (Sbt & _ & _).
  destruct (gctx m1 R1) as (W1 & P1 & _). destruct (gctx m2 R2) as (W2 & P2 & _).
  destruct (gctx _ R3) as (W3 & _). destruct (gctx _ R4) as (W4 & _).
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _).
  pose proof Lo as (_ & _ & _ & _ & _ & _ & Hj & Nu & Fu & _ & _).
  assert (Fg : found m g) by (unfold found; congruence).
  pose proof (plan_facts m g h p T Fg Pl) as Pf.
  subst m2. destruct p as [i t b0 kk | j0 t | sa c w rr | v | q key y st | cf]; destruct p1 as [i1 t1 b1 kk1 | j1 t1 | sa1 c1 w1 r1 | v1 | q1 key1 y1 st1 | cf1];
    simpl in Lk; try contradiction.
  - destruct Lk as (-> & -> & -> & _ & Hi1). destruct Pf as (Hi & _ & Gt & _). simpl.
    assert (Ft : found m (group_of t)) by (apply (tasks_in m t W); eapply nth_error_In; eassumption).
    assert (Wt : within m (group_of t) g = true) by (rewrite <- Gt; apply attempt_of_within).
    assert (Nt : group_of t <> []) by (apply X; eapply nth_error_In; eassumption).
    destruct (apart_inside m (group_of t) g (group_of u) T Ft Fu Wt Ou Og) as [Otu Out].
    pose proof (kept_leave m j u b r (group_of t) R R1 Lo Ft Nt Out Otu) as Kt. unfold m1 in *. simpl in *.
    apply (leave_open_alike m j u b r i t b0 kk i1 j2 W W1 W2 Rt Lo Lo2);
      [apply W3 | apply W4 | exact Hi | exact Hi1 | exact Ft | exact Nt | exact Out | exact Kt].
  - destruct Lk as (-> & e & Ej0 & Ej1 & Et). destruct Pf as (e' & Ej0' & Et' & Eg').
    rewrite Ej0 in Ej0'. injection Ej0' as <-. simpl in *. rewrite <- Et in *. unfold m1 in *.
    apply (leave_choose_alike m j u b r j0 e j1 j2 Lo Lo2); [apply W3 | apply W4 | exact Ej0 | exact Ej1].
  - destruct Lk as (-> & -> & ->). destruct Pf as [Cg Fc]. simpl in *. unfold m1 in *.
    destruct (apart_inside m c g (group_of u) T Fc Fu Cg Ou Og) as [Ocu Ouc].
    assert (Nc : c <> []) by (apply (within_root_found m g c T Fg Ng Cg)).
    set (mL := do_edit m j (Leave (group_of u) b r)) in *.
    destruct (said_ended mL sa1 c w rr ltac:(apply W1)) as (Et1 & Eg1 & _).
    destruct (said_ended m sa c w rr A) as (Et & Eg & _).
    assert (Ne1 : names_once (ended mL c w rr)) by (unfold names_once; rewrite <- Eg1; apply W3).
    assert (Ne : names_once (ended m c w rr)) by (unfold names_once; rewrite <- Eg; apply W2).
    assert (Wb : wf improve (ended m c w rr)) by (apply (wf_unsaid _ (said (ended (with_said m sa) c w rr))); rewrite <- (ended_said_eq m sa c w rr A); exact W2).
    assert (Lb : leave_ok (ended m c w rr) j2 u).
    { apply (leave_ok_unsaid _ (said (ended (with_said m sa) c w rr))). rewrite <- (ended_said_eq m sa c w rr A). exact Lo2. }
    assert (Hb : nth_error (tasks (ended m c w rr)) j2 = Some u) by (rewrite <- Et; exact Hj2).
    assert (Sb : alike (do_edit (ended m c w rr) j2 (Leave (group_of u) b r)) (do_edit (ended (with_said m sa) c w rr) j2 (Leave (group_of u) b r))).
    { apply leave_alike'; [exact Wb | apply W2 | | exact Hb | exact Hj2]. apply alike_sym'. apply ended_unsaid; [exact A | exact Ne]. }
    eapply alike_trans'; [apply ended_unsaid; [apply W1 | exact Ne1] |].
    eapply alike_trans'; [| exact Sb]. apply alike_sym'.
    apply (leave_drop_alike improve final whole cells_of shape_of rule declare m c j u w rr b r j2 W Wb I Lo Lb Ocu); [apply Wb | apply W1 | apply W1 | exact G | exact Nc | exact Fc | exact Ouc | | exact Ne1].
    apply (alike_names _ _ (alike_sym' _ _ Sb)). apply W4.
  - subst v1. simpl in *. unfold m1 in *.
    pose proof Hg as Hg'. apply find_group_some in Hg' as [Hin Gh].
    assert (Fu' : found m (up h)) by (destruct T as (_ & _ & Tu & _); apply (Tu h Hin); rewrite Gh; exact Ng).
    destruct (find_group m (up h)) as [hu |] eqn:Hu'; [| contradiction].
    pose proof Lo as (_ & _ & _ & _ & _ & _ & _ & Ngu & _ & Ugu & _).
    assert (Fr : frame_of m (group_of u) = group_of u).
    { destruct (find_group m (group_of u)) as [hgu |] eqn:Egu; [| contradiction]. pose proof Egu as Egu'. apply find_group_some in Egu' as [Ingu Ggu].
      destruct (sees_under improve m P hgu Ingu ltac:(rewrite Ggu; exact Ngu) ltac:(unfold up_of in Ugu; rewrite Egu in Ugu; exact Ugu)) as [q0 Kq].
      apply (frame_of_not_through m _ T (through_root m Rt) Fu). unfold through, kind_of. rewrite Egu, Kq. reflexivity. }
    assert (Akg : within m (frame_of m g) (frame_of m (group_of u)) = false).
    { rewrite Fr. destruct (within m (frame_of m g) (group_of u)) eqn:E; [| reflexivity]. exfalso.
      rewrite (within_trans m g (frame_of m g) _ T Fg (proj2 (within_iff m g (frame_of m g)) (frame_of_in m g)) E) in Og. discriminate. }
    assert (Agk : within m (frame_of m (group_of u)) (frame_of m g) = false).
    { rewrite Fr. destruct (within m (group_of u) (frame_of m g)) eqn:E; [| reflexivity]. exfalso.
      assert (Kg : no_round (kind_of m g)) by (unfold kind_of; rewrite Hg; exact Pf).
      unfold kind_of in Kg. rewrite Hg in Kg. destruct (kind h) eqn:Kh; try contradiction.
      5: { destruct (Sbt h Hin Kh) as [Bt _]. apply St. apply (Bt j u Hj); [rewrite Gh; exact E |].
           destruct (within m (group_of u) (up h)) eqn:Eu; [| reflexivity]. exfalso.
           destruct (list_eq_dec Nat.eq_dec (group_of u) (up h)) as [Eq | Ne].
           - destruct W as (_ & _ & _ & _ & Th & _). destruct (Th h Hin Kh) as (Nt & _). apply (Nt u (nth_error_In _ _ Hj) Eq).
           - rewrite <- Gh, (inside_trial_up m h (group_of u) W Hin Kh Fu Eu Ne) in Ou. discriminate. }
      all: rewrite (frame_of_not_through m g T (through_root m Rt) Fg) in E by (unfold through, kind_of; rewrite Hg, Kh; reflexivity);
           congruence. }
    apply (leave_keep_alike m j u b r g v h hu j2 W W1 W2 L Tr Rt Lo Lo2 Pf Hg Ng Hu' Og Ou Akg Agk); [apply W3 | apply W4].
  - destruct Lk as (-> & -> & -> & ->). simpl in *. unfold m1 in *.
    apply (again_leave_alike m g q key y st j u b r j2 W W1 W2 Ng Fg Lo Lo2 Og Ou); [apply W3 | apply W4].
  - subst cf1. destruct Pf as (Kn & Mh & Hv). simpl in *. unfold m1 in *.
    assert (Kg : no_round (kind_of m g)) by (unfold kind_of; rewrite Hg; exact Kn).
    assert (Rel : relevant m (home m g) cf = true).
    { unfold relevant. rewrite (home_frame m g Kg T (through_root m Rt) Fg), (made_here_frame m g cf T (through_root m Rt) Fg Mh).
      reflexivity. }
    pose proof (kept_leave m j u b r g R R1 Lo Fg Ng Ou Og) as K.
    destruct (held_whole m g cf) as [v |] eqn:Ev; [| contradiction].
    apply (freeze_leave_alike m j u b r g cf h v j2 W W1 Lo Lo2 Hg Ev Ng Ou Og);
      [apply held_whole_eq, (frame_held m _ g W W1 Rt Fg K g cf Fg (within_refl m g) Rel) | apply W3 | apply W4].
Qed.


(* A drop of a group around a freeze takes the freeze with it. *)
Lemma ended_absorbs_freeze m g c C w r :
  wf improve m -> found m g -> within m g C = true ->
  names_once (ended (freeze improve whole m g c) C w r) -> names_once (ended m C w r) ->
  alike (ended (freeze improve whole m g c) C w r) (ended m C w r).
Proof.
  intros W Fg Wg N4 N1. pose proof W as (T & Nm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A & _).
  destruct (freeze_parts m g c) as (Aw & It & Xs & Vs & _ & _).
  assert (AF : asides_fresh (freeze improve whole m g c)) by (unfold asides_fresh; rewrite Xs; exact A).
  destruct (drop_fields m C w r A) as (Dt & Dg & Dw & Di & Dx & Dv).
  destruct (drop_fields (freeze improve whole m g c) C w r AF) as (Et & Eg & Ew & Ei & Ex & Ev).
  assert (Bk : back_of (freeze improve whole m g c) C = back_of m C) by (unfold back_of; rewrite Xs; reflexivity).
  assert (Ni : forall x, notin (freeze improve whole m g c) C x = notin m C x) by (intro; unfold notin; rewrite freeze_within by exact Nm; reflexivity).
  assert (Dd : dropped_verdicts (freeze improve whole m g c) C r = dropped_verdicts m C r)
    by (unfold dropped_verdicts; rewrite (proj1 (proj2 (freeze_reads m g c C Nm))), Vs; reflexivity).
  rewrite Bk in Et, Eg, Ew, Ei, Ex. rewrite Dd in Ev. rewrite Aw in Ew, Et. rewrite It in Ei. rewrite Xs in Ex.
  assert (Off : forall x, found m x -> notin m C x = true -> within m x g = false).
  { intros x Fx Nx. unfold notin in Nx. apply negb_true_iff in Nx. destruct (within m x g) eqn:E; [| reflexivity].
    rewrite (within_trans m x g C T Fx E Wg) in Nx. discriminate. }
  assert (Gq : filter (fun h => notin (freeze improve whole m g c) C (gid h)) (groups (freeze improve whole m g c)) = filter (fun h => notin m C (gid h)) (groups m)).
  { rewrite (filter_ext _ (fun h => notin m C (gid h))) by (intro; apply Ni).
    unfold freeze. destruct (find_group m g) as [h |] eqn:Eh; [| reflexivity]. destruct (held_whole m g c) as [v |]; [| reflexivity].
    apply find_group_some in Eh as [_ Gh]. cbn [groups with_tasks]. unfold set_group, with_groups. cbn [groups].
    rewrite (filter_map_gid (notin m C)) by (intro y; simpl; destruct (same_path (gid y) (gid h)) eqn:E; [apply same_path_true in E; symmetry; exact E | reflexivity]).
    apply map_id_in. intros y Hy. cbn [gid]. apply filter_In in Hy as [Hy Ny]. destruct (same_path (gid y) (gid h)) eqn:E; [| reflexivity].
    apply same_path_true in E. rewrite E, Gh in Ny. unfold notin in Ny. rewrite Wg in Ny. discriminate. }
  assert (Ng : groups (ended (freeze improve whole m g c) C w r) = groups (ended m C w r)) by (rewrite Eg, Dg, Gq; reflexivity).
  apply alike_by_find; [exact N4 | exact N1 | | | | | |].
  - rewrite Dt, Et. rewrite (filter_ext (fun t => notin (freeze improve whole m g c) C (group_of t)) (fun t => notin m C (group_of t))) by (intro; apply Ni).
    rewrite (freeze_tasks_off m g c (notin m C)) by (intros t Ht Nt; apply (Off _ (tasks_in m t W Ht) Nt)). apply Permutation_refl.
  - rewrite Dw, Ew. apply Permutation_refl'. f_equal. f_equal. apply filter_ext. intro e. rewrite Ni. reflexivity.
  - rewrite Di, Ei. apply Permutation_refl'. f_equal. apply filter_ext. intro e. rewrite Ni. reflexivity.
  - rewrite Dx, Ex. rewrite (filter_ext (fun e => notin (freeze improve whole m g c) C (trial_of e)) (fun e => notin m C (trial_of e))) by (intro; apply Ni).
    apply up_to_refl, aside_alike_refl.
  - rewrite Dv, Ev. apply Permutation_refl.
  - intro x. unfold find_group. rewrite Ng. apply opt_alike_refl.
Qed.

(* A drop of a group around a round takes the round started again with it. *)
Lemma ended_absorbs_again m g q key y st c w r :
  let mA := again m g q key y st in
  wf improve m -> wf improve mA -> gives_back_inside m -> g <> [] -> found m g -> found m c -> c <> [] ->
  within m g c = true -> g <> c ->
  names_once (ended mA c w r) -> names_once (ended m c w r) ->
  alike (ended mA c w r) (ended m c w r).
Proof.
  intros mA W WA I Ng Fg Fc Nc Wgc Ngc NA NB.
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _). pose proof WA as (TA & NmA & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AA & _).
  destruct (again_fields m g q key y st) as (Gt & Gg & Gw & Gi & Gx & Gv). fold mA in Gt, Gg, Gw, Gi, Gx, Gv.
  destruct (drop_fields mA c w r AA) as (Dt & Dg & Dw & Di & Dx & Dv).
  destruct (drop_fields m c w r A) as (Et & Eg & Ew & Ei & Ex & Ev).
  (* inside [g] is inside [c]; outside [c] is outside [g], read alike after [g] started again *)
  assert (Out : forall x, found m x -> within m x c = false -> within m x g = false).
  { intros x Fx Ox. destruct (within m x g) eqn:E; [| reflexivity]. rewrite (within_trans m x g c T Fx E Wgc) in Ox. discriminate. }
  assert (Cg : within m c g = false).
  { destruct (within m c g) eqn:E; [| reflexivity]. exfalso. apply Ngc. apply (within_antisym m g c T Fg Wgc E). }
  assert (Nt : forall x, found m x -> within m x g = false -> notin mA c x = notin m c x).
  { intros x Fx Ox. unfold notin. pose proof (again_within m g q key y st x c T TA Fg Ng Fx (or_intror Ox)) as E. fold mA in E. rewrite E. reflexivity. }
  assert (Pin : forall x, found m x -> notin m c x = true -> notin m g x = true).
  { intros x Fx Px. unfold notin in *. apply negb_true_iff in Px. rewrite (Out x Fx Px). reflexivity. }
  assert (Gin : notin mA c g = false).
  { unfold notin. pose proof (again_within m g q key y st g c T TA Fg Ng Fg (or_introl eq_refl)) as E. fold mA in E. rewrite E, Wgc. reflexivity. }
  assert (Bk : back_of mA c = back_of m c).
  { unfold back_of. rewrite Gx. rewrite find_filter_true; [reflexivity |]. intros e He Ee. apply same_path_true in Ee.
    unfold notin. rewrite Ee, Cg. reflexivity. }
  assert (Wc : forall e, In e (awaiting m) -> same_path (fst (fst e)) c = true -> found m (group_of (snd e)) /\ within m (group_of (snd e)) g = false).
  { intros [[a0 k0] t0] He Es. cbn [fst snd] in *. apply same_path_true in Es. subst a0.
    destruct (find_group m c) as [hc |] eqn:Ec; [| contradiction]. pose proof (Wp c k0 t0 hc He Ec) as Up0.
    pose proof (found_up m c T Fc) as Fu. unfold up_of in Fu. rewrite Ec in Fu.
    split; [rewrite Up0; exact Fu |]. rewrite Up0.
    destruct (within m (up hc) g) eqn:E; [| reflexivity]. exfalso.
    assert (Wcu : within m c (up hc) = true).
    { rewrite (within_step m c (up hc) T Fc Nc). unfold up_of. rewrite Ec, within_refl, orb_true_r. reflexivity. }
    rewrite (within_trans m c (up hc) g T Fc Wcu E) in Cg. discriminate. }
  assert (Wk : woken (awaiting mA) c r None = woken (awaiting m) c r None).
  { unfold woken. rewrite Gw, find_filter_true; [reflexivity |]. intros e He Es. destruct (Wc e He Es) as [Fe Oe].
    unfold notin. rewrite Oe, orb_true_r. reflexivity. }
  assert (Fl : forall (B : Type) (l : list B) (f : B -> list nat), (forall x, In x l -> found m (f x)) ->
                 filter (fun x => notin mA c (f x)) (filter (fun x => notin m g (f x)) l) = filter (fun x => notin m c (f x)) l).
  { intros B l f Hf. rewrite filter_filter_and. apply filter_ext_in. intros x Hx.
    destruct (notin m g (f x)) eqn:E; simpl.
    - unfold notin in E. apply negb_true_iff in E. apply (Nt _ (Hf x Hx) E).
    - destruct (notin m c (f x)) eqn:E2; [| reflexivity]. rewrite (Pin _ (Hf x Hx) E2) in E. discriminate. }
  assert (Ng' : groups (ended mA c w r) = groups (ended m c w r)).
  { rewrite Dg, Eg, Bk, Gg. cbn [filter gid]. rewrite Gin. f_equal. apply (Fl _ (groups m) gid). intros h Hh. apply (group_found m h Nm Hh). }
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite Dt, Et, Bk, Wk, Gt. cbn [filter group_of begun_task]. rewrite Gin. f_equal. f_equal.
    rewrite (Fl _ (tasks m) group_of) by (intros t Ht; apply (tasks_in m t W Ht)). apply Permutation_refl.
  - rewrite Dw, Ew, Bk, Gw. unfold unwaited. rewrite !filter_app. apply Permutation_app_head.
    rewrite !filter_filter_and. apply Permutation_refl'. apply filter_ext_in. intros e He.
    destruct (same_path (fst (fst e)) c) eqn:Ec; simpl; [rewrite !andb_false_r; reflexivity |].
    rewrite !andb_true_r. destruct (notin m c (group_of (snd e))) eqn:E2.
    + pose proof (Wl e He) as Fa. destruct e as [[a0 k0] t0]. cbn [fst snd] in *.
      destruct (find_group m a0) as [ha |] eqn:Ea; [| contradiction]. pose proof (Wp a0 k0 t0 ha He Ea) as Up0.
      assert (Ft : found m (group_of t0)) by (rewrite Up0; pose proof (found_up m a0 T ltac:(unfold found; rewrite Ea; discriminate)) as F0; unfold up_of in F0; rewrite Ea in F0; exact F0).
      rewrite (Pin _ Ft E2), orb_true_r. simpl. unfold notin in *. apply negb_true_iff in E2.
      rewrite (Nt _ Ft (Out _ Ft E2)). unfold notin. rewrite E2. reflexivity.
    + destruct (same_path (fst (fst e)) g || notin m g (group_of (snd e))) eqn:E3; simpl; [| reflexivity].
      pose proof (Wl e He) as Fa. destruct e as [[a0 k0] t0]. cbn [fst snd] in *.
      destruct (find_group m a0) as [ha |] eqn:Ea; [| contradiction]. pose proof (Wp a0 k0 t0 ha He Ea) as Up0.
      assert (Ft : found m (group_of t0)) by (rewrite Up0; pose proof (found_up m a0 T ltac:(unfold found; rewrite Ea; discriminate)) as F0; unfold up_of in F0; rewrite Ea in F0; exact F0).
      destruct (within m (group_of t0) g) eqn:Og.
      * exfalso. unfold notin in E3. rewrite Og in E3. simpl in E3. rewrite orb_false_r in E3. apply same_path_true in E3. subst a0.
        rewrite Up0 in Og. pose proof (up_not_within m g T Fg Ng) as U0. unfold up_of in U0. rewrite Ea in U0. congruence.
      * rewrite (Nt _ Ft Og). exact E2.
  - rewrite Di, Ei, Bk, Gi. apply Permutation_app_head.
    pose proof (Fl _ (items m) (fun e => fst (fst e)) (fun e He => proj1 (proj2 G e He))) as E. cbn beta in E.
    apply Permutation_refl'. exact E.
  - rewrite Dx, Ex, Bk, Gx. apply up_to_app; [apply up_to_refl, aside_alike_refl |].
    rewrite (Fl _ (aside m) trial_of) by (intros e He; destruct (proj1 Al e He) as (h & Eh & _); unfold found; rewrite Eh; discriminate).
    apply up_to_refl, aside_alike_refl.
  - rewrite Dv, Ev. unfold dropped_verdicts. unfold kind_of.
    destruct (again_outside m g q key y st T TA Ng) as (Sm & _). fold mA in Sm. rewrite (Sm c Fc Cg). rewrite Gv. apply Permutation_refl.
  - intro x. unfold find_group. rewrite Ng'. apply opt_alike_refl.
Qed.

Lemma drop_absorbs_plan m g h p c w r :
  reached m -> reached (do_plan m g p) -> names_once (ended m c w r) -> names_once (ended (do_plan m g p) c w r) ->
  find_group m g = Some h -> g <> [] -> plan_of m g h = Some p ->
  found m c -> c <> [] -> within m g c = true -> g <> c ->
  alike (ended (do_plan m g p) c w r) (ended m c w r).
Proof.
  intros R R2 N1 N4 Hg Ng Pl Fc Nc Wc Ngc.
  destruct (gctx m R) as (W & P & X & L & Tr & I & Rt & Sh).
  destruct (gctx _ R2) as (W2 & _).
  pose proof W as (T & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A & _).
  assert (Fg : found m g) by (unfold found; congruence).
  pose proof (plan_facts m g h p T Fg Pl) as Pf.
  destruct p as [i t b0 kk | j0 t | sa c' w' r' | v | q key y st | cf]; simpl in *.
  - destruct Pf as (Hi & _ & Gt & _).
    assert (Ft : found m (group_of t)) by (apply (tasks_in m t W); eapply nth_error_In; eassumption).
    assert (Wt : within m (group_of t) g = true) by (rewrite <- Gt; apply attempt_of_within).
    assert (Nt : group_of t <> []) by (apply X; eapply nth_error_In; eassumption).
    assert (Ntc : group_of t <> c).
    { intro E. rewrite E in Wt. apply Ngc. apply (within_antisym m g c T Fg Wc Wt). }
    apply (ended_absorbs_open m i t b0 kk c w r W W2 Sh); [exact N4 | exact N1 | exact Hi | exact Ft | exact Nt | exact Fc | exact Nc |
                                                          exact (within_trans m _ g c T Ft Wt Wc) | exact Ntc].
  - destruct Pf as (e & Ej0 & Et & Eg). rewrite <- Et.
    assert (Fe : found m (fst (fst e))) by (apply W; eapply nth_error_In; eassumption).
    assert (We : within m (fst (fst e)) c = true) by (apply (within_trans m _ g c T Fe); [rewrite <- Eg; apply attempt_of_within | exact Wc]).
    apply (ended_absorbs_choose m j0 e c w r A); [exact N1 | exact Ej0 | exact We |].
    rewrite <- (Sh e (nth_error_In _ _ Ej0)). exact We.
  - destruct Pf as [Cg Fc'].
    destruct (said_ended m sa c' w' r' A) as (_ & Eg & _).
    assert (Ne : names_once (ended m c' w' r')) by (unfold names_once; rewrite <- Eg; apply W2).
    assert (Wb : wf improve (ended m c' w' r')) by (apply (wf_unsaid _ (said (ended (with_said m sa) c' w' r'))); rewrite <- (ended_said_eq m sa c' w' r' A); exact W2).
    assert (Wc' : within m c' c = true) by (apply (within_trans m c' g c T Fc' Cg Wc)).
    assert (Nc' : c' <> c).
    { intros ->. apply Ngc. apply (within_antisym m g c T Fg Wc Cg). }
    assert (D : alike (ended (ended m c' w' r') c w r) (ended m c w r)).
    { apply (drop_absorbs_drop improve); [exact W | exact Wb | exact I | exact Fc | exact Fc' | exact Nc | exact Wc' | exact Nc' |].
      intros q Kq. unfold kind_of in Kq. destruct (find_group m c') as [hc |] eqn:Ec; [| discriminate].
      pose proof Ec as Ec'. apply find_group_some in Ec' as [Inc Gc].
      pose proof (reached_shaped improve final whole cells_of shape_of rule declare m R) as (_ & _ & X4).
      assert (Uc : up_of m c' = []) by (unfold up_of; rewrite Ec; apply (X4 hc q Inc Kq)).
      pose proof (within_up_of m c' c T Fc' Wc' Nc') as Wr. rewrite Uc in Wr.
      apply within_iff in Wr. rewrite chain_root in Wr by assumption. destruct Wr as [E | []]. apply Nc. symmetry. assumption. }
    eapply alike_trans'; [apply ended_alike'; [exact W2 | exact Ne | apply ended_unsaid; [exact A | exact Ne]] | exact D].
  - pose proof Hg as Hg'. apply find_group_some in Hg' as [Hin Gh].
    assert (Fu' : found m (up h)) by (destruct T as (_ & _ & Tu & _); apply (Tu h Hin); rewrite Gh; exact Ng).
    destruct (find_group m (up h)) as [hu |] eqn:Hu'; [| contradiction].
    apply (ended_absorbs_keep m g v h hu c w r W W2 Sh Pf Hg Ng Hu'); [exact N4 | exact N1 | exact Fc | exact Nc | exact Wc | exact Ngc].
  - apply (ended_absorbs_again m g q key y st c w r W W2 I Ng Fg Fc Nc Wc Ngc); [exact N4 | exact N1].
  - apply (ended_absorbs_freeze m g cf c w r W Fg Wc N4 N1).
Qed.

Lemma chose_alike' x x' j j' e :
  alike x x' -> nth_error (items x) j = Some e -> nth_error (items x') j' = Some e -> alike (chose x j e) (chose x' j' e).
Proof.
  intros H Hj Hj'. pose proof H as (A & B & C & D & E & F). unfold chose.
  split; [| split; [exact B | split; [exact C | split; [| split; [exact E | exact F]]]]].
  - cbn. apply perm_up_to. apply perm_skip. apply up_to_eq. exact A.
  - cbn. apply perm_up_to. eapply without_alike; [apply up_to_eq, D | exact Hj | exact Hj'].
Qed.

Lemma open_alike' x x' i i' t b k :
  names_once x -> names_once x' -> alike x x' -> nth_error (tasks x) i = Some t -> nth_error (tasks x') i' = Some t ->
  alike (attempted x i t b k Trial) (attempted x' i' t b k Trial).
Proof. intros N N' H Hi Hi'. eapply attempted_trial_alike; [split; [exact H | split; assumption] | exact Hi | exact Hi']. Qed.

Definition plan_rank p := match p with pOpen _ _ _ _ => 0 | pChoose _ _ => 1 | pEnd _ _ _ _ => 2 | pKeep _ => 3 | pAgain _ _ _ _ => 4 | pFreeze _ => 5 end.

Lemma up_found m g h : tree m -> find_group m g = Some h -> g <> [] -> exists hu, find_group m (up h) = Some hu.
Proof.
  intros T Hg Ng. pose proof Hg as Hg'. apply find_group_some in Hg' as [Hin Gh].
  assert (Fu : found m (up h)) by (destruct T as (_ & _ & Tu & _); apply (Tu h Hin); rewrite Gh; exact Ng).
  unfold found in Fu. destruct (find_group m (up h)) as [hu |]; [exists hu; reflexivity | contradiction].
Qed.

(* The home of an opener's group lies inside the home of its attempt. *)
Lemma home_attempt m kk g :
  tree m -> kind_of m [] = Root -> found m kk -> kk <> [] -> attempt_of m kk = g -> within m (home m kk) (home m g) = true.
Proof.
  intros T Rt Fk Nk Ea. unfold home at 1. destruct (kind_of m kk) eqn:Kk.
  5: { rewrite (attempt_of_cons m kk T Rt Fk Nk), Kk in Ea. subst g. unfold home. rewrite Kk. apply within_refl. }
  all: apply (within_trans m kk g (home m g) T Fk); [rewrite <- Ea; apply attempt_of_within | apply within_iff, home_in].
Qed.

(* Two groups with a step, apart: a group that is no round has its frame
   apart from the other's. *)
Lemma frames_apart_steps m g k :
  wf improve m -> still_beside_trials improve final whole cells_of shape_of rule declare m -> kind_of m [] = Root ->
  found m g -> found m k -> k <> [] -> group_step m k <> None -> no_round (kind_of m g) ->
  within m g k = false -> within m k g = false -> within m (frame_of m k) (frame_of m g) = false.
Proof.
  intros W Sb Rt Fg Fk Nk Sk Kg Ogk Okg. pose proof W as (T & _).
  destruct (within m (frame_of m k) (frame_of m g)) eqn:E; [| reflexivity]. exfalso.
  assert (WkF : within m k (frame_of m g) = true) by (apply (within_trans m k (frame_of m k) _ T Fk); [apply within_iff, frame_of_in | exact E]).
  pose proof (off_frame m g k W Sb Rt Fg Fk Nk Sk Okg Ogk) as O. unfold home in O.
  destruct (kind_of m g) eqn:Kg'; try contradiction;
    try (rewrite (frame_of_not_through m g T (through_root m Rt) Fg) in WkF by (unfold through; rewrite Kg'; reflexivity); congruence).
  congruence.
Qed.

Lemma group_step_some m g h p : settled m g = true -> find_group m g = Some h -> plan_of m g h = Some p -> group_step m g <> None.
Proof. intros S Hg Pl. rewrite group_step_plan, S, Hg, Pl. discriminate. Qed.

(* Two rounds, or a round and another step, apart: the pairs with a round
   started again. *)
Lemma again_open_alike m k q key y st ip tp bp kp ip1 :
  let mO := attempted m ip tp bp kp Trial in let mA := again m k q key y st in
  wf improve m -> wf improve mO -> wf improve mA -> tries m -> tries mA -> kind_of m [] = Root ->
  k <> [] -> found m k -> group_of tp <> [] -> nth_error (tasks m) ip = Some tp -> nth_error (tasks mA) ip1 = Some tp ->
  within m (group_of tp) k = false -> within m k (group_of tp) = false -> within m k (home m (group_of tp)) = false ->
  names_once (again mO k q key y st) -> names_once (attempted mA ip1 tp bp kp Trial) ->
  alike (again mO k q key y st) (attempted mA ip1 tp bp kp Trial).
Proof.
  intros mO mA W WO WA Tr TrA Rt Nk Fk Ng Hip Hip1 Opk Okp OkH NL NR.
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _).
  pose proof WO as (TO & NmO & _). pose proof WA as (TA & NmA & _).
  set (g := group_of tp) in *. set (n := advance (place_of tp)).
  assert (Fg : found m g) by (apply (tasks_in m tp W); eapply nth_error_In; eassumption).
  destruct (open_outside m ip tp bp kp T TO NmO Fg Ng) as (Sm & Ch & Fn). fold mO g n in Sm, Ch, Fn.
  assert (Fm : forall z, find_group mO z = if same_path n z then Some (Group n g Trial [] [] None [] []) else option_map (reup g n) (find_group m z))
    by (intro z; apply find_group_open).
  assert (Ow : forall x, found m x -> within mO x k = within m x k)
    by (intros x Fx; apply (open_within m ip tp bp kp x k T TO NmO Fg Ng Fk Fx)).
  assert (Nkn : k <> n) by (intro E; apply Fk; rewrite E; exact Fn).
  assert (Nt : forall x, found m x -> notin mO k x = notin m k x) by (intros x Fx; unfold notin; rewrite (Ow x Fx); reflexivity).
  assert (Fn1 : found mO n) by (unfold found; rewrite Fm, same_path_refl; discriminate).
  assert (Nn : n <> []) by (unfold n; destruct (place_of tp); discriminate).
  assert (Wn : within mO n k = within m g k).
  { rewrite (within_step mO n k TO Fn1 Nn). unfold up_of. rewrite Fm, same_path_refl. cbn [up].
    destruct (same_path k n) eqn:E; [apply same_path_true in E; contradiction |]. simpl. apply Ow; assumption. }
  assert (Nnk : notin mO k n = true) by (unfold notin; rewrite Wn, Opk; reflexivity).
  assert (Ngk : notin m k g = true) by (unfold notin; rewrite Opk; reflexivity).
  assert (Ntg : forall x, found m x -> notin mO k (into g n x) = notin m k x).
  { intros x Fx. unfold into. destruct (same_path x g) eqn:E; [apply same_path_true in E; subst x; rewrite Nnk, Ngk; reflexivity | apply Nt; exact Fx]. }
  assert (Nkg : k <> g) by (intro E; rewrite E, within_refl in Okp; discriminate).
  assert (Uk : up_of m k <> g).
  { intro E. apply not_true_iff_false in Okp. apply Okp. rewrite (within_step m k g T Fk Nk), E, within_refl, orb_true_r. reflexivity. }
  destruct (again_fields m k q key y st) as (At & Ag & Aw & Ai & Ax & Av). fold mA in At, Ag, Aw, Ai, Ax, Av.
  destruct (again_fields mO k q key y st) as (Lt & Lg & Lw & Li & Lx & Lv).
  destruct (open_fields m ip tp bp kp) as (Ot & Og & Ow' & Oi & _ & Ov). fold g n mO in Ot, Og, Ow', Oi, Ov.
  destruct (open_fields mA ip1 tp bp kp) as (Rt' & Rg & Rw & Ri & _ & Rv). fold g n in Rt', Rg, Rw, Ri, Rv.
  assert (Bk : rehome_task g n (begun_task k key y st) = begun_task k key y st) by (apply rehome_task_same; exact Nkg).
  apply alike_by_find; [exact NL | exact NR | | | | | |].
  - rewrite Lt, Ot, Rt', At. cbn [filter]. unfold opened_task at 1. cbn [group_of]. fold n. rewrite Nnk.
    rewrite filter_map_swap.
    rewrite (filter_ext_in (fun x => notin mO k (group_of (rehome_task g n x))) (fun x => notin m k (group_of x))).
    2: { intros x Hx. unfold rehome_task. cbn [group_of moved]. apply Ntg. apply (tasks_in m x W). eapply in_without_in. exact Hx. }
    assert (P1 : Permutation (without ip1 (begun_task k key y st :: filter (fun x => notin m k (group_of x)) (tasks m)))
                             (begun_task k key y st :: filter (fun x => notin m k (group_of x)) (without ip (tasks m)))).
    { rewrite <- At. apply (without_of_perm _ _ ip1 tp Hip1). rewrite At.
      pose proof (without_perm _ _ _ Hip) as P. apply (Permutation_filter (fun x => notin m k (group_of x))) in P. simpl in P.
      fold g in P. rewrite Ngk in P. eapply Permutation_trans; [apply perm_skip, P | apply perm_swap]. }
    eapply Permutation_trans; [| apply perm_skip, Permutation_map, Permutation_sym, P1]. cbn [map]. rewrite Bk. apply perm_swap.
  - rewrite Lw, Ow', Rw, Aw. cbn [filter].
    replace (same_path (fst (fst (trial_waiter tp kp))) k || notin mO k (group_of (snd (trial_waiter tp kp)))) with true.
    2: { unfold trial_waiter. cbn. fold g. rewrite (Nt g Fg), Ngk, orb_true_r. reflexivity. }
    rewrite filter_map_swap. apply Permutation_refl'. f_equal. f_equal. apply filter_ext_in. intros [[a0 k0] w0] He.
    unfold rehome_waiter, rehome_task. cbn. rewrite Ntg; [reflexivity |]. apply (waiter_found m ((a0, k0), w0) T Wl Wp He).
  - rewrite Li, Oi, Ri, Ai. rewrite filter_map_swap. apply Permutation_refl'. f_equal. apply filter_ext_in. intros [[a0 s0] w0] He.
    unfold rehome_item. cbn. apply Ntg. destruct G as [_ Gi]. apply (proj1 (Gi _ He)).
  - rewrite Lx. unfold mA. rewrite (open_aside (again m k q key y st) ip1 tp bp kp). fold mA. unfold mO. rewrite (open_aside m ip tp bp kp). fold mO n. rewrite Ax.
    cbn [filter trial_of]. rewrite Nnk.
    match goal with |- up_to _ (_ :: filter ?p (aside m)) _ => rewrite (filter_ext_in p (fun e => notin m k (trial_of e))) end.
    2: { intros e He. apply Nt. destruct (proj1 Al e He) as (h & Eh & _). unfold found. rewrite Eh. discriminate. }
    eexists; split; [apply Permutation_refl |]. constructor; [constructor; apply (saved_alike_sym whole cells_of shape_of rule declare), (saved_kept m mA ip ip1 tp W WA Rt Fg) |].
    all: first [exact Hip | exact Hip1 | apply forall2_refl_in; intros; apply aside_alike_refl |
                apply (kept_again m k q key y st g W WA Tr TrA Fg Fk Nk Okp Opk OkH)].
  - rewrite Lv, Ov, Rv, Av. apply Permutation_refl.
  - intro z. rewrite find_again, Fm. unfold mA. rewrite find_group_open, find_again. fold mA g n.
    destruct (same_path z k) eqn:Ezk.
    + apply same_path_true in Ezk. subst z. destruct (same_path n k) eqn:E; [apply same_path_true in E; symmetry in E; contradiction |].
      cbn [option_map]. rewrite reup_same by (cbn [up]; exact Uk).
      assert (Uo : up_of mO k = up_of m k) by (unfold up_of; rewrite (Sm k Fk Okp); reflexivity). rewrite Uo. apply opt_alike_refl.
    + destruct (same_path n z) eqn:Enz.
      * apply same_path_true in Enz. subst z. rewrite Wn, Opk. apply opt_alike_refl.
      * destruct (find_group m z) as [hz |] eqn:Ez.
        -- assert (Fz : found m z) by (unfold found; rewrite Ez; discriminate). rewrite (Ow z Fz).
           destruct (within m z k); [exact Logic.I | apply opt_alike_refl].
        -- destruct (within mO z k), (within m z k); exact Logic.I.
Qed.

Lemma again_choose_alike m k q key y st jp (e : item) jp1 :
  let mA := again m k q key y st in
  k <> [] -> nth_error (items m) jp = Some e -> nth_error (items mA) jp1 = Some e ->
  within m (fst (fst e)) k = false -> fst (fst e) = group_of (snd e) ->
  names_once (again (chose m jp e) k q key y st) -> names_once (chose mA jp1 e) ->
  alike (again (chose m jp e) k q key y st) (chose mA jp1 e).
Proof.
  intros mA Nk Hj Hj1 Oe Ee NA NB.
  destruct (again_fields m k q key y st) as (At & Ag & Aw & Ai & Ax & Av). fold mA in At, Ag, Aw, Ai, Ax, Av.
  destruct (again_fields (chose m jp e) k q key y st) as (Ct & Cg & Cw & Ci & Cx & Cv).
  assert (Nt : forall x, notin (chose m jp e) k x = notin m k x) by (intro x; apply notin_same_groups; reflexivity).
  assert (Pe : notin m k (fst (fst e)) = true) by (unfold notin; rewrite Oe; reflexivity).
  assert (Uo : up_of (chose m jp e) k = up_of m k) by reflexivity.
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite Ct. change (tasks (chose mA jp1 e)) with (snd e :: tasks mA). rewrite At.
    change (tasks (chose m jp e)) with (snd e :: tasks m). cbn [filter]. rewrite Nt, <- Ee, Pe.
    rewrite (filter_ext (fun t => notin (chose m jp e) k (group_of t)) (fun t => notin m k (group_of t))) by (intro; apply Nt).
    apply perm_swap.
  - rewrite Cw. change (awaiting (chose mA jp1 e)) with (awaiting mA). rewrite Aw. change (awaiting (chose m jp e)) with (awaiting m).
    rewrite (filter_ext (fun e0 => same_path (fst (fst e0)) k || notin (chose m jp e) k (group_of (snd e0)))
                        (fun e0 => same_path (fst (fst e0)) k || notin m k (group_of (snd e0)))) by (intro; rewrite Nt; reflexivity).
    apply Permutation_refl.
  - rewrite Ci. change (items (chose mA jp1 e)) with (without jp1 (items mA)). change (items (chose m jp e)) with (without jp (items m)).
    rewrite (filter_ext (fun e0 => notin (chose m jp e) k (fst (fst e0))) (fun e0 => notin m k (fst (fst e0)))) by (intro; apply Nt).
    apply Permutation_sym. apply (without_of_perm _ _ jp1 e Hj1). rewrite Ai.
    pose proof (without_perm _ _ _ Hj) as P. apply (Permutation_filter (fun e0 => notin m k (fst (fst e0)))) in P. simpl in P. rewrite Pe in P. exact P.
  - rewrite Cx. change (aside (chose mA jp1 e)) with (aside mA). rewrite Ax. change (aside (chose m jp e)) with (aside m).
    rewrite (filter_ext (fun e0 => notin (chose m jp e) k (trial_of e0)) (fun e0 => notin m k (trial_of e0))) by (intro; apply Nt).
    apply up_to_refl, aside_alike_refl.
  - rewrite Cv. change (verdicts (chose mA jp1 e)) with (verdicts mA). rewrite Av. apply Permutation_refl.
  - intro x. unfold find_group at 1 2. rewrite Cg. change (groups (chose mA jp1 e)) with (groups mA). rewrite Ag, Uo.
    change (groups (chose m jp e)) with (groups m).
    rewrite (filter_ext (fun h => notin (chose m jp e) k (gid h)) (fun h => notin m k (gid h))) by (intro; apply Nt).
    apply opt_alike_refl.
Qed.

(* A round started again reads nothing of the log. *)
Lemma again_said x s g q key y st :
  let a := again (with_said x s) g q key y st in let b := again x g q key y st in
  tasks a = tasks b /\ groups a = groups b /\ awaiting a = awaiting b /\ items a = items b /\ aside a = aside b /\ verdicts a = verdicts b.
Proof.
  intros a b. destruct (again_fields (with_said x s) g q key y st) as (At & Ag & Aw & Ai & Ax & Av).
  destruct (again_fields x g q key y st) as (Bt & Bg & Bw & Bi & Bx & Bv). fold a in At, Ag, Aw, Ai, Ax, Av. fold b in Bt, Bg, Bw, Bi, Bx, Bv.
  rewrite At, Ag, Aw, Ai, Ax, Av, Bt, Bg, Bw, Bi, Bx, Bv. unfold notin. cbn [tasks groups awaiting items aside verdicts with_said].
  repeat split; first [reflexivity | apply filter_ext; intro; rewrite said_within; reflexivity | f_equal; apply filter_ext; intro; rewrite said_within; reflexivity].
Qed.

Lemma again_end_plan_alike m k q key y st sa c w r sa1 :
  let mA := again m k q key y st in
  wf improve m -> wf improve mA -> wf improve (ended (with_said m sa) c w r) -> gives_back_inside m -> k <> [] -> found m k -> found m c -> c <> [] ->
  within m k c = false -> within m c k = false ->
  names_once (again (ended (with_said m sa) c w r) k q key y st) -> names_once (ended (with_said mA sa1) c w r) ->
  alike (again (ended (with_said m sa) c w r) k q key y st) (ended (with_said mA sa1) c w r).
Proof.
  intros mA W WA WE' I Nk Fk Fc Nc Okc Ock NL NR.
  pose proof W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A & _).
  pose proof WA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AA & _).
  pose proof (ended_said_eq m sa c w r A) as Es.
  set (S := said (ended (with_said m sa) c w r)) in Es.
  assert (WE : wf improve (ended m c w r)) by (apply (wf_unsaid _ S); rewrite <- Es; exact WE').
  destruct (said_ended mA sa1 c w r AA) as (_ & Eg1 & _).
  assert (NR' : names_once (ended mA c w r)) by (unfold names_once; rewrite <- Eg1; exact NR).
  rewrite Es in NL |- *. destruct (again_said (ended m c w r) S k q key y st) as (Et & Eg & Ew & Ei & Ex & Ev).
  assert (NL' : names_once (again (ended m c w r) k q key y st)) by (unfold names_once; rewrite <- Eg; exact NL).
  eapply alike_trans'; [apply (alike_fields _ (again (ended m c w r) k q key y st)); assumption |].
  eapply alike_trans'; [apply (again_ended_alike m k q key y st c w r W WA WE I Nk Fk Fc Nc Okc Ock NL' NR') |].
  apply alike_sym'. apply ended_unsaid; [exact AA | exact NR'].
Qed.

(* A round started again beside a group kept, a trial or a round, the
   kept group not inside it: the tasks that stay after the start are the
   new start and those outside the round. *)
Lemma again_kept_as m k q key y st K K' g hg hu v a ts ts' :
  let mA := again m k q key y st in
  wf improve m -> tree mA -> k <> [] -> found m k ->
  find_group m g = Some hg -> g <> [] -> find_group m (up hg) = Some hu ->
  within m g k = false -> k <> g ->
  kept_as m K g hg hu v a ts -> kept_as mA K' g hg hu v a ts' ->
  (forall x, found m x -> x <> g -> within K x k = within m x k) -> (forall x, In x ts -> found m (group_of x)) ->
  Permutation ts' (begun_task k key y st :: filter (fun x => notin m k (group_of x)) ts) ->
  names_once (again K k q key y st) -> names_once K' ->
  alike (again K k q key y st) K'.
Proof.
  intros mA W TA Nk Fk Hg Ng Hu Ogk Nkg KA KB Wi Fts Pts NL NR.
  pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _).
  set (u0 := up hg) in *.
  pose proof Hg as Hg'. apply find_group_some in Hg' as [Ing Gg].
  assert (Fg : found m g) by (unfold found; congruence).
  assert (Eu : up_of m g = u0) by (unfold up_of; rewrite Hg; reflexivity).
  assert (Fu : found m u0) by (unfold found; congruence).
  assert (Ouk : within m u0 k = false) by (rewrite <- Eu; apply up_outside; assumption).
  assert (Nug : u0 <> g).
  { intro E. pose proof (up_not_within m g T Fg Ng) as Nw. rewrite Eu, E, within_refl in Nw. discriminate. }
  assert (Nku : k <> u0) by (intro E; rewrite <- E, within_refl in Ouk; discriminate).
  destruct KA as (Kt & Kw & Ki & Kx & Kv & L & FL & Kf).
  destruct KB as (Rt & Rw & Ri & Rx & Rv & L' & FL' & Rf).
  fold u0 in Kt, Kw, Ki, Kf, Rt, Rw, Ri, Rf.
  destruct (again_fields m k q key y st) as (At & Ag & Aw & Ai & Ax & Av). fold mA in At, Ag, Aw, Ai, Ax, Av.
  destruct (again_fields K k q key y st) as (Lt & Lg & Lw & Li & Lx & Lv).
  assert (Nt : forall x, found m x -> x <> g -> notin K k x = notin m k x) by (intros x Fx Nx; unfold notin; rewrite (Wi x Fx Nx); reflexivity).
  assert (Nu' : notin K k u0 = true) by (rewrite (Nt _ Fu Nug); unfold notin; rewrite Ouk; reflexivity).
  assert (Ng' : notin m k g = true) by (unfold notin; rewrite Ogk; reflexivity).
  assert (Ntk : forall z, found m z -> notin K k (into g u0 z) = notin m k z).
  { intros z Fz. unfold into. destruct (same_path z g) eqn:E; [apply same_path_true in E; subst z; rewrite Nu', Ng'; reflexivity |].
    apply Nt; [exact Fz |]. intro E'. rewrite E', same_path_refl in E. discriminate. }
  assert (Wk : woken (awaiting mA) g (Ok v) a = woken (awaiting m) g (Ok v) a).
  { unfold woken. rewrite Aw, find_filter_true; [reflexivity |]. intros e He Es. apply orb_true_iff. right.
    unfold notin. rewrite (waiter_up m e g Wp He (proj1 (same_path_true _ _) Es) Fg), Eu, Ouk. reflexivity. }
  assert (Bk : rehome_task g u0 (begun_task k key y st) = begun_task k key y st) by (apply rehome_task_same; exact Nkg).
  apply alike_by_find; [exact NL | exact NR | | | | | |].
  - rewrite Lt, Kt, Rt, Wk. rewrite filter_app.
    rewrite (filter_none_true _ (woken _ _ _ _)).
    2: { intros x0 Hx. rewrite (woken_group m g (Ok v) a x0 Wp Hx Fg), Eu. exact Nu'. }
    rewrite filter_map_swap.
    rewrite (filter_ext_in (fun x0 => notin K k (group_of (rehome_task g u0 x0))) (fun x0 => notin m k (group_of x0))).
    2: { intros x0 Hx. unfold rehome_task. cbn [group_of moved]. apply Ntk, Fts, Hx. }
    eapply Permutation_trans; [| apply Permutation_app_head, Permutation_map, Permutation_sym, Pts].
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
      cbn [option_map].
      assert (Uo : up_of K k = into g u0 (up_of m k)).
      { unfold up_of at 1. rewrite Kf, E1, E2. unfold up_of. destruct (find_group m k) as [hk |] eqn:Hk; [reflexivity | contradiction]. }
      unfold reup. cbn [gid up kind layer made main ends]. rewrite Uo. apply opt_alike_refl.
    + destruct (same_path z g) eqn:Ezg; [destruct (within K z k); exact Logic.I |].
      destruct (same_path z u0) eqn:Ezu.
      * apply same_path_true in Ezu. subst z. unfold notin in Nu'. apply negb_true_iff in Nu'. rewrite Nu'.
        cbn. unfold group_alike, layer_alike. simpl. repeat split; try reflexivity; try tauto. intro f. rewrite FL, FL'. reflexivity.
      * destruct (find_group m z) as [hz |] eqn:Ez.
        -- assert (Fz : found m z) by (unfold found; rewrite Ez; discriminate).
           assert (Nzg : z <> g) by (intro E; rewrite E, same_path_refl in Ezg; discriminate).
           assert (Ez' : within K z k = within m z k) by (pose proof (Nt z Fz Nzg) as E; unfold notin in E; destruct (within K z k), (within m z k); simpl in E; congruence). rewrite Ez'.
           destruct (within m z k); [exact Logic.I | apply opt_alike_refl].
        -- destruct (within K z k), (within m z k); exact Logic.I.
Qed.

Lemma again_keep_alike m k q key y st g v hg hu :
  let mA := again m k q key y st in let mK := keep m g v in
  wf improve m -> wf improve mA -> wf improve mK -> k <> [] -> found m k -> no_round (kind hg) ->
  find_group m g = Some hg -> g <> [] -> find_group m (up hg) = Some hu ->
  within m g k = false -> within m k g = false ->
  names_once (again mK k q key y st) -> names_once (keep mA g v) ->
  alike (again mK k q key y st) (keep mA g v).
Proof.
  intros mA mK W WA WK Nk Fk U Hg Ng Hu Ogk Okg NL NR.
  pose proof W as (T & _). pose proof WA as (TA & _). pose proof WK as (TK & _).
  pose proof (wf_keepable m W) as Kp. pose proof (wf_keepable mA WA) as KpA.
  assert (Fg : found m g) by (unfold found; rewrite Hg; discriminate).
  assert (Ouk : within m (up hg) k = false) by (replace (up hg) with (up_of m g) by (unfold up_of; rewrite Hg; reflexivity); apply up_outside; assumption).
  assert (Nkg : k <> g) by (intro E; rewrite E, within_refl in Okg; discriminate).
  destruct (again_outside m k q key y st T TA Nk) as (Sm & _). fold mA in Sm.
  assert (HgA : find_group mA g = Some hg) by (rewrite Sm; assumption).
  assert (HuA : find_group mA (up hg) = Some hu) by (rewrite Sm; [assumption | unfold found; rewrite Hu; discriminate | exact Ouk]).
  apply (again_kept_as m k q key y st mK (keep mA g v) g hg hu v (keep_at hg) (tasks m) (tasks mA) W TA Nk Fk Hg Ng Hu Ogk ltac:(intro E; rewrite E, within_refl in Okg; discriminate)
           (keep_fields m g v hg hu Kp U Hg Ng Hu) (keep_fields mA g v hg hu KpA U HgA Ng HuA));
    [intros x Fx Nx; apply (keep_within m g v hg hu k Kp U TK Hg Ng Hu Fk Nkg x Fx Nx) | intros x Hx; apply (tasks_in m x W Hx) |
     apply Permutation_refl'; exact (proj1 (again_fields m k q key y st)) | exact NL | exact NR].
Qed.

Lemma again_again_alike m g q key y st k q' key' y' st' :
  wf improve m -> wf improve (again m g q key y st) -> wf improve (again m k q' key' y' st') -> g <> [] -> k <> [] ->
  found m g -> found m k -> within m g k = false -> within m k g = false ->
  names_once (again (again m g q key y st) k q' key' y' st') -> names_once (again (again m k q' key' y' st') g q key y st) ->
  alike (again (again m g q key y st) k q' key' y' st') (again (again m k q' key' y' st') g q key y st).
Proof.
  intros W Wg Wk Ng Nk Fg Fk Ogk Okg NA NB. pose proof W as (T & Nm & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & _).
  pose proof Wg as (Tg & _). pose proof Wk as (Tk & _).
  set (mg := again m g q key y st) in *. set (mk := again m k q' key' y' st') in *.
  assert (Gk : g <> k) by (intro E; rewrite E, within_refl in Ogk; discriminate).
  (* reading [k] around a group of [m] not inside [g], after [g] started again, is as before *)
  assert (Tg' : forall x, found m x -> within m x g = false -> notin mg k x = notin m k x)
    by (intros x Fx Ox; unfold notin; pose proof (again_within m g q key y st x k T Tg Fg Ng Fx (or_intror Ox)) as E; fold mg in E; rewrite E; reflexivity).
  assert (Tk' : forall x, found m x -> within m x k = false -> notin mk g x = notin m g x)
    by (intros x Fx Ox; unfold notin; pose proof (again_within m k q' key' y' st' x g T Tk Fk Nk Fx (or_intror Ox)) as E; fold mk in E; rewrite E; reflexivity).
  assert (Gin : notin mg k g = true)
    by (unfold notin; pose proof (again_within m g q key y st g k T Tg Fg Ng Fg (or_introl eq_refl)) as E; fold mg in E; rewrite E, Ogk; reflexivity).
  assert (Kin : notin mk g k = true)
    by (unfold notin; pose proof (again_within m k q' key' y' st' k g T Tk Fk Nk Fk (or_introl eq_refl)) as E; fold mk in E; rewrite E, Okg; reflexivity).
  destruct (again_fields m g q key y st) as (Gt & Gg & Gw & Gi & Gx & Gv). fold mg in Gt, Gg, Gw, Gi, Gx, Gv.
  destruct (again_fields m k q' key' y' st') as (Kt & Kg & Kw & Ki & Kx & Kv). fold mk in Kt, Kg, Kw, Ki, Kx, Kv.
  destruct (again_fields mg k q' key' y' st') as (At & Ag & Aw & Ai & Ax & Av).
  destruct (again_fields mk g q key y st) as (Bt & Bg & Bw & Bi & Bx & Bv).
  assert (Uk : up_of mg k = up_of m k).
  { unfold up_of. destruct (again_outside m g q key y st T Tg Ng) as (Sm & _). fold mg in Sm. rewrite (Sm k Fk Okg). reflexivity. }
  assert (Ug : up_of mk g = up_of m g).
  { unfold up_of. destruct (again_outside m k q' key' y' st' T Tk Nk) as (Sm & _). fold mk in Sm. rewrite (Sm g Fg Ogk). reflexivity. }
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite At, Bt, Gt, Kt. cbn [filter group_of begun_task]. rewrite Gin, Kin.
    rewrite (filter_ext_in (fun t => notin mg k (group_of t)) (fun t => notin m k (group_of t)) (filter _ (tasks m)))
      by (intros t Ht; apply filter_In in Ht as [Ht Ot]; unfold notin in Ot; apply negb_true_iff in Ot; apply (Tg' _ (tasks_in m t W Ht) Ot)).
    rewrite (filter_ext_in (fun t => notin mk g (group_of t)) (fun t => notin m g (group_of t)) (filter _ (tasks m)))
      by (intros t Ht; apply filter_In in Ht as [Ht Ot]; unfold notin in Ot; apply negb_true_iff in Ot; apply (Tk' _ (tasks_in m t W Ht) Ot)).
    rewrite filter_comm2. apply perm_swap.
  - assert (WO : forall x, In x (awaiting m) -> forall c, (same_path (fst (fst x)) c || notin m c (group_of (snd x))) = true ->
                 found m c -> c <> [] -> found m (group_of (snd x)) /\ within m (group_of (snd x)) c = false).
    { intros [[a0 k0] t0] He c Pe Fc Nc. cbn [fst snd] in *. pose proof (Wl _ He) as Fa. cbn [fst] in Fa.
      destruct (find_group m a0) as [ha |] eqn:Ea; [| contradiction]. pose proof (Wp a0 k0 t0 ha He Ea) as Up0.
      assert (Fu : found m (group_of t0)) by (rewrite Up0; pose proof (found_up m a0 T ltac:(unfold found; rewrite Ea; discriminate)) as F0; unfold up_of in F0; rewrite Ea in F0; exact F0).
      split; [exact Fu |]. destruct (same_path a0 c) eqn:Es.
      - apply same_path_true in Es. subst a0. rewrite Up0. pose proof (up_not_within m c T Fc Nc) as U0. unfold up_of in U0. rewrite Ea in U0. exact U0.
      - simpl in Pe. unfold notin in Pe. apply negb_true_iff in Pe. exact Pe. }
    rewrite Aw, Bw, Gw, Kw.
    rewrite (filter_ext_in (fun e => same_path (fst (fst e)) k || notin mg k (group_of (snd e))) (fun e => same_path (fst (fst e)) k || notin m k (group_of (snd e))))
      by (intros e He; apply filter_In in He as [He Pe]; destruct (WO e He g Pe Fg Ng) as [Fe Oe]; rewrite (Tg' _ Fe Oe); reflexivity).
    rewrite (filter_ext_in (fun e => same_path (fst (fst e)) g || notin mk g (group_of (snd e))) (fun e => same_path (fst (fst e)) g || notin m g (group_of (snd e))))
      by (intros e He; apply filter_In in He as [He Pe]; destruct (WO e He k Pe Fk Nk) as [Fe Oe]; rewrite (Tk' _ Fe Oe); reflexivity).
    rewrite filter_comm2. apply Permutation_refl.
  - rewrite Ai, Bi, Gi, Ki.
    rewrite (filter_ext_in (fun e => notin mg k (fst (fst e))) (fun e => notin m k (fst (fst e))))
      by (intros e He; apply filter_In in He as [He Pe]; unfold notin in Pe; apply negb_true_iff in Pe; apply (Tg' _ (proj1 (proj2 G e He)) Pe)).
    rewrite (filter_ext_in (fun e => notin mk g (fst (fst e))) (fun e => notin m g (fst (fst e))))
      by (intros e He; apply filter_In in He as [He Pe]; unfold notin in Pe; apply negb_true_iff in Pe; apply (Tk' _ (proj1 (proj2 G e He)) Pe)).
    rewrite filter_comm2. apply Permutation_refl.
  - assert (Fa : forall e, In e (aside m) -> found m (trial_of e))
      by (intros e He; destruct (proj1 Al e He) as (h & Eh & _); unfold found; rewrite Eh; discriminate).
    rewrite Ax, Bx, Gx, Kx.
    rewrite (filter_ext_in (fun e => notin mg k (trial_of e)) (fun e => notin m k (trial_of e)))
      by (intros e He; apply filter_In in He as [He Pe]; unfold notin in Pe; apply negb_true_iff in Pe; apply (Tg' _ (Fa e He) Pe)).
    rewrite (filter_ext_in (fun e => notin mk g (trial_of e)) (fun e => notin m g (trial_of e)))
      by (intros e He; apply filter_In in He as [He Pe]; unfold notin in Pe; apply negb_true_iff in Pe; apply (Tk' _ (Fa e He) Pe)).
    rewrite filter_comm2. apply up_to_refl, aside_alike_refl.
  - rewrite Av, Bv, Gv, Kv. apply Permutation_refl.
  - intro x. unfold find_group.
    assert (P0 : Permutation (groups (again mg k q' key' y' st')) (groups (again mk g q key y st))).
    { rewrite Ag, Bg, Gg, Kg, Uk, Ug. cbn [filter gid]. rewrite Gin, Kin.
      rewrite (filter_ext_in (fun h => notin mg k (gid h)) (fun h => notin m k (gid h)))
        by (intros h Hh; apply filter_In in Hh as [Hh Ph]; unfold notin in Ph; apply negb_true_iff in Ph; apply (Tg' _ (group_found m h Nm Hh) Ph)).
      rewrite (filter_ext_in (fun h => notin mk g (gid h)) (fun h => notin m g (gid h)))
        by (intros h Hh; apply filter_In in Hh as [Hh Ph]; unfold notin in Ph; apply negb_true_iff in Ph; apply (Tk' _ (group_found m h Nm Hh) Ph)).
      rewrite filter_comm2. apply perm_swap. }
    rewrite (find_perm_names _ _ x NA P0). apply opt_alike_refl.
Qed.

(* The fifteen pairs with the first plan no later in rank than the second;
   the other ten are these the other way round. *)
(* A group with a step, apart from a trial with a step: its home is
   outside the trial's frame, where nothing beside the trial steps. *)
Lemma home_off_trial_frame m g k :
  wf improve m -> still_beside_trials improve final whole cells_of shape_of rule declare m -> kind_of m [] = Root ->
  found m g -> g <> [] -> kind_of m g = Trial -> found m k -> k <> [] -> group_step m k <> None ->
  within m g k = false -> within m k g = false -> within m (home m k) (frame_of m g) = false.
Proof.
  intros W Sb Rt Fg Ng Kg Fk Nk Sk Ogk Okg. pose proof W as (T & _).
  destruct (within m (home m k) (frame_of m g)) eqn:E; [| reflexivity]. exfalso.
  assert (WkF : within m k (frame_of m g) = true) by (apply (within_trans m k (home m k) _ T Fk); [apply within_iff, home_in | exact E]).
  destruct (find_group m g) as [hg |] eqn:Eg; [| contradiction]. pose proof Eg as Eg'. apply find_group_some in Eg' as [Hin Gg].
  assert (Kh : kind hg = Trial) by (unfold kind_of in Kg; rewrite Eg in Kg; exact Kg).
  destruct (within m k (up hg)) eqn:Wu.
  - destruct (list_eq_dec Nat.eq_dec k (up hg)) as [Eq | Neq].
    + rewrite (within_step m g k T Fg Ng) in Ogk. unfold up_of in Ogk. rewrite Eg, <- Eq, within_refl, orb_true_r in Ogk. discriminate.
    + rewrite <- Gg, (inside_trial_up m hg k W Hin Kh Fk Wu Neq) in Okg. discriminate.
  - destruct (Sb hg Hin Kh) as [_ Bg]. destruct (find_group m k) as [hk |] eqn:Ek; [| contradiction].
    pose proof Ek as Ek'. apply find_group_some in Ek' as [Ink Gk].
    apply Sk. rewrite <- Gk. apply (Bg hk Ink); rewrite Gk; [exact Nk | rewrite Gg; exact WkF | exact Wu].
Qed.

(* A trial opened in a group apart from a freeze. *)
Lemma open_freeze_alike m i t b kk i1 k c h v :
  let mF := freeze improve whole m k c in let mO := attempted m i t b kk Trial in
  wf improve m -> wf improve mF -> wf improve mO -> kind_of m [] = Root ->
  find_group m k = Some h -> held_whole m k c = Some v -> held_whole mO k c = held_whole m k c ->
  nth_error (tasks m) i = Some t -> nth_error (tasks mF) i1 = Some t ->
  found m (group_of t) -> group_of t <> [] -> found m k -> k <> [] -> within m (group_of t) k = false -> within m k (group_of t) = false ->
  names_once (attempted mF i1 t b kk Trial) -> names_once (freeze improve whole mO k c) ->
  alike (attempted mF i1 t b kk Trial) (freeze improve whole mO k c).
Proof.
  intros mF mO W WF WO Rt Hk Hv Hd Hi Hi1 Fg Ng Fk Nk Ogk Okg NA NB.
  pose proof W as (T & Nm & _). pose proof WO as (TO & NmO & _).
  set (g := group_of t) in *. set (n := advance (place_of t)).
  destruct (open_outside m i t b kk T TO NmO Fg Ng) as (Sm & _ & Fn). fold mO g n in Sm, Fn.
  pose proof Hk as Hk'. apply find_group_some in Hk' as [Hin Gh].
  assert (Nkn : k <> n) by (intro E; apply Fk; rewrite E; exact Fn).
  assert (Uh : up h <> g).
  { intro E.
    rewrite (within_step m k g T Fk Nk) in Okg. unfold up_of in Okg. rewrite Hk, E, within_refl, orb_true_r in Okg. discriminate. }
  assert (HkO : find_group mO k = Some h) by (unfold mO; rewrite find_group_open; fold g n; rewrite (same_path_ne n k (fun E => Nkn (eq_sym E))), Hk; cbn [option_map]; rewrite reup_same by exact Uh; reflexivity).
  destruct (freeze_fields m k c h v Hk Hv) as (Ft & Fgr & _ & Fw & Fi & Fas & Fv). fold mF in Ft, Fgr, Fw, Fi, Fas, Fv.
  assert (HvO : held_whole mO k c = Some v) by (rewrite Hd; exact Hv). destruct (freeze_fields mO k c h v HkO HvO) as (Rt' & Rg & _ & Rw & Ri & Rx & Rv).
  destruct (open_fields mF i1 t b kk) as (At & Ag & Aw & Ai & _ & Av). fold g n in At, Ag, Aw, Ai, Av.
  destruct (open_fields m i t b kk) as (Bt & Bg & Bw & Bi & _ & Bv). fold g n mO in Bt, Bg, Bw, Bi, Bv.
  assert (WO' : forall x, found m x -> within mO x k = within m x k) by (intros x Fx; apply (open_within m i t b kk x k T TO NmO Fg Ng Fk Fx)).
  assert (Wn : within mO n k = false).
  { assert (Fn1 : found mO n) by (unfold found, mO; rewrite find_group_open, same_path_refl; discriminate).
    assert (Nn : n <> []) by (unfold n; destruct (place_of t); discriminate).
    rewrite (within_step mO n k TO Fn1 Nn). unfold up_of at 1. unfold mO. rewrite find_group_open, same_path_refl. cbn [up].
    rewrite (same_path_ne k n Nkn). simpl. fold mO g. rewrite (WO' g Fg). exact Ogk. }
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite At, Ft, Rt', Bt. cbn [map]. rewrite (answered_off mO k c v (opened_task t b) Wn). apply perm_skip.
    assert (Hi1' : nth_error (map (answered m k c v) (tasks m)) i1 = Some t) by (rewrite <- Ft; exact Hi1).
    eapply Permutation_trans; [apply Permutation_map, (map_without_perm _ (tasks m) i i1 t Hi (answered_off m k c v t Ogk) Hi1') |].
    rewrite !map_map. apply Permutation_refl'. apply map_ext_in. intros x Hx.
    unfold rehome_task. symmetry. rewrite answered_group. apply answered_moved.
    pose proof (tasks_in m x W (in_without_in _ _ _ Hx)) as Fx. unfold into.
    destruct (same_path (group_of x) g) eqn:E; [apply same_path_true in E; rewrite Wn, E; exact (eq_sym Ogk) | apply WO', Fx].
  - rewrite Aw, Fw, Rw, Bw. apply Permutation_refl.
  - rewrite Ai, Fi, Ri, Bi. apply Permutation_refl.
  - rewrite (open_aside mF i1 t b kk), Fas, Rx. unfold mO. rewrite (open_aside m i t b kk).
    apply up_to_app with (a := [_]) (a' := [_]); [| apply up_to_refl, aside_alike_refl].
    exists [Aside n (opened_saved mF i1 t)]. split; [apply Permutation_refl |]. constructor; [| constructor].
    constructor. apply (saved_kept m mF i i1 t W WF Rt Fg (kept_freeze m k c g W Fk Fg Okg Ogk) Hi Hi1).
  - rewrite Av, Fv, Rv, Bv. apply Permutation_refl.
  - intro x. rewrite find_group_open, Rg. unfold mO. rewrite find_group_open. fold g n. rewrite Fgr.
    destruct (same_path n x) eqn:Enx.
    + apply same_path_true in Enx. subst x. rewrite (same_path_ne k n Nkn). apply opt_alike_refl.
    + destruct (same_path k x) eqn:Ekx; [| apply opt_alike_refl].
      cbn [option_map]. rewrite (reup_same g n (froze h c v) Uh). apply opt_alike_refl.
Qed.

(* An item chosen in a group apart from a freeze. *)
Lemma choose_freeze_alike m j (e : item) j1 k c h v :
  find_group m k = Some h -> held_whole m k c = Some v ->
  nth_error (items m) j = Some e -> nth_error (items (freeze improve whole m k c)) j1 = Some e -> within m (group_of (snd e)) k = false ->
  names_once (chose (freeze improve whole m k c) j1 e) -> names_once (freeze improve whole (chose m j e) k c) ->
  alike (chose (freeze improve whole m k c) j1 e) (freeze improve whole (chose m j e) k c).
Proof.
  intros Hk Hv Hj Hj1 Oe NA NB.
  assert (HkC : find_group (chose m j e) k = Some h) by (unfold find_group; exact Hk).
  assert (HvC : held_whole (chose m j e) k c = Some v) by (rewrite (groups_held_whole m (chose m j e) k c) by reflexivity; exact Hv).
  destruct (freeze_fields m k c h v Hk Hv) as (Ft & Fgr & _ & Fw & Fi & Fas & Fv).
  destruct (freeze_fields (chose m j e) k c h v HkC HvC) as (Rt & Rg & _ & Rw & Ri & Rx & Rv).
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite Rt. unfold chose at 1. cbn [tasks with_items with_tasks]. rewrite Ft. change (tasks (chose m j e)) with (snd e :: tasks m).
    cbn [map]. rewrite (answered_off (chose m j e) k c v (snd e)) by (rewrite (groups_within m (chose m j e)) by reflexivity; exact Oe).
    apply perm_skip. apply Permutation_refl'. apply map_ext. intro x.
    apply answered_same. apply groups_within. reflexivity.
  - rewrite Rw. unfold chose at 1. cbn [awaiting with_items with_tasks]. rewrite Fw. apply Permutation_refl.
  - rewrite Ri. unfold chose at 1. cbn [items with_items with_tasks]. change (items (chose m j e)) with (without j (items m)).
    apply (without_of_perm _ _ j1 e Hj1). rewrite Fi. apply without_perm. exact Hj.
  - rewrite Rx. unfold chose at 1. cbn [aside with_items with_tasks]. rewrite Fas. apply up_to_refl, aside_alike_refl.
  - rewrite Rv. unfold chose at 1. cbn [verdicts with_items with_tasks]. rewrite Fv. apply Permutation_refl.
  - intro x. rewrite Rg. unfold chose at 1. change (find_group (with_items (with_tasks (freeze improve whole m k c) (snd e :: tasks (freeze improve whole m k c)))
      (without j1 (items (freeze improve whole m k c)))) x) with (find_group (freeze improve whole m k c) x).
    rewrite Fgr. apply opt_alike_refl.
Qed.

(* A freeze does not read or write what a step leaves in the log. *)
Lemma freeze_said m g c s : freeze improve whole (with_said m s) g c = with_said (freeze improve whole m g c) s.
Proof.
  unfold freeze. change (find_group (with_said m s) g) with (find_group m g). rewrite (groups_held_whole m (with_said m s) g c) by reflexivity.
  destruct (find_group m g) as [h |]; [| reflexivity]. destruct (held_whole m g c) as [v |]; [| reflexivity].
  rewrite (map_ext (answered (with_said m s) g c v) (answered m g c v)) by (intro; apply answered_same, groups_within; reflexivity).
  reflexivity.
Qed.

(* A group kept apart from a freeze. *)
Lemma keep_freeze_alike m g vp hg hu k c hk v :
  let mK := keep m g vp in let mF := freeze improve whole m k c in
  wf improve m -> wf improve mK -> wf improve mF ->
  no_round (kind hg) -> find_group m g = Some hg -> g <> [] -> find_group m (up hg) = Some hu ->
  find_group m k = Some hk -> k <> [] -> held_whole m k c = Some v -> held_whole mK k c = held_whole m k c ->
  within m g k = false -> within m k g = false ->
  names_once (freeze improve whole mK k c) -> names_once (keep mF g vp) ->
  alike (freeze improve whole mK k c) (keep mF g vp).
Proof.
  intros mK mF W WK WF U Hg Ng Hu Hk Nk Hv Hd Ogk Okg NA NB.
  pose proof W as (T & Nm & _ & _ & _ & Wp & _). pose proof WK as (TK & _). clear WK.
  pose proof (wf_keepable m W) as Kp. pose proof (wf_keepable mF WF) as KpF.
  assert (Fg : found m g) by (unfold found; rewrite Hg; discriminate).
  assert (Fk : found m k) by (unfold found; rewrite Hk; discriminate).
  assert (Eu : up_of m g = up hg) by (unfold up_of; rewrite Hg; reflexivity).
  assert (Ek : up_of m k = up hk) by (unfold up_of; rewrite Hk; reflexivity).
  assert (Ngk : g <> k) by (intro E; rewrite E, within_refl in Okg; discriminate).
  assert (Ugk : up hg <> k) by (intro E; rewrite (within_step m g k T Fg Ng), Eu, E, within_refl, orb_true_r in Ogk; discriminate).
  assert (Ukg : up hk <> g) by (intro E; rewrite (within_step m k g T Fk Nk), Ek, E, within_refl, orb_true_r in Okg; discriminate).
  destruct (freeze_fields m k c hk v Hk Hv) as (Ft & Fgr & _ & Fw & Fi & Fas & Fv). fold mF in Ft, Fgr, Fw, Fi, Fas, Fv.
  assert (HgF : find_group mF g = Some hg) by (rewrite Fgr, (same_path_ne k g (fun E => Ngk (eq_sym E))); exact Hg).
  assert (HuF : find_group mF (up hg) = Some hu) by (rewrite Fgr, (same_path_ne k (up hg) (fun E => Ugk (eq_sym E))); exact Hu).
  pose proof (keep_fields m g vp hg hu Kp U Hg Ng Hu) as KA. fold mK in KA.
  pose proof (keep_fields mF g vp hg hu KpF U HgF Ng HuF) as KB.
  pose proof (kept_as_found m mK g hg hu vp _ _ k hk KA Hk (fun E => Ngk (eq_sym E)) (fun E => Ugk (eq_sym E)) Ukg) as HkK.
  assert (HvK : held_whole mK k c = Some v) by (rewrite Hd; exact Hv).
  destruct (freeze_fields mK k c hk v HkK HvK) as (Rt & Rg & _ & Rw & Ri & Rx & Rv).
  destruct KA as (At & Aw & Ai & Ax & Av & L & EL & Ag).
  destruct KB as (Bt & Bw & Bi & Bx & Bv & L' & EL' & Bg).
  assert (Fu : found m (up hg)) by (unfold found; rewrite Hu; discriminate).
  assert (Nug : up hg <> g) by (intro E; pose proof (up_not_within m g T Fg Ng) as Nw; rewrite Eu, E, within_refl in Nw; discriminate).
  assert (WK : forall x, found m x -> x <> g -> within mK x k = within m x k)
    by (intros x Fx Nx; apply (keep_within m g vp hg hu k Kp U TK Hg Ng Hu Fk (fun E => Ngk (eq_sym E)) x Fx Nx)).
  assert (Uo : within mK (up hg) k = false) by (rewrite (WK _ Fu Nug), <- Eu; apply (up_outside m g k T Fg Ng Ogk)).
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite Rt, At, Bt, Ft, Fw, !map_app.
    rewrite (map_id_in _ (woken (awaiting m) g (Ok vp) (keep_at hg))).
    2: { intros x Hx. apply answered_off. rewrite (woken_group m g (Ok vp) (keep_at hg) x Wp Hx Fg), Eu. exact Uo. }
    apply Permutation_app_head. rewrite !map_map. apply Permutation_refl'. apply map_ext_in. intros x Hx.
    unfold rehome_task. rewrite answered_group. apply answered_moved. unfold into.
    destruct (same_path (group_of x) g) eqn:E.
    + apply same_path_true in E. rewrite Uo, E. symmetry. exact Ogk.
    + apply WK; [apply (tasks_in m x W Hx) | intro E'; rewrite E', same_path_refl in E; discriminate].
  - rewrite Rw, Aw, Bw, Fw. apply Permutation_refl.
  - rewrite Ri, Ai, Bi, Fi. apply Permutation_refl.
  - rewrite Rx, Ax, Bx, Fas. apply up_to_refl, aside_alike_refl.
  - rewrite Rv, Av, Bv, Fv. apply Permutation_refl.
  - intro x. rewrite Rg, Ag, Bg, Fgr.
    destruct (same_path k x) eqn:Ekx.
    + apply same_path_true in Ekx. subst x. rewrite (same_path_ne k g (fun E => Ngk (eq_sym E))), (same_path_ne k (up hg) (fun E => Ugk (eq_sym E))).
      cbn [option_map]. rewrite (reup_same g (up hg) (froze hk c v) Ukg). apply opt_alike_refl.
    + destruct (same_path x g); [exact Logic.I |]. destruct (same_path x (up hg)); [| apply opt_alike_refl].
      unfold opt_alike, group_alike, layer_alike. cbn. repeat split; try reflexivity; try tauto. intro f. rewrite EL, EL'. reflexivity.
Qed.

(* A round started again apart from a freeze. *)
Lemma again_freeze_alike m g q key y st k c hk v :
  let mA := again m g q key y st in let mF := freeze improve whole m k c in
  wf improve m -> wf improve mA -> g <> [] -> found m g ->
  find_group m k = Some hk -> held_whole m k c = Some v -> held_whole mA k c = held_whole m k c ->
  within m g k = false -> within m k g = false ->
  names_once (freeze improve whole mA k c) -> names_once (again mF g q key y st) ->
  alike (freeze improve whole mA k c) (again mF g q key y st).
Proof.
  intros mA mF W WA Ng Fg Hk Hv Hd Ogk Okg NA NB.
  pose proof W as (T & Nm & _). pose proof WA as (TA & _).
  assert (Fk : found m k) by (unfold found; rewrite Hk; discriminate).
  assert (Ngk : g <> k) by (intro E; rewrite E, within_refl in Okg; discriminate).
  destruct (freeze_fields m k c hk v Hk Hv) as (Ft & Fgr & _ & Fw & Fi & Fas & Fv). fold mF in Ft, Fgr, Fw, Fi, Fas, Fv.
  assert (HkA : find_group mA k = Some hk) by (unfold mA; rewrite find_again, (same_path_ne k g (fun E => Ngk (eq_sym E))), Okg; exact Hk).
  assert (HvA : held_whole mA k c = Some v) by (rewrite Hd; exact Hv).
  destruct (freeze_fields mA k c hk v HkA HvA) as (Rt & Rg & _ & Rw & Ri & Rx & Rv).
  destruct (again_fields m g q key y st) as (At & Ag & Aw & Ai & Ax & Av). fold mA in At, Ag, Aw, Ai, Ax, Av.
  destruct (again_fields mF g q key y st) as (Bt & Bg & Bw & Bi & Bx & Bv).
  assert (Ni : forall x, notin mF g x = notin m g x) by (intro; unfold notin, mF; rewrite freeze_within by exact Nm; reflexivity).
  assert (WA' : forall x, found m x -> (x = g \/ within m x g = false) -> within mA x k = within m x k)
    by (intros x Fx Ox; apply (again_within m g q key y st x k T TA Fg Ng Fx Ox)).
  assert (Uo : up_of mF g = up_of m g) by (apply (proj1 (freeze_reads m k c g Nm))).
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite Rt, At, Bt, Ft. cbn [map]. rewrite (answered_off mA k c v (begun_task g key y st)) by (cbn [group_of begun_task]; rewrite (WA' g Fg (or_introl eq_refl)); exact Ogk).
    apply perm_skip. rewrite (filter_ext (fun t => notin mF g (group_of t)) (fun t => notin m g (group_of t))) by (intro; apply Ni).
    rewrite filter_map_swap. rewrite (filter_ext (fun a => notin m g (group_of (answered m k c v a))) (fun t => notin m g (group_of t)))
      by (intro t; rewrite answered_group; reflexivity).
    apply Permutation_refl'. apply map_ext_in. intros t Ht. apply filter_In in Ht as [Ht Hn]. apply answered_same.
    unfold notin in Hn. apply negb_true_iff in Hn. apply WA'; [apply (tasks_in m t W Ht) | right; exact Hn].
  - rewrite Rw, Aw, Bw, Fw. apply Permutation_refl'. apply filter_ext. intro e. rewrite Ni. reflexivity.
  - rewrite Ri, Ai, Bi, Fi. apply Permutation_refl'. apply filter_ext. intro e. rewrite Ni. reflexivity.
  - rewrite Rx, Ax, Bx, Fas. rewrite (filter_ext (fun e => notin mF g (trial_of e)) (fun e => notin m g (trial_of e))) by (intro; apply Ni).
    apply up_to_refl, aside_alike_refl.
  - rewrite Rv, Av, Bv, Fv. apply Permutation_refl.
  - intro x. assert (WF : forall x a, within mF x a = within m x a) by (intros; apply freeze_within, Nm).
    rewrite Rg. unfold mA. rewrite !find_again, Uo, WF, Fgr.
    destruct (same_path k x) eqn:Ekx.
    + apply same_path_true in Ekx. subst x. rewrite (same_path_ne k g (fun E => Ngk (eq_sym E))), Okg. apply opt_alike_refl.
    + destruct (same_path x g); [apply opt_alike_refl |]. destruct (within m x g); apply opt_alike_refl.
Qed.

(* Two freezes of groups apart. *)
Lemma freeze_freeze_alike m g c1 hg v1 k c2 hk v2 :
  let m1 := freeze improve whole m g c1 in let m2 := freeze improve whole m k c2 in
  wf improve m -> find_group m g = Some hg -> held_whole m g c1 = Some v1 -> find_group m k = Some hk -> held_whole m k c2 = Some v2 ->
  held_whole m1 k c2 = held_whole m k c2 -> held_whole m2 g c1 = held_whole m g c1 -> within m g k = false -> within m k g = false ->
  names_once (freeze improve whole m1 k c2) -> names_once (freeze improve whole m2 g c1) ->
  alike (freeze improve whole m1 k c2) (freeze improve whole m2 g c1).
Proof.
  intros m1 m2 W Hg Hv1 Hk Hv2 Hd1 Hd2 Ogk Okg NA NB.
  pose proof W as (T & Nm & _).
  assert (Ngk : g <> k) by (intro E; rewrite E, within_refl in Okg; discriminate).
  destruct (freeze_fields m g c1 hg v1 Hg Hv1) as (Gt & Gg & _ & Gw & Gi & Gx & Gv). fold m1 in Gt, Gg, Gw, Gi, Gx, Gv.
  destruct (freeze_fields m k c2 hk v2 Hk Hv2) as (Kt & Kg & _ & Kw & Ki & Kx & Kv). fold m2 in Kt, Kg, Kw, Ki, Kx, Kv.
  assert (Hk1 : find_group m1 k = Some hk) by (rewrite Gg, (same_path_ne g k Ngk); exact Hk).
  assert (Hg2 : find_group m2 g = Some hg) by (rewrite Kg, (same_path_ne k g (fun E => Ngk (eq_sym E))); exact Hg).
  assert (Hv1' : held_whole m2 g c1 = Some v1) by (rewrite Hd2; exact Hv1).
  assert (Hv2' : held_whole m1 k c2 = Some v2) by (rewrite Hd1; exact Hv2).
  destruct (freeze_fields m1 k c2 hk v2 Hk1 Hv2') as (At & Ag & _ & Aw & Ai & Ax & Av).
  destruct (freeze_fields m2 g c1 hg v1 Hg2 Hv1') as (Bt & Bg & _ & Bw & Bi & Bx & Bv).
  assert (W1 : forall x a, within m1 x a = within m x a) by (intros; apply freeze_within, Nm).
  assert (W2 : forall x a, within m2 x a = within m x a) by (intros; apply freeze_within, Nm).
  apply alike_by_find; [exact NA | exact NB | | | | | |].
  - rewrite At, Bt, Gt, Kt, !map_map. apply Permutation_refl'. apply map_ext_in. intros t Ht.
    rewrite (answered_same m m1 k c2 v2) by (rewrite answered_group; apply W1).
    rewrite (answered_same m m2 g c1 v1) by (rewrite answered_group; apply W2).
    pose proof (tasks_in m t W Ht) as Ft.
    destruct (within m (group_of t) g) eqn:E1.
    + assert (E2 : within m (group_of t) k = false).
      { destruct (within m (group_of t) k) eqn:E; [| reflexivity].
        destruct (comparable_within m _ g k T Ft E1 E) as [C | C]; congruence. }
      rewrite (answered_off m k c2 v2 t E2), (answered_off m k c2 v2 (answered m g c1 v1 t)) by (rewrite answered_group; exact E2). reflexivity.
    + rewrite (answered_off m g c1 v1 t E1), (answered_off m g c1 v1 (answered m k c2 v2 t)) by (rewrite answered_group; exact E1). reflexivity.
  - rewrite Aw, Bw, Gw, Kw. apply Permutation_refl.
  - rewrite Ai, Bi, Gi, Ki. apply Permutation_refl.
  - rewrite Ax, Bx, Gx, Kx. apply up_to_refl, aside_alike_refl.
  - rewrite Av, Bv, Gv, Kv. apply Permutation_refl.
  - intro x. rewrite Ag, Bg, Gg, Kg.
    destruct (same_path k x) eqn:Ek, (same_path g x) eqn:Eg; try apply opt_alike_refl.
    apply same_path_true in Ek, Eg. congruence.
Qed.

Lemma plan_plan_ordered m g h p k hk q p1 q1 :
  let m1 := do_plan m g p in let m2 := do_plan m k q in
  reached m -> reached m1 -> reached m2 -> reached (do_plan m1 k q1) -> reached (do_plan m2 g p1) ->
  find_group m g = Some h -> find_group m k = Some hk -> g <> [] -> k <> [] ->
  plan_of m g h = Some p -> plan_of m k hk = Some q -> within m g k = false -> within m k g = false ->
  settled m g = true -> settled m k = true ->
  plan_like m m1 q q1 -> plan_like m m2 p p1 -> plan_rank p <= plan_rank q ->
  alike (do_plan m1 k q1) (do_plan m2 g p1).
Proof.
  intros m1 m2 R R1 R2 R3 R4 Hg Hk Ng Nk Pl Ql Ogk Okg Sg0 Sk0 Lq Lp Rk.
  destruct (gctx m R) as (W & P & X & L & Tr & I & Rt & Sh). destruct (gctx_rounds m R) as (Sb & _ & _).
  pose proof (group_step_some m g h p Sg0 Hg Pl) as Sg. pose proof (group_step_some m k hk q Sk0 Hk Ql) as Sk.
  destruct (gctx m1 R1) as (W1 & P1 & _ & _ & Tr1 & _). destruct (gctx m2 R2) as (W2 & P2 & _ & _ & Tr2 & _).
  destruct (gctx _ R3) as (W3 & _). destruct (gctx _ R4) as (W4 & _).
  pose proof W as (T & Nm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A & _).
  assert (Fg : found m g) by (unfold found; congruence). assert (Fk : found m k) by (unfold found; congruence).
  assert (Gk : g <> k) by (intros ->; rewrite within_refl in Ogk; discriminate).
  pose proof (plan_facts m g h p T Fg Pl) as Pfp. pose proof (plan_facts m k hk q T Fk Ql) as Pfq.
  pose proof (off_frame m g k W Sb Rt Fg Fk Nk Sk Okg Ogk) as OkH. pose proof (off_frame m k g W Sb Rt Fk Fg Ng Sg Ogk Okg) as OgH.
  (* a group inside [g] is apart from [k] and outside its home, and the other way round *)
  assert (InG : forall x, found m x -> within m x g = true -> within m x k = false /\ within m k x = false /\ within m x (home m k) = false).
  { intros x Fx Wx. destruct (apart_inside m x g k T Fx Fk Wx Okg Ogk) as [A1 A2]. split; [exact A1 | split; [exact A2 |]].
    apply (inside_off_home m x g k T Fx Fk Wx Okg OgH). }
  assert (InK : forall x, found m x -> within m x k = true -> within m x g = false /\ within m g x = false /\ within m x (home m g) = false).
  { intros x Fx Wx. destruct (apart_inside m x k g T Fx Fg Wx Ogk Okg) as [A1 A2]. split; [exact A1 | split; [exact A2 |]].
    apply (inside_off_home m x k g T Fx Fg Wx Ogk OkH). }
  (* what a freeze reads is kept by the other group's plan *)
  assert (FzK : forall cf, q = pFreeze cf -> held_whole m1 k cf = held_whole m k cf).
  { intros cf Eq. subst q. destruct Pfq as (Kn & Mh & _).
    assert (Kk : no_round (kind_of m k)) by (unfold kind_of; rewrite Hk; exact Kn).
    assert (Rel : relevant m (home m k) cf = true).
    { unfold relevant. rewrite (home_frame m k Kk T (through_root m Rt) Fk), (made_here_frame m k cf T (through_root m Rt) Fk Mh). reflexivity. }
    pose proof (kept_plan m g h p k R R1 Hg Ng Pl Fk Nk Ogk Okg OgH (fun Kt => home_off_trial_frame m g k W Sb Rt Fg Ng Kt Fk Nk Sk Ogk Okg)) as K1.
    apply held_whole_eq, (frame_held m m1 k W W1 Rt Fk K1 k cf Fk (within_refl m k) Rel). }
  assert (FzG : forall cf, p = pFreeze cf -> held_whole m2 g cf = held_whole m g cf).
  { intros cf Ep. subst p. destruct Pfp as (Kn & Mh & _).
    assert (Kg : no_round (kind_of m g)) by (unfold kind_of; rewrite Hg; exact Kn).
    assert (Rel : relevant m (home m g) cf = true).
    { unfold relevant. rewrite (home_frame m g Kg T (through_root m Rt) Fg), (made_here_frame m g cf T (through_root m Rt) Fg Mh). reflexivity. }
    pose proof (kept_plan m k hk q g R R2 Hk Nk Ql Fg Ng Okg Ogk OkH (fun Kt => home_off_trial_frame m k g W Sb Rt Fk Nk Kt Fg Ng Sg Okg Ogk)) as K2.
    apply held_whole_eq, (frame_held m m2 g W W2 Rt Fg K2 g cf Fg (within_refl m g) Rel). }
  subst m1 m2.
  destruct p as [ip tp bp kp | jp tp | sa c w r | vp | qp keyp yp stp | cp]; destruct p1 as [ip1 tp1 bp1 kp1 | jp1 tp1 | sa1 c1 w1 r1 | vp1 | qp1 keyp1 yp1 stp1 | cp1];
    cbn [plan_like] in Lp; try contradiction;
  destruct q as [iq tq bq kq | jq tq | sb c' w' r' | vq | qq keyq yq stq | cq]; destruct q1 as [iq1 tq1 bq1 kq1 | jq1 tq1 | sb1 c1' w1' r1' | vq1 | qq1 keyq1 yq1 stq1 | cq1];
    cbn [plan_like] in Lq; try contradiction; cbn [plan_rank] in Rk; try lia; cbn [do_plan] in *.
  - (* open, open *)
    destruct Lp as (-> & -> & -> & _ & Hip1). destruct Lq as (-> & -> & -> & _ & Hiq1).
    destruct Pfp as (Hip & _ & Gp & _). destruct Pfq as (Hiq & _ & Gq & _).
    assert (Ftp : found m (group_of tp)) by (apply (tasks_in m tp W); eapply nth_error_In; eassumption).
    assert (Ftq : found m (group_of tq)) by (apply (tasks_in m tq W); eapply nth_error_In; eassumption).
    assert (Ntp : group_of tp <> []) by (apply X; eapply nth_error_In; eassumption).
    assert (Ntq : group_of tq <> []) by (apply X; eapply nth_error_In; eassumption).
    assert (Wp : within m (group_of tp) g = true) by (rewrite <- Gp; apply attempt_of_within).
    assert (Wq : within m (group_of tq) k = true) by (rewrite <- Gq; apply attempt_of_within).
    destruct (InG _ Ftp Wp) as (Opk & Okp & OpH). destruct (InK _ Ftq Wq) as (Oqg & Ogq & OqH).
    destruct (apart_inside m (group_of tq) k (group_of tp) T Ftq Ftp Wq Opk Okp) as [Oqp Opq].
    assert (Hq : within m (group_of tq) (home m (group_of tp)) = false).
    { destruct (within m (group_of tq) (home m (group_of tp))) eqn:E; [| reflexivity].
      rewrite (within_trans m _ _ _ T Ftq E (home_attempt m _ g T Rt Ftp Ntp Gp)) in OqH. discriminate. }
    assert (Hp : within m (group_of tp) (home m (group_of tq)) = false).
    { destruct (within m (group_of tp) (home m (group_of tq))) eqn:E; [| reflexivity].
      rewrite (within_trans m _ _ _ T Ftp E (home_attempt m _ k T Rt Ftq Ntq Gq)) in OpH. discriminate. }
    apply (open_open_alike m iq tq bq kq ip tp bp kp iq1 ip1 W W2 W1 Rt Sh); try (apply W3); try (apply W4);
      first [exact Tr | exact Tr2 | exact Tr1 | assumption].
  - (* open, choose *)
    destruct Lp as (-> & -> & -> & _ & Hip1). destruct Lq as (-> & e & Ejq & Ejq1 & Et).
    destruct Pfp as (Hip & _ & Gp & _). destruct Pfq as (e' & Ejq' & _ & Eg'). rewrite Ejq in Ejq'. injection Ejq' as <-.
    assert (Ftp : found m (group_of tp)) by (apply (tasks_in m tp W); eapply nth_error_In; eassumption).
    assert (Wp : within m (group_of tp) g = true) by (rewrite <- Gp; apply attempt_of_within).
    assert (Fe : found m (fst (fst e))) by (apply W; eapply nth_error_In; eassumption).
    assert (We : within m (fst (fst e)) k = true) by (rewrite <- Eg'; apply attempt_of_within).
    destruct (InG _ Ftp Wp) as (Opk & Okp & _).
    destruct (apart_inside m (fst (fst e)) k (group_of tp) T Fe Ftp We Opk Okp) as [Oep _].
    rewrite <- Et in *. fold (chose m jq e) in *. fold (chose (attempted m ip tp bp kp Trial) jq1 e) in *.
    apply alike_sym'. apply (choose_open_alike m jq e jq1 ip ip1 tp bp kp W Rt W2); first [apply W3 | apply W4 | assumption | idtac].
    apply Sh. eapply nth_error_In. exact Ejq.
  - (* open, end *)
    rename c' into c, w' into w, r' into r.
    destruct Lp as (-> & -> & -> & _ & Hip1). destruct Lq as (-> & -> & ->).
    destruct Pfp as (Hip & _ & Gp & _). destruct Pfq as [Ck Fc].
    assert (Ftp : found m (group_of tp)) by (apply (tasks_in m tp W); eapply nth_error_In; eassumption).
    assert (Ntp : group_of tp <> []) by (apply X; eapply nth_error_In; eassumption).
    assert (Wp : within m (group_of tp) g = true) by (rewrite <- Gp; apply attempt_of_within).
    destruct (InG _ Ftp Wp) as (Opk & Okp & _). destruct (InK _ Fc Ck) as (_ & _ & OcH).
    destruct (apart_inside m c k (group_of tp) T Fc Ftp Ck Opk Okp) as [Ocg Ogc].
    assert (OcHp : within m c (home m (group_of tp)) = false).
    { destruct (within m c (home m (group_of tp))) eqn:E; [| reflexivity].
      rewrite (within_trans m _ _ _ T Fc E (home_attempt m _ g T Rt Ftp Ntp Gp)) in OcH. discriminate. }
    set (mO := attempted m ip tp bp kp Trial) in *.
    assert (Nc : c <> []) by (apply (within_root_found m k c T Fk Nk Ck)).
    destruct (said_ended mO sb1 c w r ltac:(apply W1)) as (_ & Eg1 & _).
    destruct (said_ended m sb c w r A) as (Et & Eg & _).
    assert (Ne1 : names_once (ended mO c w r)) by (unfold names_once; rewrite <- Eg1; apply W3).
    assert (Ne : names_once (ended m c w r)) by (unfold names_once; rewrite <- Eg; apply W2).
    assert (Wb : wf improve (ended m c w r)) by (apply (wf_unsaid _ (said (ended (with_said m sb) c w r))); rewrite <- (ended_said_eq m sb c w r A); exact W2).
    assert (Trb : tries (ended m c w r)) by (pose proof Tr2 as Tb; rewrite (ended_said_eq m sb c w r A) in Tb; apply (said_tries_back _ _ Tb)).
    assert (Hb : nth_error (tasks (ended m c w r)) ip1 = Some tp) by (rewrite <- Et; exact Hip1).
    assert (Sb' : alike (attempted (ended m c w r) ip1 tp bp kp Trial) (attempted (ended (with_said m sb) c w r) ip1 tp bp kp Trial)).
    { apply open_alike'; [exact Ne | apply W2 | apply alike_sym'; apply ended_unsaid; [exact A | exact Ne] | exact Hb | exact Hip1]. }
    eapply alike_trans'; [apply ended_unsaid; [apply W1 | exact Ne1] |].
    eapply alike_trans'; [| exact Sb']. apply alike_sym'.
    apply (open_ended_alike m ip tp bp kp ip1 c w r W Wb W1 Rt I); try assumption.
    + apply (alike_names _ _ (alike_sym' _ _ Sb')). apply W4.
    + apply kept_ended; [exact W | exact Wb | exact I | exact Tr | exact Trb | exact Rt | exact Ftp | exact Fc | exact Nc | exact OcHp | exact Ogc].
  - (* open, keep *)
    destruct Lp as (-> & -> & -> & _ & Hip1). destruct Pfp as (Hip & _ & Gp & _). subst vq1.
    assert (Ftp : found m (group_of tp)) by (apply (tasks_in m tp W); eapply nth_error_In; eassumption).
    assert (Ntp : group_of tp <> []) by (apply X; eapply nth_error_In; eassumption).
    assert (Wp : within m (group_of tp) g = true) by (rewrite <- Gp; apply attempt_of_within).
    destruct (InG _ Ftp Wp) as (Opk & Okp & _).
    pose proof (home_attempt m _ g T Rt Ftp Ntp Gp) as HH.
    assert (OkHp : within m k (home m (group_of tp)) = false).
    { destruct (within m k (home m (group_of tp))) eqn:E; [| reflexivity]. rewrite (within_trans m _ _ _ T Fk E HH) in OkH. discriminate. }
    assert (Kg : no_round (kind_of m g)).
    { destruct (attempt_of_props improve m (group_of tp) T P Ftp) as (_ & _ & KA & _). rewrite Gp in KA. exact KA. }
    assert (Kk : no_round (kind_of m k)) by (unfold kind_of; rewrite Hk; exact Pfq).
    pose proof (frames_apart_steps m g k W Sb Rt Fg Fk Nk Sk Kg Ogk Okg) as Fgk.
    pose proof (frames_apart_steps m k g W Sb Rt Fk Fg Ng Sg Kk Okg Ogk) as Fkg.
    assert (OHk : within m (home m (group_of tp)) (frame_of m k) = false).
    { destruct (within m (home m (group_of tp)) (frame_of m k)) eqn:E; [| reflexivity]. exfalso.
      assert (FHp : found m (home m (group_of tp))) by (apply (chain_found m _ _ T Ftp); apply home_in).
      assert (HgF : within m (home m g) (frame_of m g) = true).
      { unfold home. destruct (kind_of m g); try apply within_iff, frame_of_in; apply within_refl. }
      assert (E2 : within m (home m (group_of tp)) (frame_of m g) = true) by (apply (within_trans m _ _ _ T FHp HH HgF)).
      destruct (comparable_within m _ _ _ T FHp E E2) as [C | C]; congruence. }
    destruct (up_found m k hk T Hk Nk) as [hu Hu].
    apply alike_sym'. apply (open_keep_alike m ip tp bp kp ip1 k vq hk hu W W2 W1 L Tr Tr2 Rt Sh Pfq Hk Nk Hu);
      first [apply W3 | apply W4 | assumption].
  - (* open, again *)
    destruct Lp as (-> & -> & -> & _ & Hip1). destruct Lq as (-> & -> & -> & ->). destruct Pfp as (Hip & _ & Gp & _).
    assert (Ftp : found m (group_of tp)) by (apply (tasks_in m tp W); eapply nth_error_In; eassumption).
    assert (Wp : within m (group_of tp) g = true) by (rewrite <- Gp; apply attempt_of_within).
    destruct (InG _ Ftp Wp) as (Opk & Okp & _).
    assert (Ntp : group_of tp <> []) by (apply X; eapply nth_error_In; eassumption).
    pose proof (home_attempt m _ g T Rt Ftp Ntp Gp) as HH.
    assert (OkHp : within m k (home m (group_of tp)) = false).
    { destruct (within m k (home m (group_of tp))) eqn:E; [| reflexivity]. rewrite (within_trans m _ _ _ T Fk E HH) in OkH. discriminate. }
    apply (again_open_alike m k qq keyq yq stq ip tp bp kp ip1 W W1 W2 Tr Tr2 Rt Nk Fk Ntp Hip Hip1 Opk Okp OkHp); [apply W3 | apply W4].
  - (* open, freeze *)
    subst cq1. destruct Pfq as (_ & _ & Hvq). destruct (held_whole m k cq) as [vq |] eqn:Evq; [| contradiction]. specialize (FzK cq eq_refl).
    destruct Lp as (-> & -> & -> & _ & Hip1). destruct Pfp as (Hip & _ & Gp & _).
    assert (Ftp : found m (group_of tp)) by (apply (tasks_in m tp W); eapply nth_error_In; eassumption).
    assert (Ntp : group_of tp <> []) by (apply X; eapply nth_error_In; eassumption).
    assert (Wp : within m (group_of tp) g = true) by (rewrite <- Gp; apply attempt_of_within).
    destruct (InG _ Ftp Wp) as (Opk & Okp & _).
    apply alike_sym'. apply (open_freeze_alike m ip tp bp kp ip1 k cq hk vq W W2 W1 Rt Hk Evq FzK Hip Hip1 Ftp Ntp Fk Nk Opk Okp);
      [apply W4 | apply W3].
  - (* choose, choose *)
    destruct Lp as (-> & ep & Ejp & Ejp1 & Etp). destruct Lq as (-> & eq & Ejq & Ejq1 & Etq).
    destruct Pfp as (ep' & Ejp' & _ & Egp). rewrite Ejp in Ejp'. injection Ejp' as <-.
    destruct Pfq as (eq' & Ejq' & _ & Egq). rewrite Ejq in Ejq'. injection Ejq' as <-.
    rewrite <- Etp, <- Etq in *. fold (chose m jp ep) (chose m jq eq) in *.
    fold (chose (chose m jp ep) jq1 eq) (chose (chose m jq eq) jp1 ep) in *.
    apply (choose_choose_alike m jp ep jq eq jq1 jp1 Nm); try assumption.
    intros ->. rewrite Ejp in Ejq. injection Ejq as <-. apply Gk. rewrite <- Egp, <- Egq. reflexivity.
  - (* choose, end *)
    rename c' into c, w' into w, r' into r.
    destruct Lp as (-> & e & Ejp & Ejp1 & Et). destruct Lq as (-> & -> & ->).
    destruct Pfp as (e' & Ejp' & _ & Eg'). rewrite Ejp in Ejp'. injection Ejp' as <-. destruct Pfq as [Ck Fc].
    rewrite <- Et in *. fold (chose m jp e) in *.
    set (mC := chose m jp e) in *.
    destruct (apart_inside m c k g T Fc Fg Ck Ogk Okg) as [Ocg Ogc].
    destruct (said_ended mC sb1 c w r ltac:(apply W1)) as (_ & Eg1 & _).
    destruct (said_ended m sb c w r A) as (Et' & Eg & _ & Ei & _).
    assert (Ne1 : names_once (ended mC c w r)) by (unfold names_once; rewrite <- Eg1; apply W3).
    assert (Ne : names_once (ended m c w r)) by (unfold names_once; rewrite <- Eg; apply W2).
    assert (Hb : nth_error (items (ended m c w r)) jp1 = Some e) by (rewrite <- Ei; exact Ejp1).
    fold (chose (ended (with_said m sb) c w r) jp1 e).
    eapply alike_trans'; [apply ended_unsaid; [apply W1 | exact Ne1] |].
    assert (Fe : found m (fst (fst e))) by (apply W; eapply nth_error_In; eassumption).
    assert (We : within m (fst (fst e)) g = true) by (rewrite <- Eg'; apply attempt_of_within).
    assert (Oec : within m (fst (fst e)) c = false).
    { destruct (within m (fst (fst e)) c) eqn:E; [| reflexivity]. exfalso.
      destruct (comparable_within m _ c g T Fe E We) as [C | C]; congruence. }
    eapply alike_trans'; [apply alike_sym'; apply (choose_ended_alike m jp e jp1 c w r A Ne Ejp Hb) |].
    + exact Oec.
    + rewrite <- (Sh e (nth_error_In _ _ Ejp)). exact Oec.
    + apply chose_alike'; [apply alike_sym'; apply ended_unsaid; [exact A | exact Ne] | exact Hb | exact Ejp1].
  - (* choose, keep *)
    destruct Lp as (-> & e & Ejp & Ejp1 & Et). subst vq1.
    destruct Pfp as (e' & Ejp' & _ & Eg'). rewrite Ejp in Ejp'. injection Ejp' as <-.
    assert (Fe : found m (fst (fst e))) by (apply W; eapply nth_error_In; eassumption).
    assert (We : within m (fst (fst e)) g = true) by (rewrite <- Eg'; apply attempt_of_within).
    assert (Nek : fst (fst e) <> k) by (intro E; rewrite E in We; congruence).
    rewrite <- Et in *. fold (chose m jp e) in *. fold (chose (keep m k vq) jp1 e) in *.
    destruct (up_found m k hk T Hk Nk) as [hu Hu].
    apply alike_sym'. apply (choose_keep_alike m jp e jp1 k vq hk hu (wf_keepable m W) Pfq Hk Nk Hu); first [apply W3 | apply W4 | assumption | idtac].
    rewrite <- (Sh e (nth_error_In _ _ Ejp)). exact Nek.
  - (* choose, again *)
    destruct Lp as (-> & e & Ejp & Ejp1 & Et). destruct Lq as (-> & -> & -> & ->).
    destruct Pfp as (e' & Ejp' & _ & Eg'). rewrite Ejp in Ejp'. injection Ejp' as <-.
    assert (Fe : found m (fst (fst e))) by (apply W; eapply nth_error_In; eassumption).
    assert (We : within m (fst (fst e)) g = true) by (rewrite <- Eg'; apply attempt_of_within).
    destruct (InG _ Fe We) as (Oek & Oke & _).
    rewrite <- Et in *. fold (chose m jp e) in *. fold (chose (again m k qq keyq yq stq) jp1 e) in *.
    apply (again_choose_alike m k qq keyq yq stq jp e jp1 Nk Ejp Ejp1 Oek (Sh e (nth_error_In _ _ Ejp))); [apply W3 | apply W4].
  - (* choose, freeze *)
    subst cq1. destruct Pfq as (_ & _ & Hvq). destruct (held_whole m k cq) as [vq |] eqn:Evq; [| contradiction]. specialize (FzK cq eq_refl).
    destruct Lp as (-> & e & Ejp & Ejp1 & Et). destruct Pfp as (e' & Ejp' & _ & Eg'). rewrite Ejp in Ejp'. injection Ejp' as <-.
    assert (Fe : found m (fst (fst e))) by (apply W; eapply nth_error_In; eassumption).
    assert (We : within m (fst (fst e)) g = true) by (rewrite <- Eg'; apply attempt_of_within).
    destruct (InG _ Fe We) as (Oek & _ & _).
    rewrite <- Et in *. fold (chose m jp e) in *. fold (chose (freeze improve whole m k cq) jp1 e) in *.
    apply alike_sym'. apply (choose_freeze_alike m jp e jp1 k cq hk vq Hk Evq Ejp Ejp1); [| apply W4 | apply W3].
    rewrite <- (Sh e (nth_error_In _ _ Ejp)). exact Oek.
  - (* end, end *)
    destruct Lp as (-> & -> & ->). destruct Lq as (-> & -> & ->). destruct Pfp as [Cg Fc]. destruct Pfq as [Ck Fc'].
    destruct (apart_inside m c g k T Fc Fk Cg Okg Ogk) as [Ock Okc].
    destruct (apart_inside m c' k c T Fc' Fc Ck Ock Okc) as [Oc'c Occ'].
    assert (Nc : c <> []) by (apply (within_root_found m g c T Fg Ng Cg)).
    assert (Nc' : c' <> []) by (apply (within_root_found m k c' T Fk Nk Ck)).
    set (mA := ended (with_said m sa) c w r) in *. set (mB := ended (with_said m sb) c' w' r') in *.
    destruct (said_ended mA sb1 c' w' r' ltac:(apply W1)) as (_ & EgA & _).
    destruct (said_ended mB sa1 c w r ltac:(apply W2)) as (_ & EgB & _).
    destruct (said_ended m sa c w r A) as (_ & Eg & _). destruct (said_ended m sb c' w' r' A) as (_ & Eg' & _).
    assert (NA : names_once (ended mA c' w' r')) by (unfold names_once; rewrite <- EgA; apply W3).
    assert (NB : names_once (ended mB c w r)) by (unfold names_once; rewrite <- EgB; apply W4).
    assert (Ne : names_once (ended m c w r)) by (unfold names_once; rewrite <- Eg; apply W1).
    assert (Ne' : names_once (ended m c' w' r')) by (unfold names_once; rewrite <- Eg'; apply W2).
    assert (Wb : wf improve (ended m c w r)) by (apply (wf_unsaid _ (said mA)); subst mA; rewrite <- (ended_said_eq m sa c w r A); exact W1).
    assert (Wb' : wf improve (ended m c' w' r')) by (apply (wf_unsaid _ (said mB)); subst mB; rewrite <- (ended_said_eq m sb c' w' r' A); exact W2).
    assert (D : alike (ended (ended m c w r) c' w' r') (ended (ended m c' w' r') c w r))
      by (apply (drop_drop_alike improve m c c' w w' r r' W Wb Wb' I Fc Fc' Nc Nc' Occ' Oc'c)).
    assert (DA : alike (ended mA c' w' r') (ended (ended m c w r) c' w' r'))
      by (apply ended_alike'; [exact W1 | exact Ne | apply ended_unsaid; [exact A | exact Ne]]).
    assert (DB : alike (ended mB c w r) (ended (ended m c' w' r') c w r))
      by (apply ended_alike'; [exact W2 | exact Ne' | apply ended_unsaid; [exact A | exact Ne']]).
    assert (NA' : names_once (ended (ended m c w r) c' w' r')) by (apply (alike_names _ _ DA NA)).
    assert (NB' : names_once (ended (ended m c' w' r') c w r)) by (apply (alike_names _ _ DB NB)).
    eapply alike_trans'; [apply ended_unsaid; [apply W1 | exact NA] |].
    eapply alike_trans'; [exact DA |]. eapply alike_trans'; [exact D |].
    eapply alike_trans'; [apply alike_sym'; exact DB |]. apply alike_sym'. apply ended_unsaid; [apply W2 | exact NB].
  - (* end, keep *)
    destruct Lp as (-> & -> & ->). subst vq1. destruct Pfp as [Cg Fc].
    destruct (apart_inside m c g k T Fc Fk Cg Okg Ogk) as [Ock Okc].
    assert (Nc : c <> []) by (apply (within_root_found m g c T Fg Ng Cg)).
    destruct (up_found m k hk T Hk Nk) as [hu Hu].
    set (mK := keep m k vq) in *.
    destruct (said_ended mK sa1 c w r ltac:(apply W2)) as (_ & EgK & _).
    destruct (said_ended m sa c w r A) as (_ & Eg & _).
    assert (NK : names_once (ended mK c w r)) by (unfold names_once; rewrite <- EgK; apply W4).
    assert (Ne : names_once (ended m c w r)) by (unfold names_once; rewrite <- Eg; apply W1).
    assert (Wb : wf improve (ended m c w r)) by (apply (wf_unsaid _ (said (ended (with_said m sa) c w r))); rewrite <- (ended_said_eq m sa c w r A); exact W1).
    assert (DA : alike (keep (ended (with_said m sa) c w r) k vq) (keep (ended m c w r) k vq))
      by (apply keep_alike'; [exact W1 | exact Ne | apply ended_unsaid; [exact A | exact Ne]]).
    eapply alike_trans'; [exact DA |].
    eapply alike_trans'; [apply (ended_keep_alike m c w r k vq hk hu W Wb W2 I Sh Pfq Hk Nk Hu (alike_names _ _ DA ltac:(apply W3)) NK Fc Nc Ock Okc) |].
    apply alike_sym'. apply ended_unsaid; [apply W2 | exact NK].
  - (* end, again *)
    destruct Lp as (-> & -> & ->). destruct Lq as (-> & -> & -> & ->). destruct Pfp as [Cg Fc].
    destruct (apart_inside m c g k T Fc Fk Cg Okg Ogk) as [Ock Okc].
    assert (Nc : c <> []) by (apply (within_root_found m g c T Fg Ng Cg)).
    apply (again_end_plan_alike m k qq keyq yq stq sa c w r sa1 W W2 W1 I Nk Fk Fc Nc Okc Ock); [apply W3 | apply W4].
  - (* end, freeze *)
    subst cq1. destruct Pfq as (_ & _ & Hvq). destruct (held_whole m k cq) as [vq |] eqn:Evq; [| contradiction]. specialize (FzK cq eq_refl).
    destruct Lp as (-> & -> & ->). destruct Pfp as [Cg Fc].
    destruct (apart_inside m c g k T Fc Fk Cg Okg Ogk) as [Ock Okc].
    assert (Nc : c <> []) by (apply (within_root_found m g c T Fg Ng Cg)).
    set (mF := freeze improve whole m k cq) in *.
    destruct (freeze_parts m k cq) as (_ & _ & Xs & _).
    assert (AF : asides_fresh mF) by (unfold asides_fresh, mF; rewrite Xs; exact A).
    destruct (said_ended m sa c w r A) as (_ & Eg & _). destruct (said_ended mF sa1 c w r AF) as (_ & EgF & _).
    assert (Wb : wf improve (ended m c w r)) by (apply (wf_unsaid _ (said (ended (with_said m sa) c w r))); rewrite <- (ended_said_eq m sa c w r A); exact W1).
    assert (NF : names_once (ended mF c w r)) by (unfold names_once; rewrite <- EgF; apply W4).
    rewrite (ended_said_eq m sa c w r A) in W3, FzK |- *. rewrite freeze_said in W3 |- *.
    assert (HdE : held_whole (ended m c w r) k cq = held_whole m k cq) by (rewrite <- FzK; symmetry; apply groups_held_whole; reflexivity).
    assert (NE : names_once (freeze improve whole (ended m c w r) k cq)) by apply W3.
    eapply alike_trans'; [apply unsaid_alike; exact NE |].
    eapply alike_trans'; [apply (freeze_ended_alike m k cq c w r W Wb I Fk Fc Nc Okc Ock HdE NE NF) |].
    apply alike_sym'. apply ended_unsaid; [exact AF | exact NF].
  - (* keep, keep *)
    subst vp1 vq1. destruct (up_found m g h T Hg Ng) as [hug Hug]. destruct (up_found m k hk T Hk Nk) as [huk Huk].
    assert (Kg : no_round (kind_of m g)) by (unfold kind_of; rewrite Hg; exact Pfp).
    assert (Kk : no_round (kind_of m k)) by (unfold kind_of; rewrite Hk; exact Pfq).
    pose proof (frames_apart_steps m g k W Sb Rt Fg Fk Nk Sk Kg Ogk Okg) as Fgk.
    pose proof (frames_apart_steps m k g W Sb Rt Fk Fg Ng Sg Kk Okg Ogk) as Fkg.
    apply (keep_keep_alike m k vq hk huk g vp h hug W W2 W1 Pfq Pfp Hk Nk Huk Hg Ng Hug); first [apply W3 | apply W4 | assumption].
  - (* keep, again *)
    subst vp1. destruct Lq as (-> & -> & -> & ->). destruct (up_found m g h T Hg Ng) as [hug Hug].
    apply (again_keep_alike m k qq keyq yq stq g vp h hug W W2 W1 Nk Fk Pfp Hg Ng Hug Ogk Okg); [apply W3 | apply W4].
  - (* keep, freeze *)
    subst cq1. destruct Pfq as (_ & _ & Hvq). destruct (held_whole m k cq) as [vq |] eqn:Evq; [| contradiction]. specialize (FzK cq eq_refl).
    subst vp1. destruct (up_found m g h T Hg Ng) as [hug Hug].
    apply (keep_freeze_alike m g vp h hug k cq hk vq W W1 W2 Pfp Hg Ng Hug Hk Nk Evq FzK Ogk Okg); [apply W3 | apply W4].
  - (* again, again *)
    destruct Lp as (-> & -> & -> & ->). destruct Lq as (-> & -> & -> & ->).
    apply (again_again_alike m g qp keyp yp stp k qq keyq yq stq W W1 W2 Ng Nk Fg Fk Ogk Okg); [apply W3 | apply W4].
  - (* again, freeze *)
    subst cq1. destruct Pfq as (_ & _ & Hvq). destruct (held_whole m k cq) as [vq |] eqn:Evq; [| contradiction]. specialize (FzK cq eq_refl).
    destruct Lp as (-> & -> & -> & ->).
    apply (again_freeze_alike m g qp keyp yp stp k cq hk vq W W1 Ng Fg Hk Evq FzK Ogk Okg); [apply W3 | apply W4].
  - (* freeze, freeze *)
    subst cq1. destruct Pfq as (_ & _ & Hvq). destruct (held_whole m k cq) as [vq |] eqn:Evq; [| contradiction]. specialize (FzK cq eq_refl).
    subst cp1. destruct Pfp as (_ & _ & Hvp). destruct (held_whole m g cp) as [vp |] eqn:Evp; [| contradiction]. specialize (FzG cp eq_refl).
    apply (freeze_freeze_alike m g cp h vp k cq hk vq W Hg Evp Hk Evq FzK FzG Ogk Okg); [apply W3 | apply W4].
Qed.

Lemma plan_plan_alike m g h p k hk q p1 q1 :
  let m1 := do_plan m g p in let m2 := do_plan m k q in
  reached m -> reached m1 -> reached m2 -> reached (do_plan m1 k q1) -> reached (do_plan m2 g p1) ->
  find_group m g = Some h -> find_group m k = Some hk -> g <> [] -> k <> [] ->
  plan_of m g h = Some p -> plan_of m k hk = Some q -> within m g k = false -> within m k g = false ->
  settled m g = true -> settled m k = true ->
  plan_like m m1 q q1 -> plan_like m m2 p p1 ->
  alike (do_plan m1 k q1) (do_plan m2 g p1).
Proof.
  intros m1 m2 R R1 R2 R3 R4 Hg Hk Ng Nk Pl Ql Ogk Okg Sg Sk Lq Lp.
  destruct (le_dec (plan_rank p) (plan_rank q)) as [Rk | Rk].
  - apply (plan_plan_ordered m g h p k hk q p1 q1 R R1 R2 R3 R4 Hg Hk Ng Nk Pl Ql Ogk Okg Sg Sk Lq Lp Rk).
  - apply alike_sym'. apply (plan_plan_ordered m k hk q g h p q1 p1 R R2 R1 R4 R3 Hk Hg Nk Ng Ql Pl Okg Ogk Sk Sg Lp Lq). lia.
Qed.

(* A round kept as its rule answers, beside a group's step: taken here as
   given, as in DiamondTasks.v. *)
Section Kept.
Hypothesis meet_kept_plan : forall m j u e c r pp v g h p,
  reached m -> nth_error (tasks m) j = Some u -> decide m j u = Some e -> resolve m u e = Kept c r pp v ->
  find_group m g = Some h -> g <> [] -> settled m g = true -> plan_of m g h = Some p -> within m (group_of u) g = false ->
  meet (do_edit m j (Kept c r pp v)) (do_plan m g p).

Theorem diamond_task_group m j u h m1 m2 :
  reached m -> nth_error (tasks m) j = Some u -> step_task m j u = Some m1 ->
  In h (groups m) -> gid h <> [] -> group_step m (gid h) = Some m2 -> meet m1 m2.
Proof.
  intros R Hj S1 Hh Nh G2.
  pose proof (does_task improve final whole cells_of shape_of rule declare m j u m1 Hj S1) as E1.
  pose proof (does_group improve final whole cells_of shape_of rule declare m h m2 Hh Nh G2) as E2.
  pose proof (reached_next m m1 R E1) as R1. pose proof (reached_next m m2 R E2) as R2.
  destruct (gctx m R) as (W & P & X & L & Tr & I & Rt & Sh). destruct (gctx_rounds m R) as (Sb & _ & _).
  pose proof W as (T & Nm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A & _).
  assert (St : step_task m j u <> None) by (rewrite S1; discriminate).
  set (g := gid h) in *.
  assert (Hg : find_group m g = Some h) by (apply find_group_in; assumption).
  assert (Fg : found m g) by (unfold found; congruence).
  rewrite (group_step_plan m g) in G2. destruct (settled m g) eqn:Sg; [| discriminate]. rewrite Hg in G2.
  destruct (plan_of m g h) as [p |] eqn:Pl; [| discriminate]. simpl in G2. injection G2 as E. subst m2.
  assert (Ou : within m (group_of u) g = false) by (apply (step_outside m g j u m1 Sg Hj S1)).
  assert (Hu : In u (tasks m)) by (eapply nth_error_In; eassumption).
  assert (Fu : found m (group_of u)) by (apply (tasks_in m u W Hu)).
  assert (Nu : group_of u <> []) by (apply X; exact Hu).
  rewrite (step_decide improve final cells_of shape_of rule declare m j u Nm) in S1.
  destruct (decide m j u) as [e |] eqn:D; [| discriminate]. simpl in S1. injection S1 as E. subst m1.
  pose proof (task_in_plan m g h p u W Hg Nh Pl Hu Ou) as Hu2. apply In_nth_error in Hu2 as [j2 Hj2].
  destruct (task_after_plan m g h p j u e j2 R R2 Hg Nh Pl Hj St Ou Hj2 D) as [D2 Rs2].
  assert (E4 : does improve final whole cells_of shape_of rule declare (do_plan m g p) (do_edit (do_plan m g p) j2 (resolve m u e))).
  { apply (step_from improve final whole cells_of shape_of rule declare (do_plan m g p) j2 u e); [apply (gctx _ R2) | exact Hj2 | exact D2 | exact Rs2]. }
  destruct (resolve m u e) as [ts gn k ng nw ni | c why | c b r | c r pp v] eqn:Re.
  - (* a simple step *)
    unfold meet, at_most_one.
    pose proof (resolve_simple improve final cells_of shape_of rule declare laws m j u e ts gn k ng nw ni P X Hj D Re ltac:(apply (gctx _ R1))) as Sf.
    assert (K : kept_for m (do_edit m j (Simple ts gn k ng nw ni)) g)
      by (apply (kept_simple m j u ts gn k ng nw ni g W ltac:(apply (gctx _ R1)) Sb Tr ltac:(apply (gctx _ R1)) Rt Hj St Sf Fg Ou)).
    destruct (group_after m _ g h p R R1 K Hg Nh Sg Pl) as (p1 & Lk & E3).
    exists (do_plan (do_edit m j (Simple ts gn k ng nw ni)) g p1), (do_edit (do_plan m g p) j2 (Simple ts gn k ng nw ni)).
    split; [right; exact E3 | split; [right; exact E4 |]].
    apply (simple_plan_alike m g h p j u ts gn k ng nw ni p1 j2 R R1 R2 (reached_next _ _ R1 E3) (reached_next _ _ R2 E4) Hg Nh Pl Hj St Ou Sf Lk Hj2).
  - (* a drop of the attempt around the task *)
    unfold meet, at_most_one.
    pose proof (resolve_drop_group improve declare m u e c why Re) as Ec. subst c.
    destruct (attempt_of_props improve m (group_of u) T P Fu) as (WD & FD & _ & ND & _). specialize (ND Nu).
    destruct (within m g (attempt_of m (group_of u))) eqn:Wg.
    + (* the drop absorbs the group's step *)
      exists (do_edit m j (Drop (attempt_of m (group_of u)) why)), (do_edit (do_plan m g p) j2 (Drop (attempt_of m (group_of u)) why)).
      split; [left; reflexivity | split; [right; exact E4 |]].
      apply (proj1 (proj2 (alike_equiv whole cells_of shape_of rule declare))). simpl.
      apply (drop_absorbs_plan m g h p _ (Some why) (Refused taken_back) R R2 (proj1 (proj2 (proj1 (gctx _ R1)))) (proj1 (proj2 (proj1 (gctx _ (reached_next _ _ R2 E4))))) Hg Nh Pl FD ND Wg).
      intro E. rewrite <- E in WD. congruence.
    + assert (ODg : within m (attempt_of m (group_of u)) g = false).
      { destruct (within m (attempt_of m (group_of u)) g) eqn:E; [| reflexivity]. rewrite (within_trans m _ _ g T Fu WD E) in Ou. discriminate. }
      assert (OuH : within m (group_of u) (home m g) = false) by (apply (task_off_line m g j u W Sb Fg Hj St Ou)).
      assert (ODH : within m (attempt_of m (group_of u)) (home m g) = false).
      { destruct (within m (attempt_of m (group_of u)) (home m g)) eqn:E; [| reflexivity]. rewrite (within_trans m _ _ _ T Fu WD E) in OuH. discriminate. }
      assert (K : kept_for m (do_edit m j (Drop (attempt_of m (group_of u)) why)) g).
      { simpl. apply kept_ended; [exact W | apply (gctx _ R1) | exact I | exact Tr | apply (gctx _ R1) | exact Rt | exact Fg | exact FD | exact ND | exact ODH | exact Wg]. }
      destruct (group_after m _ g h p R R1 K Hg Nh Sg Pl) as (p1 & Lk & E3).
      exists (do_plan (do_edit m j (Drop (attempt_of m (group_of u)) why)) g p1), (do_edit (do_plan m g p) j2 (Drop (attempt_of m (group_of u)) why)).
      split; [right; exact E3 | split; [right; exact E4 |]].
      apply (drop_plan_alike m g h p j u why p1 j2 R R1 R2 (reached_next _ _ R1 E3) (proj1 (proj2 (proj1 (gctx _ (reached_next _ _ R2 E4))))) Hg Nh Pl Hj St ODg Wg Lk Hj2).
  - (* a block's question leaves *)
    unfold meet, at_most_one.
    destruct (resolve_leave improve declare m u e c b r Re) as [Ee Ec]. subst c e.
    destruct (decide_leave improve final cells_of shape_of rule declare m j u b r D) as (rest & Es & Ba).
    pose proof (leave_ok_of improve m j u b rest W P X Hj Es Ba) as Lo.
    pose proof Lo as (_ & _ & _ & _ & _ & _ & _ & Ngu & Fgu & Ugu & Bu).
    assert (Ogu : within m g (group_of u) = false).
    { apply (block_alone_iff whole cells_of shape_of rule declare) in Bu as (_ & B2 & _). pose proof (B2 h Hh) as S. fold g in S. unfold strictly in S.
      destruct (within m g (group_of u)) eqn:E; [| reflexivity]. destruct (same_path g (group_of u)) eqn:Es'; [| discriminate].
      apply same_path_true in Es'. rewrite Es', within_refl in Ou. discriminate. }
    pose proof (kept_leave m j u b r g R R1 Lo Fg Nh Ou Ogu) as K.
    destruct (group_after m _ g h p R R1 K Hg Nh Sg Pl) as (p1 & Lk & E3).
    exists (do_plan (do_edit m j (Leave (group_of u) b r)) g p1), (do_edit (do_plan m g p) j2 (Leave (group_of u) b r)).
    split; [right; exact E3 | split; [right; exact E4 |]].
    assert (Lo2 : leave_ok (do_plan m g p) j2 u).
    { destruct (gctx _ R2) as (W2 & P2 & X2 & _). destruct (decide_leave improve final cells_of shape_of rule declare _ j2 u b r D2) as (rest2 & Es2 & Ba2).
      apply (leave_ok_of improve _ j2 u b rest2 W2 P2 X2 Hj2 Es2 Ba2). }
    apply (leave_plan_alike m g h p j u b r p1 j2 R R1 R2 (reached_next _ _ R1 E3) (reached_next _ _ R2 E4) Hg Nh Pl Lo St Ou Ogu Lk Hj2 Lo2).
  - (* a round kept by its rule's answer *)
    apply (meet_kept_plan m j u e c r pp v g h p R Hj D Re Hg Nh Sg Pl Ou).
Qed.

End Kept.

Theorem diamond_groups m h hk m1 m2 :
  reached m -> gid h <> gid hk -> In h (groups m) -> In hk (groups m) -> gid h <> [] -> gid hk <> [] ->
  group_step m (gid h) = Some m1 -> group_step m (gid hk) = Some m2 -> meet m1 m2.
Proof.
  intros R Ne Hh Hk Nh Nk G1 G2.
  pose proof (does_group improve final whole cells_of shape_of rule declare m h m1 Hh Nh G1) as E1.
  pose proof (does_group improve final whole cells_of shape_of rule declare m hk m2 Hk Nk G2) as E2.
  pose proof (reached_next m m1 R E1) as R1. pose proof (reached_next m m2 R E2) as R2.
  destruct (gctx m R) as (W & P & _ & _ & _ & _ & Rt & _). destruct (gctx_rounds m R) as (Sb & _ & _).
  assert (S1 : group_step m (gid h) <> None) by (rewrite G1; discriminate).
  assert (S2 : group_step m (gid hk) <> None) by (rewrite G2; discriminate).
  destruct (group_step_reached m h m1 R Hh Nh G1) as (Sg & Hg & p & Pl & ->).
  destruct (group_step_reached m hk m2 R Hk Nk G2) as (Sk & Hgk & q & Ql & ->).
  set (g := gid h) in *. set (k := gid hk) in *.
  assert (Dk : deferring m hk = false) by (unfold plan_of in Ql; destruct (deferring m hk); [discriminate | reflexivity]).
  assert (Dg : deferring m h = false) by (unfold plan_of in Pl; destruct (deferring m h); [discriminate | reflexivity]).
  assert (Okg : within m k g = false) by (apply (settled_apart m g k hk Dk Sg Sk Hk eq_refl); congruence).
  assert (Ogk : within m g k = false) by (apply (settled_apart m k g h Dg Sk Sg Hh eq_refl); congruence).
  assert (Fk : found m k) by (unfold found; congruence). assert (Fg : found m g) by (unfold found; congruence).
  pose proof (proj1 W) as T.
  pose proof (kept_plan m g h p k R R1 Hg Nh Pl Fk Nk Ogk Okg (off_frame m k g W Sb Rt Fk Fg Nh S1 Ogk Okg)
                (fun Kt => home_off_trial_frame m g k W Sb Rt Fg Nh Kt Fk Nk S2 Ogk Okg)) as K1.
  pose proof (kept_plan m k hk q g R R2 Hgk Nk Ql Fg Nh Okg Ogk (off_frame m g k W Sb Rt Fg Fk Nk S2 Okg Ogk)
                (fun Kt => home_off_trial_frame m k g W Sb Rt Fk Nk Kt Fg Nh S1 Okg Ogk)) as K2.
  destruct (group_after m _ k hk q R R1 K1 Hgk Nk Sk Ql) as (q1 & Lq & E3).
  destruct (group_after m _ g h p R R2 K2 Hg Nh Sg Pl) as (p1 & Lp & E4).
  exists (do_plan (do_plan m g p) k q1), (do_plan (do_plan m k q) g p1).
  split; [right; exact E3 | split; [right; exact E4 |]].
  apply (plan_plan_alike m g h p k hk q p1 q1 R R1 R2 (reached_next _ _ R1 E3) (reached_next _ _ R2 E4) Hg Hgk Nh Nk Pl Ql Ogk Okg Sg Sk Lq Lp).
Qed.

End DiamondGroups.

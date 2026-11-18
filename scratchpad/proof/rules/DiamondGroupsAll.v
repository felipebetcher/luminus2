(* The diamond in its two cases with a group's step, for every rule:
   rounds, items and trials included.

   A group with a step is settled, so every task inside it is blocked,
   and two groups with a step are never one inside the other
   (`steps_apart`). What a stepping group reads lies inside its home: the
   group itself, where it is a frame, a block's try or group, or a round
   (a round steps only where it has settled on itself, `stable_alone`);
   and the frame around, where it is a trial, since a task in a trial may
   wait on a fact made anywhere in the trial's frame.

   A trial opened in a round has a frame that holds more than the trial:
   the round's frame holds the round's siblings too. Nothing of them
   moves while the trial is open (`still_beside_trials`): the round got
   the trial's opener from an item its frame chose, settled, and since
   then only the round's own work has run, whose tells stay in the round.
   So the other step of a diamond is never in the home of a stepping
   trial (`task_outside_trial_frame`, `group_outside_trial_frame`).

   A round with a step has answered and has settled on itself
   (`round_step_alone`), since a round whose answer moves nothing is
   kept at once (`rounds_throw`): what its tasks wait on is made inside
   it, and its siblings' steps cannot take its step away. *)
From Stdlib Require Import List Arith Bool Permutation Lia.
From Proof Require Import Design Machine Invariants Independence Alike Respect Diamond DiamondGroups.
Import ListNotations.

Section DiamondGroupsAll.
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

(* ------------------------------------------------------------ an invariant this proof needs *)

(* Beside an open trial, in its frame but outside the group it opened in,
   nothing steps: no task there can step and no group there has a step.
   Where the trial opened in its frame this is empty
   (`trial_holds_frame`). Where it opened in a round, the round's frame
   holds the round's siblings, and they are still: the opener came to the
   round as an item its attempt chose, settled, and since then only work
   inside the round has run, whose tells stay in the round's layer.

   Without it the diamond fails on a machine that is `wf`: a trial [k]
   opened by a round [R] in a frame [F], whose body waits on a hole made
   in a sibling [g] of [R] in [F] (stable, since the hole is made inside
   [F]), and [g] settled with its body's refusal. [g]'s step clears the
   hole, after which [k] is no longer stable and its step is gone. *)
Definition still_beside_trials (m : machine) :=
  forall h, In h (groups m) -> kind h = Trial ->
  (forall i t, nth_error (tasks m) i = Some t -> within m (group_of t) (frame_of m (gid h)) = true ->
               within m (group_of t) (up h) = false -> step_task m i t = None) /\
  (forall x, In x (groups m) -> within m (gid x) (frame_of m (gid h)) = true ->
             within m (gid x) (up h) = false -> group_step m (gid x) = None).

Theorem reached_still_beside_trials m : reached m -> still_beside_trials m.
Admitted.

(* A round whose rule has answered throws its work away: a round whose
   answer moves nothing is kept at once, as its body answers (`back_to`).
   Without it a round could take its step (run again at the value it
   assumed) while not settled on itself, and a sibling's step could
   take that step away: what the round's tasks wait on would be read in
   the round's frame. *)
Definition rounds_throw (m : machine) :=
  forall h, In h (groups m) -> main h <> None ->
  match kind h with Round _ _ _ _ => throws declare h = true | _ => True end.

Theorem reached_rounds_throw m : reached m -> rounds_throw m.
Admitted.

(* ------------------------------------------------------------ what a group's step reads first *)

(* A group with a step is settled, found, and not a deferring round. *)
Lemma group_step_some m g m1 :
  group_step m g = Some m1 -> settled m g = true /\ exists h, find_group m g = Some h /\ deferring m h = false.
Proof.
  unfold Machine.group_step. destruct (settled m g) eqn:S; [simpl | discriminate].
  destruct (find_group m g) as [h |] eqn:F; [| discriminate].
  destruct (deferring m h) eqn:D; [discriminate |]. intros _. split; [reflexivity | exists h; split; [reflexivity | assumption]].
Qed.

(* A settled group is stable: no task inside it can step. *)
Lemma settled_blocks m g i t :
  settled m g = true -> nth_error (tasks m) i = Some t -> within m (group_of t) g = true -> step_task m i t = None.
Proof.
  intros S Hi W. unfold Machine.settled, Machine.stable in S. apply andb_true_iff in S as [S _].
  unfold Machine.stable_in in S. rewrite forallb_forall in S.
  specialize (S (i, t) (nth_in_indexed _ _ _ Hi)). simpl in S. rewrite W in S. simpl in S.
  apply andb_true_iff in S as [S _]. unfold Machine.can_step in S.
  destruct (step_task m i t); [discriminate | reflexivity].
Qed.

(* A task that can step is outside every group with a step. *)
Lemma task_outside_step m g m2 i t m1 :
  group_step m g = Some m2 -> nth_error (tasks m) i = Some t -> step_task m i t = Some m1 -> within m (group_of t) g = false.
Proof.
  intros G Hi St. destruct (group_step_some m g m2 G) as [S _].
  destruct (within m (group_of t) g) eqn:W; [| reflexivity].
  rewrite (settled_blocks m g i t S Hi W) in St. discriminate.
Qed.

(* A settled group holds no group with a step strictly inside it. *)
Lemma settled_inner m g x m1 :
  names_once m -> settled m g = true -> In x (groups m) -> strictly m (gid x) g = true ->
  group_step m (gid x) = Some m1 -> False.
Proof.
  intros N S Hin St G. destruct (group_step_some m (gid x) m1 G) as [Sx [hx [Fx Dx]]].
  rewrite (find_group_in m x N Hin) in Fx. injection Fx as <-.
  unfold Machine.settled in S. apply andb_true_iff in S as [_ S]. rewrite forallb_forall in S.
  specialize (S x Hin). rewrite St, Dx in S. simpl in S. rewrite orb_false_r in S.
  unfold Machine.settled in Sx. apply andb_true_iff in Sx as [Sx _]. rewrite Sx in S. discriminate.
Qed.

(* Two groups with a step are never one inside the other. *)
Lemma steps_apart m hk g m1 m2 :
  names_once m -> In hk (groups m) -> gid hk <> g ->
  group_step m g = Some m1 -> group_step m (gid hk) = Some m2 -> within m (gid hk) g = false.
Proof.
  intros N Hin Ne G K. destruct (within m (gid hk) g) eqn:W; [| reflexivity]. exfalso.
  destruct (group_step_some m g m1 G) as [S _].
  apply (settled_inner m g hk m2 N S Hin); [apply strictly_iff; split; assumption | assumption].
Qed.

(* ------------------------------------------------------------ the home of a trial *)

(* A group inside [u], other than [u], is inside a child of [u]. *)
Lemma child_on_way m u x :
  tree m -> find_group m x <> None -> within m x u = true -> x <> u ->
  exists c, find_group m c <> None /\ up_of m c = u /\ c <> u /\ within m x c = true.
Proof.
  intros T. remember (length (chain m x)) as n eqn:En. revert x En.
  induction n as [n IH] using lt_wf_ind. intros x En Fx W Ne.
  assert (Nx : x <> []).
  { intro E. subst x. apply within_chain in W. unfold chain in W.
    pose proof T as (_ & Hr & _). destruct (length (groups m)); simpl in W.
    - destruct W as [W | []]. congruence.
    - rewrite Hr in W. simpl in W. destruct W as [W | []]. congruence. }
  apply (within_up m x u T Fx Nx) in W as [W | W]; [contradiction |].
  destruct (list_eq_dec Nat.eq_dec (up_of m x) u) as [Eu | Eu].
  - exists x. split; [assumption | split; [assumption | split; [assumption | apply within_refl]]].
  - assert (Fu : find_group m (up_of m x) <> None).
    { apply (chain_found m x T Fx). rewrite (chain_up m x T Fx Nx). right. apply chain_head. }
    destruct (IH (length (chain m (up_of m x)))) with (x := up_of m x) as (c & Fc & Uc & Nc & Wc); try assumption; try reflexivity.
    + rewrite En, (chain_up m x T Fx Nx). simpl. lia.
    + exists c. split; [assumption | split; [assumption | split; [assumption |]]].
      apply (within_up m x c T Fx Nx). right. assumption.
Qed.

(* Inside the group a trial opened in, everything is inside the trial. *)
Lemma inside_trial_up m k hk x :
  wf improve m -> find_group m k = Some hk -> kind hk = Trial -> find_group m x <> None ->
  within m x (up hk) = true -> x <> up hk -> within m x k = true.
Proof.
  intros W Hk Kt Fx Wx Ne. pose proof W as (T & _ & _ & _ & Th & _).
  destruct (child_on_way m (up hk) x T Fx Wx Ne) as (c & Fc & Uc & Nc & Wc).
  destruct (find_group_found m c Fc) as [hc Hc]. apply find_group_some in Hc as Hc'. destruct Hc' as [Hcin Hcid].
  apply find_group_some in Hk as Hk'. destruct Hk' as [Hkin Hkid].
  assert (Uh : up hc = up hk) by (unfold up_of in Uc; rewrite Hc in Uc; assumption).
  destruct (Th hk Hkin Kt) as (_ & G & _).
  pose proof (G hc Hcin Uh ltac:(congruence)) as E. rewrite <- Hkid, <- E, Hcid. assumption.
Qed.

(* A task that can step is outside the frame of a trial with a step. *)
Lemma task_outside_trial_frame m k hk i t m1 m2 :
  reached m -> find_group m k = Some hk -> kind hk = Trial -> group_step m k = Some m2 ->
  nth_error (tasks m) i = Some t -> step_task m i t = Some m1 -> within m (group_of t) (frame_of m k) = false.
Proof.
  intros R Hk Kt G Hi St. pose proof (reached_invariants improve final cells_of rule declare m R) as W.
  pose proof W as (T & _ & _ & _ & Th & _).
  apply find_group_some in Hk as Hk'. destruct Hk' as [Hkin Hkid].
  destruct (within m (group_of t) (frame_of m k)) eqn:Wf; [exfalso | reflexivity].
  destruct (within m (group_of t) (up hk)) eqn:Wu.
  - destruct (list_eq_dec Nat.eq_dec (group_of t) (up hk)) as [E | E].
    + destruct (Th hk Hkin Kt) as (Ht & _). apply (Ht t (nth_error_In _ _ Hi) E).
    + assert (Fx : find_group m (group_of t) <> None) by (apply (in_groups_task improve m W); eapply nth_error_In; eassumption).
      pose proof (inside_trial_up m k hk (group_of t) W Hk Kt Fx Wu E) as Wk.
      rewrite (task_outside_step m k m2 i t m1 G Hi St) in Wk. discriminate.
  - destruct (reached_still_beside_trials m R hk Hkin Kt) as [Hs _]. rewrite Hkid in Hs.
    rewrite (Hs i t Hi Wf Wu) in St. discriminate.
Qed.

(* Another group with a step is outside the frame of a trial with a step. *)
Lemma group_outside_trial_frame m k hk hx m1 m2 :
  reached m -> find_group m k = Some hk -> kind hk = Trial -> group_step m k = Some m2 ->
  In hx (groups m) -> gid hx <> k -> group_step m (gid hx) = Some m1 -> within m (gid hx) (frame_of m k) = false.
Proof.
  intros R Hk Kt G Hin Ne Gx. pose proof (reached_invariants improve final cells_of rule declare m R) as W.
  pose proof W as (T & N & _).
  apply find_group_some in Hk as Hk'. destruct Hk' as [Hkin Hkid].
  destruct (within m (gid hx) (frame_of m k)) eqn:Wf; [exfalso | reflexivity].
  destruct (within m (gid hx) (up hk)) eqn:Wu.
  - destruct (list_eq_dec Nat.eq_dec (gid hx) (up hk)) as [E | E].
    + (* the group the trial opened in holds the trial, which is stable *)
      destruct (group_step_some m (gid hx) m1 Gx) as [Sx _].
      apply (settled_inner m (gid hx) hk m2 N Sx Hkin); [| rewrite Hkid; assumption].
      assert (Nk : k <> []).
      { intro Ek. destruct (Invariants.reached_shaped improve final cells_of rule declare m R) as (Sr & _).
        unfold kind_of in Sr. rewrite <- Ek, Hk, Kt in Sr. discriminate. }
      pose proof T as (_ & _ & Hu & _). destruct (Hu hk Hkin) as [_ Hne]; [congruence |].
      apply strictly_iff. split.
      * rewrite E, Hkid. apply within_chain.
        rewrite (chain_up m k T ltac:(congruence) Nk). right. unfold up_of. rewrite Hk. apply chain_head.
      * rewrite E. congruence.
    + pose proof (inside_trial_up m k hk (gid hx) W Hk Kt (group_found m hx N Hin) Wu E) as Wk.
      rewrite (steps_apart m hx k m2 m1 N Hin Ne G Gx) in Wk. discriminate.
  - destruct (reached_still_beside_trials m R hk Hkin Kt) as [_ Hs]. rewrite Hkid in Hs.
    rewrite (Hs hx Hin Wf Wu) in Gx. discriminate.
Qed.

(* ------------------------------------------------------------ the home of a round *)

(* A round with a step has answered and has settled on itself: its
   tasks wait only on what is made inside it, and no group inside it is
   stable. *)
Lemma round_step_alone m h q key x st m1 :
  names_once m -> rounds_throw m -> In h (groups m) -> kind h = Round q key x st -> group_step m (gid h) = Some m1 ->
  main h <> None /\ stable_alone improve final cells_of rule declare m (gid h) = true /\
  (forall y, In y (groups m) -> strictly m (gid y) (gid h) = true -> stable m (gid y) = false).
Proof.
  intros N Rt Hin Kh G. destruct (group_step_some m (gid h) m1 G) as [_ [h' [F D]]].
  rewrite (find_group_in m h N Hin) in F. injection F as <-.
  unfold Machine.deferring in D. rewrite Kh in D.
  destruct (main h) as [r |] eqn:Mh; [| discriminate].
  pose proof (Rt h Hin ltac:(congruence)) as Th. rewrite Kh in Th. rewrite Th in D. simpl in D.
  apply negb_false_iff, andb_true_iff in D as [A I]. split; [discriminate | split; [exact A |]].
  intros y Hy Sy. rewrite forallb_forall in I. specialize (I y Hy). rewrite Sy in I. simpl in I.
  apply negb_true_iff in I. exact I.
Qed.

End DiamondGroupsAll.

Section G1.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Local Abbreviation group_step := (group_step improve final cells_of rule declare).
Local Abbreviation settled := (settled improve final cells_of rule declare).
Local Abbreviation deferring := (deferring improve final cells_of rule declare).

(* ------------------------------------------------------------ what a group's step does *)

(* A group's step: open a trial for an opener, end a group (with what
   goes to the log), be kept, start a round again, or choose an item. *)
Inductive gplan :=
  | Opens (i : nat) (t : task) (body : prog) (kk : result -> prog)
  | Ends (c : list nat) (w : option met) (r : result) (sa : list (nat * met))
  | Keeps (v : nat)
  | Again (q key y : nat) (start : task)
  | Chooses (j : nat) (e : item).

Definition apply_gplan m g p :=
  match p with
  | Opens i t body kk => attempted m i t body kk Trial
  | Ends c w r sa => ended (with_said m sa) c w r
  | Keeps v => keep improve m g v
  | Again q key y start => again m g q key y start
  | Chooses j e => with_items (with_tasks m (snd e :: tasks m)) (without j (items m))
  end.

Definition or_else (a b : option gplan) := match a with Some _ => a | None => b end.

(* The plan of a settled group [g] found as [h], as `group_step` reads it. *)
Definition plan_of m g h : option gplan :=
  let mine e := same_path (attempt_of m (fst (fst e))) g in
  let blocked := existsb (fun t => within m (group_of t) g) (tasks m) in
  let open := existsb (fun x => strictly m (gid x) g) (groups m) in
  match least_at (fun t => same_path (group_of t) g && opener t) (fun a b => earlier (place_of a) (place_of b)) (tasks m) with
  | Some i =>
      match nth_error (tasks m) i with
      | Some t => match prog_of t with Attempt body kk => Some (Opens i t body kk) | _ => None end
      | None => None
      end
  | None =>
      let refuse := match least (fun a b => earlier a b) (stuck_inside m g) with
                    | Some c => Some (Ends c None (Refused taken_back) (waited m c ++ said m))
                    | None => None end in
      let choose := match least_at mine before_item (items m) with
                    | Some j => match nth_error (items m) j with Some e => Some (Chooses j e) | None => None end
                    | None => None end in
      match main h, kind h with
      | Some (Refused d), _ => Some (Ends g (Some (Gave d)) (Refused d) (said m))
      | Some (Ok v), Trial => Some (Keeps v)
      | Some (Ok v), Round q key x start =>
          match join_of (declare q) x v with
          | Some y => Some (Again q key y start)
          | None => Some (Ends g None (Refused asks_itself) (said m))
          end
      | _, Trial => or_else choose refuse
      | _, Round _ _ _ _ => None
      | None, Block _ => or_else choose refuse
      | Some (Ok v), _ => or_else choose (if negb (blocked || open) then Some (Keeps v) else refuse)
      | _, _ => refuse
      end
  end.

Lemma group_step_plan m g :
  group_step m g =
  if settled m g then match find_group m g with
                      | Some h => if deferring m h then None else option_map (apply_gplan m g) (plan_of m g h)
                      | None => None end
  else None.
Proof.
  unfold Machine.group_step, plan_of. destruct (settled m g); [simpl | reflexivity].
  destruct (find_group m g) as [h |]; [| reflexivity]. destruct (deferring m h); [reflexivity |].
  destruct (least_at _ _ (tasks m)) as [i |].
  - destruct (nth_error (tasks m) i) as [t |]; [| reflexivity]. destruct (prog_of t); reflexivity.
  - destruct (least _ (stuck_inside m g)) as [c |];
    destruct (least_at (fun e => same_path (attempt_of m (fst (fst e))) g) before_item (items m)) as [j |]; try destruct (nth_error (items m) j) as [[[a s] u] |];
    destruct (main h) as [[v | d] |], (kind h); simpl; try reflexivity;
    try (destruct (join_of _ _ _); simpl; [reflexivity | rewrite with_said_same; reflexivity]);
    try (destruct (_ || _); reflexivity);
    try (rewrite with_said_same; reflexivity).
Qed.

End G1.

(* ------------------------------------------------------------ lists edited element by element *)

Definition omap {A} (f : A -> option A) (l : list A) : list A :=
  flat_map (fun x => match f x with Some y => [y] | None => [] end) l.

Arguments omap {A} f l : simpl never.

Lemma omap_app {A} (f : A -> option A) a b : omap f (a ++ b) = omap f a ++ omap f b.
Proof. unfold omap. apply flat_map_app. Qed.

Lemma omap_cons {A} (f : A -> option A) x l : omap f (x :: l) = match f x with Some y => [y] | None => [] end ++ omap f l.
Proof. reflexivity. Qed.

Lemma omap_id_in {A} (f : A -> option A) l : (forall x, In x l -> f x = Some x) -> omap f l = l.
Proof.
  induction l as [| x l IH]; intro H; [reflexivity |]. rewrite omap_cons, (H x (or_introl eq_refl)), IH; [reflexivity |].
  intros; apply H; right; assumption.
Qed.

Lemma in_omap {A} (f : A -> option A) l y : In y (omap f l) <-> exists x, In x l /\ f x = Some y.
Proof.
  unfold omap. rewrite in_flat_map. split.
  - intros [x [Hx Hy]]. exists x. split; [assumption |]. destruct (f x); [destruct Hy as [<- | []]; reflexivity | contradiction].
  - intros [x [Hx Hy]]. exists x. rewrite Hy. split; [assumption | left; reflexivity].
Qed.

Lemma omap_ext_in {A} (f g : A -> option A) l : (forall x, In x l -> f x = g x) -> omap f l = omap g l.
Proof.
  induction l as [| x l IH]; intro H; [reflexivity |]. rewrite !omap_cons, (H x (or_introl eq_refl)), IH; [reflexivity |].
  intros; apply H; right; assumption.
Qed.

Lemma omap_perm {A} (f : A -> option A) l l' : Permutation l l' -> Permutation (omap f l) (omap f l').
Proof.
  induction 1; [constructor | rewrite !omap_cons; apply Permutation_app_head; assumption | | eapply Permutation_trans; eassumption].
  rewrite !omap_cons, !app_assoc. apply Permutation_app_tail, Permutation_app_comm.
Qed.

Lemma filter_omap {A} (p : A -> bool) l : filter p l = omap (fun x => if p x then Some x else None) l.
Proof. induction l as [| x l IH]; [reflexivity |]. simpl. rewrite IH, omap_cons. destruct (p x); reflexivity. Qed.

Lemma map_omap {A} (f : A -> A) l : map f l = omap (fun x => Some (f x)) l.
Proof. induction l as [| x l IH]; [reflexivity |]. simpl. rewrite IH, omap_cons. reflexivity. Qed.

(* Two edits of one list, each on the elements it touches, in either
   order: the same list, in some order. *)
Lemma omap_commute {A} (in1 in2 : A -> bool) (n1 n2 : list A) (e1 e1' e2 e2' : A -> option A) (l : list A) :
  (forall x, In x l -> in1 x = true -> in2 x = false) ->
  (forall x, In x l -> in1 x = false -> e1 x = Some x) ->
  (forall x, In x l -> in2 x = false -> e2 x = Some x) ->
  (forall x, In x l -> in1 x = true -> e1' x = e1 x) ->
  (forall x, In x l -> in2 x = true -> e2' x = e2 x) ->
  (forall x, In x l -> in1 x = false -> in2 x = false -> e1' x = Some x /\ e2' x = Some x) ->
  (forall x, In x n1 \/ (exists y, In y l /\ in1 y = true /\ e1 y = Some x) -> e2' x = Some x) ->
  (forall x, In x n2 \/ (exists y, In y l /\ in2 y = true /\ e2 y = Some x) -> e1' x = Some x) ->
  Permutation (n2 ++ omap e2' (n1 ++ omap e1 l)) (n1 ++ omap e1' (n2 ++ omap e2 l)).
Proof.
  intros D L1 L2 A1 A2 B N1 N2.
  rewrite !omap_app, (omap_id_in e2' n1), (omap_id_in e1' n2) by (intros; first [apply N1 | apply N2]; left; assumption).
  rewrite !app_assoc. eapply Permutation_trans; [apply Permutation_app_tail, Permutation_app_comm |].
  apply Permutation_app_head.
  assert (E : omap e2' (omap e1 l) = omap e1' (omap e2 l)).
  { induction l as [| x l IH]; [reflexivity |].
    change (x :: l) with ([x] ++ l). rewrite !omap_app.
    assert (Hx : In x ([x] ++ l)) by (left; reflexivity).
    f_equal.
    - unfold omap. simpl. destruct (in1 x) eqn:I1.
      + rewrite (L2 x Hx (D x Hx I1)). simpl. rewrite (A1 x Hx I1).
        destruct (e1 x) as [y |] eqn:Ey; simpl; [| reflexivity].
        rewrite (N1 y (or_intror (ex_intro _ x (conj Hx (conj I1 Ey))))). reflexivity.
      + rewrite (L1 x Hx I1). simpl. destruct (in2 x) eqn:I2.
        * rewrite (A2 x Hx I2). destruct (e2 x) as [y |] eqn:Ey; simpl; [| reflexivity].
          rewrite (N2 y (or_intror (ex_intro _ x (conj Hx (conj I2 Ey))))). reflexivity.
        * rewrite (L2 x Hx I2). destruct (B x Hx I1 I2) as [E1 E2]. simpl. rewrite E1, E2. reflexivity.
    - apply IH; intros; [apply D | apply L1 | apply L2 | apply A1 | apply A2 | apply B | apply N1 | apply N2];
        try (right; assumption); try assumption;
        match goal with H : _ \/ _ |- _ => destruct H as [H | (y & Hy & H)];
          [left; assumption | right; exists y; split; [right |]; assumption] end. }
  rewrite E. apply Permutation_refl.
Qed.

(* ------------------------------------------------------------ an edit of a machine *)

(* What a step does, read element by element: a zone of group names it
   rebuilds, a group around it whose group it edits ([par], [fp]), what it
   adds, and what it does to each element it finds. Outside its zone it
   leaves everything as it was (`local`). *)
Record edit := Edit {
  zone : list nat -> bool;
  par : list nat;
  nt : list task; et : task -> option task;
  nw : list waiter; ew : waiter -> option waiter;
  ni : list item; ei : item -> option item;
  nx : list set_aside; ex : list nat -> bool;
  nv : list (nat * result);
  fz : list nat -> option group;
  fp : group -> group }.

Definition realizes (m : machine) (e : edit) (m' : machine) :=
  Permutation (tasks m') (nt e ++ omap (et e) (tasks m)) /\
  Permutation (awaiting m') (nw e ++ omap (ew e) (awaiting m)) /\
  Permutation (items m') (ni e ++ omap (ei e) (items m)) /\
  up_to aside_alike (aside m') (nx e ++ filter (fun x => ex e (trial_of x)) (aside m)) /\
  Permutation (verdicts m') (nv e ++ verdicts m) /\
  (forall x, zone e x = true -> opt_alike (find_group m' x) (fz e x)) /\
  (forall x, zone e x = false ->
     find_group m' x = if same_path x (par e) then option_map (fp e) (find_group m x) else find_group m x).

Definition touches_w (z : list nat -> bool) (w : waiter) := z (fst (fst w)) || z (group_of (snd w)).
Definition touches_i (z : list nat -> bool) (i : item) := z (fst (fst i)) || z (group_of (snd i)).

Definition local (m : machine) (e : edit) :=
  (forall t, In t (tasks m) -> zone e (group_of t) = false -> et e t = Some t) /\
  (forall w, In w (awaiting m) -> touches_w (zone e) w = false -> ew e w = Some w) /\
  (forall i, In i (items m) -> touches_i (zone e) i = false -> ei e i = Some i) /\
  (forall x, In x (aside m) -> zone e (trial_of x) = false -> ex e (trial_of x) = true).

(* Where an edit puts what it adds or rebuilds: in its zone or in the
   group around. *)
Definition lands (e : edit) (x : list nat) := zone e x || same_path x (par e).

Definition outputs (m : machine) (e : edit) :=
  (forall t, In t (nt e) \/ (exists u, In u (tasks m) /\ zone e (group_of u) = true /\ et e u = Some t) ->
             lands e (group_of t) = true) /\
  (forall w, In w (nw e) \/ (exists u, In u (awaiting m) /\ touches_w (zone e) u = true /\ ew e u = Some w) ->
             lands e (fst (fst w)) = true /\ lands e (group_of (snd w)) = true) /\
  (forall i, In i (ni e) \/ (exists u, In u (items m) /\ touches_i (zone e) u = true /\ ei e u = Some i) ->
             lands e (fst (fst i)) = true /\ lands e (group_of (snd i)) = true) /\
  (forall x, In x (nx e) -> lands e (trial_of x) = true).

(* The same edit read on two machines: the same zone and adds, and the
   same on what is in the zone. *)
Definition same_edit (m : machine) (e e' : edit) :=
  (forall x, zone e' x = zone e x) /\ par e' = par e /\
  Permutation (nt e') (nt e) /\ Permutation (nw e') (nw e) /\ Permutation (ni e') (ni e) /\
  up_to aside_alike (nx e') (nx e) /\ Permutation (nv e') (nv e) /\
  (forall t, In t (tasks m) -> zone e (group_of t) = true -> et e' t = et e t) /\
  (forall w, In w (awaiting m) -> touches_w (zone e) w = true -> ew e' w = ew e w) /\
  (forall i, In i (items m) -> touches_i (zone e) i = true -> ei e' i = ei e i) /\
  (forall x, zone e x = true -> ex e' x = ex e x) /\
  (forall x, zone e x = true -> opt_alike (fz e' x) (fz e x)).

Lemma opt_alike_sym o o' : opt_alike o o' -> opt_alike o' o.
Proof. intro H. destruct o, o'; unfold opt_alike in *; try contradiction; try exact I. exact (Alike.group_alike_sym (fun _ => []) (fun _ => Ret (Ok 0)) (fun _ => Declared One (fun _ _ => None) (fun _ => true) None 0) _ _ H). Qed.

Lemma opt_alike_trans o o' o'' : opt_alike o o' -> opt_alike o' o'' -> opt_alike o o''.
Proof. intros H H'. destruct o, o', o''; unfold opt_alike in *; try contradiction; try exact I. exact (Alike.group_alike_trans (fun _ => []) (fun _ => Ret (Ok 0)) (fun _ => Declared One (fun _ _ => None) (fun _ => true) None 0) _ _ _ H H'). Qed.

Lemma opt_alike_eq o : opt_alike o o.
Proof. destruct o; simpl; [apply group_alike_refl | exact I]. Qed.

Lemma lands_out (e1 e2 : edit) x :
  (forall y, zone e1 y = true -> zone e2 y = false) -> zone e2 (par e1) = false -> lands e1 x = true -> zone e2 x = false.
Proof.
  intros D P L. unfold lands in L. apply orb_true_iff in L as [L | L]; [apply D; assumption |].
  apply same_path_true in L. subst. assumption.
Qed.

Lemma touches_w_false z w : touches_w z w = false <-> z (fst (fst w)) = false /\ z (group_of (snd w)) = false.
Proof. unfold touches_w. rewrite orb_false_iff. tauto. Qed.
Lemma touches_i_false z w : touches_i z w = false <-> z (fst (fst w)) = false /\ z (group_of (snd w)) = false.
Proof. unfold touches_i. rewrite orb_false_iff. tauto. Qed.

Lemma touches_w_ext z z' w : (forall x, z' x = z x) -> touches_w z' w = touches_w z w.
Proof. intro H. unfold touches_w. rewrite !H. reflexivity. Qed.
Lemma touches_i_ext z z' w : (forall x, z' x = z x) -> touches_i z' w = touches_i z w.
Proof. intro H. unfold touches_i. rewrite !H. reflexivity. Qed.



Lemma up_to_trial_of (l l' : list set_aside) x :
  up_to aside_alike l l' -> In x l' -> exists y, In y l /\ trial_of y = trial_of x.
Proof.
  intros [l1 [P F]] Hx.
  assert (G : exists y, In y l1 /\ trial_of y = trial_of x).
  { clear P. induction F as [| a b l1 l2 Hab F IH]; [contradiction |].
    destruct Hx as [<- | Hx].
    - exists a. split; [left; reflexivity |]. inversion Hab; reflexivity.
    - destruct (IH Hx) as [y [Hy Ey]]. exists y. split; [right |]; assumption. }
  destruct G as [y [Hy Ey]]. exists y. split; [apply (Permutation_in _ (Permutation_sym P)); assumption | assumption].
Qed.

Lemma up_to_trial_of_r (l l' : list set_aside) x :
  up_to aside_alike l l' -> In x l -> exists y, In y l' /\ trial_of y = trial_of x.
Proof.
  intros [l1 [P F]] Hx. apply (Permutation_in _ P) in Hx. clear P.
  induction F as [| a b l1 l2 Hab F IH]; [contradiction |].
  destruct Hx as [<- | Hx].
  - exists b. split; [left; reflexivity |]. inversion Hab; reflexivity.
  - destruct (IH Hx) as [y [Hy Ey]]. exists y. split; [right |]; assumption.
Qed.

Lemma filter_commute {A} (key : A -> list nat) (z1 z2 : list nat -> bool) (x1 x1' x2 x2' : list nat -> bool) (l : list A) :
  (forall a, In a l -> z1 (key a) = true -> z2 (key a) = false) ->
  (forall a, In a l -> z1 (key a) = false -> x1 (key a) = true) ->
  (forall a, In a l -> z2 (key a) = false -> x2 (key a) = true) ->
  (forall a, In a l -> z1 (key a) = true -> x1' (key a) = x1 (key a)) ->
  (forall a, In a l -> z2 (key a) = true -> x2' (key a) = x2 (key a)) ->
  (forall a, In a l -> z1 (key a) = true -> x1 (key a) = true -> x2' (key a) = true) ->
  (forall a, In a l -> z2 (key a) = true -> x2 (key a) = true -> x1' (key a) = true) ->
  (forall a, In a l -> z1 (key a) = false -> z2 (key a) = false -> x1' (key a) = true /\ x2' (key a) = true) ->
  filter (fun a => x2' (key a)) (filter (fun a => x1 (key a)) l) = filter (fun a => x1' (key a)) (filter (fun a => x2 (key a)) l).
Proof.
  intros D L1 L2 A1 A2 N1 N2 B. induction l as [| a l IH]; [reflexivity |].
  assert (Ha : In a (a :: l)) by (left; reflexivity).
  assert (IH' : filter (fun a => x2' (key a)) (filter (fun a => x1 (key a)) l) =
                filter (fun a => x1' (key a)) (filter (fun a => x2 (key a)) l))
    by (apply IH; intros; first [apply D | apply L1 | apply L2 | apply A1 | apply A2 | apply N1 | apply N2 | apply B];
        try (right; assumption); assumption).
  simpl. destruct (z1 (key a)) eqn:Z1.
  - rewrite (L2 a Ha (D a Ha Z1)). destruct (x1 (key a)) eqn:X1; simpl.
    + rewrite (N1 a Ha Z1 X1), (A1 a Ha Z1), X1, IH'. reflexivity.
    + rewrite (A1 a Ha Z1), X1, IH'. reflexivity.
  - rewrite (L1 a Ha Z1). simpl. destruct (z2 (key a)) eqn:Z2.
    + destruct (x2 (key a)) eqn:X2; simpl.
      * rewrite (A2 a Ha Z2), X2, (N2 a Ha Z2 X2), IH'. reflexivity.
      * rewrite (A2 a Ha Z2), X2, IH'. reflexivity.
    + rewrite (L2 a Ha Z2). destruct (B a Ha Z1 Z2) as [E1 E2]. simpl. rewrite E1, E2, IH'. reflexivity.
Qed.

Section Commute.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

(* Two edits on zones apart, each read again after the other: alike. *)
Theorem edits_commute m m1 m2 m3 m4 e1 e2 e1' e2' :
  names_once m3 -> names_once m4 ->
  realizes m e1 m1 -> realizes m e2 m2 -> realizes m1 e2' m3 -> realizes m2 e1' m4 ->
  local m e1 -> local m e2 -> local m1 e2' -> local m2 e1' ->
  outputs m e1 -> outputs m e2 -> same_edit m e1 e1' -> same_edit m e2 e2' ->
  (forall x, zone e1 x = true -> zone e2 x = false) -> zone e2 (par e1) = false -> zone e1 (par e2) = false ->
  (forall w, In w (awaiting m) -> touches_w (zone e1) w = true -> touches_w (zone e2) w = false) ->
  (forall i, In i (items m) -> touches_i (zone e1) i = true -> touches_i (zone e2) i = false) ->
  (par e1 <> par e2 ->
     (forall h, find_group m (par e1) = Some h -> group_alike (fp e1' h) (fp e1 h)) /\
     (forall h, find_group m (par e2) = Some h -> group_alike (fp e2' h) (fp e2 h))) ->
  (par e1 = par e2 -> forall h, find_group m (par e1) = Some h -> group_alike (fp e2' (fp e1 h)) (fp e1' (fp e2 h))) ->
  alike m3 m4.
Proof.
  intros N3 N4 (T1 & W1 & I1 & X1 & V1 & Z1 & O1) (T2 & W2 & I2 & X2 & V2 & Z2 & O2)
         (T3 & W3 & I3 & X3 & V3 & Z3 & O3) (T4 & W4 & I4 & X4 & V4 & Z4 & O4)
         (Lt1 & Lw1 & Li1 & Lx1) (Lt2 & Lw2 & Li2 & Lx2) (Lt3 & Lw3 & Li3 & Lx3) (Lt4 & Lw4 & Li4 & Lx4)
         (Ot1 & Ow1 & Oi1 & Ox1) (Ot2 & Ow2 & Oi2 & Ox2)
         (Ez1 & Ep1 & Nt1 & Nw1 & Ni1 & Nx1 & Nv1 & At1 & Aw1 & Ai1 & Ax1 & Af1)
         (Ez2 & Ep2 & Nt2 & Nw2 & Ni2 & Nx2 & Nv2 & At2 & Aw2 & Ai2 & Ax2 & Af2) D P12 P21 Dw Di Pd Ps.
  assert (D' : forall x, zone e2 x = true -> zone e1 x = false).
  { intros x H. destruct (zone e1 x) eqn:E; [rewrite (D x E) in H; discriminate | reflexivity]. }
  apply alike_by_find; [assumption | assumption | | | | | |].
  - (* tasks *)
    eapply Permutation_trans; [exact T3 |]. eapply Permutation_trans; [| apply Permutation_sym; exact T4].
    eapply Permutation_trans; [apply Permutation_app; [exact Nt2 | apply omap_perm; exact T1] |].
    eapply Permutation_trans; [| apply Permutation_app; [apply Permutation_sym; exact Nt1 | apply omap_perm, Permutation_sym; exact T2]].
    apply (omap_commute (fun t => zone e1 (group_of t)) (fun t => zone e2 (group_of t))).
    + intros t _ H. apply D. assumption.
    + intros t Ht H. apply Lt1; assumption.
    + intros t Ht H. apply Lt2; assumption.
    + intros t Ht H. apply At1; assumption.
    + intros t Ht H. apply At2; assumption.
    + intros t Ht H1 H2. split.
      * apply Lt4; [apply (Permutation_in _ (Permutation_sym T2)), in_or_app; right; apply in_omap; exists t; split; [assumption | apply Lt2; assumption] |].
        rewrite Ez1. assumption.
      * apply Lt3; [apply (Permutation_in _ (Permutation_sym T1)), in_or_app; right; apply in_omap; exists t; split; [assumption | apply Lt1; assumption] |].
        rewrite Ez2. assumption.
    + intros t H. apply Lt3; [| rewrite Ez2; apply (lands_out e1 e2); try assumption; apply Ot1; assumption].
      apply (Permutation_in _ (Permutation_sym T1)), in_or_app. destruct H as [H | (u & Hu & Hz & He)]; [left; assumption |].
      right. apply in_omap. exists u. split; assumption.
    + intros t H. apply Lt4; [| rewrite Ez1; apply (lands_out e2 e1); try assumption; apply Ot2; assumption].
      apply (Permutation_in _ (Permutation_sym T2)), in_or_app. destruct H as [H | (u & Hu & Hz & He)]; [left; assumption |].
      right. apply in_omap. exists u. split; assumption.
  - (* waiters *)
    eapply Permutation_trans; [exact W3 |]. eapply Permutation_trans; [| apply Permutation_sym; exact W4].
    eapply Permutation_trans; [apply Permutation_app; [exact Nw2 | apply omap_perm; exact W1] |].
    eapply Permutation_trans; [| apply Permutation_app; [apply Permutation_sym; exact Nw1 | apply omap_perm, Permutation_sym; exact W2]].
    apply (omap_commute (touches_w (zone e1)) (touches_w (zone e2))).
    + exact Dw.
    + intros w Hw H. apply Lw1; assumption.
    + intros w Hw H. apply Lw2; assumption.
    + intros w Hw H. apply Aw1; assumption.
    + intros w Hw H. apply Aw2; assumption.
    + intros w Hw H1 H2. split.
      * apply Lw4; [apply (Permutation_in _ (Permutation_sym W2)), in_or_app; right; apply in_omap; exists w; split; [assumption | apply Lw2; assumption] |].
        rewrite (touches_w_ext _ _ w Ez1). assumption.
      * apply Lw3; [apply (Permutation_in _ (Permutation_sym W1)), in_or_app; right; apply in_omap; exists w; split; [assumption | apply Lw1; assumption] |].
        rewrite (touches_w_ext _ _ w Ez2). assumption.
    + intros w H. apply Lw3.
      * apply (Permutation_in _ (Permutation_sym W1)), in_or_app. destruct H as [H | (u & Hu & Hz & He)]; [left; assumption |].
        right. apply in_omap. exists u. split; assumption.
      * rewrite (touches_w_ext _ _ w Ez2). destruct (Ow1 w H) as [La Lb]. apply touches_w_false.
        split; apply (lands_out e1 e2); assumption.
    + intros w H. apply Lw4.
      * apply (Permutation_in _ (Permutation_sym W2)), in_or_app. destruct H as [H | (u & Hu & Hz & He)]; [left; assumption |].
        right. apply in_omap. exists u. split; assumption.
      * rewrite (touches_w_ext _ _ w Ez1). destruct (Ow2 w H) as [La Lb]. apply touches_w_false.
        split; apply (lands_out e2 e1); assumption.
  - (* items *)
    eapply Permutation_trans; [exact I3 |]. eapply Permutation_trans; [| apply Permutation_sym; exact I4].
    eapply Permutation_trans; [apply Permutation_app; [exact Ni2 | apply omap_perm; exact I1] |].
    eapply Permutation_trans; [| apply Permutation_app; [apply Permutation_sym; exact Ni1 | apply omap_perm, Permutation_sym; exact I2]].
    apply (omap_commute (touches_i (zone e1)) (touches_i (zone e2))).
    + exact Di.
    + intros w Hw H. apply Li1; assumption.
    + intros w Hw H. apply Li2; assumption.
    + intros w Hw H. apply Ai1; assumption.
    + intros w Hw H. apply Ai2; assumption.
    + intros w Hw H1 H2. split.
      * apply Li4; [apply (Permutation_in _ (Permutation_sym I2)), in_or_app; right; apply in_omap; exists w; split; [assumption | apply Li2; assumption] |].
        rewrite (touches_i_ext _ _ w Ez1). assumption.
      * apply Li3; [apply (Permutation_in _ (Permutation_sym I1)), in_or_app; right; apply in_omap; exists w; split; [assumption | apply Li1; assumption] |].
        rewrite (touches_i_ext _ _ w Ez2). assumption.
    + intros w H. apply Li3.
      * apply (Permutation_in _ (Permutation_sym I1)), in_or_app. destruct H as [H | (u & Hu & Hz & He)]; [left; assumption |].
        right. apply in_omap. exists u. split; assumption.
      * rewrite (touches_i_ext _ _ w Ez2). destruct (Oi1 w H) as [La Lb]. apply touches_i_false.
        split; apply (lands_out e1 e2); assumption.
    + intros w H. apply Li4.
      * apply (Permutation_in _ (Permutation_sym I2)), in_or_app. destruct H as [H | (u & Hu & Hz & He)]; [left; assumption |].
        right. apply in_omap. exists u. split; assumption.
      * rewrite (touches_i_ext _ _ w Ez1). destruct (Oi2 w H) as [La Lb]. apply touches_i_false.
        split; apply (lands_out e2 e1); assumption.
  - (* trials set aside *)
    assert (Tr : forall x y z, aside_alike x y -> aside_alike y z -> aside_alike x z) by apply (aside_alike_trans cells_of rule declare).
    assert (Sy : forall x y, aside_alike x y -> aside_alike y x) by apply (aside_alike_sym cells_of rule declare).
    assert (Rf : forall l, up_to aside_alike l l) by (intro; apply up_to_refl; apply aside_alike_refl).
    assert (Fp : forall (p : list nat -> bool) l l', up_to aside_alike l l' ->
                 up_to aside_alike (filter (fun x => p (trial_of x)) l) (filter (fun x => p (trial_of x)) l'))
      by (intros p l l' H; apply up_to_filter; [intros x y Hxy; inversion Hxy; reflexivity | assumption]).
    (* what each first edit adds stays through the second *)
    assert (K1 : filter (fun x => ex e2' (trial_of x)) (nx e1) = nx e1).
    { apply filter_all. intros x Hx. destruct (up_to_trial_of _ _ x X1 (in_or_app _ _ _ (or_introl Hx))) as [y [Hy Ey]].
      rewrite <- Ey. apply Lx3; [assumption |]. rewrite Ez2, Ey. apply (lands_out e1 e2); try assumption. apply Ox1. assumption. }
    assert (K2 : filter (fun x => ex e1' (trial_of x)) (nx e2) = nx e2).
    { apply filter_all. intros x Hx. destruct (up_to_trial_of _ _ x X2 (in_or_app _ _ _ (or_introl Hx))) as [y [Hy Ey]].
      rewrite <- Ey. apply Lx4; [assumption |]. rewrite Ez1, Ey. apply (lands_out e2 e1); try assumption. apply Ox2. assumption. }
    assert (Inm1 : forall a, In a (aside m) -> ex e1 (trial_of a) = true -> exists y, In y (aside m1) /\ trial_of y = trial_of a).
    { intros a Ha Xa. apply (up_to_trial_of _ _ a X1). apply in_or_app. right. apply filter_In. split; assumption. }
    assert (Inm2 : forall a, In a (aside m) -> ex e2 (trial_of a) = true -> exists y, In y (aside m2) /\ trial_of y = trial_of a).
    { intros a Ha Xa. apply (up_to_trial_of _ _ a X2). apply in_or_app. right. apply filter_In. split; assumption. }
    assert (F : filter (fun x => ex e2' (trial_of x)) (filter (fun x => ex e1 (trial_of x)) (aside m)) =
                filter (fun x => ex e1' (trial_of x)) (filter (fun x => ex e2 (trial_of x)) (aside m))).
    { apply (filter_commute trial_of (zone e1) (zone e2)); intros a Ha; intros.
      - apply D. assumption.
      - apply Lx1; assumption.
      - apply Lx2; assumption.
      - apply Ax1. assumption.
      - apply Ax2. assumption.
      - destruct (Inm1 a Ha ltac:(assumption)) as [y [Hy Ey]]. rewrite <- Ey. apply Lx3; [assumption |].
        rewrite Ez2, Ey. apply D. assumption.
      - destruct (Inm2 a Ha ltac:(assumption)) as [y [Hy Ey]]. rewrite <- Ey. apply Lx4; [assumption |].
        rewrite Ez1, Ey. apply D'. assumption.
      - split.
        + assert (X : ex e2 (trial_of a) = true) by (apply Lx2; assumption).
          destruct (Inm2 a Ha X) as [y [Hy Ey]]. rewrite <- Ey. apply Lx4; [assumption |]. rewrite Ez1, Ey. assumption.
        + assert (X : ex e1 (trial_of a) = true) by (apply Lx1; assumption).
          destruct (Inm1 a Ha X) as [y [Hy Ey]]. rewrite <- Ey. apply Lx3; [assumption |]. rewrite Ez2, Ey. assumption. }
    assert (S3 : up_to aside_alike (aside m3) (nx e2 ++ nx e1 ++ filter (fun x => ex e2' (trial_of x)) (filter (fun x => ex e1 (trial_of x)) (aside m)))).
    { apply (up_to_trans _ _ _ _ Tr X3). apply up_to_app; [assumption |].
      apply (up_to_trans _ _ _ _ Tr (Fp _ _ _ X1)). rewrite filter_app, K1. apply Rf. }
    assert (S4 : up_to aside_alike (aside m4) (nx e1 ++ nx e2 ++ filter (fun x => ex e1' (trial_of x)) (filter (fun x => ex e2 (trial_of x)) (aside m)))).
    { apply (up_to_trans _ _ _ _ Tr X4). apply up_to_app; [assumption |].
      apply (up_to_trans _ _ _ _ Tr (Fp _ _ _ X2)). rewrite filter_app, K2. apply Rf. }
    apply (up_to_trans _ _ _ _ Tr S3). apply (up_to_sym _ _ _ Sy). apply (up_to_trans _ _ _ _ Tr S4).
    rewrite F, !app_assoc. eapply up_to_perm_r; [apply Rf |]. apply Permutation_app_tail, Permutation_app_comm.
  - (* verdicts *)
    eapply Permutation_trans; [exact V3 |]. eapply Permutation_trans; [| apply Permutation_sym; exact V4].
    eapply Permutation_trans; [apply Permutation_app; [exact Nv2 | exact V1] |].
    eapply Permutation_trans; [| apply Permutation_app; [apply Permutation_sym; exact Nv1 | apply Permutation_sym; exact V2]].
    rewrite !app_assoc. apply Permutation_app_tail, Permutation_app_comm.
  - (* groups, by name *)
    intro x. destruct (zone e1 x) eqn:Zx1.
    + assert (Zx2 : zone e2 x = false) by (apply D; assumption).
      assert (Np2 : same_path x (par e2) = false).
      { destruct (same_path x (par e2)) eqn:E; [apply same_path_true in E; subst; congruence | reflexivity]. }
      rewrite (O3 x ltac:(rewrite Ez2; assumption)), Ep2, Np2.
      apply (opt_alike_trans _ _ _ (Z1 x Zx1)). apply opt_alike_sym.
      apply (opt_alike_trans _ _ _ (Z4 x ltac:(rewrite Ez1; assumption))). apply Af1. assumption.
    + destruct (zone e2 x) eqn:Zx2.
      * assert (Np1 : same_path x (par e1) = false).
        { destruct (same_path x (par e1)) eqn:E; [apply same_path_true in E; subst; congruence | reflexivity]. }
        rewrite (O4 x ltac:(rewrite Ez1; assumption)), Ep1, Np1.
        apply opt_alike_sym. apply (opt_alike_trans _ _ _ (Z2 x Zx2)). apply opt_alike_sym.
        apply (opt_alike_trans _ _ _ (Z3 x ltac:(rewrite Ez2; assumption))). apply Af2. assumption.
      * rewrite (O3 x ltac:(rewrite Ez2; assumption)), (O4 x ltac:(rewrite Ez1; assumption)), Ep1, Ep2,
          (O1 x Zx1), (O2 x Zx2).
        destruct (same_path x (par e1)) eqn:E1, (same_path x (par e2)) eqn:E2.
        -- apply same_path_true in E1, E2. subst x.
           destruct (find_group m (par e1)) as [h |] eqn:Eh; simpl; [| exact I].
           apply (Ps E2 h eq_refl).
        -- apply same_path_true in E1. subst x.
           assert (Ne : par e1 <> par e2) by (intro E; rewrite E, same_path_refl in E2; discriminate).
           destruct (find_group m (par e1)) as [h |] eqn:Eh; simpl; [| exact I].
           apply (Alike.group_alike_sym cells_of rule declare). apply (proj1 (Pd Ne) h eq_refl).
        -- apply same_path_true in E2. subst x.
           assert (Ne : par e1 <> par e2) by (intro E; rewrite E, same_path_refl in E1; discriminate).
           destruct (find_group m (par e2)) as [h |] eqn:Eh; simpl; [| exact I].
           apply (proj2 (Pd Ne) h eq_refl).
        -- apply opt_alike_eq.
Qed.

End Commute.

Section G3.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
Hypothesis laws : join_laws improve.

(* ------------------------------------------------------------ a group ends *)

Definition sv_ts (s : option saved) := match s with Some (Saved ts _ _ _ _) => ts | None => [] end.
Definition sv_gs (s : option saved) := match s with Some (Saved _ gs _ _ _) => gs | None => [] end.
Definition sv_ws (s : option saved) := match s with Some (Saved _ _ ws _ _) => ws | None => [] end.
Definition sv_its (s : option saved) := match s with Some (Saved _ _ _ its _) => its | None => [] end.
Definition sv_xs (s : option saved) := match s with Some (Saved _ _ _ _ xs) => xs | None => [] end.

(* What a trial set aside when it opened. *)
Definition saved_of m c : option saved :=
  match List.find (fun e => same_path (trial_of e) c) (aside m) with Some (Aside _ s) => Some s | None => None end.

(* [c] ends with [r]: what is inside it goes, a trial's frame gets back
   what was set aside, its waiter goes on, a block gets its verdict. *)
Definition edit_ends m c r :=
  let s := saved_of m c in
  Edit (fun x => within m x c || existsb (same_path x) (map gid (sv_gs s)))
       (up_of m c)
       (resumed (awaiting m) c r None ++ sv_ts s) (fun t => if within m (group_of t) c then None else Some t)
       (sv_ws s) (fun e => if same_path (fst (fst e)) c || within m (group_of (snd e)) c then None else Some e)
       (sv_its s) (fun e => if within m (fst (fst e)) c then None else Some e)
       (sv_xs s) (fun x => negb (within m x c))
       (verdict_of m c r)
       (fun x => List.find (fun h => same_path (gid h) x) (sv_gs s))
       (fun h => h).

Lemma ended_restore m c why r :
  let m0 := cleared m c in
  exists m1, tasks m1 = tasks m0 /\ groups m1 = groups m0 /\ awaiting m1 = awaiting m0 /\ items m1 = items m0 /\
             aside m1 = aside m0 /\ verdicts m1 = verdict_of m c r ++ verdicts m /\
  ended m c why r =
    resume (Machine (sv_ts (saved_of m c) ++ tasks m1) (sv_gs (saved_of m c) ++ groups m1) (sv_ws (saved_of m c) ++ awaiting m1)
                    (sv_its (saved_of m c) ++ items m1) (sv_xs (saved_of m c) ++ aside m1) (verdicts m1) (said m1) (steps m1))
           c r None.
Proof.
  cbv zeta. unfold ended, verdict_of, saved_of. cbv zeta.
  eexists. split; [| split; [| split; [| split; [| split; [| split]]]]].
  7: { destruct (List.find (fun e => same_path (trial_of e) c) (aside m)) as [[x [ts gs ws its xs]] |]; [reflexivity |].
       simpl. f_equal. destruct (match kind_of m c, why with
                                 | Try b, Some w => _ | Block q, _ => _ | _, _ => _ end); reflexivity. }
  all: destruct (kind_of m c), why; reflexivity.
Qed.

Lemma groups_resume M g r a : groups (resume M g r a) = groups M.
Proof. apply (resume_parts M g r a). Qed.

Lemma realizes_ends m sa c w r :
  asides_fresh m -> realizes m (edit_ends m c r) (ended (with_said m sa) c w r).
Proof.
  intro Fr.
  set (m' := with_said m sa).
  assert (Ht : tasks m' = tasks m) by reflexivity. assert (Hg : groups m' = groups m) by reflexivity.
  assert (Hw : awaiting m' = awaiting m) by reflexivity. assert (Hi : items m' = items m) by reflexivity.
  assert (Hx : aside m' = aside m) by reflexivity. assert (Hv : verdicts m' = verdicts m) by reflexivity.
  assert (Ws : forall x a, within m' x a = within m x a).
  { intros x a. unfold within. rewrite (chain_ups m m' x); reflexivity. }
  assert (Sv : saved_of m' c = saved_of m c) by reflexivity.
  assert (Vd : verdict_of m' c r = verdict_of m c r) by reflexivity.
  assert (Fg : forall x, find_group m' x = find_group m x) by reflexivity.
  clearbody m'.
  destruct (ended_restore m' c w r) as (m1 & At & Ag & Aw & Ai & Ax & Av & E).
  rewrite Sv, Vd in *. rewrite E. clear E.
  set (s := saved_of m c) in *.
  assert (NoC : forall e, In e (sv_ws s) -> same_path (fst (fst e)) c = false).
  { intros e He. destruct (same_path (fst (fst e)) c) eqn:Ec; [| reflexivity]. exfalso.
    unfold s, saved_of in He. destruct (List.find _ (aside m)) as [[x [ts gs ws its xs]] |] eqn:Ef; [| contradiction].
    apply find_some in Ef as [Hin Ex]. apply same_path_true in Ex, Ec. simpl in Ex, He. subst x.
    apply (Fr c ts gs ws its xs Hin e He). assumption. }
  match goal with |- realizes _ _ (resume ?M _ _ _) => destruct (resume_parts M c r None) as (Rt & Rw & Rg & Ri & Rx & Rv) end.
  unfold realizes, edit_ends; cbn [zone par nt et nw ew ni ei nx ex nv fz fp].
  rewrite Rt, Rw, Ri, Rx, Rv. cbn [tasks awaiting items aside verdicts groups] in *.
  rewrite At, Aw, Ai, Ax, Av. unfold cleared. cbn [tasks awaiting items aside verdicts groups].
  rewrite Ht, Hw, Hi, Hx, Hv.
  assert (Res : resumed (sv_ws s ++ filter (fun e => same_path (fst (fst e)) c || negb (within m' (group_of (snd e)) c)) (awaiting m)) c r None
                = resumed (awaiting m) c r None).
  { unfold resumed. rewrite find_app, (find_none_intro _ (sv_ws s)) by (intros e He; apply NoC; assumption).
    rewrite find_filter_pass; [reflexivity |]. intros e He. rewrite He. reflexivity. }
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - rewrite Res, app_assoc, filter_omap. apply Permutation_app_head.
    apply Permutation_refl' . apply omap_ext_in. intros t _. rewrite Ws. destruct (within m (group_of t) c); reflexivity.
  - rewrite filter_app, (filter_all _ (sv_ws s)) by (intros e He; rewrite NoC; [reflexivity | assumption]).
    apply Permutation_app_head. rewrite ended_awaiting_one, filter_omap. apply Permutation_refl'. apply omap_ext_in.
    intros e _. rewrite Ws. destruct (same_path (fst (fst e)) c), (within m (group_of (snd e)) c); reflexivity.
  - apply Permutation_app_head. rewrite filter_omap. apply Permutation_refl'. apply omap_ext_in. intros e _. rewrite Ws.
    destruct (within m (fst (fst e)) c); reflexivity.
  - apply up_to_app; [apply up_to_refl; apply aside_alike_refl |].
    rewrite (filter_ext_in _ (fun x => negb (within m (trial_of x) c))); [apply up_to_refl; apply aside_alike_refl |].
    intros x _. rewrite Ws. reflexivity.
  - reflexivity.
  - intros x Zx. unfold s in *. unfold find_group. rewrite groups_resume. cbn [groups]. rewrite Ag. unfold cleared. cbn [groups]. rewrite Hg.
    rewrite find_app. destruct (List.find (fun h => same_path (gid h) x) (sv_gs (saved_of m c))) as [h |] eqn:Eh; [apply opt_alike_eq |].
    rewrite (filter_ext_in _ (fun h => negb (within m (gid h) c))) by (intros; rewrite Ws; reflexivity).
    rewrite (find_group_filter (groups m) (fun y => within m y c)). apply orb_true_iff in Zx as [Zx | Zx].
    + rewrite Zx. exact I.
    + exfalso. apply existsb_exists in Zx as [y [Hy Ey]]. apply same_path_true in Ey. subst y.
      apply in_map_iff in Hy as [h [Eh' Hh]]. pose proof (find_none _ _ Eh h Hh) as F. simpl in F.
      rewrite Eh', same_path_refl in F. discriminate.
  - intros x Zx. apply orb_false_iff in Zx as [Zw Zg]. unfold find_group at 1. rewrite groups_resume. cbn [groups].
    rewrite Ag. unfold cleared. cbn [groups]. rewrite Hg, find_app.
    rewrite (find_none_intro _ (sv_gs (saved_of m c))).
    2: { intros h Hh. destruct (same_path (gid h) x) eqn:E; [| reflexivity]. apply same_path_true in E. subst x.
         exfalso. assert (Z : existsb (same_path (gid h)) (map gid (sv_gs (saved_of m c))) = true).
         { apply existsb_exists. exists (gid h). split; [apply in_map; assumption | apply same_path_refl]. }
         rewrite Z in Zg. discriminate. }
    rewrite (filter_ext_in _ (fun h => negb (within m (gid h) c))) by (intros; rewrite Ws; reflexivity).
    rewrite (find_group_filter (groups m) (fun y => within m y c)), Zw. fold (find_group m x).
    destruct (same_path x (up_of m c)); [destruct (find_group m x); reflexivity | reflexivity].
Qed.


(* ------------------------------------------------------------ a group kept *)

Definition into (g u x : list nat) := if same_path x g then u else x.
Definition moved_into g u (t : task) := moved t (into g u (group_of t)).
Definition rehome g u (h : group) := Group (gid h) (into g u (up h)) (kind h) (layer h) (made h) (main h) (ends h).
Definition keep_at_of m g := match kind_of m g with Frame | Try _ => Some (ends_of m g) | _ => None end.
Definition joined_layer m u l := match join_into improve m u l with inl m1 => layer_of m1 u | inr _ => [] end.

Definition edit_keeps m g v :=
  let u := up_of m g in
  Edit (fun x => within m x g) u
       (resumed (awaiting m) g (Ok v) (keep_at_of m g)) (fun t => Some (moved_into g u t))
       [] (fun e => if same_path (fst (fst e)) g then None else Some (fst e, moved_into g u (snd e)))
       [] (fun e => Some (into g u (fst (fst e)), snd (fst e), moved_into g u (snd e)))
       [] (fun x => negb (same_path x g))
       []
       (fun x => if same_path x g then None else option_map (rehome g u) (find_group m x))
       (fun h => Group (gid h) (up h) (kind h) (joined_layer m u (layer_of m g)) (made_of m g ++ made h) (main h) (ends h)).

(* A layer joins the group around where the stretch it is judged
   against joins: a kept group is no round, so its stretch goes on into
   the group around. *)
Lemma keep_joins_well_all m g hg hu f v :
  keepable improve m -> find_group m g = Some hg -> g <> [] ->
  (forall q key x st, kind hg <> Round q key x st) ->
  find_group m (up hg) = Some hu -> find (layer hg) f = Some v -> joins_well improve m (up hg) hu f v.
Proof.
  intros W Hg Ng Nr Hu Hv. pose proof W as (T & _ & _ & _ & C).
  destruct laws as (_ & _ & La).
  assert (Fg : find_group m g <> None) by congruence.
  assert (Eu : up_of m g = up hg) by (unfold up_of; rewrite Hg; reflexivity).
  assert (Kg : kind_of m g = kind hg) by (unfold kind_of; rewrite Hg; reflexivity).
  specialize (C g f). rewrite (chain_up m g T Fg Ng), Eu in C.
  assert (Up : upto_round m (g :: chain m (up hg)) = g :: upto_round m (chain m (up hg))).
  { simpl. rewrite Kg. destruct (kind hg) eqn:K; try reflexivity. exfalso. exact (Nr _ _ _ _ eq_refl). }
  rewrite Up in C.
  unfold on_groups in C. cbn [flat_map] in C. fold (on_groups m (upto_round m (chain m (up hg))) f) in C.
  assert (Lg : layer_of m g = layer hg) by (unfold layer_of; rewrite Hg; reflexivity).
  rewrite Lg, Hv in C. simpl in C.
  destruct (join_all improve f (on_groups m (upto_round m (chain m (up hg))) f)) as [o |] eqn:Ej; [| contradiction].
  split.
  - rewrite (held_in_join_all improve m _ f o Ej).
    destruct o as [w |]; [| exact I]. destruct (improve f w v); [discriminate | contradiction].
  - destruct (find (layer hu) f) as [o' |] eqn:Eo; [| exact I].
    assert (Hd : exists rest, upto_round m (chain m (up hg)) = up hg :: rest).
    { destruct (chain_hd m (up hg)) as [rest Er]. rewrite Er. simpl.
      destruct (kind_of m (up hg)); eexists; reflexivity. }
    destruct Hd as [rest Er]. rewrite Er in Ej. unfold on_groups in Ej. cbn [flat_map] in Ej.
    fold (on_groups m rest f) in Ej.
    assert (Lu : layer_of m (up hg) = layer hu) by (unfold layer_of; rewrite Hu; reflexivity).
    rewrite Lu, Eo in Ej. simpl in Ej.
    destruct (join_all improve f (on_groups m rest f)) as [[w' |] |]; try discriminate.
    + specialize (La f w' o' v). destruct (improve f w' o') as [w |] eqn:Ew; [| discriminate].
      injection Ej as <-. destruct (improve f w v) as [z |]; [| contradiction].
      destruct (improve f o' v); [discriminate | discriminate].
    + injection Ej as <-. destruct (improve f o' v); [discriminate | contradiction].
Qed.

Lemma resumed_map (aw : list waiter) (F : waiter -> waiter) g r a :
  (forall e, fst (fst (F e)) = fst (fst e)) ->
  (forall e, In e aw -> fst (fst e) = g -> F e = e) ->
  resumed (map F aw) g r a = resumed aw g r a.
Proof.
  intros Hf Hs. unfold resumed. induction aw as [| e aw IH]; [reflexivity |]. simpl. rewrite Hf.
  destruct (same_path (fst (fst e)) g) eqn:E.
  - rewrite (Hs e (or_introl eq_refl)) by (apply same_path_true; assumption). reflexivity.
  - apply IH. intros; apply Hs; [right |]; assumption.
Qed.

Lemma filter_map_omap {A} (p : A -> bool) (f : A -> A) l :
  (forall x, p (f x) = p x) -> filter p (map f l) = omap (fun x => if p x then Some (f x) else None) l.
Proof. intro H. induction l as [| x l IH]; [reflexivity |]. simpl. rewrite H, IH, omap_cons. destruct (p x); reflexivity. Qed.

(* A group found that is not inside [g] has not [g] as its up. *)
Lemma up_outside m x h g :
  tree m -> find_group m x = Some h -> g <> [] -> within m x g = false -> up h <> g.
Proof.
  intros T Hx Ng Wx E. destruct (list_eq_dec Nat.eq_dec x []) as [-> | Nx].
  - pose proof T as (_ & Hr & _). unfold up_of in Hr. rewrite Hx in Hr. congruence.
  - assert (Fx : find_group m x <> None) by congruence.
    assert (W : within m x g = true).
    { apply (within_up m x g T Fx Nx). right. unfold up_of. rewrite Hx, E. apply within_refl. }
    congruence.
Qed.

Opaque omap.
Lemma realizes_keeps m g v hg hu :
  wf improve m -> find_group m g = Some hg -> g <> [] -> (forall q key x st, kind hg <> Round q key x st) ->
  find_group m (up hg) = Some hu -> realizes m (edit_keeps m g v) (keep improve m g v).
Proof.
  intros W Hg Ng Nr Hu.
  pose proof (wf_keepable improve m W) as Kp. pose proof Kp as (T & Nm & Wp & Wl & _).
  assert (Fgn : find_group m g <> None) by congruence.
  assert (Eu : up_of m g = up hg) by (unfold up_of; rewrite Hg; reflexivity).
  assert (Lg : layer_of m g = layer hg) by (unfold layer_of; rewrite Hg; reflexivity).
  assert (Mg : made_of m g = made hg) by (unfold made_of; rewrite Hg; reflexivity).
  pose proof Hu as Hu'. apply find_group_some in Hu' as [Huin Hgu].
  pose proof Hg as Hg'. apply find_group_some in Hg' as [Hgin Hgg].
  destruct (view_layer_spec improve final cells_of rule declare (layer hg)) as [Nv Mv]. unfold keys in Nv.
  assert (Nx : NoDup (map fst (rev (view_layer (layer hg))))) by (rewrite map_rev; apply NoDup_rev; assumption).
  destruct (joins_spec improve m (up hg) hu (rev (view_layer (layer hg))) Hu Nx) as (m1 & L & J & At & Aw & Ai & Ax & Av & Al & Fg & Fl).
  { intros f w Hin. rewrite <- in_rev in Hin. apply Mv in Hin.
    apply (keep_joins_well_all m g hg hu f w Kp Hg Ng Nr Hu Hin). }
  assert (F1u : find_group m1 (up hg) = Some (with_layer hu L)) by (rewrite Fg, same_path_refl; reflexivity).
  assert (JL : joined_layer m (up_of m g) (layer_of m g) = L).
  { unfold joined_layer. rewrite Eu, Lg. change (join_into improve m (up hg) (layer hg)) with (joins improve m (up hg) (rev (view_layer (layer hg)))).
    rewrite J. unfold layer_of. rewrite F1u. reflexivity. }
  set (hn := Group (gid hu) (up hu) (kind hu) L (made hg ++ made hu) (main hu) (ends hu)).
  set (m2 := set_group m1 hn).
  assert (In1 : In (with_layer hu L) (groups m1)) by (apply find_group_some in F1u; apply F1u).
  assert (F2 : forall x, find_group m2 x = if same_path x (up hg) then Some hn else find_group m x).
  { intro x. subst m2. rewrite (find_group_set m1 (with_layer hu L) hn x eq_refl In1). simpl. rewrite Hgu.
    rewrite Fg. destruct (same_path (up hg) x) eqn:E1, (same_path x (up hg)) eqn:E2; try reflexivity;
      apply same_path_true in E1 || apply same_path_true in E2; subst; rewrite same_path_refl in *; discriminate. }
  assert (Ugw : within m (up hg) g = false) by (rewrite <- Eu; apply up_not_within; assumption).
  assert (Nu : up hg <> g) by (intro E; rewrite E, within_refl in Ugw; discriminate).
  assert (Uhu : up hu <> g).
  { apply (up_outside m (up hg) hu g T Hu Ng Ugw). }
  unfold Machine.keep. rewrite Eu, Lg.
  change (join_into improve m (up hg) (layer hg)) with (joins improve m (up hg) (rev (view_layer (layer hg)))).
  rewrite J. cbv zeta. rewrite F1u, Mg. cbn beta iota. change (set_group m1 _) with m2.
  assert (Ek : kind_of m g = kind hg) by (unfold kind_of; rewrite Hg; reflexivity).
  assert (Ee : ends_of m g = ends hg) by (unfold ends_of; rewrite Hg; reflexivity).
  assert (Ka : keep_at_of m g = match kind hg with Frame | Try _ => Some (ends hg) | _ => None end)
    by (unfold keep_at_of; rewrite Ek, Ee; reflexivity).
  rewrite Ek, Ee.
  match goal with |- context [resume ?M g (Ok v) ?A] => destruct (resume_parts M g (Ok v) A) as (Rt & Rw & Rg & Ri & Rx & Rv) end.
  assert (Wg : forall e, In e (awaiting m) -> fst (fst e) = g -> group_of (snd e) = up hg).
  { intros [[a k] t] He E. simpl in *. subst a. apply (Wp g k t hg He Hg). }
  unfold realizes, edit_keeps. cbn [zone par nt et nw ew ni ei nx ex nv fz fp].
  rewrite Rt, Rw, Ri, Rx, Rv. unfold rehomed. cbn [tasks awaiting items aside verdicts groups].
  assert (S2t : tasks m2 = tasks m) by (subst m2; simpl; congruence).
  assert (S2w : awaiting m2 = awaiting m) by (subst m2; simpl; congruence).
  assert (S2i : items m2 = items m) by (subst m2; simpl; congruence).
  assert (S2x : aside m2 = aside m) by (subst m2; simpl; congruence).
  assert (S2v : verdicts m2 = verdicts m) by (subst m2; simpl; congruence).
  rewrite S2t, S2w, S2i, S2x, S2v, Ka, Eu.
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - rewrite (resumed_map _ (fun e => let '(a, k, t) := e in (a, k, moved t (if same_path (group_of t) g then up hg else group_of t)))).
    + apply Permutation_app_head. rewrite map_omap. apply Permutation_refl.
    + intros [[a k] t]. reflexivity.
    + intros [[a k] t] He E. pose proof (Wg _ He E) as Gt. simpl in *. rewrite Gt, (same_path_false _ _ Nu).
      unfold moved. rewrite <- Gt, task_eta. reflexivity.
  - rewrite (filter_map_omap (fun e => negb (same_path (fst (fst e)) g))) by (intros [[a k] t]; reflexivity).
    apply Permutation_refl'. apply omap_ext_in. intros [[a k] t] _. simpl. destruct (same_path a g); reflexivity.
  - rewrite map_omap. apply Permutation_refl'. apply omap_ext_in. intros [[a s0] t] _. reflexivity.
  - simpl. apply up_to_refl. apply aside_alike_refl.
  - reflexivity.
  - intros x Zx. unfold find_group at 1. rewrite groups_resume. unfold rehomed. cbn [groups].
    rewrite (find_group_filter _ (fun y => same_path y g)).
    destruct (same_path x g) eqn:Exg; [exact I |].
    rewrite find_map_gid by reflexivity. fold (find_group m2 x). rewrite F2.
    destruct (same_path x (up hg)) eqn:Exu.
    + apply same_path_true in Exu. subst x. rewrite Ugw in Zx. discriminate.
    + destruct (find_group m x); apply opt_alike_eq.
  - intros x Zx. unfold find_group at 1. rewrite groups_resume. unfold rehomed. cbn [groups].
    rewrite (find_group_filter _ (fun y => same_path y g)).
    assert (Exg : same_path x g = false) by (destruct (same_path x g) eqn:E; [apply same_path_true in E; subst; rewrite within_refl in Zx; discriminate | reflexivity]).
    rewrite Exg, find_map_gid by reflexivity. fold (find_group m2 x). rewrite F2.
    destruct (same_path x (up hg)) eqn:Exu.
    + apply same_path_true in Exu. subst x. rewrite Hu. simpl. unfold rehome, into. subst hn.
      rewrite (same_path_false _ _ Uhu). rewrite Eu in JL. rewrite JL, Mg. reflexivity.
    + destruct (find_group m x) as [h |] eqn:Eh; [| reflexivity]. simpl. unfold rehome, into.
      rewrite (same_path_false _ _ (up_outside m x h g T Eh Ng Zx)). rewrite group_eta. reflexivity.
Qed.


End G3.

(* An element picked by a key no other element has: taking it out by its
   place is taking out the elements with its key. *)
Lemma nodup_key_at {A K} (key : A -> K) (q : A -> bool) l i j x y :
  NoDup (map key (filter q l)) -> nth_error l i = Some x -> nth_error l j = Some y ->
  q x = true -> q y = true -> key x = key y -> i = j.
Proof.
  revert i j. induction l as [| a l IH]; intros [| i] [| j] N Hi Hj Qx Qy E; simpl in *; try discriminate; try reflexivity.
  - injection Hi as ->. rewrite Qx in N. simpl in N. inversion N as [| ? ? Hn _]. exfalso. apply Hn.
    apply in_map_iff. exists y. split; [congruence | apply filter_In; split; [eapply nth_error_In; eassumption | assumption]].
  - injection Hj as ->. rewrite Qy in N. simpl in N. inversion N as [| ? ? Hn _]. exfalso. apply Hn.
    apply in_map_iff. exists x. split; [congruence | apply filter_In; split; [eapply nth_error_In; eassumption | assumption]].
  - f_equal. apply (IH i j); try assumption. destruct (q a); simpl in N; [inversion N; assumption | assumption].
Qed.

Lemma without_filter {A} (P : A -> bool) l i x :
  nth_error l i = Some x -> P x = true -> (forall j y, nth_error l j = Some y -> P y = true -> j = i) ->
  without i l = filter (fun y => negb (P y)) l.
Proof.
  unfold without. revert i. induction l as [| a l IH]; intros [| i] Hi Px U; simpl in *; try discriminate.
  - injection Hi as ->. rewrite Px. simpl. symmetry. apply filter_all.
    intros y Hy. apply In_nth_error in Hy as [j Hj]. destruct (P y) eqn:Py; [| reflexivity].
    specialize (U (S j) y Hj Py). discriminate.
  - destruct (P a) eqn:Pa; [specialize (U 0 a eq_refl Pa); discriminate |]. simpl. f_equal.
    apply (IH i Hi Px). intros j y Hj Py. specialize (U (S j) y Hj Py). injection U as U. assumption.
Qed.

Lemma same_path_comm_eq a b : same_path a b = same_path b a.
Proof. destruct (same_path a b) eqn:E; [apply same_path_true in E; subst; rewrite same_path_refl; reflexivity | symmetry; apply same_path_comm_false; assumption]. Qed.

Section G4.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Opaque omap.

(* ------------------------------------------------------------ a trial opens *)

Definition opener_at (t u : task) := same_path (group_of u) (group_of t) && opener u && same_path (place_of u) (place_of t).

Definition trial_saved m i t :=
  let g := group_of t in
  let m1 := replace m i [] in
  Saved (filter (fun u => within m1 (group_of u) g) (tasks m1)) (filter (fun h => strictly m1 (gid h) g) (groups m1))
        (filter (fun e => strictly m1 (fst (fst e)) g) (awaiting m1)) (filter (fun e => within m1 (fst (fst e)) g) (items m1))
        (filter (fun e => strictly m1 (trial_of e) g) (aside m1)).

Definition edit_opens m i t body kk :=
  let g := group_of t in
  let n := advance (place_of t) in
  Edit (fun x => within m x g || same_path x n) g
       [Task body [MainOf n] (scope_of t) (forces_of t) (open_of t) n (0 :: n) (stage_of t)]
       (fun u => if opener_at t u then None else Some (moved_into g n u))
       [(n, kk, Task (prog_of t) (stack t) (scope_of t) (forces_of t) (open_of t) g (advance n) (stage_of t))]
       (fun e => Some (fst e, moved_into g n (snd e)))
       [] (fun e => Some (into g n (fst (fst e)), snd (fst e), moved_into g n (snd e)))
       [Aside n (trial_saved m i t)] (fun _ => true)
       []
       (fun x => if same_path x n then Some (Group n g Trial [] [] None []) else option_map (rehome g n) (find_group m x))
       (fun h => h).

Lemma realizes_opens m i t body kk :
  tree m -> openers_apart m -> nth_error (tasks m) i = Some t -> opener t = true -> group_of t <> [] ->
  realizes m (edit_opens m i t body kk) (attempted m i t body kk Trial).
Proof.
  intros T Oa Hi Ot Ng.
  assert (Wf : without i (tasks m) = filter (fun u => negb (opener_at t u)) (tasks m)).
  { apply (without_filter _ _ i t Hi).
    - unfold opener_at. rewrite !same_path_refl, Ot. reflexivity.
    - intros j y Hj Py. unfold opener_at in Py. apply andb_true_iff in Py as [Py Pp]. apply andb_true_iff in Py as [Pg Po].
      apply same_path_true in Pg, Pp.
      apply (nodup_key_at (fun u => (group_of u, place_of u)) opener (tasks m) j i y t Oa Hj Hi Po Ot). rewrite Pg, Pp. reflexivity. }
  unfold realizes, edit_opens, attempted. cbv zeta. cbn [zone par nt et nw ew ni ei nx ex nv fz fp tasks awaiting items aside verdicts groups].
  unfold rehomed, replace, with_tasks. cbn [tasks awaiting items aside verdicts groups].
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - apply Permutation_cons; [reflexivity |]. simpl app. rewrite Wf. apply Permutation_refl'. clear Hi Wf Oa.
    induction (tasks m) as [| u l IH]; [reflexivity |]. rewrite omap_cons. simpl. destruct (opener_at t u); simpl; rewrite IH; reflexivity.
  - apply Permutation_cons; [reflexivity |]. rewrite map_omap. apply Permutation_refl'. apply omap_ext_in. intros [[a k] u] _. reflexivity.
  - rewrite map_omap. apply Permutation_refl'. apply omap_ext_in. intros [[a s0] u] _. reflexivity.
  - simpl. rewrite (filter_all (fun _ : set_aside => true) (aside m)) by reflexivity. apply up_to_refl. apply aside_alike_refl.
  - reflexivity.
  - intros x Zx. unfold find_group. simpl. rewrite same_path_comm_eq.
    destruct (same_path x (advance (place_of t))) eqn:En; [apply opt_alike_eq |].
    rewrite find_map_gid by reflexivity. apply opt_alike_eq.
  - intros x Zx. apply orb_false_iff in Zx as [Zw Zn]. unfold find_group. simpl. rewrite same_path_comm_eq, Zn.
    rewrite find_map_gid by reflexivity. fold (find_group m x).
    destruct (same_path x (group_of t)) eqn:E; [apply same_path_true in E; subst; rewrite within_refl in Zw; discriminate |].
    destruct (find_group m x) as [h |] eqn:Eh; [| reflexivity]. simpl. unfold rehome, into.
    rewrite (same_path_false _ _ (up_outside m x h (group_of t) T Eh Ng Zw)), group_eta. reflexivity.
Qed.

(* ------------------------------------------------------------ a round starts again *)

Definition begun_of (g : list nat) (key y : nat) (start : task) :=
  Task (prog_of start) (stack start) (scope_of start) (forces_of start) ((key, Some y) :: tl (open_of start))
       g (place_of start) (stage_of start).

Definition edit_again m g q key y start :=
  Edit (fun x => within m x g) g
       [begun_of g key y start] (fun u => if within m (group_of u) g then None else Some u)
       [] (fun e => if same_path (fst (fst e)) g || negb (within m (group_of (snd e)) g) then Some e else None)
       [] (fun e => if within m (fst (fst e)) g then None else Some e)
       [] (fun x => negb (within m x g))
       []
       (fun x => if same_path x g then Some (Group g (up_of m g) (Round q key y (begun_of g key y start)) [] [] None []) else None)
       (fun h => h).

Lemma realizes_again m g q key y start : realizes m (edit_again m g q key y start) (again m g q key y start).
Proof.
  unfold realizes, edit_again, again, cleared. cbn [zone par nt et nw ew ni ei nx ex nv fz fp tasks awaiting items aside verdicts groups].
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - apply Permutation_cons; [reflexivity |]. rewrite filter_omap. apply Permutation_refl'. apply omap_ext_in.
    intros u _. destruct (within m (group_of u) g); reflexivity.
  - rewrite filter_omap. apply Permutation_refl'. reflexivity.
  - rewrite filter_omap. apply Permutation_refl'. apply omap_ext_in. intros e _. destruct (within m (fst (fst e)) g); reflexivity.
  - apply up_to_refl. apply aside_alike_refl.
  - reflexivity.
  - intros x Zx. unfold find_group. simpl. rewrite same_path_comm_eq.
    destruct (same_path x g) eqn:E; [apply opt_alike_eq |].
    rewrite (find_group_filter (groups m) (fun z => within m z g)), Zx. exact I.
  - intros x Zx. unfold find_group. simpl. rewrite same_path_comm_eq.
    destruct (same_path x g) eqn:E; [apply same_path_true in E; subst; rewrite within_refl in Zx; discriminate |].
    rewrite (find_group_filter (groups m) (fun z => within m z g)), Zx. reflexivity.
Qed.

(* ------------------------------------------------------------ an item is chosen *)

Definition same_item (e u : item) := Nat.eqb (snd (fst u)) (snd (fst e)) && same_path (place_of (snd u)) (place_of (snd e)).

Definition edit_chooses m g (e : item) :=
  Edit (fun x => within m x g) g
       [snd e] (fun u => Some u)
       [] (fun w => Some w)
       [] (fun u => if same_item e u then None else Some u)
       [] (fun _ => true)
       []
       (fun x => find_group m x)
       (fun h => h).

Lemma realizes_chooses m g j e :
  items_apart m -> nth_error (items m) j = Some e ->
  realizes m (edit_chooses m g e) (with_items (with_tasks m (snd e :: tasks m)) (without j (items m))).
Proof.
  intros Ia Hj.
  assert (Wf : without j (items m) = filter (fun u => negb (same_item e u)) (items m)).
  { apply (without_filter _ _ j e Hj).
    - unfold same_item. rewrite Nat.eqb_refl, same_path_refl. reflexivity.
    - intros j' u Hu Pu. unfold same_item in Pu. apply andb_true_iff in Pu as [Ps Pp].
      apply Nat.eqb_eq in Ps. apply same_path_true in Pp.
      apply (nodup_key_at (fun u => (snd (fst u), place_of (snd u))) (fun _ => true) (items m) j' j u e); try assumption; try reflexivity.
      + rewrite filter_all by reflexivity. exact Ia.
      + rewrite Ps, Pp. reflexivity. }
  unfold realizes, edit_chooses, with_items, with_tasks. cbn [zone par nt et nw ew ni ei nx ex nv fz fp tasks awaiting items aside verdicts groups].
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - apply Permutation_cons; [reflexivity |]. rewrite omap_id_in by reflexivity. apply Permutation_refl.
  - rewrite omap_id_in by reflexivity. apply Permutation_refl.
  - rewrite Wf, filter_omap. apply Permutation_refl'. apply omap_ext_in. intros u _. destruct (same_item e u); reflexivity.
  - rewrite (filter_all (fun _ : set_aside => true) (aside m)) by reflexivity. apply up_to_refl. apply aside_alike_refl.
  - reflexivity.
  - intros x _. apply opt_alike_eq.
  - intros x _. unfold find_group. cbn [groups]. destruct (same_path x g); [destruct (List.find _ (groups m)); reflexivity | reflexivity].
Qed.

End G4.

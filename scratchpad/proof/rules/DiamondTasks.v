(* Two task steps from a reached machine meet again, for every rule.

   A task's step is one of a few edits of the machine, chosen by what the
   task reads (`decide`):
   - a simple edit: the task is replaced by tasks of its own group, at
     most one group is changed in one field (a hole made, a value told,
     its body's answer), and a new attempt or round, its waiter or an item
     may be added;
   - a drop: a conflict fails the attempt around the task's group, past
     any round (`attempt_of`); a trial dropped gives its frame back what it
     took (`back_of`), all of it inside the frame (`gives_back_inside`);
   - a leave: a block's question answers and the block's group is kept
     into Root;
   - a round kept as its rule answers (`Kept`): the cases with it are
     taken as given (section `Kept`); DiamondRounds.v proves them.
   A step that is not a drop only grows what another task's step reads
   (`grown`: the layers a read sees, `visible`, each at least what it
   held), so the other task decides the same edit after it, and two such
   edits commute. A drop absorbs a step inside the attempt it drops. Where
   a tell could be refused only after the other step (a tell of the same
   fact, or a leave joining that fact into Root), the machine with both
   steps is reached, so consistent, and that rules the refusal out. Two
   tasks telling one fact made in their frame stand in one group: a frame
   with a trial open holds nothing else (`same_maker`).

   Beyond `wf`, the proof uses `shaped`, `bodies`, `tries`, `reads_join`,
   `gives_back_inside`, `only_blocks_under_root` and `inner_makers_on_way`
   (Invariants.v), all of a reached machine. *)
From Stdlib Require Import List Arith Bool Permutation Lia Cantor.
From Proof Require Import Design Machine Invariants Independence Alike Respect Diamond Unrounded.
From Proof Require Memory.
Import ListNotations.

Section DiamondTasks.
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
Local Abbreviation enabled := (enabled improve final whole cells_of shape_of rule declare).
Local Abbreviation reached := (reached improve final whole cells_of shape_of rule declare).
Local Abbreviation reaches := (reaches improve final whole cells_of shape_of rule declare).
Local Abbreviation meet := (meet improve final whole cells_of shape_of rule declare).
Local Abbreviation held := (held improve).
Local Abbreviation told_in := (told_in improve shape_of).
Local Abbreviation keep := (keep improve shape_of).
Local Abbreviation told_decision := (told_decision improve).
Local Abbreviation consistent := (consistent improve).
Local Abbreviation join_all := (join_all improve).
Local Abbreviation below := (Design.up improve).

(* ------------------------------------------------------------ reached machines *)

Lemma reaches_snoc a b c : reaches a b -> In c (enabled b) -> reaches a c.
Proof.
  induction 1 as [m | m m1 m2 E R IH | m m1 m2 E R IH]; intro Hc.
  - eapply reaches_step; [eassumption | apply reaches_here].
  - eapply reaches_step; [eassumption | apply IH; assumption].
  - eapply reaches_past; [eassumption | apply IH; assumption].
Qed.

(* What reached machines keep beyond `wf`: where tasks run and what they
   answer (`bodies`, Invariants.v). *)
Definition extra (m : machine) := bodies m.

Lemma reached_extra m : reached m -> extra m.
Proof. intros R. exact (reached_bodies improve final whole cells_of shape_of rule declare m R). Qed.

(* ------------------------------------------------------------ what a reached machine shows *)

(* What the diamond reads of a machine reached beyond `wf`: what a read
   sees joins, an item is kept in its task's group, only the blocks'
   groups are right under Root, Root is of kind Root, and what a round's
   read sees stands on a maker on the layer's way. *)
Definition sees (m : machine) :=
  reads_join improve m /\ (forall e, In e (items m) -> fst (fst e) = group_of (snd e)) /\
  only_blocks_under_root m /\ kind_of m [] = Root /\ inner_makers_on_way m.

Lemma sees_reads m : sees m -> reads_join improve m. Proof. intros (J & _). exact J. Qed.
Lemma sees_items m : sees m -> forall e, In e (items m) -> fst (fst e) = group_of (snd e). Proof. intros (_ & I & _). exact I. Qed.
Lemma sees_under m : sees m -> only_blocks_under_root m. Proof. intros (_ & _ & U & _). exact U. Qed.
Lemma sees_root m : sees m -> kind_of m [] = Root. Proof. intros (_ & _ & _ & R & _). exact R. Qed.
Lemma sees_makers m : sees m -> inner_makers_on_way m. Proof. intros (_ & _ & _ & _ & I). exact I. Qed.

Lemma filter_none_true {A} (p : A -> bool) l : (forall x, In x l -> p x = true) -> filter p l = l.
Proof. induction l as [| x l IH]; intro H; simpl; [reflexivity |]. rewrite (H x (or_introl eq_refl)), IH; auto. intros; apply H; right; assumption. Qed.

Lemma chain_hd m g : exists rest, chain m g = g :: rest.
Proof. unfold chain. destruct (length (groups m)); simpl; [eexists; reflexivity |]. destruct (same_path _ _); eexists; reflexivity. Qed.









Lemma fact_of_code_code f : fact_of_code (fact_code f) = f.
Proof.
  destruct f as [b n | n]; unfold fact_of_code, fact_code.
  - rewrite Nat.odd_even, Nat.div2_double, cancel_of_to. reflexivity.
  - replace (S (2 * n)) with (2 * n + 1) by lia. rewrite Nat.odd_odd, Nat.div2_odd'. reflexivity.
Qed.

Lemma hole_is_hole keys place : is_hole (cell_name Hole keys place) = true.
Proof. unfold is_hole, cell_name. rewrite cancel_of_to. reflexivity. Qed.

(* ------------------------------------------------------------ the join *)

Lemma up_refl f a : below f a a.
Proof. apply (proj1 laws). Qed.

Lemma up_trans f a b c : below f a b -> below f b c -> below f a c.
Proof.
  unfold Design.up. intros H1 H2. destruct laws as (_ & _ & A). specialize (A f a b c). rewrite H1, H2 in A. symmetry. exact A.
Qed.

Lemma join_upper f a b x : improve f a b = Some x -> below f a x /\ below f b x.
Proof.
  unfold Design.up. intro H. destruct laws as (I & C & A).
  assert (Ha : improve f a x = Some x).
  { pose proof (A f a a b) as E. rewrite (I f a), H in E. symmetry. exact E. }
  split; [assumption |]. pose proof (A f b b a) as E. rewrite (I f b), (C f b a), H in E. symmetry. exact E.
Qed.

Lemma join_least f a b z : below f a z -> below f b z -> exists x, improve f a b = Some x /\ below f x z.
Proof.
  unfold Design.up. intros Ha Hb. destruct laws as (_ & _ & A). pose proof (A f a b z) as E. rewrite Hb, Ha in E.
  destruct (improve f a b) as [x |]; [| discriminate]. exists x. split; [reflexivity | assumption].
Qed.

Lemma join_none_up f a b a' : improve f a b = None -> below f a a' -> improve f a' b = None.
Proof.
  intros N U. destruct (improve f a' b) as [y |] eqn:E; [| reflexivity].
  destruct (join_upper f a' b y E) as [U1 U2]. destruct (join_least f a b y (up_trans f a a' y U U1) U2) as [x [Ex _]].
  congruence.
Qed.

Lemma join_all_nil f l : join_all f l = Some None -> l = [].
Proof.
  destruct l as [| v l]; [reflexivity |]. simpl. destruct (join_all f l) as [[w |] |]; [| discriminate | discriminate].
  destruct (improve f w v); discriminate.
Qed.

Lemma join_all_upper f l w : join_all f l = Some (Some w) -> forall v, In v l -> below f v w.
Proof.
  revert w. induction l as [| x l IH]; intros w E v Hv; [contradiction |]. simpl in E.
  destruct (join_all f l) as [[w0 |] |] eqn:E0; [| | discriminate].
  - destruct (improve f w0 x) as [y |] eqn:Ey; [| discriminate]. injection E as <-.
    destruct (join_upper f w0 x y Ey) as [U0 Ux]. destruct Hv as [<- | Hv]; [assumption |].
    apply up_trans with w0; [eapply IH; [reflexivity | exact Hv] | assumption].
  - injection E as <-. apply join_all_nil in E0. subst l. destruct Hv as [<- | []]. apply up_refl.
Qed.

Lemma join_all_least f l w z : join_all f l = Some (Some w) -> (forall v, In v l -> below f v z) -> below f w z.
Proof.
  revert w. induction l as [| x l IH]; intros w E H; simpl in E; [discriminate |].
  destruct (join_all f l) as [[w0 |] |] eqn:E0; [| | discriminate].
  - destruct (improve f w0 x) as [y |] eqn:Ey; [| discriminate]. injection E as <-.
    assert (U0 : below f w0 z) by (apply IH; [reflexivity | intros; apply H; right; assumption]).
    destruct (join_least f w0 x z U0 (H x (or_introl eq_refl))) as [y' [Ey' U]]. congruence.
  - injection E as <-. apply H. left. reflexivity.
Qed.

Lemma join_all_some_in f l w : join_all f l = Some (Some w) -> l <> [].
Proof. intros E ->. discriminate. Qed.

(* What a chain holds of a fact, where its layers join, is their join. *)
Lemma held_in_join m gs f o : join_all f (on_groups m gs f) = Some o -> held_in improve m gs f = o.
Proof.
  unfold held_in. revert o. induction gs as [| x gs IH]; intros o E; simpl in *; [injection E as <-; reflexivity |].
  unfold on_groups in E. simpl in E. fold (on_groups m gs f) in E.
  destruct (find (layer_of m x) f) as [v |]; simpl in E; [| apply IH; assumption].
  destruct (join_all f (on_groups m gs f)) as [[w |] |] eqn:E0; [| | discriminate].
  - rewrite (IH _ eq_refl). destruct (improve f w v); [injection E as <-; reflexivity | discriminate].
  - rewrite (IH _ eq_refl). injection E as <-. reflexivity.
Qed.

Lemma in_on_groups m gs f v : In v (on_groups m gs f) <-> exists x, In x gs /\ find (layer_of m x) f = Some v.
Proof.
  unfold on_groups. rewrite in_flat_map. split.
  - intros [x [Hx Hv]]. exists x. split; [assumption |]. destruct (find (layer_of m x) f); [destruct Hv as [<- | []]; reflexivity | contradiction].
  - intros [x [Hx Hv]]. exists x. split; [assumption |]. rewrite Hv. left. reflexivity.
Qed.

(* What a tell in [g] is judged against: the layers from [g] out to the
   innermost round, joined. *)
Definition judged (m : machine) g f := held_in improve m (upto_round m (chain m g)) f.

Lemma judged_join m g f : consistent m -> join_all f (on_groups m (upto_round m (chain m g)) f) = Some (judged m g f).
Proof.
  intros C. specialize (C g f). destruct (join_all f _) as [o |] eqn:E; [| contradiction].
  unfold judged. rewrite (held_in_join m _ f o E). reflexivity.
Qed.

(* Where every layer a tell is judged against only grew, what it is
   judged against grew. *)
Lemma judged_grows m m' g f w :
  consistent m -> consistent m' -> upto_round m' (chain m' g) = upto_round m (chain m g) ->
  (forall x v, In x (upto_round m (chain m g)) -> find (layer_of m x) f = Some v -> exists v', find (layer_of m' x) f = Some v' /\ below f v v') ->
  judged m g f = Some w -> exists w', judged m' g f = Some w' /\ below f w w'.
Proof.
  intros C C' Ec G H.
  pose proof (judged_join m g f C) as J. pose proof (judged_join m' g f C') as J'. rewrite H in J. rewrite Ec in J'.
  assert (Hne : on_groups m (upto_round m (chain m g)) f <> []) by (eapply join_all_some_in; eassumption).
  destruct (on_groups m (upto_round m (chain m g)) f) as [| v0 l0] eqn:El; [contradiction |].
  assert (Hv0 : In v0 (on_groups m (upto_round m (chain m g)) f)) by (rewrite El; left; reflexivity).
  apply in_on_groups in Hv0 as [x0 [Hx0 F0]]. destruct (G x0 v0 Hx0 F0) as [v0' [F0' _]].
  destruct (judged m' g f) as [w' |] eqn:Hw'.
  - exists w'. split; [reflexivity |]. rewrite <- El in J. apply (join_all_least f _ w w' J).
    intros v Hv. apply in_on_groups in Hv as [x [Hx F]]. destruct (G x v Hx F) as [v' [F' U]].
    apply up_trans with v'; [assumption |]. apply (join_all_upper f _ w' J'). apply in_on_groups. exists x. split; assumption.
  - exfalso. apply join_all_nil in J'. assert (In v0' (on_groups m' (upto_round m (chain m g)) f)) by (apply in_on_groups; exists x0; split; assumption).
    rewrite J' in H0. contradiction.
Qed.

(* ------------------------------------------------------------ the edits *)

(* What a step does: a simple edit, a drop, or a leave. A simple edit
   replaces the task at its position by [ts], changes the group named [gn]
   by [k], and adds the groups [ng] and the waiters [nw]. *)
Inductive gchange := gNone | gMade (n : nat) | gTold (c x : nat) | gMain (r : result) (p : list nat).

Definition with_made (n : nat) (h : group) := Group (gid h) (up h) (kind h) (layer h) (n :: made h) (main h) (ends h) (frozen h).
Definition with_main (r : result) (p : list nat) (h : group) := Group (gid h) (up h) (kind h) (layer h) (made h) (Some r) p (frozen h).

Definition gapply (k : gchange) (h : group) : group :=
  match k with
  | gNone => h
  | gMade n => with_made n h
  | gTold c x => told_group h c x
  | gMain r p => with_main r p h
  end.

Inductive edit :=
  | Simple (ts : list task) (gn : list nat) (k : gchange) (ng : list group) (nw : list waiter) (ni : list item)
  | Drop (g : list nat) (why : met)
  | Leave (g : list nat) (b : nat) (r : result)
  | Kept (g : list nat) (r : result) (p : list nat) (v : nat).

Definition edit_groups (gn : list nat) (k : gchange) (gs : list group) :=
  map (fun x => if same_path (gid x) gn then gapply k x else x) gs.

Definition do_edit (m : machine) (i : nat) (e : edit) : machine :=
  match e with
  | Simple ts gn k ng nw ni =>
      Machine (ts ++ without i (tasks m)) (ng ++ edit_groups gn k (groups m)) (nw ++ awaiting m) (ni ++ items m) (aside m)
              (verdicts m) (said m) (steps m)
  | Drop g why => ended m g (Some why) (Refused taken_back)
  | Leave g b r => let m1 := replace m i [] in keep (with_verdicts m1 ((b, r) :: verdicts m1)) g 0
  | Kept g r p v =>
      keep (Machine (without i (tasks m)) (edit_groups g (gMain r p) (groups m)) (awaiting m) (items m) (aside m)
                    (verdicts m) (said m) (steps m)) g v
  end.

(* What a step decides, before it is done: the tasks it becomes,
   and what it asks of the machine. *)
Inductive effect :=
  | eRep (ts : list task)
  | eHole (n : nat) (ts : list task)
  | eTell (c v : nat) (ts : list task)
  | eMain (g : list nat) (r : result) (p : list nat)
  | eOpen (body : prog) (k : result -> prog) (kd : gkind)
  | eFail (why : met)
  | eLeave (b : nat) (r : result)
  | eItem (it : item) (ts : list task)
  | eRound (start : task) (rg : group) (w : waiter).

Definition opened (t : task) body :=
  let n := advance (place_of t) in Task body [MainOf n] (scope_of t) (forces_of t) (open_of t) n n (stage_of t).
Definition opened_group (t : task) kd := Group (advance (place_of t)) (group_of t) kd [] [] None [] [].
Definition opened_waiter (t : task) k : waiter :=
  let n := advance (place_of t) in
  (n, k, Task (prog_of t) (stack t) (scope_of t) (forces_of t) (open_of t) (group_of t) (advance n) (stage_of t)).

(* A round whose rule answered what it assumes is kept as it answers. *)
Definition keeps_round (m : machine) g r p : option nat :=
  match r, find_group m g with
  | Ok v, Some h => if round_kept declare (with_main r p h) then Some v else None
  | _, _ => None
  end.

Definition resolve (m : machine) (t : task) (e : effect) : edit :=
  match e with
  | eRep ts => Simple ts [] gNone [] [] []
  | eHole n ts => Simple ts (group_of t) (gMade n) [] [] []
  | eTell c v ts =>
      match told_decision m (group_of t) c v with
      | None => Drop (attempt_of m (group_of t)) (Clash c v)
      | Some None => Simple ts [] gNone [] [] []
      | Some (Some x) => Simple ts (group_of t) (gTold c x) [] [] []
      end
  | eMain g r p => match keeps_round m g r p with Some v => Kept g r p v | None => Simple [] g (gMain r p) [] [] [] end
  | eOpen body k kd => Simple [opened t body] [] gNone [opened_group t kd] [opened_waiter t k] []
  | eFail why => Drop (attempt_of m (group_of t)) why
  | eLeave b r => Leave (group_of t) b r
  | eItem it ts => Simple ts [] gNone [] [] [it]
  | eRound start rg w => Simple [start] [] gNone [rg] [w] []
  end.

(* A question entered: answered at once, its rule run in the asker's
   task, or, where it assumes something of itself, in a round. *)
Definition ruled_effect (t : task) q us k : effect :=
  match view_of (scope_of t) us with
  | None => eRep [goes_on t (k (Refused no_entry))]
  | Some v =>
      let key := key_of q v in
      match find (open_of t) key with
      | Some (Some a) => eRep [goes_on t (k (Ok a))]
      | Some None => eRep [goes_on t (k (Refused asks_itself))]
      | None =>
          let back := Back k (Some q) (scope_of t) (forces_of t) (open_of t) (place_of t) (stage_of t) in
          let at_ := 0 :: place_of t in
          match assumed (declare q) with
          | None => eRep [Task (rule q) (back :: stack t) v (forces_of t) ((key, None) :: open_of t) (group_of t) at_ (stage (declare q))]
          | Some x =>
              let start := Task (rule q) [MainOf at_] v (forces_of t) ((key, Some x) :: open_of t) at_ at_ (stage (declare q)) in
              eRound start (Group at_ (group_of t) (Round q key x start) [] [] None [] [])
                     (at_, fun r => Ret r, Task (Ret (Ok 0)) (back :: stack t) (scope_of t) (forces_of t) (open_of t)
                                                (group_of t) (place_of t) (stage_of t))
          end
      end
  end.

Definition block_alone (m : machine) (i : nat) (g : list nat) : bool :=
  negb (existsb (fun e => negb (Nat.eqb (fst e) i) && within m (group_of (snd e)) g) (indexed (tasks m))
        || existsb (fun h => strictly m (gid h) g) (groups m)
        || existsb (fun e => within m (fst (fst e)) g) (items m)).

Definition tell_effect (m : machine) (t : task) (f : fact) (v : nat) (k : prog) : option effect :=
  let g := group_of t in
  let c := fact_code f in
  if negb (holds_no_hole cells_of f v) then Some (eFail (Clash c v))
  else if made_here m g c then Some (eTell c v [stays t k])
  else
    let own := match f with Owned b _ => Nat.eqb b (block_of t) | Made c => is_hole c end in
    let outside_try := match f with Owned _ _ => is_block m (frame_of m g) | Made _ => false end in
    if negb own || outside_try then Some (eFail (Clash c v))
    else if negb (made_around m g c) then None
    else match held m g c with
         | Some w => match improve c w v with
                     | None => Some (eFail (Clash c v))
                     | Some u => if Nat.eqb u w then Some (eRep [stays t k]) else None
                     end
         | None => None
         end.

Definition decide (m : machine) (i : nat) (t : task) : option effect :=
  let g := group_of t in
  match prog_of t with
  | Ret r =>
      match stack t with
      | [BlockOf b] => if block_alone m i g && same_path (up_of m g) [] then Some (eLeave b r) else None
      | BlockOf b :: _ => Some (eLeave b r)
      | [] => Some (eRep [])
      | Back k q sc fo op pl st :: rest =>
          Some (eRep [match q with
                      | Some q => Task (k (passed declare q r)) rest sc fo op g (advance pl) st
                      | None => Task (k r) rest sc fo op g (place_of t) st end])
      | MainOf g' :: _ => if same_path g g' then Some (eMain g' r (place_of t)) else None
      | CheckOf q a :: _ => Some (if agrees declare q a r then eRep [] else eFail (Unmet q a))
      end
  | Ask (AtLeast f v) k =>
      match seen improve m t (fact_code f) with
      | Some w => if at_least improve (fact_code f) v w then Some (eRep [stays t (k (Ok 0))]) else None
      | None => None
      end
  | Ask (Final f) k =>
      match seen improve m t (fact_code f) with
      | Some w => if final (fact_code f) w then Some (eRep [stays t (k (Ok w))]) else None
      | None => None
      end
  | Ask (Ruled q us) k =>
      let checking := match stack t with CheckOf q' _ :: _ => Nat.eqb q q' | _ => false end in
      Some (if Nat.ltb 0 (stage (declare q)) && negb checking then eRep [goes_on t (k (Refused not_yet))] else ruled_effect t q us k)
  | Ask (NewCell kd) k =>
      let n := cell_name kd (map fst (open_of t)) (place_of t) in
      match kd with Hole => Some (eHole n [goes_on t (k (Ok n))]) | Name => Some (eRep [goes_on t (k (Ok n))]) end
  | Ask q k => Some (eRep [stays t (k (reading t q))])
  | Tell f v k => tell_effect m t f v k
  | Check q us a k =>
      let item := Task (Ask (Ruled q us) (fun r => Ret r)) [CheckOf q a] (scope_of t) (forces_of t) (open_of t) g
                       (place_of t) (stage_of t) in
      Some (if Nat.eqb (stage (declare q)) 0 then eRep [goes_on t k; item] else eItem (g, stage (declare q), item) [goes_on t k])
  | Put p body k =>
      Some (eRep [match entered_put t p with
                  | None => goes_on t (k (Refused put_refused))
                  | Some (sc', fo') => Task body (Back k None (scope_of t) (forces_of t) (open_of t) (place_of t) (stage_of t) :: stack t)
                                            sc' fo' (open_of t) g (place_of t) (stage_of t)
                  end])
  | Attempt body k =>
      if Nat.ltb 0 (stage_of t) then None
      else let try_ := is_block m (frame_of m g) && Nat.eqb (length (open_of t)) 1 && Nat.eqb (here (place_of t)) 0 in
           Some (eOpen body k (if try_ then Try (block_of t) else Frame))
  end.

(* ------------------------------------------------------------ a step is its decision, done *)

Lemma names_in_eq m x y : names_once m -> In x (groups m) -> In y (groups m) -> gid x = gid y -> x = y.
Proof.
  unfold names_once. intros N Hx Hy E. induction (groups m) as [| z l IH]; [contradiction |].
  inversion N as [| ? ? Hz N1]; subst. destruct Hx as [<- | Hx], Hy as [<- | Hy]; try reflexivity.
  - exfalso. apply Hz. rewrite E. apply in_map. assumption.
  - exfalso. apply Hz. rewrite <- E. apply in_map. assumption.
  - apply IH; assumption.
Qed.

Lemma edit_groups_id gn gs : edit_groups gn gNone gs = gs.
Proof. unfold edit_groups. induction gs as [| x gs IH]; simpl; [reflexivity |]. f_equal; [destruct (same_path _ _); reflexivity | exact IH]. Qed.

Lemma edit_groups_none m gn gf : find_group m gn = None -> edit_groups gn gf (groups m) = groups m.
Proof.
  unfold find_group, edit_groups. intro E. pose proof (find_none _ _ E) as N. clear E.
  induction (groups m) as [| x gs IH]; simpl; [reflexivity |].
  rewrite (N x (or_introl eq_refl)). f_equal. apply IH. intros y Hy. apply N. right. assumption.
Qed.

(* Setting the group found by its name is editing every group of that name. *)
Lemma set_group_edit m gn h gf :
  names_once m -> find_group m gn = Some h ->
  groups (set_group m (gapply gf h)) = edit_groups gn gf (groups m).
Proof.
  intros N E. assert (Hg : gid (gapply gf h) = gid h) by (destruct gf; reflexivity).
  apply find_group_some in E as [Hin Hn]. unfold set_group, with_groups, edit_groups; simpl.
  apply map_ext_in. intros x Hx. rewrite Hg, Hn. destruct (same_path (gid x) gn) eqn:Ex; [| reflexivity].
  apply same_path_true in Ex. rewrite (names_in_eq m x h N Hx Hin) by congruence. reflexivity.
Qed.

Lemma machine_eq m ts gs ws its xs vs sa st :
  tasks m = ts -> groups m = gs -> awaiting m = ws -> items m = its -> aside m = xs -> verdicts m = vs -> said m = sa -> steps m = st ->
  m = Machine ts gs ws its xs vs sa st.
Proof. destruct m; simpl; intros; subst; reflexivity. Qed.

Lemma replace_simple m i ts : replace m i ts = do_edit m i (Simple ts [] gNone [] [] []).
Proof. unfold replace, with_tasks. simpl. rewrite edit_groups_id. reflexivity. Qed.

Lemma set_simple m i ts gn gf :
  names_once m ->
  replace (match find_group m gn with Some h => set_group m (gapply gf h) | None => m end) i ts =
  do_edit m i (Simple ts gn gf [] [] []).
Proof.
  intros N. destruct (find_group m gn) as [h |] eqn:E.
  - simpl. apply machine_eq; try reflexivity. simpl. apply (set_group_edit m gn h gf N E).
  - rewrite replace_simple. simpl. rewrite edit_groups_id, (edit_groups_none m gn gf E). reflexivity.
Qed.

Lemma enter_rule_decide m i t q us k : enter_rule rule declare m i t q us k = do_edit m i (resolve m t (ruled_effect t q us k)).
Proof.
  unfold enter_rule, ruled_effect. destruct (view_of (scope_of t) us) as [v |]; [| apply replace_simple].
  destruct (find (open_of t) (key_of q v)) as [[a |] |]; try apply replace_simple.
  destruct (assumed (declare q)) as [x |]; [| apply replace_simple].
  simpl. rewrite edit_groups_id. reflexivity.
Qed.

Lemma conflict_drop m g why : conflict m g why = drop m (attempt_of m g) (Some why).
Proof. reflexivity. Qed.

Lemma step_decide m i t :
  names_once m -> step_task m i t = option_map (fun e => do_edit m i (resolve m t e)) (decide m i t).
Proof.
  intros N. unfold Machine.step_task, decide.
  destruct (prog_of t) as [r | q k | f v k | q us a k | p body k | body k] eqn:Ep.
  - (* Ret *)
    assert (Back : back_to improve declare m i t r =
                   match stack t with
                   | BlockOf b :: _ => do_edit m i (resolve m t (eLeave b r))
                   | [] => do_edit m i (resolve m t (eRep []))
                   | Back k q sc fo op pl st :: rest =>
                       do_edit m i (resolve m t (eRep [match q with
                                    | Some q => Task (k (passed declare q r)) rest sc fo op (group_of t) (advance pl) st
                                    | None => Task (k r) rest sc fo op (group_of t) (place_of t) st end]))
                   | MainOf g' :: _ => do_edit m i (resolve m t (eMain g' r (place_of t)))
                   | CheckOf q a :: _ => do_edit m i (resolve m t (if agrees declare q a r then eRep [] else eFail (Unmet q a)))
                   end).
    { unfold back_to. destruct (stack t) as [| [k q sc fo op pl st | g' | q a | b] rest].
      - apply replace_simple.
      - destruct q; apply replace_simple.
      - simpl. unfold keeps_round. destruct (find_group m g') as [h |] eqn:E.
        + assert (Es : set_group (replace m i []) (gapply (gMain r (place_of t)) h) =
                       do_edit m i (Simple [] g' (gMain r (place_of t)) [] [] [])).
          { apply machine_eq; try reflexivity. simpl.
            apply (set_group_edit (replace m i []) g' h (gMain r (place_of t))); [exact N | exact E]. }
          change (Group (gid h) (up h) (kind h) (layer h) (made h) (Some r) (place_of t) (frozen h)) with (gapply (gMain r (place_of t)) h).
          rewrite Es. destruct r as [v | d]; [| reflexivity]. simpl.
          destruct (round_kept declare (with_main (Ok v) (place_of t) h)); reflexivity.
        + destruct r; simpl; apply machine_eq; simpl; try reflexivity; rewrite (edit_groups_none m g' _ E); reflexivity.
      - destruct (agrees declare q a r); simpl; [apply replace_simple | reflexivity].
      - reflexivity. }
    rewrite !Back. clear Back.
    destruct (stack t) as [| [k q sc fo op pl st | g' | q a | b] [| fr rest]]; simpl; try reflexivity.
    all: try (destruct (agrees declare _ _ r); reflexivity).
    all: try (destruct (same_path (group_of t) g'); reflexivity).
    unfold block_alone. destruct (existsb _ _ || existsb _ _ || existsb _ _), (same_path (up_of m (group_of t)) []); reflexivity.
  - (* Ask *)
    destruct q as [f v | f | q us | | l | l | l | c | kd]; try (rewrite replace_simple; reflexivity).
    + destruct (seen improve m t (fact_code f)); [| reflexivity]. destruct (at_least improve (fact_code f) v n); [| reflexivity].
      simpl. rewrite replace_simple. reflexivity.
    + destruct (seen improve m t (fact_code f)); [| reflexivity]. destruct (final (fact_code f) n); [| reflexivity].
      simpl. rewrite replace_simple. reflexivity.
    + simpl. destruct (_ && _); [rewrite replace_simple; reflexivity | apply f_equal, enter_rule_decide].
    + unfold option_map. destruct kd; cbv beta iota zeta.
      * apply f_equal. exact (set_simple m i _ (group_of t) (gMade _) N).
      * rewrite replace_simple. reflexivity.
  - (* Tell *)
    unfold tell_effect. destruct (negb (holds_no_hole cells_of f v)); simpl; [reflexivity |].
    destruct (made_here m (group_of t) (fact_code f)); simpl.
    + rewrite told_in_decision. destruct (told_decision m (group_of t) (fact_code f) v) as [[x |] |]; simpl.
      * f_equal. unfold tell_in. exact (set_simple m i [stays t k] (group_of t) (gTold (fact_code f) x) N).
      * rewrite replace_simple. reflexivity.
      * reflexivity.
    + destruct (negb _ || _); simpl; [reflexivity |].
      destruct (negb (made_around m (group_of t) (fact_code f))); [reflexivity |].
      destruct (held m (group_of t) (fact_code f)); [| reflexivity].
      destruct (improve (fact_code f) n v); simpl; [| reflexivity].
      destruct (Nat.eqb n0 n); [| reflexivity]. simpl. rewrite replace_simple. reflexivity.
  - (* Check *)
    destruct (Nat.eqb (stage (declare q)) 0); simpl; [rewrite replace_simple; reflexivity |].
    f_equal. apply machine_eq; simpl; try reflexivity. rewrite edit_groups_id. reflexivity.
  - (* Put *)
    destruct (entered_put t p) as [[sc' fo'] |]; simpl; rewrite replace_simple; reflexivity.
  - (* Attempt *)
    destruct (Nat.ltb 0 (stage_of t)); [reflexivity |]. unfold option_map. f_equal.
    destruct (_ && _ && _); unfold attempted; cbv zeta; apply machine_eq; simpl; try reflexivity; rewrite edit_groups_id; reflexivity.
Qed.

(* ------------------------------------------------------------ the tree of groups *)

Definition found (m : machine) g := find_group m g <> None.

Lemma within_iff m x g : within m x g = true <-> In g (chain m x).
Proof.
  unfold within. rewrite existsb_exists. split.
  - intros [y [Hy E]]. apply same_path_true in E. subst. assumption.
  - intro H. exists g. split; [assumption | apply same_path_refl].
Qed.

Lemma found_iff m g : found m g <-> exists h, In h (groups m) /\ gid h = g.
Proof.
  unfold found, find_group. split.
  - intro H. destruct (List.find _ _) as [h |] eqn:E; [| contradiction]. apply find_some in E as [Hin E].
    apply same_path_true in E. exists h. split; assumption.
  - intros [h [Hin Hg]] E. pose proof (find_none _ _ E h Hin) as C. simpl in C. rewrite Hg, same_path_refl in C. discriminate.
Qed.

Lemma chain_root m : tree m -> chain m [] = [[]].
Proof. intros (_ & U & _). unfold chain. destruct (length (groups m)); simpl; [reflexivity |]. rewrite U. reflexivity. Qed.

Lemma chain_cons m x : tree m -> found m x -> x <> [] -> chain m x = x :: chain m (up_of m x).
Proof.
  intros T F Nx. pose proof T as (R & U & Up & All).
  destruct (find_group m x) as [h |] eqn:E; [| contradiction].
  pose proof E as E'. apply find_group_some in E' as [Hin Hg].
  destruct (Up h Hin) as [Fu Nu]; [congruence |].
  assert (Eu : up_of m x = up h) by (unfold up_of; rewrite E; reflexivity).
  pose proof (tree_root_in m x T) as Rx. unfold found in F. specialize (Rx F).
  unfold chain in *. destruct (length (groups m)) as [| n] eqn:L.
  - destruct (groups m); [contradiction | discriminate].
  - assert (Ex : climb (S n) m x = if same_path (up_of m x) x then [x] else x :: climb n m (up_of m x)) by reflexivity.
    rewrite Ex in Rx |- *. rewrite Eu in Rx |- *. destruct (same_path (up h) x) eqn:Sx.
    + apply same_path_true in Sx. exfalso. apply Nu. congruence.
    + f_equal. destruct Rx as [Rx | Rx]; [subst x; contradiction |].
      replace (S n) with (n + 1) by lia. symmetry. apply climb_stable; assumption.
Qed.

Lemma found_up m x : tree m -> found m x -> found m (up_of m x).
Proof.
  intros T F. destruct (list_eq_dec Nat.eq_dec x []) as [-> | Nx].
  - destruct T as (R & U & _). rewrite U. assumption.
  - pose proof T as (R & U & Up & _). unfold found in F. destruct (find_group m x) as [h |] eqn:E; [| contradiction].
    pose proof E as E'. apply find_group_some in E' as [Hin Hg]. unfold found, up_of. rewrite E.
    apply (Up h Hin). congruence.
Qed.

(* Induction from Root down the tree. *)
Lemma tree_ind m (P : list nat -> Prop) :
  tree m -> P [] -> (forall x, found m x -> x <> [] -> P (up_of m x) -> P x) -> forall x, found m x -> P x.
Proof.
  intros T P0 Ps. assert (H : forall n x, length (chain m x) <= n -> found m x -> P x).
  { induction n as [| n IH]; intros x L F.
    - destruct (chain_hd m x) as [r E]. rewrite E in L. simpl in L. lia.
    - destruct (list_eq_dec Nat.eq_dec x []) as [-> | Nx]; [assumption |].
      apply Ps; [assumption | assumption |]. apply IH; [| apply found_up; assumption].
      rewrite (chain_cons m x T F Nx) in L. simpl in L. lia. }
  intros x F. apply (H _ x (le_n _) F).
Qed.

Lemma chain_found m g x : tree m -> found m g -> In x (chain m g) -> found m x.
Proof.
  intros T Fg. revert x. pattern g. apply (tree_ind m); try assumption.
  - intros x Hx. rewrite chain_root in Hx by assumption. destruct Hx as [<- | []]. apply T.
  - intros y Fy Ny IH x Hx. rewrite (chain_cons m y T Fy Ny) in Hx. destruct Hx as [<- | Hx]; [assumption | apply IH; assumption].
Qed.

Lemma chain_suffix m g x : tree m -> found m g -> In x (chain m g) -> exists p, chain m g = p ++ chain m x.
Proof.
  intros T Fg. revert x. pattern g. apply (tree_ind m); try assumption.
  - intros x Hx. rewrite chain_root in Hx by assumption. destruct Hx as [<- | []]. exists []. reflexivity.
  - intros y Fy Ny IH x Hx. pose proof (chain_cons m y T Fy Ny) as E. rewrite E in Hx.
    destruct Hx as [<- | Hx]; [exists []; reflexivity |]. destruct (IH x Hx) as [p Ep].
    exists (y :: p). rewrite E, Ep. reflexivity.
Qed.

Lemma within_refl m g : within m g g = true.
Proof. apply within_iff. apply chain_head. Qed.

Lemma within_trans m x y z : tree m -> found m x -> within m x y = true -> within m y z = true -> within m x z = true.
Proof.
  intros T F H1 H2. apply within_iff in H1, H2. apply within_iff.
  destruct (chain_suffix m x y T F H1) as [p E]. rewrite E. apply in_or_app. right. assumption.
Qed.

Lemma within_antisym m x y : tree m -> found m x -> within m x y = true -> within m y x = true -> x = y.
Proof.
  intros T F H1 H2. apply within_iff in H1, H2.
  destruct (chain_suffix m x y T F H1) as [p E]. destruct (chain_suffix m y x T (chain_found m x y T F H1) H2) as [q E'].
  assert (L : length p + length q = 0).
  { assert (length (chain m x) = length p + length q + length (chain m x)) as L.
    { rewrite E at 1. rewrite length_app, E', length_app. lia. }
    lia. }
  destruct p; [| simpl in L; lia]. simpl in E.
  destruct (chain_hd m x) as [r1 E1], (chain_hd m y) as [r2 E2]. rewrite E, E2 in E1. injection E1 as ->. reflexivity.
Qed.

Lemma within_step m x g : tree m -> found m x -> x <> [] -> within m x g = same_path g x || within m (up_of m x) g.
Proof. intros T F N. unfold within at 1. rewrite (chain_cons m x T F N). reflexivity. Qed.

(* ------------------------------------------------------------ a decision stays *)

(* A read joins the layers it sees (`visible`, Invariants.v), and they
   join (`reads_join`). *)
Lemma held_joined m g f : reads_join improve m -> join_all f (on_groups m (visible m g f) f) = Some (held m g f).
Proof.
  intro J. destruct (join_all f (on_groups m (visible m g f) f)) as [o |] eqn:E; [| exfalso; exact (J g f E)].
  change (held m g f) with (held_in improve m (visible m g f) f). rewrite (held_in_join m _ f o E). reflexivity.
Qed.

(* Every value a read sees in [m] is below a value it sees in [m']. *)
Definition dominates (m m' : machine) (g g' : list nat) :=
  forall f x v, In x (visible m g f) -> find (layer_of m x) f = Some v ->
  exists x' v', In x' (visible m' g' f) /\ find (layer_of m' x') f = Some v' /\ below f v v'.

Lemma held_grows_dominated m m' g g' f w :
  reads_join improve m -> reads_join improve m' -> dominates m m' g g' ->
  held m g f = Some w -> exists w', held m' g' f = Some w' /\ below f w w'.
Proof.
  intros J J' D H. pose proof (held_joined m g f J) as E. pose proof (held_joined m' g' f J') as E'. rewrite H in E.
  assert (Hne : on_groups m (visible m g f) f <> []) by (eapply join_all_some_in; eassumption).
  destruct (on_groups m (visible m g f) f) as [| v0 l0] eqn:El; [contradiction |].
  assert (Hv0 : In v0 (on_groups m (visible m g f) f)) by (rewrite El; left; reflexivity).
  apply in_on_groups in Hv0 as [x0 [Hx0 F0]]. destruct (D f x0 v0 Hx0 F0) as (x0' & v0' & Hx0' & F0' & _).
  destruct (held m' g' f) as [w' |] eqn:Hw'.
  - exists w'. split; [reflexivity |]. rewrite <- El in E. apply (join_all_least f _ w w' E).
    intros v Hv. apply in_on_groups in Hv as [x [Hx F]]. destruct (D f x v Hx F) as (x' & v' & Hx' & F' & U).
    apply up_trans with v'; [assumption |]. apply (join_all_upper f _ w' E').
    apply in_on_groups. exists x'. split; assumption.
  - exfalso. apply join_all_nil in E'. assert (In v0' (on_groups m' (visible m' g' f) f)) by (apply in_on_groups; exists x0'; split; assumption).
    rewrite E' in H0. contradiction.
Qed.

(* What a task in group [g] reads, only grown from [m] to [m']: the
   groups on its chain climb alike and are of the same kind; each layer
   on the chain holds at least what it held; cells made on the chain stay
   made, and a cell newly made there is a hole made nowhere on the chain
   before; what a group on the chain made inside it stays; blocks that
   left stay left. *)
Definition grown (m m' : machine) (g : list nat) :=
  tree m /\ found m g /\ reads_join improve m /\ reads_join improve m' /\
  (forall x, In x (chain m g) -> chain m' x = chain m x /\ kind_of m' x = kind_of m x) /\
  (forall x c v, In x (chain m g) -> find (layer_of m x) c = Some v -> exists v', find (layer_of m' x) c = Some v' /\ below c v v') /\
  (forall x c, In x (chain m g) -> In c (made_of m x) -> In c (made_of m' x)) /\
  (forall x c, In x (chain m g) -> In c (made_of m' x) ->
               In c (made_of m x) \/ (is_hole c = true /\ forall y, In y (chain m g) -> ~ In c (made_of m y))) /\
  (forall y f v r, In y (chain m g) -> find (layer_of m y) f = Some v -> round_around m y = Some r ->
                   made_inside m r f = true -> made_inside m' r f = true) /\
  (forall b, gone m b = true -> gone m' b = true).

Lemma grown_chain m m' g : grown m m' g -> chain m' g = chain m g.
Proof. intros (_ & _ & _ & _ & Ck & _). apply (Ck g (chain_head m g)). Qed.

Lemma grown_inner m m' g x y : grown m m' g -> In x (chain m g) -> In y (chain m x) -> In y (chain m g).
Proof.
  intros (T & F & _) Hx Hy. destruct (chain_suffix m g x T F Hx) as [p E]. rewrite E. apply in_or_app. right. exact Hy.
Qed.

Lemma find_ext_in {A} (p q : A -> bool) l : (forall x, In x l -> p x = q x) -> List.find p l = List.find q l.
Proof. induction l as [| x l IH]; intro H; simpl; [reflexivity |]. rewrite (H x (or_introl eq_refl)), IH; auto. intros; apply H; right; assumption. Qed.

Lemma grown_round_around m m' g x : grown m m' g -> In x (chain m g) -> round_around m' x = round_around m x.
Proof.
  intros G Hx. pose proof G as (_ & _ & _ & _ & Ck & _). unfold round_around. rewrite (proj1 (Ck x Hx)).
  apply find_ext_in. intros y Hy. unfold is_round. rewrite (proj2 (Ck y (grown_inner m m' g x y G Hx Hy))). reflexivity.
Qed.

Lemma grown_visible m m' g f x v :
  grown m m' g -> In x (visible m g f) -> find (layer_of m x) f = Some v -> In x (visible m' g f).
Proof.
  intros G. pose proof G as (_ & _ & _ & _ & _ & _ & _ & _ & Mi & _). unfold visible. rewrite (grown_chain m m' g G), !filter_In.
  intros [Hx P] Fx. split; [exact Hx |]. rewrite (grown_round_around m m' g x G Hx).
  destruct (round_around m x) as [r |] eqn:Er; [| exact P]. apply (Mi x f v r Hx Fx Er P).
Qed.

Lemma visible_chain m g f x : In x (visible m g f) -> In x (chain m g).
Proof. unfold visible. rewrite filter_In. tauto. Qed.

Lemma held_grown m m' g c w : grown m m' g -> held m g c = Some w -> exists w', held m' g c = Some w' /\ below c w w'.
Proof.
  intros G H. pose proof G as (_ & _ & J & J' & _ & L & _).
  apply (held_grows_dominated m m' g g c w J J'); [| exact H].
  intros f x v Hx F. destruct (L x f v (visible_chain m g f x Hx) F) as (v' & F' & U).
  exists x, v'. split; [apply (grown_visible m m' g f x v G Hx F) | split; assumption].
Qed.

Lemma seen_grown m m' t c w : grown m m' (group_of t) -> seen improve m t c = Some w ->
  exists w', seen improve m' t c = Some w' /\ below c w w'.
Proof.
  intros G H. pose proof G as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Gv). unfold seen in *.
  destruct (fact_of_code c) as [b n | n].
  - destruct (Nat.eqb b (block_of t) || gone m b) eqn:E; [| discriminate].
    assert (E' : Nat.eqb b (block_of t) || gone m' b = true).
    { apply orb_true_iff in E as [E | E]; apply orb_true_iff; [left | right; apply Gv]; assumption. }
    rewrite E'. eapply held_grown; eassumption.
  - eapply held_grown; eassumption.
Qed.

Lemma existsb_eqb_in c l : existsb (Nat.eqb c) l = true <-> In c l.
Proof.
  rewrite existsb_exists. split; [intros [x [Hx E]]; apply Nat.eqb_eq in E; subst; assumption | intro H; exists c; split; [assumption | apply Nat.eqb_refl]].
Qed.

Lemma made_around_grown m m' g c : grown m m' g -> made_around m g c = true -> made_around m' g c = true.
Proof.
  intros G H. pose proof G as (_ & _ & _ & _ & _ & _ & Mg & _). unfold made_around in *. destruct (fact_of_code c); [reflexivity |].
  rewrite (grown_chain m m' g G). apply existsb_exists in H as [x [Hx E]]. apply existsb_exists. exists x. split; [assumption |].
  apply existsb_eqb_in. apply Mg; [assumption |]. apply existsb_eqb_in. assumption.
Qed.

Lemma through_grown m m' g x : grown m m' g -> In x (chain m g) -> through m' x = through m x.
Proof. intros (_ & _ & _ & _ & Ck & _) Hx. unfold through. rewrite (proj2 (Ck x Hx)). reflexivity. Qed.

Lemma frame_of_grown m m' g : grown m m' g -> frame_of m' g = frame_of m g.
Proof.
  intro G. unfold frame_of. rewrite (grown_chain m m' g G). f_equal. apply filter_ext_in. intros x Hx.
  rewrite (through_grown m m' g x G Hx). reflexivity.
Qed.

Lemma upto_frame_in m l : forall x, In x (upto_frame m l) -> In x l.
Proof. induction l as [| y l IH]; simpl; [tauto |]. destruct (through m y); simpl; intros x [<- | H]; auto. contradiction. Qed.

Lemma to_frame_grown m m' g : grown m m' g -> to_frame m' g = to_frame m g.
Proof.
  intro G. unfold to_frame. rewrite (grown_chain m m' g G).
  assert (E : forall l, (forall x, In x l -> In x (chain m g)) -> upto_frame m' l = upto_frame m l).
  { induction l as [| x l IH]; intro H; simpl; [reflexivity |]. rewrite (through_grown m m' g x G (H x (or_introl eq_refl))).
    rewrite IH; [reflexivity | intros y Hy; apply H; right; exact Hy]. }
  apply E. tauto.
Qed.

Lemma frame_of_in m g : In (frame_of m g) (chain m g).
Proof.
  unfold frame_of. destruct (filter _ (chain m g)) as [| x l] eqn:E; simpl; [apply chain_head |].
  assert (In x (filter (fun h => negb (through m h)) (chain m g))) by (rewrite E; left; reflexivity).
  apply filter_In in H. tauto.
Qed.

Lemma is_block_grown m m' g : grown m m' g -> is_block m (frame_of m g) = is_block m' (frame_of m' g).
Proof.
  intros G. rewrite (frame_of_grown m m' g G). pose proof G as (_ & _ & _ & _ & Ck & _). unfold is_block.
  rewrite (proj2 (Ck _ (frame_of_in m g))). reflexivity.
Qed.

Lemma to_frame_chain m g x : In x (to_frame m g) -> In x (chain m g).
Proof. unfold to_frame. apply upto_frame_in. Qed.

Lemma made_here_grown m m' g c :
  grown m m' g -> made_around m g c = true -> made_here m' g c = made_here m g c.
Proof.
  intros G Ma. pose proof G as (_ & _ & _ & _ & Ck & _ & Mg & Mn & _). unfold made_here. unfold made_around in Ma.
  rewrite (frame_of_grown m m' g G), (proj2 (Ck _ (frame_of_in m g))), (to_frame_grown m m' g G).
  destruct (fact_of_code c) as [b n | c']; [reflexivity |].
  destruct (existsb (fun h => existsb (Nat.eqb c') (made_of m h)) (to_frame m g)) eqn:E.
  - apply existsb_exists in E as [x [Hx Ex]]. apply existsb_exists. exists x. split; [exact Hx |].
    apply existsb_eqb_in. apply Mg; [apply to_frame_chain, Hx | apply existsb_eqb_in, Ex].
  - apply not_true_iff_false. intro E'. apply existsb_exists in E' as [x [Hx Ex]]. apply existsb_eqb_in in Ex.
    destruct (Mn x c' (to_frame_chain m g x Hx) Ex) as [Hin | [_ Hn]].
    + apply not_true_iff_false in E. apply E. apply existsb_exists. exists x. split; [exact Hx | apply existsb_eqb_in, Hin].
    + apply existsb_exists in Ma as [y [Hy Ey]]. apply existsb_eqb_in in Ey. exfalso. apply (Hn y Hy Ey).
Qed.
Lemma made_here_grows m m' g c : grown m m' g -> made_here m g c = true -> made_here m' g c = true.
Proof.
  intros G H. pose proof G as (_ & _ & _ & _ & Ck & _ & Mg & _). unfold made_here in *.
  rewrite (frame_of_grown m m' g G), (proj2 (Ck _ (frame_of_in m g))), (to_frame_grown m m' g G).
  destruct (fact_of_code c); [exact H |]. apply existsb_exists in H as [x [Hx Ex]]. apply existsb_exists. exists x.
  split; [exact Hx | apply existsb_eqb_in; apply Mg; [apply to_frame_chain, Hx | apply existsb_eqb_in, Ex]].
Qed.

(* A fact made here only after: a hole made nowhere around before. *)
Lemma made_here_new m m' g c :
  grown m m' g -> made_here m g c = false -> made_here m' g c = true ->
  exists c', fact_of_code c = Made c' /\ is_hole c' = true /\ made_around m g c = false.
Proof.
  intros G H H'. pose proof G as (_ & _ & _ & _ & Ck & _ & Mg & Mn & _). unfold made_here in *.
  rewrite (frame_of_grown m m' g G), (proj2 (Ck _ (frame_of_in m g))), (to_frame_grown m m' g G) in H'.
  unfold made_around. destruct (fact_of_code c) as [b n | c']; [congruence |]. exists c'. split; [reflexivity |].
  apply existsb_exists in H' as [x [Hx Ex]]. apply existsb_eqb_in in Ex.
  destruct (Mn x c' (to_frame_chain m g x Hx) Ex) as [Hin | [Hh Hn]].
  - exfalso. apply not_true_iff_false in H. apply H. apply existsb_exists. exists x. split; [exact Hx | apply existsb_eqb_in, Hin].
  - split; [exact Hh |]. apply not_true_iff_false. intro E. apply existsb_exists in E as [y [Hy Ey]].
    apply existsb_eqb_in in Ey. apply (Hn y Hy Ey).
Qed.

Lemma tell_effect_grown m m' t f v k e :
  grown m m' (group_of t) -> tell_effect m t f v k = Some e -> tell_effect m' t f v k = Some e.
Proof.
  intros G H. unfold tell_effect in *.
  destruct (negb (holds_no_hole cells_of f v)); [assumption |].
  rewrite <- (is_block_grown m m' (group_of t) G).
  destruct (made_here m (group_of t) (fact_code f)) eqn:Mh.
  - rewrite (made_here_grows m m' _ _ G Mh). assumption.
  - destruct (made_here m' (group_of t) (fact_code f)) eqn:Mh'.
    + exfalso. destruct (made_here_new m m' _ _ G Mh Mh') as (c' & Fc & Hh & Ma).
      rewrite fact_of_code_code in Fc. subst f. rewrite Ma in H. simpl in H. rewrite Hh in H. discriminate.
    + destruct (negb _ || _); [assumption |].
      destruct (made_around m (group_of t) (fact_code f)) eqn:Ea; [| discriminate].
      rewrite (made_around_grown m m' _ _ G Ea). simpl.
      destruct (held m (group_of t) (fact_code f)) as [w |] eqn:Hw; [| discriminate].
      destruct (held_grown m m' _ _ w G Hw) as [w' [Hw' U]]. rewrite Hw'.
      destruct (improve (fact_code f) w v) as [u |] eqn:Eu.
      * destruct (Nat.eqb u w) eqn:Euw; [| discriminate]. apply Nat.eqb_eq in Euw. subst u.
        assert (Uv : below (fact_code f) v w) by (unfold Design.up; rewrite (proj1 (proj2 laws)); assumption).
        assert (Uv' : below (fact_code f) v w') by (apply up_trans with w; assumption).
        unfold Design.up in Uv'. rewrite (proj1 (proj2 laws)) in Uv'. rewrite Uv', Nat.eqb_refl. assumption.
      * rewrite (join_none_up _ w v w' Eu U). assumption.
Qed.

Lemma decide_grown m m' i i' t e :
  grown m m' (group_of t) ->
  (forall b r, e = eLeave b r -> block_alone m i (group_of t) = true -> up_of m (group_of t) = [] ->
               block_alone m' i' (group_of t) = true /\ up_of m' (group_of t) = []) ->
  decide m i t = Some e -> decide m' i' t = Some e.
Proof.
  intros G B H. unfold decide in *. destruct (prog_of t) as [r | q k | f v k | q us a k | p body k | body k].
  - destruct (stack t) as [| [] [|]]; try assumption.
    destruct (block_alone m i (group_of t) && same_path (up_of m (group_of t)) []) eqn:Ba; [| discriminate].
    apply andb_prop in Ba as [Ba Bu]. apply same_path_true in Bu. injection H as <-.
    destruct (B _ _ eq_refl Ba Bu) as [Ba' Bu']. rewrite Ba', Bu', same_path_refl. reflexivity.
  - destruct q as [f v | f | q us | | l | l | l | c | kd]; try assumption.
    + destruct (seen improve m t (fact_code f)) as [w |] eqn:E; [| discriminate].
      destruct (seen_grown m m' t _ w G E) as [w' [E' U]]. rewrite E'.
      destruct (at_least improve (fact_code f) v w) eqn:A; [| discriminate].
      apply at_least_reads_up in A. assert (A' : at_least improve (fact_code f) v w' = true) by (apply at_least_reads_up; apply up_trans with w; assumption).
      rewrite A'. assumption.
    + destruct (seen improve m t (fact_code f)) as [w |] eqn:E; [| discriminate].
      destruct (seen_grown m m' t _ w G E) as [w' [E' U]]. rewrite E'.
      destruct (final (fact_code f) w) eqn:Fw; [| discriminate].
      rewrite (kept (fact_code f) w w' w' Fw U), Fw. assumption.
  - apply (tell_effect_grown m m' t f v k e G H).
  - assumption.
  - assumption.
  - rewrite <- (is_block_grown m m' (group_of t) G). assumption.
Qed.

(* ------------------------------------------------------------ a simple edit *)

Lemma gapply_gid k h : gid (gapply k h) = gid h. Proof. destruct k; reflexivity. Qed.
Lemma gapply_up k h : up (gapply k h) = up h. Proof. destruct k; reflexivity. Qed.
Lemma gapply_kind k h : kind (gapply k h) = kind h. Proof. destruct k; reflexivity. Qed.

Definition at_name gn k (h : group) := if same_path (gid h) gn then gapply k h else h.

Lemma at_name_gid gn k h : gid (at_name gn k h) = gid h.
Proof. unfold at_name. destruct (same_path _ _); [apply gapply_gid | reflexivity]. Qed.
Lemma at_name_up gn k h : up (at_name gn k h) = up h.
Proof. unfold at_name. destruct (same_path _ _); [apply gapply_up | reflexivity]. Qed.
Lemma at_name_kind gn k h : kind (at_name gn k h) = kind h.
Proof. unfold at_name. destruct (same_path _ _); [apply gapply_kind | reflexivity]. Qed.

Lemma find_group_simple m i ts gn k ng nw ni x :
  find_group (do_edit m i (Simple ts gn k ng nw ni)) x =
  match List.find (fun h => same_path (gid h) x) ng with
  | Some h => Some h
  | None => option_map (at_name gn k) (find_group m x)
  end.
Proof.
  unfold find_group; simpl. rewrite find_app. destruct (List.find _ ng); [reflexivity |].
  unfold edit_groups. fold (at_name gn k). induction (groups m) as [| y l IH]; simpl; [reflexivity |].
  rewrite at_name_gid. destruct (same_path (gid y) x); [reflexivity | exact IH].
Qed.

(* New groups have names no group had. *)
Definition fresh (m : machine) (ng : list group) := forall h, In h ng -> find_group m (gid h) = None.

Lemma find_group_simple_old m i ts gn k ng nw ni x :
  fresh m ng -> found m x -> find_group (do_edit m i (Simple ts gn k ng nw ni)) x = option_map (at_name gn k) (find_group m x).
Proof.
  intros Fr F. rewrite find_group_simple. destruct (List.find _ ng) as [h |] eqn:E; [| reflexivity].
  apply find_some in E as [Hin E]. apply same_path_true in E. exfalso. apply F. rewrite <- E. apply Fr. assumption.
Qed.

Lemma up_of_simple m i ts gn k ng nw ni x :
  fresh m ng -> found m x -> up_of (do_edit m i (Simple ts gn k ng nw ni)) x = up_of m x.
Proof.
  intros Fr F. unfold up_of. rewrite (find_group_simple_old m i ts gn k ng nw ni x Fr F).
  destruct (find_group m x); [apply at_name_up | reflexivity].
Qed.

Lemma kind_of_simple m i ts gn k ng nw ni x :
  fresh m ng -> found m x -> kind_of (do_edit m i (Simple ts gn k ng nw ni)) x = kind_of m x.
Proof.
  intros Fr F. unfold kind_of. rewrite (find_group_simple_old m i ts gn k ng nw ni x Fr F).
  destruct (find_group m x); [apply at_name_kind | reflexivity].
Qed.

Lemma found_simple m i ts gn k ng nw ni x : fresh m ng -> found m x -> found (do_edit m i (Simple ts gn k ng nw ni)) x.
Proof.
  intros Fr F. unfold found. rewrite (find_group_simple_old m i ts gn k ng nw ni x Fr F).
  unfold found in F. destruct (find_group m x); [discriminate | contradiction].
Qed.

Lemma chain_simple m i ts gn k ng nw ni x :
  tree m -> tree (do_edit m i (Simple ts gn k ng nw ni)) -> fresh m ng -> found m x ->
  chain (do_edit m i (Simple ts gn k ng nw ni)) x = chain m x.
Proof.
  intros T T' Fr F. apply chain_same; try assumption. intros y Hy. pose proof (chain_found m x y T F Hy) as Fy.
  split; [apply up_of_simple; assumption | apply found_simple; assumption].
Qed.

Lemma within_simple m i ts gn k ng nw ni x g :
  tree m -> tree (do_edit m i (Simple ts gn k ng nw ni)) -> fresh m ng -> found m x ->
  within (do_edit m i (Simple ts gn k ng nw ni)) x g = within m x g.
Proof. intros. unfold within. rewrite chain_simple by assumption. reflexivity. Qed.

Lemma find_group_found m x h : find_group m x = Some h -> found m x.
Proof. intros E. unfold found. rewrite E. discriminate. Qed.

Lemma layer_of_simple m i ts gn k ng nw ni x :
  fresh m ng -> found m x ->
  layer_of (do_edit m i (Simple ts gn k ng nw ni)) x = match find_group m x with Some h => layer (at_name gn k h) | None => [] end.
Proof. intros Fr F. unfold layer_of. rewrite (find_group_simple_old m i ts gn k ng nw ni x Fr F). destruct (find_group m x); reflexivity. Qed.

Lemma made_of_simple m i ts gn k ng nw ni x :
  fresh m ng -> found m x ->
  made_of (do_edit m i (Simple ts gn k ng nw ni)) x = match find_group m x with Some h => made (at_name gn k h) | None => [] end.
Proof. intros Fr F. unfold made_of. rewrite (find_group_simple_old m i ts gn k ng nw ni x Fr F). destruct (find_group m x); reflexivity. Qed.

Lemma made_gapply k h c : In c (made h) -> In c (made (gapply k h)).
Proof. destruct k; simpl; auto. Qed.

Lemma made_at_name gn k h c : In c (made h) -> In c (made (at_name gn k h)).
Proof. unfold at_name. destruct (same_path _ _); [apply made_gapply | auto]. Qed.

(* A change that only grows a group's layer, and makes only holes. *)
Definition change_ok (m : machine) gn k :=
  forall h, find_group m gn = Some h ->
  (forall c v, find (layer h) c = Some v -> exists v', find (layer (gapply k h)) c = Some v' /\ below c v v') /\
  (forall c, In c (made (gapply k h)) -> In c (made h) \/ is_hole c = true).

Lemma one_maker_of m c x y : one_maker m -> In c (made_of m x) -> In c (made_of m y) -> x = y.
Proof.
  intros O Hx Hy. unfold made_of in *.
  destruct (find_group m x) as [hx |] eqn:Ex; [| contradiction]. destruct (find_group m y) as [hy |] eqn:Ey; [| contradiction].
  apply find_group_some in Ex as [Inx Gx], Ey as [Iny Gy]. rewrite <- Gx, <- Gy. apply (O c); assumption.
Qed.

Lemma made_inside_simple m i ts gn k ng nw ni r f :
  tree m -> tree (do_edit m i (Simple ts gn k ng nw ni)) -> fresh m ng ->
  made_inside m r f = true -> made_inside (do_edit m i (Simple ts gn k ng nw ni)) r f = true.
Proof.
  intros T T2 Fr H. unfold made_inside in *.
  change (groups (do_edit m i (Simple ts gn k ng nw ni))) with (ng ++ map (at_name gn k) (groups m)).
  destruct (fact_of_code f) as [b n | c]; rewrite existsb_app;
    apply orb_true_iff; right;
    apply existsb_exists in H as [h [Hh Ph]]; apply existsb_exists; exists (at_name gn k h); (split; [apply in_map; exact Hh |]);
    (assert (Fh : found m (gid h)) by (apply found_iff; exists h; split; [exact Hh | reflexivity]));
    rewrite at_name_gid, (within_simple m i ts gn k ng nw ni (gid h) r T T2 Fr Fh).
  - rewrite at_name_kind. exact Ph.
  - apply andb_prop in Ph as [P1 P2]. rewrite P1. simpl. apply existsb_eqb_in. apply made_at_name. apply existsb_eqb_in. exact P2.
Qed.

Lemma grown_simple m i ts gn k ng nw ni g :
  let m2 := do_edit m i (Simple ts gn k ng nw ni) in
  reads_join improve m -> reads_join improve m2 -> tree m -> tree m2 -> one_maker m2 ->
  fresh m ng -> found m g -> change_ok m gn k -> grown m m2 g.
Proof.
  intros m2 J J2 T T2 O Fr F K.
  assert (Fx : forall x, In x (chain m g) -> found m x) by (intros x Hx; apply (chain_found m g x T F Hx)).
  assert (Lx : forall x c v, In x (chain m g) -> find (layer_of m x) c = Some v ->
                             exists v', find (layer_of m2 x) c = Some v' /\ below c v v').
  { intros x c v Hx E. subst m2. rewrite layer_of_simple by (try apply Fx; assumption).
    unfold layer_of in E. destruct (find_group m x) as [h |] eqn:Eh; [| discriminate]. unfold at_name.
    destruct (same_path (gid h) gn) eqn:Es.
    - apply same_path_true in Es. apply find_group_some in Eh as Eh'. destruct Eh' as [_ Hg].
      rewrite Es in Hg. subst x. apply (proj1 (K h Eh)). assumption.
    - exists v. split; [assumption | apply up_refl]. }
  assert (Mx : forall x c, In x (chain m g) -> In c (made_of m x) -> In c (made_of m2 x)).
  { intros x c Hx E. subst m2. rewrite made_of_simple by (try apply Fx; assumption).
    unfold made_of in E. destruct (find_group m x); [apply made_at_name; assumption | contradiction]. }
  split; [exact T |]. split; [exact F |]. split; [exact J |]. split; [exact J2 |].
  split; [intros x Hx; split; [apply chain_simple; try apply Fx; assumption | apply kind_of_simple; try apply Fx; assumption] |].
  split; [exact Lx |]. split; [exact Mx |]. split.
  - intros x c Hx Hc. destruct (in_dec Nat.eq_dec c (made_of m x)) as [Hin | Hout]; [left; assumption | right].
    assert (Hh : is_hole c = true).
    { subst m2. rewrite made_of_simple in Hc by (try apply Fx; assumption). unfold made_of in Hout.
      destruct (find_group m x) as [h |] eqn:Eh; [| contradiction]. unfold at_name in Hc.
      destruct (same_path (gid h) gn) eqn:Es; [| contradiction].
      apply same_path_true in Es. apply find_group_some in Eh as Eh'. destruct Eh' as [_ Hg]. rewrite Es in Hg. subst x.
      destruct (proj2 (K h Eh) c Hc); [contradiction | assumption]. }
    split; [assumption |]. intros y Hy Hcy. apply Hout.
    assert (y = x) as -> by (apply (one_maker_of m2 c y x O); [apply Mx; assumption | assumption]). assumption.
  - split; [intros y f v r _ _ _ H; apply made_inside_simple; assumption | intros b Hb; exact Hb].
Qed.

(* ------------------------------------------------------------ positions *)

Lemma two_positions {A} (l : list A) i j x y :
  i <> j -> nth_error l i = Some x -> nth_error l j = Some y ->
  exists R, Permutation (without i l) (y :: R) /\ Permutation (without j l) (x :: R).
Proof.
  intros Ne Hi Hj. pose proof (without_perm l i x Hi) as Pt.
  assert (Hu : In y (without i l)) by (apply (in_without l i j); assumption).
  apply In_nth_error in Hu as [k Hk]. pose proof (without_perm _ k y Hk) as Pu.
  exists (without k (without i l)). split; [assumption |].
  apply (Permutation_cons_inv (a := y)). eapply Permutation_trans; [apply Permutation_sym, without_perm; assumption |].
  eapply Permutation_trans; [apply Pt |]. eapply Permutation_trans; [apply perm_skip, Pu |]. apply perm_swap.
Qed.

Lemma without_of_perm {A} (l l' : list A) i x : nth_error l i = Some x -> Permutation l (x :: l') -> Permutation (without i l) l'.
Proof.
  intros H P. apply (Permutation_cons_inv (a := x)). eapply Permutation_trans; [apply Permutation_sym, without_perm; eassumption | assumption].
Qed.

(* The tasks other than [t] after a step of [u] that replaced [u] by [ts]. *)
Lemma others_after m i j t u ts i2 :
  i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  nth_error (ts ++ without j (tasks m)) i2 = Some t ->
  exists R, Permutation (without i (tasks m)) (u :: R) /\ Permutation (without i2 (ts ++ without j (tasks m))) (ts ++ R) /\
            Permutation (without j (tasks m)) (t :: R).
Proof.
  intros Ne Hi Hj Hi2. destruct (two_positions (tasks m) i j t u Ne Hi Hj) as [R [P1 P2]].
  exists R. split; [assumption |]. split; [| assumption]. apply (without_of_perm _ _ i2 t Hi2).
  eapply Permutation_trans; [apply Permutation_app_head, P2 |]. apply Permutation_sym, Permutation_middle.
Qed.

Lemma block_alone_iff m i g :
  block_alone m i g = true <->
  (forall w, In w (without i (tasks m)) -> within m (group_of w) g = false) /\
  (forall h, In h (groups m) -> strictly m (gid h) g = false) /\
  (forall e, In e (items m) -> within m (fst (fst e)) g = false).
Proof.
  unfold block_alone. rewrite (existsb_other_index (fun w => within m (group_of w) g)), negb_true_iff, !orb_false_iff.
  assert (X : forall {A} (p : A -> bool) l, existsb p l = false <-> forall x, In x l -> p x = false).
  { intros A p l. split.
    - intros H x Hx. apply not_true_iff_false. intro E. apply not_true_iff_false in H. apply H. apply existsb_exists. exists x. split; assumption.
    - intro H. apply not_true_iff_false. intro E. apply existsb_exists in E as [x [Hx E]]. rewrite (H x Hx) in E. discriminate. }
  rewrite !X. tauto.
Qed.

Lemma within_new m i ts gn k nw ni h g :
  let m2 := do_edit m i (Simple ts gn k [h] nw ni) in
  tree m -> tree m2 -> fresh m [h] -> found m (up h) -> found m g ->
  within m2 (gid h) g = same_path g (gid h) || within m (up h) g.
Proof.
  intros m2 T T2 Fr Fu Fg.
  assert (Fh : find_group m2 (gid h) = Some h) by (subst m2; rewrite find_group_simple; simpl; rewrite same_path_refl; reflexivity).
  assert (Nr : gid h <> []) by (intro E; pose proof (Fr h (or_introl eq_refl)) as N; rewrite E in N; destruct T as [R _]; contradiction).
  rewrite (within_step m2 (gid h) g T2 (find_group_found _ _ _ Fh) Nr).
  assert (Eu : up_of m2 (gid h) = up h) by (unfold up_of; rewrite Fh; reflexivity). rewrite Eu.
  subst m2. rewrite within_simple by assumption. reflexivity.
Qed.

(* ------------------------------------------------------------ a drop *)

Definition woken (ws : list waiter) g r (at_ : option (list nat)) : list task :=
  match List.find (fun e => same_path (fst (fst e)) g) ws with
  | Some (_, k, t) =>
      [Task (k r) (stack t) (scope_of t) (forces_of t) (open_of t) (group_of t)
            (match at_ with Some p => p | None => place_of t end) (stage_of t)]
  | None => []
  end.
Definition unwaited (ws : list waiter) g := filter (fun e => negb (same_path (fst (fst e)) g)) ws.

Lemma unwaited_none ws g : List.find (fun e => same_path (fst (fst e)) g) ws = None -> unwaited ws g = ws.
Proof.
  intro E. pose proof (find_none _ _ E) as N. unfold unwaited. induction ws as [| e ws IH]; simpl; [reflexivity |].
  rewrite (N e (or_introl eq_refl)). simpl. f_equal. apply IH.
  - simpl in E. rewrite (N e (or_introl eq_refl)) in E. assumption.
  - intros; apply N; right; assumption.
Qed.

Lemma resume_fields m g r a :
  tasks (resume m g r a) = woken (awaiting m) g r a ++ tasks m /\ groups (resume m g r a) = groups m /\
  awaiting (resume m g r a) = unwaited (awaiting m) g /\ items (resume m g r a) = items m /\
  aside (resume m g r a) = aside m /\ verdicts (resume m g r a) = verdicts m.
Proof.
  unfold resume, woken. destruct (List.find (fun e => same_path (fst (fst e)) g) (awaiting m)) as [[[x k] t] |] eqn:E; simpl;
    [repeat split; reflexivity |].
  rewrite unwaited_none by assumption. repeat split; reflexivity.
Qed.

Lemma find_filter_keep {A} (p q : A -> bool) l : (forall x, p x = true -> q x = true) -> List.find p (filter q l) = List.find p l.
Proof.
  intro H. induction l as [| x l IH]; simpl; [reflexivity |].
  destruct (q x) eqn:Eq; simpl; destruct (p x) eqn:Ep; try reflexivity; [assumption | rewrite H in Eq by assumption; discriminate | assumption].
Qed.

Definition notin (m : machine) g (x : list nat) := negb (within m x g).
Definition dropped_verdicts (m : machine) g (r : result) :=
  match kind_of m g with Block q => (q, r) :: verdicts m | _ => verdicts m end.

Lemma woken_app ws ws' g r a :
  (forall e, In e ws -> same_path (fst (fst e)) g = false) -> woken (ws ++ ws') g r a = woken ws' g r a.
Proof. intro H. unfold woken. rewrite find_app, find_none_intro by assumption. reflexivity. Qed.

(* What a dropped trial gives its frame back; nothing for another group. *)
Definition back_of (m : machine) g : saved :=
  match List.find (fun e => same_path (trial_of e) g) (aside m) with Some (Aside _ s) => s | None => Saved [] [] [] [] [] end.
Definition back_tasks (s : saved) := match s with Saved ts _ _ _ _ => ts end.
Definition back_groups (s : saved) := match s with Saved _ gs _ _ _ => gs end.
Definition back_waiters (s : saved) := match s with Saved _ _ ws _ _ => ws end.
Definition back_items (s : saved) := match s with Saved _ _ _ its _ => its end.
Definition back_asides (s : saved) := match s with Saved _ _ _ _ xs => xs end.

Lemma back_fresh m g : asides_fresh m -> forall e, In e (back_waiters (back_of m g)) -> same_path (fst (fst e)) g = false.
Proof.
  intros A e He. unfold back_of in He. destruct (List.find _ (aside m)) as [[x [ts gs ws its xs]] |] eqn:E; [| contradiction].
  apply find_some in E as [Hin Ex]. apply same_path_true in Ex. simpl in Ex, He. subst x.
  destruct (same_path (fst (fst e)) g) eqn:Es; [| reflexivity]. apply same_path_true in Es. exfalso. apply (A g ts gs ws its xs Hin e He Es).
Qed.

Lemma drop_fields m g w r :
  asides_fresh m ->
  tasks (ended m g w r) = woken (awaiting m) g r None ++ back_tasks (back_of m g) ++
                       filter (fun t => notin m g (group_of t)) (tasks m) /\
  groups (ended m g w r) = back_groups (back_of m g) ++ filter (fun h => notin m g (gid h)) (groups m) /\
  awaiting (ended m g w r) = unwaited (back_waiters (back_of m g) ++
                                    filter (fun e => same_path (fst (fst e)) g || notin m g (group_of (snd e))) (awaiting m)) g /\
  items (ended m g w r) = back_items (back_of m g) ++ filter (fun e => notin m g (fst (fst e))) (items m) /\
  aside (ended m g w r) = back_asides (back_of m g) ++ filter (fun e => notin m g (trial_of e)) (aside m) /\
  verdicts (ended m g w r) = dropped_verdicts m g r.
Proof.
  intro A. pose proof (back_fresh m g A) as Bf. unfold ended. cbv zeta.
  set (m1 := match kind_of m g, w with
             | Try b, Some w0 => with_said (cleared m g) ((b, w0) :: said (cleared m g))
             | Block q, _ => let m' := with_verdicts (cleared m g) ((q, r) :: verdicts (cleared m g)) in
                             match w with Some w0 => with_said m' ((key_of q [], w0) :: said m') | None => m' end
             | _, _ => cleared m g end).
  assert (F : tasks m1 = tasks (cleared m g) /\ groups m1 = groups (cleared m g) /\ awaiting m1 = awaiting (cleared m g) /\
              items m1 = items (cleared m g) /\ aside m1 = aside (cleared m g) /\ verdicts m1 = dropped_verdicts m g r).
  { subst m1. unfold dropped_verdicts. destruct (kind_of m g), w; repeat split; reflexivity. }
  destruct F as (Ft & Fg & Fw & Fi & Fx & Fv). unfold back_of in *.
  destruct (List.find (fun e => same_path (trial_of e) g) (aside m)) as [[x [ts gs ws its xs]] |] eqn:E.
  - destruct (resume_fields (Machine (ts ++ tasks m1) (gs ++ groups m1) (ws ++ awaiting m1) (its ++ items m1) (xs ++ aside m1)
                                    (verdicts m1) (said m1) (steps m1)) g r None) as (Rt & Rg & Rw & Ri & Rx & Rv).
    rewrite Rt, Rg, Rw, Ri, Rx, Rv. simpl. rewrite Ft, Fg, Fw, Fi, Fx, Fv. unfold cleared; simpl.
    rewrite woken_app by exact Bf.
    repeat split; try reflexivity. unfold woken. rewrite find_filter_keep; [reflexivity |].
    intros e Ee. rewrite Ee. reflexivity.
  - destruct (resume_fields m1 g r None) as (Rt & Rg & Rw & Ri & Rx & Rv).
    rewrite Rt, Rg, Rw, Ri, Rx, Rv, Ft, Fg, Fw, Fi, Fx, Fv. unfold cleared; simpl.
    repeat split; try reflexivity. unfold woken. rewrite find_filter_keep; [reflexivity |].
    intros e Ee. rewrite Ee. reflexivity.
Qed.

Lemma nodup_app_apart {A} (l1 l2 : list A) a : NoDup (l1 ++ l2) -> In a l1 -> In a l2 -> False.
Proof.
  induction l1 as [| x l1 IH]; simpl; intros N H1 H2; [exact H1 |].
  inversion N as [| ? ? Hx N1]; subst. destruct H1 as [-> | H1]; [apply Hx; apply in_or_app; right; exact H2 | exact (IH N1 H1 H2)].
Qed.

(* A group found by its name in two lists of groups, the second with no
   name twice: alike outside what the first leaves out. *)
Lemma find_app_names (b l : list group) x :
  NoDup (map gid (b ++ l)) -> In x (map gid l) ->
  List.find (fun h => same_path (gid h) x) (b ++ l) = List.find (fun h => same_path (gid h) x) l.
Proof.
  intros N Hx. rewrite find_app. destruct (List.find _ b) as [h |] eqn:E; [| reflexivity].
  apply find_some in E as [Hh Eh]. apply same_path_true in Eh. exfalso.
  rewrite map_app in N. apply (nodup_app_apart _ _ (gid h) N); [apply in_map, Hh | rewrite Eh; exact Hx].
Qed.

Lemma find_group_filter m m' p x :
  names_once m -> groups m' = filter p (groups m) ->
  find_group m' x = match find_group m x with Some h => if p h then Some h else None | None => None end.
Proof.
  unfold find_group, names_once. intros N E. rewrite E. clear E. induction (groups m) as [| y l IH]; simpl; [reflexivity |].
  inversion N as [| ? ? Hy N1]; subst. destruct (p y) eqn:Py; simpl; destruct (same_path (gid y) x) eqn:Ey; try rewrite Py; try reflexivity.
  - apply IH; assumption.
  - rewrite IH by assumption. apply same_path_true in Ey. subst x.
    rewrite find_none_intro; [reflexivity |]. intros z Hz. destruct (same_path (gid z) (gid y)) eqn:Ez; [| reflexivity].
    apply same_path_true in Ez. exfalso. apply Hy. rewrite <- Ez. apply in_map. assumption.
  - apply IH; assumption.
Qed.

Lemma find_group_drop m g w r x :
  asides_fresh m -> names_once (ended m g w r) -> found m x -> within m x g = false ->
  find_group (ended m g w r) x = find_group m x.
Proof.
  intros A N2 F O. pose proof (proj1 (proj2 (drop_fields m g w r A))) as Eg. unfold find_group. rewrite Eg.
  unfold names_once in N2. rewrite Eg in N2.
  destruct (List.find (fun h => same_path (gid h) x) (groups m)) as [h |] eqn:E; [| unfold found, find_group in F; rewrite E in F; contradiction].
  assert (Hh : In h (groups m) /\ gid h = x) by (apply find_some in E as [Hh Eh]; apply same_path_true in Eh; split; assumption).
  destruct Hh as [Hh Eh].
  rewrite (find_app_names _ _ x N2).
  - rewrite find_filter_keep; [exact E |]. intros y Ey. apply same_path_true in Ey. unfold notin. rewrite Ey, O. reflexivity.
  - apply in_map_iff. exists h. split; [exact Eh |]. apply filter_In. split; [exact Hh | unfold notin; rewrite Eh, O; reflexivity].
Qed.

(* A group outside a dropped one keeps its chain. *)
Lemma chain_drop m g w r x :
  asides_fresh m -> names_once (ended m g w r) -> tree m -> tree (ended m g w r) -> found m x -> within m x g = false ->
  chain (ended m g w r) x = chain m x.
Proof.
  intros A N2 T T2 F Out. apply chain_same; try assumption. intros y Hy.
  assert (Fy : found m y) by (apply (chain_found m x y T F Hy)).
  assert (Oy : within m y g = false).
  { apply not_true_iff_false. intro E. apply not_true_iff_false in Out. apply Out.
    apply (within_trans m x y g T F); [apply within_iff; assumption | assumption]. }
  unfold up_of. rewrite (find_group_drop m g w r y A N2 Fy Oy).
  unfold found in Fy. destruct (find_group m y); [split; [reflexivity | discriminate] | contradiction].
Qed.

(* A group inside [x] that makes [f]: [f] is made inside [x]. *)
Lemma made_inside_of_maker m x z hz f :
  find_group m z = Some hz -> within m z x = true -> makes hz f = true -> made_inside m x f = true.
Proof.
  intros Ez Wz Mz. apply find_group_some in Ez as [Hin Gz]. unfold made_inside, makes in *.
  destruct (fact_of_code f) as [b n | c]; apply existsb_exists; exists hz; split; try exact Hin; rewrite Gz.
  - destruct (kind hz); try discriminate; rewrite Mz, Wz; reflexivity.
  - rewrite Wz, Mz. reflexivity.
Qed.

Lemma grown_drop m g w res x :
  let m2 := ended m g w res in
  reads_join improve m -> reads_join improve m2 -> inner_makers_on_way m -> asides_fresh m -> names_once m2 -> tree m -> tree m2 ->
  found m x -> within m x g = false -> grown m m2 x.
Proof.
  intros m2 J J2 Im A N2 T T2 F Out.
  assert (Oy : forall y, In y (chain m x) -> within m y g = false).
  { intros y Hy. apply not_true_iff_false. intro E. apply not_true_iff_false in Out. apply Out.
    apply (within_trans m x y g T F); [apply within_iff; assumption | assumption]. }
  assert (Fy : forall y, In y (chain m x) -> find_group m2 y = find_group m y).
  { intros y Hy. subst m2. apply find_group_drop; try assumption; [apply (chain_found m x y T F Hy) | apply Oy, Hy]. }
  split; [exact T | split; [exact F | split; [exact J | split; [exact J2 |]]]].
  split; [intros y Hy; split; [subst m2; apply chain_drop; try assumption; [apply (chain_found m x y T F Hy) | apply Oy, Hy]
                               | unfold kind_of; rewrite (Fy y Hy); reflexivity] |].
  split; [intros y c v Hy E; exists v; unfold layer_of; rewrite (Fy y Hy); split; [exact E | apply up_refl] |].
  split; [intros y c Hy E; unfold made_of; rewrite (Fy y Hy); exact E |].
  split; [intros y c Hy E; left; unfold made_of in *; rewrite (Fy y Hy) in E; exact E |].
  split.
  { intros y f v r Hy E Er Mi. unfold layer_of in E. destruct (find_group m y) as [hy |] eqn:Ey; [| discriminate].
    pose proof Ey as Ey'. apply find_group_some in Ey' as [Iny Gy].
    pose proof (Im hy f v r Iny E ltac:(rewrite Gy; exact Er) Mi) as Mk. rewrite Gy in Mk.
    apply existsb_exists in Mk as [z [Hz Mz]]. apply andb_true_iff in Mz as [Wz Mz].
    assert (Hzx : In z (chain m x)).
    { destruct (chain_suffix m x y T F Hy) as [p Ep]. rewrite Ep. apply in_or_app. right. exact Hz. }
    destruct (find_group m z) as [hz |] eqn:Ez; [| discriminate].
    apply (made_inside_of_maker m2 r z hz f); [rewrite (Fy z Hzx); exact Ez | | exact Mz].
    unfold within. subst m2. rewrite chain_drop; [exact Wz | assumption | assumption | assumption | assumption |
                                                  apply (chain_found m x z T F Hzx) | apply Oy, Hzx]. }
  intros b E. unfold gone in *. subst m2. rewrite (proj2 (proj2 (proj2 (proj2 (proj2 (drop_fields m g w res A)))))).
  unfold dropped_verdicts. destruct (kind_of m g); try exact E. simpl. rewrite E. apply orb_true_r.
Qed.

(* ------------------------------------------------------------ a leave *)

Lemma group_eta h : Group (gid h) (up h) (kind h) (layer h) (made h) (main h) (ends h) (frozen h) = h.
Proof. destruct h; reflexivity. Qed.

Lemma task_eta t : Task (prog_of t) (stack t) (scope_of t) (forces_of t) (open_of t) (group_of t) (place_of t) (stage_of t) = t.
Proof. destruct t; reflexivity. Qed.

Lemma find_not_key (l : list (nat * nat)) f : ~ In f (map fst l) -> find l f = None.
Proof.
  induction l as [| [k v] l IH]; intro H; simpl; [reflexivity |]. destruct (Nat.eqb f k) eqn:E.
  - apply Nat.eqb_eq in E. subst. exfalso. apply H. left. reflexivity.
  - apply IH. intro Hin. apply H. right. assumption.
Qed.

Lemma chain_root_any m : up_of m [] = [] -> chain m [] = [[]].
Proof. intro U. unfold chain. destruct (length (groups m)); simpl; [reflexivity |]. rewrite U. reflexivity. Qed.

Definition root_joined (m : machine) (l : list (nat * nat)) f :=
  match find l f with
  | Some v => match find (layer_of m []) f with Some o => improve f o v | None => Some v end
  | None => find (layer_of m []) f
  end.

(* A layer joined into Root, fact by fact, where each fact joins. *)
Lemma joins_root m xs :
  up_of m [] = [] -> found m [] -> NoDup (map fst xs) ->
  (forall f v o, In (f, v) xs -> find (layer_of m []) f = Some o -> improve f o v <> None) ->
  exists m1 L, joins improve m [] xs = inl m1 /\ (forall f, find L f = root_joined m xs f) /\
    (forall x, find_group m1 x = match find_group m x with
                                 | Some h => Some (if same_path x [] then Group (gid h) (up h) (kind h) L (made h) (main h) (ends h) (frozen h) else h)
                                 | None => None end) /\
    tasks m1 = tasks m /\ awaiting m1 = awaiting m /\ items m1 = items m /\ aside m1 = aside m /\ verdicts m1 = verdicts m.
Proof.
  intros U F. induction xs as [| [f v] xs IH]; intros N Fit.
  - exists m, (layer_of m []). split; [reflexivity |]. split; [intro f; reflexivity |].
    split; [| repeat split; reflexivity]. intro x. destruct (find_group m x) as [h |] eqn:E; [| reflexivity].
    destruct (same_path x []) eqn:Ex; [| reflexivity]. apply same_path_true in Ex. subst x.
    unfold layer_of. rewrite E. rewrite group_eta. reflexivity.
  - simpl in N. inversion N as [| ? ? Hf N1]; subst.
    destruct IH as (m1 & L & J & EL & EF & Et & Ew & Ei & Ex & Ev); [assumption | intros; eapply Fit; [right |]; eassumption |].
    simpl. rewrite J. simpl.
    assert (Eh : find_group m1 [] = Some (Group [] (up_of m []) (kind_of m []) L (made_of m []) (match find_group m [] with Some h => main h | None => None end) (ends_of m [])
                                        (match find_group m [] with Some h => frozen h | None => [] end))).
    { rewrite EF. unfold found in F. destruct (find_group m []) as [h |] eqn:E; [| contradiction]. simpl.
      unfold up_of, kind_of, made_of, ends_of. rewrite E. apply find_group_some in E as [_ Hg]. rewrite Hg. reflexivity. }
    assert (U1 : up_of m1 [] = []) by (unfold up_of; rewrite Eh; exact U).
    assert (Lf : find (layer_of m1 []) f = find (layer_of m []) f).
    { unfold layer_of at 1. rewrite Eh. simpl. rewrite EL. unfold root_joined. rewrite find_not_key by assumption. reflexivity. }
    rewrite told_in_decision. unfold Respect.told_decision. rewrite (chain_root_any m1 U1).
    assert (Er : upto_round m1 [[]] = [[]]) by (simpl; destruct (kind_of m1 []); reflexivity). rewrite Er.
    assert (Hh : held_in improve m1 [[]] f = find (layer_of m1 []) f) by (unfold held_in; simpl; destruct (find (layer_of m1 []) f); reflexivity).
    rewrite Hh, Lf.
    destruct (find (layer_of m []) f) as [o |] eqn:Eo.
    + destruct (improve f o v) as [x |] eqn:Ex'; [| exfalso; apply (Fit f v o (or_introl eq_refl) Eo Ex')]. simpl.
      destruct (Nat.eqb x o) eqn:Exo.
      * apply Nat.eqb_eq in Exo. subst x. exists m1, L. split; [reflexivity |]. split; [| split; [assumption | repeat split; assumption]].
        intro f'. rewrite EL. unfold root_joined. simpl. destruct (Nat.eqb f' f) eqn:E'; [| reflexivity].
        apply Nat.eqb_eq in E'. subst f'. rewrite find_not_key by assumption. rewrite Eo. symmetry. assumption.
      * exists (tell_in m1 [] f x), ((f, x) :: L). split; [reflexivity |]. split.
        { intro f'. unfold root_joined. simpl. destruct (Nat.eqb f' f) eqn:E'.
          - apply Nat.eqb_eq in E'. subst f'. rewrite Eo. symmetry. assumption.
          - rewrite EL. reflexivity. }
        split; [| rewrite tasks_tell_in, awaiting_tell_in, items_tell_in, aside_tell_in, verdicts_tell_in; repeat split; assumption].
        intro y. rewrite find_group_tell_in, EF. destruct (find_group m y) as [h |]; [| reflexivity].
        destruct (same_path y []); reflexivity.
    + simpl. exists (tell_in m1 [] f v), ((f, v) :: L). split; [reflexivity |]. split.
      { intro f'. unfold root_joined. simpl. destruct (Nat.eqb f' f) eqn:E'.
        - apply Nat.eqb_eq in E'. subst f'. rewrite Eo. reflexivity.
        - rewrite EL. reflexivity. }
      split; [| rewrite tasks_tell_in, awaiting_tell_in, items_tell_in, aside_tell_in, verdicts_tell_in; repeat split; assumption].
      intro y. rewrite find_group_tell_in, EF. destruct (find_group m y) as [h |]; [| reflexivity].
      destruct (same_path y []); reflexivity.
Qed.

Lemma find_keys_iff (l : list (nat * nat)) f v : NoDup (map fst l) -> (find l f = Some v <-> In (f, v) l).
Proof.
  induction l as [| [k w] l IH]; intro N; simpl; [split; [discriminate | contradiction] |].
  inversion N as [| ? ? Hk N1]; subst. destruct (Nat.eqb f k) eqn:E.
  - apply Nat.eqb_eq in E. subst. split; [intro H; injection H as ->; left; reflexivity |].
    intros [H | H]; [injection H as ->; reflexivity | exfalso; apply Hk; apply (in_map fst) in H; assumption].
  - rewrite IH by assumption. split; [intro H; right; assumption | intros [H | H]; [| assumption]].
    injection H as -> ->. rewrite Nat.eqb_refl in E. discriminate.
Qed.

Lemma find_rev_view l f : find (rev (view_layer l)) f = find l f.
Proof.
  destruct (view_layer_spec improve final whole cells_of shape_of rule declare l) as [N M].
  assert (N' : NoDup (map fst (rev (view_layer l)))) by (rewrite map_rev; apply NoDup_rev; assumption).
  destruct (find l f) as [v |] eqn:E.
  - apply (find_keys_iff _ f v N'). apply in_rev. rewrite rev_involutive. apply M. assumption.
  - destruct (find (rev (view_layer l)) f) as [v |] eqn:E'; [| reflexivity].
    apply (find_keys_iff _ f v N') in E'. apply in_rev in E'. apply M in E'. congruence.
Qed.

Definition leave_at (m : machine) g := match kind_of m g with Frame | Try _ => Some (ends_of m g) | _ => None end.
Definition root_after (m : machine) g (L : list (nat * nat)) (h : group) :=
  Group (gid h) (up h) (kind h) L (made_of m g ++ made h) (main h) (ends h) (frozen h).

Lemma chain_under_root m g : tree m -> found m g -> g <> [] -> up_of m g = [] -> chain m g = [g; []].
Proof. intros T F N U. rewrite (chain_cons m g T F N), U, chain_root by assumption. reflexivity. Qed.

(* A group right under Root is a block's, so a tell in it is judged
   against it and Root. *)
Lemma upto_round_under_root m g :
  sees m -> tree m -> found m g -> g <> [] -> up_of m g = [] -> upto_round m (chain m g) = [g; []].
Proof.
  intros P T F N U. rewrite (chain_under_root m g T F N U). unfold found in F.
  destruct (find_group m g) as [h |] eqn:E; [| contradiction]. pose proof E as E'. apply find_group_some in E' as [Hin Gh].
  assert (Uh : up h = []) by (unfold up_of in U; rewrite E in U; exact U).
  destruct (sees_under m P h Hin ltac:(rewrite Gh; exact N) Uh) as [q Kq].
  simpl. unfold kind_of at 1. rewrite E, Kq. rewrite (sees_root m P). reflexivity.
Qed.

Lemma strictly_iff m x g : strictly m x g = true <-> within m x g = true /\ x <> g.
Proof.
  unfold strictly. rewrite andb_true_iff, negb_true_iff. split; intros [A B]; split; try assumption.
  - intro E. subst. rewrite same_path_refl in B. discriminate.
  - apply not_true_iff_false. intro E. apply same_path_true in E. contradiction.
Qed.

Lemma up_of_member m h : names_once m -> In h (groups m) -> up_of m (gid h) = up h.
Proof.
  intros N Hin. unfold up_of. destruct (find_group m (gid h)) as [h' |] eqn:E.
  - apply find_group_some in E as [Hin' Hg]. rewrite (names_in_eq m h' h N Hin' Hin Hg). reflexivity.
  - exfalso. assert (F : found m (gid h)) by (apply found_iff; exists h; split; [assumption | reflexivity]). contradiction.
Qed.

(* A group directly under [g] is strictly inside it. *)
Lemma strictly_child m h g : tree m -> names_once m -> In h (groups m) -> up h = g -> gid h <> [] -> strictly m (gid h) g = true.
Proof.
  intros T N Hin Hu Nr. pose proof T as (_ & _ & Up & _). destruct (Up h Hin Nr) as [_ Ne].
  assert (F : found m (gid h)) by (apply found_iff; exists h; split; [assumption | reflexivity]).
  apply strictly_iff. split; [| intro E; apply Ne; congruence].
  rewrite (within_step m (gid h) g T F Nr). apply orb_true_iff. right.
  rewrite (up_of_member m h N Hin), Hu. apply within_refl.
Qed.

Lemma map_moved_same (l : list task) g n :
  (forall w, In w l -> same_path (group_of w) g = false) ->
  map (fun t => moved t (if same_path (group_of t) g then n else group_of t)) l = l.
Proof.
  intro H. induction l as [| w l IH]; simpl; [reflexivity |]. rewrite (H w (or_introl eq_refl)). unfold moved. rewrite task_eta.
  f_equal. apply IH. intros; apply H; right; assumption.
Qed.

Lemma map_waiters_same (l : list waiter) g n :
  (forall e, In e l -> same_path (group_of (snd e)) g = false) ->
  map (fun e => let '(a, k, t) := e in (a, k, moved t (if same_path (group_of t) g then n else group_of t))) l = l.
Proof.
  intro H. induction l as [| [[a k] w] l IH]; simpl; [reflexivity |].
  pose proof (H _ (or_introl eq_refl)) as Hw. simpl in Hw. rewrite Hw. unfold moved. rewrite task_eta.
  f_equal. apply IH. intros; apply H; right; assumption.
Qed.

Lemma map_ups_same (l : list group) g n :
  (forall h, In h l -> same_path (up h) g = false) ->
  map (fun h => Group (gid h) (if same_path (up h) g then n else up h) (kind h) (layer h) (made h) (main h) (ends h) (frozen h)) l = l.
Proof.
  intro H. induction l as [| h l IH]; simpl; [reflexivity |]. rewrite (H h (or_introl eq_refl)), group_eta.
  f_equal. apply IH. intros; apply H; right; assumption.
Qed.

(* A block's group kept into Root, where nothing else of the block runs:
   what the machine holds after. *)
Lemma leave_obs m i t b r :
  sees m -> names_once m -> tree m -> consistent m -> waiter_in_parent m -> waiters_live m ->
  nth_error (tasks m) i = Some t -> group_of t <> [] -> found m (group_of t) -> up_of m (group_of t) = [] ->
  block_alone m i (group_of t) = true ->
  exists L hr, find_group m [] = Some hr /\ (forall f, find L f = root_joined m (layer_of m (group_of t)) f) /\
  tasks (do_edit m i (Leave (group_of t) b r)) = woken (awaiting m) (group_of t) (Ok 0) (leave_at m (group_of t)) ++ without i (tasks m) /\
  (forall x, find_group (do_edit m i (Leave (group_of t) b r)) x =
             if same_path x (group_of t) then None else if same_path x [] then Some (root_after m (group_of t) L hr) else find_group m x) /\
  awaiting (do_edit m i (Leave (group_of t) b r)) = unwaited (awaiting m) (group_of t) /\
  items (do_edit m i (Leave (group_of t) b r)) = items m /\
  aside (do_edit m i (Leave (group_of t) b r)) = filter (fun e => negb (same_path (trial_of e) (group_of t))) (aside m) /\
  verdicts (do_edit m i (Leave (group_of t) b r)) = (b, r) :: verdicts m.
Proof.
  intros P N T C Wp Wl Hi Ng Fg Ug Ba. set (g := group_of t) in *.
  apply block_alone_iff in Ba as [Bt [Bg Bi]].
  pose proof (sees_items m P) as Ph. pose proof T as (Fr & Ur & Up & _).
  destruct (find_group m []) as [hr |] eqn:Er; [| contradiction].
  assert (Hgr : gid hr = []) by (apply find_group_some in Er as [_ G]; exact G).
  assert (Inr : In hr (groups m)) by (apply find_group_some in Er as [I _]; exact I).
  set (m0 := with_verdicts (replace m i []) ((b, r) :: verdicts (replace m i []))).
  assert (U0 : up_of m0 [] = []) by exact Ur.
  assert (Fr0 : found m0 []) by (unfold found; change (find_group m0 []) with (find_group m []); rewrite Er; discriminate).
  assert (Nd : NoDup (map fst (rev (view_layer (layer_of m0 g))))).
  { rewrite map_rev. apply NoDup_rev. apply (view_layer_spec improve final whole cells_of shape_of rule declare). }
  assert (Fit : forall f v o, In (f, v) (rev (view_layer (layer_of m0 g))) -> find (layer_of m0 []) f = Some o -> improve f o v <> None).
  { intros f v o Hin Eo. apply in_rev in Hin. apply (view_layer_spec improve final whole cells_of shape_of rule declare) in Hin.
    change (layer_of m0 g) with (layer_of m g) in Hin. change (layer_of m0 []) with (layer_of m []) in Eo.
    pose proof (C g f) as Cg. rewrite upto_round_under_root in Cg by assumption.
    unfold on_groups in Cg. simpl in Cg. rewrite Hin, Eo in Cg. simpl in Cg. destruct (improve f o v); [discriminate | contradiction]. }
  destruct (joins_root m0 _ U0 Fr0 Nd Fit) as (m1 & L & J & EL & EF & Et & Ew & Ei & Ex & Ev).
  exists L, hr. split; [reflexivity |]. split; [intro f; rewrite EL; unfold root_joined; rewrite find_rev_view; reflexivity |].
  assert (N1 : names_once m1).
  { pose proof (joins_parts improve m0 [] _ m1 J) as (_ & _ & _ & _ & _ & Nm). apply Nm. exact N. }
  set (h1 := Group (gid hr) (up hr) (kind hr) L (made hr) (main hr) (ends hr) (frozen hr)).
  assert (E1 : find_group m1 [] = Some h1) by (rewrite EF; change (find_group m0 []) with (find_group m []); rewrite Er; reflexivity).
  pose proof E1 as E1'. apply find_group_some in E1' as [In1 G1].
  set (m2 := set_group m1 (root_after m g L hr)).
  assert (F2 : forall x, find_group m2 x = if same_path [] x then Some (root_after m g L hr) else find_group m1 x).
  { intro x. unfold m2. rewrite (find_group_set m1 h1 (root_after m g L hr) x); [| reflexivity | assumption]. subst h1. simpl. rewrite Hgr. reflexivity. }
  assert (N2 : names_once m2) by (apply names_set_group; assumption).
  assert (Ug2 : forall h, In h (groups m2) -> same_path (up h) g = false).
  { intros h Hin. assert (Fh : find_group m2 (gid h) = Some h).
    { destruct (find_group m2 (gid h)) as [h' |] eqn:E.
      - apply find_group_some in E as [Hin' Hg]. f_equal. apply (names_in_eq m2 h' h N2 Hin' Hin Hg).
      - exfalso. assert (found m2 (gid h)) by (apply found_iff; exists h; split; [assumption | reflexivity]). contradiction. }
    rewrite F2 in Fh. destruct (same_path [] (gid h)) eqn:Eg.
    - injection Fh as <-. simpl. assert (Eu : up hr = []) by (rewrite <- Ur; unfold up_of; rewrite Er; reflexivity).
      rewrite Eu. destruct g; [contradiction | reflexivity].
    - rewrite EF in Fh. change (find_group m0 (gid h)) with (find_group m (gid h)) in Fh.
      assert (Eg' : same_path (gid h) [] = false) by (destruct (gid h); [discriminate | reflexivity]).
      destruct (find_group m (gid h)) as [h0 |] eqn:E0; [| discriminate]. rewrite Eg' in Fh. injection Fh as ->.
      apply find_group_some in E0 as [Hin0 _]. destruct (same_path (up h) g) eqn:Eu; [| reflexivity].
      apply same_path_true in Eu. exfalso.
      assert (Nr : gid h <> []) by (intro E; rewrite E in Eg; discriminate).
      pose proof (Bg h Hin0) as B. rewrite (strictly_child m h g T N Hin0 Eu Nr) in B. discriminate. }
  assert (Tg : forall w, In w (without i (tasks m)) -> same_path (group_of w) g = false).
  { intros w Hw. destruct (same_path (group_of w) g) eqn:E; [| reflexivity]. apply same_path_true in E.
    rewrite <- (Bt w Hw), E. symmetry. apply within_refl. }
  assert (Wg : forall e, In e (awaiting m) -> same_path (group_of (snd e)) g = false).
  { intros [[a k] w] He. simpl. destruct (same_path (group_of w) g) eqn:E; [| reflexivity]. apply same_path_true in E. exfalso.
    pose proof (Wl _ He) as Fa. simpl in Fa. destruct (find_group m a) as [ha |] eqn:Ea; [| contradiction].
    pose proof (Wp a k w ha He Ea) as Hu. pose proof Ea as Ea'. apply find_group_some in Ea' as [Ina Ga].
    destruct (list_eq_dec Nat.eq_dec (gid ha) []) as [Z | Z].
    - pose proof (up_of_member m ha N Ina) as Uh. rewrite Z, Ur in Uh. apply Ng. rewrite <- E, Hu, <- Uh. reflexivity.
    - pose proof (strictly_child m ha g T N Ina (eq_trans (eq_sym Hu) E) Z) as S. rewrite (Bg ha Ina) in S. discriminate. }
  unfold do_edit. cbv zeta. fold m0. unfold Machine.keep. cbv zeta.
  change (up_of m0 g) with (up_of m g). rewrite Ug, join_into_joins, J, E1.
  change (set_group m1 _) with m2. set (m3 := rehomed m2 g []).
  match goal with |- context [resume ?M g (Ok 0) ?A] => set (m4 := M); set (at_ := A) end.
  destruct (resume_fields m4 g (Ok 0) at_) as (Rt & Rg & Rw & Ri & Rx & Rv). rewrite Rt, Rw, Ri, Rx, Rv.
  assert (T2 : tasks m2 = tasks m1) by reflexivity. assert (W2 : awaiting m2 = awaiting m1) by reflexivity.
  assert (I2 : items m2 = items m1) by reflexivity. assert (X2 : aside m2 = aside m1) by reflexivity.
  assert (V2 : verdicts m2 = verdicts m1) by reflexivity.
  assert (Tm4 : tasks m4 = without i (tasks m)).
  { subst m4 m3. unfold rehomed. simpl. try rewrite T2; rewrite Et. apply map_moved_same. exact Tg. }
  assert (Wm4 : awaiting m4 = awaiting m).
  { subst m4 m3. unfold rehomed. simpl. try rewrite W2; rewrite Ew. apply map_waiters_same. exact Wg. }
  assert (Gm3 : groups m3 = groups m2) by (subst m3; unfold rehomed; simpl; apply map_ups_same; exact Ug2).
  assert (Atm : at_ = leave_at m g) by reflexivity.
  rewrite Tm4, Wm4. split; [rewrite Atm; reflexivity |]. split.
  - intro x. unfold find_group at 1. rewrite Rg.
    change (groups m4) with (filter (fun h => negb (same_path (gid h) g)) (groups m3)). rewrite Gm3.
    change (List.find (fun h => same_path (gid h) x) (filter (fun h => negb (same_path (gid h) g)) (groups m2)))
      with (find_group (Machine [] (filter (fun h => negb (same_path (gid h) g)) (groups m2)) [] [] [] [] [] 0) x).
    rewrite (find_group_filter m2 (Machine [] (filter (fun h => negb (same_path (gid h) g)) (groups m2)) [] [] [] [] [] 0)
               (fun h => negb (same_path (gid h) g)) x N2 eq_refl).
    rewrite F2. destruct (same_path [] x) eqn:E0.
    + apply same_path_true in E0. subst x. simpl. rewrite Hgr. destruct g; [contradiction |]. reflexivity.
    + rewrite EF. change (find_group m0 x) with (find_group m x).
      assert (E0' : same_path x [] = false) by (destruct x; [discriminate | reflexivity]). rewrite E0'.
      destruct (same_path x g) eqn:Exg.
      * apply same_path_true in Exg. subst x. unfold found in Fg. destruct (find_group m g) as [hg |] eqn:Eg; [| contradiction].
        apply find_group_some in Eg as [_ ->]. rewrite same_path_refl. reflexivity.
      * destruct (find_group m x) as [h |] eqn:Ex0; [| reflexivity]. apply find_group_some in Ex0 as [_ ->]. rewrite Exg. reflexivity.
  - split; [reflexivity |]. split.
    { subst m4 m3; unfold rehomed; simpl; try rewrite I2; rewrite Ei; change (items m0) with (items m).
      rewrite <- (map_id (items m)) at 2. apply map_ext_in. intros [[a s0] w] He. simpl.
      assert (Ea : same_path a g = false).
      { destruct (same_path a g) eqn:E; [| reflexivity]. apply same_path_true in E. subst a. pose proof (Bi _ He) as B.
        simpl in B. rewrite within_refl in B. discriminate. }
      pose proof (Ph _ He) as Ew'. simpl in Ew'. rewrite Ea, <- Ew', Ea. unfold moved. rewrite Ew', task_eta. reflexivity. }
    split; [subst m4 m3; unfold rehomed; simpl; try rewrite X2; rewrite Ex; change (aside m0) with (aside m); reflexivity |].
    subst m4 m3. unfold rehomed. simpl. try rewrite V2; rewrite Ev. reflexivity.
Qed.

(* ------------------------------------------------------------ what a decision is made of *)

Ltac split_matches H :=
  repeat match type of H with
         | context [match ?x with _ => _ end] => let E := fresh "E" in destruct x eqn:E; try discriminate H
         end.

(* The tasks a step replaces its task by run in its group. *)
Definition in_group_of (u : task) (ts : list task) := forall w, In w ts -> group_of w = group_of u.

Lemma decide_rep m j u ts : decide m j u = Some (eRep ts) -> in_group_of u ts.
Proof.
  unfold decide, tell_effect, ruled_effect. intro H. cbv zeta in H. split_matches H; injection H as <-; intros w Hw; simpl in Hw;
    repeat (destruct Hw as [<- | Hw]; [reflexivity |]); try contradiction.
Qed.

Lemma decide_item m j u it ts : decide m j u = Some (eItem it ts) -> in_group_of u ts /\ fst (fst it) = group_of u.
Proof.
  unfold decide, tell_effect, ruled_effect. intro H. cbv zeta in H. split_matches H; injection H as <- <-.
  split; [intros w [<- | []]; reflexivity | reflexivity].
Qed.

Lemma decide_round m j u start rg w :
  decide m j u = Some (eRound start rg w) ->
  up rg = group_of u /\ group_of start = gid rg /\ fst (fst w) = gid rg /\ group_of (snd w) = group_of u /\
  layer rg = [] /\ made rg = [] /\ main rg = None /\ gid rg = 0 :: place_of u /\
  exists q key x s0, kind rg = Round q key x s0.
Proof.
  unfold decide, tell_effect, ruled_effect. intro H. cbv zeta in H. split_matches H; injection H as <- <- <-.
  repeat split; try reflexivity. eexists _, _, _, _. reflexivity.
Qed.

Lemma decide_hole m j u n ts : decide m j u = Some (eHole n ts) -> is_hole n = true /\ in_group_of u ts.
Proof.
  unfold decide, tell_effect, ruled_effect. intro H. cbv zeta in H. split_matches H; inversion H; subst. split; [apply hole_is_hole |].
  intros w [<- | []]. reflexivity.
Qed.

Lemma decide_tell m j u c v ts :
  decide m j u = Some (eTell c v ts) -> made_here m (group_of u) c = true /\ in_group_of u ts.
Proof.
  unfold decide, tell_effect, ruled_effect. intro H. cbv zeta in H. cbv zeta in H. split_matches H; inversion H; subst.
  split; [match goal with E : made_here _ _ _ = true |- _ => exact E end |].
  intros w [<- | []]. reflexivity.
Qed.

Lemma decide_main m j u g r p : decide m j u = Some (eMain g r p) -> exists rest, stack u = MainOf g :: rest.
Proof. unfold decide, tell_effect, ruled_effect. intro H. cbv zeta in H. split_matches H; inversion H; subst. eexists. reflexivity. Qed.

(* A body answers its group from the group itself. *)
Lemma decide_main_group m j u g r p : decide m j u = Some (eMain g r p) -> group_of u = g.
Proof.
  unfold decide, tell_effect, ruled_effect. intro H. cbv zeta in H. split_matches H; inversion H; subst.
  match goal with E : same_path _ _ = true |- _ => apply same_path_true in E; exact E end.
Qed.

Lemma decide_leave m j u b r :
  decide m j u = Some (eLeave b r) ->
  exists rest, stack u = BlockOf b :: rest /\ (rest = [] -> block_alone m j (group_of u) = true /\ up_of m (group_of u) = []).
Proof.
  unfold decide, tell_effect, ruled_effect. intro H. cbv zeta in H. split_matches H; inversion H; subst; eexists; (split; [reflexivity |]); intro Er; try discriminate Er.
  match goal with E : block_alone _ _ _ && same_path _ _ = true |- _ => apply andb_prop in E as [E1 E2]; apply same_path_true in E2 end.
  split; assumption.
Qed.

(* ------------------------------------------------------------ two simple edits *)

Lemma edit_groups_map gn k gs : edit_groups gn k gs = map (at_name gn k) gs.
Proof. reflexivity. Qed.

Lemma forall2_map_in {A B} (R : B -> B -> Prop) (f g : A -> B) l : (forall x, In x l -> R (f x) (g x)) -> Forall2 R (map f l) (map g l).
Proof. induction l as [| x l IH]; intro H; simpl; constructor; [apply H; left; reflexivity | apply IH; intros; apply H; right; assumption]. Qed.

(* Two simple edits, in either order. The second edit of each order may
   change its group otherwise than it would have first ([k1'], [k2']):
   what each group comes to must then be alike. *)
Lemma simple_simple_alike m i j t u i1 j1 ts1 gn1 k1 k1' ng1 nw1 ni1 ts2 gn2 k2 k2' ng2 nw2 ni2 :
  i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  nth_error (ts1 ++ without i (tasks m)) j1 = Some u -> nth_error (ts2 ++ without j (tasks m)) i1 = Some t ->
  (forall h, In h ng1 -> at_name gn2 k2' h = h) -> (forall h, In h ng2 -> at_name gn1 k1' h = h) ->
  (forall x, In x (groups m) -> group_alike (at_name gn2 k2' (at_name gn1 k1 x)) (at_name gn1 k1' (at_name gn2 k2 x))) ->
  alike (do_edit (do_edit m i (Simple ts1 gn1 k1 ng1 nw1 ni1)) j1 (Simple ts2 gn2 k2' ng2 nw2 ni2))
        (do_edit (do_edit m j (Simple ts2 gn2 k2 ng2 nw2 ni2)) i1 (Simple ts1 gn1 k1' ng1 nw1 ni1)).
Proof.
  intros Ne Hi Hj Hj1 Hi1 A1 A2 G. simpl. split; [| split; [| split; [| split; [| split]]]]; simpl.
  - apply perm_up_to. apply (replace_twice (tasks m) i j t u ts1 ts2 i1 j1); assumption.
  - rewrite !edit_groups_map, !map_app, !map_map.
    rewrite (map_ext_in (at_name gn2 k2') (fun h => h) ng1) by assumption.
    rewrite (map_ext_in (at_name gn1 k1') (fun h => h) ng2) by assumption. rewrite !map_id.
    exists (ng1 ++ ng2 ++ map (fun x => at_name gn2 k2' (at_name gn1 k1 x)) (groups m)). split.
    + rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
    + apply Forall2_app; [apply forall2_refl_in; intros; apply group_alike_refl |].
      apply Forall2_app; [apply forall2_refl_in; intros; apply group_alike_refl |].
      apply forall2_map_in. assumption.
  - apply perm_up_to. rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
  - apply perm_up_to. rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
  - apply up_to_refl. apply aside_alike_refl.
  - apply up_to_refl. reflexivity.
Qed.

Inductive compatible : gchange -> gchange -> Prop :=
  | comp_none_l k : compatible gNone k
  | comp_none_r k : compatible k gNone
  | comp_made n k : compatible (gMade n) k
  | comp_made_r n k : compatible k (gMade n)
  | comp_told_main c x r p : compatible (gTold c x) (gMain r p)
  | comp_main_told c x r p : compatible (gMain r p) (gTold c x)
  | comp_told c x c' x' : c <> c' -> compatible (gTold c x) (gTold c' x').

(* Two changes of one group, of different fields or different facts. *)
Lemma gapply_commute k1 k2 h : compatible k1 k2 -> group_alike (gapply k2 (gapply k1 h)) (gapply k1 (gapply k2 h)).
Proof.
  intro C. destruct C as [k | k | n k | n k | c x r p | c x r p | c x c' x' Hc];
    try destruct k; unfold group_alike, layer_alike; simpl; repeat split; try reflexivity; try tauto;
    try (intro f; simpl; reflexivity).
  intro f; simpl. destruct (Nat.eqb f c') eqn:E1, (Nat.eqb f c) eqn:E2; try reflexivity.
  apply Nat.eqb_eq in E1, E2. subst. contradiction.
Qed.

Lemma at_name_commute gn1 k1 gn2 k2 x :
  (gn1 = gn2 -> compatible k1 k2) -> group_alike (at_name gn2 k2 (at_name gn1 k1 x)) (at_name gn1 k1 (at_name gn2 k2 x)).
Proof.
  intro C. unfold at_name. destruct (same_path (gid x) gn1) eqn:E1, (same_path (gid x) gn2) eqn:E2;
    rewrite ?gapply_gid, ?E1, ?E2; try apply group_alike_refl.
  apply gapply_commute. apply C. apply same_path_true in E1, E2. congruence.
Qed.

(* ------------------------------------------------------------ what a simple step is *)

Lemma find_group_none_names m n : find_group m n = None <-> ~ In n (map gid (groups m)).
Proof.
  pose proof (found_iff m n) as F. unfold found in F. split.
  - intros E Hin. apply in_map_iff in Hin as [h [Hg Hin]]. apply F; [exists h; split; assumption | assumption].
  - intro H. destruct (find_group m n) eqn:E; [| reflexivity]. exfalso. apply H.
    destruct (proj1 F) as [h [Hin Hg]]; [discriminate |]. rewrite <- Hg. apply in_map. assumption.
Qed.

Definition simple_from (m : machine) (t : task) (ts : list task) gn k (ng : list group) (nw : list waiter) (ni : list item) :=
  (forall w, In w ts -> group_of w = group_of t \/ exists h, ng = [h] /\ group_of w = gid h) /\
  (ng = [] \/ exists h, ng = [h] /\ up h = group_of t /\ find_group m (gid h) = None) /\
  (forall e, In e nw -> group_of (snd e) = group_of t /\ exists h, ng = [h] /\ fst (fst e) = gid h) /\
  (k = gNone \/ gn = group_of t) /\ change_ok m gn k /\
  (forall c x, k = gTold c x -> made_here m (group_of t) c = true) /\
  (forall r p, k = gMain r p -> exists rest, stack t = MainOf (group_of t) :: rest) /\
  (forall e, In e ni -> fst (fst e) = group_of t /\ group_of (snd e) = group_of t).

Lemma change_ok_none m gn : change_ok m gn gNone.
Proof. intros h _. split; [intros c v E; exists v; split; [assumption | apply up_refl] | intros c H; left; assumption]. Qed.

Lemma resolve_simple m i t e ts gn k ng nw ni :
  sees m -> extra m -> nth_error (tasks m) i = Some t ->
  decide m i t = Some e -> resolve m t e = Simple ts gn k ng nw ni ->
  names_once (do_edit m i (Simple ts gn k ng nw ni)) -> simple_from m t ts gn k ng nw ni.
Proof.
  intros P X Hi D Rs Nm. pose proof X as (_ & _ & X3 & _).
  assert (Ht : In t (tasks m)) by (eapply nth_error_In; eassumption).
  destruct e as [ts0 | n ts0 | c v ts0 | g r p | body k0 kd | why | b r | it ts0 | start rg w0]; simpl in Rs.
  - inversion Rs; subst. pose proof (decide_rep m i t _ D) as G.
    split; [intros w Hw; left; apply G; assumption |]. split; [left; reflexivity |].
    split; [intros e [] |]. split; [left; reflexivity |]. split; [apply change_ok_none |].
    split; [intros; discriminate | split; [intros; discriminate | intros e []]].
  - inversion Rs; subst. destruct (decide_hole m i t n _ D) as [Hh G].
    split; [intros w Hw; left; apply G; assumption |]. split; [left; reflexivity |].
    split; [intros e [] |]. split; [right; reflexivity |]. split.
    + intros h _. split; [intros c v E; exists v; split; [exact E | apply up_refl] |].
      intros c [<- | Hc]; [right; assumption | left; assumption].
    + split; [intros; discriminate | split; [intros; discriminate | intros e []]].
  - destruct (decide_tell m i t c v ts0 D) as [Mh G].
    destruct (told_decision m (group_of t) c v) as [[x |] |] eqn:Ed; [| | discriminate].
    + inversion Rs; subst.
      split; [intros w Hw; left; apply G; assumption |]. split; [left; reflexivity |].
      split; [intros e [] |]. split; [right; reflexivity |]. split.
      * intros h Eh. split; [| intros c' Hc; left; exact Hc].
        intros c' v' E. simpl. destruct (Nat.eqb c' c) eqn:Ec.
        -- apply Nat.eqb_eq in Ec. subst c'. exists x. split; [reflexivity |].
           unfold Respect.told_decision in Ed. unfold layer_of in Ed. rewrite Eh in Ed.
           destruct (negb _); [discriminate |]. rewrite E in Ed.
           destruct (improve c v' v) as [y |] eqn:Ey; [| discriminate].
           destruct (Nat.eqb y v'); [discriminate |]. injection Ed as ->. apply (join_upper c v' v x Ey).
        -- exists v'. split; [exact E | apply up_refl].
      * split; [intros c' x' Ek; injection Ek as <- <-; exact Mh | split; [intros; discriminate | intros e []]].
    + inversion Rs; subst.
      split; [intros w Hw; left; apply G; assumption |]. split; [left; reflexivity |].
      split; [intros e [] |]. split; [left; reflexivity |]. split; [apply change_ok_none |].
      split; [intros; discriminate | split; [intros; discriminate | intros e []]].
  - destruct (keeps_round m g r p); [discriminate |]. inversion Rs; subst. destruct (decide_main m i t _ _ _ D) as [rest Es].
    pose proof (decide_main_group m i t _ _ _ D) as Eg. subst.
    split; [intros w [] |]. split; [left; reflexivity |]. split; [intros e [] |].
    split; [right; reflexivity |]. split.
    + intros h _. split; [intros c v E; exists v; split; [exact E | apply up_refl] | intros c H; left; exact H].
    + split; [intros; discriminate |]. split; [intros r' p' Ek; exists rest; exact Es | intros e []].
  - inversion Rs; subst.
    split; [intros w [<- | []]; right; exists (opened_group t kd); split; reflexivity |].
    split.
    + right. exists (opened_group t kd). split; [reflexivity |]. split; [reflexivity |].
      apply find_group_none_names. unfold names_once in Nm. simpl in Nm. inversion Nm as [| ? ? Hn _]; subst.
      rewrite edit_groups_map, map_map in Hn. intro Hin. apply Hn. rewrite (map_ext _ gid (fun h => at_name_gid [] gNone h)). exact Hin.
    + split; [intros e0 [<- | []]; split; [reflexivity | exists (opened_group t kd); split; reflexivity] |].
      split; [left; reflexivity |]. split; [apply change_ok_none |]. split; [intros; discriminate | split; [intros; discriminate | intros e []]].
  - discriminate.
  - discriminate.
  - inversion Rs; subst. destruct (decide_item m i t _ _ D) as [G Gi].
    split; [intros w Hw; left; apply G; assumption |]. split; [left; reflexivity |].
    split; [intros e [] |]. split; [left; reflexivity |]. split; [apply change_ok_none |].
    split; [intros; discriminate | split; [intros; discriminate |]].
    intros e [<- | []]. split; [exact Gi |]. unfold decide, tell_effect, ruled_effect in D. cbv zeta in D. split_matches D.
    injection D as <- <-. reflexivity.
  - inversion Rs; subst. destruct (decide_round m i t _ _ _ D) as (Ur & Gs & Gw & Gw' & _).
    split; [intros w [<- | []]; right; exists rg; split; [reflexivity | exact Gs] |].
    split.
    + right. exists rg. split; [reflexivity |]. split; [exact Ur |].
      apply find_group_none_names. unfold names_once in Nm. simpl in Nm. inversion Nm as [| ? ? Hn _]; subst.
      rewrite edit_groups_map, map_map in Hn. intro Hin. apply Hn. rewrite (map_ext _ gid (fun h => at_name_gid [] gNone h)). exact Hin.
    + split; [intros e0 [<- | []]; split; [exact Gw' | exists rg; split; [reflexivity | exact Gw]] |].
      split; [left; reflexivity |]. split; [apply change_ok_none |].
      split; [intros; discriminate | split; [intros; discriminate | intros e []]].
Qed.

Lemma simple_fresh m t ts gn k ng nw ni : simple_from m t ts gn k ng nw ni -> fresh m ng.
Proof.
  intros (_ & Ng & _). destruct Ng as [-> | [h [-> [_ Fh]]]]; intros x Hx; [contradiction | destruct Hx as [<- | []]; exact Fh].
Qed.

Lemma tasks_found m w : in_groups m -> In w (tasks m) -> found m (group_of w).
Proof. intros [I _] H. apply I. assumption. Qed.

Lemma not_found_ne m g n : found m g -> find_group m n = None -> same_path g n = false.
Proof. intros F N. destruct (same_path g n) eqn:E; [apply same_path_true in E; subst; contradiction | reflexivity]. Qed.

(* A block alone in its group stays alone after a simple step of another
   task. *)
Lemma block_alone_simple m i j t u ts gn k ng nw ni j1 :
  let m1 := do_edit m i (Simple ts gn k ng nw ni) in
  i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u -> nth_error (tasks m1) j1 = Some u ->
  tree m -> tree m1 -> in_groups m -> simple_from m t ts gn k ng nw ni ->
  block_alone m j (group_of u) = true -> block_alone m1 j1 (group_of u) = true.
Proof.
  intros m1 Ne Hi Hj Hj1 T T1 G Sf Ba. pose proof (simple_fresh m t ts gn k ng nw ni Sf) as Fr.
  destruct Sf as (Sts & Sng & _ & _ & _ & _ & _ & Sni).
  apply block_alone_iff in Ba as [Bt [Bg Bi]]. apply block_alone_iff.
  destruct (others_after m j i u t ts j1 (not_eq_sym Ne) Hj Hi Hj1) as [R [P1 [P2 _]]].
  assert (Fu : found m (group_of u)) by (apply (tasks_found m u G); eapply nth_error_In; eassumption).
  assert (Ft : found m (group_of t)) by (apply (tasks_found m t G); eapply nth_error_In; eassumption).
  assert (Bt' : within m (group_of t) (group_of u) = false) by (apply Bt; apply (Permutation_in _ (Permutation_sym P1)); left; reflexivity).
  assert (Hnew : forall h, ng = [h] -> within m1 (gid h) (group_of u) = false).
  { intros h E. subst ng. destruct Sng as [E' | [h' [E' [Hu Fh]]]]; [discriminate |]. injection E' as <-.
    subst m1. rewrite within_new; try assumption; [| rewrite Hu; assumption].
    rewrite Hu, Bt', (not_found_ne m (group_of u) (gid h) Fu Fh). reflexivity. }
  split; [| split].
  - intros w Hw. apply (Permutation_in _ P2) in Hw. apply in_app_iff in Hw as [Hw | Hw].
    + destruct (Sts w Hw) as [Eg | [h [Eh Eg]]].
      * rewrite Eg. subst m1. rewrite within_simple by assumption. assumption.
      * rewrite Eg. apply Hnew. assumption.
    + assert (Hw' : In w (without j (tasks m))) by (apply (Permutation_in _ (Permutation_sym P1)); right; assumption).
      assert (Fw : found m (group_of w)).
      { apply (tasks_found m w G). apply (Permutation_in _ (Permutation_sym (without_perm (tasks m) j u Hj))). right. assumption. }
      subst m1. rewrite within_simple by assumption. apply Bt. assumption.
  - intros h Hh. simpl in Hh. apply in_app_iff in Hh as [Hh | Hh].
    + destruct Sng as [-> | [h' [-> _]]]; [contradiction |]. destruct Hh as [<- | []].
      unfold strictly. rewrite (Hnew h' eq_refl). reflexivity.
    + rewrite edit_groups_map in Hh. apply in_map_iff in Hh as [h0 [<- Hh0]]. rewrite at_name_gid.
      assert (F0 : found m (gid h0)) by (apply found_iff; exists h0; split; [assumption | reflexivity]).
      unfold strictly. subst m1. rewrite within_simple by assumption. apply Bg. assumption.
  - intros e He. simpl in He. apply in_app_iff in He as [He | He].
    + rewrite (proj1 (Sni e He)). subst m1. rewrite within_simple by assumption. exact Bt'.
    + assert (Fe : found m (fst (fst e))) by (destruct G as [_ Gi]; apply (Gi e He)).
      subst m1. rewrite within_simple by assumption. apply Bi. exact He.
Qed.

(* ------------------------------------------------------------ meeting *)

Lemma ctx m : reached m -> wf improve m /\ sees m /\ extra m.
Proof.
  intros R. split; [apply (reached_invariants improve final whole cells_of shape_of rule declare m R) |].
  pose proof (reached_shaped improve final whole cells_of shape_of rule declare m R) as (Rt & Sh & _).
  split; [split; [apply (reached_reads_join improve final whole cells_of shape_of rule declare m R) |
                  split; [exact Sh | split; [apply (reached_only_blocks_under_root improve final whole cells_of shape_of rule declare m R) |
                                           split; [exact Rt | apply (reached_inner_makers_on_way improve final whole cells_of shape_of rule declare m R)]]]] |].
  apply reached_extra; assumption.
Qed.

Lemma step_from m j u e E :
  names_once m -> nth_error (tasks m) j = Some u ->
  decide m j u = Some e -> resolve m u e = E -> does improve final whole cells_of shape_of rule declare m (do_edit m j E).
Proof.
  intros N Hj D R. apply (does_task improve final whole cells_of shape_of rule declare m j u); [assumption |].
  rewrite (step_decide m j u N), D. simpl. rewrite R. reflexivity.
Qed.

Lemma meet_from m1 m2 m12 m21 : does improve final whole cells_of shape_of rule declare m1 m12 -> does improve final whole cells_of shape_of rule declare m2 m21 ->
  alike m12 m21 -> meet m1 m2.
Proof. intros E1 E2 A. exists m12, m21. split; [right; assumption | split; [right; assumption | assumption]]. Qed.

Lemma reached_edit m i t e E :
  reached m -> names_once m -> nth_error (tasks m) i = Some t ->
  decide m i t = Some e -> resolve m t e = E -> reached (do_edit m i E).
Proof.
  intros R N Hi D Rs. apply (reached_does improve final whole cells_of shape_of rule declare m); [exact R |].
  apply (step_from m i t e E); assumption.
Qed.

Lemma held_in_same m m' gs c :
  (forall x, In x gs -> find (layer_of m' x) c = find (layer_of m x) c) -> held_in improve m' gs c = held_in improve m gs c.
Proof.
  unfold held_in. induction gs as [| x gs IH]; intro H; simpl; [reflexivity |].
  rewrite (H x (or_introl eq_refl)), IH by (intros; apply H; right; assumption). reflexivity.
Qed.

Lemma upto_round_within m l y : In y (upto_round m l) -> In y l.
Proof.
  induction l as [| x l IH]; simpl; [tauto |]. destruct (kind_of m x); simpl; try (intros [<- | H]; [left; reflexivity | right; apply IH, H]).
  intros [<- | []]. left. reflexivity.
Qed.

Lemma upto_round_head m g : In g (upto_round m (chain m g)).
Proof. destruct (chain_hd m g) as [r E]. rewrite E. simpl. destruct (kind_of m g); left; reflexivity. Qed.

Lemma upto_round_kinds_in m m' l : (forall y, In y l -> kind_of m' y = kind_of m y) -> upto_round m' l = upto_round m l.
Proof.
  induction l as [| x l IH]; intro H; simpl; [reflexivity |]. rewrite (H x (or_introl eq_refl)).
  destruct (kind_of m x); try reflexivity; rewrite IH by (intros; apply H; right; assumption); reflexivity.
Qed.

(* The attempt a conflict fails reads the kinds along the chain. *)
Lemma attempt_of_same m m' g :
  chain m' g = chain m g -> (forall x, In x (chain m g) -> kind_of m' x = kind_of m x) -> attempt_of m' g = attempt_of m g.
Proof.
  intros Ec K. unfold attempt_of. rewrite Ec. f_equal. apply filter_ext_in. intros x Hx. rewrite (K x Hx). reflexivity.
Qed.

(* Whether a round's answer keeps it reads only the round's kind. *)
Lemma keeps_round_same m m' g r p : kind_of m' g = kind_of m g -> keeps_round m' g r p = keeps_round m g r p.
Proof.
  intro K. unfold keeps_round, kind_of in *. destruct r as [v | d]; [| reflexivity].
  destruct (find_group m g) as [h |], (find_group m' g) as [h' |]; unfold round_kept, with_main; simpl in *; rewrite ?K; try reflexivity;
    first [destruct (kind h) | destruct (kind h')]; try discriminate; reflexivity.
Qed.

(* A tell decides the same where the chain, the kinds on it and what it
   holds of the fact are the same. *)
Lemma told_decision_same m m' g c v :
  chain m' g = chain m g -> (forall x, In x (chain m g) -> kind_of m' x = kind_of m x) ->
  (forall x, In x (upto_round m (chain m g)) -> find (layer_of m' x) c = find (layer_of m x) c) ->
  told_decision m' g c v = told_decision m g c v.
Proof.
  intros Ec K L. unfold Respect.told_decision. rewrite Ec, (upto_round_kinds_in m m' _ K).
  rewrite (held_in_same m m' _ c L), (L g (upto_round_head m g)). reflexivity.
Qed.

Lemma find_layer_at_name gn k h c :
  (forall x, k = gTold c x -> same_path (gid h) gn = false) -> find (layer (at_name gn k h)) c = find (layer h) c.
Proof.
  intro H. unfold at_name. destruct (same_path (gid h) gn) eqn:E; [| reflexivity].
  destruct k as [| n | c' x | r p]; simpl; try reflexivity. destruct (Nat.eqb c c') eqn:Ec; [| reflexivity].
  apply Nat.eqb_eq in Ec. subst c'. pose proof (H x eq_refl) as F. congruence.
Qed.

Lemma at_name_none gn h : at_name gn gNone h = h.
Proof. unfold at_name. destruct (same_path _ _); reflexivity. Qed.

Lemma resolve_told m t e ts gn c x ng nw ni :
  resolve m t e = Simple ts gn (gTold c x) ng nw ni -> exists v ts', e = eTell c v ts' /\ gn = group_of t.
Proof.
  destruct e; simpl; intro H; try discriminate;
    [destruct (told_decision m (group_of t) c0 v) as [[x0 |] |]; try discriminate; inversion H; subst; eexists; eexists; split; reflexivity
    | destruct (keeps_round _ _ _ _); discriminate].
Qed.

Lemma compat_cases k1 k2 :
  compatible k1 k2 \/ (exists c x x', k1 = gTold c x /\ k2 = gTold c x') \/ (exists r p r' p', k1 = gMain r p /\ k2 = gMain r' p').
Proof.
  destruct k1 as [| n | c x | r p], k2 as [| n' | c' x' | r' p']; try solve [left; constructor].
  - destruct (Nat.eq_dec c c') as [<- | Ne]; [right; left; exists c, x, x'; split; reflexivity | left; constructor; assumption].
  - right. right. exists r, p, r', p'. split; reflexivity.
Qed.

(* After a simple step of [t], the other task [u] decides the same. *)
Lemma decide_after_simple m i t j u e2 ts1 gn1 k1 ng1 nw1 ni1 j1 :
  let m1 := do_edit m i (Simple ts1 gn1 k1 ng1 nw1 ni1) in
  wf improve m -> wf improve m1 -> sees m -> sees m1 -> i <> j ->
  nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u -> nth_error (tasks m1) j1 = Some u ->
  simple_from m t ts1 gn1 k1 ng1 nw1 ni1 -> decide m j u = Some e2 -> decide m1 j1 u = Some e2.
Proof.
  intros m1 W W1 [J _] [J1 _] Ne Hi Hj Hj1 Sf Dc.
  destruct W as (T & N & O & _ & _ & _ & _ & _ & _ & G & _ & _ & _ & _ & _ & _ & C).
  destruct W1 as (T1 & N1 & O1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C1).
  pose proof (simple_fresh m t ts1 gn1 k1 ng1 nw1 ni1 Sf) as Fr.
  assert (Fu : found m (group_of u)) by (apply (tasks_found m u G); eapply nth_error_In; eassumption).
  apply (decide_grown m m1 j j1 u e2); [| | assumption].
  - apply grown_simple; try assumption. apply Sf.
  - intros b r _ Ba Uu. split; [apply (block_alone_simple m i j t u ts1 gn1 k1 ng1 nw1 ni1 j1); assumption |].
    unfold m1. rewrite (up_of_simple m i ts1 gn1 k1 ng1 nw1 ni1 (group_of u) Fr Fu). exact Uu.
Qed.

Lemma same_path_sym a b : same_path a b = same_path b a.
Proof.
  destruct (same_path a b) eqn:E, (same_path b a) eqn:E'; try reflexivity;
    [apply same_path_true in E; subst; rewrite same_path_refl in E'; discriminate |
     apply same_path_true in E'; subst; rewrite same_path_refl in E; discriminate].
Qed.

Lemma at_name_fresh m gn k h : (k = gNone \/ found m gn) -> find_group m (gid h) = None -> at_name gn k h = h.
Proof.
  intros [-> | F] Fh; [apply at_name_none |]. unfold at_name. rewrite same_path_sym, (not_found_ne m gn (gid h) F Fh). reflexivity.
Qed.

(* After a simple step, what a tell of another task decides stays, but
   for a tell of the fact the step told. *)
Lemma told_after_simple m i ts gn k ng nw ni g c v :
  let m1 := do_edit m i (Simple ts gn k ng nw ni) in
  sees m -> sees m1 -> tree m -> tree m1 -> fresh m ng -> found m g ->
  (forall x, k = gTold c x -> ~ In gn (upto_round m (chain m g))) ->
  told_decision m1 g c v = told_decision m g c v.
Proof.
  intros m1 P P1 T T1 Fr F Nk. apply told_decision_same; [apply chain_simple; assumption | intros x Hx; apply kind_of_simple; [assumption | apply (chain_found m g x T F Hx)] |].
  intros x Hx. assert (Fx : found m x) by (apply (chain_found m g x T F (upto_round_within m _ x Hx))).
  subst m1. rewrite layer_of_simple by assumption. unfold layer_of. destruct (find_group m x) as [h |] eqn:Eh; [| reflexivity].
  apply find_layer_at_name. intros x' E. destruct (same_path (gid h) gn) eqn:S; [| reflexivity]. exfalso.
  apply same_path_true in S. apply find_group_some in Eh as [_ Gh]. apply (Nk x' E). rewrite <- S, Gh. exact Hx.
Qed.

(* Two simple steps, of tasks that do not tell one fact. *)
Lemma meet_simple_simple m i t j u e1 e2 ts1 gn1 k1 ng1 nw1 ni1 ts2 gn2 k2 ng2 nw2 ni2 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Simple ts1 gn1 k1 ng1 nw1 ni1 -> resolve m u e2 = Simple ts2 gn2 k2 ng2 nw2 ni2 ->
  (forall c v1 v2 ts ts', e1 = eTell c v1 ts -> e2 = eTell c v2 ts' ->
     ~ In (group_of t) (upto_round m (chain m (group_of u))) /\ ~ In (group_of u) (upto_round m (chain m (group_of t)))) ->
  meet (do_edit m i (Simple ts1 gn1 k1 ng1 nw1 ni1)) (do_edit m j (Simple ts2 gn2 k2 ng2 nw2 ni2)).
Proof.
  intros R Ne Hi Hj D1 D2 R1 R2 NS.
  destruct (ctx m R) as (W & P & X).
  pose proof W as (T & N & O & _ & _ & Wp & Wo & Wl & _ & G & _ & _ & _ & _ & _ & _ & C).
  set (m1 := do_edit m i (Simple ts1 gn1 k1 ng1 nw1 ni1)). set (m2 := do_edit m j (Simple ts2 gn2 k2 ng2 nw2 ni2)).
  assert (Rm1 : reached m1) by (apply (reached_edit m i t e1); assumption).
  assert (Rm2 : reached m2) by (apply (reached_edit m j u e2); assumption).
  destruct (ctx m1 Rm1) as (W1 & P1 & X1). destruct (ctx m2 Rm2) as (W2 & P2 & X2).
  assert (N1 : names_once m1) by apply W1. assert (N2 : names_once m2) by apply W2.
  assert (T1 : tree m1) by apply W1. assert (T2 : tree m2) by apply W2.
  pose proof (resolve_simple m i t e1 ts1 gn1 k1 ng1 nw1 ni1 P X Hi D1 R1 N1) as Sf1.
  pose proof (resolve_simple m j u e2 ts2 gn2 k2 ng2 nw2 ni2 P X Hj D2 R2 N2) as Sf2.
  pose proof (simple_fresh m t ts1 gn1 k1 ng1 nw1 ni1 Sf1) as Fr1. pose proof (simple_fresh m u ts2 gn2 k2 ng2 nw2 ni2 Sf2) as Fr2.
  assert (Ft : found m (group_of t)) by (apply (tasks_found m t G); eapply nth_error_In; eassumption).
  assert (Fu : found m (group_of u)) by (apply (tasks_found m u G); eapply nth_error_In; eassumption).
  destruct (nth_replace_other m i j ts1 u Ne Hj) as [j1 Hj1].
  destruct (nth_replace_other m j i ts2 t (not_eq_sym Ne) Hi) as [i2 Hi2].
  change (tasks (replace m i ts1)) with (tasks m1) in Hj1. change (tasks (replace m j ts2)) with (tasks m2) in Hi2.
  pose proof (decide_after_simple m i t j u e2 ts1 gn1 k1 ng1 nw1 ni1 j1 W W1 P P1 Ne Hi Hj Hj1 Sf1 D2) as D21.
  pose proof (decide_after_simple m j u i t e1 ts2 gn2 k2 ng2 nw2 ni2 i2 W W2 P P2 (not_eq_sym Ne) Hj Hi Hi2 Sf2 D1) as D12.
  assert (R21 : resolve m1 u e2 = Simple ts2 gn2 k2 ng2 nw2 ni2).
  { rewrite <- R2. destruct e2 as [| | c v ts | g r p | | | | |]; try reflexivity.
    - unfold resolve. cbv beta iota.
      rewrite (attempt_of_same m m1 (group_of u)); [| apply chain_simple; assumption |
        intros x Hx; apply kind_of_simple; [assumption | apply (chain_found m _ x T Fu Hx)]].
      pose proof (told_after_simple m i ts1 gn1 k1 ng1 nw1 ni1 (group_of u) c v) as E. cbv zeta in E. fold m1 in E.
      assert (Ed : told_decision m1 (group_of u) c v = told_decision m (group_of u) c v); [| rewrite Ed; reflexivity].
      apply (E P P1 T T1 Fr1 Fu). intros x E'. destruct (resolve_told m t e1 ts1 gn1 c x ng1 nw1 ni1) as [v1 [ts' [E1 G1]]]; [rewrite <- E'; assumption |].
      rewrite G1. apply (NS c v1 v ts' ts E1 eq_refl).
    - unfold resolve. rewrite (keeps_round_same m m1 g r p); [reflexivity |].
      destruct (decide_main m j u g r p D2) as [rest Su]. rewrite <- (decide_main_group m j u g r p D2).
      apply kind_of_simple; assumption.
    - simpl in R2. discriminate. }
  assert (R12 : resolve m2 t e1 = Simple ts1 gn1 k1 ng1 nw1 ni1).
  { rewrite <- R1. destruct e1 as [| | c v ts | g r p | | | | |]; try reflexivity.
    - unfold resolve. cbv beta iota.
      rewrite (attempt_of_same m m2 (group_of t)); [| apply chain_simple; assumption |
        intros x Hx; apply kind_of_simple; [assumption | apply (chain_found m _ x T Ft Hx)]].
      pose proof (told_after_simple m j ts2 gn2 k2 ng2 nw2 ni2 (group_of t) c v) as E. cbv zeta in E. fold m2 in E.
      assert (Ed : told_decision m2 (group_of t) c v = told_decision m (group_of t) c v); [| rewrite Ed; reflexivity].
      apply (E P P2 T T2 Fr2 Ft). intros x E'. destruct (resolve_told m u e2 ts2 gn2 c x ng2 nw2 ni2) as [v2 [ts' [E2 G2]]]; [rewrite <- E'; assumption |].
      rewrite G2. apply (NS c v v2 ts ts' eq_refl E2).
    - unfold resolve. rewrite (keeps_round_same m m2 g r p); [reflexivity |].
      destruct (decide_main m i t g r p D1) as [rest St]. rewrite <- (decide_main_group m i t g r p D1).
      apply kind_of_simple; assumption.
    - simpl in R1. discriminate. }
  apply (meet_from m1 m2 (do_edit m1 j1 (Simple ts2 gn2 k2 ng2 nw2 ni2)) (do_edit m2 i2 (Simple ts1 gn1 k1 ng1 nw1 ni1))).
  - apply (step_from m1 j1 u e2); assumption.
  - apply (step_from m2 i2 t e1); assumption.
  - apply (simple_simple_alike m i j t u i2 j1); try assumption.
    + intros h Hh. apply (at_name_fresh m); [| apply Fr1; assumption].
      destruct Sf2 as (_ & _ & _ & [E | E] & _); [left; assumption | right; rewrite E; assumption].
    + intros h Hh. apply (at_name_fresh m); [| apply Fr2; assumption].
      destruct Sf1 as (_ & _ & _ & [E | E] & _); [left; assumption | right; rewrite E; assumption].
    + intros x Hx. apply at_name_commute. intro Eg. destruct (compat_cases k1 k2) as [Cp | [(c & x1 & x2 & E1 & E2) | (r & p & r' & p' & E1 & E2)]];
        [assumption | exfalso | exfalso].
      * subst k1 k2. destruct (resolve_told m t e1 ts1 gn1 c x1 ng1 nw1 ni1 R1) as (v1 & ts' & Ee1 & G1).
        destruct (resolve_told m u e2 ts2 gn2 c x2 ng2 nw2 ni2 R2) as (v2 & ts'' & Ee2 & G2).
        destruct (NS c v1 v2 ts' ts'' Ee1 Ee2) as [A1 _]. apply A1. rewrite <- G1, Eg, G2. apply upto_round_head.
      * subst k1 k2. destruct Sf1 as (_ & _ & _ & [E1 | E1] & _ & _ & M1 & _); [discriminate |].
        destruct Sf2 as (_ & _ & _ & [E2 | E2] & _ & _ & M2 & _); [discriminate |].
        destruct (M1 r p eq_refl) as [r1 S1]. destruct (M2 r' p' eq_refl) as [r2 S2].
        destruct X as (_ & _ & _ & X5). apply (X5 i j t u (group_of t) r1 r2 Ne Hi Hj S1).
        rewrite S2. do 2 f_equal. congruence.
Qed.

(* ------------------------------------------------------------ a drop absorbs *)

Lemma waiter_found m e : tree m -> waiters_live m -> waiter_in_parent m -> In e (awaiting m) -> found m (group_of (snd e)).
Proof.
  intros T Wl Wp He. destruct e as [[a k] w]. simpl. pose proof (Wl _ He) as Fa. simpl in Fa.
  destruct (find_group m a) as [h |] eqn:Ea; [| contradiction]. rewrite (Wp a k w h He Ea).
  assert (Eu : up_of m a = up h) by (unfold up_of; rewrite Ea; reflexivity). rewrite <- Eu.
  apply found_up; [assumption |]. unfold found. rewrite Ea. discriminate.
Qed.



Lemma filter_none_in {A} (p : A -> bool) l : (forall x, In x l -> p x = false) -> filter p l = [].
Proof. induction l as [| x l IH]; intro H; simpl; [reflexivity |]. rewrite (H x (or_introl eq_refl)). apply IH. intros; apply H; right; assumption. Qed.

(* Dropping a group after a simple step inside it is dropping it alone. *)
Lemma drop_absorbs_simple m j u ts gn k ng nw ni g w w' r :
  let m2 := do_edit m j (Simple ts gn k ng nw ni) in
  asides_fresh m -> asides_live m -> names_once m -> tree m -> tree m2 -> in_groups m -> waiters_live m -> waiter_in_parent m ->
  nth_error (tasks m) j = Some u -> simple_from m u ts gn k ng nw ni -> found m g -> within m (group_of u) g = true ->
  alike (ended m2 g w r) (ended m g w' r).
Proof.
  intros m2 A Al N T T2 G Wl Wp Hj Sf Fg In_.
  pose proof (simple_fresh m u ts gn k ng nw ni Sf) as Fr.
  destruct Sf as (Sts & Sng & Snw & Sk & _ & _ & _ & Sni).
  assert (Fu : found m (group_of u)) by (apply (tasks_found m u G); eapply nth_error_In; eassumption).
  assert (W2 : forall x, found m x -> within m2 x g = within m x g) by (intros; subst m2; apply within_simple; assumption).
  assert (Wn : forall h, ng = [h] -> within m2 (gid h) g = true).
  { intros h E. subst ng. destruct Sng as [E' | [h' [E' [Hu Fh]]]]; [discriminate |]. injection E' as <-.
    subst m2. rewrite within_new; try assumption; [| rewrite Hu; assumption]. rewrite Hu, In_. apply orb_true_r. }
  assert (A2 : asides_fresh m2) by exact A.
  destruct (drop_fields m2 g w r A2) as (Dt2 & Dg2 & Dw2 & Di2 & Dx2 & Dv2).
  destruct (drop_fields m g w' r A) as (Dt & Dg & Dw & Di & Dx & Dv).
  unfold alike. rewrite Dt2, Dg2, Dw2, Di2, Dx2, Dv2, Dt, Dg, Dw, Di, Dx, Dv.
  change (back_of m2 g) with (back_of m g).
  assert (Kw : forall e, In e nw -> same_path (fst (fst e)) g = false).
  { intros e He. destruct (Snw e He) as [_ [h [Eh Ek]]]. rewrite Ek. subst ng.
    destruct Sng as [E' | [h' [E' [_ Fh]]]]; [discriminate |]. injection E' as <-.
    rewrite same_path_sym. apply (not_found_ne m g (gid h) Fg Fh). }
  split; [| split; [| split; [| split; [| split]]]].
  - apply perm_up_to. simpl. rewrite woken_app by assumption. apply Permutation_app_head. apply Permutation_app_head.
    rewrite filter_app, (filter_none_in _ ts).
    + simpl. rewrite (filter_ext_in (fun t0 => notin m2 g (group_of t0)) (fun t0 => notin m g (group_of t0))).
      * apply Permutation_sym. eapply Permutation_trans; [apply Permutation_filter, (without_perm (tasks m) j u Hj) |].
        simpl. unfold notin at 1. rewrite In_. simpl. apply Permutation_refl.
      * intros x Hx. unfold notin. rewrite W2; [reflexivity |]. apply (tasks_found m x G).
        apply (Permutation_in _ (Permutation_sym (without_perm (tasks m) j u Hj))). right. assumption.
    + intros x Hx. unfold notin. destruct (Sts x Hx) as [E | [h [Eh E]]]; rewrite E; [rewrite W2, In_ by assumption | rewrite Wn by assumption]; reflexivity.
  - apply up_to_app; [apply up_to_refl, group_alike_refl |].
    simpl. rewrite filter_app, (filter_none_in _ ng).
    + simpl. rewrite edit_groups_map.
      assert (E : forall l, incl l (groups m) ->
                  filter (fun h => notin m2 g (gid h)) (map (at_name gn k) l) = filter (fun h => notin m g (gid h)) l).
      { intro l. induction l as [| x l IH]; intro Hl; simpl; [reflexivity |].
        rewrite at_name_gid.
        assert (Fx : found m (gid x)) by (apply found_iff; exists x; split; [apply Hl; left; reflexivity | reflexivity]).
        assert (Hl' : incl l (groups m)) by (intros y Hy; apply Hl; right; assumption).
        unfold notin at 1. rewrite (W2 _ Fx). fold (notin m g (gid x)).
        destruct (notin m g (gid x)) eqn:Ex; [| apply IH; assumption].
        f_equal; [| apply IH; assumption]. unfold at_name. destruct Sk as [-> | ->]; [destruct (same_path _ _); reflexivity |].
        destruct (same_path (gid x) (group_of u)) eqn:Es; [| reflexivity]. apply same_path_true in Es.
        unfold notin in Ex. rewrite Es, In_ in Ex. discriminate. }
      rewrite (E _ (incl_refl _)). apply up_to_refl. apply group_alike_refl.
    + intros x Hx. unfold notin. destruct Sng as [-> | [h [-> _]]]; [contradiction |]. destruct Hx as [<- | []]. rewrite Wn by reflexivity. reflexivity.
  - simpl. unfold unwaited. rewrite !filter_app. apply up_to_app; [apply up_to_refl; reflexivity |]. rewrite (filter_none_in _ nw).
    + simpl. rewrite (filter_ext_in _ (fun e => same_path (fst (fst e)) g || notin m g (group_of (snd e))) (awaiting m)).
      * apply up_to_refl. reflexivity.
      * intros e He. unfold notin. rewrite W2; [reflexivity |]. apply waiter_found; assumption.
    + intros e He. rewrite Kw by assumption. simpl. destruct (Snw e He) as [Eg _]. unfold notin. rewrite Eg, W2, In_ by assumption. reflexivity.
  - apply up_to_app; [apply up_to_refl; reflexivity |]. simpl. rewrite filter_app, (filter_none_in _ ni).
    + simpl. assert (Ei : forall e : list nat * nat * task, In e (items m) -> notin m2 g (fst (fst e)) = notin m g (fst (fst e))).
      { intros e He. unfold notin. rewrite W2; [reflexivity | destruct G as [_ Gi]; apply (Gi e He)]. }
      rewrite (filter_ext_in _ _ (items m) Ei). apply up_to_refl. reflexivity.
    + intros e He. unfold notin. rewrite (proj1 (Sni e He)), W2, In_ by assumption. reflexivity.
  - assert (Ex : forall e, In e (aside m) -> notin m2 g (trial_of e) = notin m g (trial_of e)).
    { intros e He. destruct (proj1 Al e He) as (h & Eh & _). unfold notin. rewrite W2; [reflexivity | unfold found; rewrite Eh; discriminate]. }
    change (aside m2) with (aside m). rewrite (filter_ext_in _ _ (aside m) Ex). apply up_to_refl. apply aside_alike_refl.
  - unfold dropped_verdicts. subst m2. rewrite kind_of_simple by assumption. simpl. apply up_to_refl. reflexivity.
Qed.

Lemma find_filter_keep_in {A} (p q : A -> bool) l :
  (forall x, In x l -> p x = true -> q x = true) -> List.find p (filter q l) = List.find p l.
Proof.
  intro H. induction l as [| x l IH]; simpl; [reflexivity |].
  destruct (q x) eqn:Eq; simpl; destruct (p x) eqn:Ep; try reflexivity.
  - apply IH. intros; apply H; [right |]; assumption.
  - rewrite (H x (or_introl eq_refl) Ep) in Eq. discriminate.
  - apply IH. intros; apply H; [right |]; assumption.
Qed.

Lemma waiter_up m e g : waiter_in_parent m -> In e (awaiting m) -> fst (fst e) = g -> found m g -> group_of (snd e) = up_of m g.
Proof.
  intros Wp He Ek F. destruct e as [[a k] w]. simpl in *. subst a. destruct (find_group m g) as [h |] eqn:Eh; [| contradiction].
  rewrite (Wp g k w h He Eh). unfold up_of. rewrite Eh. reflexivity.
Qed.

Lemma filter_filter_and {A} (p q : A -> bool) l : filter p (filter q l) = filter (fun x => q x && p x) l.
Proof. induction l as [| x l IH]; simpl; [reflexivity |]. destruct (q x); simpl; [destruct (p x); simpl; rewrite IH |]; try reflexivity. assumption. Qed.

Lemma kind_of_drop m g w r x :
  asides_fresh m -> names_once (ended m g w r) -> found m x -> within m x g = false -> kind_of (ended m g w r) x = kind_of m x.
Proof. intros A N F O. unfold kind_of. rewrite (find_group_drop m g w r x A N F O). reflexivity. Qed.

(* A group strictly inside another is inside the group around it. *)
Lemma within_up_of m x g : tree m -> found m x -> within m x g = true -> x <> g -> within m (up_of m x) g = true.
Proof.
  intros T F W Ne. destruct (list_eq_dec Nat.eq_dec x []) as [-> | Nx].
  - apply within_iff in W. rewrite chain_root in W by assumption. destruct W as [<- | []]. contradiction.
  - rewrite (within_step m x g T F Nx) in W. apply orb_true_iff in W as [W | W]; [| assumption].
    apply same_path_true in W. subst. contradiction.
Qed.

(* The group around a group is not inside it. *)
Lemma up_not_within m x : tree m -> found m x -> x <> [] -> within m (up_of m x) x = false.
Proof.
  intros T F Nx. apply not_true_iff_false. intro W.
  assert (W' : within m x (up_of m x) = true) by (rewrite (within_step m x _ T F Nx); apply orb_true_iff; right; apply within_refl).
  pose proof (within_antisym m x (up_of m x) T F W' W) as E.
  pose proof T as (_ & _ & Up & _). destruct (find_group m x) as [h |] eqn:Eh; [| contradiction].
  pose proof Eh as Eh'. apply find_group_some in Eh' as [Hin Hg]. destruct (Up h Hin) as [_ Ne]; [congruence |].
  apply Ne. unfold up_of in E. rewrite Eh in E. congruence.
Qed.

Lemma woken_group m g r a x : waiter_in_parent m -> In x (woken (awaiting m) g r a) -> find_group m g <> None -> group_of x = up_of m g.
Proof.
  intros Wp Hx F. unfold woken in Hx. destruct (List.find (fun e => same_path (fst (fst e)) g) (awaiting m)) as [[[a' k] w] |] eqn:E;
    [| contradiction]. destruct Hx as [<- | []]. simpl. apply find_some in E as [He Ea]. simpl in Ea. apply same_path_true in Ea. subst a'.
  destruct (find_group m g) as [h |] eqn:Eh; [| contradiction]. rewrite (Wp g k w h He Eh). unfold up_of. rewrite Eh. reflexivity.
Qed.

(* Dropping a group after dropping a group strictly inside it, not a
   block's, is dropping it alone. *)
Lemma groups_drop_w m g w w' r r' : asides_fresh m -> groups (ended m g w r) = groups (ended m g w' r').
Proof. intro A. rewrite (proj1 (proj2 (drop_fields m g w r A))), (proj1 (proj2 (drop_fields m g w' r' A))). reflexivity. Qed.

Lemma within_drop_w m g w r x a : asides_fresh m -> within (ended m g w r) x a = within (drop m g None) x a.
Proof. intro A. apply (Memory.within_same _ _ (groups_drop_w m g w None r (Refused taken_back) A)). Qed.

(* What a dropped trial gives back lands inside its frame. *)
Lemma back_inside m g w res :
  asides_fresh m -> gives_back_inside m ->
  let s := back_of m g in
  let inside x := within (ended m g w res) x (up_of m g) = true in
  (forall h, In h (back_groups s) -> inside (gid h) /\ gid h <> up_of m g) /\
  (forall t, In t (back_tasks s) -> inside (group_of t)) /\
  (forall e, In e (back_waiters s) -> (inside (fst (fst e)) /\ fst (fst e) <> up_of m g) /\ inside (group_of (snd e))) /\
  (forall e, In e (back_items s) -> inside (fst (fst e)) /\ inside (group_of (snd e))) /\
  (forall e, In e (back_asides s) -> inside (trial_of e) /\ trial_of e <> up_of m g).
Proof.
  intros A I. cbv zeta. unfold back_of.
  destruct (List.find (fun e => same_path (trial_of e) g) (aside m)) as [[x [ts gs ws its xs]] |] eqn:E.
  - apply find_some in E as [Hin Ex]. apply same_path_true in Ex. simpl in Ex. subst x.
    destruct (I g ts gs ws its xs Hin) as (Ig & It & Iw & Ii & Ix). cbv zeta in Ig, It, Iw, Ii, Ix. simpl.
    split; [intros h Hh; rewrite within_drop_w by exact A; exact (Ig h Hh) |].
    split; [intros u Hu; rewrite within_drop_w by exact A; exact (It u Hu) |].
    split; [intros e He; rewrite (within_drop_w m g w res (fst (fst e)) _ A), (within_drop_w m g w res (group_of (snd e)) _ A); exact (Iw e He) |].
    split; [intros e He; rewrite (within_drop_w m g w res (fst (fst e)) _ A), (within_drop_w m g w res (group_of (snd e)) _ A); exact (Ii e He) |].
    intros e He; rewrite within_drop_w by exact A; exact (Ix e He).
  - simpl. repeat split; intros; contradiction.
Qed.

(* A group inside a dropped trial's frame, given back: inside a group
   holding the frame. *)
Lemma back_within m g w res g1 x :
  let m2 := ended m g w res in
  tree m2 -> found m2 x -> asides_fresh m -> names_once m2 -> tree m -> found m (up_of m g) ->
  within m (up_of m g) g = false -> within m (up_of m g) g1 = true ->
  within m2 x (up_of m g) = true -> within m2 x g1 = true.
Proof.
  intros m2 T2 Fx A N2 T Fu Ou Ug Wx. apply (within_trans m2 x (up_of m g) g1 T2 Fx Wx).
  subst m2. unfold within. rewrite chain_drop by assumption. apply Ug.
Qed.

(* Each group of a task's way out to its frame, but the task's own, has a
   trial open right under it on that way. *)
Lemma to_frame_child m g x :
  tree m -> found m g -> In x (to_frame m g) -> x <> g ->
  exists y, In y (to_frame m g) /\ found m y /\ y <> [] /\ up_of m y = x /\ through m y = true.
Proof.
  intros T Fg. revert x. pattern g. apply (tree_ind m); try assumption.
  - intros x Hx Nx. unfold to_frame in Hx. rewrite chain_root in Hx by assumption. simpl in Hx.
    destruct (through m []); simpl in Hx; destruct Hx as [<- | []]; contradiction.
  - intros y Fy Ny IH x Hx Nx. unfold to_frame in Hx |- *. rewrite (chain_cons m y T Fy Ny) in Hx |- *. simpl in Hx |- *.
    destruct (through m y) eqn:Ty; [| destruct Hx as [<- | []]; contradiction].
    destruct Hx as [<- | Hx]; [contradiction |].
    destruct (list_eq_dec Nat.eq_dec x (up_of m y)) as [-> | Nu].
    + exists y. split; [left; reflexivity | split; [exact Fy | split; [exact Ny | split; [reflexivity | exact Ty]]]].
    + destruct (IH x Hx Nu) as (z & Hz & Rest). exists z. split; [right; exact Hz | exact Rest].
Qed.

(* A group with a trial open right under it holds no task, and no other
   group right under it. *)
Lemma trial_frame m y :
  wf improve m -> found m y -> y <> [] -> kind_of m y = Trial ->
  (forall w, In w (tasks m) -> group_of w <> up_of m y) /\
  (forall z, found m z -> z <> [] -> up_of m z = up_of m y -> z <> up_of m y -> z = y).
Proof.
  intros W Fy Ny K. pose proof W as (T & N & _ & _ & Th & _).
  destruct (find_group m y) as [hy |] eqn:Ey; [| contradiction]. pose proof Ey as Ey'. apply find_group_some in Ey' as [Iny Gy].
  assert (Kh : kind hy = Trial) by (unfold kind_of in K; rewrite Ey in K; exact K).
  assert (Uy : up_of m y = up hy) by (unfold up_of; rewrite Ey; reflexivity).
  destruct (Th hy Iny Kh) as (Nt & Ng & _). rewrite Uy. split; [exact Nt |].
  intros z Fz Nz Uz Nz'. destruct (find_group m z) as [hz |] eqn:Ez; [| contradiction]. apply find_group_some in Ez as [Inz Gz].
  assert (Uz' : up hz = up hy). { rewrite <- Uz, <- Gz. symmetry. apply up_of_member; assumption. }
  rewrite <- Gz, <- Gy. apply (Ng hz Inz Uz'). rewrite Gz. exact Nz'.
Qed.

Lemma to_frame_in_chain m g x : In x (to_frame m g) -> In x (chain m g).
Proof. unfold to_frame. apply upto_frame_in. Qed.

(* A group on the way out of [g] to its frame, and every group between. *)
Lemma to_frame_between m g x y :
  tree m -> found m g -> In x (to_frame m g) -> In y (chain m g) -> In x (chain m y) -> In y (to_frame m g).
Proof.
  intros T Fg. revert x y. pattern g. apply (tree_ind m); try assumption.
  - intros x y Hx Hy Hxy. rewrite chain_root in Hy by assumption. destruct Hy as [<- | []].
    unfold to_frame. rewrite chain_root by assumption. simpl. destruct (through m []); left; reflexivity.
  - intros z Fz Nz IH x y Hx Hy Hxy. pose proof (chain_cons m z T Fz Nz) as E.
    unfold to_frame in Hx |- *. rewrite E in Hx, Hy |- *. simpl in Hx |- *.
    destruct Hy as [<- | Hy]; [destruct (through m z); left; reflexivity |].
    destruct (through m z) eqn:Tz.
    + right. destruct Hx as [<- | Hx].
      * exfalso. pose proof (chain_suffix m (up_of m z) y T (found_up m z T Fz) Hy) as [p Ep].
        assert (Hz : In z (chain m (up_of m z))).
        { rewrite Ep. apply in_or_app. right. exact Hxy. }
        pose proof (up_not_within m z T Fz Nz) as Uw. apply within_iff in Hz. rewrite Hz in Uw. discriminate.
      * apply (IH x y Hx Hy Hxy).
    + destruct Hx as [<- | []]. exfalso. pose proof (chain_suffix m (up_of m z) y T (found_up m z T Fz) Hy) as [p Ep].
      assert (Hz : In z (chain m (up_of m z))) by (rewrite Ep; apply in_or_app; right; exact Hxy).
      pose proof (up_not_within m z T Fz Nz) as Uw. apply within_iff in Hz. rewrite Hz in Uw. discriminate.
Qed.

(* Two groups around one are one inside the other. *)
Lemma comparable_within m x a b :
  tree m -> found m x -> within m x a = true -> within m x b = true -> within m a b = true \/ within m b a = true.
Proof.
  intros T F Ha Hb. apply within_iff in Ha, Hb.
  destruct (chain_suffix m x a T F Ha) as [p Ep]. destruct (chain_suffix m x b T F Hb) as [q Eq].
  rewrite Ep in Eq. destruct (app_eq_app _ _ _ _ Eq) as [r [[E1 E2] | [E1 E2]]].
  - right. apply within_iff. rewrite E2. apply in_or_app. right. apply chain_head.
  - left. apply within_iff. rewrite E2. apply in_or_app. right. apply chain_head.
Qed.

(* A group strictly inside another has an ancestor right under it. *)
Lemma child_on_chain m a F :
  tree m -> found m a -> within m a F = true -> a <> F -> exists c, In c (chain m a) /\ found m c /\ c <> [] /\ up_of m c = F.
Proof.
  intros T Fa. pattern a. apply (tree_ind m); try assumption.
  - intros W N. apply within_iff in W. rewrite chain_root in W by assumption. destruct W as [E | []]. contradiction.
  - intros y Fy Ny IH W N. rewrite (within_step m y F T Fy Ny) in W. apply orb_true_iff in W as [W | W].
    + apply same_path_true in W. exfalso. apply N. symmetry. exact W.
    + destruct (list_eq_dec Nat.eq_dec (up_of m y) F) as [E | E].
      * exists y. split; [apply chain_head | split; [exact Fy | split; [exact Ny | exact E]]].
      * destruct (IH W E) as (c & Hc & Rest). exists c. split; [rewrite (chain_cons m y T Fy Ny); right; exact Hc | exact Rest].
Qed.

(* What a dropped trial gives back is outside every group that holds
   neither the trial nor anything inside it. *)
Lemma back_not_within m g w res a x :
  let m1 := ended m g w res in
  wf improve m -> wf improve m1 -> found m g -> g <> [] -> kind_of m g = Trial ->
  found m a -> within m g a = false -> within m a g = false ->
  found m1 x -> within m1 x (up_of m g) = true -> within m1 x a = false.
Proof.
  intros m1 W W1 Fg Ng Kg Fa Oga Oag Fx Wx.
  pose proof W as (T & N & _ & _ & Th & _ & _ & _ & _ & _ & _ & _ & A & _).
  pose proof W1 as (T1 & N1 & _).
  assert (Fu : found m (up_of m g)) by (apply found_up; assumption).
  assert (Ou : within m (up_of m g) g = false) by (apply up_not_within; assumption).
  assert (Wd : forall y, found m y -> within m y g = false -> forall b, within m1 y b = within m y b)
    by (intros y Fy Oy b; unfold within; subst m1; rewrite chain_drop by assumption; reflexivity).
  apply not_true_iff_false. intro Wa.
  destruct (comparable_within m1 x (up_of m g) a T1 Fx Wx Wa) as [C | C].
  - (* the frame inside [a]: so is the trial *)
    rewrite (Wd (up_of m g) Fu Ou a) in C. apply not_true_iff_false in Oga. apply Oga.
    rewrite (within_step m g a T Fg Ng). apply orb_true_iff. right. exact C.
  - (* [a] inside the frame, where the trial is all there is *)
    rewrite (Wd a Fa Oag (up_of m g)) in C.
    destruct (list_eq_dec Nat.eq_dec a (up_of m g)) as [Ea | Na].
    + apply not_true_iff_false in Oga. apply Oga. rewrite Ea. rewrite (within_step m g _ T Fg Ng). apply orb_true_iff. right. apply within_refl.
    + destruct (child_on_chain m a (up_of m g) T Fa C Na) as (c & Hc & Fc & Nc & Uc).
      assert (Tg : through m g = true) by (unfold through; rewrite Kg; reflexivity).
      destruct (trial_frame m g W Fg Ng Kg) as [_ Only].
      assert (Ec : c = g).
      { apply Only; [exact Fc | exact Nc | exact Uc |]. intro E.
        pose proof (up_not_within m c T Fc Nc) as Uw. rewrite Uc, <- E, within_refl in Uw. discriminate. }
      subst c. apply not_true_iff_false in Oag. apply Oag. apply within_iff. exact Hc.
Qed.

(* A dropped group with something to give back is a trial. *)
Lemma back_trial m g : asides_live m -> back_of m g <> Saved [] [] [] [] [] -> kind_of m g = Trial.
Proof.
  intros [Al _] B. unfold back_of in B. destruct (List.find (fun e => same_path (trial_of e) g) (aside m)) as [e |] eqn:E; [| contradiction].
  apply find_some in E as [He Ee]. apply same_path_true in Ee. destruct (Al e He) as (h & Eh & Kh).
  unfold kind_of. rewrite <- Ee, Eh. exact Kh.
Qed.

Lemma drop_absorbs_drop m g1 g2 w1 w1' w2 r1 r2 :
  let m2 := ended m g2 w2 r2 in
  wf improve m -> wf improve m2 -> gives_back_inside m ->
  found m g1 -> found m g2 -> g1 <> [] -> within m g2 g1 = true -> g2 <> g1 ->
  (forall q, kind_of m g2 <> Block q) ->
  alike (ended m2 g1 w1 r1) (ended m g1 w1' r1).
Proof.
  intros m2 W W2' I F1 F2 N1 In21 Ne Kb.
  destruct W as (T & N & _ & _ & _ & Wp & _ & Wl & _ & G & Ao & Al & A & _).
  destruct W2' as (T2 & N2 & _ & _ & _ & Wp2 & _ & Wl2 & _ & G2 & _ & Al2 & A2 & _).
  assert (Out12 : within m g1 g2 = false).
  { apply not_true_iff_false. intro W. apply Ne. apply (within_antisym m g2 g1 T F2 In21 W). }
  assert (Up2 : within m (up_of m g2) g1 = true) by (apply within_up_of; assumption).
  assert (Up1 : within m (up_of m g1) g2 = false).
  { apply not_true_iff_false. intro W. apply not_true_iff_false in Out12. apply Out12.
    rewrite (within_step m g1 g2 T F1 N1). apply orb_true_iff. right. assumption. }
  assert (W2 : forall x, found m x -> within m x g2 = false -> within m2 x g1 = within m x g1)
    by (intros x Fx Ox; unfold within; subst m2; rewrite chain_drop by assumption; reflexivity).
  assert (Wg : forall x, found m x -> within m x g2 = true -> within m x g1 = true)
    by (intros x Fx Wx; apply (within_trans m x g2 g1 T Fx Wx In21)).
  assert (Fup2 : found m (up_of m g2)) by (apply found_up; assumption).
  assert (N2' : g2 <> []) by (intro E; subst g2; apply Ne; apply within_iff in In21; rewrite chain_root in In21 by assumption;
                              destruct In21 as [E | []]; congruence).
  assert (Out2 : within m (up_of m g2) g2 = false) by (apply up_not_within; assumption).
  (* what the drop of g2 gives back is inside g1, and is not g1 *)
  pose proof (back_inside m g2 w2 r2 A I) as (Bg & Bt & Bw & Bi & Bx). cbv zeta in Bg, Bt, Bw, Bi, Bx. fold m2 in Bg, Bt, Bw, Bi, Bx.
  assert (In1 : forall x, found m2 x -> within m2 x (up_of m g2) = true -> within m2 x g1 = true)
    by (intros x Fx Wx; apply (back_within m g2 w2 r2 g1 x T2 Fx A N2 T Fup2 Out2 Up2 Wx)).
  assert (Not1 : forall x, found m2 x -> within m2 x (up_of m g2) = true -> x <> up_of m g2 -> x <> g1).
  { intros x Fx Wx Nx Ex. subst x. apply Nx. symmetry.
    assert (Fu2 : found m2 (up_of m g2)).
    { unfold found. subst m2. rewrite (find_group_drop m g2 w2 r2 _ A N2 Fup2 Out2). exact Fup2. }
    apply (within_antisym m2 (up_of m g2) g1 T2 Fu2); [| exact Wx].
    subst m2. unfold within. rewrite chain_drop by assumption. exact Up2. }
  destruct (drop_fields m g2 w2 r2 A) as (Et2 & Eg2 & Ew2 & Ei2 & Ex2 & Ev2). fold m2 in Et2, Eg2, Ew2, Ei2, Ex2, Ev2.
  destruct (drop_fields m2 g1 w1 r1 A2) as (Dt2 & Dg2 & Dw2 & Di2 & Dx2 & Dv2).
  destruct (drop_fields m g1 w1' r1 A) as (Dt & Dg & Dw & Di & Dx & Dv).
  assert (Bk : back_of m2 g1 = back_of m g1).
  { unfold back_of. rewrite Ex2, find_app, find_none_intro.
    - rewrite find_filter_keep_in; [reflexivity |]. intros e He Ee. apply same_path_true in Ee. unfold notin. rewrite Ee, Out12. reflexivity.
    - intros e He. destruct (same_path (trial_of e) g1) eqn:Ee; [| reflexivity]. apply same_path_true in Ee. exfalso.
      destruct (Bx e He) as [Wx Nx]. destruct (proj1 Al2 e) as (h & Eh & _); [rewrite Ex2; apply in_or_app; left; exact He |].
      apply (Not1 (trial_of e)); [unfold found; rewrite Eh; discriminate | exact Wx | exact Nx | exact Ee]. }
  unfold alike. rewrite Dt2, Dg2, Dw2, Di2, Dx2, Dv2, Dt, Dg, Dw, Di, Dx, Dv, Bk.
  rewrite Et2, Eg2, Ew2, Ei2, Ex2.
  assert (Keep : forall x, found m x -> notin m g2 x && notin m2 g1 x = notin m g1 x).
  { intros x Fx. unfold notin. destruct (within m x g2) eqn:Wx; simpl.
    - rewrite (Wg x Fx Wx). reflexivity.
    - rewrite (W2 x Fx Wx). reflexivity. }
  assert (Gone : forall x, found m2 x -> within m2 x (up_of m g2) = true -> notin m2 g1 x = false)
    by (intros x Fx Wx; unfold notin; rewrite (In1 x Fx Wx); reflexivity).
  split; [| split; [| split; [| split; [| split]]]].
  - apply perm_up_to. apply Permutation_app; [| apply Permutation_app_head].
    + assert (Ew : woken (unwaited (back_waiters (back_of m g2) ++
                                    filter (fun e => same_path (fst (fst e)) g2 || notin m g2 (group_of (snd e))) (awaiting m)) g2)
                         g1 r1 None = woken (awaiting m) g1 r1 None).
      { unfold woken, unwaited. rewrite filter_app, find_app, find_none_intro.
        - rewrite filter_filter_and, find_filter_keep_in; [reflexivity |].
          intros e He Ek. apply same_path_true in Ek. apply andb_true_iff. split.
          + apply orb_true_iff. right. unfold notin. rewrite (waiter_up m e g1 Wp He Ek F1), Up1. reflexivity.
          + rewrite Ek. apply negb_true_iff. destruct (same_path g1 g2) eqn:E; [apply same_path_true in E; congruence | reflexivity].
        - intros e He. apply filter_In in He as [He _]. destruct (same_path (fst (fst e)) g1) eqn:Ee; [| reflexivity].
          apply same_path_true in Ee. exfalso. destruct (Bw e He) as [[Wx Nx] _].
          assert (Fx : found m2 (fst (fst e))).
          { apply Wl2. rewrite Ew2. unfold unwaited. apply filter_In. split; [apply in_or_app; left; exact He |].
            rewrite (back_fresh m g2 A e He). reflexivity. }
          apply (Not1 _ Fx Wx Nx Ee). }
      rewrite Ew. apply Permutation_refl.
    + rewrite !filter_app. rewrite (filter_none_in _ (woken (awaiting m) g2 r2 None)), (filter_none_in _ (back_tasks (back_of m g2))).
      * simpl. rewrite filter_filter_and. rewrite (filter_ext_in _ (fun t => notin m g1 (group_of t))); [apply Permutation_refl |].
        intros x Hx. apply Keep. apply (tasks_found m x G). assumption.
      * intros x Hx. apply Gone; [apply (tasks_found m2 x G2); rewrite Et2; apply in_or_app; right; apply in_or_app; left; exact Hx | apply Bt, Hx].
      * intros x Hx. unfold notin. rewrite (woken_group m g2 _ _ x Wp Hx F2). rewrite W2 by assumption. rewrite Up2. reflexivity.
  - apply up_to_app; [apply up_to_refl, group_alike_refl |].
    rewrite filter_app, (filter_none_in _ (back_groups (back_of m g2))), app_nil_l, filter_filter_and.
    + rewrite (filter_ext_in _ (fun h => notin m g1 (gid h))); [apply up_to_refl, group_alike_refl |].
      intros x Hx. apply Keep. apply found_iff. exists x. split; [assumption | reflexivity].
    + intros h Hh. apply Gone; [apply found_iff; exists h; split; [rewrite Eg2; apply in_or_app; left; exact Hh | reflexivity] |
                                apply (proj1 (Bg h Hh))].
  - unfold unwaited. rewrite !filter_app. apply up_to_app; [apply up_to_refl; reflexivity |].
    rewrite !filter_filter_and. rewrite filter_none_in.
    2: { intros e He. destruct (Bw e He) as [[Wx Nx] Wy].
      assert (Ina : In e (awaiting m2)).
      { rewrite Ew2. unfold unwaited. apply filter_In. split; [apply in_or_app; left; exact He |]. rewrite (back_fresh m g2 A e He). reflexivity. }
      assert (Fx : found m2 (fst (fst e))) by (apply Wl2, Ina).
      assert (Fy : found m2 (group_of (snd e))) by (apply (waiter_found m2 e T2 Wl2 Wp2 Ina)).
      destruct (same_path (fst (fst e)) g1) eqn:K1.
      - apply same_path_true in K1. exfalso. apply (Not1 _ Fx Wx Nx K1).
      - simpl. rewrite (Gone _ Fy Wy). apply andb_false_r. }
    simpl.
    match goal with |- up_to eq (filter ?p (awaiting m)) (filter ?q (awaiting m)) =>
      replace (filter q (awaiting m)) with (filter p (awaiting m)); [apply up_to_refl; reflexivity | apply filter_ext_in] end.
    intros e He. assert (Fx : found m (group_of (snd e))) by (apply waiter_found; assumption).
    destruct (same_path (fst (fst e)) g1) eqn:K1; [simpl; rewrite !andb_false_r; reflexivity |].
    destruct (same_path (fst (fst e)) g2) eqn:K2; simpl.
    + apply same_path_true in K2. unfold notin. rewrite (waiter_up m e g2 Wp He K2 F2), Up2. reflexivity.
    + rewrite !andb_true_r. apply Keep. assumption.
  - apply up_to_app; [apply up_to_refl; reflexivity |].
    rewrite filter_app, filter_none_in, app_nil_l, filter_filter_and.
    + match goal with |- up_to eq (filter ?p (items m)) (filter ?q (items m)) =>
        replace (filter q (items m)) with (filter p (items m)); [apply up_to_refl; reflexivity | apply filter_ext_in] end.
      intros e He. apply Keep. destruct G as [_ Gi]. apply (Gi e He).
    + intros e He. apply Gone; [| apply (proj1 (Bi e He))].
      destruct G2 as [_ Gi2]. apply (Gi2 e). rewrite Ei2. apply in_or_app. left. exact He.
  - apply up_to_app; [apply up_to_refl, aside_alike_refl |].
    rewrite filter_app, filter_none_in, app_nil_l, filter_filter_and.
    + match goal with |- up_to aside_alike (filter ?p (aside m)) (filter ?q (aside m)) =>
        replace (filter q (aside m)) with (filter p (aside m)); [apply up_to_refl, aside_alike_refl | apply filter_ext_in] end.
      intros e He. apply Keep. destruct (proj1 Al e He) as (h & Eh & _). unfold found. rewrite Eh. discriminate.
    + intros e He. apply Gone; [| apply (proj1 (Bx e He))].
      destruct (proj1 Al2 e) as (h & Eh & _); [rewrite Ex2; apply in_or_app; left; exact He |]. unfold found. rewrite Eh. discriminate.
  - unfold dropped_verdicts. subst m2. rewrite kind_of_drop by assumption. rewrite Ev2. unfold dropped_verdicts.
    destruct (kind_of m g2) eqn:K; try (apply up_to_refl; reflexivity). exfalso. apply (Kb q). reflexivity.
Qed.

Lemma judged_none_layer m g c : consistent m -> judged m g c = None -> find (layer_of m g) c = None.
Proof.
  intros C H. pose proof (judged_join m g c C) as J. rewrite H in J. apply join_all_nil in J.
  destruct (find (layer_of m g) c) as [o |] eqn:E; [| reflexivity]. exfalso.
  assert (In o (on_groups m (upto_round m (chain m g)) c)) by (apply in_on_groups; exists g; split; [apply upto_round_head | assumption]).
  rewrite J in H0. contradiction.
Qed.

Lemma upto_round_grown m m' g : grown m m' g -> upto_round m' (chain m' g) = upto_round m (chain m g).
Proof.
  intro Gr. pose proof Gr as (_ & _ & _ & _ & Ck & _). rewrite (grown_chain m m' g Gr).
  apply upto_round_kinds_in. intros y Hy. apply (proj2 (Ck y Hy)).
Qed.

(* A tell refused stays refused where what it reads only grew. *)
Lemma told_none_grown m m' g c v :
  consistent m -> consistent m' -> grown m m' g -> told_decision m g c v = None -> told_decision m' g c v = None.
Proof.
  intros C C' Gr H. pose proof Gr as (_ & _ & _ & _ & _ & L & _).
  unfold Respect.told_decision in *. fold (judged m g c) in H. fold (judged m' g c).
  destruct (judged m g c) as [w |] eqn:Hw.
  - destruct (judged_grows m m' g c w C C' (upto_round_grown m m' g Gr)) as [w' [Hw' U]];
      [intros x v0 Hx; apply L; apply (upto_round_within m _ x Hx) | exact Hw |]. rewrite Hw'.
    destruct (improve c w v) as [y |] eqn:Ey.
    + simpl in H. destruct (find (layer_of m g) c) as [o |] eqn:Eo; [| discriminate].
      destruct (improve c o v) as [z |] eqn:Ez; [destruct (Nat.eqb z o); discriminate |].
      destruct (L g c o (chain_head m g) Eo) as [o' [Eo' Uo]]. rewrite Eo'.
      destruct (improve c w' v); simpl; [rewrite (join_none_up c o v o' Ez Uo); reflexivity | reflexivity].
    + rewrite (join_none_up c w v w' Ey U). reflexivity.
  - simpl in H. rewrite (judged_none_layer m g c C Hw) in H. discriminate.
Qed.

Lemma resolve_drop_group m t e g why : resolve m t e = Drop g why -> g = attempt_of m (group_of t).
Proof.
  destruct e; simpl; intro H; try discriminate.
  - destruct (told_decision m (group_of t) c v) as [[] |]; inversion H; reflexivity.
  - destruct (keeps_round m g0 r p); discriminate.
  - inversion H; reflexivity.
Qed.

Lemma attempt_of_grown m m' g : grown m m' g -> attempt_of m' g = attempt_of m g.
Proof.
  intro Gr. pose proof Gr as (_ & _ & _ & _ & Ck & _). apply attempt_of_same; [apply (grown_chain m m' g Gr) |].
  intros x Hx. apply (proj2 (Ck x Hx)).
Qed.

Lemma resolve_drop_grown m m' t e g why :
  consistent m -> consistent m' -> grown m m' (group_of t) -> resolve m t e = Drop g why -> resolve m' t e = Drop g why.
Proof.
  intros C C' Gr H. destruct e; simpl in *; try discriminate; rewrite ?(attempt_of_grown m m' _ Gr).
  - destruct (told_decision m (group_of t) c v) as [[] |] eqn:E; try discriminate.
    rewrite (told_none_grown m m' (group_of t) c v C C' Gr E). assumption.
  - destruct (keeps_round m g0 r p); discriminate.
  - assumption.
Qed.

Lemma resolve_not_leave m t e g why : resolve m t e = Drop g why -> forall b r, e <> eLeave b r.
Proof. intros H b r ->. discriminate. Qed.

(* ------------------------------------------------------------ the attempt a conflict fails *)

Lemma root_in_chain m x : tree m -> found m x -> In [] (chain m x).
Proof.
  intros T. revert x. apply (tree_ind m); [exact T | rewrite chain_root by exact T; left; reflexivity |].
  intros y Fy Ny IH. rewrite (chain_cons m y T Fy Ny). right. exact IH.
Qed.

Lemma attempt_of_cons m g :
  tree m -> kind_of m [] = Root -> found m g -> g <> [] ->
  attempt_of m g = match kind_of m g with Round _ _ _ _ => attempt_of m (up_of m g) | _ => g end.
Proof.
  intros T R F N. unfold attempt_of at 1. rewrite (chain_cons m g T F N). simpl.
  destruct (kind_of m g); try reflexivity. unfold attempt_of.
  destruct (filter _ (chain m (up_of m g))) eqn:E; [| reflexivity]. exfalso.
  assert (H : In [] (filter (fun x => match kind_of m x with Round _ _ _ _ => false | _ => true end) (chain m (up_of m g)))).
  { apply filter_In. split; [apply root_in_chain; [exact T | apply found_up; assumption] | rewrite R; reflexivity]. }
  rewrite E in H. contradiction.
Qed.

(* The attempt around [g]: the innermost group on its way out that is not
   a round, never Root for a group a task runs in. *)
Lemma attempt_of_props m g :
  tree m -> sees m -> found m g ->
  within m g (attempt_of m g) = true /\ found m (attempt_of m g) /\ no_round (kind_of m (attempt_of m g)) /\
  (g <> [] -> attempt_of m g <> []) /\
  (forall x, within m g x = true -> no_round (kind_of m x) -> within m (attempt_of m g) x = true).
Proof.
  intros T P. revert g. apply (tree_ind m); [exact T | |].
  - unfold attempt_of. rewrite chain_root by exact T. simpl. rewrite (sees_root m P). simpl.
    split; [apply within_refl | split; [unfold found; destruct T as (Fr & _); exact Fr | split; [rewrite (sees_root m P); exact I | split; [tauto |]]]].
    intros x Wx _. exact Wx.
  - intros y Fy Ny (IW & IF & IK & IN & IL). rewrite (attempt_of_cons m y T (sees_root m P) Fy Ny).
    destruct (kind_of m y) eqn:Ky.
    6: { split; [rewrite (within_step m y _ T Fy Ny); apply orb_true_iff; right; exact IW | split; [exact IF | split; [exact IK | split]]].
         - intros _. apply IN. intro Uy. destruct (find_group m y) as [h |] eqn:Ey; [| contradiction].
           pose proof Ey as Ey'. apply find_group_some in Ey' as [Hin Gh].
           destruct (sees_under m P h Hin ltac:(rewrite Gh; exact Ny) ltac:(unfold up_of in Uy; rewrite Ey in Uy; exact Uy)) as [q0 Kq].
           unfold kind_of in Ky. rewrite Ey, Kq in Ky. discriminate.
         - intros z Wx Kx. rewrite (within_step m y z T Fy Ny) in Wx. apply orb_true_iff in Wx as [E | Wx]; [| apply IL; assumption].
           apply same_path_true in E. subst z. rewrite Ky in Kx. contradiction. }
    all: split; [apply within_refl | split; [exact Fy | split; [rewrite Ky; exact I | split; [intros _; exact Ny | intros z Wx _; exact Wx]]]].
Qed.

(* ------------------------------------------------------------ a round kept *)

(* The cases with a round kept as its rule answers are taken here as
   given: DiamondRounds.v shows them for every rule, and where no question
   assumes anything of itself no round is ever kept (Closing.v). *)
Section Kept.

(* A drop meets a round kept inside it: the drop alone. *)
Hypothesis meet_absorb_kept : forall m i t j u e1 e2 why g2 r2 p2 v2,
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Drop (attempt_of m (group_of t)) why -> resolve m u e2 = Kept g2 r2 p2 v2 ->
  within m (group_of u) (attempt_of m (group_of t)) = true ->
  meet (do_edit m i (Drop (attempt_of m (group_of t)) why)) (do_edit m j (Kept g2 r2 p2 v2)).

(* A drop of the attempt around a task meets a step inside it: the drop
   alone. *)
Lemma meet_absorb m i t j u e1 e2 why E2 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Drop (attempt_of m (group_of t)) why -> resolve m u e2 = E2 ->
  within m (group_of u) (attempt_of m (group_of t)) = true ->
  meet (do_edit m i (Drop (attempt_of m (group_of t)) why)) (do_edit m j E2).
Proof.
  intros R Ne Hi Hj D1 D2 R1 R2 In_.
  destruct (ctx m R) as (W & P & X).
  pose proof W as (T & N & O & _ & _ & Wp & Wo & Wl & _ & G & Xo & _ & Fr & _ & _ & _ & C).
  pose proof X as (X1 & X2 & X3 & X5). pose proof (reached_shaped improve final whole cells_of shape_of rule declare m R) as (_ & _ & X4).
  assert (Ft : found m (group_of t)) by (apply (tasks_found m t G); eapply nth_error_In; eassumption).
  assert (Fu : found m (group_of u)) by (apply (tasks_found m u G); eapply nth_error_In; eassumption).
  assert (Nt : group_of t <> []) by (apply X1; eapply nth_error_In; eassumption).
  set (A := attempt_of m (group_of t)) in *.
  destruct (attempt_of_props m (group_of t) T P Ft) as (WA & FA & KA & NA & LA). fold A in WA, FA, KA, NA, LA.
  specialize (NA Nt).
  set (m1 := do_edit m i (Drop A why)). set (m2 := do_edit m j E2).
  assert (Rm2 : reached m2) by (apply (reached_edit m j u e2); assumption).
  destruct (ctx m2 Rm2) as (W2 & P2 & _). assert (N2 : names_once m2) by apply W2. assert (T2 : tree m2) by apply W2.
  destruct E2 as [ts gn k ng nw ni | g2 why2 | g2 b r | g2 r2 p2 v2].
  - pose proof (resolve_simple m j u e2 ts gn k ng nw ni P X Hj D2 R2 N2) as Sf.
    pose proof (simple_fresh m u ts gn k ng nw ni Sf) as Fr2.
    destruct (nth_replace_other m j i ts t (not_eq_sym Ne) Hi) as [i2 Hi2]. change (tasks (replace m j ts)) with (tasks m2) in Hi2.
    assert (Gr : grown m m2 (group_of t)) by (apply grown_simple; try assumption; first [exact (sees_reads _ P) | exact (sees_reads _ P2) | apply W2 | apply Sf]).
    assert (D12 : decide m2 i2 t = Some e1).
    { apply (decide_grown m m2 i i2 t e1 Gr); [| assumption]. intros b r E. exfalso. apply (resolve_not_leave m t e1 _ why R1 b r E). }
    exists m1, (do_edit m2 i2 (Drop A why)). split; [left; reflexivity |]. split.
    + right. apply (step_from m2 i2 t e1); try assumption. apply (resolve_drop_grown m m2 t e1 _ why C ltac:(apply W2) Gr R1).
    + apply (proj1 (proj2 (alike_equiv whole cells_of shape_of rule declare))). subst m1 m2. simpl.
      apply (drop_absorbs_simple m j u); first [assumption | apply W].
  - pose proof (resolve_drop_group m u e2 g2 why2 R2) as Eg2.
    destruct (attempt_of_props m (group_of u) T P Fu) as (WA' & FA' & KA' & _ & _). rewrite <- Eg2 in WA', FA', KA'.
    assert (In' : within m g2 A = true) by (rewrite Eg2; destruct (attempt_of_props m (group_of u) T P Fu) as (_ & _ & _ & _ & LU); apply LU; [exact In_ | exact KA]).
    destruct (list_eq_dec Nat.eq_dec g2 A) as [Eg | Neg].
    + exists m1, m2. split; [left; reflexivity |]. split; [left; reflexivity |]. subst m1 m2. simpl. rewrite Eg.
      apply drop_alike; [apply (machines_alike_refl whole cells_of shape_of rule declare); assumption | repeat split; assumption |].
      split; discriminate.
    + assert (Out : within m (group_of t) g2 = false).
      { apply not_true_iff_false. intro Wt. apply Neg. apply (within_antisym m _ _ T FA' In'). apply (LA g2 Wt KA'). }
      assert (Xp : asides_fresh m) by apply W.
      assert (Ht2 : In t (tasks m2)).
      { subst m2. simpl. rewrite (proj1 (drop_fields m g2 (Some why2) (Refused taken_back) Xp)). apply in_or_app. right. apply in_or_app. right.
        apply filter_In. split; [eapply nth_error_In; eassumption | unfold notin; rewrite Out; reflexivity]. }
      apply In_nth_error in Ht2 as [i2 Hi2].
      assert (Gr : grown m m2 (group_of t))
        by (apply grown_drop; first [assumption | exact (sees_reads _ P) | exact (sees_reads _ P2) | exact (sees_makers _ P) | apply W | apply W2]).
      assert (D12 : decide m2 i2 t = Some e1).
      { apply (decide_grown m m2 i i2 t e1 Gr); [| assumption]. intros b r E. exfalso. apply (resolve_not_leave m t e1 _ why R1 b r E). }
      exists m1, (do_edit m2 i2 (Drop A why)). split; [left; reflexivity |]. split.
      * right. apply (step_from m2 i2 t e1); try assumption. apply (resolve_drop_grown m m2 t e1 _ why C ltac:(apply W2) Gr R1).
      * apply (proj1 (proj2 (alike_equiv whole cells_of shape_of rule declare))). subst m1 m2. simpl.
        apply drop_absorbs_drop; try first [assumption | apply (reached_gives_back_inside improve final whole cells_of shape_of rule declare m R)].
        intros q Kq. unfold kind_of in Kq. destruct (find_group m g2) as [hu |] eqn:Eu; [| discriminate].
        pose proof Eu as Eu'. apply find_group_some in Eu' as [Inu Gu].
        assert (Uu : up_of m g2 = []) by (unfold up_of; rewrite Eu; apply (X4 hu q Inu Kq)).
        pose proof (within_up_of m g2 A T FA' In' Neg) as Wr. rewrite Uu in Wr.
        apply within_iff in Wr. rewrite chain_root in Wr by assumption. destruct Wr as [E | []]. apply NA. symmetry. assumption.
  - exfalso. destruct e2; simpl in R2; try discriminate.
    + destruct (told_decision m (group_of u) c v) as [[] |]; discriminate.
    + destruct (keeps_round _ _ _ _); discriminate.
    + injection R2 as <- <- <-. destruct (decide_leave m j u b0 r0 D2) as [rest [Es Ba]].
      assert (Hu : In u (tasks m)) by (eapply nth_error_In; eassumption).
      pose proof (X2 u b0 rest Hu Es) as Er. subst rest. destruct (Ba eq_refl) as [Ba' Uu].
      apply block_alone_iff in Ba' as [Bt _].
      assert (Eg : A = group_of u).
      { apply within_iff in In_. destruct (list_eq_dec Nat.eq_dec (group_of u) []) as [Z | Z]; [apply X1 in Hu; contradiction |].
        rewrite (chain_cons m _ T Fu Z), Uu, chain_root in In_ by assumption. destruct In_ as [E | [E | []]]; [symmetry; assumption | exfalso; apply NA; symmetry; assumption]. }
      assert (Ht : In t (without j (tasks m))) by (apply (in_without (tasks m) j i); [congruence | assumption]).
      pose proof (Bt t Ht) as B. rewrite <- Eg, WA in B. discriminate.
  - apply (meet_absorb_kept m i t j u e1 e2 why g2 r2 p2 v2); assumption.
Qed.

(* ------------------------------------------------------------ a drop beside a simple step *)

Lemma filter_map_swap {A B} (p : B -> bool) (f : A -> B) l : filter p (map f l) = map f (filter (fun x => p (f x)) l).
Proof. induction l as [| x l IH]; simpl; [reflexivity |]. destruct (p (f x)); simpl; rewrite IH; reflexivity. Qed.

Lemma filter_comm2 {A} (p q : A -> bool) l : filter p (filter q l) = filter q (filter p l).
Proof. induction l as [| x l IH]; simpl; [reflexivity |]. destruct (p x) eqn:Ep, (q x) eqn:Eq; simpl; rewrite ?Ep, ?Eq, IH; reflexivity. Qed.

Lemma perm_up_to_alike (l l' : list group) : Permutation l l' -> up_to group_alike l l'.
Proof. intro P. exists l'. split; [exact P |]. apply forall2_refl_in. intros; apply group_alike_refl. Qed.

Lemma filter_keep_one {A} (p : A -> bool) l i x :
  nth_error l i = Some x -> p x = true -> Permutation (filter p l) (x :: filter p (without i l)).
Proof.
  intros H Px. eapply Permutation_trans; [apply Permutation_filter, (without_perm l i x H) |]. simpl. rewrite Px. apply Permutation_refl.
Qed.

(* A drop of a group, and a simple step of a task outside it. *)
Lemma drop_simple_alike m i t ts gn k ng nw ni g w res i2 :
  let m1 := do_edit m i (Simple ts gn k ng nw ni) in
  let m2 := ended m g w res in
  asides_fresh m -> asides_live m -> names_once m -> names_once m2 -> tree m -> tree m1 -> in_groups m -> waiters_live m ->
  waiter_in_parent m ->
  nth_error (tasks m) i = Some t -> simple_from m t ts gn k ng nw ni -> found m g -> within m (group_of t) g = false ->
  nth_error (tasks m2) i2 = Some t ->
  alike (ended m1 g w res) (do_edit m2 i2 (Simple ts gn k ng nw ni)).
Proof.
  intros m1 m2 A Al N N2 T T1 G Wl Wp Hi Sf Fg Out Hi2.
  pose proof (simple_fresh m t ts gn k ng nw ni Sf) as Fr.
  destruct Sf as (Sts & Sng & Snw & Sk & _ & _ & _ & Sni).
  assert (Ft : found m (group_of t)) by (apply (tasks_found m t G); eapply nth_error_In; eassumption).
  assert (W1 : forall x, found m x -> within m1 x g = within m x g) by (intros; subst m1; apply within_simple; assumption).
  assert (Wn : forall h, ng = [h] -> within m1 (gid h) g = false).
  { intros h E. subst ng. destruct Sng as [E' | [h' [E' [Hu Fh]]]]; [discriminate |]. injection E' as <-.
    subst m1. rewrite within_new; try assumption; [| rewrite Hu; assumption].
    rewrite Hu, Out, (not_found_ne m g (gid h) Fg Fh). reflexivity. }
  assert (Kw : forall e, In e nw -> same_path (fst (fst e)) g = false).
  { intros e He. destruct (Snw e He) as [_ [h [Eh Ek]]]. rewrite Ek. subst ng.
    destruct Sng as [E' | [h' [E' [_ Fh]]]]; [discriminate |]. injection E' as <-.
    rewrite same_path_sym. apply (not_found_ne m g (gid h) Fg Fh). }
  assert (A1 : asides_fresh m1) by exact A.
  destruct (drop_fields m1 g w res A1) as (Dt1 & Dg1 & Dw1 & Di1 & Dx1 & Dv1).
  destruct (drop_fields m g w res A) as (Dt & Dg & Dw & Di & Dx & Dv). fold m2 in Dt, Dg, Dw, Di, Dx, Dv.
  change (back_of m1 g) with (back_of m g) in Dt1, Dg1, Dw1, Di1, Dx1.
  set (B := back_of m g) in *.
  (* the group a simple step changes is none given back *)
  assert (Bn : forall h, In h (back_groups B) -> at_name gn k h = h).
  { intros h Hh. unfold at_name. destruct Sk as [-> | ->]; [destruct (same_path _ _); reflexivity |].
    destruct (same_path (gid h) (group_of t)) eqn:E; [| reflexivity]. apply same_path_true in E. exfalso.
    unfold names_once in N2. rewrite Dg, map_app in N2. apply (nodup_app_apart _ _ (group_of t) N2).
    - rewrite <- E. apply in_map, Hh.
    - destruct (find_group m (group_of t)) as [ht |] eqn:Et; [| contradiction]. apply find_group_some in Et as [Ht Gt].
      apply in_map_iff. exists ht. split; [exact Gt |]. apply filter_In. split; [exact Ht | unfold notin; rewrite Gt, Out; reflexivity]. }
  unfold alike. rewrite Dt1, Dg1, Dw1, Di1, Dx1, Dv1. simpl. rewrite Dt, Dg, Dw, Di, Dx, Dv. rewrite Dt in Hi2.
  split; [| split; [| split; [| split; [| split]]]].
  - apply perm_up_to. rewrite woken_app by assumption. rewrite filter_app, (filter_ext_in _ (fun _ => true) ts), filter_true.
    + rewrite (filter_ext_in _ (fun x => notin m g (group_of x)) (without i (tasks m))).
      * set (Wk := woken (awaiting m) g res None) in *.
        assert (Pt : Permutation (Wk ++ back_tasks B ++ filter (fun x => notin m g (group_of x)) (tasks m))
                                 (t :: (Wk ++ back_tasks B ++ filter (fun x => notin m g (group_of x)) (without i (tasks m))))).
        { assert (Pt' : Permutation (filter (fun x => notin m g (group_of x)) (tasks m))
                                    (t :: filter (fun x => notin m g (group_of x)) (without i (tasks m)))).
          { apply filter_keep_one; [assumption | unfold notin; rewrite Out; reflexivity]. }
          eapply Permutation_trans; [apply Permutation_app_head, Permutation_app_head, Pt' |].
          rewrite !app_assoc. apply Permutation_sym, Permutation_middle. }
        rewrite (without_of_perm _ _ i2 t Hi2 Pt). rewrite !app_assoc. apply Permutation_app_tail.
        rewrite <- (app_assoc ts Wk). apply Permutation_app_comm.
      * intros x Hx. unfold notin. rewrite W1; [reflexivity |]. apply (tasks_found m x G).
        apply (Permutation_in _ (Permutation_sym (without_perm (tasks m) i t Hi))). right. assumption.
    + intros x Hx. unfold notin. destruct (Sts x Hx) as [E | [h [Eh E]]]; rewrite E; [rewrite W1, Out by assumption | rewrite Wn by assumption]; reflexivity.
  - rewrite filter_app, (filter_ext_in _ (fun _ => true) ng), filter_true.
    + rewrite !edit_groups_map, map_app, (map_ext_in _ (fun h => h) (back_groups B) Bn), map_id, filter_map_swap.
      rewrite (filter_ext_in _ (fun x => notin m g (gid x))).
      * apply perm_up_to_alike. rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
      * intros x Hx. rewrite at_name_gid. unfold notin. rewrite W1; [reflexivity |]. apply found_iff. exists x. split; [assumption | reflexivity].
    + intros x Hx. unfold notin. destruct Sng as [-> | [h [-> _]]]; [contradiction |]. destruct Hx as [<- | []]. rewrite Wn by reflexivity. reflexivity.
  - unfold unwaited. rewrite !filter_app, (filter_ext_in _ (fun _ => true) nw), filter_true.
    + rewrite (filter_ext_in _ (fun _ => true) nw), filter_true.
      * rewrite (filter_ext_in _ (fun e => same_path (fst (fst e)) g || notin m g (group_of (snd e))) (awaiting m)).
        -- apply perm_up_to. rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
        -- intros e He. unfold notin. rewrite W1; [reflexivity |]. apply waiter_found; assumption.
      * intros e He. rewrite Kw by assumption. reflexivity.
    + intros e He. rewrite Kw by assumption. simpl. destruct (Snw e He) as [Eg _]. unfold notin. rewrite Eg, W1, Out by assumption. reflexivity.
  - rewrite filter_app, (filter_ext_in _ (fun _ => true) ni), filter_true.
    + assert (Ei : forall e : list nat * nat * task, In e (items m) -> notin m1 g (fst (fst e)) = notin m g (fst (fst e))).
      { intros e He. unfold notin. rewrite W1; [reflexivity | destruct G as [_ Gi]; apply (Gi e He)]. }
      rewrite (filter_ext_in _ _ (items m) Ei). apply perm_up_to. rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
    + intros e He. unfold notin. rewrite (proj1 (Sni e He)), W1, Out by assumption. reflexivity.
  - assert (Ex : forall e, In e (aside m) -> notin m1 g (trial_of e) = notin m g (trial_of e)).
    { intros e He. destruct (proj1 Al e He) as (h & Eh & _). unfold notin. rewrite W1; [reflexivity | unfold found; rewrite Eh; discriminate]. }
    change (aside m1) with (aside m). rewrite (filter_ext_in _ _ (aside m) Ex). apply up_to_refl. apply aside_alike_refl.
  - unfold dropped_verdicts. subst m1. rewrite kind_of_simple by assumption. apply up_to_refl. reflexivity.
Qed.

Lemma not_within_chain m x g y : tree m -> found m x -> within m x g = false -> In y (chain m x) -> within m y g = false.
Proof.
  intros T F O Hy. apply not_true_iff_false. intro W. apply not_true_iff_false in O. apply O.
  apply (within_trans m x y g T F); [apply within_iff; assumption | assumption].
Qed.

Lemma told_after_drop m g w res g' c v :
  sees m -> sees (ended m g w res) -> asides_fresh m -> names_once (ended m g w res) -> tree m -> tree (ended m g w res) -> found m g' ->
  within m g' g = false -> told_decision (ended m g w res) g' c v = told_decision m g' c v.
Proof.
  intros P P2 A N2 T T2 F O. apply told_decision_same;
    [apply chain_drop; assumption | intros x Hx; apply kind_of_drop; [assumption | assumption | apply (chain_found m g' x T F Hx) | apply (not_within_chain m g' g x T F O Hx)] |].
  intros x Hx. apply (upto_round_within m) in Hx. unfold layer_of. rewrite (find_group_drop m g w res x A N2); [reflexivity | apply (chain_found m g' x T F Hx) |].
  apply (not_within_chain m g' g x T F O Hx).
Qed.

Lemma in_drop_tasks m g w res t : asides_fresh m -> In t (tasks m) -> within m (group_of t) g = false -> In t (tasks (ended m g w res)).
Proof.
  intros X H O. rewrite (proj1 (drop_fields m g w res X)). apply in_or_app. right. apply in_or_app. right. apply filter_In. split; [assumption |].
  unfold notin. rewrite O. reflexivity.
Qed.

Lemma resolve_simple_not_leave m t e ts gn k ng nw ni : resolve m t e = Simple ts gn k ng nw ni -> forall b r, e <> eLeave b r.
Proof. intros H b r ->. discriminate. Qed.

(* A simple step, and the drop of an attempt the simple step is outside of. *)
Lemma meet_simple_drop m i t j u e1 e2 ts gn k ng nw ni why :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Simple ts gn k ng nw ni -> resolve m u e2 = Drop (attempt_of m (group_of u)) why ->
  within m (group_of t) (attempt_of m (group_of u)) = false ->
  meet (do_edit m i (Simple ts gn k ng nw ni)) (do_edit m j (Drop (attempt_of m (group_of u)) why)).
Proof.
  intros R Ne Hi Hj D1 D2 R1 R2 Out.
  destruct (ctx m R) as (W & P & X).
  pose proof W as (T & N & O & _ & _ & Wp & Wo & Wl & _ & G & Xo & _ & Fr & _ & _ & _ & C).
  set (m1 := do_edit m i (Simple ts gn k ng nw ni)). set (m2 := do_edit m j (Drop (attempt_of m (group_of u)) why)).
  assert (Rm1 : reached m1) by (apply (reached_edit m i t e1); assumption).
  assert (Rm2 : reached m2) by (apply (reached_edit m j u e2); assumption).
  destruct (ctx m1 Rm1) as (W1 & P1 & _). destruct (ctx m2 Rm2) as (W2 & P2 & _).
  assert (N1 : names_once m1) by apply W1. assert (N2 : names_once m2) by apply W2.
  assert (T1 : tree m1) by apply W1. assert (T2 : tree m2) by apply W2.
  pose proof (resolve_simple m i t e1 ts gn k ng nw ni P X Hi D1 R1 N1) as Sf.
  pose proof (simple_fresh m t ts gn k ng nw ni Sf) as Fr1.
  assert (Ft : found m (group_of t)) by (apply (tasks_found m t G); eapply nth_error_In; eassumption).
  assert (Fu : found m (group_of u)) by (apply (tasks_found m u G); eapply nth_error_In; eassumption).
  assert (Xp : asides_fresh m) by apply W.
  destruct (nth_replace_other m i j ts u Ne Hj) as [j1 Hj1]. change (tasks (replace m i ts)) with (tasks m1) in Hj1.
  assert (Ht2 : In t (tasks m2)) by (apply in_drop_tasks; [assumption | eapply nth_error_In; eassumption | assumption]).
  apply In_nth_error in Ht2 as [i2 Hi2].
  pose proof (decide_after_simple m i t j u e2 ts gn k ng nw ni j1 W W1 P P1 Ne Hi Hj Hj1 Sf D2) as D21.
  assert (G1 : grown m m1 (group_of u)) by (apply grown_simple; try assumption; first [exact (sees_reads _ P) | exact (sees_reads _ P1) | apply W1 | apply Sf]).
  assert (R21 : resolve m1 u e2 = Drop (attempt_of m (group_of u)) why) by (apply (resolve_drop_grown m m1 u e2 _ why C ltac:(apply W1) G1 R2)).
  assert (G2 : grown m m2 (group_of t))
    by (apply grown_drop; first [assumption | exact (sees_reads _ P) | exact (sees_reads _ P2) | exact (sees_makers _ P) | apply W | apply W2]).
  assert (D12 : decide m2 i2 t = Some e1).
  { apply (decide_grown m m2 i i2 t e1 G2); [| assumption]. intros b r E. exfalso. apply (resolve_simple_not_leave m t e1 _ _ _ _ _ _ R1 b r E). }
  assert (R12 : resolve m2 t e1 = Simple ts gn k ng nw ni).
  { rewrite <- R1. destruct e1 as [| | c v ts0 | g r p | | | | |]; try reflexivity.
    - unfold resolve. cbv beta iota. rewrite (attempt_of_grown m m2 _ G2).
      assert (Ed : told_decision m2 (group_of t) c v = told_decision m (group_of t) c v); [| rewrite Ed; reflexivity].
      apply told_after_drop; first [assumption | apply W].
    - unfold resolve. rewrite (keeps_round_same m m2 g r p); [reflexivity |].
      destruct (decide_main m i t g r p D1) as [rest St]. rewrite <- (decide_main_group m i t g r p D1).
      apply kind_of_drop; assumption.
    - simpl in R1. discriminate. }
  destruct (attempt_of_props m (group_of u) T P Fu) as (_ & FA & _).
  apply (meet_from m1 m2 (do_edit m1 j1 (Drop (attempt_of m (group_of u)) why)) (do_edit m2 i2 (Simple ts gn k ng nw ni))).
  - apply (step_from m1 j1 u e2); assumption.
  - apply (step_from m2 i2 t e1); assumption.
  - subst m1 m2. simpl. apply (drop_simple_alike m i t); first [assumption | apply W].
Qed.

(* ------------------------------------------------------------ two drops *)

Lemma up_outside m g g' : tree m -> found m g -> g <> [] -> within m g g' = false -> within m (up_of m g) g' = false.
Proof.
  intros T F N O. apply not_true_iff_false. intro W. apply not_true_iff_false in O. apply O.
  rewrite (within_step m g g' T F N). apply orb_true_iff. right. assumption.
Qed.

(* Two drops of groups neither inside the other, in either order. *)
Lemma perm_up_to_aside (l l' : list set_aside) : Permutation l l' -> up_to aside_alike l l'.
Proof. intro P. exists l'. split; [exact P |]. apply forall2_refl_in. intros; apply aside_alike_refl. Qed.

(* What a drop of [g] gives back is outside a group [o] apart from [g]. *)
Lemma back_apart m g w res o x :
  let a := ended m g w res in
  wf improve m -> wf improve a -> found m g -> g <> [] -> found m o ->
  within m g o = false -> within m o g = false ->
  back_of m g <> Saved [] [] [] [] [] -> found a x -> within a x (up_of m g) = true -> within a x o = false.
Proof.
  intros a W Wa Fg Ng Fo Ogo Oog B Fx Wx. pose proof W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Al & _).
  apply (back_not_within m g w res o x W Wa Fg Ng (back_trial m g Al B) Fo Ogo Oog Fx Wx).
Qed.

Lemma drop_drop_alike m g1 g2 w1 w2 r1 r2 :
  let a := ended m g1 w1 r1 in let b := ended m g2 w2 r2 in
  wf improve m -> wf improve a -> wf improve b -> gives_back_inside m ->
  found m g1 -> found m g2 -> g1 <> [] -> g2 <> [] -> within m g1 g2 = false -> within m g2 g1 = false ->
  alike (ended a g2 w2 r2) (ended b g1 w1 r1).
Proof.
  intros a b W Wa Wb I F1 F2 N1 N2 O12 O21.
  pose proof W as (T & N & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _).
  pose proof Wa as (Ta & Na & _ & _ & _ & Wpa & _ & Wla & _ & Ga & _ & Ala & Aa & _).
  pose proof Wb as (Tb & Nb & _ & _ & _ & Wpb & _ & Wlb & _ & Gb & _ & Alb & Ab & _).
  assert (Wa' : forall x, found m x -> within m x g1 = false -> within a x g2 = within m x g2)
    by (intros x Fx Ox; unfold within; subst a; rewrite chain_drop by assumption; reflexivity).
  assert (Wb' : forall x, found m x -> within m x g2 = false -> within b x g1 = within m x g1)
    by (intros x Fx Ox; unfold within; subst b; rewrite chain_drop by assumption; reflexivity).
  assert (Ka : forall x, found m x -> notin m g1 x && notin a g2 x = notin m g1 x && notin m g2 x).
  { intros x Fx. unfold notin. destruct (within m x g1) eqn:E; [reflexivity |]. simpl. rewrite Wa' by assumption. reflexivity. }
  assert (Kb : forall x, found m x -> notin m g2 x && notin b g1 x = notin m g1 x && notin m g2 x).
  { intros x Fx. unfold notin. destruct (within m x g2) eqn:E; [rewrite andb_false_r; reflexivity |]. simpl.
    rewrite Wb' by assumption. rewrite andb_true_r. reflexivity. }
  assert (U12 : within m (up_of m g1) g2 = false) by (apply up_outside; assumption).
  assert (U21 : within m (up_of m g2) g1 = false) by (apply up_outside; assumption).
  assert (Fu1 : found m (up_of m g1)) by (apply found_up; assumption).
  assert (Fu2 : found m (up_of m g2)) by (apply found_up; assumption).
  assert (U11 : within m (up_of m g1) g1 = false) by (apply up_not_within; assumption).
  assert (U22 : within m (up_of m g2) g2 = false) by (apply up_not_within; assumption).
  assert (N12 : g1 <> g2) by (intro E; subst; rewrite within_refl in O12; discriminate).
  (* what each drop gives back, inside its frame, is outside the other group *)
  pose proof (back_inside m g1 w1 r1 A I) as (B1g & B1t & B1w & B1i & B1x). cbv zeta in B1g, B1t, B1w, B1i, B1x. fold a in B1g, B1t, B1w, B1i, B1x.
  pose proof (back_inside m g2 w2 r2 A I) as (B2g & B2t & B2w & B2i & B2x). cbv zeta in B2g, B2t, B2w, B2i, B2x. fold b in B2g, B2t, B2w, B2i, B2x.
  assert (Out1 : forall x, back_of m g1 <> Saved [] [] [] [] [] -> found a x -> within a x (up_of m g1) = true -> notin a g2 x = true).
  { intros x B Fx Wx. pose proof (back_apart m g1 w1 r1 g2 x W Wa F1 N1 F2 O12 O21 B Fx Wx) as E. fold a in E.
    unfold notin. rewrite E. reflexivity. }
  assert (Out2 : forall x, back_of m g2 <> Saved [] [] [] [] [] -> found b x -> within b x (up_of m g2) = true -> notin b g1 x = true).
  { intros x B Fx Wx. pose proof (back_apart m g2 w2 r2 g1 x W Wb F2 N2 F1 O21 O12 B Fx Wx) as E. fold b in E.
    unfold notin. rewrite E. reflexivity. }
  destruct (drop_fields m g1 w1 r1 A) as (At & Ag & Aw & Ai & Ax & Av). fold a in At, Ag, Aw, Ai, Ax, Av.
  destruct (drop_fields m g2 w2 r2 A) as (Bt & Bg & Bw & Bi & Bx & Bv). fold b in Bt, Bg, Bw, Bi, Bx, Bv.
  destruct (drop_fields a g2 w2 r2 Aa) as (Dt1 & Dg1 & Dw1 & Di1 & Dx1 & Dv1).
  destruct (drop_fields b g1 w1 r1 Ab) as (Dt2 & Dg2 & Dw2 & Di2 & Dx2 & Dv2).
  (* each drop finds what the other trial set aside where it was *)
  assert (Bk1 : back_of a g2 = back_of m g2).
  { unfold back_of. rewrite Ax, find_app, find_none_intro.
    - rewrite find_filter_keep_in; [reflexivity |]. intros e He Ee. apply same_path_true in Ee. unfold notin. rewrite Ee, O21. reflexivity.
    - intros e He. destruct (same_path (trial_of e) g2) eqn:Ee; [| reflexivity]. apply same_path_true in Ee. exfalso.
      assert (B : back_of m g1 <> Saved [] [] [] [] []) by (intro E; rewrite E in He; contradiction).
      destruct (proj1 Ala e) as (h & Eh & _); [rewrite Ax; apply in_or_app; left; exact He |].
      pose proof (Out1 (trial_of e) B ltac:(unfold found; rewrite Eh; discriminate) (proj1 (B1x e He))) as O.
      unfold notin in O. rewrite Ee, within_refl in O. discriminate. }
  assert (Bk2 : back_of b g1 = back_of m g1).
  { unfold back_of. rewrite Bx, find_app, find_none_intro.
    - rewrite find_filter_keep_in; [reflexivity |]. intros e He Ee. apply same_path_true in Ee. unfold notin. rewrite Ee, O12. reflexivity.
    - intros e He. destruct (same_path (trial_of e) g1) eqn:Ee; [| reflexivity]. apply same_path_true in Ee. exfalso.
      assert (B : back_of m g2 <> Saved [] [] [] [] []) by (intro E; rewrite E in He; contradiction).
      destruct (proj1 Alb e) as (h & Eh & _); [rewrite Bx; apply in_or_app; left; exact He |].
      pose proof (Out2 (trial_of e) B ltac:(unfold found; rewrite Eh; discriminate) (proj1 (B2x e He))) as O.
      unfold notin in O. rewrite Ee, within_refl in O. discriminate. }
  set (W1k := woken (awaiting m) g1 r1 None) in *.
  set (W2k := woken (awaiting m) g2 r2 None) in *.
  assert (Ewa : woken (awaiting a) g2 r2 None = W2k).
  { rewrite Aw. unfold woken, unwaited. rewrite filter_app, find_app, find_none_intro.
    - rewrite filter_filter_and, find_filter_keep_in; [reflexivity |].
      intros e He Ek. apply same_path_true in Ek. apply andb_true_iff. split.
      + apply orb_true_iff. right. unfold notin. rewrite (waiter_up m e g2 Wp He Ek F2), U21. reflexivity.
      + rewrite Ek. apply negb_true_iff. destruct (same_path g2 g1) eqn:E; [apply same_path_true in E; congruence | reflexivity].
    - intros e He. apply filter_In in He as [He _]. destruct (same_path (fst (fst e)) g2) eqn:Ee; [| reflexivity]. exfalso.
      apply same_path_true in Ee.
      assert (Ina : In e (awaiting a)) by (rewrite Aw; unfold unwaited; apply filter_In; split; [apply in_or_app; left; exact He | rewrite (back_fresh m g1 A e He); reflexivity]).
      pose proof (Out1 (fst (fst e)) ltac:(intro E; rewrite E in He; contradiction) (Wla e Ina) (proj1 (proj1 (B1w e He)))) as O.
      unfold notin in O. rewrite Ee, within_refl in O. discriminate. }
  assert (Ewb : woken (awaiting b) g1 r1 None = W1k).
  { rewrite Bw. unfold woken, unwaited. rewrite filter_app, find_app, find_none_intro.
    - rewrite filter_filter_and, find_filter_keep_in; [reflexivity |].
      intros e He Ek. apply same_path_true in Ek. apply andb_true_iff. split.
      + apply orb_true_iff. right. unfold notin. rewrite (waiter_up m e g1 Wp He Ek F1), U12. reflexivity.
      + rewrite Ek. apply negb_true_iff. destruct (same_path g1 g2) eqn:E; [apply same_path_true in E; congruence | reflexivity].
    - intros e He. apply filter_In in He as [He _]. destruct (same_path (fst (fst e)) g1) eqn:Ee; [| reflexivity]. exfalso.
      apply same_path_true in Ee.
      assert (Inb : In e (awaiting b)) by (rewrite Bw; unfold unwaited; apply filter_In; split; [apply in_or_app; left; exact He | rewrite (back_fresh m g2 A e He); reflexivity]).
      pose proof (Out2 (fst (fst e)) ltac:(intro E; rewrite E in He; contradiction) (Wlb e Inb) (proj1 (proj1 (B2w e He)))) as O.
      unfold notin in O. rewrite Ee, within_refl in O. discriminate. }
  unfold alike. rewrite Dt1, Dg1, Dw1, Di1, Dx1, Dv1, Dt2, Dg2, Dw2, Di2, Dx2, Dv2, Bk1, Bk2, Ewa, Ewb.
  rewrite At, Ag, Aw, Ai, Ax, Bt, Bg, Bw, Bi, Bx.
  (* the pieces each drop keeps of the other's *)
  assert (KW1 : forall x, In x W1k -> notin a g2 (group_of x) = true).
  { intros x Hx. unfold notin. rewrite (woken_group m g1 _ _ x Wp Hx F1), Wa', U12 by assumption. reflexivity. }
  assert (KW2 : forall x, In x W2k -> notin b g1 (group_of x) = true).
  { intros x Hx. unfold notin. rewrite (woken_group m g2 _ _ x Wp Hx F2), Wb', U21 by assumption. reflexivity. }
  split; [| split; [| split; [| split; [| split]]]].
  - apply perm_up_to. rewrite !filter_app.
    rewrite (filter_none_true _ W1k) by exact KW1. rewrite (filter_none_true _ W2k) by exact KW2.
    rewrite (filter_none_true _ (back_tasks (back_of m g1))).
    2: { intros x Hx. apply Out1; [intro E; rewrite E in Hx; contradiction | | apply B1t, Hx].
         apply (tasks_found a x Ga). rewrite At. apply in_or_app. right. apply in_or_app. left. exact Hx. }
    rewrite (filter_none_true _ (back_tasks (back_of m g2))).
    2: { intros x Hx. apply Out2; [intro E; rewrite E in Hx; contradiction | | apply B2t, Hx].
         apply (tasks_found b x Gb). rewrite Bt. apply in_or_app. right. apply in_or_app. left. exact Hx. }
    rewrite !filter_filter_and.
    match goal with |- Permutation _ (_ ++ _ ++ _ ++ _ ++ filter ?q (tasks m)) =>
      match goal with |- Permutation (_ ++ _ ++ _ ++ _ ++ filter ?p (tasks m)) _ =>
        replace (filter q (tasks m)) with (filter p (tasks m)); [| apply filter_ext_in] end end.
    + rewrite !app_assoc. apply Permutation_app_tail. rewrite <- !app_assoc.
      rewrite (app_assoc W2k), (app_assoc W1k). apply Permutation_app_comm.
    + intros x Hx. rewrite Ka, <- Kb by (apply (tasks_found m x G Hx)). reflexivity.
  - rewrite !filter_app. rewrite (filter_none_true _ (back_groups (back_of m g1))).
    2: { intros h Hh. apply Out1; [intro E; rewrite E in Hh; contradiction | | apply (proj1 (B1g h Hh))].
         apply found_iff. exists h. split; [rewrite Ag; apply in_or_app; left; exact Hh | reflexivity]. }
    rewrite (filter_none_true _ (back_groups (back_of m g2))).
    2: { intros h Hh. apply Out2; [intro E; rewrite E in Hh; contradiction | | apply (proj1 (B2g h Hh))].
         apply found_iff. exists h. split; [rewrite Bg; apply in_or_app; left; exact Hh | reflexivity]. }
    rewrite !filter_filter_and.
    match goal with |- up_to _ _ (_ ++ _ ++ filter ?q (groups m)) =>
      match goal with |- up_to _ (_ ++ _ ++ filter ?p (groups m)) _ =>
        replace (filter q (groups m)) with (filter p (groups m)); [| apply filter_ext_in] end end.
    + apply perm_up_to_alike. rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
    + intros x Hx. rewrite Ka, <- Kb by (apply found_iff; exists x; split; [assumption | reflexivity]). reflexivity.
  - unfold unwaited. rewrite !filter_app.
    rewrite (filter_none_true _ (back_waiters (back_of m g2))) by (intros e He; rewrite (back_fresh m g2 A e He); reflexivity).
    rewrite (filter_none_true _ (back_waiters (back_of m g1))) by (intros e He; rewrite (back_fresh m g1 A e He); reflexivity).
    rewrite (filter_none_true _ (back_waiters (back_of m g1))).
    2: { intros e He. assert (Ina : In e (awaiting a)) by (rewrite Aw; unfold unwaited; apply filter_In; split;
                                                          [apply in_or_app; left; exact He | rewrite (back_fresh m g1 A e He); reflexivity]).
         rewrite (Out1 (group_of (snd e)) ltac:(intro E; rewrite E in He; contradiction) (waiter_found a e Ta Wla Wpa Ina) (proj2 (B1w e He))).
         apply orb_true_r. }
    rewrite (filter_none_true _ (back_waiters (back_of m g1))).
    2: { intros e He. assert (Ina : In e (awaiting a)) by (rewrite Aw; unfold unwaited; apply filter_In; split;
                                                          [apply in_or_app; left; exact He | rewrite (back_fresh m g1 A e He); reflexivity]).
         pose proof (Out1 (fst (fst e)) ltac:(intro E; rewrite E in He; contradiction) (Wla e Ina) (proj1 (proj1 (B1w e He)))) as O.
         destruct (same_path (fst (fst e)) g2) eqn:Ee; [| reflexivity]. apply same_path_true in Ee. unfold notin in O. rewrite Ee, within_refl in O. discriminate. }
    rewrite (filter_none_true _ (back_waiters (back_of m g2))).
    2: { intros e He. assert (Inb : In e (awaiting b)) by (rewrite Bw; unfold unwaited; apply filter_In; split;
                                                          [apply in_or_app; left; exact He | rewrite (back_fresh m g2 A e He); reflexivity]).
         rewrite (Out2 (group_of (snd e)) ltac:(intro E; rewrite E in He; contradiction) (waiter_found b e Tb Wlb Wpb Inb) (proj2 (B2w e He))).
         apply orb_true_r. }
    rewrite (filter_none_true _ (back_waiters (back_of m g2))).
    2: { intros e He. assert (Inb : In e (awaiting b)) by (rewrite Bw; unfold unwaited; apply filter_In; split;
                                                          [apply in_or_app; left; exact He | rewrite (back_fresh m g2 A e He); reflexivity]).
         pose proof (Out2 (fst (fst e)) ltac:(intro E; rewrite E in He; contradiction) (Wlb e Inb) (proj1 (proj1 (B2w e He)))) as O.
         destruct (same_path (fst (fst e)) g1) eqn:Ee; [| reflexivity]. apply same_path_true in Ee. unfold notin in O. rewrite Ee, within_refl in O. discriminate. }
    rewrite !filter_filter_and. apply perm_up_to.
    match goal with |- Permutation _ (_ ++ _ ++ filter ?q (awaiting m)) =>
      match goal with |- Permutation (_ ++ _ ++ filter ?p (awaiting m)) _ =>
        replace (filter q (awaiting m)) with (filter p (awaiting m)); [| apply filter_ext_in] end end.
    + rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
    + intros e He. assert (Fx : found m (group_of (snd e))) by (apply waiter_found; assumption).
      destruct (same_path (fst (fst e)) g1) eqn:K1, (same_path (fst (fst e)) g2) eqn:K2; simpl; rewrite ?andb_false_r; try reflexivity.
      rewrite !andb_true_r. rewrite Ka, Kb by assumption. reflexivity.
  - apply perm_up_to. rewrite !filter_app.
    rewrite (filter_none_true _ (back_items (back_of m g1))).
    2: { intros e He. apply Out1; [intro E; rewrite E in He; contradiction | | apply (proj1 (B1i e He))].
         destruct Ga as [_ Gia]. apply (Gia e). rewrite Ai. apply in_or_app. left. exact He. }
    rewrite (filter_none_true _ (back_items (back_of m g2))).
    2: { intros e He. apply Out2; [intro E; rewrite E in He; contradiction | | apply (proj1 (B2i e He))].
         destruct Gb as [_ Gib]. apply (Gib e). rewrite Bi. apply in_or_app. left. exact He. }
    rewrite !filter_filter_and.
    match goal with |- Permutation _ (_ ++ _ ++ filter ?q (items m)) =>
      match goal with |- Permutation (_ ++ _ ++ filter ?p (items m)) _ =>
        replace (filter q (items m)) with (filter p (items m)); [| apply filter_ext_in] end end.
    + rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
    + intros e He. assert (Fe : found m (fst (fst e))) by (destruct G as [_ Gi]; apply (Gi e He)).
      rewrite Ka, <- Kb by assumption. reflexivity.
  - rewrite !filter_app. rewrite (filter_none_true _ (back_asides (back_of m g1))).
    2: { intros e He. apply Out1; [intro E; rewrite E in He; contradiction | | apply (proj1 (B1x e He))].
         destruct (proj1 Ala e) as (h & Eh & _); [rewrite Ax; apply in_or_app; left; exact He |]. unfold found. rewrite Eh. discriminate. }
    rewrite (filter_none_true _ (back_asides (back_of m g2))).
    2: { intros e He. apply Out2; [intro E; rewrite E in He; contradiction | | apply (proj1 (B2x e He))].
         destruct (proj1 Alb e) as (h & Eh & _); [rewrite Bx; apply in_or_app; left; exact He |]. unfold found. rewrite Eh. discriminate. }
    rewrite !filter_filter_and.
    match goal with |- up_to _ _ (_ ++ _ ++ filter ?q (aside m)) =>
      match goal with |- up_to _ (_ ++ _ ++ filter ?p (aside m)) _ =>
        replace (filter q (aside m)) with (filter p (aside m)); [| apply filter_ext_in] end end.
    + apply perm_up_to_aside. rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
    + intros e He. assert (Fe : found m (trial_of e)) by (destruct (proj1 Al e He) as (h & Eh & _); unfold found; rewrite Eh; discriminate).
      rewrite Ka, <- Kb by assumption. reflexivity.
  - apply perm_up_to. unfold dropped_verdicts. subst a b. rewrite !kind_of_drop by assumption. rewrite Av, Bv. unfold dropped_verdicts.
    destruct (kind_of m g1), (kind_of m g2); try apply Permutation_refl; apply perm_swap.
Qed.

(* Two drops of groups neither inside the other. *)
Lemma meet_drop_drop m i t j u e1 e2 why1 why2 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Drop (attempt_of m (group_of t)) why1 -> resolve m u e2 = Drop (attempt_of m (group_of u)) why2 ->
  within m (attempt_of m (group_of u)) (attempt_of m (group_of t)) = false ->
  within m (attempt_of m (group_of t)) (attempt_of m (group_of u)) = false ->
  meet (do_edit m i (Drop (attempt_of m (group_of t)) why1)) (do_edit m j (Drop (attempt_of m (group_of u)) why2)).
Proof.
  intros R Ne Hi Hj D1 D2 R1 R2 O1 O2.
  destruct (ctx m R) as (W & P & X).
  pose proof W as (T & N & O & _ & _ & Wp & Wo & Wl & _ & G & Xo & _ & Fr & _ & _ & _ & C).
  pose proof X as (X1 & _).
  assert (Ft : found m (group_of t)) by (apply (tasks_found m t G); eapply nth_error_In; eassumption).
  assert (Fu : found m (group_of u)) by (apply (tasks_found m u G); eapply nth_error_In; eassumption).
  destruct (attempt_of_props m (group_of t) T P Ft) as (WAt & FAt & KAt & NAt & LAt).
  destruct (attempt_of_props m (group_of u) T P Fu) as (WAu & FAu & KAu & NAu & LAu).
  set (At := attempt_of m (group_of t)) in *. set (Au := attempt_of m (group_of u)) in *.
  assert (Ut : within m (group_of t) Au = false).
  { apply not_true_iff_false. intro E. apply not_true_iff_false in O2. apply O2. apply (LAt Au E KAu). }
  assert (Uu : within m (group_of u) At = false).
  { apply not_true_iff_false. intro E. apply not_true_iff_false in O1. apply O1. apply (LAu At E KAt). }
  set (m1 := do_edit m i (Drop At why1)). set (m2 := do_edit m j (Drop Au why2)).
  assert (Rm1 : reached m1) by (apply (reached_edit m i t e1); assumption).
  assert (Rm2 : reached m2) by (apply (reached_edit m j u e2); assumption).
  destruct (ctx m1 Rm1) as (W1 & P1 & _). destruct (ctx m2 Rm2) as (W2 & P2 & _).
  assert (N1 : names_once m1) by apply W1. assert (N2 : names_once m2) by apply W2.
  assert (T1 : tree m1) by apply W1. assert (T2 : tree m2) by apply W2.
  assert (Xp : asides_fresh m) by apply W.
  assert (Hu1 : In u (tasks m1)) by (apply in_drop_tasks; [assumption | eapply nth_error_In; eassumption | assumption]).
  assert (Ht2 : In t (tasks m2)) by (apply in_drop_tasks; [assumption | eapply nth_error_In; eassumption | assumption]).
  apply In_nth_error in Hu1 as [j1 Hj1]. apply In_nth_error in Ht2 as [i2 Hi2].
  assert (G1 : grown m m1 (group_of u))
    by (apply grown_drop; first [assumption | exact (sees_reads _ P) | exact (sees_reads _ P1) | exact (sees_makers _ P) | apply W | apply W1]).
  assert (G2 : grown m m2 (group_of t))
    by (apply grown_drop; first [assumption | exact (sees_reads _ P) | exact (sees_reads _ P2) | exact (sees_makers _ P) | apply W | apply W2]).
  assert (D21 : decide m1 j1 u = Some e2).
  { apply (decide_grown m m1 j j1 u e2 G1); [| assumption]. intros b r E. exfalso. apply (resolve_not_leave m u e2 _ why2 R2 b r E). }
  assert (D12 : decide m2 i2 t = Some e1).
  { apply (decide_grown m m2 i i2 t e1 G2); [| assumption]. intros b r E. exfalso. apply (resolve_not_leave m t e1 _ why1 R1 b r E). }
  apply (meet_from m1 m2 (do_edit m1 j1 (Drop Au why2)) (do_edit m2 i2 (Drop At why1))).
  - apply (step_from m1 j1 u e2); try assumption. apply (resolve_drop_grown m m1 u e2 _ why2 C ltac:(apply W1) G1 R2).
  - apply (step_from m2 i2 t e1); try assumption. apply (resolve_drop_grown m m2 t e1 _ why1 C ltac:(apply W2) G2 R1).
  - subst m1 m2. simpl. apply drop_drop_alike; try first [assumption | apply (reached_gives_back_inside improve final whole cells_of shape_of rule declare m R)];
      [apply NAt | apply NAu]; apply X1; eapply nth_error_In; eassumption.
Qed.

(* ------------------------------------------------------------ after a leave *)

(* What a leave of the block of [u] asks of the machine. *)
Definition leave_ok (m : machine) (j : nat) (u : task) :=
  sees m /\ names_once m /\ tree m /\ consistent m /\ waiter_in_parent m /\ waiters_live m /\
  nth_error (tasks m) j = Some u /\ group_of u <> [] /\ found m (group_of u) /\ up_of m (group_of u) = [] /\
  block_alone m j (group_of u) = true.

Lemma leave_ok_of m j u b rest :
  wf improve m -> sees m -> extra m -> nth_error (tasks m) j = Some u -> stack u = BlockOf b :: rest ->
  (rest = [] -> block_alone m j (group_of u) = true /\ up_of m (group_of u) = []) -> leave_ok m j u.
Proof.
  intros W P X Hj Es Ba. pose proof W as (T & N & _ & _ & _ & Wp & _ & Wl & _ & G & _ & _ & _ & _ & _ & _ & C).
  pose proof X as (X1 & X2 & _). assert (Hu : In u (tasks m)) by (eapply nth_error_In; eassumption).
  destruct (Ba (X2 u b rest Hu Es)) as [Bu Uu].
  split; [exact P |]. split; [exact N |]. split; [exact T |]. split; [exact C |]. split; [exact Wp |]. split; [exact Wl |].
  split; [exact Hj |]. split; [apply X1; exact Hu |]. split; [apply (tasks_found m u G Hu) |]. split; [exact Uu | exact Bu].
Qed.

Lemma root_joined_up m l f o : consistent m -> sees m -> tree m ->
  (forall v o', find l f = Some v -> find (layer_of m []) f = Some o' -> improve f o' v <> None) ->
  find (layer_of m []) f = Some o -> exists o', root_joined m l f = Some o' /\ below f o o'.
Proof.
  intros C P T Fit E. unfold root_joined. rewrite E. destruct (find l f) as [v |] eqn:Ev.
  - destruct (improve f o v) as [y |] eqn:Ey; [| exfalso; apply (Fit v o eq_refl E Ey)].
    exists y. split; [reflexivity | apply (join_upper f o v y Ey)].
  - exists o. split; [reflexivity | apply up_refl].
Qed.

Lemma leave_fit m g f v o :
  sees m -> consistent m -> tree m -> found m g -> g <> [] -> up_of m g = [] ->
  find (layer_of m g) f = Some v -> find (layer_of m []) f = Some o -> improve f o v <> None.
Proof.
  intros P C T F N U Ev Eo. pose proof (C g f) as Cg. rewrite upto_round_under_root in Cg by assumption.
  unfold on_groups in Cg. simpl in Cg. rewrite Ev, Eo in Cg. simpl in Cg. destruct (improve f o v); [discriminate | contradiction].
Qed.

Lemma find_group_in m h : names_once m -> In h (groups m) -> find_group m (gid h) = Some h.
Proof.
  unfold names_once, find_group. intros N Hin. induction (groups m) as [| x l IH]; [contradiction |].
  simpl in *. inversion N as [| ? ? Hx N1]; subst. destruct Hin as [-> | Hin].
  - rewrite same_path_refl. reflexivity.
  - destruct (same_path (gid x) (gid h)) eqn:E.
    + apply same_path_true in E. exfalso. apply Hx. rewrite E. apply in_map. assumption.
    + apply IH; assumption.
Qed.

Lemma made_inside_maker m x f :
  made_inside m x f = true -> exists h, In h (groups m) /\ within m (gid h) x = true /\ makes h f = true.
Proof.
  unfold made_inside, makes. destruct (fact_of_code f) as [b n | c]; intro H; apply existsb_exists in H as [h [Hin E]]; exists h;
    split; try exact Hin.
  - destruct (kind h); try discriminate; apply andb_true_iff in E as [E1 E2]; split; [exact E2 | exact E1 | exact E2 | exact E1].
  - apply andb_true_iff in E as [E1 E2]. split; assumption.
Qed.

Lemma round_around_spec m h r : round_around m h = Some r -> In r (chain m h) /\ is_round m r = true.
Proof. unfold round_around. intro E. apply find_some in E. exact E. Qed.

(* After a block leaves, a group outside it reads only more. *)
Lemma grown_leave m j u b r g :
  let m2 := do_edit m j (Leave (group_of u) b r) in
  leave_ok m j u -> sees m2 -> consistent m2 -> tree m2 -> one_maker m -> (forall h c, In h (groups m) -> In c (made h) -> is_hole c = true) ->
  found m g -> g <> [] -> within m g (group_of u) = false ->
  grown m m2 g.
Proof.
  intros m2 Lk P2 C2 T2 O Hs F Ng Og. pose proof Lk as (P & N & T & C & Wp & Wl & Hj & Nu & Fu & Uu & Ba).
  destruct (leave_obs m j u b r P N T C Wp Wl Hj Nu Fu Uu Ba) as (L & hr & Er & EL & Et & Eg & Ew & Ei & Ex & Ev).
  fold m2 in Et, Eg, Ew, Ei, Ex, Ev.
  assert (Fy : forall y, In y (chain m g) -> same_path y (group_of u) = false).
  { intros y Hy. destruct (same_path y (group_of u)) eqn:E; [| reflexivity]. apply same_path_true in E. subst y.
    exfalso. assert (W0 : within m g (group_of u) = true) by (apply within_iff; assumption). congruence. }
  assert (Fg : forall y, In y (chain m g) -> find_group m2 y = if same_path y [] then Some (root_after m (group_of u) L hr) else find_group m y).
  { intros y Hy. rewrite Eg, (Fy y Hy). reflexivity. }
  assert (Gr : find_group m [] = Some hr) by exact Er. pose proof Gr as Gr'. apply find_group_some in Gr' as [Inr Ggr].
  assert (Sub : forall x y, In x (chain m g) -> In y (chain m x) -> In y (chain m g)).
  { intros x y Hx Hy. destruct (chain_suffix m g x T F Hx) as [p E]. rewrite E. apply in_or_app. right. exact Hy. }
  assert (Ec : forall x, In x (chain m g) -> chain m2 x = chain m x).
  { intros x Hx. apply chain_same; try assumption; [apply (chain_found m g x T F Hx) |]. intros y Hy.
    pose proof (Sub x y Hx Hy) as Hy'. unfold up_of. rewrite (Fg y Hy'). destruct (same_path y []) eqn:E.
    - apply same_path_true in E. subst y. rewrite Gr. split; [reflexivity | discriminate].
    - pose proof (chain_found m g y T F Hy') as Fy'. unfold found in Fy'.
      destruct (find_group m y); [split; [reflexivity | discriminate] | contradiction]. }
  split; [exact T | split; [exact F | split; [exact (sees_reads _ P) | split; [exact (sees_reads _ P2) |]]]].
  split; [intros x Hx; split; [apply Ec, Hx | unfold kind_of; rewrite (Fg x Hx); destruct (same_path x []) eqn:Ex0; [| reflexivity]] |].
  { apply same_path_true in Ex0. subst x. rewrite Gr. reflexivity. }
  split.
  - intros x c v Hx E. unfold layer_of in E |- *. rewrite (Fg x Hx). destruct (same_path x []) eqn:Ex0.
    + apply same_path_true in Ex0. subst x. rewrite Gr in E. simpl. rewrite EL.
      apply root_joined_up; try assumption; [| unfold layer_of; rewrite Gr; assumption].
      intros v0 o' E1 E2. apply (leave_fit m (group_of u) c v0 o'); assumption.
    + exists v. split; [assumption | apply up_refl].
  - split.
    + intros x c Hx E. unfold made_of in E |- *. rewrite (Fg x Hx). destruct (same_path x []) eqn:Ex0.
      * apply same_path_true in Ex0. subst x. rewrite Gr in E. simpl. apply in_or_app. right. assumption.
      * assumption.
    + split; [| split].
      * intros x c Hx E. unfold made_of in E |- *. rewrite (Fg x Hx) in E. destruct (same_path x []) eqn:Ex0; [| left; exact E].
        apply same_path_true in Ex0. subst x. rewrite Gr. simpl in E. apply in_app_or in E as [E | E]; [right | left; exact E].
        unfold made_of in E. destruct (find_group m (group_of u)) as [hu |] eqn:Eu; [| contradiction].
        apply find_group_some in Eu as [Inu Gu]. split; [apply (Hs hu c Inu E) |].
        intros y Hy Ey. unfold made_of in Ey. destruct (find_group m y) as [hy |] eqn:Ey'; [| contradiction].
        apply find_group_some in Ey' as [Iny Gy]. pose proof (O c hu hy Inu Iny E Ey) as Eq. rewrite Gu, Gy in Eq. subst y.
        pose proof (Fy _ Hy) as Fu'. rewrite <- Eq, same_path_refl in Fu'. discriminate.
      * intros y f v rr Hy _ Er' Mi. destruct (round_around_spec m y rr Er') as [Hr Ir].
        destruct (made_inside_maker m rr f Mi) as (h & Inh & Wh & Mh).
        assert (Nr : rr <> []) by (intros ->; unfold is_round in Ir; rewrite (sees_root m P) in Ir; discriminate).
        assert (Ngu : is_round m (group_of u) = false).
        { destruct (find_group m (group_of u)) as [hu |] eqn:Eu; [| contradiction].
          pose proof Eu as Eu'. apply find_group_some in Eu' as [Inu Gu].
          destruct (sees_under m P hu Inu ltac:(rewrite Gu; exact Nu) ltac:(unfold up_of in Uu; rewrite Eu in Uu; exact Uu)) as [q Kq].
          unfold is_round, kind_of. rewrite Eu, Kq. reflexivity. }
        assert (Fh : found m (gid h)) by (unfold found; rewrite (find_group_in m h N Inh); discriminate).
        assert (Cu : forall z, In z (chain m (gid h)) -> same_path z (group_of u) = false).
        { intros z Hz. destruct (same_path z (group_of u)) eqn:E0; [| reflexivity]. apply same_path_true in E0. subst z. exfalso.
          assert (Wz : within m (gid h) (group_of u) = true) by (apply within_iff; exact Hz).
          destruct (comparable_within m (gid h) (group_of u) rr T Fh Wz Wh) as [C0 | C0].
          - apply within_iff in C0. rewrite (chain_under_root m _ T Fu Nu Uu) in C0. destruct C0 as [E0 | [E0 | []]].
            + subst rr. rewrite Ngu in Ir. discriminate.
            + apply Nr. symmetry. exact E0.
          - assert (Wg : within m g rr = true) by (apply within_iff; apply (Sub y rr Hy Hr)).
            pose proof (within_trans m g rr (group_of u) T F Wg C0) as W0. congruence. }
        assert (Hh : find_group m2 (gid h) = Some h).
        { rewrite Eg, (Cu (gid h) (chain_head m (gid h))). destruct (same_path (gid h) []) eqn:E0.
          - exfalso. apply same_path_true in E0. rewrite E0 in Wh. apply within_iff in Wh. rewrite chain_root in Wh by exact T.
            destruct Wh as [E1 | []]. apply Nr. symmetry. exact E1.
          - apply find_group_in; [exact N | exact Inh]. }
        assert (Ch : chain m2 (gid h) = chain m (gid h)).
        { apply chain_same; [exact T | exact T2 | exact Fh |]. intros x Hx. unfold up_of. rewrite Eg, (Cu x Hx).
          destruct (same_path x []) eqn:E0.
          - apply same_path_true in E0. subst x. rewrite Gr. split; [reflexivity | discriminate].
          - pose proof (chain_found m (gid h) x T Fh Hx) as Fx. unfold found in Fx.
            destruct (find_group m x); [split; [reflexivity | discriminate] | contradiction]. }
        apply (made_inside_of_maker m2 rr (gid h) h f Hh); [unfold within; rewrite Ch; exact Wh | exact Mh].
      * intros b0 E. unfold gone in *. rewrite Ev. simpl. rewrite E. apply orb_true_r.
Qed.

Lemma find_leave m j u b r x :
  leave_ok m j u ->
  exists L hr, find_group m [] = Some hr /\ (forall f, find L f = root_joined m (layer_of m (group_of u)) f) /\
  find_group (do_edit m j (Leave (group_of u) b r)) x =
    if same_path x (group_of u) then None else if same_path x [] then Some (root_after m (group_of u) L hr) else find_group m x.
Proof.
  intros (P & N & T & C & Wp & Wl & Hj & Nu & Fu & Uu & Ba).
  destruct (leave_obs m j u b r P N T C Wp Wl Hj Nu Fu Uu Ba) as (L & hr & Er & EL & _ & Eg & _).
  exists L, hr. split; [assumption | split; [assumption | apply Eg]].
Qed.

Lemma chain_leave m j u b r x :
  leave_ok m j u -> tree (do_edit m j (Leave (group_of u) b r)) -> found m x -> within m x (group_of u) = false ->
  chain (do_edit m j (Leave (group_of u) b r)) x = chain m x.
Proof.
  intros Lk T2 F O. pose proof Lk as (P & N & T & _). apply chain_same; try assumption. intros y Hy.
  destruct (find_leave m j u b r y Lk) as (L & hr & Er & _ & Ey).
  assert (Sy : same_path y (group_of u) = false).
  { destruct (same_path y (group_of u)) eqn:E; [| reflexivity]. apply same_path_true in E. subst y.
    exfalso. assert (W0 : within m x (group_of u) = true) by (apply within_iff; assumption). congruence. }
  unfold up_of. rewrite Ey, Sy. destruct (same_path y []) eqn:E.
  - apply same_path_true in E. subst y. rewrite Er. split; [reflexivity | discriminate].
  - pose proof (chain_found m x y T F Hy) as Fy. unfold found in Fy.
    destruct (find_group m y); [split; [reflexivity | discriminate] | contradiction].
Qed.

Lemma within_root_only m x : tree m -> x <> [] -> within m [] x = false.
Proof.
  intros T N. apply not_true_iff_false. intro W. apply within_iff in W. rewrite chain_root in W by assumption.
  destruct W as [E | []]. apply N. symmetry. assumption.
Qed.

(* A block alone in its group stays alone after another block leaves. *)
Lemma block_alone_leave m j u b r i t i2 :
  let m2 := do_edit m j (Leave (group_of u) b r) in
  leave_ok m j u -> names_once m2 -> tree m2 -> in_groups m -> i <> j -> nth_error (tasks m) i = Some t ->
  nth_error (tasks m2) i2 = Some t -> group_of t <> [] ->
  block_alone m i (group_of t) = true -> block_alone m2 i2 (group_of t) = true.
Proof.
  intros m2 Lk N2 T2 G Ne Hi Hi2 Nt Ba. pose proof Lk as (P & N & T & C & Wp & Wl & Hj & Nu & Fu & Uu & Bu).
  destruct (leave_obs m j u b r P N T C Wp Wl Hj Nu Fu Uu Bu) as (L & hr & Er & EL & Et & Eg & _ & Ei & _).
  fold m2 in Et, Eg, Ei. apply block_alone_iff in Ba as [Bt [Bg Bi]]. apply block_alone_iff in Bu as [But [Bug Bui]]. apply block_alone_iff.
  set (g := group_of t) in *.
  assert (U2 : up_of m2 [] = []).
  { assert (Su : same_path [] (group_of u) = false) by (destruct (group_of u); [contradiction | reflexivity]).
    unfold up_of at 1. rewrite Eg, Su. simpl. pose proof T as (_ & Ur & _). unfold up_of in Ur. rewrite Er in Ur. exact Ur. }
  assert (R2 : within m2 [] g = false).
  { unfold within. rewrite chain_root_any by assumption. simpl. destruct g; [contradiction | reflexivity]. }
  rewrite Et in Hi2.
  destruct (others_after m i j t u (woken (awaiting m) (group_of u) (Ok 0) (leave_at m (group_of u))) i2 Ne Hi Hj Hi2) as [R [P1 [P2 P3]]].
  split; [| split].
  - intros w Hw. rewrite Et in Hw. apply (Permutation_in _ P2) in Hw. apply in_app_iff in Hw as [Hw | Hw].
    + rewrite (woken_group m (group_of u) _ _ w Wp Hw Fu), Uu. exact R2.
    + assert (Hw1 : In w (without i (tasks m))) by (apply (Permutation_in _ (Permutation_sym P1)); right; assumption).
      assert (Hw2 : In w (without j (tasks m))) by (apply (Permutation_in _ (Permutation_sym P3)); right; assumption).
      assert (Fw : found m (group_of w)).
      { apply (tasks_found m w G). apply (Permutation_in _ (Permutation_sym (without_perm (tasks m) j u Hj))). right. assumption. }
      pose proof (chain_leave m j u b r (group_of w) Lk T2 Fw (But w Hw2)) as Ec. fold m2 in Ec.
      unfold within. rewrite Ec. apply Bt. assumption.
  - intros h Hh. assert (Fh : find_group m2 (gid h) = Some h).
    { destruct (find_group m2 (gid h)) as [h' |] eqn:E.
      - apply find_group_some in E as [Hin' Hg']. f_equal. apply (names_in_eq m2 h' h N2 Hin' Hh Hg').
      - exfalso. assert (found m2 (gid h)) by (apply found_iff; exists h; split; [assumption | reflexivity]). contradiction. }
    rewrite Eg in Fh. destruct (same_path (gid h) (group_of u)) eqn:E1; [discriminate |].
    destruct (same_path (gid h) []) eqn:E2.
    + apply same_path_true in E2. unfold strictly. rewrite E2, R2. reflexivity.
    + apply find_group_some in Fh as [Hin _]. pose proof (Bg h Hin) as B.
      assert (Fx : found m (gid h)) by (apply found_iff; exists h; split; [assumption | reflexivity]).
      assert (Ox : within m (gid h) (group_of u) = false).
      { destruct (within m (gid h) (group_of u)) eqn:W; [| reflexivity]. exfalso.
        assert (S : strictly m (gid h) (group_of u) = true).
        { apply strictly_iff. split; [assumption |]. intro E. rewrite E, same_path_refl in E1. discriminate. }
        rewrite (Bug h Hin) in S. discriminate. }
      pose proof (chain_leave m j u b r (gid h) Lk T2 Fx Ox) as Ec. fold m2 in Ec.
      unfold strictly, within in B |- *. rewrite Ec. assumption.
  - intros e He. rewrite Ei in He. assert (Fe : found m (fst (fst e))) by (destruct G as [_ Gi]; apply (Gi e He)).
    pose proof (chain_leave m j u b r (fst (fst e)) Lk T2 Fe (Bui e He)) as Ec. fold m2 in Ec.
    unfold within. rewrite Ec. apply Bi. exact He.
Qed.

(* A block alone in its group stays alone after a group outside it is dropped. *)
Lemma block_alone_drop m g w res j u j1 :
  let m1 := ended m g w res in
  wf improve m -> wf improve m1 -> gives_back_inside m ->
  found m g -> g <> [] -> nth_error (tasks m) j = Some u -> within m (group_of u) g = false -> nth_error (tasks m1) j1 = Some u ->
  block_alone m j (group_of u) = true -> block_alone m1 j1 (group_of u) = true.
Proof.
  intros m1 W W1 I Fg Ng Hj Out Hj1 Ba.
  pose proof W as (T & N & _ & _ & _ & Wp & _ & Wl & _ & G & _ & Al & A & _).
  pose proof W1 as (T1 & N1 & _ & _ & _ & _ & _ & _ & _ & G1 & _).
  apply block_alone_iff in Ba as [Bt [Bg Bi]]. apply block_alone_iff.
  set (gu := group_of u) in *.
  assert (Fu : found m gu) by (apply (tasks_found m u G); eapply nth_error_In; eassumption).
  assert (Ogu : within m g gu = false).
  { destruct (within m g gu) eqn:E; [| reflexivity]. exfalso. destruct (find_group m g) as [hg |] eqn:Eg; [| contradiction].
    apply find_group_some in Eg as [Ing Gg]. pose proof (Bg hg Ing) as B. rewrite Gg in B.
    assert (Ne : g <> gu) by (intro E'; rewrite E', within_refl in Out; discriminate).
    assert (S : strictly m g gu = true) by (apply strictly_iff; split; assumption). congruence. }
  assert (W1e : forall x, found m x -> within m x g = false -> within m1 x gu = within m x gu)
    by (intros x Fx Ox; unfold within; subst m1; rewrite chain_drop by assumption; reflexivity).
  (* what the trial gives back is outside the block's group *)
  pose proof (back_inside m g w res A I) as (Bkg & Bkt & _ & Bki & _). cbv zeta in Bkg, Bkt, Bki. fold m1 in Bkg, Bkt, Bki.
  assert (Back : forall x, found m1 x -> within m1 x (up_of m g) = true -> back_of m g <> Saved [] [] [] [] [] -> within m1 x gu = false).
  { intros x Fx Wx Nb. apply (back_not_within m g w res gu x W W1 Fg Ng (back_trial m g Al Nb) Fu Ogu Out Fx Wx). }
  destruct (drop_fields m g w res A) as (Dt & Dg & _ & Di & _). fold m1 in Dt, Dg, Di. rewrite Dt in Hj1.
  set (Wk := woken (awaiting m) g res None) in *.
  set (Bk := back_of m g) in *.
  assert (Pt : Permutation (Wk ++ back_tasks Bk ++ filter (fun x => notin m g (group_of x)) (tasks m))
                           (u :: (Wk ++ back_tasks Bk ++ filter (fun x => notin m g (group_of x)) (without j (tasks m))))).
  { assert (Pt' : Permutation (filter (fun x => notin m g (group_of x)) (tasks m)) (u :: filter (fun x => notin m g (group_of x)) (without j (tasks m)))).
    { apply filter_keep_one; [assumption | unfold notin; change (group_of u) with gu; rewrite Out; reflexivity]. }
    eapply Permutation_trans; [apply Permutation_app_head, Permutation_app_head, Pt' |].
    rewrite !app_assoc. apply Permutation_sym, Permutation_middle. }
  pose proof (without_of_perm _ _ j1 u Hj1 Pt) as Pw.
  split; [| split].
  - intros x Hx. assert (Hx1 : In x (tasks m1)) by (apply (Memory.in_without_l j1), Hx).
    rewrite Dt in Hx. apply (Permutation_in _ Pw) in Hx. apply in_app_iff in Hx as [Hx | Hx]; [| apply in_app_iff in Hx as [Hx | Hx]].
    + subst Wk. rewrite (woken_group m g _ _ x Wp Hx Fg). assert (Fup : found m (up_of m g)) by (apply found_up; assumption).
      rewrite W1e by (try assumption; apply up_not_within; assumption).
      destruct (within m (up_of m g) gu) eqn:Wu; [| reflexivity]. exfalso.
      assert (Wg : within m g gu = true) by (rewrite (within_step m g _ T Fg Ng); apply orb_true_iff; right; assumption). congruence.
    + apply Back; [apply (tasks_found m1 x G1 Hx1) | apply Bkt, Hx | intro E; rewrite E in Hx; contradiction].
    + apply filter_In in Hx as [Hx Px]. assert (Fx : found m (group_of x)).
      { apply (tasks_found m x G). apply (Permutation_in _ (Permutation_sym (without_perm (tasks m) j u Hj))). right. assumption. }
      unfold notin in Px. apply negb_true_iff in Px. rewrite W1e by assumption. apply Bt. assumption.
  - intros h Hh. rewrite Dg in Hh. apply in_app_iff in Hh as [Hh | Hh].
    + unfold strictly. rewrite (Back (gid h)); [reflexivity | apply found_iff; exists h; split; [rewrite Dg; apply in_or_app; left; exact Hh | reflexivity] |
        apply (proj1 (Bkg h Hh)) | intro E; rewrite E in Hh; contradiction].
    + apply filter_In in Hh as [Hh Ph]. unfold notin in Ph. apply negb_true_iff in Ph.
      assert (Fh : found m (gid h)) by (apply found_iff; exists h; split; [assumption | reflexivity]).
      unfold strictly. rewrite W1e by assumption. apply Bg. assumption.
  - intros e He. rewrite Di in He. apply in_app_iff in He as [He | He].
    + apply Back; [| apply (proj1 (Bki e He)) | intro E; rewrite E in He; contradiction].
      destruct G1 as [_ Gi1]. apply (Gi1 e). rewrite Di. apply in_or_app. left. exact He.
    + apply filter_In in He as [He Pe]. unfold notin in Pe. apply negb_true_iff in Pe.
      assert (Fe : found m (fst (fst e))) by (destruct G as [_ Gi]; apply (Gi e He)).
      rewrite W1e by assumption. apply Bi. exact He.
Qed.

(* ------------------------------------------------------------ two leaves *)

Definition opt_join f (o v : option nat) : option nat :=
  match v with Some v => match o with Some o => improve f o v | None => Some v end | None => o end.

Lemma root_joined_opt m l f : root_joined m l f = opt_join f (find (layer_of m []) f) (find l f).
Proof. unfold root_joined, opt_join. destruct (find l f); reflexivity. Qed.

(* Two values joined into a third in either order. *)
Lemma opt_join_comm f o a b :
  (forall o0 a0, o = Some o0 -> a = Some a0 -> improve f o0 a0 <> None) ->
  (forall o0 b0, o = Some o0 -> b = Some b0 -> improve f o0 b0 <> None) ->
  opt_join f (opt_join f o a) b = opt_join f (opt_join f o b) a.
Proof.
  intros Ha Hb. destruct laws as (I & Cm & A). destruct a as [a |], b as [b |]; simpl; try reflexivity.
  destruct o as [o |]; simpl; [| apply Cm].
  destruct (improve f o a) as [x |] eqn:Ex; [| exfalso; apply (Ha o a eq_refl eq_refl Ex)].
  destruct (improve f o b) as [y |] eqn:Ey; [| exfalso; apply (Hb o b eq_refl eq_refl Ey)].
  pose proof (A f o a b) as A1. pose proof (A f o b a) as A2. rewrite Ex in A1. rewrite Ey in A2.
  rewrite A1, A2, (Cm f a b). reflexivity.
Qed.

(* Two blocks leave, in either order. *)
Lemma leave_leave_alike m i j t u i1 j1 bt rt bu ru :
  let m1 := do_edit m i (Leave (group_of t) bt rt) in
  let m2 := do_edit m j (Leave (group_of u) bu ru) in
  i <> j -> group_of t <> group_of u -> leave_ok m i t -> leave_ok m j u -> leave_ok m1 j1 u -> leave_ok m2 i1 t ->
  names_once (do_edit m1 j1 (Leave (group_of u) bu ru)) -> names_once (do_edit m2 i1 (Leave (group_of t) bt rt)) ->
  alike (do_edit m1 j1 (Leave (group_of u) bu ru)) (do_edit m2 i1 (Leave (group_of t) bt rt)).
Proof.
  intros m1 m2 Ne Ng Lt Lu L1 L2 N12 N21.
  pose proof Lt as (P & N & T & C & Wp & Wl & Hi & Nt & Ft & Ut & Bt).
  pose proof Lu as (_ & _ & _ & _ & _ & _ & Hj & Nu & Fu & Uu & Bu).
  destruct (leave_obs m i t bt rt P N T C Wp Wl Hi Nt Ft Ut Bt) as (Lt0 & hr & Er & ELt & Et1 & Eg1 & Ew1 & Ei1 & Ex1 & Ev1).
  destruct (leave_obs m j u bu ru P N T C Wp Wl Hj Nu Fu Uu Bu) as (Lu0 & hr' & Er' & ELu & Et2 & Eg2 & Ew2 & Ei2 & Ex2 & Ev2).
  rewrite Er in Er'. injection Er' as <-. fold m1 in Et1, Eg1, Ew1, Ei1, Ex1, Ev1. fold m2 in Et2, Eg2, Ew2, Ei2, Ex2, Ev2.
  pose proof L1 as (P1 & N1 & T1 & C1 & Wp1 & Wl1 & Hj1 & Nu1 & Fu1 & Uu1 & Bu1).
  pose proof L2 as (P2 & N2 & T2 & C2 & Wp2 & Wl2 & Hi1 & Nt2 & Ft2 & Ut2 & Bt2).
  destruct (leave_obs m1 j1 u bu ru P1 N1 T1 C1 Wp1 Wl1 Hj1 Nu1 Fu1 Uu1 Bu1) as (L12 & hr1 & Er1 & EL12 & Et12 & Eg12 & Ew12 & Ei12 & Ex12 & Ev12).
  destruct (leave_obs m2 i1 t bt rt P2 N2 T2 C2 Wp2 Wl2 Hi1 Nt2 Ft2 Ut2 Bt2) as (L21 & hr2 & Er2 & EL21 & Et21 & Eg21 & Ew21 & Ei21 & Ex21 & Ev21).
  assert (Stu : same_path (group_of u) (group_of t) = false) by (destruct (same_path _ _) eqn:E; [apply same_path_true in E; congruence | reflexivity]).
  assert (Sut : same_path (group_of t) (group_of u) = false) by (rewrite same_path_sym; assumption).
  assert (Su0 : same_path (group_of u) [] = false) by (destruct (group_of u); [contradiction | reflexivity]).
  assert (St0 : same_path (group_of t) [] = false) by (destruct (group_of t); [contradiction | reflexivity]).
  (* what each first leave leaves of the other block's group and of Root *)
  assert (Fu1' : find_group m1 (group_of u) = find_group m (group_of u)) by (rewrite Eg1, Stu, Su0; reflexivity).
  assert (Ft2' : find_group m2 (group_of t) = find_group m (group_of t)) by (rewrite Eg2, Sut, St0; reflexivity).
  assert (R1 : find_group m1 [] = Some (root_after m (group_of t) Lt0 hr)) by (rewrite Eg1; destruct (group_of t); [contradiction | reflexivity]).
  assert (R2 : find_group m2 [] = Some (root_after m (group_of u) Lu0 hr)) by (rewrite Eg2; destruct (group_of u); [contradiction | reflexivity]).
  rewrite R1 in Er1. injection Er1 as <-. rewrite R2 in Er2. injection Er2 as <-.
  assert (Wu : forall e, In e (awaiting m) -> same_path (fst (fst e)) (group_of u) = true -> negb (same_path (fst (fst e)) (group_of t)) = true).
  { intros e _ E. apply same_path_true in E. rewrite E, Stu. reflexivity. }
  assert (Wt : forall e, In e (awaiting m) -> same_path (fst (fst e)) (group_of t) = true -> negb (same_path (fst (fst e)) (group_of u)) = true).
  { intros e _ E. apply same_path_true in E. rewrite E, Sut. reflexivity. }
  apply alike_by_find; try assumption.
  - assert (Wk : forall g g' a, (forall e, In e (awaiting m) -> same_path (fst (fst e)) g = true -> negb (same_path (fst (fst e)) g') = true) ->
                 woken (unwaited (awaiting m) g') g (Ok 0) a = woken (awaiting m) g (Ok 0) a).
    { intros g g' a H. unfold woken, unwaited. rewrite find_filter_keep_in by assumption. reflexivity. }
    assert (La1 : leave_at m1 (group_of u) = leave_at m (group_of u)) by (unfold leave_at, kind_of, ends_of; rewrite Fu1'; reflexivity).
    assert (La2 : leave_at m2 (group_of t) = leave_at m (group_of t)) by (unfold leave_at, kind_of, ends_of; rewrite Ft2'; reflexivity).
    rewrite Et12, Et21, Ew1, Ew2, La1, La2, Wk, Wk by assumption.
    rewrite Et1 in Hj1 |- *. rewrite Et2 in Hi1 |- *.
    apply (replace_twice (tasks m) i j t u); assumption.
  - rewrite Ew12, Ew21, Ew1, Ew2. unfold unwaited. rewrite !filter_filter_and.
    rewrite (filter_ext (fun x => negb (same_path (fst (fst x)) (group_of t)) && negb (same_path (fst (fst x)) (group_of u)))
                        (fun x => negb (same_path (fst (fst x)) (group_of u)) && negb (same_path (fst (fst x)) (group_of t))))
      by (intro; apply andb_comm). apply Permutation_refl.
  - rewrite Ei12, Ei21, Ei1, Ei2. apply Permutation_refl.
  - rewrite Ex12, Ex21, Ex1, Ex2, filter_comm2. apply up_to_refl. apply aside_alike_refl.
  - rewrite Ev12, Ev21, Ev1, Ev2. apply perm_swap.
  - intro x. rewrite Eg12, Eg21, Eg1, Eg2.
    destruct (same_path x (group_of u)) eqn:Exu.
    { apply same_path_true in Exu. subst x. rewrite ?Stu, ?Su0, ?same_path_refl. exact I. }
    destruct (same_path x (group_of t)) eqn:Ext.
    { apply same_path_true in Ext. subst x. rewrite ?Sut, ?St0, ?same_path_refl. exact I. }
    destruct (same_path x []) eqn:Ex0; [| destruct (find_group m x); [apply group_alike_refl | exact I]].
    unfold root_after, group_alike, layer_alike; simpl. repeat split; try reflexivity.
    + intro f. rewrite EL12, EL21. rewrite !root_joined_opt.
      assert (Ly1 : layer_of m1 (group_of u) = layer_of m (group_of u)) by (unfold layer_of; rewrite Fu1'; reflexivity).
      assert (Ly2 : layer_of m2 (group_of t) = layer_of m (group_of t)) by (unfold layer_of; rewrite Ft2'; reflexivity).
      assert (Lr1 : layer_of m1 [] = Lt0) by (unfold layer_of; rewrite R1; reflexivity).
      assert (Lr2 : layer_of m2 [] = Lu0) by (unfold layer_of; rewrite R2; reflexivity).
      rewrite Ly1, Ly2, Lr1, Lr2, ELt, ELu, !root_joined_opt.
      apply opt_join_comm.
      * intros o0 a0 Eo Ea. apply (leave_fit m (group_of t) f a0 o0); assumption.
      * intros o0 b0 Eo Eb. apply (leave_fit m (group_of u) f b0 o0); assumption.
    + assert (My1 : made_of m1 (group_of u) = made_of m (group_of u)) by (unfold made_of; rewrite Fu1'; reflexivity).
      assert (My2 : made_of m2 (group_of t) = made_of m (group_of t)) by (unfold made_of; rewrite Ft2'; reflexivity).
      rewrite My1, My2. simpl. intro H. rewrite !in_app_iff in H |- *. tauto.
    + assert (My1 : made_of m1 (group_of u) = made_of m (group_of u)) by (unfold made_of; rewrite Fu1'; reflexivity).
      assert (My2 : made_of m2 (group_of t) = made_of m (group_of t)) by (unfold made_of; rewrite Ft2'; reflexivity).
      rewrite My1, My2. simpl. intro H. rewrite !in_app_iff in H |- *. tauto.
Qed.

Lemma resolve_leave m t e g b r : resolve m t e = Leave g b r -> e = eLeave b r /\ g = group_of t.
Proof.
  destruct e; simpl; intro H; try discriminate.
  - destruct (told_decision m (group_of t) c v) as [[] |]; discriminate.
  - destruct (keeps_round m g0 r0 p); discriminate.
  - inversion H; subst. split; reflexivity.
Qed.

(* A task is still there after a leave of another block. *)
Lemma in_leave_tasks m j u b r i t :
  leave_ok m j u -> i <> j -> nth_error (tasks m) i = Some t -> In t (tasks (do_edit m j (Leave (group_of u) b r))).
Proof.
  intros Lk Ne Hi. pose proof Lk as (P & N & T & C & Wp & Wl & Hj & Nu & Fu & Uu & Bu).
  destruct (leave_obs m j u b r P N T C Wp Wl Hj Nu Fu Uu Bu) as (_ & _ & _ & _ & Et & _).
  rewrite Et. apply in_or_app. right. apply (in_without (tasks m) j i); [congruence | assumption].
Qed.

Lemma leave_outside m j u i t : leave_ok m j u -> i <> j -> nth_error (tasks m) i = Some t -> within m (group_of t) (group_of u) = false.
Proof.
  intros (_ & _ & _ & _ & _ & _ & Hj & _ & _ & _ & Bu) Ne Hi. apply block_alone_iff in Bu as [Bt _].
  apply Bt. apply (in_without (tasks m) j i); [congruence | assumption].
Qed.

(* A step that grows what a group reads keeps the group where it was. *)
Lemma grown_up_of m m1 g : grown m m1 g -> tree m1 -> found m1 g -> g <> [] -> up_of m1 g = up_of m g.
Proof.
  intros Gr T1 F1 Ng. pose proof Gr as (T & F & _).
  pose proof (grown_chain m m1 _ Gr) as Ch. rewrite (chain_cons m1 _ T1 F1 Ng), (chain_cons m _ T F Ng) in Ch.
  injection Ch as Ch. destruct (chain_hd m1 (up_of m1 g)) as [r1 E1]. destruct (chain_hd m (up_of m g)) as [r0 E0].
  rewrite E1, E0 in Ch. injection Ch as Ch _. exact Ch.
Qed.

(* The leave of a block, after a step that keeps the block alone. *)
Lemma decide_leave_after m m1 j j1 u e b r :
  wf improve m1 -> sees m1 -> extra m1 -> decide m j u = Some e -> resolve m u e = Leave (group_of u) b r ->
  nth_error (tasks m1) j1 = Some u -> grown m m1 (group_of u) ->
  (block_alone m j (group_of u) = true -> block_alone m1 j1 (group_of u) = true) ->
  decide m1 j1 u = Some e /\ leave_ok m1 j1 u.
Proof.
  intros W1 P1 X1 D Rs Hj1 Gr B. destruct (resolve_leave m u e _ b r Rs) as [-> _].
  assert (Up : up_of m1 (group_of u) = up_of m (group_of u)).
  { pose proof W1 as (T1 & _ & _ & _ & _ & _ & _ & _ & _ & G1 & _).
    assert (Hu1 : In u (tasks m1)) by (eapply nth_error_In; eassumption).
    apply (grown_up_of m m1 _ Gr T1 (tasks_found m1 u G1 Hu1) (proj1 X1 u Hu1)). }
  assert (D1 : decide m1 j1 u = Some (eLeave b r)).
  { apply (decide_grown m m1 j j1 u _ Gr); [| assumption]. intros b' r' _ Ba Uu. split; [apply B, Ba | rewrite Up; exact Uu]. }
  split; [assumption |]. destruct (decide_leave m1 j1 u b r D1) as [rest [Es Ba]].
  apply (leave_ok_of m1 j1 u b rest); assumption.
Qed.

(* Two blocks leave. *)
Lemma meet_leave_leave m i t j u e1 e2 bt rt bu ru :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Leave (group_of t) bt rt -> resolve m u e2 = Leave (group_of u) bu ru ->
  meet (do_edit m i (Leave (group_of t) bt rt)) (do_edit m j (Leave (group_of u) bu ru)).
Proof.
  intros R Ne Hi Hj D1 D2 R1 R2.
  destruct (ctx m R) as (W & P & X). pose proof W as (T & N & _ & _ & _ & _ & _ & _ & _ & G & _).
  pose proof X as (X1 & _).
  destruct (resolve_leave m t e1 _ bt rt R1) as [Ee1 _]. destruct (resolve_leave m u e2 _ bu ru R2) as [Ee2 _].
  destruct (decide_leave m i t bt rt) as [rt' [St Bt]]; [rewrite <- Ee1; assumption |].
  destruct (decide_leave m j u bu ru) as [ru' [Su Bu]]; [rewrite <- Ee2; assumption |].
  pose proof (leave_ok_of m i t bt rt' W P X Hi St Bt) as Lt. pose proof (leave_ok_of m j u bu ru' W P X Hj Su Bu) as Lu.
  set (m1 := do_edit m i (Leave (group_of t) bt rt)). set (m2 := do_edit m j (Leave (group_of u) bu ru)).
  assert (Rm1 : reached m1) by (apply (reached_edit m i t e1); assumption).
  assert (Rm2 : reached m2) by (apply (reached_edit m j u e2); assumption).
  destruct (ctx m1 Rm1) as (W1 & P1 & X1'). destruct (ctx m2 Rm2) as (W2 & P2 & X2').
  assert (N1 : names_once m1) by apply W1. assert (N2 : names_once m2) by apply W2.
  assert (T1 : tree m1) by apply W1. assert (T2 : tree m2) by apply W2.
  assert (C1 : consistent m1) by apply W1. assert (C2 : consistent m2) by apply W2.
  assert (Otu : within m (group_of t) (group_of u) = false) by (apply (leave_outside m j u i t); assumption).
  assert (Out : within m (group_of u) (group_of t) = false) by (apply (leave_outside m i t j u); [| congruence |]; assumption).
  assert (Ng : group_of t <> group_of u) by (intro E; rewrite E, within_refl in Otu; discriminate).
  assert (Hu1 : In u (tasks m1)) by (apply (in_leave_tasks m i t bt rt j u Lt); [congruence | assumption]).
  assert (Ht2 : In t (tasks m2)) by (apply (in_leave_tasks m j u bu ru i t Lu); assumption).
  apply In_nth_error in Hu1 as [j1 Hj1]. apply In_nth_error in Ht2 as [i1 Hi1].
  assert (Fu : found m (group_of u)) by (apply (tasks_found m u G); eapply nth_error_In; eassumption).
  assert (Ft : found m (group_of t)) by (apply (tasks_found m t G); eapply nth_error_In; eassumption).
  destruct (decide_leave_after m m1 j j1 u e2 bu ru W1 P1 X1' D2 R2 Hj1) as [D21 L1].
  { apply grown_leave; try assumption; first [apply W | exact (proj1 (reached_tries improve final whole cells_of shape_of rule declare m R)) |
                                              apply X1; eapply nth_error_In; eassumption]. }
  { intro B. apply (block_alone_leave m i t bt rt j u j1); try assumption; [congruence | apply X1; eapply nth_error_In; eassumption]. }
  destruct (decide_leave_after m m2 i i1 t e1 bt rt W2 P2 X2' D1 R1 Hi1) as [D12 L2].
  { apply grown_leave; try assumption; first [apply W | exact (proj1 (reached_tries improve final whole cells_of shape_of rule declare m R)) |
                                              apply X1; eapply nth_error_In; eassumption]. }
  { intro B. apply (block_alone_leave m j u bu ru i t i1); try assumption. apply X1. eapply nth_error_In; eassumption. }
  assert (R21 : resolve m1 u e2 = Leave (group_of u) bu ru) by (rewrite Ee2; reflexivity).
  assert (R12 : resolve m2 t e1 = Leave (group_of t) bt rt) by (rewrite Ee1; reflexivity).
  pose proof (step_from m1 j1 u e2 _ N1 Hj1 D21 R21) as S21. pose proof (step_from m2 i1 t e1 _ N2 Hi1 D12 R12) as S12.
  apply (meet_from m1 m2 _ _ S21 S12).
  assert (Rm12 : reached (do_edit m1 j1 (Leave (group_of u) bu ru))) by (apply (reached_edit m1 j1 u e2); assumption).
  assert (Rm21 : reached (do_edit m2 i1 (Leave (group_of t) bt rt))) by (apply (reached_edit m2 i1 t e1); assumption).
  apply leave_leave_alike; try assumption; [apply (ctx _ Rm12) | apply (ctx _ Rm21)].
Qed.

(* ------------------------------------------------------------ a leave beside a drop *)

(* No waiter's task runs inside a block's group that is alone. *)
Lemma waiter_outside_block m j u e : leave_ok m j u -> In e (awaiting m) -> within m (group_of (snd e)) (group_of u) = false.
Proof.
  intros (P & N & T & C & Wp & Wl & Hj & Nu & Fu & Uu & Bu) He. apply block_alone_iff in Bu as [_ [Bug _]].
  destruct e as [[a k] w]. simpl. pose proof (Wl _ He) as Fa. simpl in Fa.
  destruct (find_group m a) as [ha |] eqn:Ea; [| contradiction]. pose proof (Wp a k w ha He Ea) as Hw.
  pose proof Ea as Ea'. apply find_group_some in Ea' as [Ina Ga]. rewrite Hw.
  destruct (within m (up ha) (group_of u)) eqn:W; [| reflexivity]. exfalso.
  destruct (list_eq_dec Nat.eq_dec (gid ha) []) as [Z | Z].
  - rewrite <- (up_of_member m ha N Ina), Z in W. pose proof T as (_ & Ur & _). rewrite Ur in W.
    rewrite (within_root_only m (group_of u) T Nu) in W. discriminate.
  - assert (Fa' : found m (gid ha)) by (apply found_iff; exists ha; split; [assumption | reflexivity]).
    assert (Wa : within m (gid ha) (group_of u) = true).
    { rewrite (within_step m (gid ha) _ T Fa' Z), (up_of_member m ha N Ina), W. apply orb_true_r. }
    destruct (list_eq_dec Nat.eq_dec (gid ha) (group_of u)) as [E | E].
    + rewrite <- (up_of_member m ha N Ina), E, Uu in W. rewrite (within_root_only m (group_of u) T Nu) in W. discriminate.
    + pose proof (Bug ha Ina) as B. assert (S : strictly m (gid ha) (group_of u) = true) by (apply strictly_iff; split; assumption).
      congruence.
Qed.

(* A found group inside a block's group that is alone is that group. *)
Lemma inside_block m j u x : leave_ok m j u -> found m x -> within m x (group_of u) = true -> x = group_of u.
Proof.
  intros (P & N & T & C & Wp & Wl & Hj & Nu & Fu & Uu & Bu) F W. apply block_alone_iff in Bu as [_ [Bug _]].
  destruct (list_eq_dec Nat.eq_dec x (group_of u)) as [E | E]; [assumption |]. exfalso.
  destruct (find_group m x) as [h |] eqn:Eh; [| contradiction]. apply find_group_some in Eh as [Inh Gh].
  pose proof (Bug h Inh) as B. rewrite Gh in B. assert (S : strictly m x (group_of u) = true) by (apply strictly_iff; split; assumption).
  congruence.
Qed.

Lemma find_group_drop_all m g w res x :
  asides_fresh m -> names_once m ->
  find_group (ended m g w res) x =
  match List.find (fun h => same_path (gid h) x) (back_groups (back_of m g)) with
  | Some h => Some h
  | None => match find_group m x with Some h => if notin m g x then Some h else None | None => None end
  end.
Proof.
  intros A N. unfold find_group at 1. rewrite (proj1 (proj2 (drop_fields m g w res A))), find_app.
  destruct (List.find _ (back_groups (back_of m g))) as [h |]; [reflexivity |].
  change (List.find (fun h => same_path (gid h) x) (filter (fun h => notin m g (gid h)) (groups m)))
    with (find_group (Machine [] (filter (fun h => notin m g (gid h)) (groups m)) [] [] [] [] [] 0) x).
  rewrite (find_group_filter m (Machine [] (filter (fun h => notin m g (gid h)) (groups m)) [] [] [] [] [] 0) (fun h => notin m g (gid h)) x N eq_refl).
  destruct (find_group m x) as [h |] eqn:E; [| reflexivity]. apply find_group_some in E as [_ ->]. reflexivity.
Qed.

Lemma leave_drop_alike m gt j u w res bu ru j1 :
  let m1 := ended m gt w res in
  let m2 := do_edit m j (Leave (group_of u) bu ru) in
  wf improve m -> wf improve m1 -> gives_back_inside m ->
  leave_ok m j u -> leave_ok m1 j1 u -> within m gt (group_of u) = false ->
  tree m1 -> tree m2 -> names_once m2 -> in_groups m -> gt <> [] -> found m gt ->
  within m (group_of u) gt = false ->
  names_once (do_edit m1 j1 (Leave (group_of u) bu ru)) -> names_once (ended m2 gt w res) ->
  alike (do_edit m1 j1 (Leave (group_of u) bu ru)) (ended m2 gt w res).
Proof.
  intros m1 m2 W W1 I Lu L1 Otu T1 T2 N2 G Nt Ft Out N12 N21.
  pose proof W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Al & A & _).
  pose proof W1 as (_ & N1' & _ & _ & _ & _ & _ & Wl1' & _ & G1 & _ & Al1 & _).
  pose proof Lu as (P & N & T & C & Wp & Wl & Hj & Nu & Fu & Uu & Bu).
  destruct (leave_obs m j u bu ru P N T C Wp Wl Hj Nu Fu Uu Bu) as (L & hr & Er & EL & Et2 & Eg2 & Ew2 & Ei2 & Ex2 & Ev2).
  fold m2 in Et2, Eg2, Ew2, Ei2, Ex2, Ev2.
  pose proof L1 as (P1 & N1 & _ & C1 & Wp1 & Wl1 & Hj1 & Nu1 & Fu1 & Uu1 & Bu1).
  destruct (leave_obs m1 j1 u bu ru P1 N1 T1 C1 Wp1 Wl1 Hj1 Nu1 Fu1 Uu1 Bu1) as (L1' & hr1 & Er1 & EL1 & Et12 & Eg12 & Ew12 & Ei12 & Ex12 & Ev12).
  destruct (drop_fields m gt w res A) as (Dt1 & Dg1 & Dw1 & Di1 & Dx1 & Dv1). fold m1 in Dt1, Dg1, Dw1, Di1, Dx1, Dv1.
  assert (A2 : asides_fresh m2) by (intros x ts gs ws its xs Hx; apply (A x ts gs ws its xs); rewrite Ex2 in Hx; apply filter_In in Hx as [Hx _]; exact Hx).
  destruct (drop_fields m2 gt w res A2) as (Dt21 & Dg21 & Dw21 & Di21 & Dx21 & Dv21).
  set (gu := group_of u) in *.
  assert (Ngu : gt <> gu) by (intro E; rewrite E, within_refl in Otu; discriminate).
  assert (Stu : same_path gt gu = false) by (destruct (same_path gt gu) eqn:E; [apply same_path_true in E; contradiction | reflexivity]).
  assert (Su0 : same_path gu [] = false) by (destruct gu; [contradiction | reflexivity]).
  assert (St0 : same_path gt [] = false) by (destruct gt; [contradiction | reflexivity]).
  (* the drop of gt finds alike what it gives back *)
  assert (Bk : back_of m2 gt = back_of m gt).
  { unfold back_of. rewrite Ex2, find_filter_keep_in; [reflexivity |].
    intros e He Ee. apply same_path_true in Ee. rewrite Ee, Stu. reflexivity. }
  set (B := back_of m gt) in *.
  pose proof (back_inside m gt w res A I) as (Bg & Bt & Bw & Bi & Bx). cbv zeta in Bg, Bt, Bw, Bi, Bx. fold m1 in Bg, Bt, Bw, Bi, Bx. fold B in Bg, Bt, Bw, Bi, Bx.
  assert (Outu : forall x, B <> Saved [] [] [] [] [] -> found m1 x -> within m1 x (up_of m gt) = true -> within m1 x gu = false).
  { intros x Bn Fx Wx. apply (back_apart m gt w res gu x W W1 Ft Nt Fu Otu Out Bn Fx Wx). }
  assert (Nr : notin m gt [] = true) by (unfold notin; rewrite within_root_only by assumption; reflexivity).
  assert (Nu' : notin m gt gu = true) by (unfold notin; rewrite Out; reflexivity).
  assert (Fu1' : find_group m1 gu = find_group m gu) by (subst m1; apply find_group_drop; first [assumption | apply W1]).
  assert (Fr1 : find_group m1 [] = Some hr).
  { subst m1. rewrite find_group_drop; first [assumption | apply W1 | apply T | apply within_root_only; assumption | idtac]. }
  rewrite Fr1 in Er1. injection Er1 as <-.
  assert (W2 : forall x, found m x -> within m x gu = false -> within m2 x gt = within m x gt)
    by (intros x Fx Ox; unfold within; subst m2; unfold gu; rewrite chain_leave by assumption; reflexivity).
  assert (U2 : up_of m2 [] = []).
  { unfold up_of at 1. rewrite Eg2, same_path_sym, Su0. simpl. pose proof T as (_ & Ur & _). unfold up_of in Ur. rewrite Er in Ur. exact Ur. }
  assert (R2 : within m2 [] gt = false).
  { unfold within. rewrite chain_root_any by assumption. simpl. destruct gt; [contradiction | reflexivity]. }
  assert (Ug : forall x, found m x -> within m x gu = true -> x = gu) by (intros; apply (inside_block m j u); assumption).
  apply block_alone_iff in Bu as [But [Bug Bui]].
  (* the waiter of each, unchanged by the other step *)
  assert (Wk1 : woken (awaiting m1) gu (Ok 0) (leave_at m1 gu) = woken (awaiting m) gu (Ok 0) (leave_at m gu)).
  { assert (La : leave_at m1 gu = leave_at m gu) by (unfold leave_at, kind_of, ends_of; rewrite Fu1'; reflexivity).
    rewrite La, Dw1. unfold woken, unwaited. rewrite filter_app, find_app, find_none_intro.
    - rewrite filter_filter_and, find_filter_keep_in; [reflexivity |].
      intros e He Ek. apply same_path_true in Ek. rewrite Ek. apply andb_true_iff. split.
      + apply orb_true_iff. right. unfold notin. rewrite (waiter_up m e gu Wp He Ek Fu), Uu, within_root_only by assumption. reflexivity.
      + rewrite same_path_sym, Stu. reflexivity.
    - intros e He. apply filter_In in He as [He _]. destruct (same_path (fst (fst e)) gu) eqn:Ee; [| reflexivity]. exfalso.
      apply same_path_true in Ee.
      assert (Ina : In e (awaiting m1)) by (rewrite Dw1; unfold unwaited; apply filter_In; split;
                                            [apply in_or_app; left; exact He | rewrite (back_fresh m gt A e He); reflexivity]).
      pose proof (Outu (fst (fst e)) ltac:(intro E; rewrite E in He; contradiction) (Wl1' e Ina) (proj1 (proj1 (Bw e He)))) as O.
      rewrite Ee, within_refl in O. discriminate. }
  assert (Wk2 : woken (awaiting m2) gt res None = woken (awaiting m) gt res None).
  { rewrite Ew2. unfold woken, unwaited. rewrite find_filter_keep_in; [reflexivity |].
    intros e He Ek. apply same_path_true in Ek. rewrite Ek, Stu. reflexivity. }
  apply alike_by_find; try assumption.
  - (* tasks *)
    rewrite Et12, Dt21, Wk1, Wk2, Et2, Bk. rewrite Dt1 in Hj1 |- *.
    set (Wu := woken (awaiting m) gu (Ok 0) (leave_at m gu)) in *.
    set (Wt := woken (awaiting m) gt res None) in *.
    rewrite filter_app, (filter_none_true _ Wu).
    2: { intros x Hx. unfold notin. rewrite (woken_group m gu _ _ x Wp Hx Fu), Uu, R2. reflexivity. }
    match goal with |- Permutation _ (_ ++ _ ++ Wu ++ filter ?q (without j (tasks m))) =>
      replace (filter q (without j (tasks m))) with (filter (fun x => notin m gt (group_of x)) (without j (tasks m)));
        [| apply filter_ext_in] end.
    + assert (Pt : Permutation (Wt ++ back_tasks B ++ filter (fun x => notin m gt (group_of x)) (tasks m))
                               (u :: (Wt ++ back_tasks B ++ filter (fun x => notin m gt (group_of x)) (without j (tasks m))))).
      { assert (Pt' : Permutation (filter (fun x => notin m gt (group_of x)) (tasks m))
                                  (u :: filter (fun x => notin m gt (group_of x)) (without j (tasks m))))
          by (apply filter_keep_one; [assumption | unfold notin; change (group_of u) with gu; rewrite Out; reflexivity]).
        eapply Permutation_trans; [apply Permutation_app_head, Permutation_app_head, Pt' |].
        rewrite !app_assoc. apply Permutation_sym, Permutation_middle. }
      rewrite (without_of_perm _ _ j1 u Hj1 Pt). rewrite !app_assoc. apply Permutation_app_tail.
      rewrite <- (app_assoc Wt), <- !app_assoc. rewrite (app_assoc Wt). apply Permutation_app_comm.
    + intros x Hx. unfold notin. assert (Fx : found m (group_of x)).
      { apply (tasks_found m x G). apply (Permutation_in _ (Permutation_sym (without_perm (tasks m) j u Hj))). right. assumption. }
      rewrite W2 by (try assumption; apply But; assumption). reflexivity.
  - (* waiters *)
    rewrite Ew12, Dw21, Dw1, Ew2, Bk. unfold unwaited. rewrite !filter_app.
    rewrite (filter_none_true _ (back_waiters B)) by (intros e He; rewrite (back_fresh m gt A e He); reflexivity).
    rewrite (filter_none_true _ (back_waiters B)).
    2: { intros e He. assert (Ina : In e (awaiting m1)) by (rewrite Dw1; unfold unwaited; apply filter_In; split;
                                                          [apply in_or_app; left; exact He | rewrite (back_fresh m gt A e He); reflexivity]).
         pose proof (Outu (fst (fst e)) ltac:(intro E; rewrite E in He; contradiction) (Wl1' e Ina) (proj1 (proj1 (Bw e He)))) as O.
         destruct (same_path (fst (fst e)) gu) eqn:Ee; [| reflexivity]. apply same_path_true in Ee. rewrite Ee, within_refl in O. discriminate. }
    apply Permutation_app_head. rewrite !filter_filter_and.
    match goal with |- Permutation (filter ?p ?l) (filter ?q ?l) =>
      replace (filter q l) with (filter p l); [apply Permutation_refl | apply filter_ext_in] end.
    intros e He. assert (Fx : found m (group_of (snd e))) by (apply waiter_found; assumption).
    pose proof (waiter_outside_block m j u e Lu He) as Oe.
    destruct (same_path (fst (fst e)) gt) eqn:K1, (same_path (fst (fst e)) gu) eqn:K2; simpl;
      rewrite ?andb_false_r; try reflexivity.
    rewrite !andb_true_r. unfold notin. rewrite W2 by assumption. reflexivity.
  - (* items *)
    rewrite Ei12, Di21, Di1, Ei2, Bk. apply Permutation_app_head.
    match goal with |- Permutation (filter ?p ?l) (filter ?q ?l) =>
      replace (filter q l) with (filter p l); [apply Permutation_refl | apply filter_ext_in] end.
    intros e He. assert (Fe : found m (fst (fst e))) by (destruct G as [_ Gi]; apply (Gi e He)).
    unfold notin. rewrite W2 by (try assumption; apply Bui; assumption). reflexivity.
  - (* asides *)
    rewrite Ex12, Dx21, Dx1, Ex2, Bk, filter_app.
    rewrite (filter_none_true _ (back_asides B)).
    2: { intros e He. destruct (proj1 Al1 e) as (h & Eh & _); [rewrite Dx1; apply in_or_app; left; exact He |].
         pose proof (Outu (trial_of e) ltac:(intro E; rewrite E in He; contradiction) ltac:(unfold found; rewrite Eh; discriminate) (proj1 (Bx e He))) as O.
         destruct (same_path (trial_of e) gu) eqn:Ee; [| reflexivity]. apply same_path_true in Ee. rewrite Ee, within_refl in O. discriminate. }
    apply up_to_app; [apply up_to_refl, aside_alike_refl |]. rewrite filter_comm2.
    match goal with |- up_to _ (filter ?p ?l) (filter ?q ?l) =>
      replace (filter q l) with (filter p l); [apply up_to_refl, aside_alike_refl | apply filter_ext_in] end.
    intros e He. apply filter_In in He as [He Pe].
    assert (Fe : found m (trial_of e)) by (destruct (proj1 Al e He) as (h & Eh & _); unfold found; rewrite Eh; discriminate).
    unfold notin. rewrite W2; [reflexivity | exact Fe |].
    destruct (within m (trial_of e) gu) eqn:Wg; [| reflexivity]. rewrite (Ug _ Fe Wg), same_path_refl in Pe. discriminate.
  - (* verdicts *)
    rewrite Ev12, Dv21, Dv1. unfold dropped_verdicts. rewrite Ev2.
    assert (K : kind_of m2 gt = kind_of m gt) by (unfold kind_of; rewrite Eg2, Stu, St0; reflexivity).
    rewrite K. destruct (kind_of m gt); try apply Permutation_refl. apply perm_swap.
  - (* each group, by its name *)
    intro x. pose proof (find_group_drop_all m gt w res x A ltac:(apply W)) as F1d. fold m1 B in F1d.
    rewrite Eg12, (find_group_drop_all m2 gt w res x A2 N2), Bk, F1d, Eg2.
    destruct (List.find (fun h => same_path (gid h) x) (back_groups B)) as [h |] eqn:Eb.
    + (* given back: neither the block's group nor Root *)
      apply find_some in Eb as [Hh Eh]. apply same_path_true in Eh.
      assert (Bn : B <> Saved [] [] [] [] []) by (intro E; rewrite E in Hh; contradiction).
      assert (Fh : found m1 x) by (apply found_iff; exists h; split; [rewrite Dg1; apply in_or_app; left; exact Hh | exact Eh]).
      destruct (Bg h Hh) as [Wh Nh]. rewrite Eh in Wh, Nh. fold m1 in Wh.
      assert (Xu : same_path x gu = false).
      { destruct (same_path x gu) eqn:E; [| reflexivity]. apply same_path_true in E. pose proof (Outu x Bn Fh Wh) as O.
        rewrite E, within_refl in O. discriminate. }
      assert (X0 : same_path x [] = false).
      { destruct (same_path x []) eqn:E; [| reflexivity]. apply same_path_true in E. exfalso.
        rewrite E in Wh, Nh. apply Nh.
        apply within_iff in Wh. rewrite (chain_root_any m1) in Wh; [destruct Wh as [E' | []]; exact E' |].
        pose proof T1 as (_ & Ur1 & _). exact Ur1. }
      rewrite Xu, X0. apply group_alike_refl.
    + destruct (same_path x gu) eqn:Exu; [simpl; exact Logic.I |].
      destruct (same_path x []) eqn:Ex0.
      { apply same_path_true in Ex0. subst x. unfold notin. rewrite R2. simpl.
        unfold root_after, group_alike, layer_alike; simpl. repeat split; try reflexivity.
        - intro f. rewrite EL1, EL, !root_joined_opt. unfold layer_of. rewrite Fu1', Fr1, Er. reflexivity.
        - intro H. unfold made_of in H |- *. rewrite Fu1' in H. exact H.
        - intro H. unfold made_of in H |- *. rewrite Fu1'. exact H. }
      destruct (find_group m x) as [h |] eqn:Eh; [| exact Logic.I].
      assert (Fx : found m x) by (unfold found; rewrite Eh; discriminate).
      assert (Ox : within m x gu = false).
      { destruct (within m x gu) eqn:Wx; [| reflexivity]. exfalso. rewrite (Ug x Fx Wx), same_path_refl in Exu. discriminate. }
      unfold notin. rewrite W2 by assumption. destruct (within m x gt); [exact Logic.I | apply group_alike_refl].
Qed.

(* A drop of a group, and a block leaving outside it. *)
Lemma meet_drop_leave m i t j u e1 e2 why bu ru :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Drop (attempt_of m (group_of t)) why -> resolve m u e2 = Leave (group_of u) bu ru ->
  within m (group_of u) (attempt_of m (group_of t)) = false ->
  meet (do_edit m i (Drop (attempt_of m (group_of t)) why)) (do_edit m j (Leave (group_of u) bu ru)).
Proof.
  intros R Ne Hi Hj D1 D2 R1 R2 Out.
  destruct (ctx m R) as (W & P & X). pose proof W as (T & N & _ & _ & _ & Wp & _ & Wl & _ & G & _).
  pose proof X as (X1 & _).
  destruct (resolve_leave m u e2 _ bu ru R2) as [Ee2 _].
  destruct (decide_leave m j u bu ru) as [ru' [Su Bu]]; [rewrite <- Ee2; assumption |].
  pose proof (leave_ok_of m j u bu ru' W P X Hj Su Bu) as Lu.
  assert (Ft0 : found m (group_of t)) by (apply (tasks_found m t G); eapply nth_error_In; eassumption).
  destruct (attempt_of_props m (group_of t) (proj1 W) P Ft0) as (WA & FA & _ & NA & _).
  set (At := attempt_of m (group_of t)) in *.
  set (m1 := do_edit m i (Drop At why)). set (m2 := do_edit m j (Leave (group_of u) bu ru)).
  assert (Rm1 : reached m1) by (apply (reached_edit m i t e1); assumption).
  assert (Rm2 : reached m2) by (apply (reached_edit m j u e2); assumption).
  destruct (ctx m1 Rm1) as (W1 & P1 & X1'). destruct (ctx m2 Rm2) as (W2 & P2 & X2').
  assert (N1 : names_once m1) by apply W1. assert (N2 : names_once m2) by apply W2.
  assert (T1 : tree m1) by apply W1. assert (T2 : tree m2) by apply W2.
  assert (C1 : consistent m1) by apply W1. assert (C2 : consistent m2) by apply W2.
  assert (Fu : found m (group_of u)) by (apply (tasks_found m u G); eapply nth_error_In; eassumption).
  assert (Ft : found m (group_of t)) by (apply (tasks_found m t G); eapply nth_error_In; eassumption).
  assert (Nt : group_of t <> []) by (apply X1; eapply nth_error_In; eassumption).
  assert (Otu : within m (group_of t) (group_of u) = false) by (apply (leave_outside m j u i t); assumption).
  assert (OAu : within m At (group_of u) = false).
  { apply not_true_iff_false. intro E. apply not_true_iff_false in Otu. apply Otu. apply (within_trans m _ At _ T Ft WA E). }
  assert (NAt : At <> []) by (apply NA, Nt).
  assert (Xp : asides_fresh m) by apply W. assert (C : consistent m) by apply W.
  assert (Hu1 : In u (tasks m1)) by (apply in_drop_tasks; [assumption | eapply nth_error_In; eassumption | assumption]).
  assert (Ht2 : In t (tasks m2)) by (apply (in_leave_tasks m j u bu ru i t Lu); assumption).
  apply In_nth_error in Hu1 as [j1 Hj1]. apply In_nth_error in Ht2 as [i1 Hi1].
  destruct (decide_leave_after m m1 j j1 u e2 bu ru W1 P1 X1' D2 R2 Hj1) as [D21 L1].
  { apply grown_drop; first [assumption | exact (sees_reads _ P) | exact (sees_reads _ P1) | exact (sees_makers _ P) | apply W | apply W1]. }
  { intro B. apply (block_alone_drop m At (Some why) (Refused taken_back) j u j1); first [assumption | exact (proj1 P) | apply (reached_gives_back_inside improve final whole cells_of shape_of rule declare m R)]. }
  assert (G2 : grown m m2 (group_of t)) by (apply grown_leave; first [assumption | apply W | exact (proj1 (reached_tries improve final whole cells_of shape_of rule declare m R))]).
  assert (D12 : decide m2 i1 t = Some e1).
  { apply (decide_grown m m2 i i1 t e1 G2); [| assumption]. intros b r E. exfalso. apply (resolve_not_leave m t e1 _ why R1 b r E). }
  assert (R21 : resolve m1 u e2 = Leave (group_of u) bu ru) by (rewrite Ee2; reflexivity).
  assert (R12 : resolve m2 t e1 = Drop At why) by (apply (resolve_drop_grown m m2 t e1 _ why C ltac:(apply W2) G2 R1)).
  pose proof (step_from m1 j1 u e2 _ N1 Hj1 D21 R21) as S21. pose proof (step_from m2 i1 t e1 _ N2 Hi1 D12 R12) as S12.
  apply (meet_from m1 m2 _ _ S21 S12).
  assert (Rm12 : reached (do_edit m1 j1 (Leave (group_of u) bu ru))) by (apply (reached_edit m1 j1 u e2); assumption).
  assert (Rm21 : reached (do_edit m2 i1 (Drop At why))) by (apply (reached_edit m2 i1 t e1); assumption).
  apply (leave_drop_alike m At j u (Some why) (Refused taken_back) bu ru j1); try first [assumption | exact (proj1 P) | apply (reached_gives_back_inside improve final whole cells_of shape_of rule declare m R)];
    try (apply (leave_outside m j u i t); assumption);
    [apply (ctx _ Rm12) | apply (ctx _ Rm21)].
Qed.

(* ------------------------------------------------------------ a leave beside a simple step *)

Lemma opt_alike_refl o : opt_alike o o.
Proof. destruct o; simpl; [apply group_alike_refl | exact I]. Qed.

Lemma fresh_not_found m ng x : fresh m ng -> found m x -> List.find (fun h => same_path (gid h) x) ng = None.
Proof.
  intros Fr F. apply find_none_intro. intros h Hh. destruct (same_path (gid h) x) eqn:E; [| reflexivity].
  apply same_path_true in E. exfalso. apply F. rewrite <- E. apply Fr. assumption.
Qed.

Lemma leave_simple_alike m i t ts gn k ng nw ni j u bu ru j1 i1 :
  let m1 := do_edit m i (Simple ts gn k ng nw ni) in
  let m2 := do_edit m j (Leave (group_of u) bu ru) in
  i <> j -> nth_error (tasks m) i = Some t -> simple_from m t ts gn k ng nw ni -> leave_ok m j u -> leave_ok m1 j1 u ->
  nth_error (tasks m2) i1 = Some t -> in_groups m -> group_of t <> [] ->
  names_once (do_edit m1 j1 (Leave (group_of u) bu ru)) -> names_once (do_edit m2 i1 (Simple ts gn k ng nw ni)) ->
  alike (do_edit m1 j1 (Leave (group_of u) bu ru)) (do_edit m2 i1 (Simple ts gn k ng nw ni)).
Proof.
  intros m1 m2 Ne Hi Sf Lu L1 Hi1 G Nt N12 N21.
  pose proof Lu as (P & N & T & C & Wp & Wl & Hj & Nu & Fu & Uu & Bu). pose proof P as (Pi & Px & _).
  pose proof (simple_fresh m t ts gn k ng nw ni Sf) as Fr. pose proof Sf as (_ & _ & Snw & Sk & _).
  assert (Otu : within m (group_of t) (group_of u) = false) by (apply (leave_outside m j u i t); assumption).
  assert (Ngu : group_of t <> group_of u) by (intro E; rewrite E, within_refl in Otu; discriminate).
  destruct (leave_obs m j u bu ru P N T C Wp Wl Hj Nu Fu Uu Bu) as (L & hr & Er & EL & Et2 & Eg2 & Ew2 & Ei2 & Ex2 & Ev2).
  fold m2 in Et2, Eg2, Ew2, Ei2, Ex2, Ev2.
  pose proof L1 as (P1 & N1 & T1 & C1 & Wp1 & Wl1 & Hj1 & Nu1 & Fu1 & Uu1 & Bu1).
  destruct (leave_obs m1 j1 u bu ru P1 N1 T1 C1 Wp1 Wl1 Hj1 Nu1 Fu1 Uu1 Bu1) as (L1' & hr1 & Er1 & EL1 & Et12 & Eg12 & Ew12 & Ei12 & Ex12 & Ev12).
  assert (Fr0 : found m []) by apply T.
  assert (AN : forall h, gid h <> group_of t -> at_name gn k h = h).
  { intros h E. destruct Sk as [-> | ->]; [apply at_name_none |]. unfold at_name.
    destruct (same_path (gid h) (group_of t)) eqn:S; [apply same_path_true in S; contradiction | reflexivity]. }
  assert (F1 : forall x, found m x -> x <> group_of t -> find_group m1 x = find_group m x).
  { intros x Fx Ex. unfold m1. rewrite find_group_simple_old by assumption. destruct (find_group m x) as [h |] eqn:Eh; [| reflexivity].
    simpl. rewrite AN; [reflexivity |]. apply find_group_some in Eh as [_ ->]. assumption. }
  assert (Fu1' : find_group m1 (group_of u) = find_group m (group_of u)) by (apply F1; [assumption | congruence]).
  assert (Fr1 : find_group m1 [] = find_group m []) by (apply F1; [assumption | intro E; apply Nt; symmetry; assumption]).
  rewrite Fr1, Er in Er1. injection Er1 as <-.
  assert (Kw : forall e, In e nw -> same_path (fst (fst e)) (group_of u) = false).
  { intros e He. destruct (Snw e He) as [_ [h [Eh Ek]]]. rewrite Ek. pose proof Sf as (_ & [E' | [h' [E' [_ Fh]]]] & _); rewrite Eh in E'; [discriminate |].
    injection E' as <-. rewrite same_path_sym. apply (not_found_ne m _ _ Fu Fh). }
  apply alike_by_find; try assumption.
  - assert (La : leave_at m1 (group_of u) = leave_at m (group_of u)) by (unfold leave_at, kind_of, ends_of; rewrite Fu1'; reflexivity).
    rewrite Et12, La. simpl. rewrite woken_app by assumption. rewrite Et2. rewrite Et2 in Hi1. simpl in Hj1.
    apply (replace_twice (tasks m) i j t u); assumption.
  - rewrite Ew12. simpl. unfold unwaited. rewrite filter_app, (filter_ext_in _ (fun _ => true) nw), filter_true.
    + rewrite Ew2. apply Permutation_refl.
    + intros e He. rewrite Kw by assumption. reflexivity.
  - rewrite Ei12. simpl. rewrite Ei2. reflexivity.
  - rewrite Ex12. simpl. rewrite Ex2. apply up_to_refl. apply aside_alike_refl.
  - rewrite Ev12. simpl. rewrite Ev2. reflexivity.
  - assert (F1x : forall x, find_group m1 x = match List.find (fun h => same_path (gid h) x) ng with
                                              | Some h => Some h | None => option_map (at_name gn k) (find_group m x) end)
      by (intro x; unfold m1; apply find_group_simple).
    intro x. rewrite Eg12, F1x, find_group_simple, Eg2.
    destruct (same_path x (group_of u)) eqn:Exu.
    { apply same_path_true in Exu. subst x. rewrite (fresh_not_found m ng _ Fr Fu). simpl. exact I. }
    destruct (same_path x []) eqn:Ex0.
    { apply same_path_true in Ex0. subst x. rewrite (fresh_not_found m ng _ Fr Fr0). simpl.
      rewrite AN by (simpl; apply find_group_some in Er as [_ ->]; intro E; apply Nt; symmetry; assumption).
      unfold root_after, group_alike, layer_alike; simpl. repeat split; try reflexivity.
      - intro f. rewrite EL1, EL, !root_joined_opt. unfold layer_of. rewrite Fu1', Fr1. reflexivity.
      - intro H. unfold made_of in H |- *. rewrite Fu1' in H. exact H.
      - intro H. unfold made_of in H |- *. rewrite Fu1'. exact H. }
    apply opt_alike_refl.
Qed.

(* A tell decides the same where what it is judged against is under a
   bound above the told value too. *)
Lemma told_same_bound m m' g c v z :
  consistent m' -> chain m' g = chain m g -> (forall x, In x (chain m g) -> kind_of m' x = kind_of m x) ->
  find (layer_of m' g) c = find (layer_of m g) c -> told_decision m g c v <> None ->
  (forall a, In a (on_groups m' (upto_round m' (chain m' g)) c) -> below c a z) -> below c v z ->
  told_decision m' g c v = told_decision m g c v.
Proof.
  intros C' Ec K Eg Nn B Bv. unfold Respect.told_decision in *.
  assert (Eu : upto_round m' (chain m' g) = upto_round m (chain m g)) by (rewrite Ec; apply upto_round_kinds_in; exact K).
  assert (Fit' : match held_in improve m' (upto_round m' (chain m' g)) c with Some w => match improve c w v with Some _ => true | None => false end | None => true end = true).
  { fold (judged m' g c). pose proof (judged_join m' g c C') as J. destruct (judged m' g c) as [w |]; [| reflexivity].
    assert (Uw : below c w z).
    { apply (join_all_least c _ w z J). exact B. }
    destruct (join_least c w v z Uw Bv) as [x [Ex _]]. rewrite Ex. reflexivity. }
  rewrite Fit', Eg. rewrite Eu in Fit'.
  destruct (match held_in improve m (upto_round m (chain m g)) c with Some w => _ | None => true end); [reflexivity |].
  exfalso. apply Nn. reflexivity.
Qed.

Lemma told_some m g c v d :
  told_decision m g c v = Some d ->
  (exists x, d = Some x /\ below c v x /\
     (forall o, find (layer_of m g) c = Some o -> below c o x)) \/
  (d = None /\ exists o, find (layer_of m g) c = Some o /\ below c v o).
Proof.
  unfold Respect.told_decision. intro H. destruct (negb _); [discriminate |].
  destruct (find (layer_of m g) c) as [o |] eqn:Eo.
  - destruct (improve c o v) as [x |] eqn:Ex; [| discriminate]. destruct (join_upper c o v x Ex) as [U1 U2].
    destruct (Nat.eqb x o) eqn:E; injection H as <-.
    + right. apply Nat.eqb_eq in E. subst x. split; [reflexivity | exists o; split; [reflexivity | assumption]].
    + left. exists x. split; [reflexivity |]. split; [assumption |]. intros o' E'. injection E' as <-. assumption.
  - injection H as <-. left. exists v. split; [reflexivity |]. split; [apply up_refl | discriminate].
Qed.

(* A simple step and a block leaving outside it. *)
Lemma meet_simple_leave m i t j u e1 e2 ts gn k ng nw ni bu ru :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Simple ts gn k ng nw ni -> resolve m u e2 = Leave (group_of u) bu ru ->
  meet (do_edit m i (Simple ts gn k ng nw ni)) (do_edit m j (Leave (group_of u) bu ru)).
Proof.
  intros R Ne Hi Hj D1 D2 R1 R2.
  destruct (ctx m R) as (W & P & X). pose proof W as (T & N & O & _ & _ & Wp & _ & Wl & _ & G & _ & _ & _ & _ & _ & _ & C).
  pose proof X as (X1 & _).
  destruct (resolve_leave m u e2 _ bu ru R2) as [Ee2 _].
  destruct (decide_leave m j u bu ru) as [ru' [Su Bu]]; [rewrite <- Ee2; assumption |].
  pose proof (leave_ok_of m j u bu ru' W P X Hj Su Bu) as Lu.
  set (m1 := do_edit m i (Simple ts gn k ng nw ni)). set (m2 := do_edit m j (Leave (group_of u) bu ru)).
  assert (Rm1 : reached m1) by (apply (reached_edit m i t e1); assumption).
  assert (Rm2 : reached m2) by (apply (reached_edit m j u e2); assumption).
  destruct (ctx m1 Rm1) as (W1 & P1 & X1'). destruct (ctx m2 Rm2) as (W2 & P2 & X2').
  assert (N1 : names_once m1) by apply W1. assert (N2 : names_once m2) by apply W2.
  assert (T1 : tree m1) by apply W1. assert (T2 : tree m2) by apply W2.
  assert (C1 : consistent m1) by apply W1. assert (C2 : consistent m2) by apply W2. assert (O1 : one_maker m1) by apply W1.
  pose proof (resolve_simple m i t e1 ts gn k ng nw ni P X Hi D1 R1 N1) as Sf. pose proof (simple_fresh m t ts gn k ng nw ni Sf) as Fr.
  assert (Fu : found m (group_of u)) by (apply (tasks_found m u G); eapply nth_error_In; eassumption).
  assert (Ft : found m (group_of t)) by (apply (tasks_found m t G); eapply nth_error_In; eassumption).
  assert (Nt : group_of t <> []) by (apply X1; eapply nth_error_In; eassumption).
  assert (Otu : within m (group_of t) (group_of u) = false) by (apply (leave_outside m j u i t); assumption).
  destruct (nth_replace_other m i j ts u Ne Hj) as [j1 Hj1]. change (tasks (replace m i ts)) with (tasks m1) in Hj1.
  assert (Ht2 : In t (tasks m2)) by (apply (in_leave_tasks m j u bu ru i t Lu); assumption).
  apply In_nth_error in Ht2 as [i1 Hi1].
  destruct (decide_leave_after m m1 j j1 u e2 bu ru W1 P1 X1' D2 R2 Hj1) as [D21 L1].
  { apply grown_simple; try assumption; first [exact (sees_reads _ P) | exact (sees_reads _ P1) | apply W1 | apply Sf]. }
  { intro B. apply (block_alone_simple m i j t u ts gn k ng nw ni j1); assumption. }
  assert (G2 : grown m m2 (group_of t)) by (apply grown_leave; first [assumption | apply W | exact (proj1 (reached_tries improve final whole cells_of shape_of rule declare m R))]).
  assert (D12 : decide m2 i1 t = Some e1).
  { apply (decide_grown m m2 i i1 t e1 G2); [| assumption]. intros b r E. exfalso. apply (resolve_simple_not_leave m t e1 _ _ _ _ _ _ R1 b r E). }
  assert (R21 : resolve m1 u e2 = Leave (group_of u) bu ru) by (rewrite Ee2; reflexivity).
  pose proof (step_from m1 j1 u e2 _ N1 Hj1 D21 R21) as S21.
  assert (Ngu : group_of t <> group_of u) by (intro E; rewrite E, within_refl in Otu; discriminate).
  set (m12 := do_edit m1 j1 (Leave (group_of u) bu ru)).
  assert (Rm12 : reached m12) by (apply (reached_edit m1 j1 u e2); assumption).
  destruct (ctx m12 Rm12) as (W12 & P12 & _). assert (C12 : consistent m12) by apply W12. assert (T12 : tree m12) by apply W12.
  assert (R12 : resolve m2 t e1 = Simple ts gn k ng nw ni).
  { rewrite <- R1. destruct e1 as [| | c v ts0 | g r p | | | | |]; try reflexivity;
      [| unfold resolve; rewrite (keeps_round_same m m2 g r p); [reflexivity |];
         destruct (decide_main m i t g r p D1) as [rest St]; rewrite <- (decide_main_group m i t g r p D1);
         destruct (find_leave m j u bu ru (group_of t) Lu) as (L & hr & Er & _ & Eg); fold m2 in Eg; unfold kind_of; rewrite Eg;
         destruct (same_path (group_of t) (group_of u)) eqn:S; [apply same_path_true in S; contradiction |];
         destruct (same_path (group_of t) []) eqn:S0; [apply same_path_true in S0; rewrite S0, Er; reflexivity | reflexivity]
       | simpl in R1; discriminate].
    unfold resolve. cbv beta iota. rewrite (attempt_of_grown m m2 _ G2).
    assert (Ed : told_decision m2 (group_of t) c v = told_decision m (group_of t) c v); [| rewrite Ed; reflexivity].
    simpl in R1. destruct (told_decision m (group_of t) c v) as [d |] eqn:Ed0; [| discriminate].
    pose proof L1 as (_ & _ & _ & _ & _ & _ & _ & Nu1 & Fu1 & Uu1 & Bu1).
    assert (Ftm1 : found m1 (group_of t)) by (unfold m1; apply found_simple; assumption).
    assert (Ot1 : within m1 (group_of t) (group_of u) = false) by (unfold m1; rewrite within_simple; assumption).
    assert (Ec2 : chain m2 (group_of t) = chain m (group_of t)) by (apply chain_leave; assumption).
    assert (Ec12 : chain m12 (group_of t) = chain m (group_of t)).
    { unfold m12. rewrite chain_leave by assumption. unfold m1. apply chain_simple; assumption. }
    assert (Gm1 : grown m m1 (group_of t)) by (apply grown_simple; try assumption; first [exact (sees_reads _ P) | exact (sees_reads _ P1) | apply W1 | apply Sf]).
    pose proof Gm1 as (_ & _ & _ & _ & _ & Lg1 & _).
    assert (Lm1 : forall y, found m y -> y <> group_of t -> layer_of m1 y = layer_of m y).
    { intros y Fy Ny. unfold layer_of. unfold m1. rewrite find_group_simple_old by assumption.
      destruct (find_group m y) as [h |] eqn:Eh; [| reflexivity]. simpl. unfold at_name.
      destruct Sf as (_ & _ & _ & [-> | ->] & _); [destruct (same_path _ _); reflexivity |].
      apply find_group_some in Eh as [_ Gh]. destruct (same_path (gid h) (group_of t)) eqn:S; [| reflexivity].
      apply same_path_true in S. congruence. }
    assert (Fr0 : found m []) by apply T.
    assert (Sx : forall x, In x (chain m (group_of t)) -> same_path x (group_of u) = false).
    { intros x Hx. destruct (same_path x (group_of u)) eqn:E; [| reflexivity]. apply same_path_true in E. subst x.
      exfalso. assert (W0 : within m (group_of t) (group_of u) = true) by (apply within_iff; assumption). congruence. }
    (* along the chain, the simple step only grew the layers *)
    assert (Gl : forall x a, In x (chain m2 (group_of t)) -> find (layer_of m2 x) c = Some a ->
                             exists a', find (layer_of m12 x) c = Some a' /\ below c a a').
    { intros x a Hx E. rewrite Ec2 in Hx.
      destruct (find_leave m j u bu ru x Lu) as (L & hr & Er & EL & Eg). fold m2 in Eg.
      destruct (find_leave m1 j1 u bu ru x L1) as (L' & hr' & Er' & EL' & Eg'). fold m12 in Eg'.
      unfold layer_of in E |- *. rewrite Eg, (Sx x Hx) in E. rewrite Eg', (Sx x Hx).
      destruct (same_path x []) eqn:E0.
      - simpl in E |- *. rewrite EL in E. rewrite EL'. exists a. split; [| apply up_refl].
        rewrite <- E, !root_joined_opt. rewrite (Lm1 (group_of u) Fu), (Lm1 [] Fr0); [reflexivity | | ]; intro Q; [apply Nt | apply Ngu]; congruence.
      - fold (layer_of m x) in E. fold (layer_of m1 x). apply (Lg1 x c a Hx E). }
    assert (Ng0 : same_path (group_of t) [] = false) by (destruct (group_of t); [contradiction | reflexivity]).
    assert (Hg12 : forall y, find (layer_of m1 (group_of t)) c = Some y -> below c y (match judged m12 (group_of t) c with Some z => z | None => y end)
                                                                         /\ judged m12 (group_of t) c <> None).
    { intros y Ey. pose proof (judged_join m12 (group_of t) c C12) as J.
      assert (Iy : In y (on_groups m12 (upto_round m12 (chain m12 (group_of t))) c)).
      { apply in_on_groups. exists (group_of t). split; [apply upto_round_head |].
        destruct (find_leave m1 j1 u bu ru (group_of t) L1) as (L' & hr' & _ & _ & Eg'). fold m12 in Eg'.
        unfold layer_of in Ey |- *. rewrite Eg', Ng0. destruct (same_path (group_of t) (group_of u)) eqn:S;
          [apply same_path_true in S; contradiction | exact Ey]. }
      destruct (judged m12 (group_of t) c) as [z |]; [| apply join_all_nil in J; rewrite J in Iy; contradiction].
      split; [apply (join_all_upper c _ z J y Iy) | discriminate]. }
    (* the told value is under what the layer of the task's group holds after the step *)
    assert (Vy : exists y, find (layer_of m1 (group_of t)) c = Some y /\ below c v y).
    { destruct (told_some m (group_of t) c v d Ed0) as [(x1 & -> & Vx & _) | (-> & o & Eo & Vo)].
      - simpl in R1. injection R1 as <- <- <- <- <-. exists x1. split; [| assumption].
        unfold layer_of, m1. rewrite find_group_simple_old by assumption. destruct (find_group m (group_of t)) as [h |] eqn:Eh; [| exfalso; apply Ft; assumption].
        simpl. unfold at_name. apply find_group_some in Eh as [_ ->]. rewrite same_path_refl. simpl. rewrite Nat.eqb_refl. reflexivity.
      - simpl in R1. injection R1 as <- <- <- <- <-. exists o. split; [| assumption].
        unfold layer_of, m1. rewrite find_group_simple_old by assumption.
        unfold layer_of in Eo. destruct (find_group m (group_of t)); [simpl; rewrite at_name_none; exact Eo | discriminate]. }
    destruct Vy as (y & Ey & Vy). destruct (Hg12 y Ey) as [Yz Nz].
    destruct (judged m12 (group_of t) c) as [z |] eqn:Hz; [| contradiction].
    assert (K2 : forall x, In x (chain m (group_of t)) -> kind_of m2 x = kind_of m x).
    { intros x Hx. destruct (find_leave m j u bu ru x Lu) as (L & hr & Er & _ & Eg). fold m2 in Eg.
      unfold kind_of. rewrite Eg, (Sx x Hx). destruct (same_path x []) eqn:E0; [apply same_path_true in E0; subst x; rewrite Er; reflexivity | reflexivity]. }
    assert (K12 : forall x, In x (chain m (group_of t)) -> kind_of m12 x = kind_of m x).
    { intros x Hx. destruct (find_leave m1 j1 u bu ru x L1) as (L & hr & Er & _ & Eg). fold m12 in Eg.
      assert (Fx : found m x) by (apply (chain_found m _ x T Ft Hx)).
      transitivity (kind_of m1 x); [| unfold m1; apply kind_of_simple; assumption].
      unfold kind_of at 1. rewrite Eg, (Sx x Hx). destruct (same_path x []) eqn:E0; [apply same_path_true in E0; subst x; unfold kind_of; rewrite Er; reflexivity | reflexivity]. }
    rewrite <- Ed0. apply (told_same_bound m m2 (group_of t) c v z); try assumption.
    - destruct (find_leave m j u bu ru (group_of t) Lu) as (L & hr & _ & _ & Eg). fold m2 in Eg.
      unfold layer_of. rewrite Eg, Ng0. destruct (same_path (group_of t) (group_of u)) eqn:S; [apply same_path_true in S; contradiction | reflexivity].
    - rewrite Ed0. discriminate.
    - intros a Ha. pose proof (judged_join m2 (group_of t) c C2) as J2.
      destruct (judged m2 (group_of t) c) as [w |] eqn:Hw; [| apply join_all_nil in J2; rewrite J2 in Ha; contradiction].
      apply up_trans with w; [apply (join_all_upper c _ w J2 a Ha) |].
      destruct (judged_grows m2 m12 (group_of t) c w C2 C12) as [w' [Hw' U]].
      + rewrite Ec12, Ec2. apply upto_round_kinds_in. intros x Hx. rewrite (K12 x Hx), (K2 x Hx). reflexivity.
      + intros x a0 Hx E0. apply Gl; [apply (upto_round_within m2 _ x Hx) | exact E0].
      + exact Hw.
      + rewrite Hz in Hw'. injection Hw' as <-. assumption.
    - apply up_trans with y; assumption. }
  apply (meet_from m1 m2 _ (do_edit m2 i1 (Simple ts gn k ng nw ni)) S21).
  - apply (step_from m2 i1 t e1); assumption.
  - assert (Rm21 : reached (do_edit m2 i1 (Simple ts gn k ng nw ni))) by (apply (reached_edit m2 i1 t e1); assumption).
    apply (leave_simple_alike m i t ts gn k ng nw ni j u bu ru j1 i1); try assumption; [apply W12 | apply (ctx _ Rm21)].
Qed.

(* ------------------------------------------------------------ two tells of one fact *)

Lemma nodup_flat_map_one {A} (f : A -> list nat) l x y b :
  NoDup (flat_map f l) -> In x l -> In y l -> f x = [b] -> f y = [b] -> x = y \/ False.
Proof.
  induction l as [| z l IH]; intros N Hx Hy Fx Fy; [contradiction |]. simpl in N.
  destruct Hx as [<- | Hx], Hy as [<- | Hy]; [left; reflexivity | | | apply IH; try assumption; eapply NoDup_app_remove_l; eassumption].
  - exfalso. rewrite Fx in N. simpl in N. inversion N as [| ? ? Hb _]; subst. apply Hb. apply in_flat_map. exists y. rewrite Fy. split; [assumption | left; reflexivity].
  - exfalso. rewrite Fy in N. simpl in N. inversion N as [| ? ? Hb _]; subst. apply Hb. apply in_flat_map. exists x. rewrite Fx. split; [assumption | left; reflexivity].
Qed.

(* Between a group and a group further out that a tell in it is judged
   against, on the way to its frame, the group right under the outer one
   is a trial. *)
Lemma line_trial m gu gt :
  tree m -> found m gt -> In gu (to_frame m gt) -> In gu (upto_round m (chain m gt)) -> gu <> gt ->
  exists y, found m y /\ y <> [] /\ up_of m y = gu /\ kind_of m y = Trial.
Proof.
  intros T Fg. pattern gt. apply (tree_ind m); try assumption.
  - intros Hf _ N. unfold to_frame in Hf. rewrite chain_root in Hf by exact T. simpl in Hf.
    destruct (through m []); destruct Hf as [E | Hf]; try (exfalso; apply N; symmetry; exact E); contradiction.
  - intros y Fy Ny IH Hf Hr N. unfold to_frame in Hf. rewrite (chain_cons m y T Fy Ny) in Hf, Hr. simpl in Hf, Hr.
    unfold through in Hf. revert Hf Hr. destruct (kind_of m y) eqn:Ky; intros Hf Hr;
      try (destruct Hf as [E | []]; exfalso; apply N; symmetry; exact E);
      try (destruct Hr as [E | []]; exfalso; apply N; symmetry; exact E).
    destruct Hf as [E | Hf]; [exfalso; apply N; symmetry; exact E |].
    destruct Hr as [E | Hr]; [exfalso; apply N; symmetry; exact E |].
    destruct (list_eq_dec Nat.eq_dec (up_of m y) gu) as [Eu | Nu].
    + exists y. split; [exact Fy | split; [exact Ny | split; [exact Eu | exact Ky]]].
    + apply IH; [exact Hf | exact Hr | intro E; apply Nu; symmetry; exact E].
Qed.

Lemma hd_filter_upto m d l :
  (filter (fun h => negb (through m h)) l = [] -> In d (upto_frame m l)) ->
  In (hd d (filter (fun h => negb (through m h)) l)) (upto_frame m l).
Proof.
  induction l as [| x l IH]; intro H; simpl in *; [apply H; reflexivity |].
  destruct (through m x) eqn:Tx; simpl in *.
  - destruct (filter (fun h => negb (through m h)) l) as [| y r] eqn:E; simpl.
    + apply H. reflexivity.
    + right. apply IH. discriminate.
  - left. reflexivity.
Qed.

Lemma frame_of_to_frame m g : In (frame_of m g) (to_frame m g).
Proof.
  unfold frame_of, to_frame. apply hd_filter_upto. intros _. destruct (chain_hd m g) as [r E]. rewrite E. simpl.
  destruct (through m g); left; reflexivity.
Qed.

(* Two tasks' groups where a fact is made here, one judged against the
   other: they are one. The groups between a task and its frame are
   trials or rounds, and a tell is judged out to the first round; a frame
   with a trial open holds no task. *)
Lemma same_maker m t u c :
  sees m -> wf improve m -> In t (tasks m) -> In u (tasks m) ->
  made_here m (group_of t) c = true -> made_here m (group_of u) c = true ->
  In (group_of u) (upto_round m (chain m (group_of t))) -> group_of t = group_of u.
Proof.
  intros P W Ht Hu H1 H2 Hr. pose proof W as (T & N & O & _ & _ & _ & _ & _ & _ & G & _ & _ & _ & _ & _ & [Ot _] & _).
  assert (Ft : found m (group_of t)) by (apply (tasks_found m t G Ht)).
  assert (Fu : found m (group_of u)) by (apply (tasks_found m u G Hu)).
  assert (M : exists M, In M (to_frame m (group_of t)) /\ In M (to_frame m (group_of u))).
  { unfold made_here in H1, H2. destruct (fact_of_code c) as [b n | c'].
    - exists (frame_of m (group_of t)). split; [apply frame_of_to_frame |].
      replace (frame_of m (group_of t)) with (frame_of m (group_of u)); [apply frame_of_to_frame |].
      unfold kind_of in H1, H2.
      destruct (find_group m (frame_of m (group_of t))) as [h1 |] eqn:E1; [| discriminate].
      destruct (find_group m (frame_of m (group_of u))) as [h2 |] eqn:E2; [| discriminate].
      apply find_group_some in E1 as [In1 G1]. apply find_group_some in E2 as [In2 G2].
      destruct (kind h1) as [| q1 | b1 | | | q1 k1 x1 s1] eqn:K1; try discriminate.
      destruct (kind h2) as [| q2 | b2 | | | q2 k2 x2 s2] eqn:K2; try discriminate.
      apply Nat.eqb_eq in H1, H2.
      assert (Eh : h1 = h2).
      { pose proof (nodup_flat_map_one (fun h => match kind h with Try b => [b] | _ => [] end) (groups m) h1 h2 b Ot In1 In2) as Hd.
        cbv beta in Hd. rewrite K1, K2, <- H1, <- H2 in Hd. destruct (Hd eq_refl eq_refl) as [E | []]. exact E. }
      rewrite <- G1, <- G2, Eh. reflexivity.
    - apply existsb_exists in H1 as [x1 [Hx1 E1]], H2 as [x2 [Hx2 E2]]. apply existsb_eqb_in in E1, E2.
      exists x1. split; [exact Hx1 |]. rewrite (one_maker_of m c' x1 x2 O E1 E2). exact Hx2. }
  destruct M as (M & Mt & Mu).
  destruct (list_eq_dec Nat.eq_dec (group_of t) (group_of u)) as [E | Ne]; [exact E | exfalso].
  assert (Gt : In (group_of u) (to_frame m (group_of t))).
  { apply (to_frame_between m (group_of t) M (group_of u) T Ft Mt (upto_round_within m _ _ Hr)). apply (to_frame_in_chain m _ M Mu). }
  destruct (line_trial m (group_of u) (group_of t) T Ft Gt Hr (not_eq_sym Ne)) as (y & Fy & Ny & Uy & Ky).
  destruct (trial_frame m y W Fy Ny Ky) as [Nt _]. apply (Nt u Hu). symmetry. exact Uy.
Qed.

Lemma told_not_none_bound m g c v z :
  consistent m -> (forall a, In a (on_groups m (upto_round m (chain m g)) c) -> below c a z) -> below c v z ->
  told_decision m g c v <> None.
Proof.
  intros C B Bv. unfold Respect.told_decision. fold (judged m g c).
  pose proof (judged_join m g c C) as J.
  assert (Fit : match judged m g c with Some w => match improve c w v with Some _ => true | None => false end | None => true end = true).
  { destruct (judged m g c) as [w |]; [| reflexivity]. pose proof (join_all_least c _ w z J B) as Uw.
    destruct (join_least c w v z Uw Bv) as [x [Ex _]]. rewrite Ex. reflexivity. }
  rewrite Fit. simpl. destruct (find (layer_of m g) c) as [o |] eqn:Eo; [| discriminate].
  assert (Io : In o (on_groups m (upto_round m (chain m g)) c)) by (apply in_on_groups; exists g; split; [apply upto_round_head | assumption]).
  destruct (join_least c o v z (B o Io) Bv) as [x [Ex _]]. rewrite Ex. destruct (Nat.eqb x o); discriminate.
Qed.

(* What a machine holds along the chain of [g]: what [m] holds, but in [g], where it holds [a] of [c]. *)
Definition only_at (m m' : machine) g c (a : option nat) :=
  chain m' g = chain m g /\ (forall x, In x (chain m g) -> x <> g -> find (layer_of m' x) c = find (layer_of m x) c) /\
  find (layer_of m' g) c = a /\ (forall x, In x (chain m g) -> kind_of m' x = kind_of m x).

(* A tell in [g] is not refused where another machine that only changed [g]
   is consistent and holds there at least what this one does and the told
   value. *)
Lemma told_not_none_from m m' m'' g c v a b :
  consistent m' -> consistent m'' -> only_at m m' g c a -> only_at m m'' g c (Some b) ->
  (forall a0, a = Some a0 -> below c a0 b) -> below c v b -> told_decision m' g c v <> None.
Proof.
  intros C' C'' (E' & L' & A' & K') (E'' & L'' & B'' & K'') Ab Vb.
  pose proof (judged_join m'' g c C'') as J.
  assert (Ib : In b (on_groups m'' (upto_round m'' (chain m'' g)) c)) by (apply in_on_groups; exists g; split; [apply upto_round_head | assumption]).
  destruct (judged m'' g c) as [z |] eqn:Hz; [| apply join_all_nil in J; rewrite J in Ib; contradiction].
  pose proof (join_all_upper c _ z J) as Up. pose proof (Up b Ib) as Bz.
  assert (Eu : upto_round m'' (chain m'' g) = upto_round m' (chain m' g)).
  { rewrite E'', E', (upto_round_kinds_in m m'' _ K''), (upto_round_kinds_in m m' _ K'). reflexivity. }
  apply (told_not_none_bound m' g c v z C'); [| apply up_trans with b; assumption].
  intros a0 Ha. apply in_on_groups in Ha as [x [Hx Ex]]. pose proof (upto_round_within m' _ x Hx) as Hx'. rewrite E' in Hx'.
  destruct (list_eq_dec Nat.eq_dec x g) as [-> | Nx].
  - rewrite A' in Ex. apply up_trans with b; [apply Ab; assumption | assumption].
  - apply Up. apply in_on_groups. exists x. rewrite Eu. split; [assumption |]. rewrite L'' by assumption. rewrite <- (L' x Hx' Nx). assumption.
Qed.

Definition tk (d : option nat) c := match d with Some x => gTold c x | None => gNone end.

Lemma opt_join_upper c a v y : opt_join c a (Some v) = Some y -> below c v y /\ (forall a0, a = Some a0 -> below c a0 y).
Proof.
  unfold opt_join. destruct a as [a0 |]; intro H.
  - destruct (join_upper c a0 v y H) as [U1 U2]. split; [assumption | intros a1 E; injection E as <-; assumption].
  - injection H as <-. split; [apply up_refl | discriminate].
Qed.

Lemma opt_join_least c a v z : (forall a0, a = Some a0 -> below c a0 z) -> below c v z -> exists y, opt_join c a (Some v) = Some y /\ below c y z.
Proof.
  intros Ha Hv. unfold opt_join. destruct a as [a0 |].
  - apply (join_least c a0 v z (Ha a0 eq_refl) Hv).
  - exists v. split; [reflexivity | assumption].
Qed.

(* A tell decided: what its group's layer then holds of the fact. *)
Lemma told_layer m g h c v d :
  find_group m g = Some h -> told_decision m g c v = Some d ->
  (exists y, opt_join c (find (layer h) c) (Some v) = Some y) /\
  find (layer (gapply (tk d c) h)) c = opt_join c (find (layer h) c) (Some v) /\
  (forall f, f <> c -> find (layer (gapply (tk d c) h)) f = find (layer h) f).
Proof.
  intros Eh H. unfold Respect.told_decision, layer_of in H. rewrite Eh in H. destruct (negb _); [discriminate |].
  destruct (find (layer h) c) as [o |] eqn:Eo.
  - destruct (improve c o v) as [x |] eqn:Ex; [| discriminate]. simpl. rewrite Ex. split; [exists x; reflexivity |].
    destruct (Nat.eqb x o) eqn:E; injection H as <-; simpl.
    + apply Nat.eqb_eq in E. subst. split; [assumption | reflexivity].
    + rewrite Nat.eqb_refl. split; [reflexivity |]. intros f Nf. apply Nat.eqb_neq in Nf. rewrite Nf. reflexivity.
  - injection H as <-. simpl. rewrite Nat.eqb_refl. split; [exists v; reflexivity |]. split; [reflexivity |].
    intros f Nf. apply Nat.eqb_neq in Nf. rewrite Nf. reflexivity.
Qed.

Lemma resolve_tell m t c v ts d :
  told_decision m (group_of t) c v = Some d ->
  forall i, do_edit m i (resolve m t (eTell c v ts)) = do_edit m i (Simple ts (group_of t) (tk d c) [] [] []).
Proof.
  intros H i. simpl. rewrite H. destruct d; [reflexivity |]. simpl. rewrite !edit_groups_id. reflexivity.
Qed.

Lemma only_at_tell m i ts g c v d :
  let m1 := do_edit m i (Simple ts g (tk d c) [] [] []) in
  tree m -> tree m1 -> found m g -> told_decision m g c v = Some d ->
  only_at m m1 g c (opt_join c (find (layer_of m g) c) (Some v)) /\
  find_group m1 g = option_map (gapply (tk d c)) (find_group m g).
Proof.
  intros m1 T T1 F H. assert (Fr : fresh m []) by (intros h []).
  destruct (find_group m g) as [h |] eqn:Eh; [| contradiction]. pose proof Eh as Eh'. apply find_group_some in Eh' as [_ Gh].
  destruct (told_layer m g h c v d Eh H) as (_ & Lc & _).
  assert (Fg : find_group m1 g = Some (gapply (tk d c) h)).
  { unfold m1. rewrite find_group_simple_old by assumption. rewrite Eh. simpl. unfold at_name. rewrite Gh, same_path_refl. reflexivity. }
  split; [| assumption]. split; [unfold m1; apply chain_simple; assumption |]. split; [| split; [| intros x Hx; unfold m1; apply kind_of_simple; [exact Fr | apply (chain_found m g x T F Hx)]]].
  - intros x Hx Nx. assert (Fx : found m x) by (apply (chain_found m g x T F Hx)).
    unfold layer_of, m1. rewrite find_group_simple_old by assumption. destruct (find_group m x) as [hx |] eqn:Ex; [| reflexivity].
    simpl. unfold at_name. apply find_group_some in Ex as [_ Gx]. destruct (same_path (gid hx) g) eqn:S; [| reflexivity].
    apply same_path_true in S. congruence.
  - unfold layer_of at 1. rewrite Fg, Lc. unfold layer_of. rewrite Eh. reflexivity.
Qed.

Lemma only_at_trans m m' m'' g c a b :
  only_at m m' g c a -> only_at m' m'' g c b -> only_at m m'' g c b.
Proof.
  intros (E1 & L1 & A1 & K1) (E2 & L2 & A2 & K2). split; [congruence |]. split; [| split; [assumption |]].
  - intros x Hx Nx. rewrite L2 by first [rewrite E1; assumption | assumption]. apply L1; assumption.
  - intros x Hx. rewrite K2 by (rewrite E1; assumption). apply K1; assumption.
Qed.

Lemma tk_fields d c h : gapply (tk d c) h = Group (gid h) (up h) (kind h) (layer (gapply (tk d c) h)) (made h) (main h) (ends h) (frozen h).
Proof. destruct d; simpl; [reflexivity | apply eq_sym, group_eta]. Qed.

Lemma simple_from_tell m i t c v ts d :
  decide m i t = Some (eTell c v ts) -> told_decision m (group_of t) c v = Some d ->
  simple_from m t ts (group_of t) (tk d c) [] [] [].
Proof.
  intros D H. destruct (decide_tell m i t c v ts D) as [Mh Gr].
  split; [intros w Hw; left; apply Gr; assumption |]. split; [left; reflexivity |]. split; [intros e [] |].
  split; [right; reflexivity |]. split.
  - intros h Eh. destruct (told_layer m (group_of t) h c v d Eh H) as ([y Ey] & Lc & Lo). split.
    + intros f a Ea. destruct (Nat.eq_dec f c) as [-> | Nf].
      * exists y. rewrite Lc, Ey. split; [reflexivity |]. apply (proj2 (opt_join_upper c _ v y Ey)). assumption.
      * exists a. rewrite Lo by assumption. split; [assumption | apply up_refl].
    + intros f Hf. left. rewrite tk_fields in Hf. exact Hf.
  - split; [intros c' x E; destruct d; inversion E; subst; assumption |].
    split; [intros r p E; destruct d; discriminate | intros e []].
Qed.

(* Two tells of one fact, neither refused. *)
Lemma meet_tell_tell m i t j u c v1 v2 ts1 ts2 d1 d2 :
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some (eTell c v1 ts1) -> decide m j u = Some (eTell c v2 ts2) ->
  told_decision m (group_of t) c v1 = Some d1 -> told_decision m (group_of u) c v2 = Some d2 ->
  group_of u = group_of t ->
  meet (do_edit m i (resolve m t (eTell c v1 ts1))) (do_edit m j (resolve m u (eTell c v2 ts2))).
Proof.
  intros R Ne Hi Hj D1 D2 Td1 Td2 Eg.
  destruct (ctx m R) as (W & P & X). pose proof W as (T & N & O & _ & _ & Wp & Wo & Wl & _ & G & Xo & _ & Fr & _ & _ & _ & C).
  assert (Ft : found m (group_of t)) by (apply (tasks_found m t G); eapply nth_error_In; eassumption).
  assert (Fu : found m (group_of u)) by (apply (tasks_found m u G); eapply nth_error_In; eassumption).
  assert (Rm1 : reached (do_edit m i (resolve m t (eTell c v1 ts1)))) by (apply (reached_edit m i t _ _ R N Hi D1); reflexivity).
  assert (Rm2 : reached (do_edit m j (resolve m u (eTell c v2 ts2)))) by (apply (reached_edit m j u _ _ R N Hj D2); reflexivity).
  rewrite (resolve_tell m t c v1 ts1 d1 Td1) in Rm1 |- *. rewrite (resolve_tell m u c v2 ts2 d2 Td2) in Rm2 |- *.
  pose proof (simple_from_tell m i t c v1 ts1 d1 D1 Td1) as Sf1. pose proof (simple_from_tell m j u c v2 ts2 d2 D2 Td2) as Sf2.
  rewrite Eg in Td2, Rm2, Sf2 |- *. set (g := group_of t) in *.
  set (m1 := do_edit m i (Simple ts1 g (tk d1 c) [] [] [])) in *. set (m2 := do_edit m j (Simple ts2 g (tk d2 c) [] [] [])) in *.
  destruct (ctx m1 Rm1) as (W1 & P1 & X1'). destruct (ctx m2 Rm2) as (W2 & P2 & X2').
  assert (N1 : names_once m1) by apply W1. assert (N2 : names_once m2) by apply W2.
  assert (T1 : tree m1) by apply W1. assert (T2 : tree m2) by apply W2.
  assert (C1 : consistent m1) by apply W1. assert (C2 : consistent m2) by apply W2.
  destruct (nth_replace_other m i j ts1 u Ne Hj) as [j1 Hj1]. change (tasks (replace m i ts1)) with (tasks m1) in Hj1.
  destruct (nth_replace_other m j i ts2 t (not_eq_sym Ne) Hi) as [i2 Hi2]. change (tasks (replace m j ts2)) with (tasks m2) in Hi2.
  pose proof (decide_after_simple m i t j u _ ts1 g (tk d1 c) [] [] [] j1 W W1 P P1 Ne Hi Hj Hj1 Sf1 D2) as D21.
  pose proof (decide_after_simple m j u i t _ ts2 g (tk d2 c) [] [] [] i2 W W2 P P2 (not_eq_sym Ne) Hj Hi Hi2 Sf2 D1) as D12.
  destruct (only_at_tell m i ts1 g c v1 d1 T T1 Ft Td1) as [OA1 FG1]. fold m1 in OA1, FG1.
  destruct (only_at_tell m j ts2 g c v2 d2 T T2 Ft Td2) as [OA2 FG2]. fold m2 in OA2, FG2.
  destruct (find_group m g) as [h |] eqn:Eh; [| contradiction]. pose proof Eh as Eh'. apply find_group_some in Eh' as [Inh Gh].
  destruct (told_layer m g h c v1 d1 Eh Td1) as ([y1 Ey1] & Lc1 & Lo1).
  destruct (told_layer m g h c v2 d2 Eh Td2) as ([y2 Ey2] & Lc2 & Lo2).
  assert (Fg1 : found m1 g) by (unfold found; rewrite FG1; discriminate).
  assert (Fg2 : found m2 g) by (unfold found; rewrite FG2; discriminate).
  pose proof (step_from m1 j1 u _ _ N1 Hj1 D21 eq_refl) as S21. pose proof (step_from m2 i2 t _ _ N2 Hi2 D12 eq_refl) as S12.
  destruct (told_decision m1 g c v2) as [d2' |] eqn:T12, (told_decision m2 g c v1) as [d1' |] eqn:T21.
  - rewrite (resolve_tell m1 u c v2 ts2 d2') in S21 by (rewrite Eg; assumption).
    rewrite (resolve_tell m2 t c v1 ts1 d1') in S12 by assumption. rewrite Eg in S21.
    apply (meet_from m1 m2 _ _ S21 S12). unfold m1, m2.
    apply (simple_simple_alike m i j t u i2 j1); try assumption; try (intros h0 []).
    intros x Hx. unfold at_name. change (group_of t) with g. destruct (same_path (gid x) g) eqn:Sx; rewrite ?gapply_gid, ?Sx; [| apply group_alike_refl].
    apply same_path_true in Sx. assert (x = h) as -> by (apply (names_in_eq m x h N Hx Inh); congruence).
    rewrite (tk_fields d2'), (tk_fields d1'), (tk_fields d1), (tk_fields d2). unfold group_alike, layer_alike; simpl.
    repeat split; try reflexivity; try (intro; assumption). intro f.
    rewrite <- (tk_fields d1), <- (tk_fields d2).
    assert (H1 : find_group m1 g = Some (gapply (tk d1 c) h)) by (rewrite FG1; reflexivity).
    assert (H2 : find_group m2 g = Some (gapply (tk d2 c) h)) by (rewrite FG2; reflexivity).
    destruct (told_layer m1 g _ c v2 d2' H1 T12) as (_ & Lc12 & Lo12). destruct (told_layer m2 g _ c v1 d1' H2 T21) as (_ & Lc21 & Lo21).
    destruct (Nat.eq_dec f c) as [-> | Nf].
    + rewrite Lc12, Lc21, Lc1, Lc2. apply opt_join_comm.
      * intros o0 a0 Eo Ea. injection Ea as <-. rewrite Eo in Ey1. simpl in Ey1. congruence.
      * intros o0 b0 Eo Eb. injection Eb as <-. rewrite Eo in Ey2. simpl in Ey2. congruence.
    + rewrite Lo12, Lo21, Lo1, Lo2 by assumption. reflexivity.
  - exfalso. rewrite (resolve_tell m1 u c v2 ts2 d2') in S21 by (rewrite Eg; assumption). rewrite Eg in S21.
    assert (Rm12 : reached (do_edit m1 j1 (Simple ts2 g (tk d2' c) [] [] []))).
    { eapply (reached_does improve final whole cells_of shape_of rule declare); [exact Rm1 | eassumption]. }
    destruct (ctx _ Rm12) as (W12 & P12 & _).
    destruct (only_at_tell m1 j1 ts2 g c v2 d2' T1 ltac:(apply W12) Fg1 T12) as [OA12 _].
    pose proof (only_at_trans m m1 _ g c _ _ OA1 OA12) as OA. destruct OA1 as (_ & _ & A1 & _). rewrite A1 in OA.
    assert (Lm1 : find (layer_of m g) c = find (layer h) c) by (unfold layer_of; rewrite Eh; reflexivity).
    rewrite Lm1 in OA.
    destruct (told_layer m1 g (gapply (tk d1 c) h) c v2 d2' ltac:(rewrite FG1; reflexivity) T12) as ([b Eb] & _).
    rewrite (proj1 (proj2 (told_layer m g h c v1 d1 Eh Td1))) in Eb. rewrite Eb in OA.
    destruct (opt_join_upper c _ v2 b Eb) as [V2b Ob]. destruct (opt_join_upper c _ v1 y1 Ey1) as [V1y Oy].
    pose proof (Ob y1 Ey1) as Y1b.
    apply (told_not_none_from m m2 _ g c v1 (opt_join c (find (layer_of m g) c) (Some v2)) b C2 ltac:(apply W12) OA2 OA).
    + intros a0 Ea. rewrite Lm1 in Ea. destruct (opt_join_least c (find (layer h) c) v2 b) as [y [Ey Yb]].
      * intros o0 Eo. apply up_trans with y1; [apply Oy; assumption | assumption].
      * assumption.
      * congruence.
    + apply up_trans with y1; assumption.
    + assumption.
  - exfalso. rewrite (resolve_tell m2 t c v1 ts1 d1') in S12 by assumption.
    assert (Rm21 : reached (do_edit m2 i2 (Simple ts1 g (tk d1' c) [] [] []))).
    { eapply (reached_does improve final whole cells_of shape_of rule declare); [exact Rm2 | eassumption]. }
    destruct (ctx _ Rm21) as (W21 & P21 & _).
    destruct (only_at_tell m2 i2 ts1 g c v1 d1' T2 ltac:(apply W21) Fg2 T21) as [OA21 _].
    pose proof (only_at_trans m m2 _ g c _ _ OA2 OA21) as OA. destruct OA2 as (_ & _ & A2 & _). rewrite A2 in OA.
    assert (Lm1 : find (layer_of m g) c = find (layer h) c) by (unfold layer_of; rewrite Eh; reflexivity).
    destruct (told_layer m2 g (gapply (tk d2 c) h) c v1 d1' ltac:(rewrite FG2; reflexivity) T21) as ([b Eb] & _).
    rewrite (proj1 (proj2 (told_layer m g h c v2 d2 Eh Td2))) in Eb. rewrite Lm1, Eb in OA.
    destruct (opt_join_upper c _ v1 b Eb) as [V1b Ob]. destruct (opt_join_upper c _ v2 y2 Ey2) as [V2y Oy].
    pose proof (Ob y2 Ey2) as Y2b.
    apply (told_not_none_from m m1 _ g c v2 (opt_join c (find (layer_of m g) c) (Some v1)) b C1 ltac:(apply W21)).
    + rewrite Lm1. destruct (only_at_tell m i ts1 g c v1 d1 T T1 Ft Td1) as [OA1' _]. rewrite Lm1 in OA1'. exact OA1'.
    + exact OA.
    + intros a0 Ea. rewrite Lm1 in Ea. destruct (opt_join_least c (find (layer h) c) v1 b) as [y [Ey Yb]].
      * intros o0 Eo. apply up_trans with y2; [apply Oy; assumption | assumption].
      * assumption.
      * congruence.
    + apply up_trans with y2; assumption.
    + assumption.
  - simpl in S21, S12. rewrite Eg in S21. fold g in S21, S12. rewrite T12 in S21. rewrite T21 in S12.
    assert (Fr0 : fresh m []) by (intros h0 []).
    rewrite (attempt_of_same m m1 g) in S21; [| unfold m1; apply chain_simple; assumption |
      intros x Hx; unfold m1; apply kind_of_simple; [exact Fr0 | apply (chain_found m g x T Ft Hx)]].
    rewrite (attempt_of_same m m2 g) in S12; [| unfold m2; apply chain_simple; assumption |
      intros x Hx; unfold m2; apply kind_of_simple; [exact Fr0 | apply (chain_found m g x T Ft Hx)]].
    destruct (attempt_of_props m g T P Ft) as (WA & FA & _).
    set (A := attempt_of m g) in *.
    apply (meet_from m1 m2 _ _ S21 S12). simpl.
    assert (Xp : asides_fresh m) by apply W.
    assert (A1 : alike (drop m1 A (Some (Clash c v2))) (drop m A (Some (Clash c v2)))).
    { unfold m1. apply (drop_absorbs_simple m i t); first [assumption | apply W | apply W1]. }
    assert (A2 : alike (drop m2 A (Some (Clash c v1))) (drop m A (Some (Clash c v1)))).
    { unfold m2. apply (drop_absorbs_simple m j u); first [assumption | apply W | apply W2 | rewrite Eg; exact WA]. }
    assert (A3 : alike (drop m A (Some (Clash c v2))) (drop m A (Some (Clash c v1)))).
    { apply drop_alike; [apply (machines_alike_refl whole cells_of shape_of rule declare); assumption | repeat split; assumption |].
      split; intro E; discriminate E. }
    destruct (alike_equiv whole cells_of shape_of rule declare) as (_ & Sy & Tr).
    exact (Tr _ _ _ A1 (Tr _ _ _ A3 (Sy _ _ A2))).
Qed.

(* ------------------------------------------------------------ the diamond *)

Lemma resolve_tell_some m t c v ts ts' gn k ng nw ni :
  resolve m t (eTell c v ts) = Simple ts' gn k ng nw ni -> exists d, told_decision m (group_of t) c v = Some d.
Proof. simpl. destruct (told_decision m (group_of t) c v) as [d |]; [exists d; reflexivity | discriminate]. Qed.


Hypothesis meet_simple_kept : forall m i t j u e1 e2 ts gn k ng nw ni g2 r2 p2 v2,
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Simple ts gn k ng nw ni -> resolve m u e2 = Kept g2 r2 p2 v2 ->
  meet (do_edit m i (Simple ts gn k ng nw ni)) (do_edit m j (Kept g2 r2 p2 v2)).

Hypothesis meet_drop_kept : forall m i t j u e1 e2 why g2 r2 p2 v2,
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Drop (attempt_of m (group_of t)) why -> resolve m u e2 = Kept g2 r2 p2 v2 ->
  within m (group_of u) (attempt_of m (group_of t)) = false ->
  meet (do_edit m i (Drop (attempt_of m (group_of t)) why)) (do_edit m j (Kept g2 r2 p2 v2)).

Hypothesis meet_leave_kept : forall m i t j u e1 e2 bt rt g2 r2 p2 v2,
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Leave (group_of t) bt rt -> resolve m u e2 = Kept g2 r2 p2 v2 ->
  meet (do_edit m i (Leave (group_of t) bt rt)) (do_edit m j (Kept g2 r2 p2 v2)).

Hypothesis meet_kept_kept : forall m i t j u e1 e2 g1 r1 p1 v1 g2 r2 p2 v2,
  reached m -> i <> j -> nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  decide m i t = Some e1 -> decide m j u = Some e2 ->
  resolve m t e1 = Kept g1 r1 p1 v1 -> resolve m u e2 = Kept g2 r2 p2 v2 ->
  meet (do_edit m i (Kept g1 r1 p1 v1)) (do_edit m j (Kept g2 r2 p2 v2)).

Theorem diamond_tasks m i t j u m1 m2 :
  reached m -> i <> j ->
  nth_error (tasks m) i = Some t -> nth_error (tasks m) j = Some u ->
  step_task m i t = Some m1 -> step_task m j u = Some m2 -> meet m1 m2.
Proof.
  intros R Ne Hi Hj S1 S2.
  destruct (ctx m R) as (W & P & X). assert (N : names_once m) by apply W. pose proof W as (T & _ & _ & _ & _ & _ & _ & _ & _ & G & _).
  assert (Ft : found m (group_of t)) by (apply (tasks_found m t G); eapply nth_error_In; eassumption).
  assert (Fu : found m (group_of u)) by (apply (tasks_found m u G); eapply nth_error_In; eassumption).
  destruct (attempt_of_props m (group_of t) T P Ft) as (WAt & _ & KAt & _ & LAt).
  destruct (attempt_of_props m (group_of u) T P Fu) as (WAu & _ & KAu & _ & LAu).
  rewrite (step_decide m i t N) in S1. rewrite (step_decide m j u N) in S2.
  destruct (decide m i t) as [e1 |] eqn:D1; [| discriminate]. destruct (decide m j u) as [e2 |] eqn:D2; [| discriminate].
  injection S1 as <-. injection S2 as <-.
  pose proof (meet_sym improve final whole cells_of shape_of rule declare) as Sym.
  destruct (resolve m t e1) as [ts1 gn1 k1 ng1 nw1 ni1 | g1 w1 | g1 b1 r1 | g1 r1 p1 v1] eqn:R1;
    destruct (resolve m u e2) as [ts2 gn2 k2 ng2 nw2 ni2 | g2 w2 | g2 b2 r2 | g2 r2 p2 v2] eqn:R2;
    try (pose proof (resolve_drop_group m t e1 _ _ R1) as ->);
    try (pose proof (resolve_drop_group m u e2 _ _ R2) as ->);
    try (destruct (resolve_leave m t e1 _ _ _ R1) as [_ ->]);
    try (destruct (resolve_leave m u e2 _ _ _ R2) as [_ ->]).
  - (* two simple steps *)
    assert (Dec : (exists c v1 v2 ts ts', e1 = eTell c v1 ts /\ e2 = eTell c v2 ts') \/
                  (forall c v1 v2 ts ts', e1 = eTell c v1 ts -> e2 = eTell c v2 ts' -> False)).
    { destruct e1; try (right; intros; discriminate). destruct e2; try (right; intros; discriminate).
      destruct (Nat.eq_dec c c0) as [<- | Nc]; [left; do 5 eexists; split; reflexivity | right; intros; congruence]. }
    destruct Dec as [(c & v1 & v2 & ts & ts' & -> & ->) | NS].
    + destruct (resolve_tell_some m t c v1 ts _ _ _ _ _ _ R1) as [d1 Td1].
      destruct (resolve_tell_some m u c v2 ts' _ _ _ _ _ _ R2) as [d2 Td2].
      pose proof (decide_tell m i t c v1 ts D1) as Mt. pose proof (decide_tell m j u c v2 ts' D2) as Mu.
      destruct (list_eq_dec Nat.eq_dec (group_of u) (group_of t)) as [Eg | Ng].
      * rewrite <- R1, <- R2. apply (meet_tell_tell m i t j u c v1 v2 ts ts' d1 d2); assumption.
      * apply (meet_simple_simple m i t j u (eTell c v1 ts) (eTell c v2 ts')); try assumption.
        intros c' v1' v2' ts1' ts2' _ _. split; intro Hr.
        -- apply Ng. apply (same_maker m u t c P W (nth_error_In _ _ Hj) (nth_error_In _ _ Hi) (proj1 Mu) (proj1 Mt) Hr).
        -- apply Ng. symmetry. apply (same_maker m t u c P W (nth_error_In _ _ Hi) (nth_error_In _ _ Hj) (proj1 Mt) (proj1 Mu) Hr).
    + apply (meet_simple_simple m i t j u e1 e2); try assumption. intros c v1 v2 ts ts' E1 E2. exfalso. apply (NS c v1 v2 ts ts' E1 E2).
  - (* a simple step and a drop *)
    destruct (within m (group_of t) (attempt_of m (group_of u))) eqn:Wt.
    + apply Sym. apply (meet_absorb m j u i t e2 e1 w2 _); try assumption; congruence.
    + apply (meet_simple_drop m i t j u e1 e2); assumption.
  - apply (meet_simple_leave m i t j u e1 e2); assumption.
  - apply (meet_simple_kept m i t j u e1 e2); assumption.
  - (* a drop and a simple step *)
    destruct (within m (group_of u) (attempt_of m (group_of t))) eqn:Wu.
    + apply (meet_absorb m i t j u e1 e2 w1 _); assumption.
    + apply Sym. apply (meet_simple_drop m j u i t e2 e1); try assumption; congruence.
  - (* two drops *)
    destruct (within m (attempt_of m (group_of u)) (attempt_of m (group_of t))) eqn:Wu.
    { apply (meet_absorb m i t j u e1 e2 w1 _); try assumption. apply (within_trans m _ _ _ T Fu WAu Wu). }
    destruct (within m (attempt_of m (group_of t)) (attempt_of m (group_of u))) eqn:Wt.
    { apply Sym. apply (meet_absorb m j u i t e2 e1 w2 _); try assumption; [congruence |]. apply (within_trans m _ _ _ T Ft WAt Wt). }
    apply (meet_drop_drop m i t j u e1 e2); assumption.
  - (* a drop and a leave *)
    destruct (within m (group_of u) (attempt_of m (group_of t))) eqn:Wu; [apply (meet_absorb m i t j u e1 e2 w1 _); assumption |].
    apply (meet_drop_leave m i t j u e1 e2); assumption.
  - (* a drop and a round kept *)
    destruct (within m (group_of u) (attempt_of m (group_of t))) eqn:Wu; [apply (meet_absorb m i t j u e1 e2 w1 _); assumption |].
    apply (meet_drop_kept m i t j u e1 e2); assumption.
  - apply Sym. apply (meet_simple_leave m j u i t e2 e1); try assumption; congruence.
  - destruct (within m (group_of t) (attempt_of m (group_of u))) eqn:Wt; [apply Sym; apply (meet_absorb m j u i t e2 e1 w2 _); try assumption; congruence |].
    apply Sym. apply (meet_drop_leave m j u i t e2 e1); try assumption; congruence.
  - apply (meet_leave_leave m i t j u e1 e2); assumption.
  - apply (meet_leave_kept m i t j u e1 e2); assumption.
  - apply Sym. apply (meet_simple_kept m j u i t e2 e1); try assumption; congruence.
  - destruct (within m (group_of t) (attempt_of m (group_of u))) eqn:Wt; [apply Sym; apply (meet_absorb m j u i t e2 e1 w2 _); try assumption; congruence |].
    apply Sym. apply (meet_drop_kept m j u i t e2 e1); try assumption; congruence.
  - apply Sym. apply (meet_leave_kept m j u i t e2 e1); try assumption; congruence.
  - apply (meet_kept_kept m i t j u e1 e2); assumption.
Qed.

End Kept.

End DiamondTasks.


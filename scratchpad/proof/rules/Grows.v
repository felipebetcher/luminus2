(* A step only grows what a group that stands reads.

   A read in a group joins the layers it sees (`visible`, Invariants.v),
   and they join (`reads_join`). A step of the machine tells into a
   layer, which grows it; adds a group, which no chain but its own has;
   moves the work of a frame into a trial, which puts an empty layer on
   chains; keeps a group into the one around it, joining its layer there;
   or clears a group and everything inside it, and, for a trial, gives
   its frame back what it took. So a group the step neither clears nor
   keeps reads, after it, at least what it read before: the theorem the
   memory's records rest on (Memory.v) and the one an order of steps
   rests on (the diamonds), for every rule.

   A group a step clears or keeps is renewed: in the Rust machine it is
   removed, or made anew (`born`), so no record read through it holds. *)
From Stdlib Require Import List Arith Bool Permutation Lia.
From Proof Require Import Design Machine Invariants Independence Alike Respect Diamond DiamondTasks Memory.
Import ListNotations.

Section Grows.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable whole : nat -> option nat.
Variable cells_of : nat -> list nat.
Variable shape_of : nat -> shape.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
Hypothesis laws : join_laws improve.

Local Abbreviation held := (held improve).
Local Abbreviation join_all := (join_all improve).
Local Abbreviation reads_join := (reads_join improve).
Local Abbreviation below := (Design.up improve).

(* ------------------------------------------------------------ reads *)

Lemma held_visible m g f : held m g f = held_in improve m (visible m g f) f.
Proof. reflexivity. Qed.

Lemma held_joined m g f : reads_join m -> join_all f (on_groups m (visible m g f) f) = Some (held m g f).
Proof.
  intro J. destruct (join_all f (on_groups m (visible m g f) f)) as [o |] eqn:E; [| exfalso; exact (J g f E)].
  rewrite held_visible, (held_in_join improve m _ f o E). reflexivity.
Qed.

(* Every value a read sees in [m] is below a value it sees in [m']. *)
Definition dominates (m m' : machine) (g g' : list nat) :=
  forall f x v, In x (visible m g f) -> find (layer_of m x) f = Some v ->
  exists x' v', In x' (visible m' g' f) /\ find (layer_of m' x') f = Some v' /\ below f v v'.

Lemma held_grows_dominated m m' g g' f w :
  reads_join m -> reads_join m' -> dominates m m' g g' ->
  held m g f = Some w -> exists w', held m' g' f = Some w' /\ below f w w'.
Proof.
  intros J J' D H. pose proof (held_joined m g f J) as E. pose proof (held_joined m' g' f J') as E'. rewrite H in E.
  assert (Hne : on_groups m (visible m g f) f <> []) by (eapply join_all_some_in; eassumption).
  destruct (on_groups m (visible m g f) f) as [| v0 l0] eqn:El; [contradiction |].
  assert (Hv0 : In v0 (on_groups m (visible m g f) f)) by (rewrite El; left; reflexivity).
  apply in_on_groups in Hv0 as [x0 [Hx0 F0]]. destruct (D f x0 v0 Hx0 F0) as (x0' & v0' & Hx0' & F0' & _).
  destruct (held m' g' f) as [w' |] eqn:Hw'.
  - exists w'. split; [reflexivity |]. rewrite <- El in E. apply (join_all_least improve laws f _ w w' E).
    intros v Hv. apply in_on_groups in Hv as [x [Hx F]]. destruct (D f x v Hx F) as (x' & v' & Hx' & F' & U).
    apply (up_trans improve laws) with v'; [assumption |]. apply (join_all_upper improve laws f _ w' E').
    apply in_on_groups. exists x'. split; assumption.
  - exfalso. apply join_all_nil in E'. assert (In v0' (on_groups m' (visible m' g' f) f)) by (apply in_on_groups; exists x0'; split; assumption).
    rewrite E' in H0. contradiction.
Qed.

(* A group inside another reads at least what that one reads. *)
Lemma visible_inner m g r f : tree m -> found m g -> within m g r = true ->
  forall x, In x (visible m r f) -> In x (visible m g f).
Proof.
  intros T Fg W x. unfold visible. rewrite !filter_In. intros [Hx Px]. split; [| exact Px].
  apply within_iff in W. destruct (chain_suffix m g r T Fg W) as [p E]. rewrite E. apply in_or_app. right. exact Hx.
Qed.

Lemma held_inner m g r f w :
  tree m -> found m g -> within m g r = true -> reads_join m ->
  held m r f = Some w -> exists w', held m g f = Some w' /\ below f w w'.
Proof.
  intros T Fg W J. apply (held_grows_dominated m m r g f w J J).
  intros f' x v Hx Fx. exists x, v. split; [apply (visible_inner m g r f' T Fg W), Hx |]. split; [exact Fx | apply (up_refl improve laws)].
Qed.

(* ------------------------------------------------------------ a tell grows what is read *)

Lemma existsb_mapped {A B} (p : B -> bool) (f : A -> B) l : existsb p (map f l) = existsb (fun y => p (f y)) l.
Proof. induction l as [| y l IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

(* A tell edits one group's layer, and nothing a read climbs by. *)
Section TellIn.
Variables (m : machine) (u : list nat) (c x : nat).
Hypothesis N : names_once m.
Local Abbreviation m1 := (tell_in m u c x).

Lemma tell_in_find y :
  find_group m1 y = match find_group m y with Some h0 => Some (if same_path y u then told_group h0 c x else h0) | None => None end.
Proof. apply find_group_tell_in. Qed.

Lemma tell_in_up y : up_of m1 y = up_of m y.
Proof. unfold up_of. rewrite tell_in_find. destruct (find_group m y); [destruct (same_path y u)|]; reflexivity. Qed.
Lemma tell_in_kind y : kind_of m1 y = kind_of m y.
Proof. unfold kind_of. rewrite tell_in_find. destruct (find_group m y); [destruct (same_path y u)|]; reflexivity. Qed.
Lemma tell_in_made y : made_of m1 y = made_of m y.
Proof. unfold made_of. rewrite tell_in_find. destruct (find_group m y); [destruct (same_path y u)|]; reflexivity. Qed.

(* The groups as a read climbs them: each one's name, up, kind and cells. *)
Lemma tell_in_shape : map (fun h => (gid h, up h, kind h, made h)) (groups m1) = map (fun h => (gid h, up h, kind h, made h)) (groups m).
Proof.
  unfold tell_in. destruct (find_group m u) as [h |] eqn:E; [| reflexivity].
  unfold set_group, with_groups. simpl. rewrite map_map. apply map_ext_in. intros y Hy.
  destruct (same_path (gid y) (gid h)) eqn:Ey; [| reflexivity]. apply same_path_true in Ey.
  apply find_group_some in E as [Hh _]. rewrite (names_in_eq m y h N Hy Hh Ey). reflexivity.
Qed.

Lemma tell_in_length : length (groups m1) = length (groups m).
Proof. rewrite <- (length_map (fun h => (gid h, up h, kind h, made h))), tell_in_shape, length_map. reflexivity. Qed.

Lemma tell_in_chain g : chain m1 g = chain m g.
Proof. unfold chain. rewrite tell_in_length. apply climb_agree. intros y _. apply tell_in_up. Qed.
Lemma tell_in_within g a : within m1 g a = within m g a.
Proof. unfold within. rewrite tell_in_chain. reflexivity. Qed.

Lemma tell_in_made_inside g f : made_inside m1 g f = made_inside m g f.
Proof.
  unfold made_inside.
  assert (E : forall (p : list nat * list nat * gkind * list nat -> bool),
             existsb (fun h => p (gid h, up h, kind h, made h)) (groups m1) = existsb (fun h => p (gid h, up h, kind h, made h)) (groups m)).
  { intro p. rewrite <- !(existsb_mapped p (fun h => (gid h, up h, kind h, made h))), tell_in_shape. reflexivity. }
  destruct (fact_of_code f) as [b n | k].
  - specialize (E (fun e => let '(i, _, kd, _) := e in
                     match kd with Try b' => Nat.eqb b b' && within m i g | Block q => Nat.eqb b (key_of q []) && within m i g | _ => false end)).
    simpl in E. rewrite <- E. apply existsb_ext_in. intros h _. rewrite tell_in_within. reflexivity.
  - specialize (E (fun e => let '(i, _, _, md) := e in within m i g && existsb (Nat.eqb k) md)).
    simpl in E. rewrite <- E. apply existsb_ext_in. intros h _. rewrite tell_in_within. reflexivity.
Qed.

Lemma tell_in_round_around h : round_around m1 h = round_around m h.
Proof. unfold round_around. rewrite tell_in_chain. apply find_ext. intro y. unfold is_round. rewrite tell_in_kind. reflexivity. Qed.

Lemma tell_in_visible g f : visible m1 g f = visible m g f.
Proof.
  unfold visible. rewrite tell_in_chain. apply filter_ext_in. intros y _. rewrite tell_in_round_around.
  destruct (round_around m y); [apply tell_in_made_inside | reflexivity].
Qed.

Lemma tell_in_layer y f :
  find (layer_of m1 y) f = if same_path y u && Nat.eqb f c && match find_group m y with Some _ => true | None => false end
                           then Some x else find (layer_of m y) f.
Proof.
  unfold layer_of. rewrite tell_in_find. destruct (find_group m y) as [h0 |]; simpl; [| rewrite andb_false_r; reflexivity].
  destruct (same_path y u); simpl; [| reflexivity]. rewrite andb_true_r. destruct (Nat.eqb f c) eqn:F; [| reflexivity].
  apply Nat.eqb_eq in F. subst. reflexivity.
Qed.

Lemma tell_in_through g : through m1 g = through m g.
Proof. unfold through. rewrite tell_in_kind. reflexivity. Qed.
Lemma tell_in_frame_of g : frame_of m1 g = frame_of m g.
Proof. unfold frame_of. rewrite tell_in_chain. f_equal. apply filter_ext_in. intros y _. rewrite tell_in_through. reflexivity. Qed.
Lemma tell_in_to_frame g : to_frame m1 g = to_frame m g.
Proof.
  unfold to_frame. rewrite tell_in_chain. induction (chain m g) as [| y l IH]; simpl; [reflexivity |].
  rewrite tell_in_through, IH. reflexivity.
Qed.
Lemma tell_in_made_here g f : made_here m1 g f = made_here m g f.
Proof.
  unfold made_here. rewrite tell_in_frame_of, tell_in_kind, tell_in_to_frame. destruct (fact_of_code f); [reflexivity |].
  apply existsb_ext_in. intros y _. rewrite tell_in_made. reflexivity.
Qed.
Lemma tell_in_made_around g f : made_around m1 g f = made_around m g f.
Proof.
  unfold made_around. destruct (fact_of_code f); [reflexivity |]. rewrite tell_in_chain.
  apply existsb_ext_in. intros y _. rewrite tell_in_made. reflexivity.
Qed.
Lemma tell_in_is_block g : is_block m1 g = is_block m g.
Proof. unfold is_block. rewrite tell_in_kind. reflexivity. Qed.
End TellIn.

Lemma tell_in_verdicts m u c x : verdicts (tell_in m u c x) = verdicts m.
Proof. unfold tell_in. destruct (find_group m u); reflexivity. Qed.

Lemma tell_in_names m u c x : names_once m -> names_once (tell_in m u c x).
Proof.
  intro N. unfold names_once.
  rewrite <- (map_map (fun h => (gid h, up h, kind h, made h)) (fun e => fst (fst (fst e)))), tell_in_shape, map_map by exact N.
  exact N.
Qed.

(* A told_in that stands leaves the machine, or tells into the group a
   value above what its layer held. *)
Lemma told_in_cases m g c v m1 :
  told_in improve shape_of m g c v = Some m1 ->
  m1 = m \/ exists x, m1 = tell_in m g c x /\ forall o, find (layer_of m g) c = Some o -> below c o x.
Proof.
  unfold told_in. destruct (negb _); [discriminate |]. destruct (find (layer_of m g) c) as [o |] eqn:Fo.
  - destruct (improve c o v) as [x |] eqn:Ex; [| discriminate]. intro E. injection E as <-.
    destruct (Nat.eqb x o); [left; reflexivity |]. right. exists x. split; [reflexivity |].
    intros o' Fo'. injection Fo' as <-. apply (join_upper improve laws c o v x Ex).
  - intro E. injection E as <-. right. exists v. split; [reflexivity | intros o Fo'; discriminate].
Qed.

Lemma tell_in_dominates m g c x r :
  names_once m -> (forall o, find (layer_of m g) c = Some o -> below c o x) -> dominates m (tell_in m g c x) r r.
Proof.
  intros N U f y v Hy Fy. exists y. rewrite (tell_in_visible m g c x N). rewrite (tell_in_layer m g c x).
  destruct (same_path y g && Nat.eqb f c && match find_group m y with Some _ => true | None => false end) eqn:C.
  - apply andb_prop in C as [C _]. apply andb_prop in C as [Cy Cf]. apply same_path_true in Cy. apply Nat.eqb_eq in Cf. subst.
    exists x. split; [exact Hy | split; [reflexivity | apply U, Fy]].
  - exists v. split; [exact Hy | split; [exact Fy | apply (up_refl improve laws)]].
Qed.

Lemma reads_join_groups m m' : groups m = groups m' -> reads_join m -> reads_join m'.
Proof.
  intros G J g f. unfold visible.
  rewrite <- (Memory.chain_same m m' G). rewrite (filter_ext_in _ (fun h => match round_around m h with Some r => made_inside m r f | None => true end)).
  - unfold on_groups. rewrite (flat_map_ext _ (fun h => match find (layer_of m h) f with Some v => [v] | None => [] end)).
    + apply J.
    + intro h. rewrite (Memory.layer_of_same m m' G). reflexivity.
  - intros h _. rewrite (Memory.round_around_same m m' G). destruct (round_around m' h); [| reflexivity].
    rewrite (Memory.made_inside_same m m' G). reflexivity.
Qed.

(* A tell that stands, read from anywhere, only grows what is read. *)
Section Told.
Variables (m m1 : machine) (g : list nat) (c v : nat).
Hypotheses (N : names_once m) (J : reads_join m) (J1 : reads_join m1).
Hypothesis T : m1 = m \/ told_in improve shape_of m g c v = Some m1.

Lemma told_held r f w : held m r f = Some w -> exists w', held m1 r f = Some w' /\ below f w w'.
Proof.
  intro H. destruct T as [-> | Tt]; [exists w; split; [exact H | apply (up_refl improve laws)] |].
  destruct (told_in_cases m g c v m1 Tt) as [-> | (x & -> & U)]; [exists w; split; [exact H | apply (up_refl improve laws)] |].
  apply (held_grows_dominated m _ r r f w J J1 (tell_in_dominates m g c x r N U) H).
Qed.

Lemma told_verdicts : verdicts m1 = verdicts m.
Proof.
  destruct T as [-> | Tt]; [reflexivity |].
  destruct (told_in_cases m g c v m1 Tt) as [-> | (x & -> & _)]; [reflexivity | apply tell_in_verdicts].
Qed.

Lemma told_seen t f w : seen improve m t f = Some w -> exists w', seen improve m1 t f = Some w' /\ below f w w'.
Proof.
  unfold Machine.seen. assert (Gn : forall b, gone m1 b = gone m b) by (intro b; unfold gone; rewrite told_verdicts; reflexivity).
  destruct (fact_of_code f); [rewrite Gn; destruct (_ || _); [apply told_held | discriminate] | apply told_held].
Qed.

(* The shape a tell's step reads: alike after a tell. *)
Lemma told_shape :
  (forall g' f, made_here m1 g' f = made_here m g' f) /\ (forall g' f, made_around m1 g' f = made_around m g' f) /\
  (forall g', is_block m1 (frame_of m1 g') = is_block m (frame_of m g')).
Proof.
  destruct T as [-> | Tt]; [split; [| split]; reflexivity |].
  destruct (told_in_cases m g c v m1 Tt) as [-> | (x & -> & _)]; [split; [| split]; reflexivity |].
  split; [intros; apply (tell_in_made_here m g c x N) | split; [intros; apply (tell_in_made_around m g c x N) |]].
  intro g'. rewrite (tell_in_frame_of m g c x N), (tell_in_is_block m g c x). reflexivity.
Qed.
End Told.

Section Taking.
Variables (b1 b2 : base) (asker : task).
Hypothesis kept : final_is_kept improve final.

Local Abbreviation looks_alike := (looks_alike improve final).
Local Abbreviation tell_on := (tell_on improve cells_of).

Lemma looks_told m0 m m1 g c v l :
  names_once m -> reads_join m -> reads_join m1 -> (m1 = m \/ told_in improve shape_of m g c v = Some m1) ->
  looks_alike m0 b1 m b2 l -> looks_alike m0 b1 m1 b2 l.
Proof.
  intros N J J1 T. unfold Memory.looks_alike. destruct (lprog l) as [| [f w0 | f | | | | | | |] | | | |]; try exact (fun x => x).
  - intros L w E A. destruct (L w E A) as (w' & E' & A'). destruct (told_seen m m1 g c v N J J1 T _ _ _ E') as (w2 & E2 & U).
    exists w2. split; [exact E2 |]. apply (at_least_reads_up improve). apply (up_trans improve laws) with w'; [| exact U].
    apply (at_least_reads_up improve). exact A'.
  - intros L w E F. pose proof (L w E F) as E'. destruct (told_seen m m1 g c v N J J1 T _ _ _ E') as (w2 & E2 & U).
    rewrite E2. f_equal. apply (kept _ w w2 w2 F U).
Qed.

Lemma tell_on_told m m1 g c v t f w :
  names_once m -> reads_join m -> reads_join m1 -> (m1 = m \/ told_in improve shape_of m g c v = Some m1) ->
  tell_on m t f w <> Waits -> tell_on m1 t f w <> Waits.
Proof.
  intros N J J1 T. destruct (told_shape m m1 g c v N J1 T) as (Mh & Ma & Ib).
  unfold Memory.tell_on. rewrite Mh, Ma, Ib. cbv zeta.
  destruct (negb (holds_no_hole cells_of f w)); [discriminate |].
  destruct (made_here m (group_of t) (fact_code f)); [destruct (told_in improve shape_of m1 _ _ _); discriminate |].
  destruct (_ || _); [discriminate |]. destruct (negb (made_around m (group_of t) (fact_code f))); [contradiction |].
  destruct (held m (group_of t) (fact_code f)) as [u |] eqn:Hu; [| contradiction].
  destruct (told_held m m1 g c v N J J1 T _ _ _ Hu) as (u' & Hu' & U). rewrite Hu'.
  destruct (improve (fact_code f) u w) as [y |] eqn:Ey.
  - destruct (Nat.eqb y u) eqn:Eq; [| contradiction]. intros _. apply Nat.eqb_eq in Eq. subst y.
    assert (A : at_least improve (fact_code f) w u' = true).
    { apply (at_least_reads_up improve). apply (up_trans improve laws) with u; [| exact U].
      unfold Design.up. destruct laws as (_ & C & _). rewrite C. exact Ey. }
    unfold at_least in A. destruct (improve (fact_code f) w u') as [z |] eqn:Ez; [| discriminate]. apply Nat.eqb_eq in A. subst z.
    destruct laws as (_ & C & _). rewrite C, Ez, Nat.eqb_refl. discriminate.
  - intros _. rewrite (join_none_up improve laws _ u w u' Ey U). discriminate.
Qed.

(* What the Rust record checks where it is taken, before telling
   anything: each read answers as it did, and no tell would wait. *)
Fixpoint holds_at (m : machine) (es : list entry) : Prop :=
  match es with
  | [] => True
  | Moved m0 _ l _ :: rest => looks_alike m0 b1 m b2 l /\ holds_at m rest
  | Told _ f v _ :: rest => tell_on m asker f v <> Waits /\ holds_at m rest
  | Answered _ _ :: rest => holds_at m rest
  end.

Lemma holds_at_told m m1 g c v es :
  names_once m -> reads_join m -> reads_join m1 -> (m1 = m \/ told_in improve shape_of m g c v = Some m1) ->
  holds_at m es -> holds_at m1 es.
Proof.
  intros N J J1 T. induction es as [| [m0 i l ls | l f w k | l r] es IH]; simpl; [tauto | | |].
  - intros [L H]. split; [apply (looks_told m0 m m1 g c v l N J J1 T L) | apply IH, H].
  - intros [W H]. split; [apply (tell_on_told m m1 g c v asker f w N J J1 T W) | apply IH, H].
  - apply IH.
Qed.

Lemma tell_on_stands m t f v m1 : tell_on m t f v = Stands m1 -> m1 = m \/ told_in improve shape_of m (group_of t) (fact_code f) v = Some m1.
Proof.
  unfold Memory.tell_on. cbv zeta. destruct (negb _); [discriminate |].
  destruct (made_here m (group_of t) (fact_code f)).
  - destruct (told_in improve shape_of m _ _ _) as [x |] eqn:E; intro H; [injection H as <-; right; reflexivity | discriminate].
  - destruct (_ || _); [discriminate |]. destruct (negb _); [discriminate |].
    destruct (held m _ _); [| discriminate]. destruct (improve _ _ _); [| discriminate].
    destruct (Nat.eqb _ _); intro H; [injection H as <-; left; reflexivity | discriminate].
Qed.

Local Abbreviation reached := (reached improve final whole cells_of shape_of rule declare).
Local Abbreviation reaches := (reaches improve final whole cells_of shape_of rule declare).

Lemma reached_reaches a b : reached a -> reaches a b -> reached b.
Proof. intros (bl & gv & an & Gv & R) S. exists bl, gv, an. split; [exact Gv |]. eapply Memory.reaches_trans; eassumption. Qed.

Lemma reached_parts m X : reached (with_tasks m X) -> names_once m /\ reads_join m.
Proof.
  intro R. split; [exact (proj1 (proj2 (reached_invariants improve final whole cells_of shape_of rule declare _ R))) |].
  apply (reads_join_groups (with_tasks m X) m eq_refl). apply (reached_reads_join improve final whole cells_of shape_of rule declare _ R).
Qed.

(* Taken where the Rust record holds (each read answering as it did, no
   tell waiting, all checked before telling anything), the record is the
   run done again: Memory.v's `replays`, with each tell shown to grow what
   the reads after it see. *)
Theorem takes m P es (X A R : list task) :
  sound_base b1 -> sound_base b2 -> bopen b2 <> [] -> group_of asker = bgroup b2 -> open_of asker = bopen b2 ->
  reached (with_tasks m X) -> Forall sound_local P -> went improve final cells_of shape_of rule declare b1 P es -> holds_at m es ->
  Permutation X (map (task_in b2) P ++ A ++ R) ->
  match take improve cells_of asker m es with
  | Took m1 rs => exists X1, reaches (with_tasks m X) (with_tasks m1 X1) /\
                             Permutation X1 (map (answer_of declare asker b2) rs ++ A ++ R)
  | Failed m1 c v => exists X1, reaches (with_tasks m X) (conflict (with_tasks m1 X1) (bgroup b2) (Clash c v))
  | Stuck => False
  end.
Proof.
  intros Sb1 Sb2 On2 Ga Oa. revert m P X A.
  induction es as [| e es IH]; intros m P X A Rm SP W H Pm.
  - simpl in W. subst P. simpl. exists X. split; [apply reaches_here | exact Pm].
  - destruct (reached_parts m X Rm) as [Nm Jm].
    destruct e as [m0 i0 l ls | l f v k | l r].
    + destruct W as ((n & Hn & W) & Mk & Hi0 & S0 & K & Sls). destruct H as [Lk H]. simpl (take _ _ _ _ _).
      destruct (in_tasks_at b2 X P A R n l Pm Hn) as [i Hi].
      assert (Sl : sound_local l) by exact (forall_nth _ n P l SP Hn).
      destruct (step_moves improve final cells_of shape_of rule declare m0 i0 b1 l _ (with_tasks m X) i b2 Sb1 Sb2 Sl K Hi0 Hi
                  (looks_tasks improve final _ _ _ _ _ _ Lk) S0)
        as [(ls' & E1 & S1 & Sls') | [(f & v & k & Pt & _) | [(r & Pr & Ps & Pmn & _) | (q & a & r & rest & Pr & Ps & Ag & _)]]].
      * apply replace_inj in E1. apply (map_task_in_inj b1) in E1; [| exact Sb1 | exact Sls | exact Sls']. subst ls'.
        assert (Pm' : Permutation (map (task_in b2) ls ++ without i X) (map (task_in b2) (ls ++ without n P) ++ A ++ R)).
        { rewrite map_app, <- app_assoc. apply Permutation_app_head. eapply without_map_perm; eassumption. }
        assert (SP' : Forall sound_local (ls ++ without n P)) by (apply Forall_app; split; [exact Sls | apply forall_without, SP]).
        assert (St : reaches (with_tasks m X) (with_tasks m (map (task_in b2) ls ++ without i X))) by (eapply reaches_one; [exact Hi | exact S1]).
        specialize (IH m _ _ A (reached_reaches _ _ Rm St) SP' W H Pm').
        destruct (take improve cells_of asker m es) as [m1 rs | m1 c v |];
          [destruct IH as (X1 & R1 & P1); exists X1; split; [| exact P1] | destruct IH as (X1 & R1); exists X1 | contradiction];
          (eapply Memory.reaches_trans; [exact St | exact R1]).
      * unfold moves_kind in Mk. rewrite Pt in Mk. contradiction.
      * unfold moves_kind in Mk. rewrite Pr, Ps, Pmn in Mk. discriminate.
      * unfold moves_kind in Mk. rewrite Pr, Ps, Ag in Mk. discriminate.
    + destruct W as ((n & Hn & W) & Pt). destruct H as [Wt H]. simpl.
      destruct (in_tasks_at b2 X P A R n l Pm Hn) as [i Hi].
      assert (Sl : sound_local l) by exact (forall_nth _ n P l SP Hn).
      pose proof (tell_step improve final cells_of shape_of rule declare (with_tasks m X) i (task_in b2 l) f v k Pt) as St.
      rewrite tell_on_tasks, (tell_on_in improve cells_of m b2 l asker f v On2 Ga Oa) in St.
      destruct (tell_on m asker f v) as [m1 | |] eqn:T; simpl in St; [| | contradiction].
      * assert (Pm' : Permutation (task_in b2 (with_prog l k) :: without i X)
                                  (map (task_in b2) (with_prog l k :: without n P) ++ A ++ R)).
        { simpl. apply perm_skip. eapply without_map_perm; eassumption. }
        assert (SP' : Forall sound_local (with_prog l k :: without n P)).
        { constructor; [| apply forall_without, SP]. destruct Sl as (? & ? & ?). split; [| split]; assumption. }
        assert (Sr : reaches (with_tasks m X) (with_tasks m1 (task_in b2 (with_prog l k) :: without i X)))
          by (eapply reaches_one; [exact Hi | exact St]).
        pose proof (reached_reaches _ _ Rm Sr) as R1. destruct (reached_parts _ _ R1) as [_ J1].
        pose proof (holds_at_told m m1 (group_of asker) (fact_code f) v es Nm Jm J1 (tell_on_stands m asker f v m1 T) H) as H1.
        specialize (IH m1 _ _ A R1 SP' W H1 Pm').
        destruct (take improve cells_of asker m1 es) as [m2 rs | m2 c w |];
          [destruct IH as (X1 & R2 & P1); exists X1; split; [| exact P1] | destruct IH as (X1 & R2); exists X1 | contradiction];
          (eapply Memory.reaches_trans; [exact Sr | exact R2]).
      * exists X. eapply reaches_one; [exact Hi | exact St].
    + destruct W as ((n & Hn & W) & Pr & Ps & Pmn). simpl in H.
      destruct (in_tasks_at b2 X P A R n l Pm Hn) as [i Hi].
      pose proof (answer_step improve final cells_of shape_of rule declare b2 asker (with_tasks m X) i l r Sb2 Pr Ps Pmn) as St.
      assert (Pm' : Permutation (answer_of declare asker b2 r :: without i X)
                                (map (task_in b2) (without n P) ++ (answer_of declare asker b2 r :: A) ++ R)).
      { eapply Permutation_trans; [apply perm_skip; eapply without_map_perm; eassumption |].
        rewrite app_assoc. simpl. rewrite <- app_assoc. apply Permutation_middle. }
      assert (Sr : reaches (with_tasks m X) (with_tasks m (answer_of declare asker b2 r :: without i X)))
        by (eapply reaches_one; [exact Hi | exact St]).
      specialize (IH m _ _ _ (reached_reaches _ _ Rm Sr) (forall_without _ n P SP) W H Pm'). simpl.
      destruct (take improve cells_of asker m es) as [m1 rs | m1 c v |];
        [destruct IH as (X1 & R1 & P1); exists X1;
           split; [| simpl; eapply Permutation_trans; [exact P1 | simpl; apply Permutation_sym, Permutation_middle]]
        | destruct IH as (X1 & R1); exists X1 | contradiction];
        (eapply Memory.reaches_trans; [exact Sr | exact R1]).
Qed.
End Taking.

End Grows.

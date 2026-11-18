(* Any order of blocks ends at the same facts, over the design.

   A conductor checks one question per block, in any order; each block's
   question tries the block's program and tells its verdict as a fact of
   the block. Facts are told once. Each block tells only facts it owns,
   and checks only questions whose rules read its own facts
   (`Locality.v`). Then:

   - `ends_alike`: two runs of the conductor, in any two orders of the
     blocks, that both end, end with the same facts: the same verdict of
     every block, and the same facts told by each.

   The argument, in three parts:
   - growth (`facts_grow`): a run only adds facts in front of those it
     started with, and never two of one key;
   - a block alone (`completes_more`, `stops_more`, `not_both`): a block
     whose program completes from some facts completes alike, with the
     same tells, from any facts that include them and agree on its own;
     one that stops on a fact still where it was stops alike; and one
     program does not both complete and stop from the same facts;
   - the end of a run (`ended`): every fact there was told by a block
     that completed from facts already there; every block is done or
     kept; and a block still kept stops where the run ends. Two such ends
     have the same facts (`ended_alike`): a fact of one was told by a
     block that, by locality, completes alike in the other, where it
     cannot still be kept, since it would both complete and stop there.
   That every run of the conductor ends so is the part not yet proved
   (README, "Not proved"). *)
From Stdlib Require Import List Arith Bool.
From Proof Require Import Design DCore DSimulate Determinism Verdict Locality.
Import ListNotations.

(* ------------------------------------------------------------ growth *)

Definition keys (l : list (nat * nat)) := map fst l.

Section Growth.
Variable rule : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.

Local Abbreviation run := (run once always rule declare).

Definition growing (s s1 : state) :=
  NoDup (keys (facts s)) -> NoDup (keys (facts s1)) /\ exists l, facts s1 = l ++ facts s.

Lemma growing_refl s : growing s s.
Proof. intros N. split; [auto | exists []; auto]. Qed.

Lemma growing_same s s1 : facts s1 = facts s -> growing s s1.
Proof. intros E N. rewrite E. split; [auto | exists []; auto]. Qed.

Lemma growing_trans s s1 s2 : growing s s1 -> growing s1 s2 -> growing s s2.
Proof.
  intros A B N. destruct (A N) as [N1 [l1 E1]]. destruct (B N1) as [N2 [l2 E2]].
  split; [auto | exists (l2 ++ l1); rewrite E2, E1, app_assoc; auto].
Qed.

Lemma find_none_not_key (l : list (nat * nat)) f : find l f = None -> ~ In f (keys l).
Proof.
  induction l as [|[k v] l IH]; simpl; auto. destruct (Nat.eqb f k) eqn:E; [discriminate |].
  intros N [H|H]; [subst; rewrite Nat.eqb_refl in E; discriminate | apply (IH N H)].
Qed.

Lemma growing_tell s f v s1 : tell_fact once s f v = Some s1 -> growing s s1.
Proof.
  unfold tell_fact, once. intros e N.
  destruct (find (facts s) f) as [w|] eqn:F.
  - destruct (Nat.eqb w v) eqn:E; [| discriminate]. rewrite Nat.eqb_refl in e. inversion e; subst.
    split; [auto | exists []; auto].
  - inversion e; subst. simpl. split; [constructor; [apply find_none_not_key | ]; auto | exists [(f, v)]; auto].
Qed.

Scheme run_g := Induction for Design.run Sort Prop
  with asked_g := Induction for Design.asked Sort Prop
  with rounds_g := Induction for Design.rounds Sort Prop
  with checked_g := Induction for Design.checked Sort Prop
  with wake_g := Induction for Design.wake Sort Prop.
Combined Scheme design_g from run_g, asked_g, rounds_g, checked_g, wake_g.

Theorem facts_grow_all :
  (forall s p o s1, run s p o s1 -> growing s s1) /\
  (forall s q o s1, asked once always rule declare s q o s1 -> growing s s1) /\
  (forall s q a o s1, rounds once always rule declare s q a o s1 -> growing s s1) /\
  (forall s q a o s1, checked once always rule declare s q a o s1 -> growing s s1) /\
  (forall s cs o s1, wake once always rule declare s cs o s1 -> growing s s1).
Proof.
  apply (design_g once always rule declare
    (fun s p o s1 _ => growing s s1) (fun s q o s1 _ => growing s s1)
    (fun s q a o s1 _ => growing s s1) (fun s q a o s1 _ => growing s s1) (fun s cs o s1 _ => growing s s1));
    intros;
    repeat match goal with
    | e : tell_fact _ _ _ _ = Some _ |- _ => apply growing_tell in e
    | e : enter _ _ = Some ?s0 |- _ => let F := fresh "F" in destruct (enter_open _ _ _ e) as [_ [F [_ _]]]; clear e;
        assert (growing _ s0) by (apply growing_same; exact F)
    | H : Design.run _ _ _ _ (set_aside ?s) _ _ ?s1 |- context [undo ?s (rejoined ?s ?s1)] =>
        rewrite (undo_set_aside once always rule declare _ _ _ _ H)
    | H : Design.run _ _ _ _ (set_aside ?s) _ _ ?s1, H0 : context [undo ?s (rejoined ?s ?s1)] |- _ =>
        rewrite (undo_set_aside once always rule declare _ _ _ _ H) in H0
    | H : Design.rounds _ _ _ _ ?s _ _ _ ?s1 |- context [undo ?s (closed ?s ?s1)] =>
        rewrite (undo_closed_rounds once always rule declare _ _ _ _ _ H)
    end;
    try (destruct (refused _));
    repeat match goal with
    | |- growing ?s ?s => apply growing_refl
    | |- growing _ _ => solve [apply growing_same; reflexivity]
    | |- growing _ _ => solve [eauto using growing_trans, growing_same]
    | |- growing _ _ => eapply growing_trans; [solve [eauto | apply growing_same; simpl; auto] |]
    end.
  all: try (match goal with e : reading _ _ _ _ = Some _ |- _ =>
              apply growing_same; destruct q; simpl in e; inversion e; subst; auto end).
Qed.

End Growth.

Lemma only_mono (P Q : step -> Prop) p : (forall st, P st -> Q st) -> only P p -> only Q p.
Proof. intros I. induction 1; constructor; auto. Qed.

(* ------------------------------------------------------ the blocks *)

Section Blocks.
(* The blocks: each its own question, the program that checks it, and the
   fact its verdict is told to. *)
Variable blocks : list nat.
Variable body : nat -> prog.
Variable verdict_of : nat -> nat.
(* The rules of every other question. *)
Variable inner : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.

(* A block's question: nothing to do where its verdict is told already;
   otherwise its program is tried, and its verdict told, inside the same
   attempt where it holds and after it where it is refused. *)
Definition admit (g : nat -> option nat) (b : nat) : prog :=
  match g (verdict_of b) with
  | Some _ => Ret (Ok 0)
  | None =>
      Attempt (Attempt (body b) (fun r => match r with
                                           | Ok _ => Tell (verdict_of b) 1 (fun _ => Ret (Ok 0))
                                           | Refused d => Ret (Refused d) end))
              (fun r => match r with
                        | Ok _ => Ret (Ok 0)
                        | Refused d => Tell (verdict_of b) (2 + d) (fun _ => Ret (Ok 0)) end)
  end.

Definition is_block (q : nat) := existsb (Nat.eqb q) blocks.
Definition rule (g : nat -> option nat) (q : nat) : prog := if is_block q then admit g q else inner g q.

Local Abbreviation run := (run once always rule declare).

(* What each block owns, the questions it may ask, and those of them whose
   rules read only what it owns. *)
Variable own : nat -> nat -> Prop.
Hypothesis own_dec : forall b f, {own b f} + {~ own b f}.
Variable reach local : nat -> nat -> Prop.

Hypothesis reach_inner : forall b q, In b blocks -> reach b q -> is_block q = false.
Hypothesis local_reached : forall b q, local b q -> reach b q.
Hypothesis rules_read_any : forall b g q, In b blocks -> reach b q -> only (reads_any (own b) (reach b) (local b)) (inner g q).
Hypothesis local_rules_read_fixed : forall b g q, In b blocks -> local b q -> only (reads_fixed (own b) (fun _ => False) (local b)) (inner g q).
Hypothesis guards_none : forall b g g' q, In b blocks -> reach b q -> inner g q = inner g' q.
Hypothesis body_reads_any : forall b, In b blocks -> only (reads_any (own b) (reach b) (local b)) (body b).
Hypothesis own_unique : forall b c f, In b blocks -> In c blocks -> own b f -> own c f -> b = c.
Hypothesis verdict_owned : forall b, own b (verdict_of b).

(* Where a block's program starts: the facts, nothing else. *)
Definition start (b : nat) (F : list (nat * nat)) := State F 0 [] [] [(b, Some 0)] [].

Definition completes b F r s1 := run (start b F) (body b) (Gives r) s1 /\ waiting s1 = [].
Definition stops_at b F g :=
  (exists s1, run (start b F) (body b) (Stops (Waits g)) s1) \/
  (exists r s1 c cs, run (start b F) (body b) (Gives r) s1 /\ waiting s1 = c :: cs /\ on c = g).

Definition included (F F' : list (nat * nat)) := forall f v, find F f = Some v -> find F' f = Some v.
Definition agree_on b (F F' : list (nat * nat)) := forall f, own b f -> find F f = find F' f.

Lemma rule_reached b g q : In b blocks -> reach b q -> rule g q = inner g q.
Proof. intros B R. unfold rule. rewrite (reach_inner b q B R). auto. Qed.

(* Locality for a block, with a set of facts fixed besides its own. *)
Lemma locality_for b (before gone : nat -> Prop) :
  In b blocks -> (forall g, gone g -> ~ own b g) ->
  forall s p o s1, run s p o s1 -> kept_fixed (own b) before (local b) s -> only (reads_any (own b) (reach b) (local b)) p ->
  forall t, grows (own b) before gone s t -> stays_absent (own b) before gone o ->
  exists t1, run t p o t1 /\ grows (own b) before gone s1 t1.
Proof.
  intros B G s p o s1 H K O t A Sa.
  refine (proj2 (proj2 (more_facts_same_run once always rule declare (own b) before (reach b) (local b)
     (local_reached b) _ _ _ gone G s p o s1 H K O)) t A Sa).
  - intros g q R. rewrite (rule_reached b g q B R). apply rules_read_any; auto.
  - intros g q L. rewrite (rule_reached b g q B (local_reached b q L)).
    eapply only_mono; [| apply (local_rules_read_fixed b g q B L)].
    intros st. destruct st as [[]| | | |]; simpl; auto; intros [X|[]]; left; auto.
  - intros g g' q R _. rewrite (rule_reached b g q B R), (rule_reached b g' q B R). apply (guards_none b); auto.
Qed.

Lemma start_kept b before F : kept_fixed (own b) before (local b) (start b F).
Proof. intros c H. destruct H. Qed.

Lemma grows_start b before gone F F' :
  included F F' -> agree_on b F F' -> (forall f, before f -> find F f = find F' f) ->
  (forall g, gone g -> find F' g = None) ->
  grows (own b) before gone (start b F) (start b F').
Proof.
  intros I A Bf G. unfold grows, start; simpl. repeat split; auto.
  intros f [X|X]; auto.
Qed.

Theorem completes_more b F F' r s1 :
  In b blocks -> completes b F r s1 -> included F F' -> agree_on b F F' ->
  exists t1, completes b F' r t1 /\ included (facts s1) (facts t1) /\ agree_on b (facts s1) (facts t1).
Proof.
  intros B [H W] I A.
  destruct (locality_for b (fun _ => False) (fun _ => False) B (fun _ x => match x with end) _ _ _ _ H
              (start_kept b _ F) (body_reads_any b B) (start b F')) as [t1 [H1 G1]].
  - apply grows_start; auto; intros f [].
  - intros g e. discriminate.
  - destruct G1 as (Gf & Gx & _ & _ & _ & _ & Gw & _).
    exists t1. split; [split; [auto | rewrite <- Gw; auto] |]. split; auto.
    intros f O. apply Gx. left. auto.
Qed.

Theorem stops_more b F F' g :
  In b blocks -> stops_at b F g -> included F F' -> agree_on b F F' -> find F' g = find F g ->
  stops_at b F' g.
Proof.
  intros B S I A E.
  destruct (find F g) as [w|] eqn:Fg.
  - (* the fact is there, and the same, in both *)
    set (before := fun x => x = g).
    assert (Gr : grows (own b) before (fun _ => False) (start b F) (start b F')).
    { apply grows_start; auto. intros f e. unfold before in e. subst. rewrite Fg, E. auto. intros x []. }
    destruct S as [[s1 H]|[r [s1 [c [cs [H [W Ec]]]]]]].
    + destruct (locality_for b before (fun _ => False) B (fun _ x => match x with end) _ _ _ _ H
                  (start_kept b _ F) (body_reads_any b B) _ Gr) as [t1 [H1 _]].
      * intros x e. inversion e; subst. left. right. reflexivity.
      * left. eauto.
    + destruct (locality_for b before (fun _ => False) B (fun _ x => match x with end) _ _ _ _ H
                  (start_kept b _ F) (body_reads_any b B) _ Gr) as [t1 [H1 G1]].
      * intros x e. discriminate.
      * destruct G1 as (_ & _ & _ & _ & _ & _ & Gw & _). right. exists r, t1, c, cs. rewrite <- Gw. auto.
  - (* the fact is in neither *)
    set (gone := fun x => x = g /\ ~ own b x).
    assert (Gn : forall x, gone x -> ~ own b x) by (intros x [_ N]; auto).
    assert (Gr : grows (own b) (fun _ => False) gone (start b F) (start b F')).
    { apply grows_start; auto. intros f []. intros x [e _]. subst. rewrite E. auto. }
    destruct S as [[s1 H]|[r [s1 [c [cs [H [W Ec]]]]]]].
    + destruct (locality_for b (fun _ => False) gone B Gn _ _ _ _ H
                  (start_kept b _ F) (body_reads_any b B) _ Gr) as [t1 [H1 _]].
      * intros x e. inversion e; subst. destruct (own_dec b x) as [O|N]; [left; left; auto | right; split; auto].
      * left. eauto.
    + destruct (locality_for b (fun _ => False) gone B Gn _ _ _ _ H
                  (start_kept b _ F) (body_reads_any b B) _ Gr) as [t1 [H1 G1]].
      * intros x e. discriminate.
      * destruct G1 as (_ & _ & _ & _ & _ & _ & Gw & _). right. exists r, t1, c, cs. rewrite <- Gw. auto.
Qed.

Theorem not_both b F r s1 g : completes b F r s1 -> stops_at b F g -> False.
Proof.
  intros [H W] [[s2 H2]|[r2 [s2 [c [cs [H2 [W2 _]]]]]]].
  - destruct (deterministic once always rule declare _ _ _ _ H _ _ H2) as [e _]. discriminate.
  - destruct (deterministic once always rule declare _ _ _ _ H _ _ H2) as [_ e]. subst. congruence.
Qed.

Theorem completes_adds_own b F r s1 f v :
  In b blocks -> completes b F r s1 -> find (facts s1) f = Some v -> find F f = None -> own b f.
Proof.
  intros B [H W] e n.
  refine (proj1 (adds_all once always rule declare (own b) (fun _ => False) (reach b) (local b)
     (local_reached b) _ _ _ (fun _ => False) (fun _ x => match x with end)) _ _ _ _ H
     (start_kept b _ F) (body_reads_any b B) f v e n).
  - intros g q R. rewrite (rule_reached b g q B R). apply rules_read_any; auto.
  - intros g q L. rewrite (rule_reached b g q B (local_reached b q L)). apply local_rules_read_fixed; auto.
  - intros g g' q R _. rewrite (rule_reached b g q B R), (rule_reached b g' q B R). apply (guards_none b); auto.
Qed.

(* ------------------------------------------------- lists of facts *)

Definition suffix (F L : list (nat * nat)) := exists l, L = l ++ F.

Lemma find_app (l F : list (nat * nat)) f :
  find (l ++ F) f = match find l f with Some v => Some v | None => find F f end.
Proof. induction l as [|[k v] l IH]; simpl; auto. destruct (Nat.eqb f k); auto. Qed.

Lemma find_key (F : list (nat * nat)) f v : find F f = Some v -> In f (keys F).
Proof.
  induction F as [|[k w] F IH]; simpl; [discriminate |].
  destruct (Nat.eqb f k) eqn:E; [apply Nat.eqb_eq in E; subst; left; auto | right; auto].
Qed.

Lemma find_not_key (l : list (nat * nat)) f : ~ In f (keys l) -> find l f = None.
Proof.
  induction l as [|[k w] l IH]; simpl; auto. intros N.
  destruct (Nat.eqb f k) eqn:E; [apply Nat.eqb_eq in E; subst; exfalso; apply N; left; auto | apply IH; auto].
Qed.

Lemma nodup_app_disjoint {A} (l1 l2 : list A) a : NoDup (l1 ++ l2) -> In a l1 -> ~ In a l2.
Proof.
  induction l1 as [|x l1 IH]; simpl; [intros _ [] |].
  intros N [e|H] H2; inversion N as [|y m X N']; subst.
  - apply X. apply in_or_app. right. auto.
  - apply (IH N' H H2).
Qed.

Lemma find_suffix L F f v : NoDup (keys L) -> suffix F L -> find F f = Some v -> find L f = Some v.
Proof.
  intros N [l e] H. subst. rewrite find_app.
  assert (K : In f (keys F)) by (eapply find_key; eauto).
  unfold keys in N. rewrite map_app in N.
  rewrite (find_not_key l f); auto.
  intros Kl. apply (nodup_app_disjoint _ _ f N Kl). exact K.
Qed.

Lemma suffix_nodup L F : NoDup (keys L) -> suffix F L -> NoDup (keys F).
Proof. intros N [l e]. subst. unfold keys in *. rewrite map_app in N. apply NoDup_app_remove_l in N. auto. Qed.

Lemma suffix_refl L : suffix L L.
Proof. exists []. auto. Qed.

Lemma suffix_trans F G L : suffix F G -> suffix G L -> suffix F L.
Proof. intros [l1 e1] [l2 e2]. subst. exists (l2 ++ l1). rewrite app_assoc. auto. Qed.

Lemma suffixes_comparable F1 F2 L : suffix F1 L -> suffix F2 L -> suffix F1 F2 \/ suffix F2 F1.
Proof.
  intros [l1 e1] [l2 e2]. rewrite e1 in e2. apply app_eq_app in e2.
  destruct e2 as [l [[a b]|[a b]]]; [left | right]; exists l; auto.
Qed.

Lemma suffix_length F L : suffix F L -> length F <= length L.
Proof. intros [l e]. subst. rewrite length_app. apply Nat.le_add_l. Qed.

(* A suffix that lacks a fact the other has is shorter. *)
Lemma suffix_shorter F1 F2 L f :
  NoDup (keys L) -> suffix F1 L -> suffix F2 L -> find F1 f = None -> find F2 f <> None -> length F1 < length F2.
Proof.
  intros N S1 S2 n1 n2. destruct (suffixes_comparable F1 F2 L S1 S2) as [S|S].
  - destruct S as [l e]. subst F2. destruct l as [|x l].
    + simpl in n2. contradiction.
    + simpl. rewrite length_app. apply Nat.lt_succ_r. apply Nat.le_add_l.
  - exfalso. destruct (find F2 f) as [w|] eqn:E; [| contradiction].
    rewrite (find_suffix F1 F2 f w (suffix_nodup L F1 N S1) S E) in n1. discriminate.
Qed.

(* ----------------------------------------------- the end of a run *)

Definition done b (E : state) := find (facts E) (verdict_of b) <> None.

(* What a block that completed tells: its verdict, and, where it holds,
   the facts its program added. *)
Definition tells b (F : list (nat * nat)) r (s1 : state) f v :=
  (f = verdict_of b /\ v = verdict_code r) \/ (exists x, r = Ok x /\ find (facts s1) f = Some v /\ find F f = None).

Definition own_absent b (F : list (nat * nat)) := forall x, own b x -> find F x = None.

(* A block kept: it stopped on a fact from facts the run still has, the
   fact is where it was, and nothing of its own is told. *)
Definition stuck b (L : list (nat * nat)) g :=
  exists F0, suffix F0 L /\ stops_at b F0 g /\ find L g = find F0 g /\ own_absent b L.

Definition ended (E : state) :=
  NoDup (keys (facts E)) /\
  (forall f v, find (facts E) f = Some v ->
     exists b F r s1, In b blocks /\ suffix F (facts E) /\ own_absent b F /\ completes b F r s1 /\ tells b F r s1 f v) /\
  (forall b, In b blocks -> done b E ->
     exists F r s1, suffix F (facts E) /\ own_absent b F /\ completes b F r s1 /\
       forall f v, tells b F r s1 f v -> find (facts E) f = Some v) /\
  (forall b, In b blocks -> done b E \/ exists c, In c (waiting E) /\ of_question c = b) /\
  (forall c, In c (waiting E) -> In (of_question c) blocks /\ (done (of_question c) E \/ stuck (of_question c) (facts E) (on c))).

Definition without b (L : list (nat * nat)) := filter (fun p => if own_dec b (fst p) then false else true) L.

Lemma find_without b L f : find (without b L) f = if own_dec b f then None else find L f.
Proof.
  induction L as [|[k v] L IH]; simpl; [destruct (own_dec b f); auto |].
  destruct (own_dec b k) as [O|N]; simpl.
  - rewrite IH. destruct (Nat.eqb f k) eqn:E; auto.
    apply Nat.eqb_eq in E. subst. destruct (own_dec b k); [auto | contradiction].
  - destruct (Nat.eqb f k) eqn:E; auto.
    apply Nat.eqb_eq in E. subst. destruct (own_dec b k); [contradiction | auto].
Qed.

Lemma tells_not_in b F r s1 f v : own_absent b F -> tells b F r s1 f v -> find F f = None.
Proof. intros A [[e _]|[x [_ [_ n]]]]; [subst; apply A; apply verdict_owned | auto]. Qed.

Lemma included_absent b F L : included F L -> own_absent b L -> own_absent b F.
Proof.
  intros I A x O. destruct (find F x) as [w|] eqn:E; auto. specialize (I x w E). rewrite (A x O) in I. discriminate.
Qed.

Theorem ended_included E1 E2 : ended E1 -> ended E2 ->
  forall n F, suffix F (facts E1) -> length F <= n -> included F (facts E2).
Proof.
  intros [U1 [H1 [D1 [K1 J1]]]] [U2 [H2 [D2 [K2 J2]]]].
  induction n as [|n IH]; intros F S L f v e.
  - destruct F; [discriminate | simpl in L; inversion L].
  - pose proof (find_suffix _ F f v U1 S e) as e1.
    destruct (H1 f v e1) as [b [Fw [r [s1 [B [Sw [Aw [Cw Tw]]]]]]]].
    assert (nw : find Fw f = None) by (eapply tells_not_in; eauto).
    assert (Lw : length Fw <= n).
    { pose proof (suffix_shorter Fw F (facts E1) f U1 Sw S nw ltac:(congruence)). apply le_S_n. eapply Nat.le_trans; eauto. }
    assert (Iw : included Fw (facts E2)) by (apply IH; auto).
    (* The block in the other end: done, or kept and stuck. *)
    assert (Done : done b E2 -> find (facts E2) f = Some v).
    { intros Dn. destruct (D2 b B Dn) as [F2 [r2 [s2 [S2 [A2 [C2 T2]]]]]].
      set (t := without b (facts E2)).
      assert (It : included Fw t).
      { intros g w eg. unfold t. rewrite find_without. destruct (own_dec b g) as [O|N].
        - rewrite (Aw g O) in eg. discriminate.
        - apply Iw; auto. }
      assert (At : agree_on b Fw t) by (intros g O; unfold t; rewrite find_without, (Aw g O); destruct (own_dec b g); [auto | contradiction]).
      assert (It2 : included F2 t).
      { intros g w eg. unfold t. rewrite find_without. destruct (own_dec b g) as [O|N].
        - rewrite (A2 g O) in eg. discriminate.
        - eapply find_suffix; eauto. }
      assert (At2 : agree_on b F2 t) by (intros g O; unfold t; rewrite find_without, (A2 g O); destruct (own_dec b g); [auto | contradiction]).
      destruct (completes_more b Fw t r s1 B Cw It At) as [t1 [[R1 W1] [I1 G1]]].
      destruct (completes_more b F2 t r2 s2 B C2 It2 At2) as [t2 [[R2 W2] [I2 G2]]].
      destruct (deterministic once always rule declare _ _ _ _ R1 _ _ R2) as [eo et]. inversion eo; subst r2. subst t2.
      apply T2. destruct Tw as [[ef ev]|[x [er [es nf]]]].
      - left. auto.
      - assert (O : own b f) by (apply (completes_adds_own b Fw r s1 f v B Cw es nf)).
        right. exists x. split; [auto |]. split; [| apply A2; exact O].
        rewrite (G2 f O), <- (G1 f O). exact es. }
    destruct (K2 b B) as [Dn|[c [Ic Qc]]]; [apply Done; auto |].
    destruct (J2 c Ic) as [_ [Dn|St]]; [subst b; apply Done; auto |].
    subst b. exfalso. destruct St as [F0 [S0 [St0 [Eg A0]]]].
    set (b := of_question c) in *.
    assert (I0 : included F0 (facts E2)) by (intros g w eg; eapply find_suffix; eauto).
    assert (Ag0 : agree_on b F0 (facts E2)) by (intros g O; rewrite (A0 g O); apply (included_absent b F0 (facts E2) I0 A0); auto).
    pose proof (stops_more b F0 (facts E2) (on c) B St0 I0 Ag0 Eg) as Se.
    assert (AgE : agree_on b Fw (facts E2)) by (intros g O; rewrite (Aw g O), (A0 g O); auto).
    destruct (completes_more b Fw (facts E2) r s1 B Cw Iw AgE) as [t1 [Ce _]].
    eapply not_both; eauto.
Qed.

Theorem ended_alike E1 E2 : ended E1 -> ended E2 -> forall f, find (facts E1) f = find (facts E2) f.
Proof.
  intros N1 N2 f.
  assert (I12 : included (facts E1) (facts E2)) by (apply (ended_included E1 E2 N1 N2 (length (facts E1))); [apply suffix_refl | auto]).
  assert (I21 : included (facts E2) (facts E1)) by (apply (ended_included E2 E1 N2 N1 (length (facts E2))); [apply suffix_refl | auto]).
  destruct (find (facts E1) f) as [v|] eqn:e1; [symmetry; apply I12; auto |].
  destruct (find (facts E2) f) as [w|] eqn:e2; auto. rewrite (I21 f w e2) in e1. discriminate.
Qed.

End Blocks.

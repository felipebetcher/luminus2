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
   That every run of the conductor ends so is `conduct_ends`, by one
   induction over the design's five relations (`conductor_all`): each
   check of a block's question keeps the history, and leaves the block
   done or kept where it stops; each wake leaves every block it woke so.

   The conductor's question for a block (`admit`) reads the block's
   verdict through its guard and does nothing once it is told: the
   design's waking runs a list taken before nested waking ran some of its
   checks, so a block may be asked again after it is done. It tells the
   verdict inside the attempt whose end wakes every check kept before it,
   so a block that waits on it is tried again.

   What is assumed of the blocks: facts are told once (`once`); each
   block tells only facts it owns and no verdict (`reads_any`, so its
   program may tell a cell only where its rules name the cell as its own:
   #1037's rule that a made cell is told only by its block makes that so
   by construction); a check is made only of a question whose rules read
   the block's own facts (`Locality.v`); the rules a block reaches have
   no guard; a fact told by several blocks is outside this statement. *)
From Stdlib Require Import List Arith Bool.
From Proof Require Import Design DCore DSimulate Determinism Verdict Locality Places.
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
  (forall s q us a o s1, checked once always rule declare s q us a o s1 -> growing s s1) /\
  (forall s cs o s1, wake once always rule declare s cs o s1 -> growing s s1).
Proof.
  apply (design_g once always rule declare
    (fun s p o s1 _ => growing s s1) (fun s q o s1 _ => growing s s1)
    (fun s q a o s1 _ => growing s s1) (fun s q us a o s1 _ => growing s s1) (fun s cs o s1 _ => growing s s1));
    intros;
    repeat match goal with
    | e : tell_fact _ _ _ _ = Some _ |- _ => apply growing_tell in e
    | e : enter _ _ = Some ?s0 |- _ => let F := fresh "F" in destruct (enter_open _ _ _ e) as [_ [F [_ _]]]; clear e;
        assert (growing _ s0) by (apply growing_same; exact F)
    | H : Design.run _ _ _ _ (set_aside ?s) _ _ ?s1 |- context [undo ?s (rejoined ?s ?s1)] =>
        rewrite (undo_set_aside once always rule declare _ _ _ _ H)
    | H : Design.run _ _ _ _ (set_aside ?s) _ _ ?s1, H0 : context [undo ?s (rejoined ?s ?s1)] |- _ =>
        rewrite (undo_set_aside once always rule declare _ _ _ _ H) in H0
    | H : Design.rounds _ _ _ _ (viewed ?s _) _ _ _ ?s1 |- context [undo ?s (closed ?s ?s1)] =>
        rewrite (undo_closed_rounds once always rule declare _ _ _ _ _ _ H)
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
Definition verdict_key (b : nat) := fact_code (Named (verdict_of b)).
(* The rules of every other question. *)
Variable inner : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.

(* A block's question: nothing to do where its verdict is told already
   (its guard sees it); otherwise its program is tried, a refusal taking
   back what it told, and its verdict is told, all inside one attempt.
   That attempt's end wakes every check kept before it: every block that
   waits is tried again once the block's facts and verdict are there. *)
Definition admit (g : nat -> option nat) (b : nat) : prog :=
  match g (verdict_key b) with
  | Some _ => Ret (Ok 0)
  | None => Attempt (Attempt (body b) (fun r => Tell (Named (verdict_of b)) (verdict_code r) (Ret (Ok 0))))
                    (fun _ => Ret (Ok 0))
  end.

Definition is_block (q : nat) := existsb (Nat.eqb q) blocks.
Definition rule (g : nat -> option nat) (q : nat) : prog := if is_block q then admit g q else inner g q.

Local Abbreviation run := (run once always rule declare).
Local Abbreviation asked := (asked once always rule declare).
Local Abbreviation rounds := (rounds once always rule declare).
Local Abbreviation checked := (checked once always rule declare).
Local Abbreviation wake := (wake once always rule declare).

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
Hypothesis inner_ext : forall g g' q, (forall f, g f = g' f) -> inner g q = inner g' q.
Hypothesis body_reads_any : forall b, In b blocks -> only (reads_any (own b) (reach b) (local b)) (body b).
Hypothesis own_unique : forall b c f, In b blocks -> In c blocks -> own b f -> own c f -> b = c.
Hypothesis verdict_unowned : forall b c, ~ own c (verdict_key b).
Hypothesis verdict_distinct : forall b c, In b blocks -> In c blocks -> verdict_key b = verdict_key c -> b = c.

(* Where a block's program starts: the facts, inside its question, the
   conductor at its first step (where it stands changes nothing,
   `moved_all`). *)
Definition start (b : nat) (F : list (nat * nat)) := State F [0; 0] [] [] [(key_of b [], Some 0)] [].

(* A program completes: it answers with no check kept, or a conflict
   stops it, which its attempt takes back as a refusal. *)
Definition completes b F r s1 :=
  (run (start b F) (body b) (Gives r) s1 /\ waiting s1 = []) \/
  (exists d, r = Refused d /\ run (start b F) (body b) (Stops (Conflict d)) s1).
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
  intros B C I A.
  assert (Gr : grows (own b) (fun _ => False) (fun _ => False) (start b F) (start b F'))
    by (apply grows_start; auto; intros f []).
  destruct C as [[H W]|[d [er H]]].
  - destruct (locality_for b (fun _ => False) (fun _ => False) B (fun _ x => match x with end) _ _ _ _ H
                (start_kept b _ F) (body_reads_any b B) (start b F') Gr) as [t1 [H1 G1]].
    + intros g e. discriminate.
    + destruct G1 as (Gf & Gx & _ & _ & _ & _ & Gw & _).
      exists t1. split; [left; split; [auto | rewrite <- Gw; auto] |]. split; auto.
      intros f O. apply Gx. left. auto.
  - destruct (locality_for b (fun _ => False) (fun _ => False) B (fun _ x => match x with end) _ _ _ _ H
                (start_kept b _ F) (body_reads_any b B) (start b F') Gr) as [t1 [H1 G1]].
    + intros g e. discriminate.
    + destruct G1 as (Gf & Gx & _ & _ & _ & _ & Gw & _).
      exists t1. split; [right; exists d; auto |]. split; auto.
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
  intros [[H W]|[d [_ H]]] [[s2 H2]|[r2 [s2 [c [cs [H2 [W2 _]]]]]]].
  - destruct (deterministic once always rule declare _ _ _ _ H _ _ H2) as [e _]. discriminate.
  - destruct (deterministic once always rule declare _ _ _ _ H _ _ H2) as [_ e]. subst. congruence.
  - destruct (deterministic once always rule declare _ _ _ _ H _ _ H2) as [e _]. discriminate.
  - destruct (deterministic once always rule declare _ _ _ _ H _ _ H2) as [e _]. discriminate.
Qed.

Lemma completes_unique b F r r' s1 s1' : completes b F r s1 -> completes b F r' s1' -> r = r' /\ s1 = s1'.
Proof.
  intros [[H W]|[d [er H]]] [[H' W']|[d' [er' H']]];
    destruct (deterministic once always rule declare _ _ _ _ H _ _ H') as [eo es]; subst;
    try discriminate; inversion eo; subst; auto.
Qed.

Theorem completes_adds_own b F x s1 f v :
  In b blocks -> completes b F (Ok x) s1 -> find (facts s1) f = Some v -> find F f = None -> own b f.
Proof.
  intros B [[H W]|[d [er _]]] e n; [| discriminate].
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

Definition done b (E : state) := find (facts E) (verdict_key b) <> None.

(* What a block that completed tells: its verdict, and, where it holds,
   the facts its program added. *)
Definition tells b (F : list (nat * nat)) r (s1 : state) f v :=
  (f = verdict_key b /\ v = verdict_code r) \/ (exists x, r = Ok x /\ find (facts s1) f = Some v /\ find F f = None).

Definition own_absent b (F : list (nat * nat)) := forall x, own b x -> find F x = None.

(* Facts a block has not touched: none of its own, and not its verdict. *)
Definition fresh b (F : list (nat * nat)) := own_absent b F /\ find F (verdict_key b) = None.

(* A block kept: it stopped on a fact from facts the run still has, the
   fact is where it was, and nothing of its own is told. *)
Definition stuck b (L : list (nat * nat)) g :=
  exists F0, suffix F0 L /\ stops_at b F0 g /\ find L g = find F0 g /\ own_absent b L.

Definition ended (E : state) :=
  NoDup (keys (facts E)) /\
  (forall f v, find (facts E) f = Some v ->
     exists b F r s1, In b blocks /\ suffix F (facts E) /\ fresh b F /\ completes b F r s1 /\ tells b F r s1 f v) /\
  (forall b, In b blocks -> done b E ->
     exists F r s1, suffix F (facts E) /\ fresh b F /\ completes b F r s1 /\
       forall f v, tells b F r s1 f v -> find (facts E) f = Some v) /\
  (forall b, In b blocks -> done b E \/ exists g, stuck b (facts E) g).

(* The facts of a list but those a block owns and its verdict. *)
Definition touched b f := if own_dec b f then true else Nat.eqb f (verdict_key b).
Definition without b (L : list (nat * nat)) := filter (fun p => negb (touched b (fst p))) L.

Lemma find_without b L f : find (without b L) f = if touched b f then None else find L f.
Proof.
  induction L as [|[k v] L IH]; simpl; [destruct (touched b f); auto |].
  destruct (touched b k) eqn:T; simpl.
  - rewrite IH. destruct (Nat.eqb f k) eqn:E; auto.
    apply Nat.eqb_eq in E. subst. rewrite T. auto.
  - destruct (Nat.eqb f k) eqn:E; auto.
    apply Nat.eqb_eq in E. subst. rewrite T. auto.
Qed.

Lemma touched_own b f : own b f -> touched b f = true.
Proof. unfold touched. destruct (own_dec b f); [auto | contradiction]. Qed.

Lemma untouched b F f v : fresh b F -> find F f = Some v -> touched b f = false.
Proof.
  intros [A V] e. unfold touched. destruct (own_dec b f) as [O|N]; [rewrite (A f O) in e; discriminate |].
  destruct (Nat.eqb f (verdict_key b)) eqn:E; auto. apply Nat.eqb_eq in E. subst. congruence.
Qed.

Lemma tells_not_in b F r s1 f v : fresh b F -> tells b F r s1 f v -> find F f = None.
Proof. intros [A V] [[e _]|[x [_ [_ n]]]]; [subst; auto | auto]. Qed.

Lemma included_absent b F L : included F L -> own_absent b L -> own_absent b F.
Proof.
  intros I A x O. destruct (find F x) as [w|] eqn:E; auto. specialize (I x w E). rewrite (A x O) in I. discriminate.
Qed.

Theorem ended_included E1 E2 : ended E1 -> ended E2 ->
  forall n F, suffix F (facts E1) -> length F <= n -> included F (facts E2).
Proof.
  intros [U1 [H1 [D1 K1]]] [U2 [H2 [D2 K2]]].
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
      { intros g w eg. unfold t. rewrite find_without, (untouched b Fw g w Aw eg). apply Iw; auto. }
      assert (At : agree_on b Fw t) by (intros g O; unfold t; rewrite find_without, touched_own, (proj1 Aw g O); auto).
      assert (It2 : included F2 t).
      { intros g w eg. unfold t. rewrite find_without, (untouched b F2 g w A2 eg). eapply find_suffix; eauto. }
      assert (At2 : agree_on b F2 t) by (intros g O; unfold t; rewrite find_without, touched_own, (proj1 A2 g O); auto).
      destruct (completes_more b Fw t r s1 B Cw It At) as [t1 [C1 [I1 G1]]].
      destruct (completes_more b F2 t r2 s2 B C2 It2 At2) as [t2 [C2' [I2 G2]]].
      destruct (completes_unique b t r r2 t1 t2 C1 C2') as [er2 et]. subst r2 t2.
      apply T2. destruct Tw as [[ef ev]|[x [er [es nf]]]].
      - left. auto.
      - subst r. assert (O : own b f) by (apply (completes_adds_own b Fw x s1 f v B Cw es nf)).
        right. exists x. split; [auto |]. split; [| apply (proj1 A2); exact O].
        rewrite (G2 f O), <- (G1 f O). exact es. }
    destruct (K2 b B) as [Dn|[gw St]]; [apply Done; auto |].
    exfalso. destruct St as [F0 [S0 [St0 [Eg A0]]]].
    assert (I0 : included F0 (facts E2)) by (intros g w eg; eapply find_suffix; eauto).
    assert (Ag0 : agree_on b F0 (facts E2)) by (intros g O; rewrite (A0 g O); apply (included_absent b F0 (facts E2) I0 A0); auto).
    pose proof (stops_more b F0 (facts E2) gw B St0 I0 Ag0 Eg) as Se.
    assert (AgE : agree_on b Fw (facts E2)) by (intros g O; rewrite (proj1 Aw g O), (A0 g O); auto).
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

(* ------------------------------------------------- the conductor *)

(* One check of each block's question, in the order given. *)
Fixpoint conduct (order : list nat) : prog :=
  match order with [] => Ret (Ok 0) | b :: rest => Check b [] 0 (conduct rest) end.

Hypothesis admit_declared : forall b, In b blocks ->
  join_of (declare b) 0 0 = Some 0 /\ passes (declare b) 0 = true /\ assumed (declare b) = Some 0.

Definition conductor_pending (c : pending) :=
  In (of_question c) blocks /\ told_answer c = 0 /\ at_scope c = [] /\ at_forces c = [] /\ at_open c = [] /\
  of_uses c = [] /\ length (at_place c) = 1.

Definition history (s : state) := forall f v, find (facts s) f = Some v ->
  exists b F r s1, In b blocks /\ suffix F (facts s) /\ fresh b F /\ completes b F r s1 /\ tells b F r s1 f v.
Definition verdicts (s : state) := forall b, In b blocks -> done b s ->
  exists F r s1, suffix F (facts s) /\ fresh b F /\ completes b F r s1 /\
    forall f v, tells b F r s1 f v -> find (facts s) f = Some v.
Definition unowned (s : state) := forall b, In b blocks -> ~ done b s -> own_absent b (facts s).

Definition invariant (s : state) :=
  NoDup (keys (facts s)) /\ history s /\ verdicts s /\ unowned s /\
  (forall c, In c (waiting s) -> conductor_pending c) /\ scope s = [] /\ forces s = [].

Definition stuck_kept b (s : state) := exists c, In c (waiting s) /\ of_question c = b /\ stuck b (facts s) (on c).

(* Each block of C is done, kept where it stops, or still to be woken;
   and every check kept is of a block of C. *)
Definition status (C : list nat) (s : state) (L : list pending) :=
  (forall c, In c (waiting s) -> In (of_question c) C) /\
  forall b, In b C -> done b s \/ stuck_kept b s \/ exists c, In c L /\ of_question c = b.
Definition status_but b (C : list nat) (s : state) (L : list pending) :=
  (forall c, In c (waiting s) -> In (of_question c) (b :: C)) /\
  forall b', In b' C -> b' <> b -> done b' s \/ stuck_kept b' s \/ exists c, In c L /\ of_question c = b'.

Lemma is_block_in b : In b blocks -> is_block b = true.
Proof. intros B. unfold is_block. apply existsb_exists. exists b. split; [auto | apply Nat.eqb_refl]. Qed.

Lemma sealed_find s f : sealed_facts always s f = find (facts s) f.
Proof. unfold sealed_facts. destruct (find (facts s) f); auto. Qed.

Lemma never_bounded :
  (forall s p o s1, run s p o s1 -> o <> Stops Bounded) /\
  (forall s q o s1, asked s q o s1 -> o <> Stops Bounded) /\
  (forall s q a o s1, rounds s q a o s1 -> o <> Stops Bounded) /\
  (forall s q us a o s1, checked s q us a o s1 -> o <> Stops Bounded) /\
  (forall s cs o s1, wake s cs o s1 -> o <> Stops Bounded).
Proof.
  apply (design_g once always rule declare
    (fun s p o s1 _ => o <> Stops Bounded) (fun s q o s1 _ => o <> Stops Bounded)
    (fun s q a o s1 _ => o <> Stops Bounded) (fun s q us a o s1 _ => o <> Stops Bounded) (fun s cs o s1 _ => o <> Stops Bounded));
    intros; auto; try discriminate.
  all: try (match goal with H : reading _ _ ?st ?q = Some _ |- _ =>
         destruct q; simpl in H;
         repeat match type of H with context [match ?x with _ => _ end] => destruct x end;
         inversion H; subst; discriminate end).
  all: try (match goal with |- worse _ ?o <> _ => destruct o as [|[]]; simpl; try discriminate; auto end).
  all: try (match goal with |- context [match ?r with _ => _ end] => destruct r; discriminate end).
Qed.

Lemma in_remove_other x c l : In x l -> of_question x <> of_question c -> In x (remove_one c l).
Proof.
  induction l as [|y l IH]; simpl; auto.
  intros [e|H] N.
  - subst. destruct (andb _ _) eqn:E; [| left; auto].
    apply andb_prop in E. destruct E as [_ E]. apply andb_prop in E. destruct E as [E _].
    apply Nat.eqb_eq in E. contradiction.
  - destruct (andb _ _); [auto | right; auto].
Qed.

Lemma done_grows b s s1 : NoDup (keys (facts s1)) -> suffix (facts s) (facts s1) -> done b s -> done b s1.
Proof.
  unfold done. intros N S D. destruct (find (facts s) (verdict_key b)) as [w|] eqn:E; [| contradiction].
  rewrite (find_suffix _ _ _ _ N S E). discriminate.
Qed.

Definition tell_verdict b (r : result) : prog := Tell (Named (verdict_of b)) (verdict_code r) (Ret (Ok 0)).

Lemma rule_ext_ends g g' q : (forall f, g f = g' f) -> rule g q = rule g' q.
Proof.
  intros E. unfold rule. destruct (is_block q); [| apply inner_ext; auto].
  unfold admit. rewrite (E (verdict_key q)). auto.
Qed.

(* A block's program run where the conductor asked it runs as from the
   start (`moved_all`). *)
Lemma from_start b F p o s1 :
  length p = 1 ->
  run (State F (0 :: p) [] [] [(key_of b [], Some 0)] []) (body b) o s1 ->
  exists t1, run (start b F) (body b) o t1 /\ facts t1 = facts s1 /\ Forall2 pending_moved (waiting s1) (waiting t1).
Proof.
  intros L H.
  destruct (proj1 (moved_all once always rule declare rule_ext_ends) _ _ _ _ H (start b F)) as [t1 [R1 M1]].
  - apply mk_moved; simpl; auto. split; [auto | simpl; rewrite L; auto].
  - destruct M1 as (Mf & _ & _ & _ & _ & _ & Mw). exists t1. auto.
Qed.

Lemma tell_named_verdict s b n o s1 :
  find (facts s) (verdict_key b) = None -> waiting s = [] ->
  run s (Tell (Named (verdict_of b)) n (Ret (Ok 0))) o s1 ->
  o = Gives (Ok 0) /\ facts s1 = (verdict_key b, n) :: facts s /\ waiting s1 = [].
Proof.
  intros N W H. unfold verdict_key in N.
  inversion H as [| | | s' f v k s2 s3 o' s4 M et Hw Hr | s' f v k s2 d s3 M et Hw | s' f v k M et | s' f v k M | | | | | | | | | | | | ]; subst.
  - unfold tell_fact in et. rewrite N in et. inversion et; subst.
    unfold woken in Hw. simpl in Hw. rewrite W in Hw. simpl in Hw. inversion Hw; subst.
    inversion Hr; subst. repeat split; simpl; auto.
  - unfold tell_fact in et. rewrite N in et. inversion et; subst.
    unfold woken in Hw. simpl in Hw. rewrite W in Hw. simpl in Hw. inversion Hw.
  - unfold tell_fact in et. rewrite N in et. discriminate.
  - simpl in M. discriminate.
Qed.

(* The inner attempt of a block's question: the program tried, then its
   verdict told. *)
Lemma inner_attempt b s p o s1 :
  In b blocks -> scope s = [] -> forces s = [] -> open s = [(key_of b [], Some 0)] -> place s = 0 :: p -> length p = 1 ->
  fresh b (facts s) ->
  run (set_aside s) (Attempt (body b) (tell_verdict b)) o s1 ->
  (o = Gives (Ok 0) /\ waiting s1 = [] /\
   exists r sb, completes b (facts s) r sb /\
     facts s1 = (verdict_key b, verdict_code r) :: match r with Ok _ => facts sb | Refused _ => facts s end) \/
  (exists f, o = Stops (Waits f) /\ stops_at b (facts s) f).
Proof.
  intros B Sc Fo Op Pl L [Fa Fv] H.
  assert (St : set_aside (set_aside s) = State (facts s) (0 :: p) [] [] [(key_of b [], Some 0)] []).
  { destruct s as [F0 P0 S0 X0 O0 W0]; unfold set_aside; simpl in *; subst; reflexivity. }
  inversion H as [| | | | | | | | | | | | | s' bd k v sb s2 o' s3 Hb Wb Hw Hk
                  | s' bd k v sb d s2 Hb Wb Hw
                  | s' bd k r sb c cs Hb Wb
                  | s' bd k d sb o' s2 Hb Wb Hk
                  | s' bd k d sb o' s2 Hb Hk
                  | s' bd k t sb Hb Nc]; subst.
  - (* the program holds *)
    rewrite St in Hb. destruct (from_start b (facts s) p _ _ L Hb) as [t1 [R1 [E1 M1]]].
    rewrite Wb in M1. inversion M1 as [Mw|]. symmetry in Mw.
    inversion Hw; subst. unfold tell_verdict in Hk.
    assert (C : completes b (facts s) (Ok v) t1) by (left; auto).
    assert (Nv : find (facts (rejoined (set_aside s) sb)) (verdict_key b) = None).
    { unfold rejoined; simpl. rewrite <- E1.
      destruct (find (facts t1) (verdict_key b)) as [w|] eqn:E; auto. exfalso.
      apply (verdict_unowned b b). eapply completes_adds_own; eauto. }
    destruct (tell_named_verdict _ b _ _ _ Nv ltac:(unfold rejoined; simpl; auto) Hk) as [eo [ef ew]].
    left. split; [auto | split; [auto |]]. exists (Ok v), t1. split; [auto |]. rewrite ef. unfold rejoined; simpl. rewrite E1. auto.
  - inversion Hw.
  - right. rewrite St in Hb. destruct (from_start b (facts s) p _ _ L Hb) as [t1 [R1 [E1 M1]]].
    rewrite Wb in M1. inversion M1 as [|? c' ? cs' Pc Ms]; subst.
    exists (on c). split; [auto |]. right. exists r, t1, c', cs'. destruct Pc as (_ & _ & Oc & _). auto.
  - (* the program is refused *)
    rewrite (undo_set_aside once always rule declare _ _ _ _ Hb) in Hk. rewrite St in Hb.
    destruct (from_start b (facts s) p _ _ L Hb) as [t1 [R1 [E1 M1]]].
    rewrite Wb in M1. inversion M1 as [Mw|]. symmetry in Mw.
    unfold tell_verdict in Hk.
    destruct (tell_named_verdict (with_place (set_aside s) (place sb)) b _ _ _ Fv eq_refl Hk) as [eo [ef ew]].
    left. split; [auto | split; [auto |]]. exists (Refused d), t1. split; [left; auto | rewrite ef; auto].
  - (* a conflict stops the program *)
    rewrite (undo_set_aside once always rule declare _ _ _ _ Hb) in Hk. rewrite St in Hb.
    destruct (from_start b (facts s) p _ _ L Hb) as [t1 [R1 [E1 M1]]].
    unfold tell_verdict in Hk.
    destruct (tell_named_verdict (with_place (set_aside s) (place sb)) b _ _ _ Fv eq_refl Hk) as [eo [ef ew]].
    left. split; [auto | split; [auto |]]. exists (Refused d), t1. split; [right; exists d; auto | rewrite ef; auto].
  - rewrite St in Hb. destruct (from_start b (facts s) p _ _ L Hb) as [t1 [R1 _]]. destruct t as [f| |d].
    + right. exists f. split; [auto | left; eauto].
    + exfalso. apply (proj1 never_bounded _ _ _ _ Hb). auto.
    + exfalso. apply (Nc d). auto.
Qed.

Lemma status_equiv C1 C2 s L : (forall x, In x C1 <-> In x C2) -> status C1 s L -> status C2 s L.
Proof.
  intros E [P S]. split; [intros c H; apply E; auto | intros b H; apply S; apply E; auto].
Qed.

Lemma invariant_opened s q a : invariant s -> invariant (opened q a s).
Proof. unfold invariant, opened, history, verdicts, unowned, done. simpl. auto. Qed.

Lemma completes_extends b F r sb : completes b F r sb -> NoDup (keys F) -> NoDup (keys (facts sb)) /\ suffix F (facts sb).
Proof.
  intros C N. assert (H : exists o, run (start b F) (body b) o sb) by (destruct C as [[H _]|[d [_ H]]]; eauto).
  destruct H as [o H]. destruct (proj1 (facts_grow_all rule declare) _ _ _ _ H N) as [N1 [l E]]. split; [auto | exists l; auto].
Qed.

(* The state after a block's inner attempt, the checks kept before it
   given back: the block is done, and nothing else is lost. *)
Lemma after_block b s s1 r sb C L :
  In b blocks -> (forall x, In x C -> In x blocks) -> invariant s -> status_but b C s L -> fresh b (facts s) ->
  completes b (facts s) r sb ->
  facts s1 = (verdict_key b, verdict_code r) :: match r with Ok _ => facts sb | Refused _ => facts s end ->
  NoDup (keys (facts s1)) -> suffix (facts s) (facts s1) -> scope s1 = [] ->
  invariant (rejoined s s1) /\ status (b :: C) (rejoined s s1) (waiting s ++ L).
Proof.
  intros B HC [U [Hh [Hv [Uo [IP [Sc Fo]]]]]] [SP SS] [Fa Fv] Cb E1 N1 Su1 Sc1.
  destruct (completes_extends b (facts s) r sb Cb U) as [Nb Sub].
  assert (Old : forall f v, find (facts s) f = Some v -> find (facts s1) f = Some v) by (intros; eapply find_suffix; eauto).
  assert (Db : done b (rejoined s s1)) by (unfold done, rejoined; simpl; rewrite E1; simpl; rewrite Nat.eqb_refl; discriminate).
  (* A fact of the new list: the verdict, a fact told by the program, or an old one. *)
  assert (Split : forall f v, find (facts s1) f = Some v ->
            (f = verdict_key b /\ v = verdict_code r) \/
            (exists x, r = Ok x /\ find (facts sb) f = Some v /\ find (facts s) f = None) \/
            find (facts s) f = Some v).
  { intros f v e. rewrite E1 in e. simpl in e. destruct (Nat.eqb f (verdict_key b)) eqn:Ef.
    - left. apply Nat.eqb_eq in Ef. inversion e. auto.
    - right. destruct r as [x|d].
      + destruct (find (facts s) f) as [w|] eqn:Es.
        * right. rewrite (find_suffix _ _ _ _ Nb Sub Es) in e. inversion e; subst. auto.
        * left. exists x. auto.
      + right. auto. }
  assert (NewOwn : forall f v x, r = Ok x -> find (facts sb) f = Some v -> find (facts s) f = None -> own b f)
    by (intros f v x er e n; subst r; eapply completes_adds_own; eauto).
  assert (DoneOld : forall b', In b' blocks -> b' <> b -> done b' (rejoined s s1) -> done b' s).
  { intros b' B' N' D'. unfold done, rejoined in D'; simpl in D'.
    destruct (find (facts s1) (verdict_key b')) as [w|] eqn:e; [| contradiction].
    destruct (Split _ _ e) as [[ef _]|[[x [er [es en]]]|eo]].
    - exfalso. apply N'. apply verdict_distinct; auto.
    - exfalso. apply (verdict_unowned b' b). eapply NewOwn; eauto.
    - unfold done. rewrite eo. discriminate. }
  split.
  - unfold invariant, rejoined; simpl. split; [auto | split; [| split; [| split; [| split; [auto | split; auto]]]]].
    + (* history *)
      intros f v e. destruct (Split _ _ e) as [[ef ev]|[[x [er [es en]]]|eo]].
      * exists b, (facts s), r, sb. split; [auto | split; [auto | split; [split; auto | split; [auto | left; auto]]]].
      * exists b, (facts s), r, sb. split; [auto | split; [auto | split; [split; auto | split; [auto | right; exists x; auto]]]].
      * destruct (Hh f v eo) as [b' [F [r' [s' [B' [S' [Fr [C' T']]]]]]]].
        exists b', F, r', s'. split; [auto | split; [eapply suffix_trans; eauto | auto]].
    + (* verdicts *)
      intros b' B' D'. destruct (Nat.eq_dec b' b) as [e|N'].
      * subst b'. exists (facts s), r, sb. split; [auto | split; [split; auto | split; [auto |]]].
        intros f v [[ef ev]|[x [er [es en]]]].
        -- subst. rewrite E1. simpl. rewrite Nat.eqb_refl. auto.
        -- rewrite E1. simpl. destruct (Nat.eqb f (verdict_key b)) eqn:Ef.
           ++ apply Nat.eqb_eq in Ef. subst. exfalso. apply (verdict_unowned b b). eapply NewOwn; eauto.
           ++ subst r. auto.
      * destruct (Hv b' B' (DoneOld b' B' N' D')) as [F [r' [s' [S' [Fr [C' T']]]]]].
        exists F, r', s'. split; [eapply suffix_trans; eauto | split; [auto | split; [auto |]]].
        intros f v T. apply Old. auto.
    + (* unowned *)
      intros b' B' D' x O. destruct (Nat.eq_dec b' b) as [e|N']; [subst; contradiction |].
      destruct (find (facts s1) x) as [w|] eqn:e; auto. exfalso.
      destruct (Split _ _ e) as [[ex _]|[[y [er [es en]]]|eo]].
      * subst. apply (verdict_unowned b b'). auto.
      * apply N'. apply (own_unique b' b x); auto. eapply NewOwn; eauto.
      * assert (Ns : ~ done b' s) by (intros Ds; apply D'; eapply done_grows; [exact N1 | exact Su1 | exact Ds]).
        rewrite (Uo b' B' Ns x O) in eo. discriminate.
  - split.
    + intros c H. apply SP. auto.
    + intros b' [e|H'].
      * subst. left. auto.
      * destruct (Nat.eq_dec b' b) as [e|N']; [subst; left; auto |].
        destruct (SS b' H' N') as [D|[[c [Hc [Qc _]]]|[c [Hc Qc]]]].
        -- left. eapply done_grows; [exact N1 | exact Su1 | exact D].
        -- right. right. exists c. split; [apply in_or_app; left; auto | auto].
        -- right. right. exists c. split; [apply in_or_app; right; auto | auto].
Qed.

Lemma status_from_but b C s L : status_but b C s L -> done b s -> status (b :: C) s L.
Proof.
  intros [P S] D. split; [auto |]. intros b' [e|H]; [subst; left; auto |].
  destruct (Nat.eq_dec b' b) as [e|N]; [subst; left; auto | apply S; auto].
Qed.

Lemma but_from_status b C s L : status C s L -> status_but b C s L.
Proof. intros [P S]. split; [intros c H; right; apply P; auto | intros b' H _; apply S; auto]. Qed.

Lemma status_drop b C s L : In b C -> status (b :: C) s L -> status C s L.
Proof.
  intros B [P S]. split; [intros c H; destruct (P c H) as [e|H']; [rewrite <- e; auto | auto] | intros b' H; apply S; right; auto].
Qed.

Ltac not_conduct E := match type of E with _ = conduct ?order => destruct order; simpl in E; discriminate E end.
Ltac not_admit E := match type of E with _ = admit ?g ?b =>
  unfold admit in E; destruct (g (verdict_key b)); discriminate E end.
Ltac vacuous := split; [intros order C E; not_conduct E | intros b g C L p0 E; not_admit E].

Lemma invariant_viewed s : invariant s -> scope s = [] -> invariant (viewed s []).
Proof. intros I _. destruct I as (U & H & V & O & P & Sc & Fo). unfold invariant, viewed; simpl. auto 10. Qed.

Lemma admit_shape b g s :
  (forall f, g f = find (facts s) f) -> ~ done b s ->
  admit g b = Attempt (Attempt (body b) (tell_verdict b)) (fun _ => Ret (Ok 0)).
Proof.
  intros Hg D. unfold admit. rewrite Hg. destruct (find (facts s) (verdict_key b)) eqn:E; [| auto].
  exfalso. apply D. unfold done. rewrite E. discriminate.
Qed.

Theorem conductor_all :
  (forall s p o s1, run s p o s1 ->
     (forall order C, p = conduct order -> (forall b, In b order -> In b blocks) -> (forall b, In b C -> In b blocks) ->
        open s = [] -> length (place s) = 1 -> invariant s -> status C s [] -> o = Gives (Ok 0) ->
        invariant s1 /\ status (order ++ C) s1 []) /\
     (forall b g C L p0, p = admit g b -> In b blocks -> (forall f, g f = find (facts s) f) ->
        open s = [(key_of b [], Some 0)] -> place s = 0 :: p0 -> length p0 = 1 ->
        (forall x, In x C -> In x blocks) -> invariant s -> status_but b C s L ->
        (o = Gives (Ok 0) /\ invariant s1 /\ status (b :: C) s1 L) \/
        (exists f, o = Stops (Waits f) /\ stops_at b (facts s) f /\ ~ done b s))) /\
  (forall s q o s1, asked s q o s1 ->
     forall b C L, In b blocks -> q = Ruled b [] -> open s = [] -> length (place s) = 1 -> (forall x, In x C -> In x blocks) ->
       invariant s -> status_but b C s L ->
       (o = Gives (Ok 0) /\ invariant s1 /\ status (b :: C) s1 L /\ open s1 = [] /\ length (place s1) = 1) \/
       (exists f, o = Stops (Waits f) /\ stops_at b (facts s) f /\ ~ done b s)) /\
  (forall s q a o s1, rounds s q a o s1 ->
     forall b C L, In b blocks -> q = b -> a = Some 0 -> open s = [] -> scope s = [] -> length (place s) = 1 ->
       (forall x, In x C -> In x blocks) -> invariant s -> status_but b C s L ->
       (o = Gives (Ok 0) /\ invariant s1 /\ status (b :: C) s1 L) \/
       (exists f, o = Stops (Waits f) /\ stops_at b (facts s) f /\ ~ done b s)) /\
  (forall s q us a o s1, checked s q us a o s1 ->
     forall b C L, In b blocks -> q = b -> us = [] -> a = 0 -> open s = [] -> length (place s) = 1 ->
       (forall x, In x C -> In x blocks) -> invariant s -> status_but b C s L ->
       o = Gives (Ok 0) /\ invariant s1 /\ status (b :: C) s1 L /\ open s1 = [] /\ length (place s1) = 1) /\
  (forall s cs o s1, wake s cs o s1 ->
     forall C L, (forall c, In c cs -> conductor_pending c /\ In (of_question c) C) -> (forall x, In x C -> In x blocks) ->
       invariant s -> status C s (cs ++ L) ->
       o = Gives (Ok 0) /\ invariant s1 /\ status C s1 L /\ open s1 = open s /\ place s1 = place s).
Proof.
  apply (design_g once always rule declare
    (fun s p o s1 _ =>
     (forall order C, p = conduct order -> (forall b, In b order -> In b blocks) -> (forall b, In b C -> In b blocks) ->
        open s = [] -> length (place s) = 1 -> invariant s -> status C s [] -> o = Gives (Ok 0) ->
        invariant s1 /\ status (order ++ C) s1 []) /\
     (forall b g C L p0, p = admit g b -> In b blocks -> (forall f, g f = find (facts s) f) ->
        open s = [(key_of b [], Some 0)] -> place s = 0 :: p0 -> length p0 = 1 ->
        (forall x, In x C -> In x blocks) -> invariant s -> status_but b C s L ->
        (o = Gives (Ok 0) /\ invariant s1 /\ status (b :: C) s1 L) \/
        (exists f, o = Stops (Waits f) /\ stops_at b (facts s) f /\ ~ done b s)))
    (fun s q o s1 _ =>
     forall b C L, In b blocks -> q = Ruled b [] -> open s = [] -> length (place s) = 1 -> (forall x, In x C -> In x blocks) ->
       invariant s -> status_but b C s L ->
       (o = Gives (Ok 0) /\ invariant s1 /\ status (b :: C) s1 L /\ open s1 = [] /\ length (place s1) = 1) \/
       (exists f, o = Stops (Waits f) /\ stops_at b (facts s) f /\ ~ done b s))
    (fun s q a o s1 _ =>
     forall b C L, In b blocks -> q = b -> a = Some 0 -> open s = [] -> scope s = [] -> length (place s) = 1 ->
       (forall x, In x C -> In x blocks) -> invariant s -> status_but b C s L ->
       (o = Gives (Ok 0) /\ invariant s1 /\ status (b :: C) s1 L) \/
       (exists f, o = Stops (Waits f) /\ stops_at b (facts s) f /\ ~ done b s))
    (fun s q us a o s1 _ =>
     forall b C L, In b blocks -> q = b -> us = [] -> a = 0 -> open s = [] -> length (place s) = 1 ->
       (forall x, In x C -> In x blocks) -> invariant s -> status_but b C s L ->
       o = Gives (Ok 0) /\ invariant s1 /\ status (b :: C) s1 L /\ open s1 = [] /\ length (place s1) = 1)
    (fun s cs o s1 _ =>
     forall C L, (forall c, In c cs -> conductor_pending c /\ In (of_question c) C) -> (forall x, In x C -> In x blocks) ->
       invariant s -> status C s (cs ++ L) ->
       o = Gives (Ok 0) /\ invariant s1 /\ status C s1 L /\ open s1 = open s /\ place s1 = place s)).
  (* Ret *)
  - intros s r. split.
    + intros order C E Ho HC Op Pl I S Eo. destruct order as [|x order]; [| discriminate E]. simpl. auto.
    + intros b g C L p0 E B Hg Op Pl L0 HC I S. unfold admit in E. destruct (g (verdict_key b)) eqn:G; [| discriminate E].
      inversion E; subst. left. split; [auto | split; [auto |]].
      apply status_from_but; auto. unfold done. rewrite <- Hg, G. discriminate.
  (* Ask, Ask stops, Tell x4 *)
  - intros. vacuous.
  - intros. vacuous.
  - intros. vacuous.
  - intros. vacuous.
  - intros. vacuous.
  - intros. vacuous.
  (* Check *)
  - intros s q us a k s1 o s2 Hc IHc Hr IHr. split; [| intros b g C L p0 E; not_admit E].
    intros order C E Ho HC Op Pl I S Eo. destruct order as [|b rest]; [discriminate E |]. simpl in E. inversion E; subst q us a k.
    assert (B : In b blocks) by (apply Ho; left; auto).
    destruct (IHc b C [] B eq_refl eq_refl eq_refl Op Pl HC I (but_from_status b C s [] S)) as [_ [I1 [S1 [Op1 Pl1]]]].
    destruct (proj1 IHr rest (b :: C) eq_refl (fun x H => Ho x (or_intror H)) ltac:(intros x [e|H]; [subst; auto | auto]) Op1 Pl1 I1 S1 Eo) as [I2 S2].
    split; [auto |]. eapply status_equiv; [| exact S2].
    intros x. simpl. rewrite !in_app_iff. simpl. tauto.
  (* Check refused *)
  - intros s q us a k d s1 Hc IHc. split; [| intros b g C L p0 E; not_admit E].
    intros order C E Ho HC Op Pl I S Eo. discriminate Eo.
  (* Check stops *)
  - intros s q us a k t s1 Hc IHc. split; [| intros b g C L p0 E; not_admit E].
    intros order C E Ho HC Op Pl I S Eo. discriminate Eo.
  (* Put x3 *)
  - intros. vacuous.
  - intros. vacuous.
  - intros. vacuous.
  (* Attempt, holds: the block's question *)
  - intros s bd k v s1 s2 o s3 Hb IHb W Hw IHw Hr IHr. split; [intros order C E; not_conduct E |].
    intros b g C L p0 E B Hg Op Pl L0 HC I S.
    pose proof I as [U [Hh [Hv [Uo [IP [Sc Fo]]]]]].
    assert (Nd : ~ done b s) by (unfold admit in E; rewrite Hg in E; unfold done; destruct (find (facts s) (verdict_key b)); [discriminate E | auto]).
    rewrite (admit_shape b g s Hg Nd) in E. inversion E; subst bd k. clear E.
    assert (Fr : fresh b (facts s)).
    { split; [apply Uo; auto |]. unfold done in Nd. destruct (find (facts s) (verdict_key b)); [exfalso; apply Nd; discriminate | auto]. }
    destruct (inner_attempt b s p0 (Gives (Ok v)) s1 B Sc Fo Op Pl L0 Fr Hb) as [[_ [W1 [r [sb [Cb E1]]]]]|[f [e _]]];
      [| discriminate].
    destruct (proj1 (facts_grow_all rule declare) _ _ _ _ Hb U) as [N1 [l1 L1]].
    destruct (extent once always rule declare _ _ _ _ Hb) as [Sc1 [_ Op1]].
    destruct (after_block b s s1 r sb C L B HC I S Fr Cb E1 N1 (ex_intro _ l1 L1) ltac:(rewrite Sc1; auto)) as [I2 S2].
    destruct S as [SP _].
    destruct (IHw (b :: C) L ltac:(intros c H; split; [apply IP; auto | apply SP; auto])
                ltac:(intros x [e|H]; [subst; auto | auto]) I2 S2) as [_ [I3 [S3 _]]].
    inversion Hr; subst. left. auto.
  (* Attempt, a check kept before it refuses *)
  - intros s bd k v s1 d s2 Hb IHb W Hw IHw. split; [intros order C E; not_conduct E |].
    intros b g C L p0 E B Hg Op Pl L0 HC I S.
    pose proof I as [U [Hh [Hv [Uo [IP [Sc Fo]]]]]].
    assert (Nd : ~ done b s) by (unfold admit in E; rewrite Hg in E; unfold done; destruct (find (facts s) (verdict_key b)); [discriminate E | auto]).
    rewrite (admit_shape b g s Hg Nd) in E. inversion E; subst bd k. clear E.
    assert (Fr : fresh b (facts s)).
    { split; [apply Uo; auto |]. unfold done in Nd. destruct (find (facts s) (verdict_key b)); [exfalso; apply Nd; discriminate | auto]. }
    destruct (inner_attempt b s p0 (Gives (Ok v)) s1 B Sc Fo Op Pl L0 Fr Hb) as [[_ [W1 [r [sb [Cb E1]]]]]|[f [e _]]];
      [| discriminate].
    destruct (proj1 (facts_grow_all rule declare) _ _ _ _ Hb U) as [N1 [l1 L1]].
    destruct (extent once always rule declare _ _ _ _ Hb) as [Sc1 [_ Op1]].
    destruct (after_block b s s1 r sb C L B HC I S Fr Cb E1 N1 (ex_intro _ l1 L1) ltac:(rewrite Sc1; auto)) as [I2 S2].
    destruct S as [SP _].
    destruct (IHw (b :: C) L ltac:(intros c H; split; [apply IP; auto | apply SP; auto])
                ltac:(intros x [e|H]; [subst; auto | auto]) I2 S2) as [e _].
    discriminate.
  (* Attempt, unsettled; refused; a conflict; stops *)
  - intros s bd k r s1 c cs Hb IHb W. split; [intros order C E; not_conduct E |].
    intros b g C L p0 E B Hg Op Pl L0 HC I S.
    pose proof I as [U [Hh [Hv [Uo [IP [Sc Fo]]]]]].
    assert (Nd : ~ done b s) by (unfold admit in E; rewrite Hg in E; unfold done; destruct (find (facts s) (verdict_key b)); [discriminate E | auto]).
    rewrite (admit_shape b g s Hg Nd) in E. inversion E; subst bd k. clear E.
    assert (Fr : fresh b (facts s)).
    { split; [apply Uo; auto |]. unfold done in Nd. destruct (find (facts s) (verdict_key b)); [exfalso; apply Nd; discriminate | auto]. }
    destruct (inner_attempt b s p0 (Gives r) s1 B Sc Fo Op Pl L0 Fr Hb) as [[_ [W1 _]]|[f [e _]]]; [congruence | discriminate].
  - intros s bd k d s1 o s2 Hb IHb W Hr IHr. split; [intros order C E; not_conduct E |].
    intros b g C L p0 E B Hg Op Pl L0 HC I S.
    pose proof I as [U [Hh [Hv [Uo [IP [Sc Fo]]]]]].
    assert (Nd : ~ done b s) by (unfold admit in E; rewrite Hg in E; unfold done; destruct (find (facts s) (verdict_key b)); [discriminate E | auto]).
    rewrite (admit_shape b g s Hg Nd) in E. inversion E; subst bd k. clear E.
    assert (Fr : fresh b (facts s)).
    { split; [apply Uo; auto |]. unfold done in Nd. destruct (find (facts s) (verdict_key b)); [exfalso; apply Nd; discriminate | auto]. }
    destruct (inner_attempt b s p0 (Gives (Refused d)) s1 B Sc Fo Op Pl L0 Fr Hb) as [[e _]|[f [e _]]]; discriminate.
  - intros s bd k d s1 o s2 Hb IHb Hr IHr. split; [intros order C E; not_conduct E |].
    intros b g C L p0 E B Hg Op Pl L0 HC I S.
    pose proof I as [U [Hh [Hv [Uo [IP [Sc Fo]]]]]].
    assert (Nd : ~ done b s) by (unfold admit in E; rewrite Hg in E; unfold done; destruct (find (facts s) (verdict_key b)); [discriminate E | auto]).
    rewrite (admit_shape b g s Hg Nd) in E. inversion E; subst bd k. clear E.
    assert (Fr : fresh b (facts s)).
    { split; [apply Uo; auto |]. unfold done in Nd. destruct (find (facts s) (verdict_key b)); [exfalso; apply Nd; discriminate | auto]. }
    destruct (inner_attempt b s p0 (Stops (Conflict d)) s1 B Sc Fo Op Pl L0 Fr Hb) as [[e _]|[f [e _]]]; discriminate.
  - intros s bd k t s1 Hb IHb Nc. split; [intros order C E; not_conduct E |].
    intros b g C L p0 E B Hg Op Pl L0 HC I S.
    pose proof I as [U [Hh [Hv [Uo [IP [Sc Fo]]]]]].
    assert (Nd : ~ done b s) by (unfold admit in E; rewrite Hg in E; unfold done; destruct (find (facts s) (verdict_key b)); [discriminate E | auto]).
    rewrite (admit_shape b g s Hg Nd) in E. inversion E; subst bd k. clear E.
    assert (Fr : fresh b (facts s)).
    { split; [apply Uo; auto |]. unfold done in Nd. destruct (find (facts s) (verdict_key b)); [exfalso; apply Nd; discriminate | auto]. }
    destruct (inner_attempt b s p0 (Stops t) s1 B Sc Fo Op Pl L0 Fr Hb) as [[e _]|[f [e St]]]; [discriminate |].
    inversion e; subst. right. exists f. auto.
  (* asked: a reading *)
  - intros s q o s1 e b C L B Eq. subst q. simpl in e. discriminate.
  (* asked: a rule's answer *)
  - intros s q us v r s1 Vw n Hr IHr Ks b C L B Eq Op Pl HC I S. inversion Eq; subst q us.
    simpl in Vw. inversion Vw; subst v.
    destruct (admit_declared b B) as [J [P A]]. rewrite A in Hr, IHr.
    pose proof I as [U [Hh [Hv [Uo [IP [Sc Fo]]]]]].
    destruct (IHr b C L B eq_refl eq_refl Op eq_refl Pl HC (invariant_viewed s I Sc) S) as [[e [I1 S1]]|[f [e _]]]; [| discriminate].
    inversion e; subst r. simpl. rewrite P. left. split; [auto |].
    destruct (extent_rounds once always rule declare _ _ _ _ _ Hr) as [_ [Fo1 _]].
    destruct I1 as (U1 & H1 & V1 & O1 & P1 & Sc1 & Fo1').
    split; [unfold invariant, closed; simpl; auto 10 |].
    split; [exact S1 |]. unfold closed; simpl. split; [auto |]. destruct (place s) as [|h [|]]; simpl in *; auto; discriminate.
  (* asked: refused with a check kept *)
  - intros s q us v d s1 c Vw n Hr IHr Kc b C L B Eq Op Pl HC I S. inversion Eq; subst q us.
    simpl in Vw. inversion Vw; subst v.
    destruct (admit_declared b B) as [J [P A]]. rewrite A in Hr, IHr.
    pose proof I as [U [Hh [Hv [Uo [IP [Sc Fo]]]]]].
    destruct (IHr b C L B eq_refl eq_refl Op eq_refl Pl HC (invariant_viewed s I Sc) S) as [[e _]|[f [e _]]]; discriminate.
  (* asked: the rule stops *)
  - intros s q us v t s1 Vw n Hr IHr b C L B Eq Op Pl HC I S. inversion Eq; subst q us.
    simpl in Vw. inversion Vw; subst v.
    destruct (admit_declared b B) as [J [P A]]. rewrite A in Hr, IHr.
    pose proof I as [U [Hh [Hv [Uo [IP [Sc Fo]]]]]].
    destruct (IHr b C L B eq_refl eq_refl Op eq_refl Pl HC (invariant_viewed s I Sc) S) as [[e _]|[f [e [St Nd]]]]; [discriminate |].
    right. exists f. auto.
  (* asked: cycles, no view *)
  - intros s q us v a Vw e b C L B Eq Op. inversion Eq; subst. rewrite Op in e. discriminate.
  - intros s q us v Vw e b C L B Eq Op. inversion Eq; subst. rewrite Op in e. discriminate.
  - intros s q us Vw b C L B Eq. inversion Eq; subst. discriminate.
  (* rounds: found *)
  - intros s q a r s1 H IH M b C L B Eq Ea Op Sc Pl HC I S. subst q a.
    unfold rule in H, IH. rewrite (is_block_in b B) in H, IH. rewrite Sc in H, IH.
    destruct (proj2 IH b (sealed_facts always s) C L (place s) eq_refl B ltac:(intros f; rewrite sealed_find; auto)
                ltac:(unfold opened; simpl; rewrite Op; auto) eq_refl Pl HC (invariant_opened s _ _ I)
                ltac:(destruct S as [SP SS]; split; auto)) as [[e [I1 S1]]|[f [e _]]]; [| discriminate].
    left. inversion e; subst r. auto.
  (* rounds: again *)
  - intros s q x v s1 y o s2 H IH J N Ks _ IH2 b C L B Eq Ea Op Sc Pl HC I S. subst q. inversion Ea; subst x.
    unfold rule in H, IH. rewrite (is_block_in b B) in H, IH. rewrite Sc in H, IH.
    destruct (proj2 IH b (sealed_facts always s) C L (place s) eq_refl B ltac:(intros f; rewrite sealed_find; auto)
                ltac:(unfold opened; simpl; rewrite Op; auto) eq_refl Pl HC (invariant_opened s _ _ I)
                ltac:(destruct S as [SP SS]; split; auto)) as [[e _]|[f [e _]]]; [| discriminate].
    inversion e; subst v. destruct (admit_declared b B) as [J0 _]. rewrite J0 in J. inversion J; subst. contradiction.
  (* rounds: unsettled *)
  - intros s q x v s1 y c H IH J N Kc b C L B Eq Ea Op Sc Pl HC I S. subst q. inversion Ea; subst x.
    unfold rule in H, IH. rewrite (is_block_in b B) in H, IH. rewrite Sc in H, IH.
    destruct (proj2 IH b (sealed_facts always s) C L (place s) eq_refl B ltac:(intros f; rewrite sealed_find; auto)
                ltac:(unfold opened; simpl; rewrite Op; auto) eq_refl Pl HC (invariant_opened s _ _ I)
                ltac:(destruct S as [SP SS]; split; auto)) as [[e _]|[f [e _]]]; [| discriminate].
    inversion e; subst v. destruct (admit_declared b B) as [J0 _]. rewrite J0 in J. inversion J; subst. contradiction.
  (* rounds: stops *)
  - intros s q a t s1 H IH b C L B Eq Ea Op Sc Pl HC I S. subst q a.
    unfold rule in H, IH. rewrite (is_block_in b B) in H, IH. rewrite Sc in H, IH.
    destruct (proj2 IH b (sealed_facts always s) C L (place s) eq_refl B ltac:(intros f; rewrite sealed_find; auto)
                ltac:(unfold opened; simpl; rewrite Op; auto) eq_refl Pl HC (invariant_opened s _ _ I)
                ltac:(destruct S as [SP SS]; split; auto)) as [[e _]|[f [e [St Nd]]]]; [discriminate |].
    right. exists f. auto.
  (* checked: now *)
  - intros s q us a b0 s1 Ha IHa b C L B Eq Eu Ea Op Pl HC I S. subst q us a.
    destruct (IHa b C L B eq_refl Op Pl HC I S) as [[e [I1 [S1 [Op1 Pl1]]]]|[f [e _]]]; [| discriminate].
    inversion e; subst b0. destruct (admit_declared b B) as [J _]. rewrite J. simpl. auto.
  (* checked: refused *)
  - intros s q us a d s1 Ha IHa b C L B Eq Eu Ea Op Pl HC I S. subst q us a.
    destruct (IHa b C L B eq_refl Op Pl HC I S) as [[e _]|[f [e _]]]; discriminate.
  (* checked: kept *)
  - intros s q us a f s1 Ha IHa b C L B Eq Eu Ea Op Pl HC I S. subst q us a.
    destruct (IHa b C L B eq_refl Op Pl HC I S) as [[e _]|[f' [e [St Nd]]]]; [discriminate |].
    inversion e; subst f'.
    pose proof I as [U [Hh [Hv [Uo [IP [Sc Fo]]]]]].
    split; [auto | split; [| split; [| unfold keep, with_place; simpl; split; [auto | destruct (place s) as [|h [|]]; simpl in *; auto; discriminate]]]].
    + split; [exact U |]. split; [exact Hh |]. split; [exact Hv |]. split; [exact Uo |].
      split; [| split; [exact Sc | exact Fo]].
      intros x [e1|H1]; [subst x | apply IP; auto]. unfold conductor_pending; simpl. rewrite Sc, Fo, Op. auto 10.
    + destruct S as [SP SS]. split.
      * unfold keep; simpl. intros x [e1|H1]; [subst x; simpl; left; auto | apply SP; auto].
      * intros b' [e1|H1].
        -- subst b'. right. left. exists (Pending b 0 f (scope s) (forces s) (open s) [] (place s)). unfold keep; simpl.
           split; [left; auto | split; [auto |]]. exists (facts s). split; [apply suffix_refl |]. split; [auto | split; [auto |]].
           apply Uo; auto.
        -- destruct (Nat.eq_dec b' b) as [e1|N1]; [subst; right; left |].
           ++ exists (Pending b 0 f (scope s) (forces s) (open s) [] (place s)). unfold keep; simpl.
              split; [left; auto | split; [auto |]]. exists (facts s). split; [apply suffix_refl |]. split; [auto | split; [auto |]].
              apply Uo; auto.
           ++ destruct (SS b' H1 N1) as [D|[[c [Hc [Qc Sk]]]|Lw]]; [left; auto | right; left | right; right; auto].
              exists c. unfold keep; simpl. split; [right; auto | split; auto].
  (* checked: a conflict *)
  - intros s q us a d s1 Ha IHa b C L B Eq Eu Ea Op Pl HC I S. subst q us a.
    destruct (IHa b C L B eq_refl Op Pl HC I S) as [[e _]|[f [e _]]]; discriminate.
  (* checked: bounded *)
  - intros s q us a s1 Ha IHa b C L B Eq Eu Ea Op Pl HC I S. subst q us a.
    destruct (IHa b C L B eq_refl Op Pl HC I S) as [[e _]|[f [e _]]]; discriminate.
  (* wake: none *)
  - intros s C L Hcs HC I S. simpl in S. auto.
  (* wake: a check holds *)
  - intros s c cs s1 o s2 Hc IHc Hw IHw C L Hcs HC I S.
    destruct (Hcs c (or_introl eq_refl)) as [[Bc [Tc [Sc0 [Fc [Oc [Uc Lc]]]]]] Cc].
    pose proof I as [U [Hh [Hv [Uo [IP [Sc Fo]]]]]].
    assert (Ir : invariant (rescope s c)).
    { split; [exact U |]. split; [exact Hh |]. split; [exact Hv |]. split; [exact Uo |].
      split; [intros x Hx; apply IP; exact (in_remove_one x c (waiting s) Hx) | split; [exact Sc0 | exact Fc]]. }
    assert (Sr : status_but (of_question c) C (rescope s c) (cs ++ L)).
    { destruct S as [SP SS]. split.
      - unfold rescope; simpl. intros x Hx. right. apply SP. exact (in_remove_one x c (waiting s) Hx).
      - intros b' H' N'. destruct (SS b' H') as [D|[[x [Hx [Qx Sk]]]|[y [Hy Qy]]]].
        + left. auto.
        + right. left. exists x. unfold rescope; simpl. split; [apply in_remove_other; [auto | congruence] | auto].
        + right. right. exists y. destruct Hy as [e|Hy]; [subst; contradiction | auto]. }
    rewrite Tc, Uc in Hc, IHc.
    destruct (IHc (of_question c) C (cs ++ L) Bc eq_refl eq_refl eq_refl ltac:(unfold rescope; simpl; auto)
                ltac:(unfold rescope; simpl; auto) HC Ir Sr) as [_ [I1 [S1 _]]].
    assert (I1r : invariant (back s s1)).
    { destruct I1 as [U1 [H1 [V1 [O1 [P1 _]]]]].
      split; [exact U1 |]. split; [exact H1 |]. split; [exact V1 |]. split; [exact O1 |].
      split; [exact P1 | split; [exact Sc | exact Fo]]. }
    destruct (IHw C L (fun x H => Hcs x (or_intror H)) HC I1r
                ltac:(apply (status_drop (of_question c)); auto; destruct S1 as [SP1 SS1]; split; auto))
      as [e [I2 [S2 [Op2 Pl2]]]].
    split; [auto | split; [auto | split; [auto |]]]. rewrite Op2, Pl2. unfold back. auto.
  (* wake: a check refuses *)
  - intros s c cs d s1 o s2 Hc IHc Hw IHw C L Hcs HC I S.
    destruct (Hcs c (or_introl eq_refl)) as [[Bc [Tc [Sc0 [Fc [Oc [Uc Lc]]]]]] Cc].
    pose proof I as [U [Hh [Hv [Uo [IP [Sc Fo]]]]]].
    assert (Ir : invariant (rescope s c)).
    { split; [exact U |]. split; [exact Hh |]. split; [exact Hv |]. split; [exact Uo |].
      split; [intros x Hx; apply IP; exact (in_remove_one x c (waiting s) Hx) | split; [exact Sc0 | exact Fc]]. }
    assert (Sr : status_but (of_question c) C (rescope s c) (cs ++ L)).
    { destruct S as [SP SS]. split.
      - unfold rescope; simpl. intros x Hx. right. apply SP. exact (in_remove_one x c (waiting s) Hx).
      - intros b' H' N'. destruct (SS b' H') as [D|[[x [Hx [Qx Sk]]]|[y [Hy Qy]]]].
        + left. auto.
        + right. left. exists x. unfold rescope; simpl. split; [apply in_remove_other; [auto | congruence] | auto].
        + right. right. exists y. destruct Hy as [e|Hy]; [subst; contradiction | auto]. }
    rewrite Tc, Uc in Hc, IHc.
    destruct (IHc (of_question c) C (cs ++ L) Bc eq_refl eq_refl eq_refl ltac:(unfold rescope; simpl; auto)
                ltac:(unfold rescope; simpl; auto) HC Ir Sr) as [e _].
    discriminate.
Qed.

(* Every run of the conductor that ends, ends as `ended` says. *)
Theorem conduct_ends order E :
  (forall b, In b blocks <-> In b order) -> run empty (conduct order) (Gives (Ok 0)) E -> ended E.
Proof.
  intros Cov H.
  assert (I0 : invariant empty).
  { unfold invariant, empty, history, verdicts, unowned, done, own_absent; simpl.
    split; [constructor |]. split; [intros f v e; discriminate |]. split; [intros b _ D; exfalso; apply D; auto |].
    split; [intros b _ _ x _; auto |]. split; [intros c [] | auto]. }
  destruct (proj1 (proj1 conductor_all _ _ _ _ H) order [] eq_refl (fun b Hb => proj2 (Cov b) Hb) (fun b x => match x with end)
              eq_refl eq_refl I0 ltac:(split; [intros c [] | intros b []]) eq_refl) as [[U [Hh [Hv _]]] [_ S]].
  split; [auto | split; [auto | split; [auto |]]].
  intros b B. rewrite app_nil_r in S. destruct (S b (proj1 (Cov b) B)) as [D|[[c [_ [_ St]]]|[c [[] _]]]].
  - left. auto.
  - right. exists (on c). auto.
Qed.

(* Any two orders of the blocks end at the same facts. *)
Theorem ends_alike order1 order2 E1 E2 :
  (forall b, In b blocks <-> In b order1) -> (forall b, In b blocks <-> In b order2) ->
  run empty (conduct order1) (Gives (Ok 0)) E1 -> run empty (conduct order2) (Gives (Ok 0)) E2 ->
  forall f, find (facts E1) f = find (facts E2) f.
Proof.
  intros C1 C2 H1 H2. apply ended_alike; [exact (conduct_ends order1 E1 C1 H1) | exact (conduct_ends order2 E2 C2 H2)].
Qed.

(* Where a refusal is reported: the conductor's check of a block holds
   whatever the block's verdict, and waking such checks refuses nothing
   (the checked and wake parts of `conductor_all`). *)
Corollary block_check_never_refuses s b C L o s1 :
  checked s b [] 0 o s1 -> In b blocks -> open s = [] -> length (place s) = 1 -> (forall x, In x C -> In x blocks) ->
  invariant s -> status_but b C s L -> o = Gives (Ok 0).
Proof.
  intros H B Op Pl HC I S. destruct conductor_all as [_ [_ [_ [Ch _]]]].
  apply (Ch _ _ _ _ _ _ H b C L B eq_refl eq_refl eq_refl Op Pl HC I S).
Qed.

Corollary waking_blocks_never_refuses s cs o s1 C L :
  wake s cs o s1 -> (forall c, In c cs -> conductor_pending c /\ In (of_question c) C) -> (forall x, In x C -> In x blocks) ->
  invariant s -> status C s (cs ++ L) -> o = Gives (Ok 0).
Proof.
  intros H Hcs HC I S. destruct conductor_all as [_ [_ [_ [_ W]]]]. apply (W _ _ _ _ H C L Hcs HC I S).
Qed.

End Blocks.

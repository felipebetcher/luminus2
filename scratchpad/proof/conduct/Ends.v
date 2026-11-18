(* Any order of blocks ends alike, over the design.

   The conductor checks one question per block, in any order, in no
   frame (`conduct`). A block's rule is its try: an attempt of the
   block's work, whose verdict is the answer, as a value (`try_work`).
   The check is made with 0, the unit of the join, so it holds whatever
   the verdict. A try that waits stops its question, the check is kept
   on the fact it waits on, and the commit of the block that tells that
   fact wakes it. Facts are told once. Each block tells only facts it
   owns, and checks only questions whose rules read its own facts
   (`Locality.v`). Then:

   - `ends_alike`: two runs of the conductor, in any two orders of the
     blocks, end with the same facts, and every block is reported alike
     in both: admitted or refused with its verdict, from the facts the
     others told; or undecided, waiting on a fact.
   - `refused_leaves_nothing`: a refused block's facts are in neither
     end. A block that waits on one of them is undecided, never refused
     for a failure that is not its own.
   - `checks_never_stop`: the conductor's run gives, whatever the blocks
     do; a refusal is reported in the report of its block, never as a
     stop of the conductor.

   The argument, in three parts:
   - growth (`facts_grow_all`): a run only adds facts in front of those
     it started with, and never two of one key;
   - a block alone (`completes_more`, `stops_more`, `not_both`): a try
     that completes from some facts completes alike, with the same tells,
     from any facts that include them and agree on its own; one that
     stops on a fact still where it was stops alike; one try does not
     both complete and stop. Where the conductor stood does not matter
     (`block_try_moved`, Places.v);
   - the end of a run (`ended`): every fact there was told by a block
     that completed from facts already there, and every block completed
     or is stuck where the run ends. Two such ends have the same facts
     (`ended_alike`): a fact of one was told by a block that, by
     locality, completes alike in the other, where it cannot be stuck,
     since it would both complete and stop there.
   That every run of the conductor ends so is `conduct_ends`, by one
   induction over the design's seven relations (`conductor_all`). Each
   check of a block's question leaves the block done, or kept on a fact
   still absent. Each wake leaves every block it woke so.

   What is assumed of the blocks: facts are told once (`once`); each
   block tells only facts it owns (`reads_any`), and no two blocks own
   one fact; a check is made only of a question whose rules read the
   block's own facts; and no block's work reaches another block's
   question (`reach_inner`; Conductor.v shows what asking one does). *)
From Stdlib Require Import List Arith Bool.
From Stdlib Require Cantor.
From Proof Require Import Design DCore DSimulate Determinism Verdict Locality Places.
Import ListNotations.

(* ------------------------------------------------------------ growth *)

Definition keys (l : list (nat * nat)) := map fst l.
Definition suffix (F L : list (nat * nat)) := exists l, L = l ++ F.
Definition growing_facts (F F1 : list (nat * nat)) := NoDup (keys F) -> NoDup (keys F1) /\ suffix F F1.

Lemma gf_refl F : growing_facts F F.
Proof. intros N. split; [auto | exists []; auto]. Qed.

Lemma gf_same F F1 : F1 = F -> growing_facts F F1.
Proof. intros ->. apply gf_refl. Qed.

Lemma gf_trans F G H : growing_facts F G -> growing_facts G H -> growing_facts F H.
Proof.
  intros A B N. destruct (A N) as [N1 [l1 E1]]. destruct (B N1) as [N2 [l2 E2]].
  split; [auto | exists (l2 ++ l1); rewrite E2, E1, app_assoc; auto].
Qed.

Lemma find_none_not_key (l : list (nat * nat)) f : find l f = None -> ~ In f (keys l).
Proof.
  induction l as [|[k v] l IH]; simpl; auto. destruct (Nat.eqb f k) eqn:E; [discriminate |].
  intros N [H|H]; [subst; rewrite Nat.eqb_refl in E; discriminate | apply (IH N H)].
Qed.

Lemma tell_growing s f v s1 : tell_fact once s f v = Some s1 -> growing_facts (facts s) (facts s1).
Proof.
  unfold tell_fact, once. intros e N.
  destruct (find (facts s) f) as [w|] eqn:F.
  - destruct (Nat.eqb w v) eqn:E; [| discriminate]. rewrite Nat.eqb_refl in e. inversion e; subst.
    split; [auto | exists []; auto].
  - inversion e; subst. simpl. split; [constructor; [apply find_none_not_key | ]; auto | exists [(f, v)]; auto].
Qed.

Lemma reading_facts s q o s1 : reading once always s q = Some (o, s1) -> facts s1 = facts s.
Proof. destruct q; simpl; intros e; try discriminate; inversion e; subst; auto. Qed.

Section Growth.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Local Abbreviation run := (run once always cells_of rule declare).
Local Abbreviation tried := (tried once always cells_of rule declare).
Local Abbreviation labels := (labels once always cells_of rule declare).
Local Abbreviation asked := (asked once always cells_of rule declare).
Local Abbreviation rounds := (rounds once always cells_of rule declare).
Local Abbreviation checked := (checked once always cells_of rule declare).
Local Abbreviation wake := (wake once always cells_of rule declare).

Definition growing (s s1 : state) := growing_facts (facts s) (facts s1).

Scheme run_g := Induction for Design.run Sort Prop
  with tried_g := Induction for Design.tried Sort Prop
  with labels_g := Induction for Design.labels Sort Prop
  with asked_g := Induction for Design.asked Sort Prop
  with rounds_g := Induction for Design.rounds Sort Prop
  with checked_g := Induction for Design.checked Sort Prop
  with wake_g := Induction for Design.wake Sort Prop.
Combined Scheme design_g from run_g, tried_g, labels_g, asked_g, rounds_g, checked_g, wake_g.

Theorem facts_grow_all :
  (forall s p o s1, run s p o s1 -> growing s s1) /\
  (forall s p o s1, tried s p o s1 -> growing s s1) /\
  (forall s o s1, labels s o s1 -> growing s s1) /\
  (forall s q o s1, asked s q o s1 -> growing s s1) /\
  (forall s q a o s1, rounds s q a o s1 -> growing s s1) /\
  (forall s q us a o s1, checked s q us a o s1 -> growing s s1) /\
  (forall s cs o s1, wake s cs o s1 -> growing s s1).
Proof.
  apply (design_g once always cells_of rule declare
    (fun s p o s1 _ => growing s s1) (fun s p o s1 _ => growing s s1) (fun s o s1 _ => growing s s1)
    (fun s q o s1 _ => growing s s1) (fun s q a o s1 _ => growing s s1)
    (fun s q us a o s1 _ => growing s s1) (fun s cs o s1 _ => growing s s1));
    intros;
    repeat match goal with
    | e : told _ _ _ _ _ = Some _ |- _ => apply (told_tell once cells_of) in e; apply tell_growing in e
    | e : enter _ ?s = Some ?s0 |- _ =>
        let F := fresh "F" in destruct (enter_open _ _ _ e) as [_ [F _]]; clear e;
        assert (growing_facts (facts s) (facts s0)) by (apply gf_same; exact F); clear F
    | e : reading _ _ ?s _ = Some (_, ?s1) |- _ =>
        assert (growing_facts (facts s) (facts s1)) by (apply gf_same; exact (reading_facts _ _ _ _ e)); clear e
    | H : Design.tried _ _ _ _ _ ?s _ _ ?s1 |- context [undo ?s ?s1] => rewrite (@undo_tried _ _ _ _ _ _ _ _ _ H)
    | H : Design.tried _ _ _ _ _ ?s _ _ ?s1, H0 : context [undo ?s ?s1] |- _ =>
        rewrite (@undo_tried _ _ _ _ _ _ _ _ _ H) in H0
    | H : Design.rounds _ _ _ _ _ (viewed ?s _) _ _ _ ?s1 |- context [undo ?s (closed ?s ?s1)] =>
        rewrite (@undo_closed_rounds _ _ _ _ _ _ _ _ _ _ _ H)
    end;
    try (destruct (refused _));
    unfold growing in *;
    cbn [facts with_place framed rejoined back closed keep readied rescope restore opened viewed] in *;
    eauto 6 using gf_trans, gf_refl.
Qed.

Theorem never_bounded :
  (forall s p o s1, run s p o s1 -> o <> Stops Bounded) /\
  (forall s p o s1, tried s p o s1 -> o <> Stops Bounded) /\
  (forall s o s1, labels s o s1 -> o <> Stops Bounded) /\
  (forall s q o s1, asked s q o s1 -> o <> Stops Bounded) /\
  (forall s q a o s1, rounds s q a o s1 -> o <> Stops Bounded) /\
  (forall s q us a o s1, checked s q us a o s1 -> o <> Stops Bounded) /\
  (forall s cs o s1, wake s cs o s1 -> o <> Stops Bounded).
Proof.
  apply (design_g once always cells_of rule declare
    (fun s p o s1 _ => o <> Stops Bounded) (fun s p o s1 _ => o <> Stops Bounded) (fun s o s1 _ => o <> Stops Bounded)
    (fun s q o s1 _ => o <> Stops Bounded) (fun s q a o s1 _ => o <> Stops Bounded)
    (fun s q us a o s1 _ => o <> Stops Bounded) (fun s cs o s1 _ => o <> Stops Bounded));
    intros; auto; try discriminate.
  all: try (match goal with H : reading _ _ ?st ?q = Some _ |- _ =>
         destruct q; simpl in H;
         repeat match type of H with context [match ?x with _ => _ end] => destruct x end;
         inversion H; subst; discriminate end).
  all: try (match goal with |- settled ?s1 ?o <> _ =>
         unfold settled; destruct (settles s1 o); [discriminate | auto] end).
  all: try (match goal with |- (match ?o with _ => _ end) <> _ => destruct o; simpl; [discriminate | auto] end).
  all: try (match goal with |- context [match ?r with _ => _ end] => destruct r; discriminate end).
Qed.

End Growth.

Lemma only_mono (P Q : step -> Prop) p : (forall st, P st -> Q st) -> only P p -> only Q p.
Proof. intros I. induction 1; constructor; auto. Qed.

(* ------------------------------------------------- lists of facts *)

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

(* ------------------------------------------------------ the blocks *)

Section Blocks.
Variable cells_of : nat -> list nat.
Variable blocks : list nat.
Variable work : nat -> prog.
Variable inner : nat -> prog.
Variable inner_declare : nat -> declared.

Definition is_block (q : nat) := existsb (Nat.eqb q) blocks.
Definition rule (q : nat) : prog := if is_block q then try_work (work q) else inner q.
Definition declare (q : nat) : declared := if is_block q then block_declared else inner_declare q.

Local Abbreviation run := (run once always cells_of rule declare).
Local Abbreviation tried := (tried once always cells_of rule declare).
Local Abbreviation labels := (labels once always cells_of rule declare).
Local Abbreviation asked := (asked once always cells_of rule declare).
Local Abbreviation rounds := (rounds once always cells_of rule declare).
Local Abbreviation checked := (checked once always cells_of rule declare).
Local Abbreviation wake := (wake once always cells_of rule declare).

(* What a block owns, the questions it reaches, and those whose rules
   read only its own facts. *)
Variable own : nat -> nat -> Prop.
Hypothesis own_dec : forall b f, {own b f} + {~ own b f}.
Variable reach local : nat -> nat -> Prop.
Hypothesis reach_inner : forall b q, In b blocks -> reach b q -> is_block q = false.
Hypothesis local_reached : forall b q, local b q -> reach b q.
Hypothesis rules_read_any : forall b q, In b blocks -> reach b q -> only (reads_any (own b) (reach b) (local b)) (inner q).
Hypothesis local_rules_read_fixed :
  forall b q, In b blocks -> local b q -> only (reads_fixed (own b) (fun _ => False) (local b)) (inner q).
Hypothesis work_reads_any : forall b, In b blocks -> only (reads_any (own b) (reach b) (local b)) (work b).
Hypothesis own_unique : forall b c f, In b blocks -> In c blocks -> own b f -> own c f -> b = c.

Lemma is_block_in b : In b blocks -> is_block b = true.
Proof. intros B. unfold is_block. apply existsb_exists. exists b. split; [auto | apply Nat.eqb_refl]. Qed.

Lemma rule_is_try b : In b blocks -> rule b = try_work (work b).
Proof. intros B. unfold rule. rewrite (is_block_in b B). auto. Qed.

Lemma declare_block b : In b blocks -> declare b = block_declared.
Proof. intros B. unfold declare. rewrite (is_block_in b B). auto. Qed.

Lemma block_stage b : In b blocks -> stage_of_key declare (key_of b []) = 0.
Proof. intros B. unfold stage_of_key, key_of. rewrite Cantor.cancel_of_to. simpl. rewrite (declare_block b B). auto. Qed.

(* Where a block's try starts: the facts, its question open, the
   conductor at its first step and nothing kept around it. Where the
   conductor stood, and what it kept, change nothing
   (`block_try_moved`). *)
Definition start (b : nat) (F : list (nat * nat)) := rule_state (key_of b []) F [0; 0] [].

(* A try completes: it gives, or a conflict stops it, which its attempt
   takes back as a refusal. *)
Definition completes b F r s1 :=
  tried (start b F) (work b) (Gives r) s1 \/
  (r = Refused conflicted /\ exists x y p, tried (start b F) (work b) (Stops (Conflict x y p)) s1).
Definition stops_at b F g := exists s1, tried (start b F) (work b) (Stops (Waits g)) s1.

Definition included (F F' : list (nat * nat)) := forall f v, find F f = Some v -> find F' f = Some v.
Definition agree_on b (F F' : list (nat * nat)) := forall f, own b f -> find F f = find F' f.
Definition own_absent b (F : list (nat * nat)) := forall x, own b x -> find F x = None.

(* Locality for a block's try, with a set of facts fixed besides its own. *)
Lemma locality_for b (before gone : nat -> Prop) :
  In b blocks -> (forall g, gone g -> ~ own b g) ->
  forall s p o s1, tried s p o s1 -> kept_fixed (own b) before (local b) s -> only (reads_any (own b) (reach b) (local b)) p ->
  forall t, grows (own b) before gone s t -> stays_absent (own b) before gone o ->
  exists t1, tried t p o t1 /\ grows (own b) before gone s1 t1.
Proof.
  intros B G s p o s1 H K O t A Sa.
  refine (proj2 (proj2 (proj1 (proj2 (locality_all once always cells_of rule declare (own b) before (reach b) (local b)
     (local_reached b) _ _ gone G)) s p o s1 H K O)) t A Sa).
  - intros q R. unfold rule. rewrite (reach_inner b q B R). apply rules_read_any; auto.
  - intros q L. unfold rule. rewrite (reach_inner b q B (local_reached b q L)).
    eapply only_mono; [| apply (local_rules_read_fixed b q B L)].
    intros st. destruct st as [[]| | | |]; simpl; auto; intros [X|[]]; left; auto.
Qed.

Lemma start_kept b before F : kept_fixed (own b) before (local b) (start b F).
Proof. intros c H. destruct H. Qed.

Lemma grows_start b before gone F F' :
  included F F' -> agree_on b F F' -> (forall f, before f -> find F f = find F' f) ->
  (forall g, gone g -> find F' g = None) ->
  grows (own b) before gone (start b F) (start b F').
Proof.
  intros I A Bf G. unfold grows, start, rule_state; simpl. repeat split; auto.
  intros f [X|X]; auto.
Qed.

Theorem completes_more b F F' r s1 :
  In b blocks -> completes b F r s1 -> included F F' -> agree_on b F F' ->
  exists t1, completes b F' r t1 /\ included (facts s1) (facts t1) /\ agree_on b (facts s1) (facts t1).
Proof.
  intros B C I A.
  assert (Gr : grows (own b) (fun _ => False) (fun _ => False) (start b F) (start b F'))
    by (apply grows_start; auto; intros f []).
  destruct C as [H|[er [x [y [p H]]]]];
    (destruct (locality_for b (fun _ => False) (fun _ => False) B (fun _ x => match x with end) _ _ _ _ H
                (start_kept b _ F) (work_reads_any b B) (start b F') Gr) as [t1 [H1 G1]];
     [intros g e; discriminate |]);
    destruct G1 as (Gf & Gx & _);
    (exists t1; split; [| split; [auto | intros f O; apply Gx; left; auto]]).
  - left. auto.
  - right. split; [auto | eauto].
Qed.

Theorem stops_more b F F' g :
  In b blocks -> stops_at b F g -> included F F' -> agree_on b F F' -> find F' g = find F g ->
  stops_at b F' g.
Proof.
  intros B [s1 H] I A E.
  destruct (find F g) as [w|] eqn:Fg.
  - (* the fact is there, and the same, in both *)
    set (before := fun x => x = g).
    assert (Gr : grows (own b) before (fun _ => False) (start b F) (start b F')).
    { apply grows_start; auto. intros f e. unfold before in e. subst. rewrite Fg, E. auto. intros x []. }
    destruct (locality_for b before (fun _ => False) B (fun _ x => match x with end) _ _ _ _ H
                (start_kept b _ F) (work_reads_any b B) _ Gr) as [t1 [H1 _]].
    + intros x e. inversion e; subst. left. right. reflexivity.
    + exists t1. auto.
  - (* the fact is in neither *)
    set (gone := fun x => x = g /\ ~ own b x).
    assert (Gn : forall x, gone x -> ~ own b x) by (intros x [_ N]; auto).
    assert (Gr : grows (own b) (fun _ => False) gone (start b F) (start b F')).
    { apply grows_start; auto. intros f []. intros x [e _]. subst. rewrite E. auto. }
    destruct (locality_for b (fun _ => False) gone B Gn _ _ _ _ H
                (start_kept b _ F) (work_reads_any b B) _ Gr) as [t1 [H1 _]].
    + intros x e. inversion e; subst. destruct (own_dec b x) as [O|N]; [left; left; auto | right; split; auto].
    + exists t1. auto.
Qed.

Theorem not_both b F r s1 g : completes b F r s1 -> stops_at b F g -> False.
Proof.
  intros [H|[_ [x [y [p H]]]]] [s2 H2];
    destruct (deterministic_tried once always cells_of rule declare _ _ _ _ H _ _ H2) as [e _]; discriminate.
Qed.

Lemma completes_unique b F r r' s1 s1' : completes b F r s1 -> completes b F r' s1' -> r = r' /\ s1 = s1'.
Proof.
  intros [H|[er [x [y [p H]]]]] [H'|[er' [x' [y' [p' H']]]]];
    destruct (deterministic_tried once always cells_of rule declare _ _ _ _ H _ _ H') as [eo es]; subst;
    try discriminate; inversion eo; subst; auto.
Qed.

Lemma stops_unique b F g g' : stops_at b F g -> stops_at b F g' -> g = g'.
Proof.
  intros [s1 H] [s1' H']. destruct (deterministic_tried once always cells_of rule declare _ _ _ _ H _ _ H') as [eo _].
  inversion eo. auto.
Qed.

(* What a try that gives adds is the block's own: a fact it does not own
   and the start lacks is lacking in every store that grows from it, the
   end of the try included. *)
Theorem completes_adds_own b F x s1 f v :
  In b blocks -> completes b F (Ok x) s1 -> find (facts s1) f = Some v -> find F f = None -> own b f.
Proof.
  intros B [H|[er _]] e n; [| discriminate].
  destruct (own_dec b f) as [O|N]; [auto | exfalso].
  set (gone := fun g => g = f).
  assert (Gr : grows (own b) (fun _ => False) gone (start b F) (start b F))
    by (apply grows_start; [intros g w; auto | intros g _; auto | intros g [] | intros g eg; unfold gone in eg; subst; auto]).
  destruct (locality_for b (fun _ => False) gone B (fun g eg => ltac:(unfold gone in eg; subst; exact N)) _ _ _ _ H
              (start_kept b _ F) (work_reads_any b B) _ Gr) as [t1 [H1 G1]]; [intros g eg; discriminate |].
  destruct (deterministic_tried once always cells_of rule declare _ _ _ _ H _ _ H1) as [_ et]. subst t1.
  destruct G1 as (_ & _ & _ & _ & _ & _ & _ & _ & Gg). rewrite (Gg f eq_refl) in e. discriminate.
Qed.

Lemma completes_extends b F r sb : completes b F r sb -> NoDup (keys F) -> NoDup (keys (facts sb)) /\ suffix F (facts sb).
Proof.
  intros C N. assert (H : exists o, tried (start b F) (work b) o sb) by (destruct C as [H|[_ [x [y [p H]]]]]; eauto).
  destruct H as [o H]. exact (proj1 (proj2 (facts_grow_all cells_of rule declare)) _ _ _ _ H N).
Qed.

(* ----------------------------------------------- the end of a run *)

(* What a block that completed tells: where it holds, the facts its try
   added. A refused try is taken back whole, and tells nothing. *)
Definition tells (b : nat) (F : list (nat * nat)) (r : result) (s1 : state) (f v : nat) :=
  exists x, r = Ok x /\ find (facts s1) f = Some v /\ find F f = None.

(* A block done: it completed from facts the run has, none of its own
   among them, and what it told is there. *)
Definition done b (E : state) :=
  exists F r s1, suffix F (facts E) /\ own_absent b F /\ completes b F r s1 /\
    forall f v, tells b F r s1 f v -> find (facts E) f = Some v.

(* A block stuck: it stopped on a fact from facts the run still has, the
   fact is where it was, and nothing of its own is told. *)
Definition stuck b (L : list (nat * nat)) g :=
  exists F0, suffix F0 L /\ stops_at b F0 g /\ find L g = find F0 g /\ own_absent b L.

Definition history (s : state) := forall f v, find (facts s) f = Some v ->
  exists b F r s1, In b blocks /\ suffix F (facts s) /\ own_absent b F /\ completes b F r s1 /\ tells b F r s1 f v.

Definition ended (E : state) :=
  NoDup (keys (facts E)) /\ history E /\ (forall b, In b blocks -> done b E \/ exists g, stuck b (facts E) g).

(* The facts of a list but those a block owns. *)
Definition without b (L : list (nat * nat)) := filter (fun p => if own_dec b (fst p) then false else true) L.

Lemma find_without b L f : find (without b L) f = if own_dec b f then None else find L f.
Proof.
  induction L as [|[k v] L IH]; simpl; [destruct (own_dec b f); auto |].
  destruct (own_dec b k) as [Ok|Nk]; simpl.
  - rewrite IH. destruct (Nat.eqb f k) eqn:E; auto.
    apply Nat.eqb_eq in E. subst. destruct (own_dec b k); [auto | contradiction].
  - destruct (Nat.eqb f k) eqn:E; auto.
    apply Nat.eqb_eq in E. subst. destruct (own_dec b k); [contradiction | auto].
Qed.

Lemma without_own b L f : own b f -> find (without b L) f = None.
Proof. intros O. rewrite find_without. destruct (own_dec b f); [auto | contradiction]. Qed.

Lemma without_other b L f v : own_absent b L -> find L f = Some v -> find (without b L) f = Some v.
Proof.
  intros A e. rewrite find_without. destruct (own_dec b f) as [O|_]; [rewrite (A f O) in e; discriminate | auto].
Qed.

Lemma included_absent b F L : included F L -> own_absent b L -> own_absent b F.
Proof.
  intros I A x O. destruct (find F x) as [w|] eqn:E; auto. specialize (I x w E). rewrite (A x O) in I. discriminate.
Qed.

(* Two tries of one block, from facts that are each included in the
   facts of a list but the block's own, complete alike. *)
Lemma completes_same b F1 F2 L r1 r2 s1 s2 :
  In b blocks -> completes b F1 r1 s1 -> completes b F2 r2 s2 -> own_absent b F1 -> own_absent b F2 ->
  included F1 L -> included F2 L ->
  r1 = r2 /\ (forall f, own b f -> find (facts s1) f = find (facts s2) f).
Proof.
  intros B C1 C2 A1 A2 I1 I2.
  set (t := without b L).
  assert (In1 : included F1 t)
    by (intros g w eg; unfold t; rewrite find_without; destruct (own_dec b g) as [O|_]; [rewrite (A1 g O) in eg; discriminate | apply I1; auto]).
  assert (In2 : included F2 t)
    by (intros g w eg; unfold t; rewrite find_without; destruct (own_dec b g) as [O|_]; [rewrite (A2 g O) in eg; discriminate | apply I2; auto]).
  assert (Ag1 : agree_on b F1 t) by (intros g O; unfold t; rewrite without_own, (A1 g O); auto).
  assert (Ag2 : agree_on b F2 t) by (intros g O; unfold t; rewrite without_own, (A2 g O); auto).
  destruct (completes_more b F1 t r1 s1 B C1 In1 Ag1) as [t1 [D1 [_ G1]]].
  destruct (completes_more b F2 t r2 s2 B C2 In2 Ag2) as [t2 [D2 [_ G2]]].
  destruct (completes_unique b t r1 r2 t1 t2 D1 D2) as [er et]. subst t2.
  split; [auto | intros f O; rewrite (G1 f O), (G2 f O); auto].
Qed.

Theorem ended_included E1 E2 : ended E1 -> ended E2 ->
  forall n F, suffix F (facts E1) -> length F <= n -> included F (facts E2).
Proof.
  intros [U1 [H1 K1]] [U2 [H2 K2]].
  induction n as [|n IH]; intros F S L f v e.
  - destruct F; [discriminate | simpl in L; inversion L].
  - pose proof (find_suffix _ F f v U1 S e) as e1.
    destruct (H1 f v e1) as [b [Fw [r [s1 [B [Sw [Aw [Cw [x [er [es nw]]]]]]]]]]]. subst r.
    assert (Lw : length Fw <= n).
    { pose proof (suffix_shorter Fw F (facts E1) f U1 Sw S nw ltac:(congruence)). apply le_S_n. eapply Nat.le_trans; eauto. }
    assert (Iw : included Fw (facts E2)) by (apply IH; auto).
    assert (O : own b f) by (apply (completes_adds_own b Fw x s1 f v B Cw es nw)).
    destruct (K2 b B) as [[F2 [r2 [s2 [S2 [A2 [C2 T2]]]]]]|[gw [F0 [S0 [St0 [Eg A0]]]]]].
    + (* done in the other: alike *)
      assert (I2 : included F2 (facts E2)) by (intros g w eg; eapply find_suffix; eauto).
      destruct (completes_same b Fw F2 (facts E2) (Ok x) r2 s1 s2 B Cw C2 Aw A2 Iw I2) as [er2 Same]. subst r2.
      apply T2. exists x. split; [auto |]. split; [rewrite <- (Same f O); auto | apply A2; auto].
    + (* stuck in the other: it would both complete and stop there *)
      exfalso.
      assert (I0 : included F0 (facts E2)) by (intros g w eg; eapply find_suffix; eauto).
      assert (Ag0 : agree_on b F0 (facts E2)) by (intros g Og; rewrite (A0 g Og); apply (included_absent b F0 (facts E2) I0 A0); auto).
      pose proof (stops_more b F0 (facts E2) gw B St0 I0 Ag0 Eg) as Se.
      assert (AgE : agree_on b Fw (facts E2)) by (intros g Og; rewrite (Aw g Og), (A0 g Og); auto).
      destruct (completes_more b Fw (facts E2) (Ok x) s1 B Cw Iw AgE) as [t1 [Ce _]].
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

(* What the end of a run reports of a block: the verdict of its try, from
   facts the run has; or undecided, waiting on a fact. *)
Definition reported b (E : state) (v : verdict) :=
  (exists r, v = Answered r /\ exists F s1, suffix F (facts E) /\ own_absent b F /\ completes b F r s1 /\
     forall f w, tells b F r s1 f w -> find (facts E) f = Some w) \/
  (exists g, v = Undecided [g] /\ stuck b (facts E) g).

Lemma reported_ended E b : ended E -> In b blocks -> exists v, reported b E v.
Proof.
  intros [_ [_ K]] B. destruct (K b B) as [[F [r [s1 D]]]|[g St]].
  - exists (Answered r). left. exists r. split; [auto | exists F, s1; auto].
  - exists (Undecided [g]). right. eauto.
Qed.

Lemma reported_alike E1 E2 b v : ended E1 -> ended E2 -> (forall f, find (facts E1) f = find (facts E2) f) ->
  In b blocks -> reported b E1 v -> reported b E2 v.
Proof.
  intros N1 N2 Same B R. pose proof N2 as [U2 [_ K2]].
  assert (Inc : forall F, suffix F (facts E1) -> included F (facts E2)).
  { intros F S g w eg. rewrite <- Same. eapply find_suffix; eauto. apply N1. }
  destruct R as [[r [-> [F1 [s1 [S1 [A1 [C1 T1]]]]]]]|[g [-> [F0 [S0 [St0 [Eg A0]]]]]]].
  - destruct (K2 b B) as [[F2 [r2 [s2 [S2 [A2 [C2 T2]]]]]]|[g2 [F0 [S0 [St0 [Eg A0]]]]]].
    + assert (I2 : included F2 (facts E2)) by (intros g w eg; eapply find_suffix; eauto).
      destruct (completes_same b F1 F2 (facts E2) r r2 s1 s2 B C1 C2 A1 A2 (Inc F1 S1) I2) as [-> _].
      left. exists r2. split; [auto | exists F2, s2; auto].
    + exfalso.
      assert (I0 : included F0 (facts E2)) by (intros g w eg; eapply find_suffix; eauto).
      assert (Ag0 : agree_on b F0 (facts E2)) by (intros g Og; rewrite (A0 g Og); apply (included_absent b F0 (facts E2) I0 A0); auto).
      pose proof (stops_more b F0 (facts E2) g2 B St0 I0 Ag0 Eg) as Se.
      assert (AgE : agree_on b F1 (facts E2)) by (intros g Og; rewrite (A1 g Og), (A0 g Og); auto).
      destruct (completes_more b F1 (facts E2) r s1 B C1 (Inc F1 S1) AgE) as [t1 [Ce _]].
      eapply not_both; eauto.
  - assert (A2 : own_absent b (facts E2)) by (intros x O; rewrite <- Same; auto).
    assert (I0 : included F0 (facts E2)) by (apply Inc; auto).
    assert (Ag0 : agree_on b F0 (facts E2)) by (intros x O; rewrite (A2 x O); apply (included_absent b F0 (facts E2) I0 A2); auto).
    assert (Se : stops_at b (facts E2) g) by (apply (stops_more b F0 (facts E2) g B St0 I0 Ag0); rewrite <- Same; auto).
    destruct (K2 b B) as [[F2 [r2 [s2 [S2 [A2' [C2 T2]]]]]]|[g2 [F3 [S3 [St3 [Eg3 A3]]]]]].
    + exfalso.
      assert (I2 : included F2 (facts E2)) by (intros h w eh; eapply find_suffix; eauto).
      assert (AgE : agree_on b F2 (facts E2)) by (intros x O; rewrite (A2' x O), (A2 x O); auto).
      destruct (completes_more b F2 (facts E2) r2 s2 B C2 I2 AgE) as [t1 [Ce _]].
      eapply not_both; eauto.
    + assert (I3 : included F3 (facts E2)) by (intros h w eh; eapply find_suffix; eauto).
      assert (Ag3 : agree_on b F3 (facts E2)) by (intros x O; rewrite (A3 x O); apply (included_absent b F3 (facts E2) I3 A3); auto).
      pose proof (stops_more b F3 (facts E2) g2 B St3 I3 Ag3 Eg3) as Se3.
      rewrite (stops_unique b (facts E2) g g2 Se Se3).
      right. exists g2. split; [auto | exists F3; auto].
Qed.

(* A refused block leaves nothing: no fact it owns is in the end. *)
Theorem refused_leaves_nothing E a d : ended E -> In a blocks -> reported a E (Answered (Refused d)) ->
  forall f, own a f -> find (facts E) f = None.
Proof.
  intros [U [H K]] Ba R f O. destruct (find (facts E) f) as [v|] eqn:e; auto. exfalso.
  destruct (H f v e) as [b [F [r [s1 [B [S [A [C [x [er [es n]]]]]]]]]]]. subst r.
  assert (Eb : b = a) by (apply (own_unique b a f); auto; eapply completes_adds_own; eauto). subst b.
  destruct R as [[r [er [F1 [t1 [S1 [A1 [C1 _]]]]]]]|[g [eg _]]]; [| discriminate].
  inversion er; subst r.
  assert (I : forall G, suffix G (facts E) -> included G (facts E)) by (intros G SG g w eg; eapply find_suffix; eauto).
  destruct (completes_same a F F1 (facts E) (Ok x) (Refused d) s1 t1 Ba C C1 A A1 (I F S) (I F1 S1)) as [e' _].
  discriminate.
Qed.

(* ------------------------------------------------- the conductor *)

(* Where a block stands in an order: the first place it is at. *)
Fixpoint index (l : list nat) (b : nat) : nat :=
  match l with [] => 0 | x :: l => if Nat.eqb x b then 0 else S (index l b) end.

Lemma index_nth l i b : NoDup l -> nth_error l i = Some b -> index l b = i.
Proof.
  revert i. induction l as [|x l IH]; intros i N e; [destruct i; discriminate |].
  inversion N as [|y m X N']; subst. destruct i as [|i]; simpl in e |- *.
  - inversion e; subst. rewrite Nat.eqb_refl. auto.
  - destruct (Nat.eqb x b) eqn:E.
    + apply Nat.eqb_eq in E. subst. exfalso. apply X. eapply nth_error_In; eauto.
    + f_equal. apply IH; auto.
Qed.

Lemma index_inj l b b' : In b l -> In b' l -> index l b = index l b' -> b = b'.
Proof.
  induction l as [|x l IH]; simpl; [intros [] |].
  intros H H' e. destruct (Nat.eqb x b) eqn:E, (Nat.eqb x b') eqn:E'.
  - apply Nat.eqb_eq in E, E'. congruence.
  - discriminate.
  - discriminate.
  - injection e as e. apply Nat.eqb_neq in E, E'.
    destruct H as [H|H]; [contradiction |]. destruct H' as [H'|H']; [contradiction |]. auto.
Qed.

Lemma in_swap (l : list nat) b C x : In x (l ++ b :: C) <-> In x ((b :: l) ++ C).
Proof. simpl. rewrite !in_app_iff. simpl. tauto. Qed.

Lemma same_path_refl p : same_path p p = true.
Proof. induction p as [|x p IH]; simpl; auto. rewrite Nat.eqb_refl. auto. Qed.

Lemma code_inj (a b : option nat) : code a = code b -> a = b.
Proof. destruct a, b; simpl; congruence. Qed.

Lemma still_kept_some s c : still_kept s c = true -> exists x, In x (waiting s) /\ same_check x c = true.
Proof.
  unfold still_kept. intros H. apply existsb_exists in H. destruct H as [x [Hx E]].
  apply andb_prop in E. destruct E as [E _]. eauto.
Qed.

Lemma still_kept_self s c : In c (waiting s) -> still_kept s c = true.
Proof.
  intros H. unfold still_kept. apply existsb_exists. exists c. split; [auto |].
  unfold same_check. rewrite same_path_refl, Nat.eqb_refl. auto.
Qed.

Lemma committed_spec s s1 c g : staged declare s = false -> In c (waiting s) -> on c = Some g ->
  find (facts s1) g <> find (facts s) g -> In c (committed declare s s1).
Proof.
  intros St H Oc N. unfold committed. rewrite St. apply filter_In. split; [auto |]. rewrite Oc.
  destruct (Nat.eqb (code (find (facts s1) g)) (code (find (facts s) g))) eqn:E; [| auto].
  apply Nat.eqb_eq, code_inj in E. contradiction.
Qed.

Lemma rule_state_unstaged b F p W : In b blocks -> staged declare (rule_state (key_of b []) F p W) = false.
Proof.
  intros B. change (staged declare (rule_state (key_of b []) F p W)) with (Nat.ltb 0 (stage_of_key declare (key_of b []))).
  rewrite (block_stage b B). auto.
Qed.

Lemma done_grows b s s1 : NoDup (keys (facts s1)) -> suffix (facts s) (facts s1) -> done b s -> done b s1.
Proof.
  intros N S [F [r [sb [SF [A [C T]]]]]]. exists F, r, sb. split; [eapply suffix_trans; eauto | split; [auto | split; [auto |]]].
  intros f v Tf. eapply find_suffix; eauto.
Qed.

Lemma stuck_grows b L L1 g : stuck b L g -> NoDup (keys L1) -> suffix L L1 -> find L1 g = find L g -> own_absent b L1 ->
  stuck b L1 g.
Proof.
  intros [F0 [S0 [St0 [E0 A0]]]] N S E A. exists F0. split; [eapply suffix_trans; eauto | split; [auto | split; [congruence | auto]]].
Qed.

Section Conductor.
(* Where the conductor checks each block: its step in the order. *)
Variable pos : nat -> nat.
Hypothesis pos_injective : forall b b', In b blocks -> In b' blocks -> pos b = pos b' -> b = b'.

(* A check the conductor keeps: of a block's question, at its step. *)
Definition placed (c : pending) :=
  In (of_question c) blocks /\ told_answer c = 0 /\ at_scope c = [] /\ at_forces c = [] /\ at_open c = [] /\
  of_uses c = [] /\ at_place c = [pos (of_question c)] /\ on c <> None.

Definition owners (C : list nat) (s : state) := forall f v, find (facts s) f = Some v -> exists b, In b C /\ own b f.

(* A kept check: of a block of C, which owns nothing yet, stuck where it
   waits, or still to be woken (in L). *)
Definition kept_ok (C : list nat) (s : state) (L : list pending) (c : pending) :=
  placed c /\ In (of_question c) C /\ own_absent (of_question c) (facts s) /\
  ((forall g, on c = Some g -> stuck (of_question c) (facts s) g) \/ In c L).

(* Each block of C is done or kept, once; the facts are theirs. *)
Definition status (C : list nat) (s : state) (L : list pending) :=
  owners C s /\ (forall c, In c (waiting s) -> kept_ok C s L c) /\ NoDup (map of_question (waiting s)) /\
  (forall b, In b C -> done b s \/ exists c, In c (waiting s) /\ of_question c = b).
(* The same while block b runs: b is not kept. *)
Definition status_but (b : nat) (C : list nat) (s : state) (L : list pending) :=
  owners C s /\ (forall c, In c (waiting s) -> kept_ok C s L c /\ of_question c <> b) /\
  NoDup (map of_question (waiting s)) /\
  (forall b', In b' C -> b' <> b -> done b' s \/ exists c, In c (waiting s) /\ of_question c = b').

Definition invariant (s : state) := NoDup (keys (facts s)) /\ history s.

(* Where the conductor stands: no question open, at step n. *)
Definition top (s : state) (n : nat) := scope s = [] /\ forces s = [] /\ open s = [] /\ mark s = [] /\ place s = [n].

Lemma placed_same x c : placed x -> placed c -> same_check x c = true -> of_question x = of_question c.
Proof.
  intros (Bx & _ & _ & _ & _ & _ & Px & _) (Bc & _ & _ & _ & _ & _ & Pc & _) E.
  unfold same_check in E. rewrite Px, Pc in E. simpl in E. rewrite andb_true_r in E. apply Nat.eqb_eq in E. auto.
Qed.

Lemma placed_differ x c : placed x -> placed c -> same_check x c = false -> of_question x <> of_question c.
Proof.
  intros (_ & _ & _ & _ & _ & _ & Px & _) (_ & _ & _ & _ & _ & _ & Pc & _) E e.
  unfold same_check in E. rewrite Px, Pc, e in E. simpl in E. rewrite Nat.eqb_refl in E. discriminate.
Qed.

Lemma remove_placed l c : (forall x, In x l -> placed x) -> NoDup (map of_question l) -> placed c ->
  (forall y, In y (remove_one c l) <-> In y l /\ of_question y <> of_question c) /\ NoDup (map of_question (remove_one c l)).
Proof.
  induction l as [|x l IH]; intros P N Pc; simpl; [split; [intros y; split; [intros [] | intros [[] _]] | constructor] |].
  inversion N as [|y m X N']; subst.
  destruct (IH (fun z H => P z (or_intror H)) N' Pc) as [IHi IHn].
  destruct (same_check x c) eqn:E.
  - pose proof (placed_same x c (P x (or_introl eq_refl)) Pc E) as Ex.
    split; [| auto]. intros y. split.
    + intros H. split; [right; auto |]. intros e. apply X. rewrite Ex, <- e. apply in_map. auto.
    + intros [[e|H] N0]; [subst; contradiction | auto].
  - pose proof (placed_differ x c (P x (or_introl eq_refl)) Pc E) as Nx.
    split.
    + intros y. simpl. rewrite IHi. split.
      * intros [e|[H N0]]; [subst; auto | auto].
      * intros [[e|H] N0]; [left; auto | right; auto].
    + simpl. constructor; [| auto]. intros H. apply in_map_iff in H. destruct H as [z [e Hz]].
      apply IHi in Hz. destruct Hz as [Hz _]. apply X. rewrite <- e. apply in_map. auto.
Qed.

Lemma kept_ok_more b C s L c : kept_ok C s L c -> kept_ok (b :: C) s L c.
Proof. intros (P & Ic & A & K). split; [auto | split; [right; auto | auto]]. Qed.

Lemma owners_more b C s : owners C s -> owners (b :: C) s.
Proof. intros O f v e. destruct (O f v e) as [b' [H H']]. exists b'. split; [right |]; auto. Qed.

Lemma status_equiv C1 C2 s L : (forall x, In x C1 <-> In x C2) -> status C1 s L -> status C2 s L.
Proof.
  intros E [Ow [Kp [Nd Sd]]]. split; [| split; [| split; [auto |]]].
  - intros f v e. destruct (Ow f v e) as [b [H H']]. exists b. split; [apply E |]; auto.
  - intros c H. destruct (Kp c H) as (P & Ic & A & K). split; [auto | split; [apply E; auto | auto]].
  - intros b H. apply Sd. apply E. auto.
Qed.

Lemma status_drop b C s L : In b C -> status (b :: C) s L -> status C s L.
Proof.
  intros B. apply status_equiv. intros x. split; [intros [e|H]; [subst |]; auto | intros H; right; auto].
Qed.

Lemma status_but_fresh b C s L : status C s L -> ~ In b C -> status_but b C s L.
Proof.
  intros [Ow [Kp [Nd Sd]]] N. split; [auto | split; [| split; [auto |]]].
  - intros c H. split; [auto |]. destruct (Kp c H) as (_ & Ic & _). intros e. subst. contradiction.
  - intros b' H _. auto.
Qed.

Lemma status_add_done b C s L : status_but b C s L -> done b s -> status (b :: C) s L.
Proof.
  intros [Ow [Kp [Nd Sd]]] D. split; [apply owners_more; auto | split; [| split; [auto |]]].
  - intros c H. apply kept_ok_more. apply Kp. auto.
  - intros b' [e|H]; [subst; left; auto |]. destruct (Nat.eq_dec b' b) as [e|N]; [subst; left; auto | apply Sd; auto].
Qed.

Lemma status_skip c C s L : still_kept s c = false -> status C s (c :: L) -> status C s L.
Proof.
  intros Hk [Ow [Kp [Nd Sd]]]. split; [auto | split; [| split; auto]].
  intros x H. destruct (Kp x H) as (P & Ic & A & [K|[e|K]]).
  - split; [auto | split; [auto | split; [auto | left; auto]]].
  - subst x. rewrite (still_kept_self s c H) in Hk. discriminate.
  - split; [auto | split; [auto | split; [auto | right; auto]]].
Qed.

Lemma absent_of_owners b C s : owners C s -> incl C blocks -> In b blocks -> ~ In b C -> own_absent b (facts s).
Proof.
  intros Ow HC B N x O. destruct (find (facts s) x) as [v|] eqn:e; auto.
  destruct (Ow x v e) as [b' [H O']]. exfalso. apply N. rewrite (own_unique b b' x B (HC b' H) O O'). auto.
Qed.

(* Keeping a block's check where its try waits. *)
Lemma status_keep b C L n s g : top s n -> In b blocks -> pos b = n -> status_but b C s L -> own_absent b (facts s) ->
  stops_at b (facts s) g ->
  status (b :: C) (keep (with_place s (advance (place s))) (Pending b 0 (Some g) (scope s) (forces s) (open s) [] (place s))) L.
Proof.
  intros (Ts & Tf & To & Tm & Tp) B Pn [Ow [Kp [Nd Sd]]] A St. rewrite Ts, Tf, To, Tp.
  unfold status. cbn [facts waiting keep with_place]. split; [apply owners_more; auto | split; [| split]].
  - intros x [e|H].
    + subst x. split; [| split; [left; auto | split; [auto |]]].
      * unfold placed; simpl. rewrite Pn. repeat split; auto. discriminate.
      * left. intros g' e. inversion e; subst. exists (facts s). split; [apply suffix_refl | split; [auto | split; auto]].
    + apply kept_ok_more. apply Kp. auto.
  - simpl. constructor; [| auto]. intros H. apply in_map_iff in H. destruct H as [x [e Hx]].
    apply (proj2 (Kp x Hx)). auto.
  - intros b' [e|H].
    + subst. right. eexists. split; [left; reflexivity | reflexivity].
    + destruct (Nat.eq_dec b' b) as [e|N].
      * subst. right. eexists. split; [left; reflexivity | reflexivity].
      * destruct (Sd b' H N) as [D|[c [Hc Qc]]]; [left; auto | right; exists c; split; [right |]; auto].
Qed.

(* Waking a kept check of a block: the block runs where the conductor
   kept it, nothing of it kept. *)
Lemma wake_rescope c C s L : placed c -> still_kept s c = true -> mark s = [] -> status C s (c :: L) ->
  status_but (of_question c) C (rescope s c) L /\ own_absent (of_question c) (facts s) /\
  top (rescope s c) (pos (of_question c)).
Proof.
  intros Pc Hk M [Ow [Kp [Nd Sd]]].
  pose proof Pc as (Bc & Tc & Sc & Fc & Oc & Uc & Plc & Onc).
  destruct (still_kept_some s c Hk) as [x [Hx Ex]].
  destruct (Kp x Hx) as (Px & Ix & Ax & _).
  pose proof (placed_same x c Px Pc Ex) as Qx.
  destruct (remove_placed (waiting s) c (fun z H => proj1 (Kp z H)) Nd Pc) as [Ri Rn].
  split; [| split; [rewrite <- Qx; auto | unfold top, rescope; simpl; auto]].
  unfold status_but, rescope. cbn [facts waiting]. split; [auto | split; [| split; [auto |]]].
  - intros y H. apply Ri in H. destruct H as [Hy Ny]. split; [| auto].
    destruct (Kp y Hy) as (Py & Iy & Ay & [K|[e|K]]).
    + split; [auto | split; [auto | split; [auto | left; auto]]].
    + subst. contradiction.
    + split; [auto | split; [auto | split; [auto | right; auto]]].
  - intros b' H N. destruct (Sd b' H) as [D|[z [Hz Qz]]]; [left; auto |].
    right. exists z. split; [apply Ri; split; [auto | congruence] | auto].
Qed.

(* A block's try where the conductor stands is its try from the start
   (`block_try_moved`). *)
Lemma try_start b n F W o s1 : In b blocks ->
  tried (rule_state (key_of b []) F [0; n] W) (work b) o s1 ->
  exists o' s1', tried (start b F) (work b) o' s1' /\ outcome_alike o o' /\ facts s1' = facts s1 /\ waiting s1 = W.
Proof.
  intros B H.
  destruct (block_try_moved once always cells_of rule declare n 0 (key_of b []) F W [] (work b) o s1 (block_stage b B) H)
    as [o' [s1' [T [A [Ef [Ew _]]]]]].
  exists o', s1'. auto.
Qed.

(* After a block's try gives: the block is done, its facts are told, and
   what waited on them is to be woken. *)
Lemma after_block b C L n F W s1 v :
  In b blocks -> incl C blocks ->
  invariant (rule_state (key_of b []) F [0; n] W) -> status_but b C (rule_state (key_of b []) F [0; n] W) L ->
  own_absent b F -> tried (rule_state (key_of b []) F [0; n] W) (work b) (Gives (Ok v)) s1 ->
  invariant s1 /\ status (b :: C) s1 (committed declare (rule_state (key_of b []) F [0; n] W) s1 ++ L) /\
  mark s1 = [] /\ forces s1 = [] /\
  (forall c, In c (committed declare (rule_state (key_of b []) F [0; n] W) s1) -> placed c /\ In (of_question c) (b :: C)).
Proof.
  intros B HC [U Hh] [Ow [Kp [Nd Sd]]] A H.
  destruct (@extent_tried _ _ _ _ _ _ _ _ _ H) as [_ [Efo [_ Emk]]].
  destruct (try_start b n F W _ _ B H) as [o' [s1' [T [Al [Ef Ew]]]]].
  rewrite (alike_exact _ _ Al) in T by discriminate.
  assert (Cb : completes b F (Ok v) s1') by (left; exact T).
  destruct (completes_extends b F (Ok v) s1' Cb U) as [Nb Sub]. rewrite Ef in Nb, Sub.
  assert (Split : forall f x, find (facts s1) f = Some x ->
            find F f = Some x \/ (find F f = None /\ own b f /\ find (facts s1') f = Some x)).
  { intros f x e. destruct (find F f) as [w|] eqn:Fe.
    - left. rewrite (find_suffix _ _ _ _ Nb Sub Fe) in e. auto.
    - right. split; [auto |]. rewrite <- Ef in e. split; [eapply completes_adds_own; eauto | auto]. }
  split; [split; [auto |] | split; [| split; [auto | split; [auto |]]]].
  - (* history *)
    intros f x e. destruct (Split f x e) as [eo|[n0 [O es]]].
    + destruct (Hh f x eo) as [b' [F' [r' [s' [B' [S' R']]]]]]. exists b', F', r', s'.
      split; [auto | split; [eapply suffix_trans; eauto | auto]].
    + exists b, F, (Ok v), s1'. split; [auto | split; [auto | split; [auto | split; [auto |]]]]. exists v. auto.
  - unfold status. rewrite Ew. split; [| split; [| split; [auto |]]].
    + intros f x e. destruct (Split f x e) as [eo|[_ [O _]]].
      * destruct (Ow f x eo) as [b' [H' O']]. exists b'. split; [right |]; auto.
      * exists b. split; [left |]; auto.
    + intros c Hc. destruct (Kp c Hc) as [(Pc & Ic & Ac & K) Nc].
      pose proof Pc as (Bc & _ & _ & _ & _ & _ & _ & Onc).
      assert (Ac1 : own_absent (of_question c) (facts s1)).
      { intros x O. destruct (find (facts s1) x) as [w|] eqn:e; auto. exfalso.
        destruct (Split x w e) as [eo|[_ [O' _]]].
        - simpl in Ac. rewrite (Ac x O) in eo. discriminate.
        - apply Nc. apply (own_unique (of_question c) b x Bc B O O'). }
      split; [auto | split; [right; auto | split; [auto |]]].
      destruct K as [K|K]; [| right; apply in_or_app; right; auto].
      destruct (on c) as [g|] eqn:Oc; [| contradiction].
      destruct (Nat.eq_dec (code (find (facts s1) g)) (code (find F g))) as [Eg|Ng]; [apply code_inj in Eg | assert (Ng' : find (facts s1) g <> find F g) by (intros e; apply Ng; rewrite e; auto)].
      * left. intros g' e. inversion e; subst g'. apply (stuck_grows _ F); auto.
      * right. apply in_or_app. left. apply (committed_spec _ _ c g); auto. apply rule_state_unstaged. auto.
    + intros b' [e|H'].
      * subst b'. left. exists F, (Ok v), s1'. split; [auto | split; [auto | split; [auto |]]].
        intros f w [x [ex [es nf]]]. inversion ex; subst. rewrite <- Ef. auto.
      * destruct (Nat.eq_dec b' b) as [e|N].
        -- subst b'. left. exists F, (Ok v), s1'. split; [auto | split; [auto | split; [auto |]]].
           intros f w [x [ex [es nf]]]. inversion ex; subst. rewrite <- Ef. auto.
        -- destruct (Sd b' H' N) as [D|[c [Hc Qc]]];
             [left; exact (done_grows b' (rule_state (key_of b []) F [0; n] W) s1 Nb Sub D) | right; eauto].
  - intros c Hc. apply (committed_in declare) in Hc. destruct (Kp c Hc) as [(Pc & Ic & _) _]. split; [auto | right; auto].
Qed.

Definition run_case (s : state) (p : prog) (o : outcome) (s1 : state) :=
  (forall rest C n, p = conduct rest -> (forall i b, nth_error rest i = Some b -> pos b = n + i) ->
     (forall b, In b rest -> In b blocks /\ ~ In b C) -> NoDup rest -> incl C blocks ->
     top s n -> invariant s -> status C s [] ->
     o = Gives (Ok 0) /\ invariant s1 /\ status (rest ++ C) s1 []) /\
  (forall b C L n F W, p = rule b -> s = rule_state (key_of b []) F [0; n] W -> In b blocks -> incl C blocks -> pos b = n ->
     invariant s -> status_but b C s L -> own_absent b F ->
     (exists r, o = Gives (Ok (verdict_code r)) /\ invariant s1 /\ status (b :: C) s1 L /\ forces s1 = []) \/
     (exists g, o = Stops (Waits g) /\ stops_at b F g)).
Definition asked_case (s : state) (q : question) (o : outcome) (s1 : state) := forall b C L n, q = Ruled b [] -> In b blocks -> incl C blocks -> pos b = n -> top s n ->
  invariant s -> status_but b C s L -> own_absent b (facts s) ->
  (exists v, o = Gives (Ok v) /\ invariant s1 /\ status (b :: C) s1 L /\ top s1 (S n)) \/
  (exists g, o = Stops (Waits g) /\ stops_at b (facts s) g).
Definition rounds_case (s : state) (q : nat) (a : option nat) (o : outcome) (s1 : state) := forall b C L n, q = b -> a = None -> In b blocks -> incl C blocks -> pos b = n -> top s n ->
  invariant s -> status_but b C s L -> own_absent b (facts s) ->
  (exists r, o = Gives (Ok (verdict_code r)) /\ invariant s1 /\ status (b :: C) s1 L /\ forces s1 = []) \/
  (exists g, o = Stops (Waits g) /\ stops_at b (facts s) g).
Definition checked_case (s : state) (q : nat) (us : list nat) (a : nat) (o : outcome) (s1 : state) := forall b C L n, q = b -> us = [] -> a = 0 -> In b blocks -> incl C blocks ->
  pos b = n -> top s n -> invariant s -> status_but b C s L -> own_absent b (facts s) ->
  o = Gives (Ok 0) /\ invariant s1 /\ status (b :: C) s1 L /\ top s1 (S n).
Definition wake_case (s : state) (cs : list pending) (o : outcome) (s1 : state) := forall C L, (forall c, In c cs -> placed c /\ In (of_question c) C) -> incl C blocks ->
  mark s = [] -> invariant s -> status C s (cs ++ L) ->
  o = Gives (Ok 0) /\ invariant s1 /\ status C s1 L /\ forces s1 = forces s /\ mark s1 = mark s.

Ltac no_conduct E := match type of E with _ = conduct ?rest => destruct rest; simpl in E; discriminate E end.
Ltac no_rule E B := rewrite (rule_is_try _ B) in E; unfold try_work in E; discriminate E.
Ltac vacuous := split; [let E := fresh "E" in intros ? ? ? E; no_conduct E
                       | let E := fresh "E" in let B := fresh "B" in intros ? ? ? ? ? ? E ? B; no_rule E B].

Theorem conductor_all :
  (forall s p o s1, run s p o s1 -> run_case s p o s1) /\
  (forall s p o s1, tried s p o s1 -> True) /\
  (forall s o s1, labels s o s1 -> True) /\
  (forall s q o s1, asked s q o s1 -> asked_case s q o s1) /\
  (forall s q a o s1, rounds s q a o s1 -> rounds_case s q a o s1) /\
  (forall s q us a o s1, checked s q us a o s1 -> checked_case s q us a o s1) /\
  (forall s cs o s1, wake s cs o s1 -> wake_case s cs o s1).
Proof.
  apply (design_g once always cells_of rule declare
    (fun s p o s1 _ => run_case s p o s1) (fun _ _ _ _ _ => True) (fun _ _ _ _ => True)
    (fun s q o s1 _ => asked_case s q o s1) (fun s q a o s1 _ => rounds_case s q a o s1)
    (fun s q us a o s1 _ => checked_case s q us a o s1) (fun s cs o s1 _ => wake_case s cs o s1));
    unfold run_case, asked_case, rounds_case, checked_case, wake_case.
  (* run: Ret *)
  - intros s r. split; [| let E := fresh "E" in let B := fresh "B" in intros ? ? ? ? ? ? E ? B; no_rule E B].
    intros rest C n E Pos Rb Nd HC T I S. destruct rest as [|b rest]; simpl in E; [| discriminate E].
    inversion E; subst. auto.
  (* Ask, Tell *)
  - intros. vacuous.
  - intros. vacuous.
  - intros. vacuous.
  - intros. vacuous.
  - intros. vacuous.
  - intros. vacuous.
  (* Check *)
  - intros s q us a k s1 o s2 Hst Hc IHc Hr IHr.
    split; [| let E := fresh "E" in let B := fresh "B" in intros ? ? ? ? ? ? E ? B; no_rule E B].
    intros rest C n E Pos Rb Nd HC T I S. destruct rest as [|b rest]; simpl in E; [discriminate E |].
    injection E as -> -> -> ->.
    destruct (Rb b (or_introl eq_refl)) as [B NC].
    assert (P0 : pos b = n) by (rewrite (Pos 0 b eq_refl); apply Nat.add_0_r).
    destruct (IHc b C [] n eq_refl eq_refl eq_refl B HC P0 T I (status_but_fresh b C s [] S NC)
                (absent_of_owners b C s (proj1 S) HC B NC)) as [_ [I1 [S1 T1]]].
    inversion Nd as [|y m X Nd'].
    destruct (proj1 IHr rest (b :: C) (Nat.succ n) eq_refl) as [Eo [I2 S2]].
    + intros i b' e. rewrite (Pos (Nat.succ i) b' e). simpl. auto.
    + intros b' H'. destruct (Rb b' (or_intror H')) as [B' NC']. split; [auto |].
      intros [e|H'']; [subst; contradiction | contradiction].
    + auto.
    + intros x [e|H']; [subst; auto | auto].
    + auto.
    + auto.
    + auto.
    + split; [auto | split; [auto |]]. apply (status_equiv _ _ _ _ (fun x => in_swap rest b C x) S2).
  (* Check, stops *)
  - intros s q us a k t s1 Hst Hc IHc.
    split; [| let E := fresh "E" in let B := fresh "B" in intros ? ? ? ? ? ? E ? B; no_rule E B].
    intros rest C n E Pos Rb Nd HC T I S. destruct rest as [|b rest]; simpl in E; [discriminate E |].
    injection E as -> -> -> ->.
    destruct (Rb b (or_introl eq_refl)) as [B NC].
    assert (P0 : pos b = n) by (rewrite (Pos 0 b eq_refl); apply Nat.add_0_r).
    destruct (IHc b C [] n eq_refl eq_refl eq_refl B HC P0 T I (status_but_fresh b C s [] S NC)
                (absent_of_owners b C s (proj1 S) HC B NC)) as [e _]. discriminate.
  (* Check, of a later stage *)
  - intros s q us a k o s1 Hlt Hr IHr.
    split; [| let E := fresh "E" in let B := fresh "B" in intros ? ? ? ? ? ? E ? B; no_rule E B].
    intros rest C n E Pos Rb Nd HC T I S. destruct rest as [|b rest]; simpl in E; [discriminate E |].
    injection E as -> -> -> ->. destruct (Rb b (or_introl eq_refl)) as [B _].
    rewrite (declare_block b B) in Hlt. simpl in Hlt. inversion Hlt.
  (* Put *)
  - intros. vacuous.
  - intros. vacuous.
  - intros. vacuous.
  (* Attempt: a block's try gives *)
  - intros s body k v s1 s2 o s3 Ht _ Hw IHw Hr _.
    split; [let E := fresh "E" in intros ? ? ? E; no_conduct E |].
    intros b C L n F W E Es B HC Pn I S A. subst n. rewrite (rule_is_try b B) in E. unfold try_work in E.
    injection E as -> ->. subst s.
    destruct (after_block b C L (pos b) F W s1 v B HC I S A Ht) as [I1 [S1 [M1 [F1 Cp]]]].
    destruct (IHw (b :: C) L Cp (incl_cons B HC) M1 I1 S1) as [_ [I2 [S2 [F2 _]]]].
    simpl in Hr. inversion Hr; subst. left. exists (Ok v). split; [auto | split; [auto | split; [auto | congruence]]].
  - intros s body k v s1 t s2 Ht _ Hw IHw.
    split; [let E := fresh "E" in intros ? ? ? E; no_conduct E |].
    intros b C L n F W E Es B HC Pn I S A. subst n. rewrite (rule_is_try b B) in E. unfold try_work in E.
    injection E as -> ->. subst s.
    destruct (after_block b C L (pos b) F W s1 v B HC I S A Ht) as [I1 [S1 [M1 [F1 Cp]]]].
    destruct (IHw (b :: C) L Cp (incl_cons B HC) M1 I1 S1) as [e _]. discriminate.
  (* Attempt: a block's try refused *)
  - intros s body k d s1 o s2 Ht _ Hr _.
    split; [let E := fresh "E" in intros ? ? ? E; no_conduct E |].
    intros b C L n F W E Es B HC Pn I S A. subst n. rewrite (rule_is_try b B) in E. unfold try_work in E.
    injection E as -> ->. subst s. simpl in Hr. inversion Hr; subst.
    destruct (try_start b (pos b) F W _ _ B Ht) as [o' [s1' [T [Al _]]]]. rewrite (alike_exact _ _ Al) in T by discriminate.
    rewrite (@undo_tried _ _ _ _ _ _ _ _ _ Ht).
    left. exists (Refused d). split; [auto | split; [exact I | split; [| reflexivity]]].
    apply (status_add_done b C _ L S). exists F, (Refused d), s1'.
    split; [apply suffix_refl | split; [auto | split; [left; auto |]]]. intros f w [x [ex _]]. discriminate.
  (* Attempt: a block's try met a conflict *)
  - intros s body k x y p s1 o s2 Ht _ Hr _.
    split; [let E := fresh "E" in intros ? ? ? E; no_conduct E |].
    intros b C L n F W E Es B HC Pn I S A. subst n. rewrite (rule_is_try b B) in E. unfold try_work in E.
    injection E as -> ->. subst s. simpl in Hr. inversion Hr; subst.
    destruct (try_start b (pos b) F W _ _ B Ht) as [o' [s1' [T [Al _]]]].
    destruct (alike_conflict _ _ _ _ Al) as [p' ->].
    rewrite (@undo_tried _ _ _ _ _ _ _ _ _ Ht).
    left. exists (Refused conflicted). split; [auto | split; [exact I | split; [| reflexivity]]].
    apply (status_add_done b C _ L S). exists F, (Refused conflicted), s1'.
    split; [apply suffix_refl | split; [auto | split; [right; split; [auto | eauto] |]]]. intros f w [z [ez _]]. discriminate.
  (* Attempt: a block's try waits *)
  - intros s body k t s1 Ht _ Nc.
    split; [let E := fresh "E" in intros ? ? ? E; no_conduct E |].
    intros b C L n F W E Es B HC Pn I S A. subst n. rewrite (rule_is_try b B) in E. unfold try_work in E.
    injection E as -> ->. subst s.
    destruct (try_start b (pos b) F W _ _ B Ht) as [o' [s1' [T [Al _]]]].
    rewrite (alike_exact _ _ Al) in T by (intros x y p e; inversion e; subst; eapply Nc; eauto).
    right. destruct t as [g| |x y p].
    + exists g. split; [auto | exists s1'; auto].
    + exfalso. apply (proj1 (proj2 (never_bounded cells_of rule declare)) _ _ _ _ T). auto.
    + exfalso. eapply Nc; eauto.
  (* tried, labels *)
  - intros. exact I.
  - intros. exact I.
  - intros. exact I.
  - intros. exact I.
  - intros. exact I.
  - intros. exact I.
  - intros. exact I.
  (* asked: a reading *)
  - intros s q o s1 e b C L n Eq. subst q. simpl in e. discriminate.
  (* asked: a block's question answered *)
  - intros s q us v r s1 Vw Fn Hr IHr Ki b C L n Eq B HC Pn T I S A. injection Eq as -> ->.
    pose proof T as (Ts & Tf & To & Tm & Tp). rewrite Ts in Vw. simpl in Vw. injection Vw as <-.
    destruct (IHr b C L n eq_refl ltac:(rewrite (declare_block b B); reflexivity) B HC Pn
                ltac:(unfold top, viewed; simpl; auto) I S A) as [[r' [Er [I1 [S1 F1]]]]|[g [Eg _]]]; [| discriminate].
    injection Er as ->. simpl. rewrite (declare_block b B). simpl.
    left. exists (verdict_code r'). split; [auto | split; [exact I1 | split; [exact S1 |]]].
    unfold top, closed; simpl. rewrite Tp. auto.
  - intros s q us v d s1 c Vw Fn Hr IHr Kc b C L n Eq B HC Pn T I S A. injection Eq as -> ->.
    pose proof T as (Ts & Tf & To & Tm & Tp). rewrite Ts in Vw. simpl in Vw. injection Vw as <-.
    destruct (IHr b C L n eq_refl ltac:(rewrite (declare_block b B); reflexivity) B HC Pn
                ltac:(unfold top, viewed; simpl; auto) I S A) as [[r' [Er _]]|[g [Eg _]]]; discriminate.
  - intros s q us v t s1 Vw Fn Hr IHr b C L n Eq B HC Pn T I S A. injection Eq as -> ->.
    pose proof T as (Ts & Tf & To & Tm & Tp). rewrite Ts in Vw. simpl in Vw. injection Vw as <-.
    destruct (IHr b C L n eq_refl ltac:(rewrite (declare_block b B); reflexivity) B HC Pn
                ltac:(unfold top, viewed; simpl; auto) I S A) as [[r' [Er _]]|[g [Eg St]]]; [discriminate |].
    right. exists g. split; [auto | exact St].
  - intros s q us v a Vw e b C L n Eq B HC Pn T. pose proof T as (_ & _ & To & _). rewrite To in e. discriminate.
  - intros s q us v Vw e b C L n Eq B HC Pn T. pose proof T as (_ & _ & To & _). rewrite To in e. discriminate.
  - intros s q us Vw b C L n Eq B. injection Eq as -> ->. simpl in Vw. discriminate.
  (* rounds *)
  - intros s q a r s1 Hr IHr M b C L n Eq Ea B HC Pn T I S A. subst q a.
    destruct s as [Fs Ps Ss Xs Os Ws Ms]. unfold top in T. simpl in T. destruct T as (-> & -> & -> & -> & ->).
    destruct (proj2 IHr b C L n Fs Ws eq_refl eq_refl B HC Pn I S A) as [[r' [Er R]]|[g [Eg _]]]; [| discriminate].
    left. exists r'. split; auto.
  - intros s q x v s1 y o s2 Hr IHr J N Ki Hr2 IHr2 b C L n Eq Ea. discriminate.
  - intros s q x v s1 y c Hr IHr J N Ki b C L n Eq Ea. discriminate.
  - intros s q a t s1 Hr IHr b C L n Eq Ea B HC Pn T I S A. subst q a.
    destruct s as [Fs Ps Ss Xs Os Ws Ms]. unfold top in T. simpl in T. destruct T as (-> & -> & -> & -> & ->).
    destruct (proj2 IHr b C L n Fs Ws eq_refl eq_refl B HC Pn I S A) as [[r' [Er _]]|[g [Eg St]]]; [discriminate |].
    right. exists g. auto.
  (* checked *)
  - intros s q us a r s1 Ha IHa Ag b C L n Eq Eus Ea B HC Pn T I S A. subst q us a.
    destruct (IHa b C L n eq_refl B HC Pn T I S A) as [[v [Ev R]]|[g [Eg _]]]; [| discriminate]. auto.
  - intros s q us a r s1 Ha IHa Ag b C L n Eq Eus Ea B HC Pn T I S A. subst q us a.
    destruct (IHa b C L n eq_refl B HC Pn T I S A) as [[v [Ev R]]|[g [Eg _]]]; [| discriminate].
    injection Ev as ->. unfold agrees in Ag. rewrite (declare_block b B) in Ag. simpl in Ag.
    rewrite Nat.max_0_r, Nat.eqb_refl in Ag. discriminate.
  - intros s q us a f s1 Ha IHa b C L n Eq Eus Ea B HC Pn T I S A. subst q us a.
    destruct (IHa b C L n eq_refl B HC Pn T I S A) as [[v [Ev _]]|[g [Eg St]]]; [discriminate |].
    injection Eg as ->. split; [auto | split; [exact I | split; [apply (status_keep b C L n s g T B Pn S A St) |]]].
    pose proof T as (Ts & Tf & To & Tm & Tp). unfold top, keep, with_place; simpl. rewrite Tp. auto.
  - intros s q us a t s1 Ha IHa Nw b C L n Eq Eus Ea B HC Pn T I S A. subst q us a.
    destruct (IHa b C L n eq_refl B HC Pn T I S A) as [[v [Ev _]]|[g [Eg _]]]; [discriminate |].
    injection Eg as ->. exfalso. exact (Nw g eq_refl).
  (* wake *)
  - intros s C L Cs HC M I S. auto.
  - intros s c cs o s1 Hk Hw IHw C L Cs HC M I S.
    exact (IHw C L (fun x H => Cs x (or_intror H)) HC M I (status_skip c C s (cs ++ L) Hk S)).
  - intros s c cs o s1 Hk Hs Hw IHw C L Cs HC M I S.
    destruct (Cs c (or_introl eq_refl)) as [(Bc & _) _]. unfold item_stage in Hs. rewrite (declare_block _ Bc) in Hs. inversion Hs.
  - intros s c cs s1 o s2 Hk Hs Hc IHc Hw IHw C L Cs HC M I S.
    destruct (Cs c (or_introl eq_refl)) as [Pc Cc]. pose proof Pc as (Bc & Tc & _ & _ & _ & Uc & _).
    destruct (wake_rescope c C s (cs ++ L) Pc Hk M S) as [Sr [Ar Tr]].
    rewrite Uc, Tc in IHc.
    destruct (IHc (of_question c) C (cs ++ L) (pos (of_question c)) eq_refl eq_refl eq_refl Bc HC eq_refl Tr I Sr Ar)
      as [_ [I1 [S1 _]]].
    destruct (IHw C L (fun x H => Cs x (or_intror H)) HC M I1 (status_drop _ _ _ _ Cc S1)) as [Eo [I2 [S2 [F2 M2]]]].
    auto.
  - intros s c cs t s1 Hk Hs Hc IHc C L Cs HC M I S.
    destruct (Cs c (or_introl eq_refl)) as [Pc Cc]. pose proof Pc as (Bc & Tc & _ & _ & _ & Uc & _).
    destruct (wake_rescope c C s (cs ++ L) Pc Hk M S) as [Sr [Ar Tr]].
    rewrite Uc, Tc in IHc.
    destruct (IHc (of_question c) C (cs ++ L) (pos (of_question c)) eq_refl eq_refl eq_refl Bc HC eq_refl Tr I Sr Ar)
      as [e _]. discriminate.
Qed.

End Conductor.

(* Every run of the conductor gives, and ends as `ended` says. *)
Theorem conduct_ends order o E :
  NoDup order -> (forall b, In b blocks <-> In b order) -> run at_start (conduct order) o E ->
  o = Gives (Ok 0) /\ ended E.
Proof.
  intros Nd Cov H.
  assert (Inj : forall b b', In b blocks -> In b' blocks -> index order b = index order b' -> b = b')
    by (intros b b' B B' e; apply (index_inj order); [apply Cov | apply Cov |]; auto).
  assert (Pos : forall i b, nth_error order i = Some b -> index order b = 0 + i) by (intros i b e; apply index_nth; auto).
  assert (Rb : forall b, In b order -> In b blocks /\ ~ In b []) by (intros b Hb; split; [apply Cov; auto | intros []]).
  assert (HC : incl [] blocks) by (intros x []).
  assert (T : top at_start 0) by (unfold top; simpl; auto).
  assert (I : invariant at_start) by (split; [constructor | intros f v e; discriminate]).
  assert (S : status (index order) [] at_start []) by (split; [intros f v e; discriminate | split; [intros c [] | split; [constructor | intros b []]]]).
  destruct (proj1 (proj1 (conductor_all (index order) Inj) _ _ _ _ H) order [] 0 eq_refl Pos Rb Nd HC T I S)
    as [Eo [[U Hh] [_ [Kp [_ Sd]]]]].
  split; [auto |]. split; [auto | split; [auto |]].
  intros b B. rewrite app_nil_r in Sd. destruct (Sd b (proj1 (Cov b) B)) as [D|[c [Hc Qc]]]; [left; auto |].
  destruct (Kp c Hc) as ((_ & _ & _ & _ & _ & _ & _ & Onc) & _ & _ & [K|[]]).
  destruct (on c) as [g|] eqn:Oc; [| contradiction]. right. exists g. subst b. apply K. auto.
Qed.

(* Any two orders of the blocks end alike: the same facts, and every
   block reported alike. *)
Theorem ends_alike order1 order2 o1 o2 E1 E2 :
  NoDup order1 -> NoDup order2 -> (forall b, In b blocks <-> In b order1) -> (forall b, In b blocks <-> In b order2) ->
  run at_start (conduct order1) o1 E1 -> run at_start (conduct order2) o2 E2 ->
  (forall f, find (facts E1) f = find (facts E2) f) /\
  (forall b v, In b blocks -> (reported b E1 v <-> reported b E2 v)).
Proof.
  intros N1 N2 C1 C2 H1 H2.
  destruct (conduct_ends order1 o1 E1 N1 C1 H1) as [_ D1]. destruct (conduct_ends order2 o2 E2 N2 C2 H2) as [_ D2].
  pose proof (ended_alike E1 E2 D1 D2) as Same. split; [auto |].
  intros b v B. split; intros R.
  - exact (reported_alike E1 E2 b v D1 D2 Same B R).
  - exact (reported_alike E2 E1 b v D2 D1 (fun f => eq_sym (Same f)) B R).
Qed.

(* Where a refusal is reported: in its block's report, never as a stop of
   the conductor. *)
Corollary checks_never_stop order o E :
  NoDup order -> (forall b, In b blocks <-> In b order) -> run at_start (conduct order) o E -> o = Gives (Ok 0).
Proof. intros N C H. exact (proj1 (conduct_ends order o E N C H)). Qed.

End Blocks.

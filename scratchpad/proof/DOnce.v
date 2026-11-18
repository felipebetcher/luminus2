(* Answered once, over the design: a question asked again need not run
   again, and `run` keeps no memory.

   A record holds what its run read and what it told. A second ask finds
   the facts it read as they were, and each fact it told either untold or
   already told that same value. There the kept answer is what running
   again gives, and running again leaves the store as it is: each tell is
   absorbed, since a join takes an equal value to itself
   (`answered_once`). The second ask may stand at another place of its
   asker, under the same questions open: a name is the same at every
   ask, and a conflict is the same but for the place it names.

   A tell stands on the innermost frame. A block's own fact is told in
   the frame its question's rule opens, so a tell of it from a frame
   inside the run is refused at both asks alike. A hole the run fills
   was made before the ask, outside the places it runs at (`outside`),
   so a frame inside the run refuses it at both asks alike; outside
   every frame of the run both asks stand under one mark.

   It holds for a rule that tells owned facts values with no hole, at
   any step of its asker. A name tells nothing: its tell is refused.
   A rule that would tell an owned fact a value mentioning a hole is
   refused at its first tell: a hole is fresh at every ask, so the value
   would differ between two asks, and no record of such a value is ever
   kept. *)
From Stdlib Require Import List Arith Lia.
From Stdlib Require Cantor.
From Proof Require Import Design DCore DSimulate DCutoff.
Import ListNotations.

Lemma fact_code_injective f g : fact_code f = fact_code g -> f = g.
Proof.
  destruct f as [b n|n], g as [b' n'|n']; unfold fact_code; intros E.
  - set (x := Cantor.to_nat (b, n)) in E. set (y := Cantor.to_nat (b', n')) in E.
    assert (C : x = y) by lia. unfold x, y in C.
    apply (f_equal Cantor.of_nat) in C. rewrite !Cantor.cancel_of_to in C. inversion C. reflexivity.
  - set (x := Cantor.to_nat (b, n)) in E. lia.
  - set (y := Cantor.to_nat (b', n')) in E. lia.
  - f_equal. lia.
Qed.

Lemma outcome_alike_refl o : outcome_alike o o.
Proof. destruct o as [r|[f| |a b p]]; simpl; auto. Qed.

Lemma outcome_alike_exact o o' :
  outcome_alike o o' -> (forall a b p, o <> Stops (Conflict a b p)) -> o' = o.
Proof.
  destruct o as [r|[f| |a b p]]; simpl; intros H N; try (symmetry; exact H).
  exfalso. eapply N. reflexivity.
Qed.

Lemma outcome_alike_conflict a b p o' :
  outcome_alike (Stops (Conflict a b p)) o' -> exists p', o' = Stops (Conflict a b p').
Proof. destruct o' as [r|[f| |a' b' p']]; simpl; intros H; try discriminate. destruct H. subst. eauto. Qed.

(* Where a frame begins, the places of the run after it. *)
Lemma same_path_eq a b : same_path a b = true -> a = b.
Proof.
  revert b. induction a as [|x a IH]; destruct b as [|y b]; simpl; try discriminate; auto.
  intros H. apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H1. subst. f_equal. auto.
Qed.

Lemma same_path_refl a : same_path a a = true.
Proof. induction a; simpl; rewrite ?Nat.eqb_refl; auto. Qed.

Lemma here_advance p : here (advance p) = S (here p).
Proof. destruct p; reflexivity. Qed.

Lemma length_advance p p' : length p = length p' -> length (advance p) = length (advance p').
Proof. destruct p, p'; simpl; intros; congruence. Qed.

Lemma block_place_advance p :
  block_place (advance p) = match block_place p with [] => [] | h :: t => S h :: t end.
Proof. destruct p as [|h [|x t]]; reflexivity. Qed.

Lemma block_place_inner h t : block_place (0 :: h :: t) = 0 :: block_place (h :: t).
Proof. reflexivity. Qed.

Lemma at_or_after_step q h t : at_or_after q (S h :: t) = true -> at_or_after q (h :: t) = true.
Proof.
  unfold at_or_after. simpl length. destruct (Nat.leb (S (length t)) (length q)); simpl; auto.
  destruct (skipn (length q - S (length t)) q) as [|h' t']; auto.
  intros H. apply andb_prop in H as [H1 H2]. rewrite H2.
  change (Nat.leb (S h) h' = true) in H1. apply Nat.leb_le in H1.
  replace (Nat.leb h h') with true by (symmetry; apply Nat.leb_le; lia). reflexivity.
Qed.

Lemma at_or_after_inner q h t : at_or_after q (0 :: h :: t) = true -> at_or_after q (h :: t) = true.
Proof.
  unfold at_or_after. simpl length. intros H. apply andb_prop in H as [L M]. apply Nat.leb_le in L.
  set (n := length q - S (S (length t))) in M.
  replace (length q - S (length t)) with (S n) by (unfold n; lia).
  assert (E : skipn (S n) q = skipn 1 (skipn n q)) by (rewrite skipn_skipn; reflexivity).
  rewrite E. destruct (skipn n q) as [|h0 t0]; [discriminate |].
  apply andb_prop in M as [_ M]. apply same_path_eq in M. subst t0. cbn [skipn].
  rewrite Nat.leb_refl, same_path_refl.
  replace (Nat.leb (S (length t)) (length q)) with true by (symmetry; apply Nat.leb_le; lia). reflexivity.
Qed.

Section Once.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
(* A join takes an equal value to itself. *)
Hypothesis idem : forall f v, improve f v v = Some v.

(* What the run tells, one value to a fact. *)
Variable tells : fact -> nat -> Prop.
Hypothesis tells_once : forall f v w, tells f v -> tells f w -> v = w.
(* The store the second ask starts from, and keeps. *)
Variable start : list (nat * nat).

(* No hole the run tells was made at or after a frame begun at `p`. *)
Definition outside (p : list nat) : Prop :=
  forall n v, tells (Made n) v -> at_or_after (path_of_code (snd (Cantor.of_nat n))) (block_place p) = false.

Lemma outside_advance p : outside p -> outside (advance p).
Proof.
  intros O n v T. destruct (at_or_after _ (block_place (advance p))) eqn:E; auto.
  rewrite block_place_advance in E. pose proof (O n v T) as F.
  destruct (block_place p) as [|h t]; [rewrite <- F; exact E |].
  apply at_or_after_step in E. congruence.
Qed.

Lemma outside_inner p : outside p -> outside (0 :: p).
Proof.
  intros O n v T. destruct p as [|h t]; [exact (O n v T) |].
  rewrite block_place_inner. destruct (block_place (h :: t)) as [|h' t'] eqn:B.
  - pose proof (O n v T) as F. rewrite B in F. discriminate.
  - destruct (at_or_after _ (0 :: h' :: t')) eqn:E; auto.
    apply at_or_after_inner in E. pose proof (O n v T) as F. rewrite B in F. congruence.
Qed.

Lemma find_tell_other s k v s1 k' :
  tell_fact improve s k v = Some s1 -> k' <> k -> find (facts s1) k' = find (facts s) k'.
Proof.
  intros e N. unfold tell_fact in e.
  destruct (find (facts s) k) as [w|]; [destruct (improve k w v) as [u|]; [destruct (Nat.eqb u w)|]|];
    inversion e; subst; simpl; auto; apply Nat.eqb_neq in N; rewrite N; auto.
Qed.

Lemma tell_absorbed s k v : find (facts s) k = Some v -> tell_fact improve s k v = Some s.
Proof. intros E. unfold tell_fact. rewrite E, idem, Nat.eqb_refl. reflexivity. Qed.

Lemma tell_lands s k v s1 : tell_fact improve s k v = Some s1 ->
  (find (facts s) k = None \/ find (facts s) k = Some v) -> find (facts s1) k = Some v.
Proof.
  intros e [E|E]; unfold tell_fact in e; rewrite E in e.
  - inversion e. simpl. rewrite Nat.eqb_refl. auto.
  - rewrite idem, Nat.eqb_refl in e. inversion e. subst. auto.
Qed.

Section Again.
(* What the run reads, apart from what it tells. *)
Variable reads : nat -> Prop.
Hypothesis reads_apart : forall f v, tells f v -> ~ reads (fact_code f).

(* `a` is a state of the first ask, `b` of the second. *)
Record again_on (a b : state) : Prop := Again {
  reads_same : forall k, reads k -> find (facts a) k = find (facts b) k;
  told_held : forall f v, tells f v -> find (facts b) (fact_code f) = Some v /\
    (find (facts a) (fact_code f) = None \/ find (facts a) (fact_code f) = Some v);
  stays : facts b = start;
  here_same : here (place a) = here (place b);
  place_length : length (place a) = length (place b);
  place_outside_a : outside (place a);
  place_outside_b : outside (place b);
  mark_length : length (mark a) = length (mark b);
  mark_here : here (mark a) = here (mark b);
  mark_same : mark a = mark b \/ (outside (mark a) /\ outside (mark b));
  scope_same : scope a = scope b;
  forces_same : forces a = forces b;
  open_same : open a = open b;
  waiting_a : waiting a = [];
  waiting_b : waiting b = [] }.

Definition no_pending (c c' : pending) := False.

(* The readings the run may make. *)
Definition reads_only (q : question) : Prop :=
  match q with AtLeast f _ | Final f => reads (fact_code f) | NewCell Hole => False | _ => True end.

Lemma made_inside_again a b f v : again_on a b -> tells f v -> made_inside a f = made_inside b f.
Proof.
  intros A T. destruct f as [bl n|n]; unfold made_inside, maker; rewrite (open_same _ _ A).
  - assert (H : forall m, here (block_place m) = match m with [] | [_] => 0 | h :: _ => h end)
      by (intros [|h [|h' m]]; reflexivity).
    unfold block_place. rewrite !length_firstn, (mark_length _ _ A).
    fold (block_place (mark a)). fold (block_place (mark b)). rewrite !H.
    pose proof (mark_length _ _ A) as L. pose proof (mark_here _ _ A) as E.
    destruct (mark a) as [|x [|x' ma]], (mark b) as [|y [|y' mb]]; simpl in *; try discriminate; auto; subst; reflexivity.
  - destruct (mark_same _ _ A) as [M | [Oa Ob]]; [rewrite M; reflexivity |].
    pose proof (Oa n v T) as Fa. pose proof (Ob n v T) as Fb.
    destruct (Cantor.of_nat n) as [k p]. simpl in Fa, Fb. rewrite Fa, Fb, !Bool.andb_false_r. reflexivity.
Qed.

Lemma again_reading a b q o a1 :
  again_on a b -> reads_only q -> reading improve final a q = Some (o, a1) ->
  exists b1, reading improve final b q = Some (o, b1) /\ again_on a1 b1.
Proof.
  intros A P e. destruct A as [Fr Ft Fb Ph Pl Oa Ob Ml Mh Ms Sc Fx Fo Wa Wb].
  destruct q as [f v | f | qq us | | l | l | l | c | [|]]; simpl in e; try discriminate; inversion e; subst; clear e; simpl in P;
    try contradiction.
  1-7: exists b; simpl; unfold entry; rewrite ?(Fr _ P), ?Sc, ?Fx; split; auto; constructor; auto.
  exists (with_place b (advance (place b))). simpl. unfold maker. rewrite Fo, Ph. split; auto.
  constructor; simpl; auto using outside_advance, length_advance. rewrite !here_advance. congruence.
Qed.

Lemma again_told a b f v : again_on a b -> tells f v ->
  match told improve cells_of a f v, told improve cells_of b f v with
  | Some a1, Some b1 => again_on a1 b1 | None, None => True | _, _ => False end.
Proof.
  intros A T. unfold told. rewrite (made_inside_again a b f v A T).
  destruct (made_inside b f && holds_no_hole cells_of f v)%bool; [| exact I].
  destruct A as [Fr Ft Fb Ph Pl Oa Ob Ml Mh Ms Sc Fx Fo Wa Wb].
  destruct (Ft f v T) as [Eb Ea]. rewrite (tell_absorbed b _ _ Eb).
  destruct (tell_fact improve a (fact_code f) v) as [a1|] eqn:ea.
  - destruct (tell_frame improve a (fact_code f) v a1 ea) as [[S1 [X1 [O1 M1]]] [W1 P1]].
    constructor; rewrite ?P1, ?M1, ?S1, ?X1, ?O1, ?W1; auto.
    + intros k R. rewrite (find_tell_other a (fact_code f) v a1 k ea); [apply Fr; auto |].
      intros E. subst k. apply (reads_apart f v T R).
    + intros g w Tg. destruct (Ft g w Tg) as [Eg Ag]. split; [exact Eg |].
      destruct (Nat.eq_dec (fact_code g) (fact_code f)) as [E|N].
      * apply fact_code_injective in E. subst g. rewrite (tells_once f w v Tg T).
        right. apply (tell_lands a _ _ a1 ea Ea).
      * rewrite (find_tell_other a (fact_code f) v a1 (fact_code g) ea N). exact Ag.
  - exfalso. unfold tell_fact in ea. destruct Ea as [E|E]; rewrite E in ea; [discriminate |].
    rewrite idem, Nat.eqb_refl in ea. discriminate.
Qed.

Lemma again_enter a b p : again_on a b ->
  match enter p a, enter p b with Some a1, Some b1 => again_on a1 b1 | None, None => True | _, _ => False end.
Proof.
  intros A. pose proof A as [Fr Ft Fb Ph Pl Oa Ob Ml Mh Ms Sc Fx Fo Wa Wb].
  destruct p; simpl; rewrite ?Sc;
    [| | destruct (nth_error (scope b) level) as [[? ? []]|] |]; auto;
    constructor; simpl; auto; congruence.
Qed.

Lemma again_restore a b a1 b1 : again_on a b -> again_on a1 b1 -> again_on (restore a a1) (restore b b1).
Proof. intros [] []. constructor; simpl; auto. Qed.

Lemma again_back a b a1 b1 : again_on a b -> again_on a1 b1 -> again_on (back a a1) (back b b1).
Proof. intros [] []. constructor; simpl; auto. Qed.

Lemma again_undo a b a1 b1 : again_on a b -> again_on a1 b1 ->
  again_on (with_place a (place a1)) (with_place b (place b1)).
Proof. intros [] []. constructor; simpl; auto. Qed.

Lemma again_closed a b a1 b1 : again_on a b -> again_on a1 b1 -> again_on (closed a a1) (closed b b1).
Proof.
  intros [] []. constructor; simpl; auto using outside_advance, length_advance.
  rewrite !here_advance. congruence.
Qed.

Lemma again_viewed a b v : again_on a b -> again_on (viewed a v) (viewed b v).
Proof. intros []. constructor; simpl; auto. Qed.

Lemma again_opened a b k x : again_on a b -> again_on (opened k x a) (opened k x b).
Proof. intros []. constructor; simpl; auto using outside_inner; congruence. Qed.

Lemma again_framed a b : again_on a b -> again_on (framed a) (framed b).
Proof.
  intros []. constructor; simpl; auto using outside_advance, length_advance; rewrite ?here_advance; auto.
Qed.

Lemma again_rejoined a b a1 b1 : again_on a b -> again_on a1 b1 -> again_on (rejoined a a1) (rejoined b b1).
Proof. intros [] []. constructor; simpl; auto. Qed.

Lemma again_staged a b : again_on a b -> staged declare a = staged declare b.
Proof. intros A. unfold staged. rewrite (open_same _ _ A). reflexivity. Qed.

Lemma again_woken a b f : again_on a b -> Forall2 no_pending (woken a f) (woken b f).
Proof. intros A. unfold woken. rewrite (waiting_a _ _ A), (waiting_b _ _ A). constructor. Qed.

Lemma again_waiting a b : again_on a b -> Forall2 no_pending (waiting a) (waiting b).
Proof. intros A. rewrite (waiting_a _ _ A), (waiting_b _ _ A). constructor. Qed.

Lemma again_committed a b a1 b1 : again_on a b -> again_on a1 b1 ->
  Forall2 no_pending (committed declare a a1) (committed declare b b1).
Proof.
  intros A _. unfold committed. rewrite (waiting_a _ _ A), (waiting_b _ _ A).
  destruct (staged declare a), (staged declare b); constructor.
Qed.

Lemma again_blocked a b : again_on a b -> blocked declare a = blocked declare b.
Proof. intros A. unfold blocked. rewrite (waiting_a _ _ A), (waiting_b _ _ A). reflexivity. Qed.

Lemma again_waits_outside a b : again_on a b -> waits_outside a (waiting a) = waits_outside b (waiting b).
Proof. intros A. rewrite (waiting_a _ _ A), (waiting_b _ _ A). reflexivity. Qed.

Lemma again_next a b : again_on a b ->
  match next_item declare (waiting a), next_item declare (waiting b) with
  | Some c, Some c' => no_pending c c' | None, None => True | _, _ => False end.
Proof. intros A. rewrite (waiting_a _ _ A), (waiting_b _ _ A). exact I. Qed.

Lemma again_kept_inside a b a1 b1 k : again_on a b -> again_on a1 b1 ->
  kept_inside (0 :: place a) k (open a) (waiting a1) = kept_inside (0 :: place b) k (open b) (waiting b1).
Proof. intros _ A1. rewrite (waiting_a _ _ A1), (waiting_b _ _ A1). reflexivity. Qed.

End Again.

(* What the run reads: the record's reads, none of them a fact it tells. *)
Variable read : nat -> Prop.
Hypothesis read_apart : forall f v, tells f v -> ~ read (fact_code f).

(* The rule asks no question, keeps no check and makes no hole; it reads
   and tells only what the record holds. *)
Definition kept_steps (st : step) : Prop :=
  match st with
  | SAsk (AtLeast f _) | SAsk (Final f) => read (fact_code f)
  | STell f v => tells f v
  | SAsk (Ruled _ _) | SCheck _ _ | SAsk (NewCell Hole) => False
  | _ => True
  end.

Definition again := again_on read.

Theorem answered_once s p o s1 t :
  run improve final cells_of rule declare s p o s1 -> only kept_steps p -> again s t ->
  exists o' t1, run improve final cells_of rule declare t p o' t1 /\ outcome_alike o o' /\ facts t1 = start.
Proof.
  intros H O A.
  destruct (simulate_found improve final cells_of rule declare kept_steps again (no_pending) outcome_alike
    outcome_alike_refl outcome_alike_exact outcome_alike_conflict)
    with (s := s) (p := p) (o := o) (s1 := s1) (t := t) as [o' [t1 [H1 [RO1 A1]]]]; auto.
  - intros; simpl; auto.
  - intros a b q o0 a1 Ag P e. apply (again_reading read a b q o0 a1 Ag); auto;
    destruct q as [| | | | | | | | [|]]; simpl in *; auto.
  - intros a b f v Ag P. exact (again_told read read_apart a b f v Ag P).
  - intros a b p0 Ag _. exact (again_enter read a b p0 Ag).
  - intros a b a1 b1. apply again_restore.
  - intros a b a1 b1. apply again_back.
  - intros a b a1 b1. apply again_undo.
  - intros a b q us _ [].
  - intros a b q us v _ [].
  - intros a b a1 b1. apply again_closed.
  - intros a b q us a0 f _ P. simpl in P. contradiction.
  - intros a b f. apply again_woken.
  - intros a b. apply again_waiting.
  - intros a b c c' _ [].
  - intros a b c c' _ [].
  - intros a b c c' _ [].
  - intros a b. apply again_staged.
  - intros a b. apply again_framed.
  - intros a b a1 b1. apply again_rejoined.
  - intros a b a1 b1. apply again_committed.
  - intros a b. apply again_blocked.
  - intros a b. apply again_waits_outside.
  - intros a b. apply again_next.
  - intros a b q us o0 a1 _ [].
  - exists o', t1. split; [exact H1 | split; [exact RO1 | exact (stays _ _ _ A1)]].
Qed.

(* ----------------------------------------- with the questions it asks *)

(* A rule that asks questions, whose rules meet the same conditions: no
   check kept, no hole made, no read of what the run tells. A guard is a
   `Final` read in a rule's program, so it too reads only facts the run
   does not tell. *)
Definition told_code (k : nat) := exists f v, tells f v /\ fact_code f = k.

Definition asking_steps (st : step) : Prop :=
  match st with
  | SAsk (AtLeast f _) | SAsk (Final f) => ~ told_code (fact_code f)
  | STell f v => tells f v
  | SCheck _ _ | SAsk (NewCell Hole) => False
  | _ => True
  end.

Hypothesis rules_ask : forall q, only asking_steps (rule q).

Definition again_asking := again_on (fun k => ~ told_code k).

Lemma untold_apart f v : tells f v -> ~ ~ told_code (fact_code f).
Proof. intros T N. apply N. exists f, v. auto. Qed.

Theorem answered_once_asking s p o s1 t :
  run improve final cells_of rule declare s p o s1 -> only asking_steps p -> again_asking s t ->
  exists o' t1, run improve final cells_of rule declare t p o' t1 /\ outcome_alike o o' /\ facts t1 = start.
Proof.
  intros H O A.
  destruct (simulate improve final cells_of rule declare asking_steps rules_ask again_asking no_pending outcome_alike
    outcome_alike_refl outcome_alike_exact outcome_alike_conflict)
    with (s := s) (p := p) (o := o) (s1 := s1) (t := t) as [o' [t1 [H1 [RO1 A1]]]]; auto.
  - intros; simpl; auto.
  - intros a b q o0 a1 Ag P e. apply (again_reading _ a b q o0 a1 Ag); auto;
    destruct q as [| | | | | | | | [|]]; simpl in *; auto.
  - intros a b f v Ag P. exact (again_told _ untold_apart a b f v Ag P).
  - intros a b p0 Ag _. exact (again_enter _ a b p0 Ag).
  - intros a b a1 b1. apply again_restore.
  - intros a b a1 b1. apply again_back.
  - intros a b a1 b1. apply again_undo.
  - intros a b q us Ag _. rewrite (scope_same _ _ _ Ag). reflexivity.
  - intros a b v. apply again_viewed.
  - intros a b q us v Ag _ _. rewrite (open_same _ _ _ Ag). reflexivity.
  - intros a b k x Ag _. apply again_opened; auto.
  - intros a b a1 b1. apply again_closed.
  - intros a b q us a0 f _ P. simpl in P. contradiction.
  - intros a b a1 b1 k. apply again_kept_inside.
  - intros a b f. apply again_woken.
  - intros a b. apply again_waiting.
  - intros a b c c' _ [].
  - intros a b c c' _ [].
  - intros a b c c' _ [].
  - intros a b. apply again_staged.
  - intros a b. apply again_framed.
  - intros a b a1 b1. apply again_rejoined.
  - intros a b a1 b1. apply again_committed.
  - intros a b. apply again_blocked.
  - intros a b. apply again_waits_outside.
  - intros a b. apply again_next.
  - intros q us P. simpl in P. contradiction.
  - exists o', t1. split; [exact H1 | split; [exact RO1 | exact (stays _ _ _ A1)]].
Qed.

End Once.

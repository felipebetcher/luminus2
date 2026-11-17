(* A run depends on the language only through the rule chosen for each
   question it asks.

   The engine of Model.v runs a program against `rule`, the rule of each
   question. Two languages are two such maps. `occurs` says what a run
   asks and tells, at any depth, including in a run that never ends: a
   question asked inside a run that goes on forever is still asked.

   - `runs_agree`: where, for every question the run under one language
     asks, the other language's rule is the first's up to `rel`, and the
     run tells no fact `rel` may skip over, the two runs give the same
     result and the same state, or neither ends. `rel` allows one thing
     besides equality: the second rule may first read a fact the run
     never told, find it missing, and go on as the first. That is a rule
     guarded by a fact, which declines when its fact is absent
     (Features.v).

   The proof goes both ways: by induction on the run under the first
   language, and on the run under the second. Neither direction needs
   the other to end, so a run that does not end under one language does
   not end under the other. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Model.
Import ListNotations.

Section Runs.
Variable join : nat -> nat -> option nat.

(* What a run does that a language can see: a question asked, by its
   number and the state it was asked in, and a fact told. *)
Inductive event := Asked (q : nat) (at_ : state) | Told (f : nat).

Section Occurs.
Variable rule : nat -> prog.

Inductive occurs : state -> prog -> event -> Prop :=
  | occurs_asked s q k : ~ In q (open s) -> occurs s (Ask (Ruled q) k) (Asked q s)
  | occurs_inside s q k e : ~ In q (open s) -> occurs (opened q s) (rule q) e -> occurs s (Ask (Ruled q) k) e
  | occurs_after_ask s q k r s1 e : asked join rule s q r s1 -> occurs s1 (k r) e -> occurs s (Ask q k) e
  | occurs_told s f v k : occurs s (Tell f v k) (Told f)
  | occurs_after_tell s f v k s1 e :
      tell_fact join s f v = Some s1 -> occurs s1 (k (Ok 0)) e -> occurs s (Tell f v k) e
  | occurs_after_refused s f v k e : tell_fact join s f v = None -> occurs s (k Wrong) e -> occurs s (Tell f v k) e
  | occurs_body s p b k s0 e : enter p s = Some s0 -> occurs s0 b e -> occurs s (Put p b k) e
  | occurs_after_put s p b k s0 r s1 e :
      enter p s = Some s0 -> run join rule s0 b r s1 -> occurs (restore s s1) (k r) e -> occurs s (Put p b k) e
  | occurs_put_refused s p b k e : enter p s = None -> occurs s (k Wrong) e -> occurs s (Put p b k) e
  | occurs_attempt s b k e : occurs s b e -> occurs s (Attempt b k) e
  | occurs_after_attempt s b k r s1 e :
      run join rule s b r s1 -> occurs (settle s s1 r) (k r) e -> occurs s (Attempt b k) e.

(* ------------------------------------------- the facts after a run *)

Lemma in_skipn {A} n (l : list A) x : In x (skipn n l) -> In x l.
Proof. revert l. induction n; intros [|y l] H; simpl in *; auto. Qed.

Lemma enter_facts p s s0 : enter p s = Some s0 -> facts s0 = facts s.
Proof.
  destruct p; simpl; [| | destruct (nth_error (scope s) level) as [[? ? []]|] |]; intros e; inversion e; auto.
Qed.

Lemma reading_facts s q r s1 : reading s q = Some (r, s1) -> facts s1 = facts s.
Proof. destruct q; simpl; intros e; inversion e; auto. Qed.

Lemma settle_facts s s1 r x : In x (facts (settle s s1 r)) -> In x (facts s1).
Proof. unfold settle. destruct (ok r); simpl; auto. apply in_skipn. Qed.

Lemma tell_facts s f v s1 x :
  tell_fact join s f v = Some s1 -> In x (facts s1) -> In x (facts s) \/ fst x = f.
Proof.
  unfold tell_fact. destruct (find (facts s) f) as [w|]; [destruct (join w v) as [u|]; [destruct (Nat.eqb u w)|]|];
    intros e; inversion e; subst; simpl; first [intros [<-|I]; simpl; auto | auto].
Qed.

(* Every fact after a run was there before, or the run told it. *)
Theorem facts_told :
  forall s p r s1, run join rule s p r s1 ->
  forall f v, In (f, v) (facts s1) -> In (f, v) (facts s) \/ occurs s p (Told f).
Proof.
  apply (run_mut join rule
    (fun s p r s1 _ => forall f v, In (f, v) (facts s1) -> In (f, v) (facts s) \/ occurs s p (Told f))
    (fun s q r s1 _ => forall k f v, In (f, v) (facts s1) -> In (f, v) (facts s) \/ occurs s (Ask q k) (Told f)));
    [intros s r f v I; auto
    |intros s q k r s1 r2 s2 Ha IHa Hk IHk f v I
    |intros s f0 v0 k s1 r2 s2 e Hk IHk f v I
    |intros s f0 v0 k r2 s2 e Hk IHk f v I
    |intros s p0 body k s0 r s1 r2 s2 e Hb IHb Hk IHk f v I
    |intros s p0 body k r2 s2 e Hk IHk f v I
    |intros s body k r s1 r2 s2 Hb IHb Hk IHk f v I
    |intros s q r s1 e k f v I
    |intros s q r s1 n Hb IHb k f v I
    |intros s q i k f v I].
  - destruct (IHk _ _ I) as [I'|O]; [| right; eapply occurs_after_ask; eauto].
    destruct (IHa k _ _ I'); auto.
  - destruct (IHk _ _ I) as [I'|O]; [| right; eapply occurs_after_tell; eauto].
    destruct (tell_facts _ _ _ _ _ e I') as [I''|E]; [auto | simpl in E; subst; right; constructor].
  - destruct (IHk _ _ I) as [I'|O]; auto. right. eapply occurs_after_refused; eauto.
  - destruct (IHk _ _ I) as [I'|O]; [| right; eapply occurs_after_put; eauto].
    simpl in I'. destruct (IHb _ _ I') as [I''|O]; [| right; eapply occurs_body; eauto].
    rewrite (enter_facts _ _ _ e) in I''. auto.
  - destruct (IHk _ _ I) as [I'|O]; auto. right. eapply occurs_put_refused; eauto.
  - destruct (IHk _ _ I) as [I'|O]; [| right; eapply occurs_after_attempt; eauto].
    destruct (IHb _ _ (settle_facts _ _ _ _ I')) as [I''|O]; auto. right. constructor. auto.
  - rewrite (reading_facts _ _ _ _ e) in I. auto.
  - apply settle_facts in I. simpl in I. destruct (IHb _ _ I) as [I'|O]; auto.
    right. eapply occurs_inside; eauto.
  - auto.
Qed.

End Occurs.

(* --------------------------------------------- facts that may be skipped *)

(* The facts a rule may read, find missing, and go on: the facts of a
   feature, in a run of a program that does not use it. *)
Variable skip : nat -> Prop.

Definition absent (s : state) := forall g, skip g -> find (facts s) g = None.

Lemma find_in (l : list (nat * nat)) g v : find l g = Some v -> In (g, v) l.
Proof.
  induction l as [|[k w] l IH]; simpl; [discriminate|].
  destruct (Nat.eqb g k) eqn:e; intros H; [inversion H; apply Nat.eqb_eq in e; subst; auto | auto].
Qed.

Lemma in_find (l : list (nat * nat)) g v : In (g, v) l -> find l g <> None.
Proof.
  induction l as [|[k w] l IH]; simpl; [contradiction|].
  destruct (Nat.eqb g k) eqn:e; [discriminate|]. intros [E|I]; [inversion E; subst; rewrite Nat.eqb_refl in e; discriminate | auto].
Qed.

Lemma absent_within s t : (forall x, In x (facts t) -> In x (facts s)) -> absent s -> absent t.
Proof.
  intros W A g G. destruct (find (facts t) g) eqn:E; auto.
  apply find_in, W in E. destruct (in_find _ _ _ E). auto.
Qed.

Lemma absent_after rule s p r s1 :
  run join rule s p r s1 -> absent s -> (forall f, occurs rule s p (Told f) -> ~ skip f) -> absent s1.
Proof.
  intros H A N g G. destruct (find (facts s1) g) eqn:E; auto. apply find_in in E.
  destruct (facts_told _ _ _ _ _ H _ _ E) as [I|O]; [destruct (in_find _ _ _ I); auto | destruct (N _ O G)].
Qed.

Lemma absent_after_asked rule s q r s1 k :
  asked join rule s q r s1 -> absent s -> (forall f, occurs rule s (Ask q k) (Told f) -> ~ skip f) -> absent s1.
Proof.
  intros H A N g G. destruct (find (facts s1) g) eqn:E; auto. apply find_in in E.
  assert (R : run join rule s (Ask q (fun x => Ret x)) r s1) by (econstructor; [eauto | constructor]).
  destruct (facts_told _ _ _ _ _ R _ _ E) as [I|O]; [destruct (in_find _ _ _ I); auto |].
  inversion O; subst.
  - exfalso. apply (N g); auto. eapply occurs_inside; eauto.
  - match goal with Hs : occurs _ _ (Ret _) _ |- _ => inversion Hs end.
Qed.

Lemma absent_tell s f v s1 : tell_fact join s f v = Some s1 -> ~ skip f -> absent s -> absent s1.
Proof.
  intros e N A g G. unfold tell_fact in e.
  destruct (find (facts s) f) as [w|]; [destruct (join w v) as [u|]; [destruct (Nat.eqb u w)|]|];
    inversion e; subst; simpl; auto;
    (destruct (Nat.eqb g f) eqn:E; [apply Nat.eqb_eq in E; subst; contradiction | auto]).
Qed.

(* ------------------------------------------------- one rule for another *)

(* The first program may read a fact that may be skipped and, finding it
   missing, go on as the second; otherwise the two are the same, step by
   step. *)
Inductive rel : prog -> prog -> Prop :=
  | rel_same p : rel p p
  | rel_skip g k p : skip g -> rel (k (Waits g)) p -> rel (Ask (Fact g) k) p
  | rel_ask q k2 k1 : (forall x, rel (k2 x) (k1 x)) -> rel (Ask q k2) (Ask q k1)
  | rel_tell f v k2 k1 : (forall x, rel (k2 x) (k1 x)) -> rel (Tell f v k2) (Tell f v k1)
  | rel_put p b k2 k1 : (forall x, rel (k2 x) (k1 x)) -> rel (Put p b k2) (Put p b k1)
  | rel_attempt b k2 k1 : (forall x, rel (k2 x) (k1 x)) -> rel (Attempt b k2) (Attempt b k1).

(* The same first step, and continuations related. *)
Definition cong (p2 p1 : prog) : Prop :=
  match p2, p1 with
  | Ret r2, Ret r1 => r2 = r1
  | Ask q2 k2, Ask q1 k1 => q2 = q1 /\ forall x, rel (k2 x) (k1 x)
  | Tell f2 v2 k2, Tell f1 v1 k1 => f2 = f1 /\ v2 = v1 /\ forall x, rel (k2 x) (k1 x)
  | Put p2 b2 k2, Put p1 b1 k1 => p2 = p1 /\ b2 = b1 /\ forall x, rel (k2 x) (k1 x)
  | Attempt b2 k2, Attempt b1 k1 => b2 = b1 /\ forall x, rel (k2 x) (k1 x)
  | _, _ => False
  end.

Lemma cong_refl p : cong p p.
Proof. destruct p; simpl; repeat split; auto; intros; apply rel_same. Qed.

Section Two.
(* Two languages: the rule of each question in each. *)
Variables first second : nat -> prog.

Definition good (e : event) :=
  match e with Asked q _ => rel (second q) (first q) | Told f => ~ skip f end.

(* Every question the run under the first language asks has, in the
   second, its rule up to `rel`, and the run tells no fact that may be
   skipped. *)
Definition goods s p := forall e, occurs first s p e -> good e.

Lemma read_missing rule s g k r s1 :
  absent s -> skip g -> run join rule s (k (Waits g)) r s1 -> run join rule s (Ask (Fact g) k) r s1.
Proof.
  intros A G H. eapply run_ask; [apply asked_here; simpl; rewrite (A g G); reflexivity | auto].
Qed.

Lemma peel s p1 r s1 :
  absent s -> (forall p2, cong p2 p1 -> run join second s p2 r s1) ->
  forall p2, rel p2 p1 -> run join second s p2 r s1.
Proof.
  intros A Hc p2 R. revert Hc. induction R as [p|g k p G R IH| | | |]; intros Hc.
  - apply Hc, cong_refl.
  - apply read_missing; auto.
  - apply Hc. simpl. auto.
  - apply Hc. simpl. auto.
  - apply Hc. simpl. auto.
  - apply Hc. simpl. auto.
Qed.

Theorem forward :
  forall s p1 r s1, run join first s p1 r s1 ->
  absent s -> goods s p1 -> forall p2, rel p2 p1 -> run join second s p2 r s1.
Proof.
  apply (run_mut join first
    (fun s p1 r s1 _ => absent s -> goods s p1 -> forall p2, rel p2 p1 -> run join second s p2 r s1)
    (fun s q r s1 _ => absent s -> (exists k, goods s (Ask q k)) -> asked join second s q r s1));
    [intros s r A G
    |intros s q k r s1 r2 s2 Ha IHa Hk IHk A G
    |intros s f v k s1 r2 s2 e Hk IHk A G
    |intros s f v k r2 s2 e Hk IHk A G
    |intros s p body k s0 r s1 r2 s2 e Hb IHb Hk IHk A G
    |intros s p body k r2 s2 e Hk IHk A G
    |intros s body k r s1 r2 s2 Hb IHb Hk IHk A G
    |intros s q r s1 e A [k G]
    |intros s q r s1 n Hb IHb A [k G]
    |intros s q i A [k G]];
    try (apply peel; auto; intros p2 C; destruct p2; simpl in C; try contradiction).
  - subst. constructor.
  - destruct C as [-> R]. eapply run_ask; [apply IHa; eauto |].
    apply IHk; [| | apply R].
    + apply (absent_after_asked first s q r s1 k Ha A). intros f O. exact (G (Told f) O).
    + intros e O. apply G. eapply occurs_after_ask; eauto.
  - destruct C as [-> [-> R]]. eapply run_tell; eauto. apply IHk; [| | apply R].
    + apply (absent_tell s f v s1 e); auto. exact (G (Told f) (occurs_told _ _ _ _ _)).
    + intros e' O. apply G. eapply occurs_after_tell; eauto.
  - destruct C as [-> [-> R]]. eapply run_tell_refused; eauto. apply IHk; [auto | | apply R].
    intros e' O. apply G. eapply occurs_after_refused; eauto.
  - destruct C as [-> [-> R]]. eapply run_put; eauto.
    + apply IHb; [intros g G'; rewrite (enter_facts _ _ _ e); apply A; auto | | apply rel_same].
      intros e' O. apply G. eapply occurs_body; eauto.
    + apply IHk; [| | apply R].
      * apply (absent_after first s0 body r s1 Hb); [intros g G'; rewrite (enter_facts _ _ _ e); apply A; auto |].
        intros f O. apply (G (Told f)). eapply occurs_body; eauto.
      * intros e' O. apply G. eapply occurs_after_put; eauto.
  - destruct C as [-> [-> R]]. eapply run_put_refused; eauto. apply IHk; [auto | | apply R].
    intros e' O. apply G. eapply occurs_put_refused; eauto.
  - destruct C as [-> R]. eapply run_attempt; [apply IHb; auto; [| apply rel_same] |].
    + intros e' O. apply G. constructor. auto.
    + apply IHk; [| | apply R].
      * apply (absent_within s1); [apply settle_facts |].
        apply (absent_after first s body r s1 Hb A). intros f O. apply (G (Told f)). constructor. auto.
      * intros e' O. apply G. eapply occurs_after_attempt; eauto.
  - apply asked_here. auto.
  - apply asked_ruled; auto. apply IHb.
    + intros g G'. apply A. auto.
    + intros e O. apply G. eapply occurs_inside; eauto.
    + apply (G (Asked q s)). constructor. auto.
  - apply asked_cycle. auto.
Qed.

Lemma rel_ret_inv r p1 : rel (Ret r) p1 -> p1 = Ret r.
Proof. intros R. inversion R. auto. Qed.

Lemma rel_ask_inv q k p1 : rel (Ask q k) p1 ->
  (exists k1, p1 = Ask q k1 /\ forall x, rel (k x) (k1 x)) \/
  (exists g, q = Fact g /\ skip g /\ rel (k (Waits g)) p1).
Proof.
  intros R. inversion R; subst.
  - left. exists k. split; auto. intros. apply rel_same.
  - right. eauto.
  - left. eauto.
Qed.

Lemma rel_tell_inv f v k p1 : rel (Tell f v k) p1 -> exists k1, p1 = Tell f v k1 /\ forall x, rel (k x) (k1 x).
Proof. intros R. inversion R; subst; [exists k; split; auto; intros; apply rel_same | eauto]. Qed.

Lemma rel_put_inv p b k p1 : rel (Put p b k) p1 -> exists k1, p1 = Put p b k1 /\ forall x, rel (k x) (k1 x).
Proof. intros R. inversion R; subst; [exists k; split; auto; intros; apply rel_same | eauto]. Qed.

Lemma rel_attempt_inv b k p1 : rel (Attempt b k) p1 -> exists k1, p1 = Attempt b k1 /\ forall x, rel (k x) (k1 x).
Proof. intros R. inversion R; subst; [exists k; split; auto; intros; apply rel_same | eauto]. Qed.

Theorem backward :
  forall s p2 r s1, run join second s p2 r s1 ->
  absent s -> forall p1, rel p2 p1 -> goods s p1 -> run join first s p1 r s1.
Proof.
  apply (run_mut join second
    (fun s p2 r s1 _ => absent s -> forall p1, rel p2 p1 -> goods s p1 -> run join first s p1 r s1)
    (fun s q r s1 _ => absent s -> (exists k, goods s (Ask q k)) -> asked join first s q r s1));
    [intros s r A p1 R G
    |intros s q k r s1 r2 s2 Ha IHa Hk IHk A p1 R G
    |intros s f v k s1 r2 s2 e Hk IHk A p1 R G
    |intros s f v k r2 s2 e Hk IHk A p1 R G
    |intros s p body k s0 r s1 r2 s2 e Hb IHb Hk IHk A p1 R G
    |intros s p body k r2 s2 e Hk IHk A p1 R G
    |intros s body k r s1 r2 s2 Hb IHb Hk IHk A p1 R G
    |intros s q r s1 e A [k G]
    |intros s q r s1 n Hb IHb A [k G]
    |intros s q i A [k G]].
  - rewrite (rel_ret_inv _ _ R). constructor.
  - destruct (rel_ask_inv _ _ _ R) as [[k1 [-> R1]] | [g [-> [S R1]]]].
    + assert (Ha1 : asked join first s q r s1) by (apply IHa; eauto).
      eapply run_ask; [exact Ha1 |]. apply IHk; [| apply R1 |].
      * apply (absent_after_asked first s q r s1 k1 Ha1 A). intros f O. exact (G (Told f) O).
      * intros e O. apply G. eapply occurs_after_ask; eauto.
    + inversion Ha as [? ? ? ? E | |]; subst. simpl in E. rewrite (A g S) in E. inversion E; subst.
      apply IHk; auto.
  - destruct (rel_tell_inv _ _ _ _ R) as [k1 [-> R1]]. eapply run_tell; eauto. apply IHk; [| apply R1 |].
    + apply (absent_tell s f v s1 e); auto. exact (G (Told f) (occurs_told _ _ _ _ _)).
    + intros e' O. apply G. eapply occurs_after_tell; eauto.
  - destruct (rel_tell_inv _ _ _ _ R) as [k1 [-> R1]]. eapply run_tell_refused; eauto. apply IHk; [auto | apply R1 |].
    intros e' O. apply G. eapply occurs_after_refused; eauto.
  - destruct (rel_put_inv _ _ _ _ R) as [k1 [-> R1]].
    assert (A0 : absent s0) by (intros g G'; rewrite (enter_facts _ _ _ e); apply A; auto).
    assert (Hb1 : run join first s0 body r s1).
    { apply IHb; [exact A0 | apply rel_same |]. intros e' O. apply G. eapply occurs_body; eauto. }
    eapply run_put; eauto. apply IHk; [| apply R1 |].
    + apply (absent_after first s0 body r s1 Hb1 A0). intros f O. apply (G (Told f)). eapply occurs_body; eauto.
    + intros e' O. apply G. eapply occurs_after_put; eauto.
  - destruct (rel_put_inv _ _ _ _ R) as [k1 [-> R1]]. eapply run_put_refused; eauto. apply IHk; [auto | apply R1 |].
    intros e' O. apply G. eapply occurs_put_refused; eauto.
  - destruct (rel_attempt_inv _ _ _ R) as [k1 [-> R1]].
    assert (Hb1 : run join first s body r s1).
    { apply IHb; [exact A | apply rel_same |]. intros e' O. apply G. constructor. auto. }
    eapply run_attempt; [exact Hb1 |]. apply IHk; [| apply R1 |].
    + apply (absent_within s1); [apply settle_facts |].
      apply (absent_after first s body r s1 Hb1 A). intros f O. apply (G (Told f)). constructor. auto.
    + intros e' O. apply G. eapply occurs_after_attempt; eauto.
  - apply asked_here. auto.
  - apply asked_ruled; auto. apply IHb.
    + intros g G'. apply A. auto.
    + apply (G (Asked q s)). constructor. auto.
    + intros e O. apply G. eapply occurs_inside; eauto.
  - apply asked_cycle. auto.
Qed.

(* Where every question the run under the first language asks has, in
   the second, its rule up to `rel`, and the run tells no fact that may
   be skipped, the two languages run the program alike. *)
Theorem runs_agree s p r s1 :
  absent s -> goods s p -> (run join first s p r s1 <-> run join second s p r s1).
Proof.
  intros A G. split; intros H.
  - eapply forward; eauto. apply rel_same.
  - eapply backward; eauto. apply rel_same.
Qed.

End Two.
End Runs.

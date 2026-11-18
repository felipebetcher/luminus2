(* A restriction only refuses, over the design.

   Restriction.v, carried over Design.v's run, with checks kept and woken
   and rounds. As Design.v runs `Every`, a veto of a restriction (its
   answer is the join's unit or a refusal) is a check of a question the
   restriction owns (`own_q`): in the language with the restriction, the
   rule of a question of the base is the base's, with checks of such
   questions put before what follows them (`vetoed`). Such a check runs
   the veto now, or keeps it where it waits, to be woken with the rest.

   What is asked of the vetoes (`veto_runs`): each check of a question
   the restriction owns is decided when it runs (it passes or refuses,
   and is not kept), and leaves the store as it found it but for facts
   the restriction owns (`same_base`). A veto that waits would be kept;
   kept inside an attempt, it leaves the attempt unsettled where the
   base's settles, and the two runs part. What is asked of the base: it is
   strict (DRelax.v: a refusal it meets ends the rule) and blind: it does
   not read or tell a fact the restriction owns, nor ask or check one of
   its questions.

   - `restriction_only_refuses_design`: a run of the language with the
     restriction that is not refused is a run of the base, with the same
     outcome, to a store that differs only in the restriction's facts.
     The proof follows the run with the vetoes, step by step, and skips
     each check of a veto's question. *)
From Stdlib Require Import List Arith Bool.
From Proof Require Import Design DCore DRelax.
Import ListNotations.

Section Restrict.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable declare : nat -> declared.
(* The base's rules, and the rules with the restriction. *)
Variables base restricted : (nat -> option nat) -> nat -> prog.
(* The restriction's questions and facts. *)
Variable own_q : nat -> bool.
Variable own_fact : nat -> Prop.

(* Two stores alike but for the restriction's facts. *)
Definition same_base (s t : state) :=
  cells s = cells t /\ scope s = scope t /\ forces s = forces t /\ open s = open t /\
  (forall g, ~ own_fact g -> find (facts s) g = find (facts t) g) /\ waiting s = waiting t.

Definition base_check (c : pending) := own_q (of_question c) = false.

(* The two stores, where no check of the restriction is kept. *)
Definition alike (s t : state) := same_base s t /\ Forall base_check (waiting s).

Lemma same_base_trans s t u : same_base s t -> same_base t u -> same_base s u.
Proof.
  intros (C & S & F & O & G & W) (C' & S' & F' & O' & G' & W'). repeat split; try congruence.
  intros g N. rewrite G, G'; auto.
Qed.

Lemma alike_after s' s t : same_base s' s -> alike s t -> alike s' t.
Proof.
  intros B [A T]. split; [eapply same_base_trans; eauto |].
  destruct B as (_ & _ & _ & _ & _ & W). rewrite W. auto.
Qed.

(* -------------------------------------------- the base is blind to it *)

Definition blind_question (q : question) :=
  (forall f v, q = AtLeast f v -> ~ own_fact f) /\ (forall f, q = Final f -> ~ own_fact f) /\
  (forall x, q = Ruled x -> own_q x = false).

Inductive blind : prog -> Prop :=
  | blind_ret r : blind (Ret r)
  | blind_ask q k : blind_question q -> (forall x, blind (k x)) -> blind (Ask q k)
  | blind_tell f v k : ~ own_fact f -> (forall x, blind (k x)) -> blind (Tell f v k)
  | blind_check q a k : own_q q = false -> (forall x, blind (k x)) -> blind (Check q a k)
  | blind_put p b k : blind b -> (forall x, blind (k x)) -> blind (Put p b k)
  | blind_attempt b k : blind b -> (forall x, blind (k x)) -> blind (Attempt b k).

(* The rule with the restriction: the base's, with checks of the
   restriction's questions before what follows them. *)
Inductive vetoed : prog -> prog -> Prop :=
  | vetoed_same p : vetoed p p
  | vetoed_check q a k p :
      own_q q = true -> (forall d, k (Refused d) = Ret (Refused d)) -> vetoed (k (Ok 0)) p -> vetoed (Check q a k) p
  | vetoed_ask q k2 k1 : (forall x, vetoed (k2 x) (k1 x)) -> vetoed (Ask q k2) (Ask q k1)
  | vetoed_tell f v k2 k1 : (forall x, vetoed (k2 x) (k1 x)) -> vetoed (Tell f v k2) (Tell f v k1)
  | vetoed_checks q a k2 k1 : (forall x, vetoed (k2 x) (k1 x)) -> vetoed (Check q a k2) (Check q a k1)
  | vetoed_put p b k2 k1 : (forall x, vetoed (k2 x) (k1 x)) -> vetoed (Put p b k2) (Put p b k1)
  | vetoed_attempt b k2 k1 : (forall x, vetoed (k2 x) (k1 x)) -> vetoed (Attempt b k2) (Attempt b k1).

Local Hint Constructors vetoed : core.

Hypothesis strict_restricted : forall g q, strict (restricted g q).
Hypothesis blind_base : forall g q, blind (base g q).
Hypothesis restricted_rules : forall g q, own_q q = false -> vetoed (restricted g q) (base g q).
Hypothesis base_ext : forall g g' q, (forall f, ~ own_fact f -> g f = g' f) -> base g q = base g' q.
Hypothesis veto_runs : forall s q a o s1,
  own_q q = true -> checked improve final restricted declare s q a o s1 ->
  ((o = Gives (Ok 0)) \/ (exists d, o = Gives (Refused d))) /\ same_base s1 s.

Lemma Forall_remove_one c l : Forall base_check l -> Forall base_check (remove_one c l).
Proof.
  induction 1 as [|x l Bx Bl IH]; simpl; auto.
  destruct (andb _ _); auto.
Qed.

Lemma Forall_woken s f : Forall base_check (waiting s) -> Forall base_check (woken s f).
Proof. intros B. unfold woken. apply Forall_forall. intros c I. apply filter_In in I. eapply Forall_forall; eauto. tauto. Qed.

(* --------------------------------------------- alike stores, alike steps *)

Lemma reading_alike s t q o s1 :
  alike s t -> blind_question q -> reading improve final s q = Some (o, s1) ->
  exists t1, reading improve final t q = Some (o, t1) /\ alike s1 t1.
Proof.
  intros A [Na [Nf _]] R. pose proof A as [(C & S & F & O & G & W) T].
  destruct q; simpl in R |- *; inversion R; subst; eexists; (split; [| eassumption || idtac]).
  - rewrite <- G; [reflexivity | eapply Na; eauto].
  - rewrite <- G; [reflexivity | eapply Nf; eauto].
  - rewrite S. reflexivity.
  - unfold entry. rewrite S. reflexivity.
  - unfold entry. rewrite S. reflexivity.
  - unfold entry. rewrite S. reflexivity.
  - rewrite F. reflexivity.
  - rewrite C. reflexivity.
  - unfold with_cells. repeat split; simpl; auto.
Qed.

Lemma tell_alike s t f v :
  alike s t -> ~ own_fact f ->
  match tell_fact improve s f v, tell_fact improve t f v with
  | Some s1, Some t1 => alike s1 t1 | None, None => True | _, _ => False end.
Proof.
  intros A N. pose proof A as [(C & S & F & O & G & W) T]. unfold tell_fact. rewrite <- (G f N).
  destruct (find (facts s) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|]; auto;
    repeat split; simpl; auto; intros g Ng; destruct (Nat.eqb g f); auto.
Qed.

Lemma enter_alike p s t :
  alike s t -> match enter p s, enter p t with Some s1, Some t1 => alike s1 t1 | None, None => True | _, _ => False end.
Proof.
  intros A. pose proof A as [(C & S & F & O & G & W) T].
  destruct p; simpl; [| | rewrite <- S; destruct (nth_error (scope s) level) as [[? ? []]|] |];
    repeat split; simpl; try congruence; auto.
Qed.

Lemma restore_alike s t s1 t1 : alike s t -> alike s1 t1 -> alike (restore s s1) (restore t t1).
Proof. intros [(C & S & F & O & G & W) T] [(C' & S' & F' & O' & G' & W') T']. repeat split; simpl; auto. Qed.

Lemma closed_alike s t s1 t1 : alike s t -> alike s1 t1 -> alike (closed s s1) (closed t t1).
Proof. intros [(C & S & F & O & G & W) T] [(C' & S' & F' & O' & G' & W') T']. repeat split; simpl; auto. Qed.

Lemma opened_alike q a s t : alike s t -> alike (opened q a s) (opened q a t).
Proof. intros [(C & S & F & O & G & W) T]. repeat split; simpl; auto. congruence. Qed.

Lemma with_cells_alike s t n : alike s t -> alike (with_cells s n) (with_cells t n).
Proof. intros [(C & S & F & O & G & W) T]. repeat split; simpl; auto. Qed.

Lemma set_aside_alike s t : alike s t -> alike (set_aside s) (set_aside t).
Proof. intros [(C & S & F & O & G & W) T]. repeat split; simpl; auto. Qed.

Lemma rejoined_alike s t s1 t1 : alike s t -> alike s1 t1 -> alike (rejoined s s1) (rejoined t t1).
Proof. intros [(C & S & F & O & G & W) T] [(C' & S' & F' & O' & G' & W') T']. repeat split; simpl; auto. Qed.

Lemma rescope_alike s t c : alike s t -> alike (rescope s c) (rescope t c).
Proof.
  intros [(C & S & F & O & G & W) T]. unfold rescope. split.
  - repeat split; simpl; auto. rewrite W. auto.
  - simpl. apply Forall_remove_one. auto.
Qed.

Lemma keep_alike s t q a f :
  alike s t -> own_q q = false ->
  alike (keep s (Pending q a f (scope s) (forces s))) (keep t (Pending q a f (scope t) (forces t))).
Proof.
  intros [(C & S & F & O & G & W) T] Oq. unfold keep. rewrite S, F.
  repeat split; simpl; auto; try (rewrite W; auto); constructor; auto.
Qed.

Lemma sealed_alike s t : alike s t -> forall f, ~ own_fact f -> sealed_facts final s f = sealed_facts final t f.
Proof. intros [(C & S & F & O & G & W) T] f N. unfold sealed_facts. rewrite G; auto. Qed.

Lemma waiting_alike s t : alike s t -> waiting t = waiting s /\ Forall base_check (waiting s).
Proof. intros [(_ & _ & _ & _ & _ & W) T]. auto. Qed.

Lemma blind_ruled q : own_q q = false -> blind_question (Ruled q).
Proof. intros O. split; [intros f v E; discriminate | split; [intros f E; discriminate | intros x E; inversion E; subst; auto]]. Qed.

(* -------------------------------------------------- only refuses *)

Theorem restricted_follows :
  forall s p2 o s1, run improve final restricted declare s p2 o s1 ->
  not_refused o -> strict p2 -> forall p1 t, vetoed p2 p1 -> blind p1 -> alike s t ->
  exists t1, run improve final base declare t p1 o t1 /\ alike s1 t1.
Proof.
  apply (run_ind5 improve final restricted declare
    (fun s p2 o s1 _ => not_refused o -> strict p2 -> forall p1 t, vetoed p2 p1 -> blind p1 -> alike s t ->
       exists t1, run improve final base declare t p1 o t1 /\ alike s1 t1)
    (fun s q o s1 _ => (forall x, q = Ruled x -> not_refused o) -> blind_question q -> forall t, alike s t ->
       exists t1, asked improve final base declare t q o t1 /\ alike s1 t1)
    (fun s q a o s1 _ => not_refused o -> own_q q = false -> forall t, alike s t ->
       exists t1, rounds improve final base declare t q a o t1 /\ alike s1 t1)
    (fun s q a o s1 _ => not_refused o -> own_q q = false -> forall t, alike s t ->
       exists t1, checked improve final base declare t q a o t1 /\ alike s1 t1)
    (fun s cs o s1 _ => o = Gives (Ok 0) -> Forall base_check cs -> forall t, alike s t ->
       exists t1, wake improve final base declare t cs o t1 /\ alike s1 t1)).
  (* run *)
  - intros s r N S p1 t V B A. inversion V; subst. exists t. split; [constructor | auto].
  - intros s q k r s1 o s2 Ha IHa Hk IHk N S p1 t V B A.
    assert (Sk : forall x, strict (k x)) by (inversion S; auto).
    assert (W : forall x, q = Ruled x -> not_refused (Gives r)).
    { intros x E. subst. inversion S as [|q0 k0 Wk Sk0|q0 k0 Nq Sk0| | | |]; subst.
      - pose proof (strict_next k Wk _ _ _ _ _ _ _ _ Hk N) as T. destruct r; simpl in *; auto.
      - destruct (Nq x eq_refl). }
    assert (Gen : forall k1, (forall x, vetoed (k x) (k1 x)) -> blind (Ask q k1) ->
                  exists t1, run improve final base declare t (Ask q k1) o t1 /\ alike s2 t1).
    { intros k1 Vk Bk. inversion Bk as [|q0 k0 Bq Bk0| | | |]; subst.
      destruct (IHa W Bq t A) as [t1 [Ha1 A1]].
      destruct (IHk N (Sk r) (k1 r) t1 (Vk r) (Bk0 r) A1) as [t2 [Hk1 A2]].
      exists t2. split; auto. eapply run_ask; eauto. }
    inversion V; subst; [apply (Gen k); auto | apply Gen; auto].
  - intros s q k t0 s1 Ha IHa N S p1 t V B A.
    assert (Gen : forall k1, blind (Ask q k1) -> exists t1, run improve final base declare t (Ask q k1) (Stops t0) t1 /\ alike s1 t1).
    { intros k1 Bk. inversion Bk as [|q0 k0 Bq Bk0| | | |]; subst.
      destruct (IHa (fun x _ => I) Bq t A) as [t1 [Ha1 A1]]. exists t1. split; auto. eapply run_ask_stops; eauto. }
    inversion V; subst; apply Gen; auto.
  - intros s f v k s1 s2 o s3 e Hw IHw Hk IHk N S p1 t V B A.
    assert (Sk : forall x, strict (k x)) by (inversion S; auto).
    assert (Gen : forall k1, (forall x, vetoed (k x) (k1 x)) -> blind (Tell f v k1) ->
                  exists t1, run improve final base declare t (Tell f v k1) o t1 /\ alike s3 t1).
    { intros k1 Vk Bk. inversion Bk as [| |f0 v0 k0 Nf Bk0| | |]; subst.
      pose proof (tell_alike s t f v A Nf) as T. rewrite e in T.
      destruct (tell_fact improve t f v) as [t1|] eqn:et; [|contradiction].
      destruct (IHw eq_refl (Forall_woken _ f (proj2 T)) t1 T) as [t2 [Hw1 A2]].
      assert (Wo : woken t1 f = woken s1 f) by (unfold woken; rewrite (proj1 (waiting_alike _ _ T)); auto).
      rewrite <- Wo in Hw1.
      destruct (IHk N (Sk _) (k1 _) t2 (Vk _) (Bk0 _) A2) as [t3 [Hk1 A3]].
      exists t3. split; auto. eapply run_tell; eauto. }
    inversion V; subst; [apply (Gen k); auto | apply Gen; auto].
  - intros s f v k s1 r s2 o s3 e Hw IHw Rf Hk IHk N S p1 t V B A.
    inversion S as [| | |f0 v0 k0 Wk Sk| | |]; subst.
    destruct r as [x|d]; [discriminate |]. rewrite Wk in Hk. inversion Hk; subst. simpl in N. contradiction.
  - intros s f v k o s2 e Hk IHk N S p1 t V B A.
    inversion S as [| | |f0 v0 k0 Wk Sk| | |]; subst.
    rewrite Wk in Hk. inversion Hk; subst. simpl in N. contradiction.
  - intros s q a k s1 o s2 Hc IHc Hk IHk N S p1 t V B A.
    assert (Sk : forall x, strict (k x)) by (inversion S; auto).
    assert (Gen : forall k1, (forall x, vetoed (k x) (k1 x)) -> blind (Check q a k1) ->
                  exists t1, run improve final base declare t (Check q a k1) o t1 /\ alike s2 t1).
    { intros k1 Vk Bk. inversion Bk as [| | |q0 a0 k0 Oq Bk0| |]; subst.
      destruct (IHc I Oq t A) as [t1 [Hc1 A1]].
      destruct (IHk N (Sk _) (k1 _) t1 (Vk _) (Bk0 _) A1) as [t2 [Hk1 A2]].
      exists t2. split; auto. eapply run_check; eauto. }
    inversion V; subst.
    + apply (Gen k); auto.
    + match goal with Hq : own_q q = true, Hv : vetoed (k (Ok 0)) _ |- _ =>
        destruct (veto_runs _ _ _ _ _ Hq Hc) as [_ Sb];
        exact (IHk N (Sk _) _ t Hv B (alike_after _ _ _ Sb A)) end.
    + apply Gen; auto.
  - intros s q a k r s1 o s2 Hc IHc Rf Hk IHk N S p1 t V B A.
    inversion S as [| | | |q0 a0 k0 Wk Sk| |]; subst.
    destruct r as [x|d]; [discriminate |]. rewrite Wk in Hk. inversion Hk; subst. simpl in N. contradiction.
  - intros s q a k t0 s1 Hc IHc N S p1 t V B A.
    assert (Gen : forall k1, blind (Check q a k1) ->
                  exists t1, run improve final base declare t (Check q a k1) (Stops t0) t1 /\ alike s1 t1).
    { intros k1 Bk. inversion Bk as [| | |q0 a0 k0 Oq Bk0| |]; subst.
      destruct (IHc I Oq t A) as [t1 [Hc1 A1]]. exists t1. split; auto. eapply run_check_stops; eauto. }
    inversion V; subst.
    + apply Gen; auto.
    + match goal with Hq : own_q q = true |- _ =>
        destruct (veto_runs _ _ _ _ _ Hq Hc) as [[E|[d E]] _]; discriminate end.
    + apply Gen; auto.
  - intros s p body k s0 r s1 o s2 e Hb IHb Hk IHk N S p1 t V B A.
    inversion S as [| | | | |p0 b0 k0 Sb Wk Sk|]; subst.
    pose proof (strict_next k Wk _ _ _ _ _ _ _ _ Hk N) as T.
    assert (Nr : not_refused (Gives r)) by (destruct r; simpl in *; auto).
    assert (Gen : forall k1, (forall x, vetoed (k x) (k1 x)) -> blind (Put p body k1) ->
                  exists t1, run improve final base declare t (Put p body k1) o t1 /\ alike s2 t1).
    { intros k1 Vk Bk. inversion Bk as [| | | |p0 b0 k0 Bb Bk0|]; subst.
      pose proof (enter_alike p s t A) as T0. rewrite e in T0.
      destruct (enter p t) as [t0|] eqn:et; [|contradiction].
      destruct (IHb Nr Sb body t0 (vetoed_same body) Bb T0) as [t1 [Hb1 A1]].
      destruct (IHk N (Sk _) (k1 _) _ (Vk _) (Bk0 _) (restore_alike _ _ _ _ A A1)) as [t2 [Hk1 A2]].
      exists t2. split; auto. eapply run_put; eauto. }
    inversion V; subst; [apply (Gen k); auto | apply Gen; auto].
  - intros s p body k s0 t0 s1 e Hb IHb N S p1 t V B A.
    inversion S as [| | | | |p0 b0 k0 Sb Wk Sk|]; subst.
    assert (Gen : forall k1, blind (Put p body k1) ->
                  exists t1, run improve final base declare t (Put p body k1) (Stops t0) t1 /\ alike (restore s s1) t1).
    { intros k1 Bk. inversion Bk as [| | | |p0 b0 k0 Bb Bk0|]; subst.
      pose proof (enter_alike p s t A) as T0. rewrite e in T0.
      destruct (enter p t) as [t2|] eqn:et; [|contradiction].
      destruct (IHb I Sb body t2 (vetoed_same body) Bb T0) as [t1 [Hb1 A1]].
      exists (restore t t1). split; [eapply run_put_stops; eauto | apply restore_alike; auto]. }
    inversion V; subst; apply Gen; auto.
  - intros s p body k o s2 e Hk IHk N S p1 t V B A.
    inversion S as [| | | | |p0 b0 k0 Sb Wk Sk|]; subst.
    rewrite Wk in Hk. inversion Hk; subst. simpl in N. contradiction.
  - intros s body k v s1 s2 o s3 Hb IHb W Hw IHw Hk IHk N S p1 t V B A.
    inversion S as [| | | | | |b0 k0 Sb Wk Sk]; subst.
    assert (Gen : forall k1, (forall x, vetoed (k x) (k1 x)) -> blind (Attempt body k1) ->
                  exists t1, run improve final base declare t (Attempt body k1) o t1 /\ alike s3 t1).
    { intros k1 Vk Bk. inversion Bk as [| | | | |b0 k0 Bb Bk0]; subst.
      destruct (IHb I Sb body (set_aside t) (vetoed_same body) Bb (set_aside_alike _ _ A)) as [t1 [Hb1 A1]].
      destruct (waiting_alike _ _ A1) as [Wt1 _]. rewrite W in Wt1.
      destruct (waiting_alike _ _ A) as [Wt _].
      destruct (IHw eq_refl (proj2 A) _ (rejoined_alike _ _ _ _ A A1)) as [t2 [Hw1 A2]].
      rewrite <- Wt in Hw1.
      destruct (IHk N (Sk _) (k1 _) t2 (Vk _) (Bk0 _) A2) as [t3 [Hk1 A3]].
      exists t3. split; auto. eapply run_attempt_ok; eauto. }
    inversion V; subst; [apply (Gen k); auto | apply Gen; auto].
  - intros s body k v s1 d s2 o s3 Hb IHb W Hw IHw Hk IHk N S p1 t V B A.
    inversion S as [| | | | | |b0 k0 Sb Wk Sk]; subst.
    rewrite Wk in Hk. inversion Hk; subst. simpl in N. contradiction.
  - intros s body k v s1 c cs Hb IHb W N S p1 t V B A.
    inversion S as [| | | | | |b0 k0 Sb Wk Sk]; subst.
    assert (Gen : forall k1, blind (Attempt body k1) ->
                  exists t1, run improve final base declare t (Attempt body k1) (Stops (Waits (on c))) t1 /\ alike (undo s (rejoined s s1)) t1).
    { intros k1 Bk. inversion Bk as [| | | | |b0 k0 Bb Bk0]; subst.
      destruct (IHb I Sb body (set_aside t) (vetoed_same body) Bb (set_aside_alike _ _ A)) as [t1 [Hb1 A1]].
      destruct (waiting_alike _ _ A1) as [Wt1 _]. rewrite W in Wt1.
      exists (undo t (rejoined t t1)). split; [eapply run_attempt_unsettled; eauto |].
      rewrite (undo_set_aside improve final restricted declare _ _ _ _ Hb), (undo_set_aside improve final base declare _ _ _ _ Hb1).
      destruct A1 as [(C1 & _) _]. rewrite C1. apply with_cells_alike. auto. }
    inversion V; subst; apply Gen; auto.
  - intros s body k d s1 o s2 Hb IHb Hk IHk N S p1 t V B A.
    inversion S as [| | | | | |b0 k0 Sb Wk Sk]; subst.
    rewrite Wk in Hk. inversion Hk; subst. simpl in N. contradiction.
  - intros s body k t0 s1 Hb IHb N S p1 t V B A.
    inversion S as [| | | | | |b0 k0 Sb Wk Sk]; subst.
    assert (Gen : forall k1, blind (Attempt body k1) ->
                  exists t1, run improve final base declare t (Attempt body k1) (Stops t0) t1 /\ alike (undo s (rejoined s s1)) t1).
    { intros k1 Bk. inversion Bk as [| | | | |b0 k0 Bb Bk0]; subst.
      destruct (IHb I Sb body (set_aside t) (vetoed_same body) Bb (set_aside_alike _ _ A)) as [t1 [Hb1 A1]].
      exists (undo t (rejoined t t1)). split; [eapply run_attempt_stops; eauto |].
      rewrite (undo_set_aside improve final restricted declare _ _ _ _ Hb), (undo_set_aside improve final base declare _ _ _ _ Hb1).
      destruct A1 as [(C1 & _) _]. rewrite C1. apply with_cells_alike. auto. }
    inversion V; subst; apply Gen; auto.
  (* asked *)
  - intros s q o s1 e W Bq t A. destruct (reading_alike s t q o s1 A Bq e) as [t1 [e1 A1]].
    exists t1. split; [apply asked_here; auto | auto].
  - intros s q r s1 n Hr IHr W Bq t A.
    destruct Bq as [_ [_ Oq]]. specialize (Oq q eq_refl). specialize (W q eq_refl).
    assert (Nr : not_refused (Gives r)) by (destruct r as [v|d]; simpl in *; auto).
    assert (n' : find (open t) q = None) by (destruct A as [(_ & _ & _ & O & _) _]; rewrite <- O; auto).
    destruct (IHr Nr Oq t A) as [t1 [Hr1 A1]].
    exists (if refused r then undo t (closed t t1) else closed t t1). split; [apply asked_ruled; auto |].
    destruct r as [v|d]; [simpl; apply closed_alike; auto | simpl in Nr; contradiction].
  - intros s q t0 s1 n Hr IHr W Bq t A.
    destruct Bq as [_ [_ Oq]]. specialize (Oq q eq_refl).
    assert (n' : find (open t) q = None) by (destruct A as [(_ & _ & _ & O & _) _]; rewrite <- O; auto).
    destruct (IHr I Oq t A) as [t1 [Hr1 A1]].
    exists (undo t (closed t t1)). split; [apply asked_ruled_stops; auto |].
    rewrite (undo_closed_rounds improve final restricted declare _ _ _ _ _ Hr), (undo_closed_rounds improve final base declare _ _ _ _ _ Hr1).
    destruct A1 as [(C1 & _) _]. rewrite C1. apply with_cells_alike. auto.
  - intros s q a e W Bq t A. exists t. split; [| auto].
    apply asked_cycle. destruct A as [(_ & _ & _ & O & _) _]. rewrite <- O. auto.
  - intros s q e W Bq t A. specialize (W q eq_refl). simpl in W. contradiction.
  (* rounds *)
  - intros s q a r s1 H IH M N Oq t A.
    assert (Eq : base (sealed_facts final s) q = base (sealed_facts final t) q) by (apply base_ext; apply sealed_alike; auto).
    destruct (IH N (strict_restricted _ _) (base (sealed_facts final t) q) (opened q a t) ltac:(rewrite <- Eq; auto)
                 (blind_base _ _) (opened_alike q a s t A)) as [t1 [H1 A1]].
    exists t1. split; [apply rounds_found; auto | auto].
  - intros s q x v s1 y o s2 H IH J Ne Hr IHr N Oq t A.
    assert (Eq : base (sealed_facts final s) q = base (sealed_facts final t) q) by (apply base_ext; apply sealed_alike; auto).
    destruct (IH I (strict_restricted _ _) (base (sealed_facts final t) q) (opened q (Some x) t) ltac:(rewrite <- Eq; auto)
                 (blind_base _ _) (opened_alike q (Some x) s t A)) as [t1 [H1 A1]].
    destruct (IHr N Oq t A) as [t2 [H2 A2]].
    exists t2. split; [eapply rounds_again; eauto | auto].
  - intros s q a t0 s1 H IH N Oq t A.
    assert (Eq : base (sealed_facts final s) q = base (sealed_facts final t) q) by (apply base_ext; apply sealed_alike; auto).
    destruct (IH I (strict_restricted _ _) (base (sealed_facts final t) q) (opened q a t) ltac:(rewrite <- Eq; auto)
                 (blind_base _ _) (opened_alike q a s t A)) as [t1 [H1 A1]].
    exists t1. split; [apply rounds_stops; auto | auto].
  (* checked *)
  - intros s q a b s1 Ha IHa N Oq t A.
    destruct (IHa (fun _ _ => I) (blind_ruled q Oq) t A) as [t1 [Ha1 A1]].
    exists t1. split; [exact (checked_now improve final base declare t q a b t1 Ha1) | exact A1].
  - intros s q a d s1 Ha IHa N Oq t A. simpl in N. contradiction.
  - intros s q a f s1 Ha IHa N Oq t A.
    destruct (IHa (fun _ _ => I) (blind_ruled q Oq) t A) as [t1 [Ha1 A1]].
    exists (keep t (Pending q a f (scope t) (forces t))). split; [eapply checked_kept; eauto | apply keep_alike; auto].
  - intros s q a s1 Ha IHa N Oq t A.
    destruct (IHa (fun _ _ => I) (blind_ruled q Oq) t A) as [t1 [Ha1 A1]].
    exists t1. split; [exact (checked_bounded improve final base declare t q a t1 Ha1) | exact A1].
  (* wake *)
  - intros s E Bc t A. exists t. split; [apply wake_none | auto].
  - intros s c cs s1 o s2 Hc IHc Hw IHw E Bc t A.
    inversion Bc as [|? ? Oc Bcs]; subst.
    destruct (IHc I Oc (rescope t c) (rescope_alike s t c A)) as [t1 [Hc1 A1]].
    destruct (IHw eq_refl Bcs (restore t t1) (restore_alike _ _ _ _ A A1)) as [t2 [Hw1 A2]].
    exists t2. split; auto. eapply wake_some; eauto.
  - intros s c cs d s1 o s2 Hc IHc Hw IHw E. destruct o as [[v|e]|t0]; simpl in E; discriminate.
Qed.

(* What the language with the restriction does without being refused,
   the base does the same, to a store alike but for the restriction's
   facts and checks. *)
Theorem restriction_only_refuses_design s p o s1 :
  strict p -> blind p -> Forall base_check (waiting s) ->
  run improve final restricted declare s p o s1 -> not_refused o ->
  exists t1, run improve final base declare s p o t1 /\ alike s1 t1.
Proof.
  intros S B W H N. eapply restricted_follows; eauto. split; auto. repeat split; auto.
Qed.

End Restrict.

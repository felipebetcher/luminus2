(* A restriction only refuses.

   Some features exist to refuse programs the base admits: the count of
   uses, the levels. Such a feature is not an extension (Features.v) and
   is not meant to be one. What it must not do is change an answer it
   lets through. A restriction adds vetoes: rules of questions of law
   `Every` (as `Valid`). A veto is any program that answers the unit of
   the question's join, refuses or waits, and leaves the store as it
   found it but for facts the restriction owns (`veto`): it may ask
   questions of the base and of its own, and tell its own facts, as long
   as what it asks of the base tells nothing new of the base. Under
   `Every` the unit changes no joined answer, and where no rule
   contributes the answer is the unit.

   Two things the base must do:
   - be *strict* (`strict`): after a question a rule answers, after a
     body put in force and after a try, a refusal or a wait ends the
     rule with it. A rule may still branch on an answer that is a "no"
     (`Ok false`) and on what the engine reads of the scope;
   - be *blind* to the restriction (`blind`): it neither reads nor tells
     a fact the restriction owns. A rule generic over the language
     cannot name the restriction's facts.

   - `restriction_only_refuses`: what the language with the vetoes
     answers, the language without them answers the same, and the two
     stores differ only in facts the restriction owns (`alike`).

   The proof follows the run with the vetoes and builds the run without
   them, step by step, on a store alike but for the restriction's facts;
   where the vetoes of a question run, they answer what was joined before
   them (`vetoes_settle`). *)
From Stdlib Require Import List Arith Bool.
From Proof Require Import Model Laws Features.
Import ListNotations.
Set Warnings "-notation-for-abbreviation".

Section Restriction.
Variable join : nat -> nat -> option nat.
Variable name_of : nat -> nat.
Variable shape_of : nat -> nat * nat.
Variable law_of : nat -> law.
Variable otherwise : nat -> prog.
Variable combine : nat -> nat -> nat -> option nat.

(* The unit of each question's join under `Every`. *)
Variable unit : nat -> nat.
Hypothesis unit_right : forall n v, combine n v (unit n) = Some v.
Hypothesis every_otherwise : forall q, law_of (name_of q) = Every -> otherwise q = Ret (Ok (unit (name_of q))).

(* The facts the restriction owns. *)
Variable own : nat -> Prop.

Notation rule_of := (rule_of name_of shape_of law_of otherwise combine).
Notation every_chain := (every_chain name_of otherwise combine).
Notation named := (named name_of shape_of).

Definition answered (r : result) := match r with Ok _ => True | _ => False end.

(* Two stores alike but for facts the restriction owns. *)
Definition alike (s t : state) :=
  cells s = cells t /\ scope s = scope t /\ forces s = forces t /\ open s = open t /\
  forall g, ~ own g -> find (facts s) g = find (facts t) g.

Lemma alike_refl s : alike s s.
Proof. repeat split; auto. Qed.

Lemma alike_sym s t : alike s t -> alike t s.
Proof. intros (C & S & F & O & G). repeat split; auto. intros g N. symmetry. auto. Qed.

Lemma alike_trans s t u : alike s t -> alike t u -> alike s u.
Proof.
  intros (C & S & F & O & G) (C' & S' & F' & O' & G'). repeat split; try congruence.
  intros g N. rewrite G, G'; auto.
Qed.

(* -------------------------------------------- strict and blind programs *)

Inductive strict : prog -> Prop :=
  | strict_ret r : strict (Ret r)
  | strict_ruled q k :
      k Wrong = Ret Wrong -> (forall f, k (Waits f) = Ret (Waits f)) -> (forall x, strict (k x)) -> strict (Ask (Ruled q) k)
  | strict_look q k : (forall q', q <> Ruled q') -> (forall x, strict (k x)) -> strict (Ask q k)
  | strict_tell f v k : (forall x, strict (k x)) -> strict (Tell f v k)
  | strict_put p b k :
      strict b -> k Wrong = Ret Wrong -> (forall f, k (Waits f) = Ret (Waits f)) -> (forall x, strict (k x)) -> strict (Put p b k)
  | strict_attempt b k :
      strict b -> k Wrong = Ret Wrong -> (forall f, k (Waits f) = Ret (Waits f)) -> (forall x, strict (k x)) -> strict (Attempt b k).

Inductive blind : prog -> Prop :=
  | blind_ret r : blind (Ret r)
  | blind_ask q k : (forall f, q = Fact f -> ~ own f) -> (forall x, blind (k x)) -> blind (Ask q k)
  | blind_tell f v k : ~ own f -> (forall x, blind (k x)) -> blind (Tell f v k)
  | blind_put p b k : blind b -> (forall x, blind (k x)) -> blind (Put p b k)
  | blind_attempt b k : blind b -> (forall x, blind (k x)) -> blind (Attempt b k).

Lemma strict_bind p k :
  strict p -> k Wrong = Ret Wrong -> (forall f, k (Waits f) = Ret (Waits f)) -> (forall x, strict (k x)) -> strict (bind p k).
Proof.
  intros S W F K. induction S; simpl; auto.
  - apply strict_ruled; [rewrite H; simpl; auto | intros f; rewrite H0; simpl; auto | auto].
  - apply strict_look; auto.
  - apply strict_tell; auto.
  - apply strict_put; [auto | rewrite H; simpl; auto | intros f; rewrite H0; simpl; auto | auto].
  - apply strict_attempt; [auto | rewrite H; simpl; auto | intros f; rewrite H0; simpl; auto | auto].
Qed.

Lemma blind_bind p k : blind p -> (forall x, blind (k x)) -> blind (bind p k).
Proof. intros B K. induction B; simpl; auto; constructor; auto. Qed.

Lemma run_bind rule p k : forall s r s',
  run join rule s (bind p k) r s' -> exists r0 s0, run join rule s p r0 s0 /\ run join rule s0 (k r0) r s'.
Proof.
  induction p as [r0|q c IH|f v c IH|pt b IHb c IH|b IHb c IH]; intros s r s' H; simpl in H.
  - exists r0, s. split; [constructor | auto].
  - inversion H as [|s0 q0 k0 x s1 r2 s2 Ha Hc| | | | |]; subst.
    destruct (IH _ _ _ _ Hc) as [r1 [s3 [A B]]]. exists r1, s3. split; auto. econstructor; eauto.
  - inversion H as [| |s0 f0 v0 k0 s1 r2 s2 e Hc|s0 f0 v0 k0 r2 s2 e Hc| | |]; subst;
      destruct (IH _ _ _ _ Hc) as [r1 [s3 [A B]]]; exists r1, s3; split; auto;
      [eapply run_tell | eapply run_tell_refused]; eauto.
  - inversion H as [| | | |s0 p0 b0 k0 t0 x t1 r2 s2 e Hb Hc|s0 p0 b0 k0 r2 s2 e Hc|]; subst;
      destruct (IH _ _ _ _ Hc) as [r1 [s3 [A B]]]; exists r1, s3; split; auto;
      [eapply run_put | eapply run_put_refused]; eauto.
  - inversion H as [| | | | | |s0 b0 k0 x t1 r2 s2 Hb Hc]; subst.
    destruct (IH _ _ _ _ Hc) as [r1 [s3 [A B]]]. exists r1, s3. split; auto. eapply run_attempt; eauto.
Qed.

(* --------------------------------------------------------------- vetoes *)

Section Vetoes.
Variables L V : list rule.
Notation with_vetoes := (rule_of (L ++ V)).
Notation without := (rule_of L).

Definition veto (r : rule) :=
  law_of (answers r) = Every /\ guard r = None /\
  forall q, strict (body r q) /\
  forall s x s', run join with_vetoes s (body r q) x s' ->
    (x = Ok (unit (answers r)) \/ x = Wrong \/ exists f, x = Waits f) /\ alike s' s.

Hypothesis vetoes : forall r, In r V -> veto r.
Hypothesis strict_base : forall r q, In r L -> strict (body r q).
Hypothesis blind_base : forall r q, In r L -> blind (body r q).
Hypothesis blind_guards : forall r g q, In r L -> guard r = Some g -> ~ own (g q).
Hypothesis strict_otherwise : forall q, strict (otherwise q).
Hypothesis blind_otherwise : forall q, blind (otherwise q).

Definition settled (q : nat) (acc : option nat) := match acc with None => unit (name_of q) | Some v => v end.

Lemma every_chain_nil q acc :
  law_of (name_of q) = Every -> every_chain [] q acc = Ret (Ok (settled q acc)).
Proof. intros L0. destruct acc; simpl; auto. Qed.

Definition naming_vetoes q (b : list rule) := forall r, In r b -> veto r /\ answers r = name_of q.

(* The vetoes of a question, run in turn, answer what was joined before
   them, and touch only facts the restriction owns. *)
Lemma vetoes_settle q b : law_of (name_of q) = Every -> naming_vetoes q b ->
  forall acc s r s', run join with_vetoes s (every_chain b q acc) r s' -> answered r ->
  r = Ok (settled q acc) /\ alike s' s.
Proof.
  intros L0. induction b as [|v b IH]; intros Vb acc s r s' H A.
  - rewrite every_chain_nil in H; auto. inversion H; subst. split; auto. apply alike_refl.
  - destruct (Vb v (or_introl eq_refl)) as [[_ [G B]] E].
    assert (Vb' : naming_vetoes q b) by (intros r0 I; apply Vb; right; auto).
    simpl in H. rewrite G in H. apply run_bind in H. destruct H as [x [sm [Hv Hk]]].
    destruct (proj2 (B q) _ _ _ Hv) as [[X|[X|[f X]]] Am]; subst.
    + rewrite E in Hk. destruct acc as [a|]; simpl in Hk.
      * rewrite unit_right in Hk. destruct (IH Vb' _ _ _ _ Hk A) as [R Al]. split; auto. eapply alike_trans; eauto.
      * destruct (IH Vb' _ _ _ _ Hk A) as [R Al]. split; auto. eapply alike_trans; eauto.
    + inversion Hk; subst. contradiction.
    + inversion Hk; subst. contradiction.
Qed.

(* ------------------------------------- the two languages' rules, related *)

Inductive related : prog -> prog -> Prop :=
  | related_same p : related p p
  | related_vetoes q b acc p :
      law_of (name_of q) = Every -> naming_vetoes q b -> every_chain b q acc = p ->
      related p (Ret (Ok (settled q acc)))
  | related_ask q k2 k1 : (forall x, related (k2 x) (k1 x)) -> related (Ask q k2) (Ask q k1)
  | related_tell f v k2 k1 : (forall x, related (k2 x) (k1 x)) -> related (Tell f v k2) (Tell f v k1)
  | related_put p b k2 k1 : (forall x, related (k2 x) (k1 x)) -> related (Put p b k2) (Put p b k1)
  | related_attempt b k2 k1 : (forall x, related (k2 x) (k1 x)) -> related (Attempt b k2) (Attempt b k1).

Local Hint Constructors related : core.

Lemma related_bind p k2 k1 : (forall x, related (k2 x) (k1 x)) -> related (bind p k2) (bind p k1).
Proof. intros R. induction p; simpl; auto. Qed.

Lemma every_related q a b : law_of (name_of q) = Every -> naming_vetoes q b ->
  forall acc, related (every_chain (a ++ b) q acc) (every_chain a q acc).
Proof.
  intros L0 Vb. induction a as [|r a IH]; intros acc.
  - change ([] ++ b) with b. rewrite every_chain_nil; auto. eapply related_vetoes; eauto.
  - simpl.
    assert (Go : related
      (bind (body r q) (fun x => match x with
        | Ok v => match acc with None => every_chain (a ++ b) q (Some v)
                  | Some a0 => match combine (name_of q) a0 v with Some u => every_chain (a ++ b) q (Some u) | None => Ret Wrong end end
        | e => Ret e end))
      (bind (body r q) (fun x => match x with
        | Ok v => match acc with None => every_chain a q (Some v)
                  | Some a0 => match combine (name_of q) a0 v with Some u => every_chain a q (Some u) | None => Ret Wrong end end
        | e => Ret e end))).
    { apply related_bind. intros [v| |f]; auto. destruct acc as [a0|]; [destruct (combine (name_of q) a0 v)|]; auto. }
    destruct (guard r) as [g|]; [| exact Go].
    apply related_ask. intros [v| |f]; auto.
Qed.

Lemma named_none q : law_of (name_of q) = One -> named V q = [].
Proof.
  intros L0. assert (Vs := vetoes). clear - L0 Vs. induction V as [|r V' IH]; simpl; auto.
  destruct (names_question name_of shape_of r q) eqn:N; [exfalso | apply IH; intros; apply Vs; right; auto].
  unfold names_question in N. apply andb_true_iff in N. destruct N as [E _]. apply Nat.eqb_eq in E.
  destruct (Vs r (or_introl eq_refl)) as [Lr _]. rewrite E, L0 in Lr. discriminate.
Qed.

Lemma dispatch_related q : related (with_vetoes q) (without q).
Proof.
  unfold Features.rule_of. rewrite named_app. destruct (law_of (name_of q)) eqn:Lq.
  - rewrite (named_none q Lq), app_nil_r. constructor.
  - apply every_related; auto. intros r I. unfold Features.named in I. apply filter_In in I. destruct I as [I N].
    unfold names_question in N. apply andb_true_iff in N. destruct N as [E _]. apply Nat.eqb_eq in E. auto.
Qed.

(* --------------------------------------- the engine keeps them strict, blind *)

Lemma strict_rule_of (l : list rule) q :
  (forall r q, In r l -> strict (body r q)) -> strict (rule_of l q).
Proof.
  intros B. assert (Bn : forall r, In r (named l q) -> strict (body r q))
    by (intros r I; unfold Features.named in I; apply filter_In in I; apply B; tauto).
  unfold Features.rule_of. destruct (law_of (name_of q)).
  - assert (Bp : forall r, In r (by_precision (named l q)) -> strict (body r q))
      by (intros; apply Bn, in_by_precision; auto).
    induction (by_precision (named l q)) as [|r rest IH]; simpl; [auto |].
    unfold guarded. destruct (guard r); [| apply Bp; left; auto].
    apply strict_look; [intros q' E; discriminate |].
    intros [v| |f]; [apply Bp; left; auto | apply Bp; left; auto | apply IH; intros; apply Bp; right; auto].
  - generalize (@None nat). induction (named l q) as [|r rest IH]; intros acc; simpl.
    + destruct acc; [constructor | auto].
    + assert (IH' : forall acc, strict (every_chain rest q acc)) by (apply IH; intros; apply Bn; right; auto).
      assert (Go : strict (bind (body r q) (fun x => match x with
        | Ok v => match acc with None => every_chain rest q (Some v)
                  | Some a0 => match combine (name_of q) a0 v with Some u => every_chain rest q (Some u) | None => Ret Wrong end end
        | e => Ret e end))).
      { apply strict_bind; [apply Bn; left; auto | reflexivity | reflexivity |].
        intros [v| |f]; [| constructor | constructor].
        destruct acc as [a0|]; [destruct (combine (name_of q) a0 v)|]; [apply IH' | constructor | apply IH']. }
      destruct (guard r); [| exact Go].
      apply strict_look; [intros q' E; discriminate |]. intros [v| |f]; [exact Go | exact Go | apply IH'].
Qed.

Lemma strict_with_vetoes q : strict (with_vetoes q).
Proof.
  apply strict_rule_of. intros r q0 I. apply in_app_or in I. destruct I as [I|I]; auto. apply (vetoes r I).
Qed.

Lemma blind_without q : blind (without q).
Proof.
  unfold Features.rule_of.
  assert (Bn : forall r, In r (named L q) -> blind (body r q))
    by (intros r I; unfold Features.named in I; apply filter_In in I; apply blind_base; tauto).
  assert (Gn : forall r g, In r (named L q) -> guard r = Some g -> ~ own (g q))
    by (intros r g I; unfold Features.named in I; apply filter_In in I; intros; eapply blind_guards; eauto; tauto).
  destruct (law_of (name_of q)).
  - assert (Bp : forall r, In r (by_precision (named L q)) -> blind (body r q)) by (intros; apply Bn, in_by_precision; auto).
    assert (Gp : forall r g, In r (by_precision (named L q)) -> guard r = Some g -> ~ own (g q))
      by (intros; eapply Gn; eauto; apply in_by_precision; auto).
    induction (by_precision (named L q)) as [|r rest IH]; simpl; [auto |].
    unfold guarded. destruct (guard r) as [g|] eqn:e; [| apply Bp; left; auto].
    apply blind_ask; [intros f E; inversion E; subst; eapply Gp; eauto; left; auto |].
    intros [v| |f]; [apply Bp; left; auto | apply Bp; left; auto |].
    apply IH; intros; [apply Bp | eapply Gp]; eauto; right; auto.
  - generalize (@None nat). induction (named L q) as [|r rest IH]; intros acc; simpl.
    + destruct acc; [constructor | auto].
    + assert (IH' : forall acc, blind (every_chain rest q acc))
        by (apply IH; intros; [apply Bn | eapply Gn]; eauto; right; auto).
      assert (Go : blind (bind (body r q) (fun x => match x with
        | Ok v => match acc with None => every_chain rest q (Some v)
                  | Some a0 => match combine (name_of q) a0 v with Some u => every_chain rest q (Some u) | None => Ret Wrong end end
        | e => Ret e end))).
      { apply blind_bind; [apply Bn; left; auto |].
        intros [v| |f]; [| constructor | constructor].
        destruct acc as [a0|]; [destruct (combine (name_of q) a0 v)|]; [apply IH' | constructor | apply IH']. }
      destruct (guard r) as [g|] eqn:e; [| exact Go].
      apply blind_ask; [intros f E; inversion E; subst; eapply Gn; eauto; left; auto |].
      intros [v| |f]; [exact Go | exact Go | apply IH'].
Qed.

(* ------------------------------------------- alike stores, alike steps *)

Lemma reading_alike s t q x s' :
  alike s t -> (forall f, q = Fact f -> ~ own f) -> reading s q = Some (x, s') ->
  exists t', reading t q = Some (x, t') /\ alike s' t'.
Proof.
  intros A N R. pose proof A as (C & S & F & O & G).
  destruct q; simpl in R |- *; inversion R; subst; eexists; (split; [| eassumption || idtac]).
  - rewrite <- G; auto.
  - rewrite S. reflexivity.
  - unfold entry_reading. rewrite S. reflexivity.
  - unfold entry_reading. rewrite S. reflexivity.
  - unfold entry_reading. rewrite S. reflexivity.
  - rewrite F. reflexivity.
  - rewrite C. reflexivity.
  - unfold with_cells. repeat split; simpl; auto.
Qed.

Lemma tell_alike s t f v s' :
  alike s t -> ~ own f -> tell_fact join s f v = Some s' -> exists t', tell_fact join t f v = Some t' /\ alike s' t'.
Proof.
  intros A N T. pose proof A as (C & S & F & O & G). unfold tell_fact in *. rewrite <- (G f N).
  destruct (find (facts s) f) as [w|]; [destruct (join w v) as [u|]; [destruct (Nat.eqb u w)|]|];
    inversion T; subst; eexists; (split; [reflexivity |]); auto;
    (unfold with_facts; repeat split; simpl; auto; intros g Ng; destruct (Nat.eqb g f); auto).
Qed.

Lemma tell_refused_alike s t f v :
  alike s t -> ~ own f -> tell_fact join s f v = None -> tell_fact join t f v = None.
Proof.
  intros A N T. pose proof A as (C & S & F & O & G). unfold tell_fact in *. rewrite <- (G f N).
  destruct (find (facts s) f) as [w|]; [destruct (join w v) as [u|]; [destruct (Nat.eqb u w)|]|]; auto; discriminate.
Qed.

Lemma enter_alike p s t s0 : alike s t -> enter p s = Some s0 -> exists t0, enter p t = Some t0 /\ alike s0 t0.
Proof.
  intros A E. pose proof A as (C & S & F & O & G).
  destruct p; simpl in E |- *; [| | rewrite <- S; destruct (nth_error (scope s) level) as [[? ? []]|] |];
    inversion E; subst; eexists; (split; [reflexivity |]); repeat split; simpl; try congruence; auto.
Qed.

Lemma enter_refused_alike p s t : alike s t -> enter p s = None -> enter p t = None.
Proof.
  intros A E. pose proof A as (C & S & F & O & G).
  destruct p; simpl in *; try discriminate. rewrite <- S.
  destruct (nth_error (scope s) level) as [[? ? []]|]; auto; discriminate.
Qed.

Lemma restore_alike s t s1 t1 : alike s t -> alike s1 t1 -> alike (restore s s1) (restore t t1).
Proof. intros (C & S & F & O & G) (C' & S' & F' & O' & G'). repeat split; simpl; auto. Qed.

Lemma closed_alike s t s1 t1 : alike s t -> alike s1 t1 -> alike (closed s s1) (closed t t1).
Proof. intros (C & S & F & O & G) (C' & S' & F' & O' & G'). repeat split; simpl; auto. Qed.

Lemma opened_alike q s t : alike s t -> alike (opened q s) (opened q t).
Proof. intros (C & S & F & O & G). repeat split; simpl; auto. congruence. Qed.

Lemma answered_ok r : answered r -> ok r = true.
Proof. destruct r; simpl; tauto. Qed.

(* ---------------------------------------------- a restriction only refuses *)

(* Where the vetoes of a question run, the run without them answers what
   was joined before them, on the same store. *)
Lemma vetoes_case q b acc p s x s' t :
  law_of (name_of q) = Every -> naming_vetoes q b -> every_chain b q acc = p ->
  run join with_vetoes s p x s' -> answered x -> alike s t ->
  exists t', run join without t (Ret (Ok (settled q acc))) x t' /\ alike s' t'.
Proof.
  intros L0 Vb E H N A. subst p. destruct (vetoes_settle q b L0 Vb acc s x s' H N) as [-> Al].
  exists t. split; [constructor | eapply alike_trans; eauto].
Qed.

Theorem answered_alike :
  forall s p2 x s', run join with_vetoes s p2 x s' ->
  run join with_vetoes s p2 x s' -> answered x -> strict p2 ->
  forall p1 t, related p2 p1 -> blind p1 -> alike s t ->
  exists t', run join without t p1 x t' /\ alike s' t'.
Proof.
  apply (run_mut join with_vetoes
    (fun s p2 x s' _ => run join with_vetoes s p2 x s' -> answered x -> strict p2 ->
       forall p1 t, related p2 p1 -> blind p1 -> alike s t -> exists t', run join without t p1 x t' /\ alike s' t')
    (fun s Q x s' _ => (forall q, Q = Ruled q -> answered x) -> (forall f, Q = Fact f -> ~ own f) ->
       forall t, alike s t -> exists t', asked join without t Q x t' /\ alike s' t'));
    [intros s r Hr N S p1 t Rl B A
    |intros s Q k r s1 r2 s2 Ha IHa Hk IHk Hr N S p1 t Rl B A
    |intros s f v k s1 r2 s2 e Hk IHk Hr N S p1 t Rl B A
    |intros s f v k r2 s2 e Hk IHk Hr N S p1 t Rl B A
    |intros s p body k s0 r s1 r2 s2 e Hb IHb Hk IHk Hr N S p1 t Rl B A
    |intros s p body k r2 s2 e Hk IHk Hr N S p1 t Rl B A
    |intros s body k r s1 r2 s2 Hb IHb Hk IHk Hr N S p1 t Rl B A
    |intros s Q r s1 e W Nf t A
    |intros s q r s1 n Hb IHb W Nf t A
    |intros s q i W Nf t A].
  - inversion Rl; subst; [exists t; split; [constructor | auto] | eapply vetoes_case; eauto].
  - assert (Sk : forall x, strict (k x)) by (inversion S; auto).
    assert (W : forall q, Q = Ruled q -> answered r).
    { intros q E. subst. inversion S as [|q0 k0 Wk Fk Sk0|q0 k0 Nq Sk0| | |]; subst.
      - destruct r as [v| |f]; simpl; auto; [rewrite Wk in Hk | rewrite Fk in Hk]; inversion Hk; subst; simpl in N; contradiction.
      - destruct (Nq q eq_refl). }
    assert (Gen : forall k1, (forall x, related (k x) (k1 x)) -> blind (Ask Q k1) ->
                  exists t', run join without t (Ask Q k1) r2 t' /\ alike s2 t').
    { intros k1 Rk Bk. inversion Bk as [|q0 k0 Nf Bk0| | |]; subst.
      destruct (IHa W Nf t A) as [t1 [Ha1 A1]].
      destruct (IHk Hk N (Sk r) (k1 r) t1 (Rk r) (Bk0 r) A1) as [t2 [Hk1 A2]].
      exists t2. split; auto. eapply run_ask; eauto. }
    inversion Rl; subst; [apply Gen; auto | eapply vetoes_case; eauto | apply Gen; auto].
  - assert (Sk : forall x, strict (k x)) by (inversion S; auto).
    assert (Gen : forall k1, (forall x, related (k x) (k1 x)) -> blind (Tell f v k1) ->
                  exists t', run join without t (Tell f v k1) r2 t' /\ alike s2 t').
    { intros k1 Rk Bk. inversion Bk as [| |f0 v0 k0 Nf Bk0| |]; subst.
      destruct (tell_alike s t f v s1 A Nf e) as [t1 [e1 A1]].
      destruct (IHk Hk N (Sk _) (k1 _) t1 (Rk _) (Bk0 _) A1) as [t2 [Hk1 A2]].
      exists t2. split; auto. eapply run_tell; eauto. }
    inversion Rl; subst; [apply Gen; auto | eapply vetoes_case; eauto | apply Gen; auto].
  - assert (Sk : forall x, strict (k x)) by (inversion S; auto).
    assert (Gen : forall k1, (forall x, related (k x) (k1 x)) -> blind (Tell f v k1) ->
                  exists t', run join without t (Tell f v k1) r2 t' /\ alike s2 t').
    { intros k1 Rk Bk. inversion Bk as [| |f0 v0 k0 Nf Bk0| |]; subst.
      destruct (IHk Hk N (Sk _) (k1 _) t (Rk _) (Bk0 _) A) as [t2 [Hk1 A2]].
      exists t2. split; auto. eapply run_tell_refused; eauto. eapply tell_refused_alike; eauto. }
    inversion Rl; subst; [apply Gen; auto | eapply vetoes_case; eauto | apply Gen; auto].
  - inversion S as [| | | |p0 b0 k0 Sb Wk Fk Sk|]; subst.
    assert (Nr : answered r).
    { destruct r as [v| |f]; simpl; auto; [rewrite Wk in Hk | rewrite Fk in Hk]; inversion Hk; subst; simpl in N; contradiction. }
    assert (Gen : forall k1, (forall x, related (k x) (k1 x)) -> blind (Put p body k1) ->
                  exists t', run join without t (Put p body k1) r2 t' /\ alike s2 t').
    { intros k1 Rk Bk. inversion Bk as [| | |p0 b0 k0 Bb Bk0|]; subst.
      destruct (enter_alike p s t s0 A e) as [t0 [e0 A0]].
      destruct (IHb Hb Nr Sb body t0 (related_same body) Bb A0) as [t1 [Hb1 A1]].
      destruct (IHk Hk N (Sk _) (k1 _) (restore t t1) (Rk _) (Bk0 _) (restore_alike _ _ _ _ A A1)) as [t2 [Hk1 A2]].
      exists t2. split; auto. eapply run_put; eauto. }
    inversion Rl; subst; [apply Gen; auto | eapply vetoes_case; eauto | apply Gen; auto].
  - assert (Sk : forall x, strict (k x)) by (inversion S; auto).
    assert (Gen : forall k1, (forall x, related (k x) (k1 x)) -> blind (Put p body k1) ->
                  exists t', run join without t (Put p body k1) r2 t' /\ alike s2 t').
    { intros k1 Rk Bk. inversion Bk as [| | |p0 b0 k0 Bb Bk0|]; subst.
      destruct (IHk Hk N (Sk _) (k1 _) t (Rk _) (Bk0 _) A) as [t2 [Hk1 A2]].
      exists t2. split; auto. eapply run_put_refused; eauto. eapply enter_refused_alike; eauto. }
    inversion Rl; subst; [apply Gen; auto | eapply vetoes_case; eauto | apply Gen; auto].
  - inversion S as [| | | | |b0 k0 Sb Wk Fk Sk]; subst.
    assert (Nr : answered r).
    { destruct r as [v| |f]; simpl; auto; [rewrite Wk in Hk | rewrite Fk in Hk]; inversion Hk; subst; simpl in N; contradiction. }
    assert (Gen : forall k1, (forall x, related (k x) (k1 x)) -> blind (Attempt body k1) ->
                  exists t', run join without t (Attempt body k1) r2 t' /\ alike s2 t').
    { intros k1 Rk Bk. inversion Bk as [| | | |b0 k0 Bb Bk0]; subst.
      destruct (IHb Hb Nr Sb body t (related_same body) Bb A) as [t1 [Hb1 A1]].
      unfold settle in Hk, IHk. rewrite (answered_ok _ Nr) in Hk, IHk.
      destruct (IHk Hk N (Sk _) (k1 _) t1 (Rk _) (Bk0 _) A1) as [t2 [Hk1 A2]].
      exists t2. split; auto. eapply run_attempt; eauto. unfold settle. rewrite (answered_ok _ Nr). auto. }
    inversion Rl; subst; [apply Gen; auto | eapply vetoes_case; eauto | apply Gen; auto].
  - destruct (reading_alike s t Q r s1 A Nf e) as [t1 [e1 A1]]. exists t1. split; auto. apply asked_here. auto.
  - assert (Nr := W q eq_refl).
    destruct (IHb Hb Nr (strict_with_vetoes q) (without q) (opened q t) (dispatch_related q) (blind_without q)
                (opened_alike q s t A)) as [t1 [Hb1 A1]].
    exists (settle t (closed t t1) r). split.
    + apply asked_ruled; auto. destruct A as (_ & _ & _ & O & _). rewrite <- O. auto.
    + unfold settle. rewrite (answered_ok _ Nr). apply closed_alike; auto.
  - destruct (W q eq_refl).
Qed.

(* What the language with the vetoes answers, the language without them
   answers the same, to a store alike but for the restriction's facts. *)
Theorem restriction_only_refuses s p x s' :
  strict p -> blind p -> run join with_vetoes s p x s' -> answered x ->
  exists t', run join without s p x t' /\ alike s' t'.
Proof. intros S B H N. eapply answered_alike; eauto. apply alike_refl. Qed.

End Vetoes.
End Restriction.

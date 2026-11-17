(* A restriction only refuses.

   Some features exist to refuse programs the base admits: the count of
   uses, the levels. Such a feature is not an extension (Features.v) and
   is not meant to be one. What it must not do is change an answer it
   lets through. A restriction here adds vetoes: rules of questions of
   law `Every` (as `Valid`) that answer the unit of the question's join,
   or refuse. Under `Every` the unit changes no joined answer, and where
   no rule contributes the answer is the unit.

   A rule that sees a refusal of a question it asked and goes another
   way would let a veto change the path, and so the answer. A language
   whose rules never do is *strict* (`strict`): after a question a rule
   answers, after a body put in force and after a try, a refusal ends the
   rule with a refusal. A rule may still branch on an answer that is a
   "no" (`Ok false`), and on what the engine reads of the scope.

   - `restriction_only_refuses`: in a strict language, what the language
     with the vetoes answers without refusing, the language without them
     answers the same, to the same state.

   What is assumed: a veto decides by its subject alone and tells
   nothing. A real veto asks questions of the language and tells facts of
   its own (the count asks `Count`; the levels tell `StatementOf`); that
   is not modelled. *)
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
Hypothesis unit_left : forall n v, combine n (unit n) v = Some v.
Hypothesis unit_right : forall n v, combine n v (unit n) = Some v.
Hypothesis every_otherwise : forall q, law_of (name_of q) = Every -> otherwise q = Ret (Ok (unit (name_of q))).

Notation rule_of := (rule_of name_of shape_of law_of otherwise combine).
Notation every_chain := (every_chain name_of otherwise combine).
Notation named := (named name_of shape_of).

(* ---------------------------------------------------------- strictness *)

Inductive strict : prog -> Prop :=
  | strict_ret r : strict (Ret r)
  | strict_ruled q k : k Wrong = Ret Wrong -> (forall x, strict (k x)) -> strict (Ask (Ruled q) k)
  | strict_look q k : (forall q', q <> Ruled q') -> (forall x, strict (k x)) -> strict (Ask q k)
  | strict_tell f v k : (forall x, strict (k x)) -> strict (Tell f v k)
  | strict_put p b k : strict b -> k Wrong = Ret Wrong -> (forall x, strict (k x)) -> strict (Put p b k)
  | strict_attempt b k : strict b -> k Wrong = Ret Wrong -> (forall x, strict (k x)) -> strict (Attempt b k).

Lemma strict_bind p k : strict p -> k Wrong = Ret Wrong -> (forall x, strict (k x)) -> strict (bind p k).
Proof.
  intros S W K. induction S; simpl; auto.
  - apply strict_ruled; [rewrite H; simpl; auto | auto].
  - apply strict_look; auto.
  - apply strict_tell; auto.
  - apply strict_put; [auto | rewrite H; simpl; auto | auto].
  - apply strict_attempt; [auto | rewrite H; simpl; auto | auto].
Qed.

(* --------------------------------------------------------------- vetoes *)

Definition veto (r : rule) :=
  law_of (answers r) = Every /\ guard r = None /\
  forall q, body r q = Ret Wrong \/ body r q = Ret (Ok (unit (answers r))).

Definition settled (q : nat) (acc : option nat) := match acc with None => unit (name_of q) | Some v => v end.

Lemma vetoes_settle q b : law_of (name_of q) = Every ->
  (forall r, In r b -> veto r /\ answers r = name_of q) ->
  forall acc, every_chain b q acc = Ret Wrong \/ every_chain b q acc = Ret (Ok (settled q acc)).
Proof.
  intros L. induction b as [|r b IH]; intros V acc.
  - right. destruct acc; simpl; [auto | apply every_otherwise; auto].
  - destruct (V r (or_introl eq_refl)) as [[_ [G B]] A].
    assert (Vb : forall r', In r' b -> veto r' /\ answers r' = name_of q) by (intros; apply V; right; auto).
    simpl. rewrite G. destruct (B q) as [E|E]; rewrite E; simpl; [left; auto |].
    rewrite A. destruct acc as [a|]; simpl.
    + rewrite unit_right. apply IH; auto.
    + destruct (IH Vb (Some (unit (name_of q)))) as [E'|E']; [left | right]; auto.
Qed.

(* -------------------------------------- one program for another, refused *)

(* The first program is the second, or refuses where the second does not. *)
Inductive refines : prog -> prog -> Prop :=
  | refines_same p : refines p p
  | refines_refuse p : refines (Ret Wrong) p
  | refines_ask q k2 k1 : (forall x, refines (k2 x) (k1 x)) -> refines (Ask q k2) (Ask q k1)
  | refines_tell f v k2 k1 : (forall x, refines (k2 x) (k1 x)) -> refines (Tell f v k2) (Tell f v k1)
  | refines_put p b k2 k1 : (forall x, refines (k2 x) (k1 x)) -> refines (Put p b k2) (Put p b k1)
  | refines_attempt b k2 k1 : (forall x, refines (k2 x) (k1 x)) -> refines (Attempt b k2) (Attempt b k1).

Local Hint Constructors refines : core.

Lemma refines_bind p k2 k1 : (forall x, refines (k2 x) (k1 x)) -> refines (bind p k2) (bind p k1).
Proof. intros R. induction p; simpl; auto; constructor; auto. Qed.

Lemma every_refines q a b : law_of (name_of q) = Every ->
  (forall r, In r b -> veto r /\ answers r = name_of q) ->
  forall acc, refines (every_chain (a ++ b) q acc) (every_chain a q acc).
Proof.
  intros L V. induction a as [|r a IH]; intros acc; simpl.
  - destruct (vetoes_settle q b L V acc) as [E|E]; rewrite E; [constructor |].
    destruct acc; simpl; [constructor | rewrite every_otherwise; auto; constructor].
  - assert (Go : refines
      (bind (body r q) (fun x => match x with
        | Ok v => match acc with None => every_chain (a ++ b) q (Some v)
                  | Some a0 => match combine (name_of q) a0 v with Some u => every_chain (a ++ b) q (Some u) | None => Ret Wrong end end
        | e => Ret e end))
      (bind (body r q) (fun x => match x with
        | Ok v => match acc with None => every_chain a q (Some v)
                  | Some a0 => match combine (name_of q) a0 v with Some u => every_chain a q (Some u) | None => Ret Wrong end end
        | e => Ret e end))).
    { apply refines_bind. intros [v| |f]; [| constructor | constructor].
      destruct acc as [a0|]; [destruct (combine (name_of q) a0 v)|]; [apply IH | constructor | apply IH]. }
    destruct (guard r) as [g|]; [| exact Go].
    apply refines_ask. intros [v| |f]; [exact Go | exact Go | apply IH].
Qed.

Lemma named_vetoes q (V : list rule) :
  (forall r, In r V -> veto r) -> forall r, In r (named V q) -> veto r /\ answers r = name_of q.
Proof.
  intros H r I. unfold Features.named in I. apply filter_In in I. destruct I as [I N].
  unfold names_question in N. apply andb_true_iff in N. destruct N as [E _]. apply Nat.eqb_eq in E. auto.
Qed.

Lemma named_none q (V : list rule) :
  law_of (name_of q) = One -> (forall r, In r V -> veto r) -> named V q = [].
Proof.
  intros L H. induction V as [|r V IH]; simpl; auto.
  destruct (names_question name_of shape_of r q) eqn:N; [exfalso | apply IH; intros; apply H; right; auto].
  unfold names_question in N. apply andb_true_iff in N. destruct N as [E _]. apply Nat.eqb_eq in E.
  destruct (H r (or_introl eq_refl)) as [Lr _]. rewrite E, L in Lr. discriminate.
Qed.

Lemma dispatch_refines L V q :
  (forall r, In r V -> veto r) -> refines (rule_of (L ++ V) q) (rule_of L q).
Proof.
  intros H. unfold Features.rule_of. rewrite named_app. destruct (law_of (name_of q)) eqn:Lq.
  - rewrite (named_none q V Lq H), app_nil_r. constructor.
  - apply every_refines; auto. apply named_vetoes. auto.
Qed.

(* The engine's choice of rule keeps a language strict. *)
Lemma strict_rule_of l q :
  (forall r q, In r l -> strict (body r q)) -> (forall q, strict (otherwise q)) -> strict (rule_of l q).
Proof.
  intros B O. assert (Bn : forall r, In r (named l q) -> strict (body r q))
    by (intros r I; unfold Features.named in I; apply filter_In in I; apply B; tauto).
  unfold Features.rule_of. destruct (law_of (name_of q)).
  - assert (Bp : forall r, In r (by_precision (named l q)) -> strict (body r q))
      by (intros; apply Bn, in_by_precision; auto).
    induction (by_precision (named l q)) as [|r rest IH]; simpl; [auto |].
    unfold guarded. destruct (guard r); [| apply Bp; left; auto].
    apply strict_look; [intros q' E; discriminate |]. intros [v| |f]; [apply Bp; left; auto | apply Bp; left; auto | apply IH; intros; apply Bp; right; auto].
  - generalize (@None nat). induction (named l q) as [|r rest IH]; intros acc; simpl.
    + destruct acc; [constructor | auto].
    + assert (Go : strict (bind (body r q) (fun x => match x with
        | Ok v => match acc with None => every_chain rest q (Some v)
                  | Some a0 => match combine (name_of q) a0 v with Some u => every_chain rest q (Some u) | None => Ret Wrong end end
        | e => Ret e end))).
      { apply strict_bind; [apply Bn; left; auto | reflexivity |].
        intros [v| |f]; [| constructor | constructor].
        destruct acc as [a0|]; [destruct (combine (name_of q) a0 v)|]; [apply IH | constructor | apply IH];
          intros; apply Bn; right; auto. }
      destruct (guard r); [| exact Go].
      apply strict_look; [intros q' E; discriminate |]. intros [v| |f]; [exact Go | exact Go | apply IH; intros; apply Bn; right; auto].
Qed.

(* ---------------------------------------------- a restriction only refuses *)

Section Only.
Variables L V : list rule.
Hypothesis vetoes : forall r, In r V -> veto r.
Hypothesis strict_bodies : forall r q, In r (L ++ V) -> strict (body r q).
Hypothesis strict_otherwise : forall q, strict (otherwise q).

Theorem refused_or_same :
  forall s p2 r s1, run join (rule_of (L ++ V)) s p2 r s1 ->
  r <> Wrong -> strict p2 -> forall p1, refines p2 p1 -> run join (rule_of L) s p1 r s1.
Proof.
  apply (run_mut join (rule_of (L ++ V))
    (fun s p2 r s1 _ => r <> Wrong -> strict p2 -> forall p1, refines p2 p1 -> run join (rule_of L) s p1 r s1)
    (fun s Q r s1 _ => (forall q, Q = Ruled q -> r <> Wrong) -> asked join (rule_of L) s Q r s1));
    [intros s r N S p1 Rf
    |intros s Q k r s1 r2 s2 Ha IHa Hk IHk N S p1 Rf
    |intros s f v k s1 r2 s2 e Hk IHk N S p1 Rf
    |intros s f v k r2 s2 e Hk IHk N S p1 Rf
    |intros s p body k s0 r s1 r2 s2 e Hb IHb Hk IHk N S p1 Rf
    |intros s p body k r2 s2 e Hk IHk N S p1 Rf
    |intros s body k r s1 r2 s2 Hb IHb Hk IHk N S p1 Rf
    |intros s Q r s1 e W
    |intros s q r s1 n Hb IHb W
    |intros s q i W].
  - inversion Rf; subst; [constructor | contradiction].
  - assert (Sk : forall x, strict (k x)) by (inversion S; auto).
    assert (W : forall q, Q = Ruled q -> r <> Wrong).
    { intros q E R. subst. inversion S as [|q0 k0 Wk|q0 k0 Nq| | |]; subst.
      - rewrite Wk in Hk. inversion Hk; subst. contradiction.
      - destruct (Nq q eq_refl). }
    assert (Ha1 := IHa W).
    inversion Rf; subst; eapply run_ask; eauto.
  - assert (Sk : forall x, strict (k x)) by (inversion S; auto).
    inversion Rf; subst; eapply run_tell; eauto.
  - assert (Sk : forall x, strict (k x)) by (inversion S; auto).
    inversion Rf; subst; eapply run_tell_refused; eauto.
  - inversion S as [| | | |p0 b0 k0 Sb Wk Sk|]; subst.
    assert (Nr : r <> Wrong) by (intros E; subst; rewrite Wk in Hk; inversion Hk; subst; contradiction).
    assert (Hb1 := IHb Nr Sb body (refines_same body)).
    inversion Rf; subst; eapply run_put; eauto.
  - assert (Sk : forall x, strict (k x)) by (inversion S; auto).
    inversion Rf; subst; eapply run_put_refused; eauto.
  - inversion S as [| | | | |b0 k0 Sb Wk Sk]; subst.
    assert (Nr : r <> Wrong) by (intros E; subst; rewrite Wk in Hk; inversion Hk; subst; contradiction).
    assert (Hb1 := IHb Nr Sb body (refines_same body)).
    inversion Rf; subst; eapply run_attempt; eauto.
  - apply asked_here. auto.
  - apply asked_ruled; auto. apply IHb; [apply (W q eq_refl) | | apply dispatch_refines; auto].
    apply strict_rule_of; auto; intros r0 q0 I; apply strict_bodies; apply in_or_app; auto.
  - destruct (W q eq_refl). auto.
Qed.

(* What the language with the vetoes lets through, it gives as the
   language without them gives it. *)
Theorem restriction_only_refuses s p r s1 :
  strict p -> run join (rule_of (L ++ V)) s p r s1 -> r <> Wrong -> run join (rule_of L) s p r s1.
Proof. intros S H N. eapply refused_or_same; eauto. Qed.

End Only.

End Restriction.

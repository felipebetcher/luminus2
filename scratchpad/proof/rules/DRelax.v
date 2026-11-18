(* A relaxation only admits, over the design.

   Relaxation.v, carried over Design.v's run, with its checks kept and
   woken and its rounds. A relaxed language's rule for a question is the
   base's, but that where the base's refuses, it may do anything
   (`relaxes`). A strict program ends with a refusal it meets: after a
   question a rule answers, a tell, a check, a body put in force, a try.
   A wait or a bound needs no condition: Design.v makes them stops that
   no rule sees.

   - `relaxation_only_admits_design`: where the base's rules are strict,
     a run of the base that is not refused is a run of the relaxed
     language, with the same outcome and store. *)
From Stdlib Require Import List Arith.
From Proof Require Import Design DCore.
Import ListNotations.

(* An outcome that is not a refusal: an answer, a wait or a bound. *)
Definition not_refused (o : outcome) := match o with Gives (Refused _) => False | _ => True end.

Inductive strict : prog -> Prop :=
  | strict_ret r : strict (Ret r)
  | strict_ruled q k : (forall d, k (Refused d) = Ret (Refused d)) -> (forall x, strict (k x)) -> strict (Ask (Ruled q) k)
  | strict_look q k : (forall q', q <> Ruled q') -> (forall x, strict (k x)) -> strict (Ask q k)
  | strict_tell f v k : (forall d, k (Refused d) = Ret (Refused d)) -> (forall x, strict (k x)) -> strict (Tell f v k)
  | strict_check q a k : (forall d, k (Refused d) = Ret (Refused d)) -> (forall x, strict (k x)) -> strict (Check q a k)
  | strict_put p b k : strict b -> (forall d, k (Refused d) = Ret (Refused d)) -> (forall x, strict (k x)) -> strict (Put p b k)
  | strict_attempt b k : strict b -> (forall d, k (Refused d) = Ret (Refused d)) -> (forall x, strict (k x)) -> strict (Attempt b k).

Inductive relaxes : prog -> prog -> Prop :=
  | relaxes_same p : relaxes p p
  | relaxes_where_refused p d : relaxes p (Ret (Refused d))
  | relaxes_ask q k2 k1 : (forall x, relaxes (k2 x) (k1 x)) -> relaxes (Ask q k2) (Ask q k1)
  | relaxes_tell f v k2 k1 : (forall x, relaxes (k2 x) (k1 x)) -> relaxes (Tell f v k2) (Tell f v k1)
  | relaxes_check q a k2 k1 : (forall x, relaxes (k2 x) (k1 x)) -> relaxes (Check q a k2) (Check q a k1)
  | relaxes_put p b k2 k1 : (forall x, relaxes (k2 x) (k1 x)) -> relaxes (Put p b k2) (Put p b k1)
  | relaxes_attempt b k2 k1 : (forall x, relaxes (k2 x) (k1 x)) -> relaxes (Attempt b k2) (Attempt b k1).

Local Hint Constructors relaxes : core.

Lemma strict_next k (W : forall d, k (Refused d) = Ret (Refused d)) improve final rule declare s r o s1 :
  run improve final rule declare s (k r) o s1 -> not_refused o -> match r with Refused _ => False | Ok _ => True end.
Proof. intros H N. destruct r as [v|d]; auto. rewrite W in H. inversion H; subst. simpl in N. auto. Qed.

Section Relax.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variables base relaxed : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.
Hypothesis strict_base : forall g q, strict (base g q).
Hypothesis relaxed_rules : forall g q, relaxes (relaxed g q) (base g q).

Local Abbreviation run2 := (run improve final relaxed declare).

Theorem relaxed_follows_design :
  forall s p1 o s1, run improve final base declare s p1 o s1 ->
  not_refused o -> strict p1 -> forall p2, relaxes p2 p1 -> run2 s p2 o s1.
Proof.
  apply (run_ind5 improve final base declare
    (fun s p1 o s1 _ => not_refused o -> strict p1 -> forall p2, relaxes p2 p1 -> run2 s p2 o s1)
    (fun s q o s1 _ => (forall x, q = Ruled x -> not_refused o) -> asked improve final relaxed declare s q o s1)
    (fun s q a o s1 _ => not_refused o -> rounds improve final relaxed declare s q a o s1)
    (fun s q a o s1 _ => not_refused o -> checked improve final relaxed declare s q a o s1)
    (fun s cs o s1 _ => o = Gives (Ok 0) -> wake improve final relaxed declare s cs o s1)).
  - intros s r N S p2 Rl. inversion Rl; subst; [constructor | simpl in N; contradiction].
  - intros s q k r s1 o s2 Ha IHa Hk IHk N S p2 Rl.
    assert (Sk : forall x, strict (k x)) by (inversion S; auto).
    assert (W : forall x, q = Ruled x -> not_refused (Gives r)).
    { intros x E. subst. inversion S as [|q0 k0 Wk Sk0|q0 k0 Nq Sk0| | | |]; subst.
      - pose proof (strict_next k Wk _ _ _ _ _ _ _ _ Hk N) as T. destruct r; simpl in *; auto.
      - destruct (Nq x eq_refl). }
    inversion Rl; subst; eapply run_ask; eauto.
  - intros s q k t0 s1 Ha IHa N S p2 Rl.
    inversion Rl; subst; eapply run_ask_stops; apply IHa; intros; simpl; auto.
  - intros s f v k s1 s2 o s3 e Hw IHw Hk IHk N S p2 Rl.
    assert (Sk : forall x, strict (k x)) by (inversion S; auto).
    inversion Rl; subst; eapply run_tell; eauto; apply IHw; reflexivity.
  - intros s f v k s1 r s2 o s3 e Hw IHw Rf Hk IHk N S p2 Rl.
    inversion S as [| | |f0 v0 k0 Wk Sk| | |]; subst.
    destruct r as [x|d]; [discriminate |]. rewrite Wk in Hk. inversion Hk; subst. simpl in N. contradiction.
  - intros s f v k o s2 e Hk IHk N S p2 Rl.
    inversion S as [| | |f0 v0 k0 Wk Sk| | |]; subst.
    rewrite Wk in Hk. inversion Hk; subst. simpl in N. contradiction.
  - intros s q a k s1 o s2 Hc IHc Hk IHk N S p2 Rl.
    assert (Sk : forall x, strict (k x)) by (inversion S; auto).
    inversion Rl; subst; eapply run_check; eauto; apply IHc; simpl; auto.
  - intros s q a k r s1 o s2 Hc IHc Rf Hk IHk N S p2 Rl.
    inversion S as [| | | |q0 a0 k0 Wk Sk| |]; subst.
    destruct r as [x|d]; [discriminate |]. rewrite Wk in Hk. inversion Hk; subst. simpl in N. contradiction.
  - intros s q a k t0 s1 Hc IHc N S p2 Rl.
    inversion Rl; subst; eapply run_check_stops; apply IHc; simpl; auto.
  - intros s p body k s0 r s1 o s2 e Hb IHb Hk IHk N S p2 Rl.
    inversion S as [| | | | |p0 b0 k0 Sb Wk Sk|]; subst.
    pose proof (strict_next k Wk _ _ _ _ _ _ _ _ Hk N) as T.
    assert (Nr : not_refused (Gives r)) by (destruct r; simpl in *; auto).
    inversion Rl; subst; (eapply run_put; [eauto | apply IHb; auto | apply IHk; auto]).
  - intros s p body k s0 t0 s1 e Hb IHb N S p2 Rl.
    inversion S as [| | | | |p0 b0 k0 Sb Wk Sk|]; subst.
    inversion Rl; subst; (eapply run_put_stops; [eauto | apply IHb; simpl; auto]).
  - intros s p body k o s2 e Hk IHk N S p2 Rl.
    inversion S as [| | | | |p0 b0 k0 Sb Wk Sk|]; subst.
    rewrite Wk in Hk. inversion Hk; subst. simpl in N. contradiction.
  - intros s body k v s1 s2 o s3 Hb IHb W Hw IHw Hk IHk N S p2 Rl.
    inversion S as [| | | | | |b0 k0 Sb Wk Sk]; subst.
    inversion Rl; subst; (eapply run_attempt_ok; [apply IHb; simpl; auto | exact W | apply IHw; reflexivity | apply IHk; auto]).
  - intros s body k v s1 d s2 o s3 Hb IHb W Hw IHw Hk IHk N S p2 Rl.
    inversion S as [| | | | | |b0 k0 Sb Wk Sk]; subst.
    rewrite Wk in Hk. inversion Hk; subst. simpl in N. contradiction.
  - intros s body k v s1 c cs Hb IHb W N S p2 Rl.
    inversion S as [| | | | | |b0 k0 Sb Wk Sk]; subst.
    inversion Rl; subst; (eapply run_attempt_unsettled; [apply IHb; simpl; auto | exact W]).
  - intros s body k d s1 o s2 Hb IHb Hk IHk N S p2 Rl.
    inversion S as [| | | | | |b0 k0 Sb Wk Sk]; subst.
    rewrite Wk in Hk. inversion Hk; subst. simpl in N. contradiction.
  - intros s body k t0 s1 Hb IHb N S p2 Rl.
    inversion S as [| | | | | |b0 k0 Sb Wk Sk]; subst.
    inversion Rl; subst; (eapply run_attempt_stops; apply IHb; simpl; auto).
  - intros s q o s1 e W. apply asked_here. auto.
  - intros s q r s1 n Hr IHr W.
    assert (Nr : not_refused (Gives r)).
    { specialize (W q eq_refl). destruct r as [v|d]; simpl in *; auto. }
    apply asked_ruled; auto.
  - intros s q t0 s1 n Hr IHr W. apply asked_ruled_stops; auto. apply IHr. simpl. auto.
  - intros s q a e W. apply asked_cycle. auto.
  - intros s q e W. apply asked_cycle_refused. auto.
  - intros s q a r s1 H IH M N. apply rounds_found; auto.
  - intros s q x v s1 y o s2 H IH J Ne Hr IHr N. eapply rounds_again; eauto. apply IH; simpl; auto.
  - intros s q a t0 s1 H IH N. apply rounds_stops. apply IH; simpl; auto.
  - intros s q a b s1 Ha IHa N. apply checked_now. apply IHa. intros. simpl. auto.
  - intros s q a d s1 Ha IHa N. simpl in N. contradiction.
  - intros s q a f s1 Ha IHa N. eapply checked_kept. apply IHa. intros. simpl. auto.
  - intros s q a s1 Ha IHa N. apply checked_bounded. apply IHa. intros. simpl. auto.
  - intros s N. apply wake_none.
  - intros s c cs s1 o s2 Hc IHc Hw IHw N. eapply wake_some; [apply IHc; simpl; auto | apply IHw; auto].
  - intros s c cs d s1 o s2 Hc IHc Hw IHw N. destruct o as [[v|e]|t0]; simpl in N; discriminate.
Qed.

(* What the base does without being refused, the relaxed language does
   the same, to the same store. *)
Theorem relaxation_only_admits_design s p o s1 :
  strict p -> run improve final base declare s p o s1 -> not_refused o -> run2 s p o s1.
Proof. intros S H N. eapply relaxed_follows_design; eauto. Qed.

End Relax.

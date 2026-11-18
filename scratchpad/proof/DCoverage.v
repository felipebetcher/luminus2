(* Coverage over the design: the readings decide. Two states with the
   same answer for every fact, and the same cells, scope, contexts in
   force, questions open, checks kept and frame, behave alike under every
   program, under every rule. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore DSimulate.
Import ListNotations.

Definition alike (s t : state) :=
  (forall f, find (facts s) f = find (facts t) f) /\ place s = place t /\ scope s = scope t /\
  forces s = forces t /\ open s = open t /\ waiting s = waiting t /\ mark s = mark t.

Lemma only_all p : only (fun _ => True) p.
Proof. induction p; constructor; auto. Qed.

Section Coverage.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Ltac alike_split := split; [|split; [|split; [|split; [|split; [|split]]]]].
Ltac alike_destruct A := let Ff := fresh "Ff" in let Fc := fresh "Fc" in let Fs := fresh "Fs" in let Fx := fresh "Fx" in
  let Fo := fresh "Fo" in let Fw := fresh "Fw" in let Fm := fresh "Fm" in destruct A as [Ff [Fc [Fs [Fx [Fo [Fw Fm]]]]]].

Lemma made_inside_alike s t f : alike s t -> made_inside s f = made_inside t f.
Proof. intros [_ [_ [_ [_ [Fo [_ Fm]]]]]]. unfold made_inside, maker. rewrite Fo, Fm. reflexivity. Qed.

Lemma waits_outside_alike s t l : alike s t -> waits_outside s l = waits_outside t l.
Proof.
  intros A. induction l as [|c l IH]; simpl; auto.
  destruct (on c); auto. rewrite (made_inside_alike s t _ A), IH. auto.
Qed.

Theorem readings_decide s p o s1 t :
  run improve final cells_of rule declare s p o s1 -> alike s t ->
  exists t1, run improve final cells_of rule declare t p o t1 /\ alike s1 t1.
Proof.
  intros H A.
  destruct (simulate improve final cells_of rule declare (fun _ => True) (fun q => only_all _) alike eq eq
    (fun o => eq_refl) (fun o o' e _ => eq_sym e) (fun a b p o' e => ex_intro _ p (eq_sym e))) with (s := s) (p := p) (o := o) (s1 := s1) (t := t)
    as [o' [t1 [R1 [E1 A1]]]]; subst; eauto using only_all.
  - intros a b x y Ab. alike_destruct Ab. rewrite Fc. reflexivity.
  - intros a b q o0 a1 Ab _ e. alike_destruct Ab.
    destruct q; simpl in e; try discriminate; inversion e; subst; clear e; simpl;
      unfold entry, maker; rewrite ?Ff, ?Fc, ?Fs, ?Fx, ?Fo; eexists; (split; [reflexivity |]);
      unfold with_place; alike_split; simpl; auto.
  - intros a b f0 v Ab _. pose proof Ab as Ab'. alike_destruct Ab. unfold told. rewrite (made_inside_alike _ _ f0 Ab').
    destruct (made_inside b f0 && holds_no_hole cells_of f0 v)%bool; auto.
    set (f := fact_code f0) in *. unfold tell_fact. rewrite Ff.
    destruct (find (facts b) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|];
      simpl; auto; alike_split; simpl; auto; intros g; destruct (Nat.eqb g f); auto.
  - intros a b p0 Ab _. alike_destruct Ab. destruct p0; simpl; rewrite ?Fs;
      [| | destruct (nth_error (scope b) level) as [[? ? []]|] |]; auto;
      unfold with_scope; alike_split; simpl; auto; congruence.
  - intros a b a1 b1 Ab Ab1. alike_destruct Ab. alike_destruct Ab1. unfold restore. alike_split; simpl; auto.
  - intros a b a1 b1 Ab Ab1. alike_destruct Ab. alike_destruct Ab1. unfold back. alike_split; simpl; auto.
  - intros a b a1 b1 Ab Ab1. alike_destruct Ab. alike_destruct Ab1. unfold with_place. alike_split; simpl; auto.
  - intros a b q us Ab _. alike_destruct Ab. rewrite Fs. auto.
  - intros a b v Ab. alike_destruct Ab. unfold viewed. alike_split; simpl; auto.
  - intros a b q us v Ab _ _. alike_destruct Ab. rewrite Fo. auto.
  - intros a b k x Ab _. alike_destruct Ab. unfold opened. alike_split; simpl; auto; congruence.
  - intros a b a1 b1 Ab Ab1. alike_destruct Ab. alike_destruct Ab1. unfold closed. alike_split; simpl; auto; congruence.
  - intros a b q us x f Ab _. alike_destruct Ab. unfold keep, with_place. rewrite Fs, Fx, Fo, Fc. alike_split; simpl; auto; congruence.
  - intros a b a1 b1 k Ab Ab1. alike_destruct Ab. alike_destruct Ab1. rewrite Fc, Fo, Fw0. auto.
  - intros a b f Ab. alike_destruct Ab. unfold woken. rewrite Fw. apply Forall2_same.
  - intros a b Ab. alike_destruct Ab. rewrite Fw. apply Forall2_same.
  - intros a b c c' Ab E. subst. alike_destruct Ab. unfold still_kept. rewrite Fw. auto.
  - intros a b c c' Ab E. subst. alike_destruct Ab.
    split; [| split; [auto | split; [auto | split; [auto | exact Logic.I]]]].
    unfold rescope. rewrite Fw. alike_split; simpl; auto.
  - intros a b c c' Ab E. subst. alike_destruct Ab. unfold readied. rewrite Fw. alike_split; simpl; auto.
  - intros a b Ab. alike_destruct Ab. unfold staged. rewrite Fo. auto.
  - intros a b Ab. alike_destruct Ab. unfold framed. alike_split; simpl; auto; congruence.
  - intros a b a1 b1 Ab Ab1. alike_destruct Ab. alike_destruct Ab1. unfold rejoined. alike_split; simpl; auto; congruence.
  - intros a b a1 b1 Ab Ab1. alike_destruct Ab. alike_destruct Ab1.
    unfold committed, staged. rewrite Fo, Fw.
    replace (filter _ (waiting b)) with
      (filter (fun c => match on c with
                        | Some f => negb (Nat.eqb (code (find (facts b1) f)) (code (find (facts b) f)))
                        | None => false end) (waiting b))
      by (apply filter_ext; intros c; destruct (on c) as [f|]; [rewrite Ff, Ff0 |]; reflexivity).
    destruct (match open b with _ => _ end); apply Forall2_same.
  - intros a b Ab. pose proof Ab as Ab'. alike_destruct Ab. unfold blocked. rewrite (waits_outside_alike _ _ _ Ab'), Fw. auto.
  - intros a b Ab. pose proof Ab as Ab'. alike_destruct Ab. rewrite (waits_outside_alike _ _ _ Ab'), Fw. auto.
  - intros a b Ab. alike_destruct Ab. rewrite Fw. destruct (next_item declare (waiting b)); auto.
Qed.

End Coverage.

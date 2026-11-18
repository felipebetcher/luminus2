(* Reuse with records, over the design.

   A record is a set of items: facts, entries of the scope at a level,
   contexts in force, the count of cells, questions open; with the depth
   where the answer was found. A program whose every reading and tell is
   at an item of the record (an entry at a level the answer opened itself
   needs none) gives the same outcome on every state that agrees with the
   record. Guards read final facts while a rule is chosen; the record
   holds what they see. Which items a record must hold, and that no fewer
   will do, is `record_is_forced` and `cutoff_is_forced`; that one check
   reads each, `check_reads_every_item`. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore DSimulate DNeeded DCutoff.
Import ListNotations.

Inductive item := IFact (f : nat) | IEntry (level : nat) | IForce (slot : nat) | ICells | IOpen (q : nat).

Section Reuse.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable rule : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.
Hypothesis rule_ext : forall g g' q, (forall f, g f = g' f) -> rule g q = rule g' q.
Variable record : item -> Prop.
Variable depth0 : nat.

Definition level_read l := depth0 <= l \/ record (IEntry l).

Definition recorded (st : step) : Prop :=
  match st with
  | SAsk (AtLeast f _) | SAsk (Final f) | STell f _ => record (IFact (fact_code f))
  | SAsk (TypeAt l) | SAsk (ValueAt l) | SAsk (KnownAt l) | SPut (Refine l _) => level_read l
  | SAsk (InForce c) => record (IForce c)
  | SAsk (NewCell _) => record ICells
  | SAsk (Ruled q us) | SCheck q us => record (IOpen q) /\ Forall level_read us
  | _ => True
  end.

Definition inforce_of (x : list (nat * option nat)) c := match find x c with Some o => o | None => None end.

Definition scope_agrees (a b : list binding) :=
  length a = length b /\ forall l, level_read l -> nth_error a l = nth_error b l.

Definition pending_agrees (c c' : pending) :=
  of_question c = of_question c' /\ told_answer c = told_answer c' /\ on c = on c' /\
  scope_agrees (at_scope c) (at_scope c') /\
  (forall k, record (IForce k) -> inforce_of (at_forces c) k = inforce_of (at_forces c') k) /\
  at_open c = at_open c' /\ of_uses c = of_uses c' /\ Forall level_read (of_uses c) /\
  (record ICells -> at_place c = at_place c').

Definition agrees (s t : state) :=
  (forall f, record (IFact f) -> find (facts s) f = find (facts t) f) /\
  (forall f, sealed_facts final s f = sealed_facts final t f) /\
  (record ICells -> place s = place t /\ maker s = maker t) /\ scope_agrees (scope s) (scope t) /\
  (forall c, record (IForce c) -> inforce_of (forces s) c = inforce_of (forces t) c) /\
  open s = open t /\
  Forall2 pending_agrees (waiting s) (waiting t).

Lemma Forall2_firstn' {A B} (F : A -> B -> Prop) n l m : Forall2 F l m -> Forall2 F (firstn n l) (firstn n m).
Proof. intros H. revert n. induction H; intros [|n]; simpl; constructor; auto. Qed.

Lemma agrees_filter f l m :
  Forall2 pending_agrees l m ->
  Forall2 pending_agrees (filter (fun c => Nat.eqb (on c) f) l) (filter (fun c => Nat.eqb (on c) f) m).
Proof.
  induction 1 as [|c c' l m P _ IH]; simpl; auto.
  pose proof P as [_ [_ [O _]]]. rewrite O. destruct (Nat.eqb (on c') f); auto.
Qed.

Lemma agrees_remove c c' l m :
  pending_agrees c c' -> Forall2 pending_agrees l m -> Forall2 pending_agrees (remove_one c l) (remove_one c' m).
Proof.
  intros [Q [T [O _]]]. induction 1 as [|a a' l m P F IH]; simpl; auto.
  pose proof P as [Q' [T' [O' _]]]. rewrite Q, T, O, Q', T', O'. destruct (andb _ _); auto.
Qed.

Lemma agrees_in c l m : Forall2 pending_agrees l m -> In c l -> exists c', In c' m /\ pending_agrees c c'.
Proof.
  induction 1 as [|a a' l m P _ IH]; simpl; [tauto |]. intros [e|i]; [subst; eauto |].
  destruct (IH i) as [c' [I' P']]. eauto.
Qed.

Lemma sealed_after_tell s f v s1 f' :
  tell_fact improve s f v = Some s1 -> f' <> f -> sealed_facts final s1 f' = sealed_facts final s f'.
Proof.
  unfold tell_fact, sealed_facts. intros e N.
  destruct (find (facts s) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|];
    inversion e; subst; simpl; auto; apply Nat.eqb_neq in N; rewrite N; auto.
Qed.

Lemma find_after_tell s f v s1 f' :
  tell_fact improve s f v = Some s1 -> f' <> f -> find (facts s1) f' = find (facts s) f'.
Proof.
  unfold tell_fact. intros e N.
  destruct (find (facts s) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|];
    inversion e; subst; simpl; auto; apply Nat.eqb_neq in N; rewrite N; auto.
Qed.

Lemma nth_set_here {A} (l : list A) i x y : nth_error l i = Some x -> nth_error (set_nth l i y) i = Some y.
Proof. revert i. induction l; intros [|i] e; simpl in *; try discriminate; auto. Qed.

Ltac ag := split; [|split; [|split; [|split; [|split; [|split]]]]].

Hypothesis frame_recorded : forall q, record (IOpen q).

(* A question names the same view on two scopes that agree at the levels
   it uses. *)
Lemma view_agrees a b us : (forall l, In l us -> nth_error a l = nth_error b l) -> view_of a us = view_of b us.
Proof.
  induction us as [|l us IH]; simpl; intros E; auto.
  rewrite (E l (or_introl eq_refl)), IH; auto.
Qed.

Theorem reuse_is_sound s p o s1 t :
  (forall g q, only recorded (rule g q)) -> only recorded p ->
  agrees s t -> run improve final rule declare s p o s1 -> exists t1, run improve final rule declare t p o t1.
Proof.
  intros Ru O A H.
  destruct (simulate improve final rule declare recorded Ru agrees pending_agrees) with (s := s) (p := p) (o := o) (s1 := s1) (t := t)
    as [t1 [H1 _]]; eauto.
  - intros a b q o0 a1 Ag P e. pose proof Ag as [Ff [Fg [Fc [[Fl Fs] [Fx [Fo Fw]]]]]].
    destruct q; simpl in e; try discriminate; inversion e; subst; clear e; simpl in P.
    + exists b. simpl. rewrite (Ff (fact_code f) P). auto.
    + exists b. simpl. rewrite (Ff (fact_code f) P). auto.
    + exists b. simpl. rewrite Fl. auto.
    + exists b. simpl. unfold entry. rewrite (Fs level P). auto.
    + exists b. simpl. unfold entry. rewrite (Fs level P). auto.
    + exists b. simpl. unfold entry. rewrite (Fs level P). auto.
    + exists b. simpl. specialize (Fx slot P). unfold inforce_of in Fx.
      split; auto. f_equal. f_equal. f_equal.
      destruct (find (forces a1) slot) as [[]|], (find (forces b) slot) as [[]|]; simpl in *; subst; congruence.
    + destruct (Fc P) as [C M]. exists (with_place b (advance (place b))). simpl. rewrite C, M. split; auto.
      unfold agrees, with_place, maker in *; simpl. ag; auto. exact (conj Fl Fs).
  - intros a b f v [_ [_ [_ [_ [_ [Fo _]]]]]] _. unfold may_tell, maker. rewrite Fo. auto.
  - intros a b f0 v Ag P. set (f := fact_code f0) in *. pose proof Ag as [Ff [Fg [Fc [Fsc [Fx [Fo Fw]]]]]]. simpl in P.
    pose proof (Ff f P) as E.
    destruct (tell_fact improve a f v) as [a1|] eqn:ea, (tell_fact improve b f v) as [b1|] eqn:eb; auto.
    + assert (S1 : find (facts a1) f = find (facts b1) f).
      { revert ea eb. unfold tell_fact. rewrite E. intros ea eb.
        destruct (find (facts b) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|];
          inversion ea; inversion eb; subst; simpl; rewrite ?Nat.eqb_refl; try congruence; auto. }
      destruct (tell_frame improve a f v a1 ea) as [[x1 [x2 x3]] x4], (tell_frame improve b f v b1 eb) as [[y1 [y2 y3]] y4].
      unfold agrees. ag.
      * intros f' R'. destruct (Nat.eq_dec f' f); [subst; auto |].
        rewrite (find_after_tell _ _ _ _ _ ea), (find_after_tell _ _ _ _ _ eb); auto.
      * intros f'. destruct (Nat.eq_dec f' f); [subst; unfold sealed_facts; rewrite S1; auto |].
        rewrite (sealed_after_tell _ _ _ _ _ ea), (sealed_after_tell _ _ _ _ _ eb); auto.
      * intros C. revert ea eb. unfold tell_fact. intros ea eb.
        destruct (find (facts a) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|];
          inversion ea; subst; destruct (find (facts b) f) as [w'|]; try (destruct (improve f w' v) as [u'|]; [destruct (Nat.eqb u' w')|]);
          inversion eb; subst; simpl; auto.
      * rewrite x1, y1. auto.
      * intros c R'. unfold inforce_of. rewrite x2, y2. apply Fx. auto.
      * rewrite x3, y3. exact Fo.
      * rewrite x4, y4. auto.
    + exfalso. revert ea eb. unfold tell_fact. rewrite E. intros ea eb.
      destruct (find (facts b) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|]; congruence.
    + exfalso. revert ea eb. unfold tell_fact. rewrite E. intros ea eb.
      destruct (find (facts b) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|]; congruence.
  - intros a b p0 Ag P. pose proof Ag as [Ff [Fg [Fc [[Fl Fs] [Fx [Fo Fw]]]]]].
    destruct p0; simpl in *.
    + unfold agrees, with_scope; simpl. ag; auto. unfold scope_agrees. rewrite !length_app. simpl. split; [lia |].
      intros l R'. destruct (Nat.lt_ge_cases l (length (scope a))).
      * rewrite !nth_error_app1 by lia. auto.
      * rewrite !nth_error_app2 by lia. rewrite Fl. auto.
    + unfold agrees, with_scope; simpl. ag; auto. unfold scope_agrees. rewrite !length_app. simpl. split; [lia |].
      intros l R'. destruct (Nat.lt_ge_cases l (length (scope a))).
      * rewrite !nth_error_app1 by lia. auto.
      * rewrite !nth_error_app2 by lia. rewrite Fl. auto.
    + pose proof (Fs level P) as Eb. rewrite <- Eb. destruct (nth_error (scope a) level) as [[t' d []]|] eqn:n; auto.
      unfold agrees, with_scope; simpl. ag; auto. unfold scope_agrees. rewrite !length_set_nth. split; [auto |].
      intros l R'. destruct (Nat.eq_dec l level); [subst |].
      * rewrite (nth_set_here _ _ _ _ n), (nth_set_here _ _ (Binding t' d None)); auto; congruence.
      * rewrite !nth_set_other by auto. auto.
    + refine (conj Ff (conj Fg (conj Fc (conj (conj Fl Fs) (conj _ (conj Fo Fw)))))).
      intros c R'. unfold inforce_of. simpl. destruct (Nat.eqb c slot); auto. apply Fx. auto.
  - intros a b a1 b1 [Ff [Fg [Fc [Fsc [Fx [Fo Fw]]]]]] [Ff' [Fg' [Fc' [Fsc' [Fx' [Fo' Fw']]]]]].
    unfold restore, agrees, sealed_facts in *; simpl.
    exact (conj Ff' (conj Fg' (conj (fun P => conj (proj1 (Fc' P)) (proj2 (Fc P))) (conj Fsc (conj Fx (conj Fo Fw')))))).
  - intros a b a1 b1 [Ff [Fg [Fc [Fsc [Fx [Fo Fw]]]]]] [Ff' [Fg' [Fc' [Fsc' [Fx' [Fo' Fw']]]]]].
    unfold back, agrees, sealed_facts in *; simpl.
    exact (conj Ff' (conj Fg' (conj Fc (conj Fsc (conj Fx (conj Fo Fw')))))).
  - intros a b a1 b1 [Ff [Fg [Fc [Fsc [Fx [Fo Fw]]]]]] [Ff' [Fg' [Fc' [Fsc' [Fx' [Fo' Fw']]]]]].
    unfold with_place, agrees, sealed_facts in *; simpl.
    exact (conj Ff (conj Fg (conj (fun P => conj (proj1 (Fc' P)) (proj2 (Fc P))) (conj Fsc (conj Fx (conj Fo Fw)))))).
  - intros a b q us [_ [_ [_ [[Fl Fs] _]]]] [_ U]. apply view_agrees. rewrite Forall_forall in U. intros l I. apply Fs, U, I.
  - intros a b v [Ff [Fg [Fc [Fsc [Fx [Fo Fw]]]]]]. unfold viewed, agrees, sealed_facts, maker in *; simpl.
    refine (conj Ff (conj Fg (conj Fc (conj (conj eq_refl (fun _ _ => eq_refl)) (conj Fx (conj Fo Fw)))))).
  - intros a b q us v [_ [_ [_ [_ [_ [Fo _]]]]]] _ _. rewrite Fo. auto.
  - intros a b k a0 [Ff [Fg [Fc [Fsc [Fx [Fo Fw]]]]]] _.
    unfold opened, agrees, sealed_facts, maker in *; simpl. rewrite Fo.
    exact (conj Ff (conj Fg (conj (fun P => conj (f_equal (cons 0) (proj1 (Fc P))) eq_refl) (conj Fsc (conj Fx (conj eq_refl Fw)))))).
  - intros a b a1 b1 [Ff [Fg [Fc [Fsc [Fx [Fo Fw]]]]]] [Ff' [Fg' [Fc' [Fsc' [Fx' [Fo' Fw']]]]]].
    unfold closed, agrees, sealed_facts in *; simpl.
    exact (conj Ff' (conj Fg' (conj (fun P => conj (f_equal advance (proj1 (Fc P))) (proj2 (Fc P))) (conj Fsc (conj Fx' (conj Fo Fw')))))).
  - intros a b q0 Ar. apply rule_ext. intros f. pose proof Ar as [_ [Fg _]]. apply Fg.
  - intros a b q us a0 f [Ff [Fg [Fc [Fsc [Fx [Fo Fw]]]]]] [_ U].
    unfold keep, with_place, agrees, sealed_facts in *; simpl.
    refine (conj Ff (conj Fg (conj (fun P => conj (f_equal advance (proj1 (Fc P))) (proj2 (Fc P))) (conj Fsc (conj Fx (conj Fo _)))))).
    constructor; auto. unfold pending_agrees; simpl. destruct Fsc as [Fl Fs]. repeat split; auto. intros P. apply (Fc P).
  - intros a b a1 b1 k [_ [_ [_ [_ [_ [Fo _]]]]]] [_ [_ [_ [_ [_ [_ Fw']]]]]]. rewrite Fo.
    apply kept_inside_alike; auto. intros c c' [_ [_ [_ [_ [_ [Oc _]]]]]]. exact Oc.
  - intros a b f [_ [_ [_ [_ [_ [_ Fw]]]]]]. unfold woken. apply agrees_filter. auto.
  - intros a b [_ [_ [_ [_ [_ [_ Fw]]]]]]. auto.
  - intros a b c c' [Ff [Fg [Fc [Fsc [Fx [Fo Fw]]]]]] P'. pose proof P' as [Q [T [On [Sc [Fo' [Oc [Uc [Lc Pl]]]]]]]].
    split; [| split; [auto | split; [auto | split; [auto | split; [apply frame_recorded | exact Lc]]]]].
    unfold rescope, agrees, sealed_facts in *; simpl.
    refine (conj Ff (conj Fg (conj _ (conj Sc (conj Fo' (conj Oc (agrees_remove _ _ _ _ P' Fw))))))).
    intros Pc. split; [apply (Pl Pc) | unfold maker; simpl; rewrite Oc; reflexivity].
  - intros a b [Ff [Fg [Fc [Fsc [Fx [Fo Fw]]]]]].
    unfold set_aside, agrees, sealed_facts in *; simpl.
    exact (conj Ff (conj Fg (conj Fc (conj Fsc (conj Fx (conj Fo (Forall2_nil _))))))).
  - intros a b a1 b1 [Ff [Fg [Fc [Fsc [Fx [Fo Fw]]]]]] [Ff' [Fg' [Fc' [Fsc' [Fx' [Fo' Fw']]]]]].
    unfold rejoined, agrees, sealed_facts in *; simpl. exact (conj Ff' (conj Fg' (conj Fc' (conj Fsc' (conj Fx (conj Fo' Fw)))))).
  - intros c c' [_ [_ [On _]]]. auto.
Qed.

(* The record with cutoff: the program's own steps read only items of the
   record, and each question it asks is found again, giving what it gave
   and leaving agreeing states. Nothing is asked of what the inner rules
   read. *)
Theorem cutoff_is_sound s p o s1 t :
  (forall a b q us o a1, agrees a b -> asked improve final rule declare a (Ruled q us) o a1 ->
     exists b1, asked improve final rule declare b (Ruled q us) o b1 /\ agrees a1 b1) ->
  only recorded p ->
  agrees s t -> run improve final rule declare s p o s1 -> exists t1, run improve final rule declare t p o t1.
Proof.
  intros Found O A H.
  destruct (simulate_found improve final rule declare recorded agrees pending_agrees) with (s := s) (p := p) (o := o) (s1 := s1) (t := t)
    as [t1 [H1 _]]; eauto.
  - intros a b q o0 a1 Ag P e. pose proof Ag as [Ff [Fg [Fc [[Fl Fs] [Fx [Fo Fw]]]]]].
    destruct q; simpl in e; try discriminate; inversion e; subst; clear e; simpl in P.
    + exists b. simpl. rewrite (Ff (fact_code f) P). auto.
    + exists b. simpl. rewrite (Ff (fact_code f) P). auto.
    + exists b. simpl. rewrite Fl. auto.
    + exists b. simpl. unfold entry. rewrite (Fs level P). auto.
    + exists b. simpl. unfold entry. rewrite (Fs level P). auto.
    + exists b. simpl. unfold entry. rewrite (Fs level P). auto.
    + exists b. simpl. specialize (Fx slot P). unfold inforce_of in Fx.
      split; auto. f_equal. f_equal. f_equal.
      destruct (find (forces a1) slot) as [[]|], (find (forces b) slot) as [[]|]; simpl in *; subst; congruence.
    + destruct (Fc P) as [C M]. exists (with_place b (advance (place b))). simpl. rewrite C, M. split; auto.
      unfold agrees, with_place, maker in *; simpl. ag; auto. exact (conj Fl Fs).
  - intros a b f v [_ [_ [_ [_ [_ [Fo _]]]]]] _. unfold may_tell, maker. rewrite Fo. auto.
  - intros a b f0 v Ag P. set (f := fact_code f0) in *. pose proof Ag as [Ff [Fg [Fc [Fsc [Fx [Fo Fw]]]]]]. simpl in P.
    pose proof (Ff f P) as E.
    destruct (tell_fact improve a f v) as [a1|] eqn:ea, (tell_fact improve b f v) as [b1|] eqn:eb; auto.
    + assert (S1 : find (facts a1) f = find (facts b1) f).
      { revert ea eb. unfold tell_fact. rewrite E. intros ea eb.
        destruct (find (facts b) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|];
          inversion ea; inversion eb; subst; simpl; rewrite ?Nat.eqb_refl; try congruence; auto. }
      destruct (tell_frame improve a f v a1 ea) as [[x1 [x2 x3]] x4], (tell_frame improve b f v b1 eb) as [[y1 [y2 y3]] y4].
      unfold agrees. ag.
      * intros f' R'. destruct (Nat.eq_dec f' f); [subst; auto |].
        rewrite (find_after_tell _ _ _ _ _ ea), (find_after_tell _ _ _ _ _ eb); auto.
      * intros f'. destruct (Nat.eq_dec f' f); [subst; unfold sealed_facts; rewrite S1; auto |].
        rewrite (sealed_after_tell _ _ _ _ _ ea), (sealed_after_tell _ _ _ _ _ eb); auto.
      * intros C. revert ea eb. unfold tell_fact. intros ea eb.
        destruct (find (facts a) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|];
          inversion ea; subst; destruct (find (facts b) f) as [w'|]; try (destruct (improve f w' v) as [u'|]; [destruct (Nat.eqb u' w')|]);
          inversion eb; subst; simpl; auto.
      * rewrite x1, y1. auto.
      * intros c R'. unfold inforce_of. rewrite x2, y2. apply Fx. auto.
      * rewrite x3, y3. exact Fo.
      * rewrite x4, y4. auto.
    + exfalso. revert ea eb. unfold tell_fact. rewrite E. intros ea eb.
      destruct (find (facts b) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|]; congruence.
    + exfalso. revert ea eb. unfold tell_fact. rewrite E. intros ea eb.
      destruct (find (facts b) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|]; congruence.
  - intros a b p0 Ag P. pose proof Ag as [Ff [Fg [Fc [[Fl Fs] [Fx [Fo Fw]]]]]].
    destruct p0; simpl in *.
    + unfold agrees, with_scope; simpl. ag; auto. unfold scope_agrees. rewrite !length_app. simpl. split; [lia |].
      intros l R'. destruct (Nat.lt_ge_cases l (length (scope a))).
      * rewrite !nth_error_app1 by lia. auto.
      * rewrite !nth_error_app2 by lia. rewrite Fl. auto.
    + unfold agrees, with_scope; simpl. ag; auto. unfold scope_agrees. rewrite !length_app. simpl. split; [lia |].
      intros l R'. destruct (Nat.lt_ge_cases l (length (scope a))).
      * rewrite !nth_error_app1 by lia. auto.
      * rewrite !nth_error_app2 by lia. rewrite Fl. auto.
    + pose proof (Fs level P) as Eb. rewrite <- Eb. destruct (nth_error (scope a) level) as [[t' d []]|] eqn:n; auto.
      unfold agrees, with_scope; simpl. ag; auto. unfold scope_agrees. rewrite !length_set_nth. split; [auto |].
      intros l R'. destruct (Nat.eq_dec l level); [subst |].
      * rewrite (nth_set_here _ _ _ _ n), (nth_set_here _ _ (Binding t' d None)); auto; congruence.
      * rewrite !nth_set_other by auto. auto.
    + refine (conj Ff (conj Fg (conj Fc (conj (conj Fl Fs) (conj _ (conj Fo Fw)))))).
      intros c R'. unfold inforce_of. simpl. destruct (Nat.eqb c slot); auto. apply Fx. auto.
  - intros a b a1 b1 [Ff [Fg [Fc [Fsc [Fx [Fo Fw]]]]]] [Ff' [Fg' [Fc' [Fsc' [Fx' [Fo' Fw']]]]]].
    unfold restore, agrees, sealed_facts in *; simpl.
    exact (conj Ff' (conj Fg' (conj (fun P => conj (proj1 (Fc' P)) (proj2 (Fc P))) (conj Fsc (conj Fx (conj Fo Fw')))))).
  - intros a b a1 b1 [Ff [Fg [Fc [Fsc [Fx [Fo Fw]]]]]] [Ff' [Fg' [Fc' [Fsc' [Fx' [Fo' Fw']]]]]].
    unfold back, agrees, sealed_facts in *; simpl.
    exact (conj Ff' (conj Fg' (conj Fc (conj Fsc (conj Fx (conj Fo Fw')))))).
  - intros a b a1 b1 [Ff [Fg [Fc [Fsc [Fx [Fo Fw]]]]]] [Ff' [Fg' [Fc' [Fsc' [Fx' [Fo' Fw']]]]]].
    unfold with_place, agrees, sealed_facts in *; simpl.
    exact (conj Ff (conj Fg (conj (fun P => conj (proj1 (Fc' P)) (proj2 (Fc P))) (conj Fsc (conj Fx (conj Fo Fw)))))).
  - intros a b q us [_ [_ [_ [[Fl Fs] _]]]] [_ U]. apply view_agrees. rewrite Forall_forall in U. intros l I. apply Fs, U, I.
  - intros a b q us v [_ [_ [_ [_ [_ [Fo _]]]]]] _ _. rewrite Fo. auto.
  - intros a b a1 b1 [Ff [Fg [Fc [Fsc [Fx [Fo Fw]]]]]] [Ff' [Fg' [Fc' [Fsc' [Fx' [Fo' Fw']]]]]].
    unfold closed, agrees, sealed_facts in *; simpl.
    exact (conj Ff' (conj Fg' (conj (fun P => conj (f_equal advance (proj1 (Fc P))) (proj2 (Fc P))) (conj Fsc (conj Fx' (conj Fo Fw')))))).
  - intros a b q us a0 f [Ff [Fg [Fc [Fsc [Fx [Fo Fw]]]]]] [_ U].
    unfold keep, with_place, agrees, sealed_facts in *; simpl.
    refine (conj Ff (conj Fg (conj (fun P => conj (f_equal advance (proj1 (Fc P))) (proj2 (Fc P))) (conj Fsc (conj Fx (conj Fo _)))))).
    constructor; auto. unfold pending_agrees; simpl. destruct Fsc as [Fl Fs]. repeat split; auto. intros P. apply (Fc P).
  - intros a b f [_ [_ [_ [_ [_ [_ Fw]]]]]]. unfold woken. apply agrees_filter. auto.
  - intros a b [_ [_ [_ [_ [_ [_ Fw]]]]]]. auto.
  - intros a b c c' [Ff [Fg [Fc [Fsc [Fx [Fo Fw]]]]]] P'. pose proof P' as [Q [T [On [Sc [Fo' [Oc [Uc [Lc Pl]]]]]]]].
    split; [| split; [auto | split; [auto | split; [auto | split; [apply frame_recorded | exact Lc]]]]].
    unfold rescope, agrees, sealed_facts in *; simpl.
    refine (conj Ff (conj Fg (conj _ (conj Sc (conj Fo' (conj Oc (agrees_remove _ _ _ _ P' Fw))))))).
    intros Pc. split; [apply (Pl Pc) | unfold maker; simpl; rewrite Oc; reflexivity].
  - intros a b [Ff [Fg [Fc [Fsc [Fx [Fo Fw]]]]]].
    unfold set_aside, agrees, sealed_facts in *; simpl.
    exact (conj Ff (conj Fg (conj Fc (conj Fsc (conj Fx (conj Fo (Forall2_nil _))))))).
  - intros a b a1 b1 [Ff [Fg [Fc [Fsc [Fx [Fo Fw]]]]]] [Ff' [Fg' [Fc' [Fsc' [Fx' [Fo' Fw']]]]]].
    unfold rejoined, agrees, sealed_facts in *; simpl. exact (conj Ff' (conj Fg' (conj Fc' (conj Fsc' (conj Fx (conj Fo' Fw)))))).
  - intros c c' [_ [_ [On _]]]. auto.
Qed.

(* A record that holds a fact its run told does not agree with the store
   that run left, where the tell changed that fact: a sound memory runs
   the question again. So a second ask that would tell a told-once fact
   another value refuses, with memory as without. *)
Theorem memory_asks_again s s1 k :
  record (IFact k) -> find (facts s1) k <> find (facts s) k -> ~ agrees s s1.
Proof. intros R N [Ff _]. apply N. symmetry. apply Ff. exact R. Qed.
End Reuse.

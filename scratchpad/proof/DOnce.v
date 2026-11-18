(* Answered once, over the design: a question asked again need not run
   again, and `run` keeps no memory.

   A record holds what its run read and what it told. A second ask finds
   the facts it read as they were, and each fact it told either untold or
   already told that same value. There the kept answer is what running
   again gives, and running again leaves the store as it is: each tell is
   absorbed, since a join takes an equal value to itself
   (`answered_once`). It holds for a rule that makes names and no hole,
   at any step of its asker: a name is the same at every ask. It fails
   exactly where the told value differs between two asks: a rule that
   tells of a name a value mentioning a hole of its own run tells, at the
   second ask, a value mentioning another hole, and the told-once fact
   refuses it. That refusal is the right outcome, and no memory hides it:
   the record of the first ask does not agree with the store it left
   (`memory_asks_again`, DReuse.v), so a sound memory runs it again too. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore DSimulate DCutoff.
Import ListNotations.

Lemma fact_code_injective f g : fact_code f = fact_code g -> f = g.
Proof. destruct f, g; simpl; intros E; f_equal; lia. Qed.

Section Once.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable rule : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.
(* A join takes an equal value to itself. *)
Hypothesis idem : forall f v, improve f v v = Some v.

(* What the run reads, and what it tells. *)
Variable read : nat -> Prop.
Variable told : fact -> nat -> Prop.
Hypothesis told_once : forall f v w, told f v -> told f w -> v = w.
Hypothesis read_apart : forall f v, told f v -> ~ read (fact_code f).
(* The store the second ask starts from, and keeps. *)
Variable start : list (nat * nat).

(* The rule asks no question, keeps no check and makes no hole; it reads
   and tells only what the record holds. *)
Definition kept_steps (st : step) : Prop :=
  match st with
  | SAsk (AtLeast f _) | SAsk (Final f) => read (fact_code f)
  | STell f v => told f v
  | SAsk (Ruled _ _) | SCheck _ _ | SAsk (NewCell Hole) => False
  | _ => True
  end.

(* `a` is a state of the first ask, `b` of the second. *)
Definition again (a b : state) :=
  (forall k, read k -> find (facts a) k = find (facts b) k) /\
  (forall f v, told f v -> find (facts b) (fact_code f) = Some v /\
     (find (facts a) (fact_code f) = None \/ find (facts a) (fact_code f) = Some v)) /\
  facts b = start /\ here (place a) = here (place b) /\ maker a = maker b /\
  scope a = scope b /\ forces a = forces b /\ open a = open b /\ waiting a = [] /\ waiting b = [].

Definition no_pending (c c' : pending) := False.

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

Lemma here_advance p : here (advance p) = S (here p).
Proof. destruct p; reflexivity. Qed.

Lemma tell_place s k v s1 : tell_fact improve s k v = Some s1 -> place s1 = place s.
Proof.
  unfold tell_fact. destruct (find (facts s) k) as [w|]; [destruct (improve k w v) as [u|]; [destruct (Nat.eqb u w)|]|];
    intros e; inversion e; subst; auto.
Qed.

(* What changes only the frame keeps two states again. *)
Lemma again_frame a b a' b' :
  again a b -> facts a' = facts a -> facts b' = facts b -> place a' = place a -> place b' = place b ->
  open a' = open a -> open b' = open b -> waiting a' = waiting a -> waiting b' = waiting b ->
  scope a' = scope b' -> forces a' = forces b' -> again a' b'.
Proof.
  intros [Fr [Ft [Fb [Ph [Mk [Sc [Fx [Fo [Wa Wb]]]]]]]]] F1 F2 P1 P2 O1 O2 W1 W2 S X.
  unfold again, maker in *. rewrite F1, F2, P1, P2, O1, O2, W1, W2. repeat split; auto; apply Ft; auto.
Qed.

Ltac flat := repeat match goal with H : _ /\ _ |- _ => destruct H end.

Theorem answered_once s p o s1 t :
  run improve final rule declare s p o s1 -> only kept_steps p -> again s t ->
  exists t1, run improve final rule declare t p o t1 /\ facts t1 = start.
Proof.
  intros H O A.
  destruct (simulate_found improve final rule declare kept_steps again no_pending) with (s := s) (p := p) (o := o) (s1 := s1) (t := t)
    as [t1 [H1 A1]]; auto.
  (* reading *)
  - intros a b q o0 a1 Ag P e. pose proof Ag as [Fr [Ft [Fb [Ph [Mk [Sc [Fx [Fo [Wa Wb]]]]]]]]].
    destruct q as [f v | f | qq us | | l | l | l | c | [|]]; simpl in e; try discriminate; inversion e; subst; clear e; simpl in P.
    + exists b. simpl. rewrite (Fr _ P). split; auto.
    + exists b. simpl. rewrite (Fr _ P). split; auto.
    + exists b. simpl. rewrite Sc. split; auto.
    + exists b. simpl. unfold entry. rewrite Sc. split; auto.
    + exists b. simpl. unfold entry. rewrite Sc. split; auto.
    + exists b. simpl. unfold entry. rewrite Sc. split; auto.
    + exists b. simpl. rewrite Fx. split; auto.
    + contradiction.
    + exists (with_place b (advance (place b))). simpl. unfold cell_name. rewrite Mk, Ph. split; auto.
      unfold again, with_place, maker in *; simpl.
      refine (conj Fr (conj Ft (conj Fb (conj _ (conj Mk (conj Sc (conj Fx (conj Fo (conj Wa Wb))))))))).
      rewrite !here_advance. congruence.
  (* may tell *)
  - intros a b f v Ag _. pose proof Ag as [_ [_ [_ [_ [Mk _]]]]]. unfold may_tell. rewrite Mk. auto.
  (* tell *)
  - intros a b f v Ag P. pose proof Ag as [Fr [Ft [Fb [Ph [Mk [Sc [Fx [Fo [Wa Wb]]]]]]]]]. simpl in P.
    destruct (Ft f v P) as [Eb Ea]. rewrite (tell_absorbed b _ _ Eb).
    destruct (tell_fact improve a (fact_code f) v) as [a1|] eqn:ea.
    + destruct (tell_frame improve a (fact_code f) v a1 ea) as [[S1 [X1 O1]] W1].
      refine (conj _ (conj _ (conj Fb (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ Wb))))))))).
      * intros k R. rewrite (find_tell_other a (fact_code f) v a1 k ea). apply Fr; auto.
        intros E. subst k. apply (read_apart f v P R).
      * intros g w T. destruct (Ft g w T) as [Eg Ag']. split; [exact Eg |].
        destruct (Nat.eq_dec (fact_code g) (fact_code f)) as [E|N].
        -- apply fact_code_injective in E. subst g. rewrite (told_once f w v T P).
           right. apply (tell_lands a _ _ a1 ea Ea).
        -- rewrite (find_tell_other a (fact_code f) v a1 (fact_code g) ea N). exact Ag'.
      * rewrite (tell_place a _ _ a1 ea). exact Ph.
      * unfold maker. rewrite O1. exact Mk.
      * congruence.
      * congruence.
      * congruence.
      * rewrite W1. auto.
    + exfalso. unfold tell_fact in ea. destruct Ea as [E|E]; rewrite E in ea; [discriminate |].
      rewrite idem, Nat.eqb_refl in ea. discriminate.
  (* put *)
  - intros a b p0 Ag _. pose proof Ag as [Fr [Ft [Fb [Ph [Mk [Sc [Fx [Fo [Wa Wb]]]]]]]]].
    destruct p0; simpl; rewrite ?Sc;
      [| | destruct (nth_error (scope b) level) as [[? ? []]|] |]; auto;
      apply again_frame with (a := a) (b := b); unfold with_scope; simpl; auto; congruence.
  (* restore, back, undo *)
  - intros a b a1 b1 [Fr [Ft [Fb [Ph [Mk [Sc [Fx [Fo [Wa Wb]]]]]]]]] [Fr' [Ft' [Fb' [Ph' [Mk' [Sc' [Fx' [Fo' [Wa' Wb']]]]]]]]].
    exact (conj Fr' (conj Ft' (conj Fb' (conj Ph' (conj Mk (conj Sc (conj Fx (conj Fo (conj Wa' Wb'))))))))).
  - intros a b a1 b1 [Fr [Ft [Fb [Ph [Mk [Sc [Fx [Fo [Wa Wb]]]]]]]]] [Fr' [Ft' [Fb' [Ph' [Mk' [Sc' [Fx' [Fo' [Wa' Wb']]]]]]]]].
    exact (conj Fr' (conj Ft' (conj Fb' (conj Ph (conj Mk (conj Sc (conj Fx (conj Fo (conj Wa' Wb'))))))))).
  - intros a b a1 b1 [Fr [Ft [Fb [Ph [Mk [Sc [Fx [Fo [Wa Wb]]]]]]]]] [Fr' [Ft' [Fb' [Ph' [Mk' [Sc' [Fx' [Fo' [Wa' Wb']]]]]]]]].
    exact (conj Fr (conj Ft (conj Fb (conj Ph' (conj Mk (conj Sc (conj Fx (conj Fo (conj Wa Wb))))))))).
  (* questions: none is asked *)
  - intros a b q us _ [].
  - intros a b q us v _ [].
  - intros a b a1 b1 [Fr [Ft [Fb [Ph [Mk [Sc [Fx [Fo [Wa Wb]]]]]]]]] [Fr' [Ft' [Fb' [Ph' [Mk' [Sc' [Fx' [Fo' [Wa' Wb']]]]]]]]].
    refine (conj Fr' (conj Ft' (conj Fb' (conj _ (conj Mk (conj Sc (conj Fx' (conj Fo (conj Wa' Wb'))))))))).
    simpl. rewrite !here_advance. congruence.
  - intros a b q us a0 f _ P. simpl in P. contradiction.
  - intros a b f [_ [_ [_ [_ [_ [_ [_ [_ [Wa Wb]]]]]]]]]. unfold woken. rewrite Wa, Wb. simpl. auto.
  - intros a b [_ [_ [_ [_ [_ [_ [_ [_ [Wa Wb]]]]]]]]]. rewrite Wa, Wb. auto.
  - intros a b c c' _ [].
  - intros a b [Fr [Ft [Fb [Ph [Mk [Sc [Fx [Fo [Wa Wb]]]]]]]]].
    exact (conj Fr (conj Ft (conj Fb (conj Ph (conj Mk (conj Sc (conj Fx (conj Fo (conj eq_refl eq_refl))))))))).
  - intros a b a1 b1 [Fr [Ft [Fb [Ph [Mk [Sc [Fx [Fo [Wa Wb]]]]]]]]] [Fr' [Ft' [Fb' [Ph' [Mk' [Sc' [Fx' [Fo' [Wa' Wb']]]]]]]]].
    exact (conj Fr' (conj Ft' (conj Fb' (conj Ph' (conj Mk' (conj Sc' (conj Fx (conj Fo' (conj Wa Wb))))))))).
  - intros c c' [].
  - intros a b q us o0 a1 _ [].
  - exists t1. split; auto. destruct A1 as [_ [_ [Fb _]]]. exact Fb.
Qed.

(* ----------------------------------------- with the questions it asks *)

(* A rule that asks questions, whose rules meet the same conditions: no
   check kept, no hole made, no read of what the run tells. A guard
   chooses a rule from facts the run does not tell. *)
Definition told_code (k : nat) := exists f v, told f v /\ fact_code f = k.

Definition asking_steps (st : step) : Prop :=
  match st with
  | SAsk (AtLeast f _) | SAsk (Final f) => ~ told_code (fact_code f)
  | STell f v => told f v
  | SCheck _ _ | SAsk (NewCell Hole) => False
  | _ => True
  end.

Hypothesis rules_ask : forall g q, only asking_steps (rule g q).
Hypothesis guard_apart : forall g g' q, (forall k, ~ told_code k -> g k = g' k) -> rule g q = rule g' q.

Definition again_asking (a b : state) :=
  (forall k, ~ told_code k -> find (facts a) k = find (facts b) k) /\
  (forall f v, told f v -> find (facts b) (fact_code f) = Some v /\
     (find (facts a) (fact_code f) = None \/ find (facts a) (fact_code f) = Some v)) /\
  facts b = start /\ here (place a) = here (place b) /\
  scope a = scope b /\ forces a = forces b /\ open a = open b /\ waiting a = [] /\ waiting b = [].

Lemma again_asking_frame a b a' b' :
  again_asking a b -> facts a' = facts a -> facts b' = facts b ->
  here (place a') = here (place b') -> scope a' = scope b' -> forces a' = forces b' -> open a' = open b' ->
  waiting a' = [] -> waiting b' = [] -> again_asking a' b'.
Proof.
  intros [Fr [Ft [Fb _]]] F1 F2 P S X O W1 W2. unfold again_asking. rewrite F1, F2.
  refine (conj Fr (conj Ft (conj Fb (conj P (conj S (conj X (conj O (conj W1 W2)))))))).
Qed.

Theorem answered_once_asking s p o s1 t :
  run improve final rule declare s p o s1 -> only asking_steps p -> again_asking s t ->
  exists t1, run improve final rule declare t p o t1 /\ facts t1 = start.
Proof.
  intros H O A.
  destruct (simulate improve final rule declare asking_steps rules_ask again_asking no_pending) with (s := s) (p := p) (o := o) (s1 := s1) (t := t)
    as [t1 [H1 A1]]; auto.
  (* reading *)
  - intros a b q o0 a1 Ag P e. pose proof Ag as [Fr [Ft [Fb [Ph [Sc [Fx [Fo [Wa Wb]]]]]]]].
    destruct q as [f v | f | qq us | | l | l | l | c | [|]]; simpl in e; try discriminate; inversion e; subst; clear e; simpl in P.
    + exists b. simpl. rewrite (Fr _ P). split; auto.
    + exists b. simpl. rewrite (Fr _ P). split; auto.
    + exists b. simpl. rewrite Sc. split; auto.
    + exists b. simpl. unfold entry. rewrite Sc. split; auto.
    + exists b. simpl. unfold entry. rewrite Sc. split; auto.
    + exists b. simpl. unfold entry. rewrite Sc. split; auto.
    + exists b. simpl. rewrite Fx. split; auto.
    + contradiction.
    + exists (with_place b (advance (place b))). simpl. unfold cell_name, maker. rewrite Fo, Ph. split; auto.
      apply (again_asking_frame a b); auto; simpl; rewrite ?here_advance; congruence.
  (* may tell *)
  - intros a b f v [_ [_ [_ [_ [_ [_ [Fo _]]]]]]] _. unfold may_tell, maker. rewrite Fo. auto.
  (* tell *)
  - intros a b f v Ag P. pose proof Ag as [Fr [Ft [Fb [Ph [Sc [Fx [Fo [Wa Wb]]]]]]]]. simpl in P.
    destruct (Ft f v P) as [Eb Ea]. rewrite (tell_absorbed b _ _ Eb).
    destruct (tell_fact improve a (fact_code f) v) as [a1|] eqn:ea.
    + destruct (tell_frame improve a (fact_code f) v a1 ea) as [[S1 [X1 O1]] W1].
      refine (conj _ (conj _ (conj Fb (conj _ (conj _ (conj _ (conj _ (conj _ Wb)))))))).
      * intros k N. rewrite (find_tell_other a (fact_code f) v a1 k ea); [apply Fr; auto |].
        intros E. apply N. exists f, v. auto.
      * intros g w T. destruct (Ft g w T) as [Eg Ag']. split; [exact Eg |].
        destruct (Nat.eq_dec (fact_code g) (fact_code f)) as [E|Nq].
        -- apply fact_code_injective in E. subst g. rewrite (told_once f w v T P).
           right. apply (tell_lands a _ _ a1 ea Ea).
        -- rewrite (find_tell_other a (fact_code f) v a1 (fact_code g) ea Nq). exact Ag'.
      * rewrite (tell_place a _ _ a1 ea). exact Ph.
      * congruence.
      * congruence.
      * congruence.
      * rewrite W1. auto.
    + exfalso. unfold tell_fact in ea. destruct Ea as [E|E]; rewrite E in ea; [discriminate |].
      rewrite idem, Nat.eqb_refl in ea. discriminate.
  (* put *)
  - intros a b p0 Ag _. pose proof Ag as [Fr [Ft [Fb [Ph [Sc [Fx [Fo [Wa Wb]]]]]]]].
    destruct p0; simpl; rewrite ?Sc;
      [| | destruct (nth_error (scope b) level) as [[? ? []]|] |]; auto;
      apply (again_asking_frame a b); unfold with_scope; simpl; auto; congruence.
  (* restore, back, undo *)
  - intros a b a1 b1 [Fr [Ft [Fb [Ph [Sc [Fx [Fo [Wa Wb]]]]]]]] [Fr' [Ft' [Fb' [Ph' [Sc' [Fx' [Fo' [Wa' Wb']]]]]]]].
    exact (conj Fr' (conj Ft' (conj Fb' (conj Ph' (conj Sc (conj Fx (conj Fo (conj Wa' Wb')))))))).
  - intros a b a1 b1 [Fr [Ft [Fb [Ph [Sc [Fx [Fo [Wa Wb]]]]]]]] [Fr' [Ft' [Fb' [Ph' [Sc' [Fx' [Fo' [Wa' Wb']]]]]]]].
    exact (conj Fr' (conj Ft' (conj Fb' (conj Ph (conj Sc (conj Fx (conj Fo (conj Wa' Wb')))))))).
  - intros a b a1 b1 [Fr [Ft [Fb [Ph [Sc [Fx [Fo [Wa Wb]]]]]]]] [Fr' [Ft' [Fb' [Ph' [Sc' [Fx' [Fo' [Wa' Wb']]]]]]]].
    exact (conj Fr (conj Ft (conj Fb (conj Ph' (conj Sc (conj Fx (conj Fo (conj Wa Wb)))))))).
  (* questions *)
  - intros a b q us [_ [_ [_ [_ [Sc _]]]]] _. rewrite Sc. auto.
  - intros a b v [Fr [Ft [Fb [Ph [Sc [Fx [Fo [Wa Wb]]]]]]]].
    exact (conj Fr (conj Ft (conj Fb (conj Ph (conj eq_refl (conj Fx (conj Fo (conj Wa Wb)))))))).
  - intros a b q us v [_ [_ [_ [_ [_ [_ [Fo _]]]]]]] _ _. rewrite Fo. auto.
  - intros a b k x [Fr [Ft [Fb [Ph [Sc [Fx [Fo [Wa Wb]]]]]]]] _.
    exact (conj Fr (conj Ft (conj Fb (conj eq_refl (conj Sc (conj Fx (conj (f_equal (cons (k, x)) Fo) (conj Wa Wb)))))))).
  - intros a b a1 b1 [Fr [Ft [Fb [Ph [Sc [Fx [Fo [Wa Wb]]]]]]]] [Fr' [Ft' [Fb' [Ph' [Sc' [Fx' [Fo' [Wa' Wb']]]]]]]].
    refine (conj Fr' (conj Ft' (conj Fb' (conj _ (conj Sc (conj Fx' (conj Fo (conj Wa' Wb')))))))).
    simpl. rewrite !here_advance. congruence.
  - intros a b q [Fr _]. apply guard_apart. intros k N. unfold sealed_facts. rewrite (Fr k N). reflexivity.
  - intros a b q us a0 f _ P. simpl in P. contradiction.
  - intros a b a1 b1 k [_ [_ [_ [_ [_ [_ [_ [Wa Wb]]]]]]]] [_ [_ [_ [_ [_ [_ [_ [Wa' Wb']]]]]]]].
    rewrite Wa', Wb'. simpl. auto.
  - intros a b f [_ [_ [_ [_ [_ [_ [_ [Wa Wb]]]]]]]]. unfold woken. rewrite Wa, Wb. simpl. auto.
  - intros a b [_ [_ [_ [_ [_ [_ [_ [Wa Wb]]]]]]]]. rewrite Wa, Wb. auto.
  - intros a b c c' _ [].
  - intros a b [Fr [Ft [Fb [Ph [Sc [Fx [Fo [Wa Wb]]]]]]]].
    exact (conj Fr (conj Ft (conj Fb (conj Ph (conj Sc (conj Fx (conj Fo (conj eq_refl eq_refl)))))))).
  - intros a b a1 b1 [Fr [Ft [Fb [Ph [Sc [Fx [Fo [Wa Wb]]]]]]]] [Fr' [Ft' [Fb' [Ph' [Sc' [Fx' [Fo' [Wa' Wb']]]]]]]].
    exact (conj Fr' (conj Ft' (conj Fb' (conj Ph' (conj Sc' (conj Fx (conj Fo' (conj Wa Wb)))))))).
  - intros c c' [].
  - intros q us P. simpl in P. contradiction.
  - exists t1. split; auto. destruct A1 as [_ [_ [Fb _]]]. exact Fb.
Qed.

End Once.

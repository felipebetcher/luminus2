(* Exactness: nothing can be taken out of the verbs, and nothing can be put
   in.

   What an operation is, to count: an *edit* changes one part of the state
   by one element (a fact told, a cell made, a variable opened or refined,
   a context put, a question opened), and a *look* reads one element of
   one part. An operation is atomic where it makes one edit, or one look.
   A part held for an extent is edited in a bracket: the edit and its
   taking back at the end of the extent are one operation. This grain is
   the finest at which the state changes, so counting at it is not
   degenerate: an operation that does two edits counts as two.

   Nothing can be taken out (the `needed_*` theorems): each look is the
   only one that sees something, so a program without it cannot tell
   apart two states that differ there; each edit is the only one that
   makes something, so a program without it never passes through a state
   that has it. Two operations are found writable from the others:
   `depth_by_types` (Depth is a search over TypeAt) and
   `attempt_is_an_unnamed_question` (an attempt is a question whose rule
   is its body).

   Nothing can be put in (`net_effects_exact`, `puts_exact`): the changes
   a whole run can make are exactly those that keep the guarantees, and
   the changes a bracket can make are exactly those that only add to what
   is known of the scope. Every other edit breaks a named guarantee. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Model Coverage Guarantees.
Import ListNotations.

Inductive step := SAsk (q : question) | STell | SPut (p : put) | SAttempt.

(* A program, and every program it may run, uses only allowed steps. *)
Inductive only (allowed : step -> Prop) : prog -> Prop :=
  | only_ret r : only allowed (Ret r)
  | only_ask q k : allowed (SAsk q) -> (forall r, only allowed (k r)) -> only allowed (Ask q k)
  | only_tell f v k : allowed STell -> (forall r, only allowed (k r)) -> only allowed (Tell f v k)
  | only_put p b k :
      allowed (SPut p) -> only allowed b -> (forall r, only allowed (k r)) -> only allowed (Put p b k)
  | only_attempt b k :
      allowed SAttempt -> only allowed b -> (forall r, only allowed (k r)) -> only allowed (Attempt b k).

(* --------------------------------------------------------- simulation *)

Section Simulation.
Variable join : nat -> nat -> option nat.
Variable rule : nat -> prog.
Variable allowed : step -> Prop.
Hypothesis rules_only : forall q, only allowed (rule q).
(* What the two states may differ in. *)
Variable R : state -> state -> Prop.

Hypothesis R_reading : forall s t q r s1,
  R s t -> allowed (SAsk q) -> reading s q = Some (r, s1) ->
  exists t1, reading t q = Some (r, t1) /\ R s1 t1.
Hypothesis R_tell : forall s t f v,
  R s t -> allowed STell ->
  match tell_fact join s f v, tell_fact join t f v with
  | Some s1, Some t1 => R s1 t1 | None, None => True | _, _ => False end.
Hypothesis R_enter : forall s t p,
  R s t -> allowed (SPut p) ->
  match enter p s, enter p t with
  | Some s1, Some t1 => R s1 t1 | None, None => True | _, _ => False end.
Hypothesis R_restore : forall s t s1 t1, R s t -> R s1 t1 -> R (restore s s1) (restore t t1).
Hypothesis R_cells : forall s t s1 t1,
  R s t -> R s1 t1 -> R (with_cells s (cells s1)) (with_cells t (cells t1)).
Hypothesis R_open : forall s t q,
  R s t -> allowed (SAsk (Ruled q)) -> (In q (open s) <-> In q (open t)).
Hypothesis R_opened : forall s t q,
  R s t -> allowed (SAsk (Ruled q)) -> R (opened q s) (opened q t).
Hypothesis R_closed : forall s t s1 t1, R s t -> R s1 t1 -> R (closed s s1) (closed t t1).

Theorem simulate :
  forall s p r s1, run join rule s p r s1 -> only allowed p ->
  forall t, R s t -> exists t1, run join rule t p r t1 /\ R s1 t1.
Proof.
  apply (run_mut join rule
    (fun s p r s1 _ => only allowed p -> forall t, R s t -> exists t1, run join rule t p r t1 /\ R s1 t1)
    (fun s q r s1 _ => allowed (SAsk q) -> forall t, R s t -> exists t1, asked join rule t q r t1 /\ R s1 t1)).
  - intros s r _ t A. exists t. split; [constructor | auto].
  - intros s q k r s1 r2 s2 _ IH1 _ IH2 O t A. inversion O; subst.
    destruct (IH1 ltac:(auto) t A) as [t1 [Run1 A1]].
    destruct (IH2 ltac:(auto) t1 A1) as [t2 [Run2 A2]].
    exists t2. split; [econstructor; eauto | auto].
  - intros s f v k s1 r2 s2 e _ IH O t A. inversion O; subst.
    pose proof (R_tell s t f v A ltac:(auto)) as T. rewrite e in T.
    destruct (tell_fact join t f v) as [t1|] eqn:et; [|contradiction].
    destruct (IH ltac:(auto) t1 T) as [t2 [Run2 A2]].
    exists t2. split; [eapply run_tell; eauto | auto].
  - intros s f v k r2 s2 e _ IH O t A. inversion O; subst.
    pose proof (R_tell s t f v A ltac:(auto)) as T. rewrite e in T.
    destruct (tell_fact join t f v) as [t1|] eqn:et; [contradiction|].
    destruct (IH ltac:(auto) t A) as [t2 [Run2 A2]].
    exists t2. split; [eapply run_tell_refused; eauto | auto].
  - intros s p body k s0 r s1 r2 s2 e _ IH1 _ IH2 O t A. inversion O; subst.
    pose proof (R_enter s t p A ltac:(auto)) as T. rewrite e in T.
    destruct (enter p t) as [t0|] eqn:et; [|contradiction].
    destruct (IH1 ltac:(auto) t0 T) as [t1 [Run1 A1]].
    destruct (IH2 ltac:(auto) _ (R_restore _ _ _ _ A A1)) as [t2 [Run2 A2]].
    exists t2. split; [eapply run_put; eauto | auto].
  - intros s p body k r2 s2 e _ IH O t A. inversion O; subst.
    pose proof (R_enter s t p A ltac:(auto)) as T. rewrite e in T.
    destruct (enter p t) as [t0|] eqn:et; [contradiction|].
    destruct (IH ltac:(auto) t A) as [t2 [Run2 A2]].
    exists t2. split; [eapply run_put_refused; eauto | auto].
  - intros s body k r s1 r2 s2 Hb IH1 _ IH2 O t A. inversion O; subst.
    destruct (IH1 ltac:(auto) t A) as [t1 [Run1 A1]].
    assert (AS : R (settle s s1 r) (settle t t1 r)).
    { unfold settle. destruct (ok r); auto.
      rewrite (undo_restores join rule _ _ _ _ Hb), (undo_restores join rule _ _ _ _ Run1). auto. }
    destruct (IH2 ltac:(auto) _ AS) as [t2 [Run2 A2]].
    exists t2. split; [eapply run_attempt; eauto | auto].
  - intros s q r s1 e P t A. destruct (R_reading s t q r s1 A P e) as [t1 [e1 A1]].
    exists t1. split; [constructor; auto | auto].
  - intros s q r s1 n Hb IH P t A.
    assert (n' : ~ In q (open t)) by (rewrite <- (R_open s t q A P); auto).
    destruct (IH (rules_only q) _ (R_opened s t q A P)) as [t1 [Run1 A1]].
    exists (settle t (closed t t1) r). split; [apply asked_ruled; auto |].
    unfold settle. destruct (ok r); [apply R_closed; auto |].
    rewrite (undo_closed _ _ _ _ _ _ _ Hb), (undo_closed _ _ _ _ _ _ _ Run1). auto.
  - intros s q i P t A. exists t. split; [| auto].
    apply asked_cycle. rewrite <- (R_open s t q A P). auto.
Qed.

End Simulation.

(* ------------------------------------------------- each look is needed *)

(* Two states that differ at most in one part, and a program that avoids
   the one look at that part, give the same answer on both. *)

Definition differs_in_facts (s t : state) :=
  cells s = cells t /\ scope s = scope t /\ forces s = forces t /\ open s = open t.

Definition no_fact_asked (st : step) := match st with SAsk (Fact _) => False | _ => True end.

(* Asking a fact is needed: under a join that never refuses, no program
   that asks no fact sees the facts. *)
Theorem needed_ask_fact join rule s t p r s1 :
  (forall a b, exists c, join a b = Some c) ->
  (forall q, only no_fact_asked (rule q)) -> only no_fact_asked p ->
  differs_in_facts s t -> run join rule s p r s1 -> exists t1, run join rule t p r t1.
Proof.
  intros J Ru O D H.
  destruct (simulate join rule no_fact_asked Ru differs_in_facts) with (s := s) (p := p) (r := r) (s1 := s1) (t := t)
    as [t1 [H1 _]]; auto; unfold differs_in_facts in *.
  - intros s0 t0 q r0 s2 [Ec [Es [Ex Eo]]] P e. destruct q; simpl in *; try contradiction; try discriminate;
      inversion e; subst; unfold entry_reading; rewrite ?Ec, ?Es, ?Ex; eexists; (split; [reflexivity|]);
      unfold with_cells; simpl; repeat split; congruence.
  - intros s0 t0 f v [? [? [? ?]]] _. unfold tell_fact.
    destruct (find (facts s0) f) as [w|], (find (facts t0) f) as [w'|].
    + destruct (J w v) as [c e1], (J w' v) as [c' e2]. rewrite e1, e2.
      destruct (Nat.eqb c w), (Nat.eqb c' w'); simpl; repeat split; auto.
    + destruct (J w v) as [c e1]. rewrite e1. destruct (Nat.eqb c w); simpl; repeat split; auto.
    + destruct (J w' v) as [c e1]. rewrite e1. destruct (Nat.eqb c w'); simpl; repeat split; auto.
    + simpl; repeat split; auto.
  - intros s0 t0 p0 [Ec [Es [Ex Eo]]] _. destruct p0; simpl; rewrite <- ?Es;
      [| | destruct (nth_error (scope s0) level) as [[? ? []]|] |]; simpl; repeat split; congruence.
  - intros s0 t0 s2 t2 [? [? [? ?]]] [? [? [? ?]]]. simpl. repeat split; auto.
  - intros s0 t0 s2 t2 [? [? [? ?]]] [? [? [? ?]]]. simpl. repeat split; auto.
  - intros s0 t0 q [Ec [Es [Ex Eo]]] _. rewrite Eo. tauto.
  - intros s0 t0 q [? [? [? ?]]] _. unfold opened. simpl. repeat split; congruence.
  - intros s0 t0 s2 t2 [? [? [? ?]]] [? [? [? ?]]]. unfold closed. simpl. repeat split; auto.
  - eauto.
Qed.

(* The other looks, each at one field of the state. *)
Inductive look := LType | LValue | LKnown | LForce | LCell.

Definition alike_binding (x : look) (b b' : binding) : Prop :=
  (x = LType \/ type_ b = type_ b') /\ (x = LValue \/ value b = value b') /\
  (x = LKnown \/ known b = known b') /\ (known b = None <-> known b' = None).

(* Two states alike but in the field `x` looks at. Where they differ in
   what is known, both know something or both nothing: refining reads
   whether something is known, since it refuses where it is. *)
Definition hidden (x : look) (s t : state) : Prop :=
  facts s = facts t /\ open s = open t /\
  (x = LCell \/ cells s = cells t) /\
  (x = LForce \/ forces s = forces t) /\
  Forall2 (alike_binding x) (scope s) (scope t).

Definition looks_not (x : look) (st : step) : Prop :=
  match x, st with
  | LType, SAsk (TypeAt _) | LValue, SAsk (ValueAt _) | LKnown, SAsk (KnownAt _)
  | LForce, SAsk (InForce _) | LCell, SAsk NewCell => False
  | _, _ => True
  end.

Lemma Forall2_nth {A B} (F : A -> B -> Prop) l m i :
  Forall2 F l m ->
  match nth_error l i, nth_error m i with Some a, Some b => F a b | None, None => True | _, _ => False end.
Proof.
  intros H. revert i. induction H; intros [|i]; simpl; auto. apply IHForall2.
Qed.

Lemma Forall2_set {A B} (F : A -> B -> Prop) l m i a b :
  Forall2 F l m -> F a b -> Forall2 F (set_nth l i a) (set_nth m i b).
Proof.
  intros H. revert i. induction H; intros [|i] f; simpl; constructor; auto.
Qed.

Lemma alike_binding_refl x b : alike_binding x b b.
Proof. unfold alike_binding. tauto. Qed.

Theorem needed_look join rule x s t p r s1 :
  (forall q, only (looks_not x) (rule q)) -> only (looks_not x) p ->
  hidden x s t -> run join rule s p r s1 -> exists t1, run join rule t p r t1.
Proof.
  intros Ru O D H.
  destruct (simulate join rule (looks_not x) Ru (hidden x)) with (s := s) (p := p) (r := r) (s1 := s1) (t := t)
    as [t1 [H1 _]]; auto; unfold hidden in *.
  - intros s0 t0 q r0 s2 [Ef [Eo [Ec [Ex Es]]]] P e.
    destruct q; simpl in e; try discriminate; inversion e; subst; clear e.
    + exists t0. simpl. rewrite Ef. repeat split; auto.
    + exists t0. simpl. rewrite (Forall2_length Es). repeat split; auto.
    + exists t0. simpl. unfold entry_reading. pose proof (Forall2_nth _ _ _ level Es) as N.
      destruct (nth_error (scope s2) level) as [b|], (nth_error (scope t0) level) as [b'|]; try contradiction; [| repeat split; auto].
      destruct x; simpl in P; try contradiction; destruct N as [[Hx|Hx] _]; try discriminate; rewrite Hx; repeat split; auto.
    + exists t0. simpl. unfold entry_reading. pose proof (Forall2_nth _ _ _ level Es) as N.
      destruct (nth_error (scope s2) level) as [b|], (nth_error (scope t0) level) as [b'|]; try contradiction; [| repeat split; auto].
      destruct x; simpl in P; try contradiction; destruct N as [_ [[Hx|Hx] _]]; try discriminate; rewrite Hx; repeat split; auto.
    + exists t0. simpl. unfold entry_reading. pose proof (Forall2_nth _ _ _ level Es) as N.
      destruct (nth_error (scope s2) level) as [b|], (nth_error (scope t0) level) as [b'|]; try contradiction; [| repeat split; auto].
      destruct x; simpl in P; try contradiction; destruct N as [_ [_ [[Hx|Hx] _]]]; try discriminate; rewrite Hx; repeat split; auto.
    + exists t0. destruct x; simpl in P; try contradiction; destruct Ex as [?|Ex]; try discriminate;
        rewrite Ex; repeat split; auto.
    + exists (with_cells t0 (S (cells t0))). destruct x; simpl in P; try contradiction;
        destruct Ec as [?|Ec]; try discriminate; rewrite Ec; unfold with_cells; simpl; repeat split; auto.
  - intros s0 t0 f v [Ef [Eo [Ec [Ex Es]]]] _. unfold tell_fact. rewrite Ef.
    destruct (find (facts t0) f) as [w|]; [destruct (join w v) as [u|]; [destruct (Nat.eqb u w)|]|];
      unfold with_facts; simpl; auto.
  - intros s0 t0 p0 [Ef [Eo [Ec [Ex Es]]]] _. destruct p0; simpl.
    + unfold with_scope; simpl. repeat split; auto. apply Forall2_app; auto. constructor; [apply alike_binding_refl | auto].
    + unfold with_scope; simpl. repeat split; auto. apply Forall2_app; auto. constructor; [apply alike_binding_refl | auto].
    + pose proof (Forall2_nth _ _ _ level Es) as N.
      destruct (nth_error (scope s0) level) as [[t' d k]|], (nth_error (scope t0) level) as [[t'' d' k']|];
        try contradiction; auto.
      destruct N as [N1 [N2 [N3 N4]]]. simpl in *.
      destruct k, k'; auto; try (destruct N4 as [_ N4]; specialize (N4 eq_refl); discriminate);
        try (destruct N4 as [N4 _]; specialize (N4 eq_refl); discriminate).
      unfold with_scope; simpl. repeat split; auto. apply Forall2_set; auto.
      unfold alike_binding; simpl. repeat split; auto; destruct N1, N2; auto.
    + unfold with_forces; simpl. repeat split; auto. destruct Ex as [?|Ex]; auto. right. congruence.
  - intros s0 t0 s2 t2 [Ef [Eo [Ec [Ex Es]]]] [Ef' [Eo' [Ec' [Ex' Es']]]]. unfold restore; simpl. auto.
  - intros s0 t0 s2 t2 [Ef [Eo [Ec [Ex Es]]]] [Ef' [Eo' [Ec' [Ex' Es']]]]. unfold with_cells; simpl. auto.
  - intros s0 t0 q [Ef [Eo _]] _. rewrite Eo. tauto.
  - intros s0 t0 q [Ef [Eo [Ec [Ex Es]]]] _. unfold opened, with_open; simpl. rewrite Eo. auto.
  - intros s0 t0 s2 t2 [Ef [Eo [Ec [Ex Es]]]] [Ef' [Eo' [Ec' [Ex' Es']]]]. unfold closed, with_open; simpl. auto.
  - eauto.
Qed.

(* And each look does see its field: two states hidden from every other
   look that it tells apart. *)
Definition one_variable (b : binding) := State [] 0 [b] [] [].

Theorem each_look_sees :
  reading (one_variable (Binding 0 None None)) (TypeAt 0) <> reading (one_variable (Binding 1 None None)) (TypeAt 0) /\
  hidden LType (one_variable (Binding 0 None None)) (one_variable (Binding 1 None None)) /\
  reading (one_variable (Binding 0 None None)) (ValueAt 0) <> reading (one_variable (Binding 0 (Some 0) None)) (ValueAt 0) /\
  hidden LValue (one_variable (Binding 0 None None)) (one_variable (Binding 0 (Some 0) None)) /\
  reading (one_variable (Binding 0 None (Some 0))) (KnownAt 0) <> reading (one_variable (Binding 0 None (Some 1))) (KnownAt 0) /\
  hidden LKnown (one_variable (Binding 0 None (Some 0))) (one_variable (Binding 0 None (Some 1))) /\
  reading (State [] 0 [] [] []) (InForce 0) <> reading (State [] 0 [] [(0, Some 0)] []) (InForce 0) /\
  hidden LForce (State [] 0 [] [] []) (State [] 0 [] [(0, Some 0)] []) /\
  reading (State [] 0 [] [] []) NewCell <> reading (State [] 1 [] [] []) NewCell /\
  hidden LCell (State [] 0 [] [] []) (State [] 1 [] [] []).
Proof.
  unfold hidden, one_variable; simpl.
  repeat match goal with |- _ /\ _ => split end; try discriminate; auto;
    repeat constructor; unfold alike_binding; simpl;
    repeat match goal with |- _ /\ _ => split end; auto; discriminate.
Qed.

(* ------------------------------------------------- each edit is needed *)

Section Visits.
Variable join : nat -> nat -> option nat.
Variable rule : nat -> prog.

(* The states a program passes through: where it starts, and every state
   one of its interactions, or the rule of a question it asks, is made in. *)
Inductive visits : state -> prog -> state -> Prop :=
  | visits_here s p : visits s p s
  | visits_ask s q k r s1 s' : asked join rule s q r s1 -> visits s1 (k r) s' -> visits s (Ask q k) s'
  | visits_rule s q k s' : ~ In q (open s) -> visits (opened q s) (rule q) s' -> visits s (Ask (Ruled q) k) s'
  | visits_tell s f v k s1 s' : tell_fact join s f v = Some s1 -> visits s1 (k (Ok 0)) s' -> visits s (Tell f v k) s'
  | visits_tell_refused s f v k s' : tell_fact join s f v = None -> visits s (k Wrong) s' -> visits s (Tell f v k) s'
  | visits_body s p b k s0 s' : enter p s = Some s0 -> visits s0 b s' -> visits s (Put p b k) s'
  | visits_after_put s p b k s0 r s1 s' :
      enter p s = Some s0 -> run join rule s0 b r s1 -> visits (restore s s1) (k r) s' -> visits s (Put p b k) s'
  | visits_put_refused s p b k s' : enter p s = None -> visits s (k Wrong) s' -> visits s (Put p b k) s'
  | visits_try s b k s' : visits s b s' -> visits s (Attempt b k) s'
  | visits_after_attempt s b k r s1 s' :
      run join rule s b r s1 -> visits (settle s s1 r) (k r) s' -> visits s (Attempt b k) s'.

Definition frame (s : state) := (scope s, forces s, open s).

Lemma enter_open p s s0 : enter p s = Some s0 -> open s0 = open s.
Proof.
  destruct p; simpl; [| | destruct (nth_error (scope s) level) as [[? ? []]|] |]; intros e; inversion e; auto.
Qed.

Lemma asked_frame s q r s1 : asked join rule s q r s1 -> frame s1 = frame s.
Proof.
  intros H. inversion H as [? ? ? ? e | ? ? ? ? n Hb | ]; subst; unfold frame.
  - destruct q; simpl in e; inversion e; subst; auto.
  - unfold settle. destruct (ok r).
    + destruct (extent _ _ _ _ _ _ Hb) as [e1 [e2 _]]. unfold closed, opened in *. simpl in *. congruence.
    + rewrite (undo_closed _ _ _ _ _ _ _ Hb). auto.
  - auto.
Qed.

(* What only the frame says, kept by every allowed edit of the frame, is
   kept in every state a program passes through. *)
Lemma visits_keep (allowed : step -> Prop) (P : list binding * list (nat * option nat) * list nat -> Prop) :
  (forall p s s0, allowed (SPut p) -> enter p s = Some s0 -> P (frame s) -> P (frame s0)) ->
  (forall q s, allowed (SAsk (Ruled q)) -> P (frame s) -> P (frame (opened q s))) ->
  (forall q, only allowed (rule q)) ->
  forall s p s', visits s p s' -> only allowed p -> P (frame s) -> P (frame s').
Proof.
  intros Hput Hopen Ru. induction 1; intros O F; auto; inversion O; subst.
  - apply IHvisits; auto. rewrite (asked_frame _ _ _ _ H). auto.
  - apply IHvisits; auto.
  - apply IHvisits; auto. unfold tell_fact in H.
    destruct (find (facts s) f) as [w|]; [destruct (join w v) as [u|]; [destruct (Nat.eqb u w)|]|];
      inversion H; subst; auto.
  - apply IHvisits; auto.
  - apply IHvisits; eauto.
  - apply IHvisits; auto.
    destruct (extent _ _ _ _ _ _ H0) as [_ [_ e3]]. rewrite (enter_open _ _ _ H) in e3.
    unfold frame, restore in *. simpl. rewrite e3. auto.
  - apply IHvisits; auto.
  - apply IHvisits; auto.
  - apply IHvisits; auto. unfold settle. destruct (ok r).
    + destruct (extent _ _ _ _ _ _ H) as [e1 [e2 e3]]. unfold frame in *. rewrite e1, e2, e3. auto.
    + rewrite (undo_restores _ _ _ _ _ _ H). auto.
Qed.

End Visits.

Definition puts_no (forbidden : put -> Prop) (st : step) : Prop :=
  match st with SPut p => ~ forbidden p | _ => True end.

Definition opens (p : put) := match p with Bind _ | Define _ _ => True | _ => False end.
Definition defines (p : put) := match p with Define _ _ => True | _ => False end.
Definition refines (p : put) := match p with Refine _ _ => True | _ => False end.
Definition contexts (p : put) := match p with Context _ _ => True | _ => False end.

Lemma length_set_nth {A} (l : list A) i a : length (set_nth l i a) = length l.
Proof. revert i. induction l; intros [|i]; simpl; auto. Qed.

Lemma In_set_nth {A} (l : list A) i a x : In x (set_nth l i a) -> x = a \/ In x l.
Proof. revert i. induction l; intros [|i]; simpl; intros H; auto; destruct H; auto. apply IHl in H. tauto. Qed.

(* Opening a variable is needed: without Bind and Define a program never
   passes through a state with more variables than where it began. *)
Theorem needed_open join rule s p s' :
  (forall q, only (puts_no opens) (rule q)) -> only (puts_no opens) p ->
  visits join rule s p s' -> length (scope s') = length (scope s).
Proof.
  intros Ru O V.
  apply (visits_keep join rule (puts_no opens) (fun f => length (fst (fst f)) = length (scope s))) with (s := s) (p := p) (s' := s');
    auto; unfold frame; simpl.
  intros p0 s1 s2 A e L. destruct p0; simpl in A, e; try (exfalso; apply A; exact I).
  - destruct (nth_error (scope s1) level) as [[? ? []]|]; inversion e; subst. simpl. rewrite length_set_nth. auto.
  - inversion e; subst. auto.
Qed.

(* Defining is needed: without Define no variable opened has a value. *)
Theorem needed_define join rule s p s' :
  (forall q, only (puts_no defines) (rule q)) -> only (puts_no defines) p ->
  visits join rule s p s' -> (forall b, In b (scope s) -> value b = None) ->
  forall b, In b (scope s') -> value b = None.
Proof.
  intros Ru O V N.
  apply (visits_keep join rule (puts_no defines) (fun f => forall b, In b (fst (fst f)) -> value b = None)) with (s := s) (p := p);
    auto; unfold frame; simpl.
  intros p0 s1 s2 A e L. destruct p0; simpl in A, e; try (exfalso; apply A; exact I).
  - inversion e; subst. simpl. intros b H. apply in_app_or in H. destruct H as [H|[H|[]]]; auto. subst. auto.
  - destruct (nth_error (scope s1) level) as [[t d []]|] eqn:n; inversion e; subst. simpl.
    intros b H. apply In_set_nth in H. destruct H as [H|H]; auto. subst. simpl.
    apply (L (Binding t d None)). eapply nth_error_In. eauto.
  - inversion e; subst. auto.
Qed.

(* Refining is needed: without Refine nothing becomes known of a variable. *)
Theorem needed_refine join rule s p s' :
  (forall q, only (puts_no refines) (rule q)) -> only (puts_no refines) p ->
  visits join rule s p s' -> (forall b, In b (scope s) -> known b = None) ->
  forall b, In b (scope s') -> known b = None.
Proof.
  intros Ru O V N.
  apply (visits_keep join rule (puts_no refines) (fun f => forall b, In b (fst (fst f)) -> known b = None)) with (s := s) (p := p);
    auto; unfold frame; simpl.
  intros p0 s1 s2 A e L. destruct p0; simpl in A, e; try (exfalso; apply A; exact I).
  - inversion e; subst. simpl. intros b H. apply in_app_or in H. destruct H as [H|[H|[]]]; auto. subst. auto.
  - inversion e; subst. simpl. intros b H. apply in_app_or in H. destruct H as [H|[H|[]]]; auto. subst. auto.
  - inversion e; subst. auto.
Qed.

(* Putting a context is needed: without Context nothing comes in force. *)
Theorem needed_context join rule s p s' :
  (forall q, only (puts_no contexts) (rule q)) -> only (puts_no contexts) p ->
  visits join rule s p s' -> forces s' = forces s.
Proof.
  intros Ru O V.
  apply (visits_keep join rule (puts_no contexts) (fun f => snd (fst f) = forces s)) with (s := s) (p := p);
    auto; unfold frame; simpl.
  intros p0 s1 s2 A e L. destruct p0; simpl in A, e; try (exfalso; apply A; exact I);
    [| | destruct (nth_error (scope s1) level) as [[? ? []]|]]; inversion e; subst; auto.
Qed.

(* Asking a question a rule answers is needed: it is the one edit that
   opens a question, and the one look that sees one open. *)
Theorem needed_ask_ruled join rule s p s' :
  (forall q, only (fun st => forall q, st <> SAsk (Ruled q)) (rule q)) ->
  only (fun st => forall q, st <> SAsk (Ruled q)) p ->
  visits join rule s p s' -> open s' = open s.
Proof.
  intros Ru O V.
  apply (visits_keep join rule (fun st => forall q, st <> SAsk (Ruled q)) (fun f => snd f = open s)) with (s := s) (p := p);
    auto; unfold frame; simpl.
  - intros p0 s1 s2 _ e L. rewrite (enter_open _ _ _ e). auto.
  - intros q s1 A. exfalso. apply (A q). auto.
Qed.

(* Each of these edits is made by its verb, in one step. *)
Theorem each_edit_is_made join rule s t v l c x :
  visits join rule s (Put (Bind t) (Ret (Ok 0)) Ret) (with_scope s (scope s ++ [Binding t None None])) /\
  visits join rule s (Put (Define t v) (Ret (Ok 0)) Ret) (with_scope s (scope s ++ [Binding t (Some v) None])) /\
  (forall d, nth_error (scope s) l = Some (Binding t d None) ->
   visits join rule s (Put (Refine l v) (Ret (Ok 0)) Ret)
     (with_scope s (set_nth (scope s) l (Binding t d (Some v))))) /\
  visits join rule s (Put (Context c x) (Ret (Ok 0)) Ret) (with_forces s ((c, x) :: forces s)).
Proof.
  repeat split.
  - eapply visits_body; [reflexivity | constructor].
  - eapply visits_body; [reflexivity | constructor].
  - intros d e. eapply visits_body; [simpl; rewrite e; reflexivity | constructor].
  - eapply visits_body; [reflexivity | constructor].
Qed.

Lemma enter_store p s s0 : enter p s = Some s0 -> facts s0 = facts s /\ cells s0 = cells s.
Proof.
  destruct p; simpl; [| | destruct (nth_error (scope s) level) as [[? ? []]|] |]; intros e; inversion e; auto.
Qed.

(* Telling is needed: without it the facts never change. Making a cell is
   needed: without it the count of cells never changes. *)
Theorem needed_tell_and_new_cell join rule :
  forall s p r s1, run join rule s p r s1 ->
  ((forall q, only (fun st => st <> STell) (rule q)) -> only (fun st => st <> STell) p -> facts s1 = facts s) /\
  ((forall q, only (fun st => st <> SAsk NewCell) (rule q)) -> only (fun st => st <> SAsk NewCell) p -> cells s1 = cells s).
Proof.
  apply (run_mut join rule
    (fun s p r s1 _ =>
      ((forall q, only (fun st => st <> STell) (rule q)) -> only (fun st => st <> STell) p -> facts s1 = facts s) /\
      ((forall q, only (fun st => st <> SAsk NewCell) (rule q)) -> only (fun st => st <> SAsk NewCell) p -> cells s1 = cells s))
    (fun s q r s1 _ =>
      ((forall q, only (fun st => st <> STell) (rule q)) -> facts s1 = facts s) /\
      ((forall q, only (fun st => st <> SAsk NewCell) (rule q)) -> q <> NewCell -> cells s1 = cells s)));
    intros.
  - split; auto.
  - destruct H as [A1 B1], H0 as [A2 B2]. split; intros Ru O; inversion O; subst.
    + rewrite A2, A1; auto.
    + rewrite B2, B1; auto. intros e. subst. contradiction.
  - destruct H as [A2 B2]. split; intros Ru O; inversion O; subst.
    + contradiction.
    + rewrite B2; auto. unfold tell_fact in e.
      destruct (find (facts s) f) as [w|]; [destruct (join w v) as [u|]; [destruct (Nat.eqb u w)|]|];
        inversion e; subst; auto.
  - destruct H as [A2 B2]. split; intros Ru O; inversion O; subst; [contradiction | auto].
  - destruct H as [A1 B1], H0 as [A2 B2].
    pose proof (enter_store _ _ _ e) as E.
    split; intros Ru O; inversion O; subst.
    + rewrite A2; auto. unfold restore. simpl. rewrite A1; auto. apply E.
    + rewrite B2; auto. unfold restore. simpl. rewrite B1; auto. apply E.
  - destruct H as [A2 B2]. split; intros Ru O; inversion O; subst; auto.
  - destruct H as [A1 B1], H0 as [A2 B2].
    split; intros Ru O; inversion O; subst.
    + rewrite A2; auto. unfold settle. destruct (ok r); auto.
      rewrite (undo_restores _ _ _ _ _ _ r0). auto.
    + rewrite B2; auto. unfold settle. destruct (ok r); auto.
  - split; intros; destruct q; simpl in e; inversion e; subst; auto. contradiction.
  - destruct H as [A B]. split; intros Ru.
    + unfold settle. destruct (ok r).
      * unfold closed, opened in *. simpl. rewrite A; auto.
      * rewrite (undo_closed _ _ _ _ _ _ _ r0). auto.
    + intros _. unfold settle. destruct (ok r).
      * unfold closed, opened in *. simpl. rewrite B; auto.
      * rewrite (undo_closed _ _ _ _ _ _ _ r0). simpl. rewrite B; auto.
  - split; auto.
Qed.

(* ------------------------------------------- what the others can write *)

(* Depth is a search over TypeAt: the question "how many variables from n
   on" is answered by looking at the type at n, and asking from n + 1 where
   there is one. *)
Definition depth_rule (n : nat) : prog :=
  Ask (TypeAt n) (fun r => match r with Wrong => Ret (Ok n) | _ => Ask (Ruled (S n)) Ret end).

Lemma depth_search join m : forall n s,
  length (scope s) = n + m -> (forall x, In x (open s) -> x < n) ->
  asked join depth_rule s (Ruled n) (Ok (n + m)) s.
Proof.
  induction m as [|m IH]; intros n s L O.
  - assert (N : ~ In n (open s)) by (intros i; specialize (O n i); lia).
    replace s with (settle s (closed s (opened n s)) (Ok (n + 0))) at 2 by (destruct s; reflexivity).
    apply asked_ruled; auto. unfold depth_rule.
    eapply run_ask; [constructor; simpl; unfold entry_reading; simpl |].
    + rewrite (proj2 (nth_error_None (scope s) n)) by lia. reflexivity.
    + rewrite Nat.add_0_r. constructor.
  - assert (N : ~ In n (open s)) by (intros i; specialize (O n i); lia).
    replace s with (settle s (closed s (opened n s)) (Ok (n + S m))) at 2 by (destruct s; reflexivity).
    apply asked_ruled; auto. unfold depth_rule.
    destruct (nth_error (scope s) n) as [b|] eqn:e; [| apply nth_error_None in e; lia].
    eapply run_ask; [constructor; simpl; unfold entry_reading; simpl; rewrite e; reflexivity |].
    eapply run_ask; [| constructor].
    replace (n + S m) with (S n + m) by lia.
    apply IH; simpl; [lia |]. intros x [i|i]; [lia | specialize (O x i); lia].
Qed.

Theorem depth_by_types join s :
  open s = [] -> asked join depth_rule s (Ruled 0) (Ok (length (scope s))) s.
Proof. intros O. apply (depth_search join (length (scope s)) 0 s); auto. rewrite O. simpl. tauto. Qed.

(* An attempt is a question whose rule is its body, and which nothing else
   asks: trying the body and asking the question give the same answer and
   leave the same state. *)
Section Attempt.
Variable join : nat -> nat -> option nat.
Variable rule : nat -> prog.
Variable q : nat.
Definition never_asked (st : step) := st <> SAsk (Ruled q).
Hypothesis rules_never_ask : forall x, only never_asked (rule x).

Definition one_more_open (s t : state) :=
  facts s = facts t /\ cells s = cells t /\ scope s = scope t /\ forces s = forces t /\
  (forall x, In x (open t) <-> x = q \/ In x (open s)).

Lemma one_more_open_simulates s p r s1 :
  run join rule s p r s1 -> only never_asked p ->
  forall t, one_more_open s t -> exists t1, run join rule t p r t1 /\ one_more_open s1 t1.
Proof.
  intros H O t A. apply (simulate join rule never_asked rules_never_ask one_more_open) with (s := s); auto;
    unfold one_more_open.
  - intros s0 t0 q0 r0 s2 [Ef [Ec [Es [Ex Eo]]]] _ e.
    destruct q0; simpl in e; try discriminate; inversion e; subst; unfold entry_reading;
      rewrite ?Ef, ?Ec, ?Es, ?Ex; eexists; (split; [reflexivity|]); unfold with_cells; simpl; auto.
  - intros s0 t0 f v [Ef [Ec [Es [Ex Eo]]]] _. unfold tell_fact. rewrite Ef.
    destruct (find (facts t0) f) as [w|]; [destruct (join w v) as [u|]; [destruct (Nat.eqb u w)|]|];
      unfold with_facts; simpl; auto.
  - intros s0 t0 p0 [Ef [Ec [Es [Ex Eo]]]] _. destruct p0; simpl; rewrite ?Es;
      [| | destruct (nth_error (scope t0) level) as [[? ? []]|] |]; simpl; auto 7.
    rewrite Ex. auto 7.
  - intros s0 t0 s2 t2 [Ef [Ec [Es [Ex Eo]]]] [Ef' [Ec' [Es' [Ex' Eo']]]]. unfold restore. simpl. auto.
  - intros s0 t0 s2 t2 [Ef [Ec [Es [Ex Eo]]]] [Ef' [Ec' [Es' [Ex' Eo']]]]. unfold with_cells. simpl. auto.
  - intros s0 t0 x [Ef [Ec [Es [Ex Eo]]]] A'. rewrite Eo.
    assert (x <> q) by (intros e; subst; apply A'; auto). tauto.
  - intros s0 t0 x [Ef [Ec [Es [Ex Eo]]]] _. unfold opened, with_open. simpl.
    split; [auto|split; [auto|split; [auto|split; [auto|]]]]. intros y. rewrite (Eo y). tauto.
  - intros s0 t0 s2 t2 [Ef [Ec [Es [Ex Eo]]]] [Ef' [Ec' [Es' [Ex' Eo']]]]. unfold closed, with_open. simpl. auto.
Qed.

Theorem attempt_is_an_unnamed_question s k r2 s2 :
  ~ In q (open s) ->
  run join rule s (Attempt (rule q) k) r2 s2 -> run join rule s (Ask (Ruled q) k) r2 s2.
Proof.
  intros N H. inversion H as [| | | | | | ? ? ? r s1 ? ? Hb Hk]; subst.
  destruct (one_more_open_simulates s (rule q) r s1 Hb (rules_never_ask q) (opened q s)) as [t1 [Ht A]].
  { unfold one_more_open, opened, with_open. simpl.
    split; [auto|split; [auto|split; [auto|split; [auto|]]]]. intros y. split; intros [e|e]; auto. }
  eapply run_ask; [apply asked_ruled; eauto |].
  replace (settle s (closed s t1) r) with (settle s s1 r); auto.
  destruct A as [Ef [Ec [Es [Ex Eo]]]]. unfold settle. destruct (ok r).
  - destruct (extent _ _ _ _ _ _ Hb) as [_ [_ e3]].
    destruct s1; unfold closed, with_open; simpl in *; subst; auto.
  - rewrite (undo_restores _ _ _ _ _ _ Hb), (undo_closed _ _ _ _ _ _ _ Ht). rewrite Ec. auto.
Qed.

End Attempt.

(* ------------------------------------------- nothing can be put in *)

Lemma tell_frame join s f v s1 :
  tell_fact join s f v = Some s1 ->
  cells s1 = cells s /\ scope s1 = scope s /\ forces s1 = forces s /\ open s1 = open s.
Proof.
  unfold tell_fact. destruct (find (facts s) f) as [w|]; [destruct (join w v) as [u|]; [destruct (Nat.eqb u w)|]|];
    intros e; inversion e; subst; auto.
Qed.

Section Net.
(* A join that is a semilattice; a fact improves where joining it with
   what it became gives what it became. *)
Variable j : nat -> nat -> nat.
Hypothesis j_comm : forall a b, j a b = j b a.
Hypothesis j_assoc : forall a b c, j (j a b) c = j a (j b c).
Hypothesis j_idem : forall a, j a a = a.
Local Abbreviation joins := (Guarantees.join j).

(* What a whole run may change, by the guarantees: every fact only
   improves, cells are only made, and what is in force and open is as
   before. *)
Definition keeps (s s' : state) : Prop :=
  (forall f v, find (facts s) f = Some v -> exists w, find (facts s') f = Some w /\ j v w = w) /\
  cells s <= cells s' /\ scope s' = scope s /\
  (forall c, inforce s' c = inforce s c) /\ (forall q, In q (open s') <-> In q (open s)).

Definition target (s' : state) (f : nat) := match find (facts s') f with Some w => w | None => 0 end.

Lemma tell_keys s' l : forall cur,
  (forall f, In f l -> find (facts s') f <> None) ->
  (forall f v, find (facts cur) f = Some v -> exists w, find (facts s') f = Some w /\ j v w = w) ->
  exists c', told_all joins cur (map (fun f => (f, target s' f)) l) = Some c' /\
    cells c' = cells cur /\ scope c' = scope cur /\ forces c' = forces cur /\ open c' = open cur /\
    (forall f, In f l -> find (facts c') f = find (facts s') f) /\
    (forall f, ~ In f l -> find (facts c') f = find (facts cur) f).
Proof.
  induction l as [|f0 l IH]; intros cur K I.
  - exists cur. simpl. repeat split; auto. intros f [].
  - simpl map. simpl told_all.
    destruct (tell_find j cur f0 (target s' f0) 0) as [c1 [e1 _]]. rewrite e1.
    assert (F1 : forall f, find (facts c1) f = if Nat.eqb f f0 then find (facts s') f0 else find (facts cur) f).
    { intros f. destruct (tell_find j cur f0 (target s' f0) f) as [c1' [e1' E]]. rewrite e1 in e1'.
      inversion e1'; subst. rewrite E. destruct (Nat.eqb f f0); auto.
      unfold target. destruct (find (facts s') f0) as [w0|] eqn:w; [| exfalso; apply (K f0); [left |]; auto].
      destruct (find (facts cur) f0) as [v0|] eqn:v; simpl; auto.
      destruct (I f0 v0 v) as [w1 [e2 e3]]. rewrite w in e2. inversion e2; subst. rewrite e3. auto. }
    destruct (IH c1) as [c' [e' [Ec [Es [Ex [Eo [Fin Fout]]]]]]].
    + intros f i. apply K. right. auto.
    + intros f v e. rewrite F1 in e. destruct (Nat.eqb f f0) eqn:x.
      * apply Nat.eqb_eq in x. subst. exists v. split; auto.
      * apply I. auto.
    + destruct (tell_frame _ _ _ _ _ e1) as [c1c [c1s [c1x c1o]]].
      exists c'. rewrite c1c, c1s, c1x, c1o in *. repeat split; auto.
      * intros f [x|x]; [| apply Fin; auto]. subst.
        destruct (in_dec Nat.eq_dec f l) as [y|y]; [apply Fin; auto |].
        rewrite Fout, F1, Nat.eqb_refl; auto.
      * intros f x. rewrite Fout, F1; [| intros y; apply x; right; auto].
        destruct (Nat.eqb f f0) eqn:y; auto. apply Nat.eqb_eq in y. subst. exfalso. apply x. left. auto.
Qed.

Lemma in_keys_found {A} (l : list (nat * A)) f : In f (map fst l) -> find l f <> None.
Proof.
  induction l as [|[f' v] l IH]; simpl; [tauto|]. intros [x|x]; destruct (Nat.eqb f f') eqn:y; try discriminate.
  - subst. rewrite Nat.eqb_refl in y. discriminate.
  - apply IH. auto.
Qed.

Lemma find_some_in {A} (l : list (nat * A)) f v : find l f = Some v -> In f (map fst l).
Proof.
  induction l as [|[f' v'] l IH]; simpl; [discriminate|].
  destruct (Nat.eqb f f') eqn:x; intros e; [apply Nat.eqb_eq in x; auto | right; auto].
Qed.

Lemma j_le_trans a b c : j a b = b -> j b c = c -> j a c = c.
Proof. intros x y. rewrite <- y. rewrite <- j_assoc, x. auto. Qed.

Lemma j_climbs a b c : joins a b = Some c -> j a c = c.
Proof. unfold Guarantees.join. intros e. inversion e; subst. rewrite <- j_assoc, j_idem. auto. Qed.

(* The changes a whole run can make are exactly those that keep the
   guarantees. *)
Theorem net_effects_exact rule s s' :
  (exists p r s'', run joins rule s p r s'' /\ alike s'' s') <-> keeps s s'.
Proof.
  split.
  - intros [p [r [s'' [H [Ff [Fc [Fs [Fx Fo]]]]]]]].
    destruct (extent _ _ _ _ _ _ H) as [e1 [e2 e3]]. destruct (grows _ _ _ _ _ _ H) as [_ c].
    pose proof (told_stays_told joins rule (fun a b => j a b = b) j_idem j_le_trans j_climbs _ _ _ _ H) as T.
    split; [|split; [|split; [|split]]].
    + intros f v e. destruct (T f v e) as [w [e' l]]. exists w. rewrite <- Ff. auto.
    + lia.
    + congruence.
    + intros cc. rewrite <- Fx. unfold inforce. rewrite e2. auto.
    + intros q. rewrite <- Fo, e3. tauto.
  - intros [Kf [Kc [Ks [Kx Ko]]]].
    destruct (tell_keys s' (map fst (facts s')) s) as [c' [e [Ec [Es [Ex [Eo [Fin Fout]]]]]]]; auto.
    { intros f i. apply in_keys_found. auto. }
    exists (tell_seq (map (fun f => (f, target s' f)) (map fst (facts s'))) (news (cells s' - cells s) (Ret (Ok 0)))).
    exists (Ok 0). exists (with_cells c' (cells c' + (cells s' - cells s))).
    split.
    + eapply tell_seq_run; eauto. apply news_run. destruct c'; constructor.
    + split; [|split; [|split; [|split]]]; simpl.
      * intros f. destruct (in_dec Nat.eq_dec f (map fst (facts s'))) as [i|n]; [apply Fin; auto |].
        rewrite Fout, (find_absent (facts s') f n); auto.
        destruct (find (facts s) f) as [v|] eqn:x; auto.
        destruct (Kf f v x) as [w [y _]]. exfalso. apply n. eapply find_some_in. eauto.
      * lia.
      * congruence.
      * intros cc. rewrite (Kx cc). unfold inforce. simpl. rewrite Ex. auto.
      * intros q. rewrite Eo, Ko. tauto.
Qed.

End Net.

(* What a bracket may change of the scope: a variable open keeps its type
   and its value, and comes to be known where nothing was; variables are
   opened after it. A value made earlier in the extent then means the
   same later in it. *)
Definition more_known (b b' : binding) : Prop :=
  type_ b = type_ b' /\ value b = value b' /\ (known b = None \/ known b' = known b).

Definition knows_more (sc sc' : list binding) : Prop :=
  length sc <= length sc' /\ Forall2 more_known sc (firstn (length sc) sc').

Fixpoint refine_puts (level : nat) (sc sc' : list binding) : list put :=
  match sc, sc' with
  | b :: rest, b' :: rest' =>
      match known b, known b' with
      | None, Some k => [Refine level k]
      | _, _ => []
      end ++ refine_puts (S level) rest rest'
  | _, _ => []
  end.

Lemma set_nth_middle {A} (pre rest : list A) x y : set_nth (pre ++ x :: rest) (length pre) y = pre ++ y :: rest.
Proof. induction pre; simpl; auto. rewrite IHpre. auto. Qed.

Lemma refine_puts_enter s sc sc' post :
  Forall2 more_known sc sc' -> forall pre,
  enter_all (refine_puts (length pre) sc sc') (with_scope s (pre ++ sc ++ post)) = Some (with_scope s (pre ++ sc' ++ post)).
Proof.
  induction 1 as [|[t d k] [t' d' k'] sc sc' M F IH]; intros; simpl; auto.
  destruct M as [Et [Ed Ek]]; simpl in *; subst.
  assert (step : forall pre', length pre' = S (length pre) ->
    enter_all (refine_puts (S (length pre)) sc sc') (with_scope s (pre' ++ sc ++ post)) = Some (with_scope s (pre' ++ sc' ++ post)))
    by (intros pre' L; rewrite <- L; apply IH).
  destruct k as [k|], k' as [k'|]; destruct Ek as [Ek|Ek]; try discriminate; try (inversion Ek; subst); simpl.
  - replace (pre ++ Binding t' d' (Some k) :: sc ++ post) with ((pre ++ [Binding t' d' (Some k)]) ++ sc ++ post)
      by (rewrite <- app_assoc; auto).
    replace (pre ++ Binding t' d' (Some k) :: sc' ++ post) with ((pre ++ [Binding t' d' (Some k)]) ++ sc' ++ post)
      by (rewrite <- app_assoc; auto).
    apply step. rewrite length_app. simpl. lia.
  - rewrite nth_error_app2, Nat.sub_diag by lia. simpl.
    rewrite set_nth_middle.
    replace (pre ++ Binding t' d' (Some k') :: sc ++ post) with ((pre ++ [Binding t' d' (Some k')]) ++ sc ++ post)
      by (rewrite <- app_assoc; auto).
    replace (pre ++ Binding t' d' (Some k') :: sc' ++ post) with ((pre ++ [Binding t' d' (Some k')]) ++ sc' ++ post)
      by (rewrite <- app_assoc; auto).
    apply step. rewrite length_app. simpl. lia.
  - replace (pre ++ Binding t' d' None :: sc ++ post) with ((pre ++ [Binding t' d' None]) ++ sc ++ post)
      by (rewrite <- app_assoc; auto).
    replace (pre ++ Binding t' d' None :: sc' ++ post) with ((pre ++ [Binding t' d' None]) ++ sc' ++ post)
      by (rewrite <- app_assoc; auto).
    apply step. rewrite length_app. simpl. lia.
  - replace (pre ++ Binding t' d' None :: sc ++ post) with ((pre ++ [Binding t' d' None]) ++ sc ++ post)
      by (rewrite <- app_assoc; auto).
    replace (pre ++ Binding t' d' None :: sc' ++ post) with ((pre ++ [Binding t' d' None]) ++ sc' ++ post)
      by (rewrite <- app_assoc; auto).
    apply step. rewrite length_app. simpl. lia.
Qed.

Definition opens_or_refines (p : put) : Prop :=
  match p with Context _ _ => False | _ => True end.

Lemma refine_puts_only sc : forall l n, Forall opens_or_refines (refine_puts n sc l).
Proof.
  induction sc as [|b sc IH]; intros [|b' l] n; simpl; auto.
  apply Forall_app. split; auto. destruct (known b), (known b'); repeat constructor.
Qed.

Lemma scope_puts_only l : forall n, Forall opens_or_refines (scope_puts n l).
Proof.
  induction l as [|b l IH]; intros n; simpl; auto.
  constructor; [unfold opening; destruct (value b); simpl; auto |].
  apply Forall_app. split; auto. destruct (known b); repeat constructor.
Qed.

Lemma more_known_trans a b c : more_known a b -> more_known b c -> more_known a c.
Proof.
  unfold more_known. intros [x1 [y1 z1]] [x2 [y2 z2]]. split; [congruence | split; [congruence |]].
  destruct (known a), (known b), (known c); intuition congruence.
Qed.

Lemma Forall2_firstn {A B} (R : A -> B -> Prop) l m n : Forall2 R l m -> Forall2 R (firstn n l) (firstn n m).
Proof. intros H. revert n. induction H; intros [|n]; simpl; constructor; auto. Qed.

Lemma Forall2_trans (l m o : list binding) :
  Forall2 more_known l m -> Forall2 more_known m o -> Forall2 more_known l o.
Proof.
  intros H. revert o. induction H; intros o H'; inversion H'; subst; constructor; eauto using more_known_trans.
Qed.

Lemma Forall2_more_known_refl l : Forall2 more_known l l.
Proof. induction l; constructor; auto. unfold more_known. auto. Qed.

Lemma knows_more_trans a b c : knows_more a b -> knows_more b c -> knows_more a c.
Proof.
  intros [L1 F1] [L2 F2]. split; [lia |].
  apply (Forall2_trans _ _ _ F1). apply (Forall2_firstn _ _ _ (length a)) in F2.
  rewrite firstn_firstn in F2. replace (Init.Nat.min (length a) (length b)) with (length a) in F2 by lia. auto.
Qed.

Lemma set_nth_same {A} (l : list A) i x : nth_error l i = Some x -> set_nth l i x = l.
Proof. revert i. induction l; intros [|i] e; simpl in *; inversion e; subst; auto. rewrite IHl; auto. Qed.

Lemma put_knows_more p s s0 : opens_or_refines p -> enter p s = Some s0 -> knows_more (scope s) (scope s0).
Proof.
  intros P e. destruct p; simpl in P; try contradiction; simpl in e.
  - inversion e; subst. simpl. split; [rewrite length_app; lia |].
    rewrite firstn_app, Nat.sub_diag, firstn_all. simpl. rewrite app_nil_r. apply Forall2_more_known_refl.
  - inversion e; subst. simpl. split; [rewrite length_app; lia |].
    rewrite firstn_app, Nat.sub_diag, firstn_all. simpl. rewrite app_nil_r. apply Forall2_more_known_refl.
  - destruct (nth_error (scope s) level) as [[t d []]|] eqn:n; inversion e; subst. simpl.
    unfold knows_more. rewrite length_set_nth, firstn_all2 by (rewrite length_set_nth; auto). split; auto.
    rewrite <- (set_nth_same _ _ _ n) at 1. apply Forall2_set; [apply Forall2_more_known_refl |].
    unfold more_known. simpl. auto.
Qed.

Lemma enter_all_knows_more ps : forall s s1,
  Forall opens_or_refines ps -> enter_all ps s = Some s1 -> knows_more (scope s) (scope s1).
Proof.
  induction ps as [|p ps IH]; intros s s1 O E; simpl in E.
  - inversion E; subst. split; auto. rewrite firstn_all. apply Forall2_more_known_refl.
  - inversion O; subst. destruct (enter p s) as [s0|] eqn:e; [|discriminate].
    apply (knows_more_trans _ (scope s0)); [eapply put_knows_more |]; eauto.
Qed.

(* Inside a bracket the scope can be made into exactly the scopes that
   know more: Bind, Define and Refine make every one of them, and no put
   makes another. *)
Theorem puts_exact s sc' :
  knows_more (scope s) sc' <->
  exists ps, Forall opens_or_refines ps /\ enter_all ps s = Some (with_scope s sc').
Proof.
  split.
  - intros [L F].
    exists (refine_puts 0 (scope s) (firstn (length (scope s)) sc') ++ scope_puts (length (scope s)) (skipn (length (scope s)) sc')).
    split.
    + apply Forall_app. split.
      * apply refine_puts_only.
      * apply scope_puts_only.
    + rewrite enter_all_app.
      pose proof (refine_puts_enter s (scope s) (firstn (length (scope s)) sc') [] F []) as R.
      simpl in R. rewrite !app_nil_r in R.
      replace (with_scope s (scope s)) with s in R by (destruct s; auto). rewrite R.
      pose proof (scope_puts_enter (skipn (length (scope s)) sc') (firstn (length (scope s)) sc') s) as P.
      rewrite firstn_length_le in P by auto. rewrite P, firstn_skipn. auto.
  - intros [ps [O E]]. pose proof (enter_all_knows_more ps s _ O E) as K. auto.
Qed.


(* ---------------------------------------- operations outside the set *)

(* Each operation outside the set makes a change that breaks a named
   guarantee, so by `net_effects_exact` and `puts_exact` no program of
   the verbs makes it. The join here keeps the larger of two answers. *)
Definition one_fact (v : nat) := State [(0, v)] 0 [] [] [].

Lemma max_laws :
  (forall a b, Nat.max a b = Nat.max b a) /\ (forall a b c, Nat.max (Nat.max a b) c = Nat.max a (Nat.max b c)) /\
  (forall a, Nat.max a a = a).
Proof. split; [apply Nat.max_comm | split; [intros; symmetry; apply Nat.max_assoc | apply Nat.max_id]]. Qed.

Theorem outside_operations_break_guarantees :
  (* overwriting an answer: what was told does not stay told *)
  ~ keeps Nat.max (one_fact 1) (one_fact 0) /\
  (* forgetting a fact *)
  ~ keeps Nat.max (one_fact 1) (State [] 0 [] [] []) /\
  (* forgetting a cell: a name would be given twice *)
  ~ keeps Nat.max (State [] 1 [] [] []) (State [] 0 [] [] []) /\
  (* putting with no extent: what is put outlives it *)
  ~ keeps Nat.max (State [] 0 [] [] []) (State [] 0 [Binding 0 None None] [] []) /\
  (* closing a variable inside its extent *)
  ~ knows_more [Binding 0 None None] [] /\
  (* changing the type of a variable open *)
  ~ knows_more [Binding 1 None None] [Binding 2 None None] /\
  (* refining what is already known *)
  ~ knows_more [Binding 0 None (Some 1)] [Binding 0 None (Some 2)] /\
  (* putting back the scope a part was asked in, where it differs below
     (`Under` with a scope of its own) *)
  ~ knows_more [Binding 1 None None] [Binding 2 None None; Binding 0 None None].
Proof.
  unfold keeps, knows_more, more_known; simpl.
  repeat split; intros H.
  - destruct H as [K _]. destruct (K 0 1 eq_refl) as [w [e m]]. inversion e; subst. discriminate.
  - destruct H as [K _]. destruct (K 0 1 eq_refl) as [w [e m]]. discriminate.
  - destruct H as [_ [C _]]. lia.
  - destruct H as [_ [_ [S _]]]. discriminate.
  - destruct H as [L _]. simpl in L. lia.
  - destruct H as [_ F]. inversion F as [|? ? ? ? [T _]]; subst. discriminate.
  - destruct H as [_ F]. inversion F as [|? ? ? ? [_ [_ [K|K]]]]; subst; discriminate.
  - destruct H as [_ F]. inversion F as [|? ? ? ? [T _]]; subst. discriminate.
Qed.

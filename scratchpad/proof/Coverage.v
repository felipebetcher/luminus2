(* Coverage: the readings see the whole state, the writers reach every
   state, and so any operation on the state is a program of the verbs.

   1. `readings_decide`: two states the readings cannot tell apart behave
      alike under every program.
   2. `readings_separate`: two states every program treats alike are
      alike to the readings. With 1, the readings are exactly what can be
      known of the state: nothing is hidden from them, and they show
      nothing a program could not act on.
   3. `told_reaches` and `puts_reach`: every store of facts, every count of
      cells, every scope and every set of contexts in force is reached
      by the verbs.
   4. `every_operation_is_a_program`: an operation that reads finitely
      many readings and then tells facts and gives a result is the run of
      a program of the verbs. A new feature needs new questions (data),
      never a new verb, to read and write the state. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Model.
Import ListNotations.

(* What is in force for a slot, as `InForce` reads it. *)
Definition inforce (s : state) (c : nat) : option nat :=
  match find (forces s) c with Some o => o | None => None end.

Definition alike (s t : state) : Prop :=
  (forall f, find (facts s) f = find (facts t) f) /\
  cells s = cells t /\
  scope s = scope t /\
  (forall c, inforce s c = inforce t c) /\
  (forall q, In q (open s) <-> In q (open t)).

Lemma alike_refl s : alike s s.
Proof. repeat split; auto. Qed.

Lemma alike_facts s t l m :
  alike s t -> (forall f, find l f = find m f) -> alike (with_facts s l) (with_facts t m).
Proof. intros [? [? [? [? ?]]]] ?. split; [|split; [|split; [|split]]]; simpl; auto. Qed.

Lemma alike_scope s t c : alike s t -> alike (with_scope s c) (with_scope t c).
Proof. intros [? [? [? [? ?]]]]. split; [|split; [|split; [|split]]]; simpl; auto. Qed.

Lemma alike_cells s t n : alike s t -> alike (with_cells s n) (with_cells t n).
Proof. intros [? [? [? [? ?]]]]. split; [|split; [|split; [|split]]]; simpl; auto. Qed.

Lemma alike_forces s t x y :
  alike s t -> (forall c, inforce (with_forces s x) c = inforce (with_forces t y) c) ->
  alike (with_forces s x) (with_forces t y).
Proof. intros [? [? [? [? ?]]]] ?. split; [|split; [|split; [|split]]]; simpl; auto. Qed.

Section Decide.
Variable join : nat -> nat -> option nat.
Variable rule : nat -> prog.

Lemma reading_alike s t q r s1 :
  alike s t -> reading s q = Some (r, s1) -> exists t1, reading t q = Some (r, t1) /\ alike s1 t1.
Proof.
  intros A e. pose proof A as [Hf [Hc [Hs [Hx Ho]]]].
  destruct q; simpl in e; try discriminate; inversion e; subst; clear e; simpl;
    unfold entry_reading; try rewrite Hs; try rewrite Hf; eauto.
  - exists t. split; auto. f_equal. f_equal. f_equal.
    specialize (Hx slot). unfold inforce in Hx.
    destruct (find (forces s1) slot) as [[]|], (find (forces t) slot) as [[]|]; simpl in *;
      subst; try discriminate; try congruence; auto.
  - exists (with_cells t (S (cells t))). rewrite Hc. split; auto. apply alike_cells; auto.
Qed.

Lemma tell_alike s t f v :
  alike s t ->
  match tell_fact join s f v, tell_fact join t f v with
  | Some s1, Some t1 => alike s1 t1
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros A. pose proof A as [Hf _]. unfold tell_fact. rewrite <- (Hf f).
  destruct (find (facts s) f) as [w|].
  - destruct (join w v) as [u|]; auto. destruct (Nat.eqb u w); auto.
    apply alike_facts; auto. intros f'. simpl. destruct (Nat.eqb f' f); auto.
  - apply alike_facts; auto. intros f'. simpl. destruct (Nat.eqb f' f); auto.
Qed.

Lemma enter_alike s t p :
  alike s t ->
  match enter p s, enter p t with
  | Some s1, Some t1 => alike s1 t1
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros A. pose proof A as [Hf [Hc [Hs [Hx Ho]]]].
  destruct p; simpl; rewrite <- ?Hs.
  - apply alike_scope; auto.
  - apply alike_scope; auto.
  - destruct (nth_error (scope s) level) as [[t' d []]|]; auto. apply alike_scope; auto.
  - apply alike_forces; auto. intros c. unfold inforce in *. simpl. destruct (Nat.eqb c slot); auto.
Qed.

Theorem readings_decide :
  forall s p r s1, run join rule s p r s1 ->
  forall t, alike s t -> exists t1, run join rule t p r t1 /\ alike s1 t1.
Proof.
  apply (run_mut join rule
    (fun s p r s1 _ => forall t, alike s t -> exists t1, run join rule t p r t1 /\ alike s1 t1)
    (fun s q r s1 _ => forall t, alike s t -> exists t1, asked join rule t q r t1 /\ alike s1 t1)).
  - intros s r t A. exists t. split; [constructor | auto].
  - intros s q k r s1 r2 s2 _ IH1 _ IH2 t A.
    destruct (IH1 t A) as [t1 [H1 A1]]. destruct (IH2 t1 A1) as [t2 [H2 A2]].
    exists t2. split; [econstructor; eauto | auto].
  - intros s f v k s1 r2 s2 e _ IH t A.
    pose proof (tell_alike s t f v A) as T. rewrite e in T.
    destruct (tell_fact join t f v) as [t1|] eqn:et; [|contradiction].
    destruct (IH t1 T) as [t2 [H2 A2]]. exists t2. split; [eapply run_tell; eauto | auto].
  - intros s f v k r2 s2 e _ IH t A.
    pose proof (tell_alike s t f v A) as T. rewrite e in T.
    destruct (tell_fact join t f v) as [t1|] eqn:et; [contradiction|].
    destruct (IH t A) as [t2 [H2 A2]]. exists t2. split; [eapply run_tell_refused; eauto | auto].
  - intros s p body k s0 r s1 r2 s2 e _ IH1 _ IH2 t A.
    pose proof (enter_alike s t p A) as T. rewrite e in T.
    destruct (enter p t) as [t0|] eqn:et; [|contradiction].
    destruct (IH1 t0 T) as [t1 [H1 A1]].
    assert (AR : alike (restore s s1) (restore t t1)).
    { destruct A as [Hf [Hc [Hs [Hx Ho]]]], A1 as [Hf1 [Hc1 [Hs1 [Hx1 Ho1]]]].
      split; [|split; [|split; [|split]]]; unfold inforce in *; simpl; auto. }
    destruct (IH2 _ AR) as [t2 [H2 A2]]. exists t2. split; [eapply run_put; eauto | auto].
  - intros s p body k r2 s2 e _ IH t A.
    pose proof (enter_alike s t p A) as T. rewrite e in T.
    destruct (enter p t) as [t0|] eqn:et; [contradiction|].
    destruct (IH t A) as [t2 [H2 A2]]. exists t2. split; [eapply run_put_refused; eauto | auto].
  - intros s body k r s1 r2 s2 Hb IH1 _ IH2 t A.
    destruct (IH1 t A) as [t1 [H1 A1]].
    assert (AS : alike (settle s s1 r) (settle t t1 r)).
    { unfold settle. destruct (ok r) eqn:o; auto.
      rewrite (undo_restores join rule _ _ _ _ Hb), (undo_restores join rule _ _ _ _ H1).
      destruct A as [Hf [Hc [Hs [Hx Ho]]]], A1 as [Hf1 [Hc1 [Hs1 [Hx1 Ho1]]]].
      split; [|split; [|split; [|split]]]; unfold inforce in *; simpl; auto. }
    destruct (IH2 _ AS) as [t2 [H2 A2]]. exists t2. split; [eapply run_attempt; eauto | auto].
  - intros s q r s1 e t A. destruct (reading_alike s t q r s1 A e) as [t1 [e1 A1]].
    exists t1. split; [constructor; auto | auto].
  - intros s q r s1 n Hb IH t A.
    assert (n' : ~ In q (open t)). { destruct A as [_ [_ [_ [_ Ho]]]]. rewrite <- Ho. auto. }
    assert (AO : alike (opened q s) (opened q t)).
    { destruct A as [Hf [Hc [Hs [Hx Ho]]]]. unfold opened, with_open, inforce in *.
      split; [|split; [|split; [|split]]]; unfold inforce in *; simpl; auto.
      intros x. split; intros [?|?]; auto; right; apply Ho; auto. }
    destruct (IH _ AO) as [t1 [H1 A1]].
    exists (settle t (closed t t1) r). split; [apply asked_ruled; auto |].
    unfold settle. destruct (ok r) eqn:o.
    + destruct A as [Hf [Hc [Hs [Hx Ho]]]], A1 as [Hf1 [Hc1 [Hs1 [Hx1 Ho1]]]].
      split; [|split; [|split; [|split]]]; unfold inforce in *; simpl; auto.
    + rewrite (undo_closed _ _ _ _ _ _ _ Hb), (undo_closed _ _ _ _ _ _ _ H1).
      destruct A1 as [_ [Hc1 _]]. rewrite Hc1. apply alike_cells; auto.
  - intros s q i t A. exists t. split; [| auto].
    apply asked_cycle. destruct A as [_ [_ [_ [_ Ho]]]]. apply Ho. auto.
Qed.

End Decide.

(* ------------------------------------------------------- separation *)

(* What every program, under every rule, gives the same on both. *)
Definition indistinct (join : nat -> nat -> option nat) (s t : state) : Prop :=
  forall rule p r s1, run join rule s p r s1 -> exists t1, run join rule t p r t1.

Lemma ask_once join rule s q r s1 :
  reading s q = Some (r, s1) -> run join rule s (Ask q Ret) r s1.
Proof. intros e. eapply run_ask; [constructor; eauto | constructor]. Qed.

Lemma ask_result join s t q r s1 :
  indistinct join s t -> reading s q = Some (r, s1) ->
  forall r' t1, reading t q = Some (r', t1) -> r = r'.
Proof.
  intros I e r' t1 e'. destruct (I (fun _ => Ret Wrong) (Ask q Ret) r s1 (ask_once _ _ _ _ _ _ e)) as [t2 H].
  inversion H as [| ? ? ? r2 ? ? ? Ha Hk | | | | |]; subst. inversion Hk; subst.
  inversion Ha as [? ? ? ? Hr | ? ? ? ? n Hb | ]; subst.
  - congruence.
  - simpl in e; discriminate.
  - simpl in e; discriminate.
Qed.

Lemma code_injective a b : code a = code b -> a = b.
Proof. destruct a, b; simpl; congruence. Qed.

Lemma bindings_equal (l m : list binding) :
  length l = length m ->
  (forall i, option_map type_ (nth_error l i) = option_map type_ (nth_error m i)) ->
  (forall i, option_map (fun b => code (value b)) (nth_error l i) = option_map (fun b => code (value b)) (nth_error m i)) ->
  (forall i, option_map (fun b => code (known b)) (nth_error l i) = option_map (fun b => code (known b)) (nth_error m i)) ->
  l = m.
Proof.
  revert m. induction l as [|[t v k] l IH]; intros [|[t' v' k'] m]; simpl; intros L T V K; try discriminate; auto.
  specialize (T 0) as T0. specialize (V 0) as V0. specialize (K 0) as K0. simpl in *.
  inversion T0. inversion V0 as [V1]. inversion K0 as [K1].
  apply code_injective in V1. apply code_injective in K1. subst. f_equal.
  apply IH; auto; intros i; [apply (T (S i)) | apply (V (S i)) | apply (K (S i))].
Qed.

Lemma entry_option s l see :
  entry_reading s l see = match option_map see (nth_error (scope s) l) with Some x => Ok x | None => Wrong end.
Proof. unfold entry_reading. destruct (nth_error (scope s) l); auto. Qed.

Lemma option_of_result (a b : option nat) :
  match a with Some x => Ok x | None => Wrong end = match b with Some x => Ok x | None => Wrong end -> a = b.
Proof. destruct a, b; simpl; congruence. Qed.

Theorem readings_separate join s t : indistinct join s t -> alike s t.
Proof.
  intros I.
  assert (R : forall q r s1 r' t1, reading s q = Some (r, s1) -> reading t q = Some (r', t1) -> r = r')
    by (intros; eapply ask_result; eauto).
  repeat split.
  - intros f. specialize (R (Fact f)). simpl in R.
    specialize (R _ _ _ _ eq_refl eq_refl).
    destruct (find (facts s) f), (find (facts t) f); congruence.
  - specialize (R NewCell). simpl in R. specialize (R _ _ _ _ eq_refl eq_refl). congruence.
  - apply bindings_equal.
    + specialize (R Depth). simpl in R. specialize (R _ _ _ _ eq_refl eq_refl). congruence.
    + intros i. specialize (R (TypeAt i)). simpl in R. specialize (R _ _ _ _ eq_refl eq_refl).
      rewrite !entry_option in R. apply option_of_result; auto.
    + intros i. specialize (R (ValueAt i)). simpl in R. specialize (R _ _ _ _ eq_refl eq_refl).
      rewrite !entry_option in R. apply option_of_result; auto.
    + intros i. specialize (R (KnownAt i)). simpl in R. specialize (R _ _ _ _ eq_refl eq_refl).
      rewrite !entry_option in R. apply option_of_result; auto.
  - intros c. specialize (R (InForce c)). simpl in R. specialize (R _ _ _ _ eq_refl eq_refl).
    unfold inforce. inversion R as [R'].
    destruct (find (forces s) c) as [[]|], (find (forces t) c) as [[]|]; simpl in R'; congruence.
  - intros i. (* A question open is one asking refuses; one not open, under the
         rule that answers at once, is answered. *)
      destruct (I (fun _ => Ret (Ok 0)) (Ask (Ruled q) Ret) Wrong s) as [t1 H].
      { eapply run_ask; [apply asked_cycle; auto | constructor]. }
      inversion H as [| ? ? ? r' ? ? ? Ha Hk | | | | |]; subst.
      inversion Hk; subst.
      inversion Ha as [? ? ? ? Hr | ? ? ? ? n Hb | ]; subst; [simpl in Hr; discriminate | | auto].
      inversion Hb.
  - intros i. destruct (in_dec Nat.eq_dec q (open s)) as [|n]; auto. exfalso.
      destruct (I (fun _ => Ret (Ok 0)) (Ask (Ruled q) Ret) (Ok 0) (closed s (opened q s))) as [t1 H].
      { eapply run_ask; [| constructor].
        change (closed s (opened q s)) with (settle s (closed s (opened q s)) (Ok 0)).
        apply asked_ruled; auto. constructor. }
      inversion H as [| ? ? ? r' ? ? ? Ha Hk | | | | |]; subst.
      inversion Hk; subst.
      inversion Ha as [? ? ? ? Hr | ? ? ? ? n' Hb | ]; subst; [simpl in Hr; discriminate | contradiction].
Qed.

(* ------------------------------------------------------------ reach *)

(* Telling a list of facts, the last first, so that the log is the list. *)
Fixpoint tells (ws : list (nat * nat)) (k : prog) : prog :=
  match ws with
  | [] => k
  | (f, v) :: rest => tells rest (Tell f v (fun r => if ok r then k else Ret r))
  end.

Fixpoint news (n : nat) (k : prog) : prog :=
  match n with 0 => k | S n => Ask NewCell (fun _ => news n k) end.

Lemma find_absent {A} (l : list (nat * A)) f : ~ In f (map fst l) -> find l f = None.
Proof.
  induction l as [|[f' v] l IH]; simpl; auto. intros n.
  destruct (Nat.eqb f f') eqn:e; [apply Nat.eqb_eq in e; subst; tauto | apply IH; tauto].
Qed.

Lemma find_app_none {A} (l m : list (nat * A)) f :
  ~ In f (map fst l) -> find m f = None -> find (l ++ m) f = None.
Proof.
  induction l as [|[f' v] l IH]; simpl; auto. intros n e.
  destruct (Nat.eqb f f') eqn:x; [apply Nat.eqb_eq in x; subst; tauto | apply IH; tauto].
Qed.

Lemma tells_run join rule ws : forall k s r s2,
  NoDup (map fst ws) -> (forall f, In f (map fst ws) -> find (facts s) f = None) ->
  run join rule (with_facts s (ws ++ facts s)) k r s2 -> run join rule s (tells ws k) r s2.
Proof.
  induction ws as [|[f v] ws IH]; simpl; intros k s r s2 D A H.
  - destruct s; exact H.
  - inversion D as [|? ? n D']; subst. apply IH; auto.
    eapply run_tell.
    + unfold tell_fact. simpl. rewrite find_app_none; auto.
    + simpl. exact H.
Qed.

Lemma news_run join rule n : forall k s r s2,
  run join rule (with_cells s (cells s + n)) k r s2 -> run join rule s (news n k) r s2.
Proof.
  induction n as [|n IH]; simpl; intros k s r s2 H.
  - rewrite Nat.add_0_r in H. destruct s; exact H.
  - eapply run_ask; [constructor; reflexivity |]. apply IH. simpl.
    rewrite <- plus_n_Sm in H. exact H.
Qed.

(* Every store of facts (each fact once) and every count of cells is
   reached from the empty one, whatever is in force. *)
Theorem told_reaches join rule ws n sc x o :
  NoDup (map fst ws) ->
  run join rule (State [] 0 sc x o) (tells ws (news n (Ret (Ok 0)))) (Ok 0) (State ws n sc x o).
Proof.
  intros D. apply tells_run; auto. apply news_run. simpl. rewrite app_nil_r. constructor.
Qed.

Fixpoint enter_all (ps : list put) (s : state) : option state :=
  match ps with
  | [] => Some s
  | p :: rest => match enter p s with Some s1 => enter_all rest s1 | None => None end
  end.

Definition opening (b : binding) : put :=
  match value b with None => Bind (type_ b) | Some v => Define (type_ b) v end.

Fixpoint scope_puts (level : nat) (sc : list binding) : list put :=
  match sc with
  | [] => []
  | b :: rest =>
      opening b :: (match known b with Some k => [Refine level k] | None => [] end)
        ++ scope_puts (S level) rest
  end.

Lemma enter_all_app ps qs s :
  enter_all (ps ++ qs) s = match enter_all ps s with Some s1 => enter_all qs s1 | None => None end.
Proof.
  revert s. induction ps as [|p ps IH]; simpl; intros s; auto.
  destruct (enter p s); auto.
Qed.

Lemma set_nth_last {A} (l : list A) a b : set_nth (l ++ [a]) (length l) b = l ++ [b].
Proof. induction l; simpl; auto. rewrite IHl. auto. Qed.

Lemma scope_puts_enter sc : forall pre s,
  enter_all (scope_puts (length pre) sc) (with_scope s pre) = Some (with_scope s (pre ++ sc)).
Proof.
  induction sc as [|[t v k] sc IH]; simpl; intros pre s.
  - rewrite app_nil_r. auto.
  - assert (O : enter (opening (Binding t v k)) (with_scope s pre) = Some (with_scope s (pre ++ [Binding t v None]))).
    { unfold opening. destruct v; simpl; auto. }
    rewrite O. replace (pre ++ Binding t v k :: sc) with ((pre ++ [Binding t v k]) ++ sc)
      by (rewrite <- app_assoc; auto).
    destruct k as [k|]; simpl.
    + rewrite nth_error_app2, Nat.sub_diag by lia. simpl.
      rewrite set_nth_last.
      replace (S (length pre)) with (length (pre ++ [Binding t v (Some k)])) by (rewrite length_app; simpl; lia).
      apply (IH (pre ++ [Binding t v (Some k)]) s).
    + replace (S (length pre)) with (length (pre ++ [Binding t v None])) by (rewrite length_app; simpl; lia).
      apply (IH (pre ++ [Binding t v None]) s).
Qed.

Lemma contexts_enter x : forall s,
  enter_all (map (fun cv => Context (fst cv) (snd cv)) (rev x)) s = Some (with_forces s (x ++ forces s)).
Proof.
  induction x as [|[c v] x IH]; simpl; intros s.
  - destruct s; auto.
  - rewrite map_app, enter_all_app, IH. simpl. auto.
Qed.

(* Every scope and every set of contexts in force is entered by putting,
   from where nothing is. *)
Theorem puts_reach sc x s :
  scope s = [] -> forces s = [] ->
  exists ps, enter_all ps s = Some (State (facts s) (cells s) sc x (open s)).
Proof.
  intros Hs Hx.
  exists (scope_puts 0 sc ++ map (fun cv => Context (fst cv) (snd cv)) (rev x)).
  rewrite enter_all_app.
  pose proof (scope_puts_enter sc [] s) as E. simpl in E.
  replace (with_scope s []) with s in E by (destruct s; simpl in *; subst; auto).
  rewrite E, contexts_enter. simpl. rewrite Hx, app_nil_r. auto.
Qed.

(* ------------------------------------------------ every operation *)

(* A reading that changes nothing. *)
Definition pure (q : question) : Prop :=
  match q with Ruled _ | NewCell => False | _ => True end.

Definition answer_of (s : state) (q : question) : result :=
  match reading s q with Some (r, _) => r | None => Wrong end.

Fixpoint ask_all (qs : list question) (k : list result -> prog) : prog :=
  match qs with
  | [] => k []
  | q :: rest => Ask q (fun r => ask_all rest (fun rs => k (r :: rs)))
  end.

Fixpoint tell_seq (ws : list (nat * nat)) (k : prog) : prog :=
  match ws with
  | [] => k
  | (f, v) :: rest => Tell f v (fun r => if ok r then tell_seq rest k else Ret r)
  end.

Fixpoint told_all join (s : state) (ws : list (nat * nat)) : option state :=
  match ws with
  | [] => Some s
  | (f, v) :: rest => match tell_fact join s f v with Some s1 => told_all join s1 rest | None => None end
  end.

(* An operation: it reads some readings, and from what they give says what
   to tell and what to give. *)
Definition realize (qs : list question) (g : list result -> list (nat * nat) * result) : prog :=
  ask_all qs (fun rs => tell_seq (fst (g rs)) (Ret (snd (g rs)))).

Lemma pure_reading s q : pure q -> reading s q = Some (answer_of s q, s).
Proof. destruct q; simpl; intros P; try contradiction; auto. Qed.

Lemma ask_all_run join rule qs : forall k s r s2,
  Forall pure qs -> run join rule s (k (map (answer_of s) qs)) r s2 -> run join rule s (ask_all qs k) r s2.
Proof.
  induction qs as [|q qs IH]; simpl; intros k s r s2 P H; auto.
  inversion P; subst. eapply run_ask; [constructor; apply pure_reading; auto |].
  apply (IH (fun rs => k (answer_of s q :: rs))); auto.
Qed.

Lemma tell_seq_run join rule ws : forall s s1 k r s2,
  told_all join s ws = Some s1 -> run join rule s1 k r s2 -> run join rule s (tell_seq ws k) r s2.
Proof.
  induction ws as [|[f v] ws IH]; simpl; intros s s1 k r s2 T H.
  - inversion T; subst; auto.
  - destruct (tell_fact join s f v) as [s'|] eqn:e; [|discriminate].
    eapply run_tell; eauto. simpl. eapply IH; eauto.
Qed.

(* Any operation that reads finitely many readings and then tells facts
   is the run of a program of the verbs. *)
Theorem every_operation_is_a_program join rule qs g s s1 :
  Forall pure qs ->
  told_all join s (fst (g (map (answer_of s) qs))) = Some s1 ->
  run join rule s (realize qs g) (snd (g (map (answer_of s) qs))) s1.
Proof.
  intros P T. unfold realize. apply ask_all_run; auto.
  eapply tell_seq_run; eauto. constructor.
Qed.

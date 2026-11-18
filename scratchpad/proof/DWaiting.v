(* Waiting in place, over the design.

   - `never_bounded`: a run with no budget never stops on a bound; only
     the budget makes one (DBounds.v).
   - `checked_frame`: a check, decided or kept, takes one step of the
     place and leaves the scope, the contexts and the questions open as
     they were.
   - `waiting_is_in_place`: a check of stage 0 that waits on a fact,
     kept, and woken when the fact is told, ends where telling the fact
     first and then checking ends: the same outcome, but for the place a
     refused tell names (the tell is a step later when the check was kept
     first), and the same facts. This is Waiting.v's `waiting_is_in_place`
     over the design's own run; what a kept check must hold for it (its
     question, the answer told, the fact it waits on, where it was told)
     is what `pending` holds. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore DSimulate.
Import ListNotations.

Section Waiting.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Local Abbreviation run := (run improve final cells_of rule declare).
Local Abbreviation asked := (asked improve final cells_of rule declare).
Local Abbreviation checked := (checked improve final cells_of rule declare).

Lemma settled_bounded s1 o : o <> Stops Bounded -> settled s1 o <> Stops Bounded.
Proof.
  unfold settled, settles. intros H E.
  destruct o as [[v|d]|[f| |a b p]]; try (destruct (waits_outside s1 (waiting s1))); try discriminate; auto.
Qed.

Theorem never_bounded : forall s p o s1, run s p o s1 -> o <> Stops Bounded.
Proof.
  apply (run_induction improve final cells_of rule declare
    (fun s p o s1 _ => o <> Stops Bounded) (fun s p o s1 _ => o <> Stops Bounded)
    (fun s o s1 _ => o <> Stops Bounded) (fun s q o s1 _ => o <> Stops Bounded)
    (fun s q a o s1 _ => o <> Stops Bounded) (fun s q us a o s1 _ => o <> Stops Bounded)
    (fun s cs o s1 _ => o <> Stops Bounded)); intros; try discriminate; auto.
  all: try (apply settled_bounded; auto; destruct o as [r0|t0]; [discriminate | auto]; fail).
  all: try (apply settled_bounded; auto; fail).
  - destruct q; simpl in e; inversion e; subst; clear e;
      repeat match goal with |- (match ?x with _ => _ end) <> _ => destruct x end; discriminate.
Qed.

Lemma asked_ruled_frame s q us o u :
  asked s (Ruled q us) o u ->
  place u = advance (place s) /\ scope u = scope s /\ forces u = forces s /\ open u = open s /\ mark u = mark s.
Proof.
  intros H. inversion H; subst.
  - match goal with e : reading _ _ _ _ = _ |- _ => simpl in e; discriminate end.
  - match goal with R : rounds _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct (extent_rounds improve final cells_of rule declare _ _ _ _ _ R) as [_ [X [M _]]];
      destruct (refused r); [rewrite (undo_closed_rounds improve final cells_of rule declare _ _ _ _ _ _ R) |] end;
      unfold closed, with_place, viewed in *; simpl in *; auto.
  - match goal with R : rounds _ _ _ _ _ _ _ _ _ _ |- _ => rewrite (undo_closed_rounds improve final cells_of rule declare _ _ _ _ _ _ R) end. auto.
  - match goal with R : rounds _ _ _ _ _ _ _ _ _ _ |- _ => rewrite (undo_closed_rounds improve final cells_of rule declare _ _ _ _ _ _ R) end. auto.
  - auto.
  - auto.
  - auto.
Qed.

Lemma checked_frame s q us a o u :
  checked s q us a o u ->
  place u = advance (place s) /\ scope u = scope s /\ forces u = forces s /\ open u = open s /\ mark u = mark s.
Proof.
  intros H. inversion H; subst; first [unfold keep, with_place; simpl; auto; fail | eapply asked_ruled_frame; eauto].
Qed.

Lemma tell_none_facts a b k v :
  facts a = facts b -> tell_fact improve a k v = None -> tell_fact improve b k v = None.
Proof.
  unfold tell_fact. intros E. rewrite E.
  destruct (find (facts b) k) as [w|]; [destruct (improve k w v) as [x|]; [destruct (Nat.eqb x w)|]|]; auto; discriminate.
Qed.

Lemma state_eq s t :
  facts s = facts t -> place s = place t -> scope s = scope t -> forces s = forces t ->
  open s = open t -> waiting s = waiting t -> mark s = mark t -> s = t.
Proof. destruct s, t; simpl; intros; subst; reflexivity. Qed.

Lemma same_check_refl c : same_check c c = true.
Proof.
  unfold same_check. induction (at_place c) as [|x l IH]; simpl; [reflexivity | rewrite Nat.eqb_refl; exact IH].
Qed.

Lemma kept_alone s c : waiting s = [c] -> still_kept s c = true.
Proof. intros W. unfold still_kept. rewrite W. simpl. rewrite same_check_refl, Nat.eqb_refl. reflexivity. Qed.

Lemma outcome_alike_refl o : outcome_alike o o.
Proof. destruct o as [r|[f| |a b p]]; simpl; auto. Qed.

(* A check that waits on a fact, kept, and the fact told, woken, is the
   fact told and the check run: the same outcome but for the place a
   refused tell names (the tell is a step later when the check was kept
   first), and the same facts. *)
Theorem waiting_is_in_place s q us a g v k f0 s0 o s2 :
  waiting s = [] -> stage (declare q) = 0 -> fact_code g = f0 ->
  asked s (Ruled q us) (Stops (Waits f0)) s0 ->
  run s (Tell g v (Check q us a k)) o s2 ->
  exists o' s2', run s (Check q us a (Tell g v k)) o' s2' /\ outcome_alike o o' /\ facts s2' = facts s2.
Proof.
  intros W St G A H.
  set (c := Pending q a (Some f0) (scope s) (forces s) (open s) us (place s)).
  set (K := keep (with_place s (advance (place s))) c).
  assert (Kc : checked s q us a (Gives (Ok 0)) K) by (apply checked_kept with (s1 := s0); exact A).
  inversion H; subst.
  - (* the tell stands and wakes nothing; then the check *)
    match goal with T : told _ _ _ _ _ = Some ?x |- _ => rename x into t1; rename T into Tt end.
    match goal with Wk : wake _ _ _ _ _ t1 _ _ ?x |- _ => rename x into t2; rename Wk into Wt end.
    match goal with R : run t2 (Check _ _ _ _) _ _ |- _ => rename R into Rc end.
    pose proof (told_tell improve cells_of _ _ _ _ Tt) as Tf.
    destruct (tell_frame improve _ _ _ _ Tf) as [[S1 [X1 [O1 M1]]] [W1 P1]].
    assert (E : woken t1 (fact_code g) = []) by (unfold woken; rewrite W1, W; reflexivity).
    rewrite E in Wt. inversion Wt; subst t2.
    (* the same tell from the kept state *)
    assert (TK : tell_fact improve K (fact_code g) v =
                 Some (State (facts t1) (advance (place s)) (scope s) (forces s) (open s) [c] (mark s))).
    { revert Tf. unfold tell_fact, K, keep, with_place. simpl.
      destruct (find (facts s) (fact_code g)) as [w|];
        [destruct (improve (fact_code g) w v) as [x|]; [destruct (Nat.eqb x w)|]|];
        intros e; inversion e; subst; simpl; try rewrite W; reflexivity. }
    assert (TKd : told improve cells_of K g v =
                  Some (State (facts t1) (advance (place s)) (scope s) (forces s) (open s) [c] (mark s))).
    { revert Tt. unfold told. destruct (andb (made_inside s g) (holds_no_hole cells_of g v)) eqn:Mt; [| discriminate].
      intros _. assert (EK : andb (made_inside K g) (holds_no_hole cells_of g v) = true) by exact Mt.
      rewrite EK. exact TK. }
    assert (Key : exists K1, told improve cells_of K g v = Some K1 /\ rescope K1 c = t1 /\ woken K1 (fact_code g) = [c] /\
                 facts K1 = facts t1 /\ place K1 = advance (place s) /\ scope K1 = scope s /\ forces K1 = forces s /\
                 open K1 = open s /\ mark K1 = mark s /\ waiting K1 = [c]).
    { exists (State (facts t1) (advance (place s)) (scope s) (forces s) (open s) [c] (mark s)).
      repeat split; auto.
      - unfold rescope. simpl. rewrite same_check_refl. simpl. apply state_eq; simpl; congruence.
      - unfold woken; simpl; rewrite ?Nat.eqb_refl; reflexivity. }
    destruct Key as [K1 (TKd' & Rs & Wk & Fk & Pk & Sk & Xk & Ok1 & Mk & Wk1)].
    revert TKd' Rs Wk Fk Pk Sk Xk Ok1 Mk Wk1.
    inversion Rc; subst; intros TKd' Rs Wk Fk Pk Sk Xk Ok1 Mk Wk1.
    + (* the check passes or is kept *)
      match goal with X : checked _ _ _ _ (Gives (Ok 0)) ?x, Y : run ?x k _ _ |- _ => rename x into u; rename X into Ck; rename Y into Rk end.
      destruct (checked_frame _ _ _ _ _ _ Ck) as [Pu [Su [Xu [Ou Mu]]]].
      assert (B : back K1 u = u).
      { unfold back. apply state_eq; simpl; auto; congruence. }
      exists o, s2. split; [| split; [apply outcome_alike_refl | reflexivity]].
      eapply run_check; [exact St | exact Kc |].
      eapply run_tell; [exact TKd' | |].
      * rewrite Wk. eapply wake_some; [apply kept_alone; exact Wk1 | exact St | rewrite Rs; exact Ck | rewrite B; apply wake_none].
      * exact Rk.
    + (* the check stops *)
      match goal with X : checked _ _ _ _ (Stops ?t) ?x |- _ => rename x into u; rename X into Ck; rename t into t0 end.
      exists (Stops t0), (back K1 u). split; [| split; [apply outcome_alike_refl | reflexivity]].
      eapply run_check; [exact St | exact Kc |].
      eapply run_tell_wake_stops; [exact TKd' |].
      rewrite Wk. eapply wake_stops; [apply kept_alone; exact Wk1 | exact St | rewrite Rs; exact Ck].
    + (* a check of a later stage *)
      lia.
  - (* the waking stops: nothing is kept, so it cannot *)
    match goal with T : told _ _ _ _ _ = Some ?t1, Wk : wake _ _ _ _ _ _ _ (Stops _) _ |- _ =>
      destruct (tell_frame improve _ _ _ _ (told_tell improve cells_of _ _ _ _ T)) as [_ [Wf _]]; unfold woken in Wk; rewrite Wf, W in Wk; inversion Wk end.
  - (* the tell is refused *)
    match goal with T : told _ _ _ _ _ = None |- _ => rename T into Tn0 end.
    assert (Tn : told improve cells_of K g v = None).
    { revert Tn0. unfold told. destruct (andb (made_inside s2 g) (holds_no_hole cells_of g v)) eqn:Mt.
      - intros T. assert (EK : andb (made_inside K g) (holds_no_hole cells_of g v) = true) by exact Mt.
        rewrite EK. eapply tell_none_facts; [| exact T]. reflexivity.
      - intros _. assert (EK : andb (made_inside K g) (holds_no_hole cells_of g v) = false) by exact Mt.
        rewrite EK. reflexivity. }
    exists (Stops (Conflict (fact_code g) v (place K))), K.
    split; [eapply run_check; [exact St | exact Kc | apply run_tell_refused; exact Tn] | split; [simpl; split; reflexivity | reflexivity]].
Qed.

End Waiting.

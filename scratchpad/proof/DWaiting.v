(* Waiting in place, over the design.

   - `never_bounded`: a run with no budget never stops on a bound; only
     the budget makes one (DBounds.v).
   - `checked_frame`: a check, decided or kept, takes one step of the
     place and leaves the scope, the contexts and the questions open as
     they were.
   - `waiting_is_in_place`: a check that waits on a fact, kept, and woken
     when the fact is told, ends where telling the fact first and then
     checking ends: the same outcome and the same facts. This is
     Waiting.v's `waiting_is_in_place` over the design's own run; what a
     kept check must hold for it (its question, the answer told, the fact
     it waits on, where it was told) is what `pending` holds. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore.
Import ListNotations.

Section Waiting.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable rule : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.

Local Abbreviation run := (run improve final rule declare).
Local Abbreviation asked := (asked improve final rule declare).
Local Abbreviation checked := (checked improve final rule declare).

Theorem never_bounded : forall s p o s1, run s p o s1 -> o <> Stops Bounded.
Proof.
  apply (run_ind5 improve final rule declare
    (fun s p o s1 _ => o <> Stops Bounded) (fun s q o s1 _ => o <> Stops Bounded)
    (fun s q a o s1 _ => o <> Stops Bounded) (fun s q us a o s1 _ => o <> Stops Bounded)
    (fun s cs o s1 _ => o <> Stops Bounded)); intros; try discriminate; auto.
  - match goal with e : reading _ _ _ _ = _ |- _ => destruct q; simpl in e; inversion e; subst; clear e end;
      try discriminate;
      repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; discriminate.
  - destruct o; simpl; try discriminate. destruct r; discriminate. auto.
Qed.

Lemma asked_ruled_frame s q us o u :
  asked s (Ruled q us) o u ->
  place u = advance (place s) /\ scope u = scope s /\ forces u = forces s /\ open u = open s.
Proof.
  intros H. inversion H; subst.
  - match goal with e : reading _ _ _ _ = _ |- _ => simpl in e; discriminate end.
  - match goal with R : rounds _ _ _ _ _ _ _ _ _ |- _ =>
      destruct (extent_rounds improve final rule declare _ _ _ _ _ R) as [_ [X _]];
      destruct (refused r); [rewrite (undo_closed_rounds improve final rule declare _ _ _ _ _ _ R) |] end;
      unfold closed, with_place, viewed in *; simpl in *; auto.
  - match goal with R : rounds _ _ _ _ _ _ _ _ _ |- _ => rewrite (undo_closed_rounds improve final rule declare _ _ _ _ _ _ R) end. auto.
  - match goal with R : rounds _ _ _ _ _ _ _ _ _ |- _ => rewrite (undo_closed_rounds improve final rule declare _ _ _ _ _ _ R) end. auto.
  - auto.
  - auto.
  - auto.
Qed.

Lemma checked_frame s q us a o u :
  checked s q us a o u ->
  place u = advance (place s) /\ scope u = scope s /\ forces u = forces s /\ open u = open s.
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
  open s = open t -> waiting s = waiting t -> s = t.
Proof. destruct s, t; simpl; intros; subst; reflexivity. Qed.

Theorem waiting_is_in_place s q us a g v k f0 s0 o s2 :
  waiting s = [] -> fact_code g = f0 ->
  asked s (Ruled q us) (Stops (Waits f0)) s0 ->
  run s (Tell g v (Check q us a k)) o s2 ->
  exists s2', run s (Check q us a (Tell g v k)) o s2' /\ facts s2' = facts s2.
Proof.
  intros W G A H.
  set (c := Pending q a f0 (scope s) (forces s) (open s) us (place s)).
  set (K := keep (with_place s (advance (place s))) c).
  assert (Kc : checked s q us a (Gives (Ok 0)) K) by (apply checked_kept with (s1 := s0); exact A).
  inversion H; subst.
  - (* the tell stands and wakes nothing; then the check *)
    match goal with T : tell_fact _ _ _ _ = Some ?x |- _ => rename x into t1; rename T into Tt end.
    match goal with Wk : wake _ _ _ _ t1 _ _ ?x |- _ => rename x into t2; rename Wk into Wt end.
    match goal with M : may_tell _ _ = true |- _ => rename M into Mt end.
    match goal with R : run t2 (Check _ _ _ _) _ _ |- _ => rename R into Rc end.
    assert (E : woken t1 (fact_code g) = []) by
      (destruct (tell_frame improve _ _ _ _ Tt) as [_ Wf]; unfold woken; rewrite Wf, W; reflexivity).
    rewrite E in Wt. inversion Wt; subst t2.
    (* the same tell from the kept state *)
    assert (TK : tell_fact improve K (fact_code g) v =
                 Some (State (facts t1) (advance (place s)) (scope s) (forces s) (open s) [c])).
    { revert Tt. unfold tell_fact, K, keep, with_place. simpl.
      destruct (find (facts s) (fact_code g)) as [w|];
        [destruct (improve (fact_code g) w v) as [x|]; [destruct (Nat.eqb x w)|]|];
        intros e; inversion e; subst; simpl; try rewrite W; reflexivity. }
    destruct (tell_frame improve _ _ _ _ Tt) as [[S1 [X1 O1]] W1].
    assert (P1 : place t1 = place s) by (revert Tt; unfold tell_fact;
      destruct (find (facts s) (fact_code g)) as [w|];
        [destruct (improve (fact_code g) w v) as [x|]; [destruct (Nat.eqb x w)|]|];
        intros e; inversion e; subst; reflexivity).
    assert (Rs : rescope (State (facts t1) (advance (place s)) (scope s) (forces s) (open s) [c]) c = t1).
    { unfold rescope. simpl. rewrite ?Nat.eqb_refl. simpl.
      apply state_eq; simpl; congruence. }
    assert (Wk : woken (State (facts t1) (advance (place s)) (scope s) (forces s) (open s) [c]) (fact_code g) = [c])
      by (unfold woken; simpl; rewrite ?Nat.eqb_refl; reflexivity).
    inversion Rc; subst.
    + (* the check passes or is kept *)
      match goal with X : checked _ _ _ _ (Gives (Ok 0)) ?x, Y : run ?x k _ _ |- _ => rename x into u; rename X into Ck; rename Y into Rk end.
      destruct (checked_frame _ _ _ _ _ _ Ck) as [Pu [Su [Xu Ou]]].
      assert (B : back (State (facts t1) (advance (place s)) (scope s) (forces s) (open s) [c]) u = u).
      { unfold back. apply state_eq; simpl; auto; congruence. }
      exists s2. split; [| reflexivity].
      eapply run_check; [exact Kc |].
      eapply run_tell; [unfold may_tell, maker, K, keep, with_place in *; simpl in *; exact Mt | exact TK | |].
      * rewrite Wk. eapply wake_some; [rewrite Rs; exact Ck | rewrite B; apply wake_none].
      * exact Rk.
    + (* the check fails *)
      match goal with X : checked _ _ _ _ (Gives (Refused ?y)) ?x |- _ => rename x into u; rename X into Ck; rename y into d end.
      exists (back (State (facts t1) (advance (place s)) (scope s) (forces s) (open s) [c]) u). split; [| reflexivity].
      eapply run_check; [exact Kc |].
      replace (Stops (Conflict d)) with (match worse d (Gives (Ok 0)) with Gives (Refused e) => Stops (Conflict e) | x => x end)
        by reflexivity.
      eapply run_tell_wakes_refused; [unfold may_tell, maker, K, keep, with_place in *; simpl in *; exact Mt | exact TK |].
      rewrite Wk. replace (Gives (Refused d)) with (worse d (Gives (Ok 0))) by reflexivity.
      eapply wake_refused; [rewrite Rs; exact Ck | apply wake_none].
    + (* the check stops *)
      match goal with X : checked _ _ _ _ (Stops _) _ |- _ => rename X into Ck end.
      exfalso. inversion Ck; subst.
      match goal with Q : asked _ _ (Stops Bounded) _ |- _ =>
        apply (never_bounded _ (Ask (Ruled q us) Ret) _ _ (run_ask_stops improve final rule declare _ _ Ret _ _ Q)) end.
      reflexivity.
  - (* the waking refuses: no check is kept, so it cannot *)
    match goal with T : tell_fact _ _ _ _ = Some ?t1, Wk : wake _ _ _ _ _ _ (Gives (Refused _)) _ |- _ =>
      destruct (tell_frame improve _ _ _ _ T) as [_ Wf]; unfold woken in Wk; rewrite Wf, W in Wk; inversion Wk end.
  - (* the tell is refused *)
    exists K. split; [eapply run_check; [exact Kc | apply run_tell_refused] |].
    + unfold may_tell, maker, K, keep, with_place in *; simpl in *. auto.
    + match goal with T : tell_fact _ _ _ _ = None |- _ => eapply tell_none_facts; [| exact T]; reflexivity end.
    + reflexivity.
  - (* not the teller's block *)
    exists K. split; [eapply run_check; [exact Kc | apply run_tell_not_its_block] | reflexivity].
    unfold may_tell, maker, K, keep, with_place in *; simpl in *. auto.
Qed.

End Waiting.

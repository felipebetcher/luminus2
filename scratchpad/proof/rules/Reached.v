(* A run depends on the rules only at the questions it reaches.

   Two rule maps that agree on every question a run may reach give it the
   same outcome and the same state. What a run may reach is said by the
   steps its program and the rules make (DSimulate.v's `only`): a question
   is reached where it is asked or checked, and again where a check kept
   of it is woken or chosen, so every check kept is of a reachable
   question.

   - `runs_agree_design`: where `rule1` and `rule2` agree on every
     reachable question, the rules of reachable questions make only
     allowed steps, and a step that asks or checks a question is allowed
     only where the question is reachable, a run under `rule1` of a
     program making only allowed steps, from a state whose kept checks are
     of reachable questions, is a run under `rule2`. *)
From Stdlib Require Import List Arith.
From Proof Require Import Design DCore DSimulate.
Import ListNotations.

Section Reached.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variables rule1 rule2 : nat -> prog.
Variable declare : nat -> declared.
Variable reachable : nat -> Prop.
Variable allowed : step -> Prop.
Hypothesis agree : forall q, reachable q -> rule1 q = rule2 q.
Hypothesis rules_only : forall q, reachable q -> only allowed (rule1 q).
Hypothesis ask_reachable : forall q us, allowed (SAsk (Ruled q us)) -> reachable q.
Hypothesis check_reachable : forall q us, allowed (SCheck q us) -> reachable q.

Local Abbreviation run2 := (run improve final cells_of rule2 declare).
Local Abbreviation tried2 := (tried improve final cells_of rule2 declare).
Local Abbreviation labels2 := (labels improve final cells_of rule2 declare).
Local Abbreviation asked2 := (asked improve final cells_of rule2 declare).
Local Abbreviation rounds2 := (rounds improve final cells_of rule2 declare).
Local Abbreviation checked2 := (checked improve final cells_of rule2 declare).
Local Abbreviation wake2 := (wake improve final cells_of rule2 declare).

Definition all_reachable (l : list pending) := forall c, In c l -> reachable (of_question c).

Lemma remove_one_in c l x : In x (remove_one c l) -> In x l.
Proof.
  induction l as [|y l IH]; simpl; auto.
  destruct (same_check y c); simpl; auto. intros [<- | I]; auto.
Qed.

Lemma next_item_in l c : next_item declare l = Some c -> In c l.
Proof.
  induction l as [|x l IH]; simpl; [discriminate |].
  destruct (on x); [intros E; right; auto |].
  destruct (next_item declare l) as [c0|]; [destruct (before declare c0 x) |]; intros E; inversion E; subst; auto.
Qed.

Lemma reach_remove c l : all_reachable l -> all_reachable (remove_one c l).
Proof. intros A x I. apply A. eapply remove_one_in; eauto. Qed.

Lemma reach_cons c l : reachable (of_question c) -> all_reachable l -> all_reachable (c :: l).
Proof. intros R A x [<- | I]; auto. Qed.

Lemma reach_nil : all_reachable [].
Proof. intros x []. Qed.

Lemma reach_readied s c : reachable (of_question c) -> all_reachable (waiting s) -> all_reachable (waiting (readied s c)).
Proof. intros I A x [<- | J]; simpl; [auto | apply A; eapply remove_one_in; eauto]. Qed.

Lemma reach_filter f l : all_reachable l -> all_reachable (filter f l).
Proof. intros A x I. apply filter_In in I. apply A. tauto. Qed.

Lemma reach_woken s f : all_reachable (waiting s) -> all_reachable (woken s f).
Proof. apply reach_filter. Qed.

Lemma reach_committed s s1 : all_reachable (waiting s) -> all_reachable (committed declare s s1).
Proof. intros A. unfold committed. destruct (staged declare s); [apply reach_nil | apply reach_filter; auto]. Qed.

Lemma reach_tail c cs : all_reachable (c :: cs) -> reachable (of_question c) /\ all_reachable cs.
Proof. intros A. split; [apply A; left; auto | intros x I; apply A; right; auto]. Qed.

Lemma reach_keep s c : reachable (of_question c) -> all_reachable (waiting s) -> all_reachable (waiting (keep s c)).
Proof. intros R A. simpl. apply reach_cons; auto. Qed.

Lemma reach_with_place s p : all_reachable (waiting s) -> all_reachable (waiting (with_place s p)).
Proof. auto. Qed.

Lemma reach_told s f v s1 : told improve cells_of s f v = Some s1 -> waiting s1 = waiting s.
Proof. intros e. apply (tell_frame improve _ _ _ _ (told_tell improve cells_of _ _ _ _ e)). Qed.

Lemma reach_enter p s s0 : enter p s = Some s0 -> waiting s0 = waiting s.
Proof. intros e. apply (enter_open _ _ _ e). Qed.

Lemma reach_reading s q o s1 : reading improve final s q = Some (o, s1) -> waiting s1 = waiting s.
Proof. destruct q; simpl; intros e; inversion e; subst; auto. Qed.

Ltac only_inv :=
  repeat match goal with O : only _ (_ _) |- _ => inversion O; subst; clear O end.

Ltac reach :=
  repeat first
    [ assumption
    | apply reach_nil
    | apply reach_remove
    | apply reach_cons
    | apply reach_readied
    | apply reach_woken
    | apply reach_committed
    | apply reach_keep
    | apply reach_with_place
    | match goal with e : told _ _ _ _ _ = Some ?s1 |- all_reachable (waiting ?s1) => rewrite (reach_told _ _ _ _ e) end
    | match goal with e : enter _ _ = Some ?s0 |- all_reachable (waiting ?s0) => rewrite (reach_enter _ _ _ e) end
    | match goal with e : reading _ _ _ = Some (_, ?s1) |- all_reachable (waiting ?s1) => rewrite (reach_reading _ _ _ _ e) end
    | progress (unfold restore, undo, closed, opened, viewed, keep, with_place, framed, rejoined, back, rescope in *; simpl in *)
    | match goal with |- reachable _ => solve [eapply check_reachable; eauto | eapply ask_reachable; eauto] end ].

Ltac pre :=
  first
    [ assumption
    | solve [auto]
    | solve [reach]
    | match goal with |- only _ (rule1 ?q) => apply rules_only; solve [auto | eapply ask_reachable; eauto | eapply check_reachable; eauto] end
    | match goal with |- reachable ?q => solve [eapply ask_reachable; eauto | eapply check_reachable; eauto] end
    | match goal with |- forall k us, Ruled ?q ?u = Ruled k us -> reachable k =>
        let k := fresh in let us := fresh in let E := fresh in
        intros k us E; inversion E; subst; solve [eapply ask_reachable; eauto | eapply check_reachable; eauto | auto] end
    | match goal with |- forall k us, _ = Ruled k us -> reachable k =>
        let k := fresh in let us := fresh in let E := fresh in
        intros k us E; subst; solve [discriminate | eapply ask_reachable; eauto | eapply check_reachable; eauto] end
    | match goal with A : forall k us0, Ruled ?q ?us = Ruled k us0 -> reachable k |- reachable ?q => exact (A q us eq_refl) end
    | match goal with A : all_reachable (waiting ?s), I : In ?c (waiting ?s) |- reachable (of_question ?c) => apply A; exact I end
    | match goal with A : all_reachable (waiting ?s), N : next_item _ (waiting ?s) = Some ?c |- reachable (of_question ?c) =>
        apply A; apply next_item_in; exact N end ].

Ltac use_ih :=
  match goal with
  | IH : ?A -> ?B -> _ /\ _ |- _ =>
      let R := fresh "R" in let W := fresh "W" in
      destruct IH as [R W]; [pre | pre |]; clear IH
  | IH : ?A -> _ /\ _ |- _ =>
      let R := fresh "R" in let W := fresh "W" in
      destruct IH as [R W]; [pre |]; clear IH
  end.

Theorem runs_agree_design :
  forall s p o s1, run improve final cells_of rule1 declare s p o s1 ->
  only allowed p -> all_reachable (waiting s) -> run2 s p o s1 /\ all_reachable (waiting s1).
Proof.
  apply (run_induction improve final cells_of rule1 declare
    (fun s p o s1 _ => only allowed p -> all_reachable (waiting s) -> run2 s p o s1 /\ all_reachable (waiting s1))
    (fun s p o s1 _ => only allowed p -> all_reachable (waiting s) -> tried2 s p o s1 /\ all_reachable (waiting s1))
    (fun s o s1 _ => all_reachable (waiting s) -> labels2 s o s1 /\ all_reachable (waiting s1))
    (fun s q o s1 _ => (forall k us, q = Ruled k us -> reachable k) -> all_reachable (waiting s) ->
                       asked2 s q o s1 /\ all_reachable (waiting s1))
    (fun s q a o s1 _ => reachable q -> all_reachable (waiting s) -> rounds2 s q a o s1 /\ all_reachable (waiting s1))
    (fun s q us a o s1 _ => reachable q -> all_reachable (waiting s) -> checked2 s q us a o s1 /\ all_reachable (waiting s1))
    (fun s cs o s1 _ => all_reachable (waiting s) -> all_reachable cs -> wake2 s cs o s1 /\ all_reachable (waiting s1)));
  intros; only_inv;
  repeat match goal with A : all_reachable (_ :: _) |- _ => destruct (reach_tail _ _ A); clear A end;
  repeat use_ih;
  try (match goal with R : context [rule1 ?q] |- _ => rewrite (agree q) in R; [| pre] end);
  try solve [split; [econstructor; eauto | reach]].
  all: first
    [ solve [edestruct H as [R W]; [auto | reach |]; split; [eapply run_check_later; eauto | auto]]
    | solve [split; [apply asked_here; auto | rewrite (reach_reading _ _ _ _ e); auto]]
    | solve [edestruct H as [R W]; [reach |]; split; [apply asked_ruled; auto | destruct (refused r); reach]]
    | solve [edestruct H as [R W]; [reach |]; split; [eapply asked_ruled_unsettled; eauto | reach]]
    | solve [edestruct H as [R W]; [reach |]; split; [eapply asked_ruled_stops; eauto | reach]]
    | solve [edestruct H as [R W]; [apply reach_readied; auto | auto |]; split; [eapply wake_ready; eauto | auto]]
    | idtac ].
  - edestruct H as [R W]; [auto | |].
    + apply reach_keep; [simpl; eapply check_reachable; eauto | auto].
    + split; [eapply run_check_later; eauto | auto].
  - split; [eapply asked_ruled; eauto |]. destruct (refused r); reach.
Qed.

End Reached.

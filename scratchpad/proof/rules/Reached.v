(* A run depends on the rules only at the questions it reaches.

   Two rule maps that agree on every question a run may reach give it the
   same outcome and the same state. What a run may reach is said by the
   steps its program and the rules make (DSimulate.v's `only`): a question
   is reached where it is asked or checked, and again where a check kept
   of it is woken or chosen, so every check kept is of a reachable
   question.

   - `runs_agree_where`: where a run under `rule2` of the rule of `rule1`
     for each reachable question is a run of the rule of `rule2`, from
     every state that holds the final facts `held`, the rules of
     reachable questions make only allowed steps, and a step that asks or
     checks a question is allowed only where the question is reachable, a
     run under `rule1` of a program making only allowed steps, from a
     state that holds those facts and whose kept checks are of reachable
     questions, is a run under `rule2`. Facts final stay as they are, so
     every state the run passes through holds them too.
   - `runs_agree_design`: the same where the two maps agree on every
     reachable question. *)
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
(* Facts held final throughout. *)
Variable held : list (nat * nat).
(* Their join takes nothing above them: they are final. *)
Hypothesis held_kept : forall f v, In (f, v) held -> forall w u, improve f v w = Some u -> u = v.
Definition holds (F : list (nat * nat)) := forall f v, In (f, v) held -> find F f = Some v.
Hypothesis agree_where : forall q, reachable q -> forall s o s1, holds (facts s) ->
  run improve final cells_of rule2 declare s (rule1 q) o s1 -> run improve final cells_of rule2 declare s (rule2 q) o s1.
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

Lemma holds_told s f v s1 : told improve cells_of s f v = Some s1 -> holds (facts s) -> holds (facts s1).
Proof.
  intros e H g w I. pose proof (told_tell _ _ _ _ _ _ e) as T. specialize (H g w I). unfold tell_fact in T.
  destruct (find (facts s) (fact_code f)) as [x|] eqn:E.
  - destruct (improve (fact_code f) x v) as [u|] eqn:J; [| discriminate].
    destruct (Nat.eqb u x) eqn:U; inversion T; subst; simpl; auto.
    destruct (Nat.eqb g (fact_code f)) eqn:G; auto. apply Nat.eqb_eq in G. subst.
    rewrite E in H. inversion H; subst. rewrite (held_kept _ _ I _ _ J), Nat.eqb_refl in U. discriminate.
  - inversion T; subst; simpl. destruct (Nat.eqb g (fact_code f)) eqn:G; auto.
    apply Nat.eqb_eq in G. subst. rewrite E in H. discriminate.
Qed.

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

Ltac held_facts :=
  repeat first
    [ assumption
    | match goal with e : told _ _ _ _ _ = Some ?s1 |- holds (facts ?s1) => eapply holds_told; [exact e |] end
    | match goal with e : enter _ _ = Some ?s0 |- holds (facts ?s0) => rewrite (proj1 (proj2 (enter_open _ _ _ e))) end
    | match goal with e : reading _ _ _ ?qq = Some (_, ?s1) |- holds (facts ?s1) => destruct qq; simpl in e; inversion e; subst; clear e end
    | match goal with H : tried _ _ _ _ _ ?a _ _ ?b |- holds (facts (undo ?a ?b)) => rewrite (undo_tried _ _ _ _ _ _ _ _ _ H) end
    | match goal with H : rounds _ _ _ _ _ (viewed ?a _) _ _ _ ?b |- holds (facts (undo ?a (closed ?a ?b))) =>
        rewrite (undo_closed_rounds _ _ _ _ _ _ _ _ _ _ _ H) end
    | match goal with |- holds (facts (if ?c then _ else _)) => destruct c end
    | progress (unfold restore, closed, opened, viewed, keep, with_place, framed, rejoined, back, rescope, readied in *; simpl in *) ].

Ltac pre :=
  first
    [ assumption
    | solve [held_facts]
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
  | IH : ?A -> ?B -> ?C -> _ /\ _ /\ _ |- _ =>
      let R := fresh "R" in let W := fresh "W" in let F := fresh "F" in
      destruct IH as [R [W F]]; [pre | pre | pre |]; clear IH
  | IH : ?A -> ?B -> _ /\ _ /\ _ |- _ =>
      let R := fresh "R" in let W := fresh "W" in let F := fresh "F" in
      destruct IH as [R [W F]]; [pre | pre |]; clear IH
  end.

Theorem runs_agree_where :
  forall s p o s1, run improve final cells_of rule1 declare s p o s1 ->
  only allowed p -> all_reachable (waiting s) -> holds (facts s) ->
  run2 s p o s1 /\ all_reachable (waiting s1) /\ holds (facts s1).
Proof.
  apply (run_induction improve final cells_of rule1 declare
    (fun s p o s1 _ => only allowed p -> all_reachable (waiting s) -> holds (facts s) -> run2 s p o s1 /\ all_reachable (waiting s1) /\ holds (facts s1))
    (fun s p o s1 _ => only allowed p -> all_reachable (waiting s) -> holds (facts s) -> tried2 s p o s1 /\ all_reachable (waiting s1) /\ holds (facts s1))
    (fun s o s1 _ => all_reachable (waiting s) -> holds (facts s) -> labels2 s o s1 /\ all_reachable (waiting s1) /\ holds (facts s1))
    (fun s q o s1 _ => (forall k us, q = Ruled k us -> reachable k) -> all_reachable (waiting s) -> holds (facts s) ->
                       asked2 s q o s1 /\ all_reachable (waiting s1) /\ holds (facts s1))
    (fun s q a o s1 _ => reachable q -> all_reachable (waiting s) -> holds (facts s) -> rounds2 s q a o s1 /\ all_reachable (waiting s1) /\ holds (facts s1))
    (fun s q us a o s1 _ => reachable q -> all_reachable (waiting s) -> holds (facts s) -> checked2 s q us a o s1 /\ all_reachable (waiting s1) /\ holds (facts s1))
    (fun s cs o s1 _ => all_reachable (waiting s) -> all_reachable cs -> holds (facts s) -> wake2 s cs o s1 /\ all_reachable (waiting s1) /\ holds (facts s1)));
  intros; only_inv;
  repeat match goal with A : all_reachable (_ :: _) |- _ => destruct (reach_tail _ _ A); clear A end;
  repeat use_ih;
  try (match goal with R : run2 ?s0 (rule1 ?q) _ _ |- _ => apply (agree_where q) in R; [| pre | held_facts] end);
  try solve [split; [econstructor; eauto | split; [reach | held_facts]]].
  - edestruct H as [R [W F]]; [auto | | held_facts |].
    + apply reach_keep; [simpl; eapply check_reachable; eauto | auto].
    + split; [eapply run_check_later; eauto | auto].
  - split; [apply asked_here; auto |]. split; [rewrite (reach_reading _ _ _ _ e); auto | held_facts].
  - split; [eapply asked_ruled; eauto |]. split; [destruct (refused r); reach | held_facts].
Qed.

End Reached.

(* Two maps that agree on every reachable question. *)
Theorem runs_agree_design improve final cells_of (rule1 rule2 : nat -> prog) declare (reachable : nat -> Prop) allowed :
  (forall q, reachable q -> rule1 q = rule2 q) ->
  (forall q, reachable q -> only allowed (rule1 q)) ->
  (forall q us, allowed (SAsk (Ruled q us)) -> reachable q) ->
  (forall q us, allowed (SCheck q us) -> reachable q) ->
  forall s p o s1, run improve final cells_of rule1 declare s p o s1 ->
  only allowed p -> all_reachable reachable (waiting s) ->
  run improve final cells_of rule2 declare s p o s1 /\ all_reachable reachable (waiting s1).
Proof.
  intros A O Ra Rc s p o s1 R Op W.
  destruct (runs_agree_where improve final cells_of rule1 rule2 declare reachable allowed []
    (fun f v I => match I with end) (fun q Q s0 o0 s2 _ R0 => eq_rect _ (fun x => run improve final cells_of rule2 declare s0 x o0 s2) R0 _ (A q Q))
    O Ra Rc s p o s1 R Op W (fun f v I => match I with end)) as [R2 [W2 _]].
  auto.
Qed.

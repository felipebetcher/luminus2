(* A feature whose rule for a base question is guarded.

   A guard reads a fact's final answer, or asks a question of stage 0
   (DRules.v, `guarded`), and the feature's test says yes or no of what
   it got; only a "no" passes to the next rule. A feature's rule for a question of the base is how a real feature
   is written (`opacity`, `equations`, `records`): it names the question,
   so the feature does not leave it alone, and the extension is by what
   its guard says.

   - `guard_no_passes`: where every guard of the feature's rules for a
     question reads a fact held final where its test says "no", a run of
     the base's rule for it is a run of the rule with the feature: the
     same run but for one `Final` read per guard, which takes no step.
   - `guarded_extension`: so a run of a program under the language
     without the feature is a run under the language with it, from a
     state that holds those facts, where every question the run reaches is
     one the feature leaves alone or one under `One` whose feature rules
     all read such a fact.
   - `guard_not_final_waits`: where a guard's fact is not final, its rule
     waits on it: never another answer. So safety asks nothing of the
     feature's author.
   - Liveness does: a guard's fact must be told, final, for every subject
     the guard is read at, or a base question waits for ever where the
     feature is present. A guard holds it with no help where it reads a
     fact the base already tells for every subject (what a declaration
     carries, its attributes) and applies its own test. A fact the
     feature tells only where its test would say yes is the form that
     waits for ever: where the answer is no, nothing tells it.
   - `guard_question_no_passes`, `guard_question_total`: a guard that asks
     a question of stage 0 is total where the question's listing has a
     rule that names anything and answers "no" (`anything_answers_no`):
     it answers at once, asking no fact, so liveness asks nothing of
     anyone. Its ask is a step: the base's rule then runs one step later,
     and the cells it makes are named one step later than without the
     feature. That the verdict is then the same, up to the names of those
     cells, is not proved here. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Laws Design DCore DSimulate Reached DRules.
Import ListNotations.

Section Guarded.
Variable name_of : nat -> nat.
Variable shape_of : nat -> nat * nat.
Variable declare : nat -> declared.
Variable every : nat -> list prog -> prog.
Variable skip : nat -> prog.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.

Local Abbreviation run := (run improve final cells_of rule declare).


Local Abbreviation names_question := (names_question name_of shape_of).

(* Facts held final at the value given. *)
Variable held : list (nat * nat).
Hypothesis held_final : forall f v, In (f, v) held -> final f v = true.

(* A rule dropped from a chain is one guarded by a fact held at "no". *)
Inductive skips (q : nat) : list drule -> list drule -> Prop :=
  | skips_nil : skips q [] []
  | skips_keep r l l' : skips q l l' -> skips q (r :: l) (r :: l')
  | skips_drop r h yes v l l' :
      guard r = Some (ByFact h yes) -> In (fact_code (h q), v) held -> yes v = false -> skips q l l' -> skips q (r :: l) l'.

Lemma skips_refl q l : skips q l l.
Proof. induction l; constructor; auto. Qed.

Lemma skips_app q l1 l1' l2 l2' : skips q l1 l1' -> skips q l2 l2' -> skips q (l1 ++ l2) (l1' ++ l2').
Proof. induction 1; simpl; intros; [auto | constructor; auto | eapply skips_drop; eauto]. Qed.

(* A feature's rule for `q` whose guard reads a fact held where its test
   says "no". *)
Definition reads_no (q : nat) (r : drule) :=
  exists h yes v, guard r = Some (ByFact h yes) /\ In (fact_code (h q), v) held /\ yes v = false.

Lemma skips_drop_all q l2 : (forall r, In r l2 -> reads_no q r) -> skips q l2 [].
Proof.
  induction l2 as [|r l IH]; intros A; [constructor |].
  destruct (A r (or_introl eq_refl)) as [h [yes [v [G [I Y]]]]]. eapply skips_drop; eauto. apply IH. intros. apply A. right. auto.
Qed.

Lemma find_held s f v : holds held (facts s) -> In (f, v) held -> find (facts s) f = Some v.
Proof. intros H I. apply H. auto. Qed.

(* Facts held stay held through a guard's own ask. *)
Hypothesis held_kept : forall f v, In (f, v) held -> forall w u, improve f v w = Some u -> u = v.

Lemma ask_holds s a r s1 :
  asked improve final cells_of rule declare s a (Gives r) s1 -> asked_now declare a = true ->
  holds held (facts s) -> holds held (facts s1).
Proof.
  intros A N H f v I.
  assert (R : run s (Ask a Ret) (Gives r) s1) by (eapply run_ask; eauto; apply run_ret).
  pose proof (told_stays_told improve final cells_of rule declare (fun f a b => In (f, a) held -> b = a)
    (fun f a _ => eq_refl)
    (fun f a b c x y J => eq_trans (y (eq_ind_r (fun z => In (f, z) held) J (x J))) (x J))
    (fun f a b c e J => held_kept f a J b c e) s _ _ _ R f v (H f v I)) as [w [E W]].
  rewrite E, (W I). auto.
Qed.

(* Where the dropped rules' guards read "no", the base's chain runs as
   the chain with them. *)
Lemma chain_skips q l l' :
  skips q l l' -> forall s o s1, holds held (facts s) -> run s (chain l' q) o s1 -> run s (chain l q) o s1.
Proof.
  induction 1 as [| r l l' Sk IH | r h yes v l l' G I Y Sk IH]; intros s o s1 H R; simpl in *; auto.
  - unfold DRules.guarded in *. destruct (guard r) as [g|]; auto.
    inversion R; subst.
    + eapply run_ask; eauto. destruct r0 as [w|d]; auto. destruct (guard_yes g w); auto.
      apply IH; auto. eapply ask_holds; eauto.
    + eapply run_ask_stops; eauto.
    + eapply run_ask_not_yet; eauto.
  - unfold DRules.guarded at 1. rewrite G. simpl.
    eapply run_ask; [reflexivity | apply asked_here; simpl; rewrite (find_held s _ _ H I), (held_final _ _ I); reflexivity |].
    simpl. rewrite Y. apply IH; auto.
Qed.

(* The rules of a feature for `q`, each guarded by a fact held where its
   test says "no", drop out of the base's chain with it. *)
Definition says_no (F : dfeature) (q : nat) :=
  forall r, In r (rules F) -> names_question r q = true -> reads_no q r.

Lemma by_rank_skips (L : list drule) F q :
  says_no F q ->
  skips q (by_rank (filter (fun r => names_question r q) (L ++ rules F))) (by_rank (filter (fun r => names_question r q) L)).
Proof.
  intros N. unfold by_rank. rewrite filter_app.
  induction [7; 6; 5; 4; 3; 2; 1; 0] as [|n ns IH]; simpl; [constructor |].
  rewrite filter_app, <- app_assoc. apply skips_app; [apply skips_refl |].
  refine (skips_app q _ [] _ _ _ IH).
  apply skips_drop_all. intros r I. apply filter_In in I. destruct I as [I _]. apply filter_In in I. destruct I as [I Nq].
  apply N; auto.
Qed.

(* Where the feature's rules for a question under `One` all read a fact
   held at "no", the language with the feature runs the base's rule for
   it as the base does. *)
Theorem guard_no_passes (L : list drule) F q s o s1 :
  law_of (declare q) = One -> says_no F q -> holds held (facts s) ->
  run s (rule_of name_of shape_of declare every skip L q) o s1 ->
  run s (rule_of name_of shape_of declare every skip (L ++ rules F) q) o s1.
Proof.
  intros One N H R. unfold rule_of in *. rewrite One in *.
  eapply chain_skips; eauto. apply by_rank_skips. auto.
Qed.

(* Where a guard's fact is not final, its rule waits on it. *)
Theorem guard_not_final_waits r h yes q next s o s1 :
  guard r = Some (ByFact h yes) ->
  match find (facts s) (fact_code (h q)) with Some w => final (fact_code (h q)) w = false | None => True end ->
  run s (DRules.guarded r q next) o s1 -> o = Stops (Waits (fact_code (h q))).
Proof.
  intros G F R. unfold DRules.guarded in R. rewrite G in R. simpl in R.
  inversion R as [| s0 a k r0 s2 o2 s3 N A K | s0 a k t s2 N A | s0 a k o2 s2 N K | | | | | | | | | | | | | |]; subst.
  - inversion A as [s0 a o2 s4 e | | | | | |]; subst. simpl in e.
    destruct (find (facts s) (fact_code (h q))) as [w|]; [rewrite F in e |]; discriminate.
  - inversion A as [s0 a o2 s4 e | | | | | |]; subst. simpl in e.
    destruct (find (facts s) (fact_code (h q))) as [w|]; [rewrite F in e |]; inversion e; auto.
  - discriminate.
Qed.

End Guarded.

Section Extension.
Variable name_of : nat -> nat.
Variable shape_of : nat -> nat * nat.
Variable declare : nat -> declared.
Variable every : nat -> list prog -> prog.
Variable skip : nat -> prog.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variables (L : list drule) (F : dfeature).
Variable held : list (nat * nat).
Hypothesis held_final : forall f v, In (f, v) held -> final f v = true.
Hypothesis held_kept : forall f v, In (f, v) held -> forall w u, improve f v w = Some u -> u = v.

Local Abbreviation rule_of := (rule_of name_of shape_of declare every skip).

(* What the run reaches: questions the feature leaves alone, or ones
   under `One` whose feature rules all read a fact held at "no". *)
Definition passed (q : nat) :=
  leaves name_of shape_of F q \/ (law_of (declare q) = One /\ says_no name_of shape_of held F q).

Definition passed_step (st : step) : Prop :=
  match st with SAsk (Ruled q _) => passed q | SCheck q _ => passed q | _ => True end.

Hypothesis base_rules : forall q, passed q -> only passed_step (rule_of L q).

(* A run of the language without the feature is a run of the language
   with it, from a store that holds the guards' facts at "no". *)
Theorem guarded_extension s p o s1 :
  only passed_step p -> all_reachable passed (waiting s) -> holds held (facts s) ->
  run improve final cells_of (rule_of L) declare s p o s1 ->
  run improve final cells_of (rule_of (L ++ rules F)) declare s p o s1.
Proof.
  intros O A H R.
  refine (proj1 (runs_agree_where improve final cells_of (rule_of L) (rule_of (L ++ rules F)) declare passed passed_step
    held held_kept _ base_rules (fun q us B => B) (fun q us B => B) s p o s1 R O A H)).
  intros q [Lv | [One N]] s0 o0 s2 H0 R0.
  - rewrite dispatch_equal; auto.
  - eapply guard_no_passes; eauto.
Qed.

End Extension.

(* ---------------------------------------------- a guard that asks *)

Section Asking.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Local Abbreviation run := (run improve final cells_of rule declare).
Local Abbreviation asked := (asked improve final cells_of rule declare).

(* Where the guard's question answers "no", the rule passes to the next
   one, from the state the ask leaves: one step further. *)
Theorem guard_question_no_passes r k us yes q next s s' w o s1 :
  guard r = Some (ByQuestion k us yes) -> stage (declare (k q)) = 0 ->
  asked s (Ruled (k q) (us q)) (Gives (Ok w)) s' -> yes w = false -> run s' next o s1 ->
  run s (DRules.guarded r q next) o s1.
Proof.
  intros G S A Y R. unfold DRules.guarded. rewrite G. simpl.
  eapply run_ask; [simpl; rewrite S; reflexivity | exact A | simpl; rewrite Y; exact R].
Qed.

(* A guard question whose rule answers "no" at once (the rule that names
   anything) is answered without waiting, from any store: it asks no
   fact. The asker goes on one step further. *)
Theorem guard_question_total q us v s :
  rule q = Ret (Ok 0) -> view_of (scope s) us = Some v -> find (open s) (key_of q v) = None ->
  assumed (declare q) = None -> passes (declare q) 0 = true ->
  asked s (Ruled q us) (Gives (Ok 0)) (closed s (opened (key_of q v) None (viewed s v))) /\
  place (closed s (opened (key_of q v) None (viewed s v))) = advance (place s).
Proof.
  intros Rq V N A P. split; [| reflexivity].
  pose proof (asked_ruled improve final cells_of rule declare s q us v (Ok 0) (opened (key_of q v) None (viewed s v)) V N) as H.
  simpl in H. rewrite P in H. apply H; [| discriminate].
  rewrite A. apply rounds_found; [| exact I]. rewrite Rq. simpl. apply run_ret.
Qed.

End Asking.

(* The rule that names anything and answers "no" is what a guard
   question's listing answers where no feature's rule names the subject. *)
Lemma anything_answers_no name_of shape_of declare every skip q :
  law_of (declare q) = One ->
  rule_of name_of shape_of declare every skip [DRule (name_of q) Any None (fun _ => Ret (Ok 0))] q = Ret (Ok 0).
Proof.
  intros One. unfold rule_of. rewrite One. unfold names_question. simpl. rewrite Nat.eqb_refl. reflexivity.
Qed.

(* A block's run, given more of other blocks' facts, does the same.

   Over the design. The facts split into those the block owns (only it
   tells them), those fixed before the run (what a guard may see), and the
   rest: facts other blocks tell, which the block may only read. Take two
   stores where the second has every fact of the first, and the same
   owned and fixed facts, frame and kept checks (`grows`).

   - `more_facts_same_run`: a run from the first store, of a program that
     keeps the discipline below, is a run from the second with the same
     outcome, ending at a store again related by `grows`, provided that,
     where the run stops on a wait, the fact waited on is fixed or among
     those the second store lacks too (`gone`). In particular a run that
     gives an answer gives the same answer, telling the same facts, from
     any store that has more of other blocks' facts. #1039 is proving the
     general case, with checks of any question (`DPersists.v`), of which
     this is the case with no check kept on another block's fact.

   The discipline, on what a question's rule may do:
   - every rule tells only facts the block owns;
   - a check is made only of a local question: one whose rule, and every
     rule it reaches, reads only owned and fixed facts.
   A rule may read any fact by asking it; a wait on a fact of another
   block then stops the run, which no check catches. A check that caught
   such a wait would keep it and let the program go on as if it held: the
   run would depend on whether the other block had told it yet. The design
   makes that harmless at the end (a run that keeps a check does not
   settle, `refusal_over_a_kept_check_waits`), and the general statement,
   with checks of any question, is argued in the README; this file proves
   the case the discipline describes.

   What a guard sees is fixed before the run (Design.v: a guard reads only
   facts sealed before they can be read). *)
From Stdlib Require Import List Arith.
From Proof Require Import Design DCore DSimulate.
Import ListNotations.

Section Locality.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable rule : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.

Local Abbreviation run := (run improve final rule declare).
Local Abbreviation asked := (asked improve final rule declare).
Local Abbreviation rounds := (rounds improve final rule declare).
Local Abbreviation checked := (checked improve final rule declare).
Local Abbreviation wake := (wake improve final rule declare).

(* The facts the block owns, and those fixed before the run. *)
Variable owned before : nat -> Prop.
Definition fixed f := owned f \/ before f.
(* The questions the block may ask, and among them those whose rules read
   only owned and fixed facts. *)
Variable reach local : nat -> Prop.
Hypothesis local_reached : forall q, local q -> reach q.

Definition reads_any (st : step) : Prop :=
  match st with STell f _ => owned (fact_code f) | SCheck q _ => local q | SAsk (Ruled q _) => reach q | _ => True end.
Definition reads_fixed (st : step) : Prop :=
  match st with
  | SAsk (AtLeast f _) | SAsk (Final f) => fixed (fact_code f)
  | STell f _ => owned (fact_code f)
  | SAsk (Ruled q _) | SCheck q _ => local q
  | _ => True
  end.

Hypothesis rules_read_any : forall g q, reach q -> only reads_any (rule g q).
Hypothesis local_rules_read_fixed : forall g q, local q -> only reads_fixed (rule g q).
Hypothesis guards_fixed : forall g g' q, reach q -> (forall f, fixed f -> g f = g' f) -> rule g q = rule g' q.

(* Facts of other blocks the second store lacks too. *)
Variable gone : nat -> Prop.
Hypothesis gone_unowned : forall g, gone g -> ~ owned g.

Definition grows (s t : state) :=
  (forall f v, find (facts s) f = Some v -> find (facts t) f = Some v) /\
  (forall f, fixed f -> find (facts s) f = find (facts t) f) /\
  place s = place t /\ scope s = scope t /\ forces s = forces t /\ open s = open t /\ waiting s = waiting t /\
  (forall g, gone g -> find (facts t) g = None).

(* A run that stops waits on a fixed fact, or on one the second store
   lacks too. *)
Definition stays_absent (o : outcome) := forall g, o = Stops (Waits g) -> fixed g \/ gone g.

Definition stops_fixed (o : outcome) := forall g, o = Stops (Waits g) -> fixed g.

(* Every check kept is of a local question and waits on a fixed fact. *)
Definition kept_fixed (s : state) := forall c, In c (waiting s) -> local (of_question c) /\ fixed (on c).

Lemma reads_fixed_any st : reads_fixed st -> reads_any st.
Proof. destruct st as [q| | | |]; simpl; auto; destruct q; simpl; auto. Qed.

Lemma only_weaken p : only reads_fixed p -> only reads_any p.
Proof.
  induction 1; constructor; auto using reads_fixed_any.
Qed.

(* ------------------------------------------------------ the store ops *)

Ltac gr := unfold grows in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end.

Ltac open_grows A := let X := fresh "X" in
  pose proof A as X; unfold grows in X; destruct X as (Gf & Gx & Gc & Gs & Gfo & Go & Gw & Gg).
Ltac open_grows' A := let X := fresh "X" in
  pose proof A as X; unfold grows in X; destruct X as (Hf & Hx & Hc & Hs & Hfo & Ho & Hw & Hg).

Lemma grows_fixed_sealed s t f : grows s t -> fixed f -> sealed_facts final s f = sealed_facts final t f.
Proof. intros A F. open_grows A. unfold sealed_facts. rewrite (Gx f F); auto. Qed.

Lemma grows_restore s t s1 t1 : grows s t -> grows s1 t1 -> grows (restore s s1) (restore t t1).
Proof. intros A B. unfold restore. gr. repeat split; simpl; auto; congruence. Qed.

Lemma grows_with_place s t n : grows s t -> grows (with_place s n) (with_place t n).
Proof. intros A. unfold with_place. gr. repeat split; simpl; auto; congruence. Qed.

Lemma grows_back s t s1 t1 : grows s t -> grows s1 t1 -> grows (back s s1) (back t t1).
Proof. intros A B. unfold back. gr. repeat split; simpl; auto; congruence. Qed.

Lemma grows_viewed s t v : grows s t -> grows (viewed s v) (viewed t v).
Proof. intros A. unfold viewed. gr. repeat split; simpl; auto; congruence. Qed.

Lemma grows_opened s t q a : grows s t -> grows (opened q a s) (opened q a t).
Proof. intros A. unfold opened. gr. repeat split; simpl; auto; congruence. Qed.

Lemma grows_closed s t s1 t1 : grows s t -> grows s1 t1 -> grows (closed s s1) (closed t t1).
Proof. intros A B. unfold closed. gr. repeat split; simpl; auto; congruence. Qed.

Lemma grows_set_aside s t : grows s t -> grows (set_aside s) (set_aside t).
Proof. intros A. unfold set_aside. gr. repeat split; simpl; auto; congruence. Qed.

Lemma grows_rejoined s t s1 t1 : grows s t -> grows s1 t1 -> grows (rejoined s s1) (rejoined t t1).
Proof. intros A B. unfold rejoined. gr. repeat split; simpl; auto; congruence. Qed.

Lemma grows_rescope s t c : grows s t -> grows (rescope s c) (rescope t c).
Proof. intros A. unfold rescope. gr. repeat split; simpl; auto; congruence. Qed.

Lemma grows_keep s t c : grows s t -> grows (keep s c) (keep t c).
Proof. intros A. unfold keep. gr. repeat split; simpl; auto; congruence. Qed.

Lemma grows_tell s t f v : grows s t -> owned f ->
  match tell_fact improve s f v, tell_fact improve t f v with
  | Some s1, Some t1 => grows s1 t1 | None, None => True | _, _ => False end.
Proof.
  intros A O. pose proof A as A'. open_grows A. assert (E : find (facts s) f = find (facts t) f) by (apply Gx; left; auto).
  unfold tell_fact. rewrite <- E.
  destruct (find (facts s) f) as [w|] eqn:Fs;
    [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|];
  first [ exact A' | exact I
        | unfold grows; simpl; split; [intros g x0; destruct (Nat.eqb g f); auto
                                    | split; [intros g Fg; destruct (Nat.eqb g f); auto | repeat split; auto]];
          intros g Gn; destruct (Nat.eqb g f) eqn:Eg; [apply Nat.eqb_eq in Eg; subst; exfalso; apply (gone_unowned f Gn O) | auto] ].
Qed.

Lemma grows_enter s t p : grows s t ->
  match enter p s, enter p t with Some s1, Some t1 => grows s1 t1 | None, None => True | _, _ => False end.
Proof.
  intros A. open_grows A. destruct p; simpl.
  - unfold grows, with_scope; simpl. repeat split; auto; congruence.
  - unfold grows, with_scope; simpl. repeat split; auto; congruence.
  - rewrite Gs. destruct (nth_error (scope t) level) as [[ty d [k|]]|]; auto.
    unfold grows, with_scope; simpl. repeat split; auto; congruence.
  - unfold grows; simpl. repeat split; auto; congruence.
Qed.

Lemma grows_reading s t q o s1 :
  grows s t -> stays_absent o -> reading improve final s q = Some (o, s1) ->
  exists t1, reading improve final t q = Some (o, t1) /\ grows s1 t1.
Proof.
  intros A Sa e. pose proof A as A'. open_grows A.
  destruct q; simpl in e |- *.
  - destruct (find (facts s) (fact_code f)) as [w|] eqn:Fs.
    + rewrite (Gf _ w Fs). injection e as e1 e2. subst o s1. eexists. split; [reflexivity | exact A'].
    + injection e as e1 e2. subst o s1.
      assert (E : find (facts t) (fact_code f) = None)
        by (destruct (Sa _ eq_refl) as [F|F]; [rewrite <- (Gx _ F); auto | apply Gg; auto]).
      rewrite E. eexists. split; [reflexivity | exact A'].
  - destruct (find (facts s) (fact_code f)) as [w|] eqn:Fs.
    + rewrite (Gf _ w Fs). injection e as e1 e2. subst o s1. eexists. split; [reflexivity | exact A'].
    + injection e as e1 e2. subst o s1.
      assert (E : find (facts t) (fact_code f) = None)
        by (destruct (Sa _ eq_refl) as [F|F]; [rewrite <- (Gx _ F); auto | apply Gg; auto]).
      rewrite E. eexists. split; [reflexivity | exact A'].
  - discriminate.
  - injection e as e1 e2. subst o s1. rewrite Gs. eexists. split; [reflexivity | exact A'].
  - injection e as e1 e2. subst o s1. unfold entry. rewrite Gs. eexists. split; [reflexivity | exact A'].
  - injection e as e1 e2. subst o s1. unfold entry. rewrite Gs. eexists. split; [reflexivity | exact A'].
  - injection e as e1 e2. subst o s1. unfold entry. rewrite Gs. eexists. split; [reflexivity | exact A'].
  - injection e as e1 e2. subst o s1. rewrite Gfo. eexists. split; [reflexivity | exact A'].
  - injection e as e1 e2. subst o s1. unfold maker. rewrite Gc, Go. eexists. split; [reflexivity |].
    apply grows_with_place. exact A'.
Qed.



(* ------------------------------------------------ the checks kept *)

Lemma in_remove_one x c l : In x (remove_one c l) -> In x l.
Proof.
  induction l as [|y l IH]; simpl; auto.
  destruct (andb _ _); [intros H; right; auto | intros [H|H]; [left | right]; auto].
Qed.

Lemma kept_inside_in q o l c : kept_inside q o l = Some c -> In c l.
Proof.
  induction l as [|y l IH]; simpl; [discriminate |].
  destruct (inside q o y); [intros e; inversion e; subst; left; auto | intros e; right; auto].
Qed.

Lemma woken_in s f c : In c (woken s f) -> In c (waiting s).
Proof. unfold woken. intros H. apply filter_In in H. destruct H; auto. Qed.

Lemma reading_stops s q g s1 :
  reading improve final s q = Some (Stops (Waits g), s1) -> reads_fixed (SAsk q) -> fixed g.
Proof.
  destruct q; simpl; try (intros e; inversion e; fail).
  - destruct (find (facts s) (fact_code f)) as [w|]; [destruct (at_least improve (fact_code f) v w)|]; intros e; inversion e; subst; auto.
  - destruct (find (facts s) (fact_code f)) as [w|]; [destruct (final (fact_code f) w)|]; intros e; inversion e; subst; auto.
Qed.

Lemma reading_waiting s q o s1 : reading improve final s q = Some (o, s1) -> waiting s1 = waiting s.
Proof.
  destruct q; simpl; intros e; try discriminate; inversion e; subst; auto.
Qed.

Lemma checked_stops s q us a t0 s1 : checked s q us a (Stops t0) s1 -> t0 = Bounded.
Proof. intros H. inversion H; auto. Qed.

(* -------------------------------------------------- the simulation *)

Lemma set_aside_kept s : kept_fixed (set_aside s).
Proof. intros c H. destruct H. Qed.

Scheme run_loc := Induction for Design.run Sort Prop
  with asked_loc := Induction for Design.asked Sort Prop
  with rounds_loc := Induction for Design.rounds Sort Prop
  with checked_loc := Induction for Design.checked Sort Prop
  with wake_loc := Induction for Design.wake Sort Prop.
Combined Scheme design_loc from run_loc, asked_loc, rounds_loc, checked_loc, wake_loc.

Theorem locality_all :
  (forall s p o s1, run s p o s1 -> kept_fixed s -> only reads_any p ->
     kept_fixed s1 /\ (only reads_fixed p -> stops_fixed o) /\
     (forall t, grows s t -> stays_absent o -> exists t1, run t p o t1 /\ grows s1 t1)) /\
  (forall s q o s1, asked s q o s1 -> kept_fixed s -> reads_any (SAsk q) ->
     kept_fixed s1 /\ (reads_fixed (SAsk q) -> stops_fixed o) /\
     (forall t, grows s t -> stays_absent o -> exists t1, asked t q o t1 /\ grows s1 t1)) /\
  (forall s q a o s1, rounds s q a o s1 -> kept_fixed s -> reach q ->
     kept_fixed s1 /\ (local q -> stops_fixed o) /\
     (forall t, grows s t -> stays_absent o -> exists t1, rounds t q a o t1 /\ grows s1 t1)) /\
  (forall s q us a o s1, checked s q us a o s1 -> kept_fixed s -> local q ->
     kept_fixed s1 /\ (forall t, grows s t -> exists t1, checked t q us a o t1 /\ grows s1 t1)) /\
  (forall s cs o s1, wake s cs o s1 -> kept_fixed s -> (forall c, In c cs -> local (of_question c) /\ fixed (on c)) ->
     kept_fixed s1 /\ (forall t, grows s t -> exists t1, wake t cs o t1 /\ grows s1 t1)).
Proof.
  apply (design_loc improve final rule declare
    (fun s p o s1 _ => kept_fixed s -> only reads_any p ->
       kept_fixed s1 /\ (only reads_fixed p -> stops_fixed o) /\
       (forall t, grows s t -> stays_absent o -> exists t1, run t p o t1 /\ grows s1 t1))
    (fun s q o s1 _ => kept_fixed s -> reads_any (SAsk q) ->
       kept_fixed s1 /\ (reads_fixed (SAsk q) -> stops_fixed o) /\
       (forall t, grows s t -> stays_absent o -> exists t1, asked t q o t1 /\ grows s1 t1))
    (fun s q a o s1 _ => kept_fixed s -> reach q ->
       kept_fixed s1 /\ (local q -> stops_fixed o) /\
       (forall t, grows s t -> stays_absent o -> exists t1, rounds t q a o t1 /\ grows s1 t1))
    (fun s q us a o s1 _ => kept_fixed s -> local q ->
       kept_fixed s1 /\ (forall t, grows s t -> exists t1, checked t q us a o t1 /\ grows s1 t1))
    (fun s cs o s1 _ => kept_fixed s -> (forall c, In c cs -> local (of_question c) /\ fixed (on c)) ->
       kept_fixed s1 /\ (forall t, grows s t -> exists t1, wake t cs o t1 /\ grows s1 t1))).
  (* Ret *)
  - intros s r K O. split; [auto | split; [intros _ g e; discriminate |]].
    intros t A _. exists t. split; [constructor | auto].
  (* Ask *)
  - intros s q k r s1 o s2 Ha IHa Hr IHr K O. inversion O as [| q' k' P Ok | | | |]; subst.
    destruct (IHa K P) as [K1 [F1 S1]]. destruct (IHr K1 (Ok r)) as [K2 [F2 S2]].
    split; [auto | split].
    + intros Of. inversion Of; subst. auto.
    + intros t A Sa. destruct (S1 t A) as [t1 [R1 G1]]; [intros g e; discriminate |].
      destruct (S2 t1 G1 Sa) as [t2 [R2 G2]]. exists t2. split; [eapply run_ask; eauto | auto].
  (* Ask, stops *)
  - intros s q k t0 s1 Ha IHa K O. inversion O as [| q' k' P Ok | | | |]; subst.
    destruct (IHa K P) as [K1 [F1 S1]]. split; [auto | split].
    + intros Of. inversion Of; subst. auto.
    + intros t A Sa. destruct (S1 t A Sa) as [t1 [R1 G1]]. exists t1. split; [eapply run_ask_stops; eauto | auto].
  (* Tell *)
  - intros s f v k s1 s2 o s3 M e Hw IHw Hr IHr K O. inversion O as [| | f' v' k' P Ok | | |]; subst. simpl in P.
    destruct (tell_frame improve s _ v s1 e) as [_ W1].
    assert (K1 : kept_fixed s1) by (unfold kept_fixed; rewrite W1; auto).
    destruct (IHw K1) as [K2 S2]; [intros c Hc; apply K1; eapply woken_in; eauto |].
    destruct (IHr K2 Ok) as [K3 [F3 S3]].
    split; [auto | split].
    + intros Of. inversion Of; subst. auto.
    + intros t A Sa. pose proof (grows_tell s t _ v A P) as T. rewrite e in T.
      destruct (tell_fact improve t (fact_code f) v) as [t1|] eqn:et; [| contradiction].
      destruct (S2 t1 T) as [t2 [R2 G2]].
      assert (Wk : woken t1 (fact_code f) = woken s1 (fact_code f)) by (unfold woken; open_grows T; rewrite Gw; auto).
      assert (Mt : may_tell t f = true) by (unfold may_tell, maker in *; open_grows A; rewrite <- Go; auto).
      destruct (S3 t2 G2 Sa) as [t3 [R3 G3]]. exists t3. split; [eapply run_tell; eauto; rewrite Wk; eauto | auto].
  (* Tell, woken checks refuse *)
  - intros s f v k s1 d s2 M e Hw IHw K O. inversion O as [| | f' v' k' P Ok | | |]; subst. simpl in P.
    destruct (tell_frame improve s _ v s1 e) as [_ W1].
    assert (K1 : kept_fixed s1) by (unfold kept_fixed; rewrite W1; auto).
    destruct (IHw K1) as [K2 S2]; [intros c Hc; apply K1; eapply woken_in; eauto |].
    split; [auto | split; [intros _ g x; discriminate |]].
    intros t A Sa. pose proof (grows_tell s t _ v A P) as T. rewrite e in T.
    destruct (tell_fact improve t (fact_code f) v) as [t1|] eqn:et; [| contradiction].
    destruct (S2 t1 T) as [t2 [R2 G2]].
    assert (Wk : woken t1 (fact_code f) = woken s1 (fact_code f)) by (unfold woken; open_grows T; rewrite Gw; auto).
    assert (Mt : may_tell t f = true) by (unfold may_tell, maker in *; open_grows A; rewrite <- Go; auto).
    exists t2. split; [eapply run_tell_wakes_refused; eauto; rewrite Wk; eauto | auto].
  (* Tell, refused *)
  - intros s f v k M e K O. inversion O as [| | f' v' k' P Ok | | |]; subst. simpl in P.
    split; [auto | split; [intros _ g x; discriminate |]].
    intros t A Sa. pose proof (grows_tell s t _ v A P) as T. rewrite e in T.
    destruct (tell_fact improve t (fact_code f) v) as [t1|] eqn:et; [contradiction |].
    assert (Mt : may_tell t f = true) by (unfold may_tell, maker in *; open_grows A; rewrite <- Go; auto).
    exists t. split; [eapply run_tell_refused; eauto | auto].
  (* Tell, not its block *)
  - intros s f v k M K O. split; [auto | split; [intros _ g x; discriminate |]].
    intros t A Sa.
    assert (Mt : may_tell t f = false) by (unfold may_tell, maker in *; open_grows A; rewrite <- Go; auto).
    exists t. split; [eapply run_tell_not_its_block; eauto | auto].
  (* Check *)
  - intros s q us a k s1 o s2 Hc IHc Hr IHr K O. inversion O as [| | | q' us' a' k' P Ok | |]; subst. simpl in P.
    destruct (IHc K P) as [K1 S1]. destruct (IHr K1 Ok) as [K2 [F2 S2]]. split; [auto | split].
    + intros Of. inversion Of; subst. auto.
    + intros t A Sa. destruct (S1 t A) as [t1 [R1 G1]]. destruct (S2 t1 G1 Sa) as [t2 [R2 G2]].
      exists t2. split; [eapply run_check; eauto | auto].
  (* Check, refused *)
  - intros s q us a k d s1 Hc IHc K O. inversion O as [| | | q' us' a' k' P Ok | |]; subst. simpl in P.
    destruct (IHc K P) as [K1 S1]. split; [auto | split; [intros _ g x; discriminate |]].
    intros t A Sa. destruct (S1 t A) as [t1 [R1 G1]].
    exists t1. split; [eapply run_check_refused; eauto | auto].
  (* Check, stops *)
  - intros s q us a k t0 s1 Hc IHc K O. inversion O as [| | | q' us' a' k' P Ok | |]; subst. simpl in P.
    destruct (IHc K P) as [K1 S1]. pose proof (checked_stops _ _ _ _ _ _ Hc) as B; subst. split; [auto | split].
    + intros _ g e; discriminate.
    + intros t A Sa. destruct (S1 t A) as [t1 [R1 G1]]. exists t1. split; [eapply run_check_stops; eauto | auto].
  (* Put *)
  - intros s p body k s0 r s1 o s2 e Hb IHb Hr IHr K O. inversion O as [| | | | p' b' k' P Ob Ok |]; subst.
    destruct (enter_open p s s0 e) as [_ [_ [_ W0]]].
    assert (K0 : kept_fixed s0) by (unfold kept_fixed; rewrite W0; auto).
    destruct (IHb K0 Ob) as [K1 [F1 S1]].
    assert (Kr : kept_fixed (restore s s1)) by (unfold kept_fixed, restore; simpl; auto).
    destruct (IHr Kr (Ok _)) as [K2 [F2 S2]]. split; [auto | split].
    + intros Of. inversion Of; subst. auto.
    + intros t A Sa. pose proof (grows_enter s t p A) as T. rewrite e in T.
      destruct (enter p t) as [t0|] eqn:et; [| contradiction].
      destruct (S1 t0 T) as [t1 [R1 G1]]; [intros g x; discriminate |].
      destruct (S2 _ (grows_restore _ _ _ _ A G1) Sa) as [t2 [R2 G2]].
      exists t2. split; [eapply run_put; eauto | auto].
  (* Put, stops *)
  - intros s p body k s0 t0 s1 e Hb IHb K O. inversion O as [| | | | p' b' k' P Ob Ok |]; subst.
    destruct (enter_open p s s0 e) as [_ [_ [_ W0]]].
    assert (K0 : kept_fixed s0) by (unfold kept_fixed; rewrite W0; auto).
    destruct (IHb K0 Ob) as [K1 [F1 S1]]. split; [unfold kept_fixed, restore; simpl; auto | split].
    + intros Of. inversion Of; subst. auto.
    + intros t A Sa. pose proof (grows_enter s t p A) as T. rewrite e in T.
      destruct (enter p t) as [t2|] eqn:et; [| contradiction].
      destruct (S1 t2 T Sa) as [t1 [R1 G1]].
      exists (restore t t1). split; [eapply run_put_stops; eauto | apply grows_restore; auto].
  (* Put, refused *)
  - intros s p body k o s2 e Hr IHr K O. inversion O as [| | | | p' b' k' P Ob Ok |]; subst.
    destruct (IHr K (Ok _)) as [K2 [F2 S2]]. split; [auto | split].
    + intros Of. inversion Of; subst. auto.
    + intros t A Sa. pose proof (grows_enter s t p A) as T. rewrite e in T.
      destruct (enter p t) as [t0|] eqn:et; [contradiction |].
      destruct (S2 t A Sa) as [t2 [R2 G2]]. exists t2. split; [eapply run_put_refused; eauto | auto].
  (* Attempt, ok *)
  - intros s body k v s1 s2 o s3 Hb IHb W Hw IHw Hr IHr K O. inversion O as [| | | | | b' k' P Ob Ok]; subst.
    destruct (IHb (set_aside_kept s) Ob) as [K1 [F1 S1]].
    destruct (IHw ltac:(unfold kept_fixed, rejoined; simpl; auto) K) as [K2 S2].
    destruct (IHr K2 (Ok _)) as [K3 [F3 S3]]. split; [auto | split].
    + intros Of. inversion Of; subst. auto.
    + intros t A Sa. destruct (S1 _ (grows_set_aside _ _ A)) as [t1 [R1 G1]]; [intros g x; discriminate |].
      assert (Wt : waiting t1 = []) by (open_grows G1; rewrite <- Gw; auto).
      assert (Ws : waiting t = waiting s) by (open_grows A; auto).
      destruct (S2 _ (grows_rejoined _ _ _ _ A G1)) as [t2 [R2 G2]].
      destruct (S3 t2 G2 Sa) as [t3 [R3 G3]].
      exists t3. split; [eapply run_attempt_ok; eauto; rewrite Ws; eauto | auto].
  (* Attempt, a check kept before it refuses *)
  - intros s body k v s1 d s2 Hb IHb W Hw IHw K O. inversion O as [| | | | | b' k' P Ob Ok]; subst.
    destruct (IHb (set_aside_kept s) Ob) as [K1 [F1 S1]].
    destruct (IHw ltac:(unfold kept_fixed, rejoined; simpl; auto) K) as [K2 S2].
    split; [auto | split; [intros _ g x; discriminate |]].
    intros t A Sa. destruct (S1 _ (grows_set_aside _ _ A)) as [t1 [R1 G1]]; [intros g x; discriminate |].
    assert (Wt : waiting t1 = []) by (open_grows G1; rewrite <- Gw; auto).
    assert (Ws : waiting t = waiting s) by (open_grows A; auto).
    destruct (S2 _ (grows_rejoined _ _ _ _ A G1)) as [t2 [R2 G2]].
    exists t2. split; [eapply run_attempt_wakes_conflict; eauto; rewrite Ws; eauto | auto].
  (* Attempt, unsettled *)
  - intros s body k r s1 c cs Hb IHb W K O. inversion O as [| | | | | b' k' P Ob Ok]; subst.
    destruct (IHb (set_aside_kept s) Ob) as [K1 [F1 S1]].
    split; [unfold kept_fixed, undo; simpl; auto | split].
    + intros _ g e. inversion e; subst. apply (K1 c). rewrite W. left. auto.
    + intros t A Sa. destruct (S1 _ (grows_set_aside _ _ A)) as [t1 [R1 G1]]; [intros g x; discriminate |].
      assert (Wt : waiting t1 = c :: cs) by (open_grows G1; rewrite <- Gw; auto).
      exists (undo t (rejoined t t1)). split; [eapply run_attempt_unsettled; eauto |].
      rewrite (undo_set_aside improve final rule declare _ _ _ _ Hb), (undo_set_aside improve final rule declare _ _ _ _ R1).
      open_grows G1. rewrite Gc. apply grows_with_place. auto.
  (* Attempt, refused *)
  - intros s body k d s1 o s2 Hb IHb W Hr IHr K O. inversion O as [| | | | | b' k' P Ob Ok]; subst.
    destruct (IHb (set_aside_kept s) Ob) as [K1 [F1 S1]].
    assert (Ku : kept_fixed (undo s (rejoined s s1))) by (unfold kept_fixed, undo; simpl; auto).
    destruct (IHr Ku (Ok _)) as [K2 [F2 S2]]. split; [auto | split].
    + intros Of. inversion Of; subst. auto.
    + intros t A Sa. destruct (S1 _ (grows_set_aside _ _ A)) as [t1 [R1 G1]]; [intros g x; discriminate |].
      assert (Wt : waiting t1 = []) by (open_grows G1; rewrite <- Gw; auto).
      assert (U : grows (undo s (rejoined s s1)) (undo t (rejoined t t1))).
      { rewrite (undo_set_aside improve final rule declare _ _ _ _ Hb), (undo_set_aside improve final rule declare _ _ _ _ R1).
        open_grows G1. rewrite Gc. apply grows_with_place. auto. }
      destruct (S2 _ U Sa) as [t2 [R2 G2]].
      exists t2. split; [eapply run_attempt_refused; eauto | auto].
  (* Attempt, a conflict taken back *)
  - intros s body k d s1 o s2 Hb IHb Hr IHr K O. inversion O as [| | | | | b' k' P Ob Ok]; subst.
    destruct (IHb (set_aside_kept s) Ob) as [K1 [F1 S1]].
    assert (Ku : kept_fixed (undo s (rejoined s s1))) by (unfold kept_fixed, undo; simpl; auto).
    destruct (IHr Ku (Ok _)) as [K2 [F2 S2]]. split; [auto | split].
    + intros Of. inversion Of; subst. auto.
    + intros t A Sa. destruct (S1 _ (grows_set_aside _ _ A)) as [t1 [R1 G1]]; [intros g x; discriminate |].
      assert (U : grows (undo s (rejoined s s1)) (undo t (rejoined t t1))).
      { rewrite (undo_set_aside improve final rule declare _ _ _ _ Hb), (undo_set_aside improve final rule declare _ _ _ _ R1).
        open_grows G1. rewrite Gc. apply grows_with_place. auto. }
      destruct (S2 _ U Sa) as [t2 [R2 G2]].
      exists t2. split; [eapply run_attempt_conflict; eauto | auto].
  (* Attempt, stops *)
  - intros s body k t0 s1 Hb IHb Nc K O. inversion O as [| | | | | b' k' P Ob Ok]; subst.
    destruct (IHb (set_aside_kept s) Ob) as [K1 [F1 S1]].
    split; [unfold kept_fixed, undo; simpl; auto | split].
    + intros Of. inversion Of; subst. auto.
    + intros t A Sa. destruct (S1 _ (grows_set_aside _ _ A) Sa) as [t1 [R1 G1]].
      exists (undo t (rejoined t t1)). split; [eapply run_attempt_stops; eauto |].
      rewrite (undo_set_aside improve final rule declare _ _ _ _ Hb), (undo_set_aside improve final rule declare _ _ _ _ R1).
      open_grows G1. rewrite Gc. apply grows_with_place. auto.
  (* asked: a reading *)
  - intros s q o s1 e K Rq. split; [unfold kept_fixed; rewrite (reading_waiting _ _ _ _ e); auto | split].
    + intros P g eo. subst. eapply reading_stops; eauto.
    + intros t A Sa. destruct (grows_reading s t q o s1 A Sa e) as [t1 [e1 G1]].
      exists t1. split; [apply asked_here; auto | auto].
  (* asked: a rule's answer *)
  - intros s q us v r s1 Vw n Hr IHr Ks K Rq.
    destruct (IHr ltac:(unfold kept_fixed, viewed; simpl; auto) Rq) as [K1 [F1 S1]].
    split; [destruct (refused r); unfold kept_fixed, undo, closed; simpl; auto | split].
    + intros _ g e. destruct r as [w|]; [destruct (passes (declare q) w)|]; discriminate.
    + intros t A Sa. open_grows A.
      destruct (S1 _ (grows_viewed _ _ v A)) as [t1 [R1 G1]]; [intros g x; discriminate |].
      exists (if refused r then undo t (closed t t1) else closed t t1). split.
      * apply asked_ruled with (v := v); [rewrite <- Gs; auto | rewrite <- Go; auto | auto |].
        intros Rr. open_grows' G1. rewrite <- Go, <- Hw. auto.
      * destruct (refused r); [| apply grows_closed; auto].
        rewrite (undo_closed_rounds improve final rule declare _ _ _ _ _ _ Hr), (undo_closed_rounds improve final rule declare _ _ _ _ _ _ R1).
        rewrite <- Gc. apply grows_with_place. auto.
  (* asked: refused with a check kept *)
  - intros s q us v d s1 c Vw n Hr IHr Kc K Rq.
    destruct (IHr ltac:(unfold kept_fixed, viewed; simpl; auto) Rq) as [K1 [F1 S1]].
    split; [unfold kept_fixed, undo; simpl; auto | split].
    + intros _ g e. inversion e; subst. apply (K1 c). eapply kept_inside_in; eauto.
    + intros t A Sa. open_grows A.
      destruct (S1 _ (grows_viewed _ _ v A)) as [t1 [R1 G1]]; [intros g x; discriminate |].
      exists (undo t (closed t t1)). split.
      * eapply asked_ruled_unsettled with (v := v); [rewrite <- Gs; auto | rewrite <- Go; auto | eauto |].
        open_grows' G1. rewrite <- Go, <- Hw. eauto.
      * rewrite (undo_closed_rounds improve final rule declare _ _ _ _ _ _ Hr), (undo_closed_rounds improve final rule declare _ _ _ _ _ _ R1).
        rewrite <- Gc. apply grows_with_place. auto.
  (* asked: the rule stops *)
  - intros s q us v t0 s1 Vw n Hr IHr K Rq.
    destruct (IHr ltac:(unfold kept_fixed, viewed; simpl; auto) Rq) as [K1 [F1 S1]].
    split; [unfold kept_fixed, undo; simpl; auto | split].
    + intros P. apply F1. exact P.
    + intros t A Sa. open_grows A.
      destruct (S1 _ (grows_viewed _ _ v A) Sa) as [t1 [R1 G1]].
      exists (undo t (closed t t1)). split; [eapply asked_ruled_stops with (v := v); [rewrite <- Gs; auto | rewrite <- Go; auto | auto] |].
      rewrite (undo_closed_rounds improve final rule declare _ _ _ _ _ _ Hr), (undo_closed_rounds improve final rule declare _ _ _ _ _ _ R1).
      rewrite <- Gc. apply grows_with_place. auto.
  (* asked: a cycle *)
  - intros s q us v a Vw e K Rq. split; [exact K | split; [intros _ g x; discriminate |]].
    intros t A _. pose proof A as A'. open_grows A. exists (with_place t (advance (place t))).
    split; [eapply asked_cycle; [rewrite <- Gs; eauto | rewrite <- Go; eauto] | rewrite <- Gc; apply grows_with_place; auto].
  - intros s q us v Vw e K Rq. split; [exact K | split; [intros _ g x; discriminate |]].
    intros t A _. pose proof A as A'. open_grows A. exists (with_place t (advance (place t))).
    split; [eapply asked_cycle_refused; [rewrite <- Gs; eauto | rewrite <- Go; eauto] | rewrite <- Gc; apply grows_with_place; auto].
  (* asked: no view *)
  - intros s q us Vw K Rq. split; [exact K | split; [intros _ g x; discriminate |]].
    intros t A _. pose proof A as A'. open_grows A. exists (with_place t (advance (place t))).
    split; [apply asked_no_view; rewrite <- Gs; auto | rewrite <- Gc; apply grows_with_place; auto].
  (* rounds: found *)
  - intros s q a r s1 H IH M K Rq.
    destruct (IH ltac:(unfold kept_fixed, opened; simpl; auto) (rules_read_any _ _ Rq)) as [K1 [F1 S1]].
    split; [auto | split; [intros _ g x; discriminate |]].
    intros t A _.
    rewrite (guards_fixed (sealed_facts final s) (sealed_facts final t) q Rq (fun f F => grows_fixed_sealed s t f A F)) in S1.
    assert (Ks : key_of q (scope s) = key_of q (scope t)) by (open_grows A; rewrite Gs; auto).
    rewrite Ks in S1.
    destruct (S1 _ (grows_opened _ _ _ a A)) as [t1 [R1 G1]]; [intros g x; discriminate |].
    exists t1. split; [apply rounds_found; auto | auto].
  (* rounds: again *)
  - intros s q x v s1 y o s2 H IH J N Ks _ IH2 K Rq.
    destruct (IH ltac:(unfold kept_fixed, opened; simpl; auto) (rules_read_any _ _ Rq)) as [K1 [F1 S1]].
    destruct (IH2 K Rq) as [K2 [F2 S2]]. split; [auto | split; [auto |]].
    intros t A Sa.
    rewrite (guards_fixed (sealed_facts final s) (sealed_facts final t) q Rq (fun f F => grows_fixed_sealed s t f A F)) in S1.
    assert (Ke : key_of q (scope s) = key_of q (scope t)) by (open_grows A; rewrite Gs; auto).
    rewrite Ke in S1, Ks.
    destruct (S1 _ (grows_opened _ _ _ (Some x) A)) as [t1 [R1 G1]]; [intros g z; discriminate |].
    destruct (S2 t A Sa) as [t2 [R2 G2]].
    exists t2. split; [| auto]. eapply rounds_again; eauto.
    open_grows A. open_grows' G1. rewrite <- Go, <- Hw. auto.
  (* rounds: unsettled *)
  - intros s q x v s1 y c H IH J N Kc K Rq.
    destruct (IH ltac:(unfold kept_fixed, opened; simpl; auto) (rules_read_any _ _ Rq)) as [K1 [F1 S1]].
    split; [auto | split].
    + intros _ g e. inversion e; subst. apply (K1 c). eapply kept_inside_in; eauto.
    + intros t A Sa.
      rewrite (guards_fixed (sealed_facts final s) (sealed_facts final t) q Rq (fun f F => grows_fixed_sealed s t f A F)) in S1.
      assert (Ke : key_of q (scope s) = key_of q (scope t)) by (open_grows A; rewrite Gs; auto).
      rewrite Ke in S1, Kc.
      destruct (S1 _ (grows_opened _ _ _ (Some x) A)) as [t1 [R1 G1]]; [intros g z; discriminate |].
      exists t1. split; [| auto]. eapply rounds_unsettled; eauto.
      open_grows A. open_grows' G1. rewrite <- Go, <- Hw. auto.
  (* rounds: stops *)
  - intros s q a t0 s1 H IH K Rq.
    destruct (IH ltac:(unfold kept_fixed, opened; simpl; auto) (rules_read_any _ _ Rq)) as [K1 [F1 S1]].
    split; [auto | split].
    + intros L. apply F1. apply local_rules_read_fixed. auto.
    + intros t A Sa.
      rewrite (guards_fixed (sealed_facts final s) (sealed_facts final t) q Rq (fun f F => grows_fixed_sealed s t f A F)) in S1.
      assert (Ke : key_of q (scope s) = key_of q (scope t)) by (open_grows A; rewrite Gs; auto).
      rewrite Ke in S1.
      destruct (S1 _ (grows_opened _ _ _ a A) Sa) as [t1 [R1 G1]].
      exists t1. split; [apply rounds_stops; auto | auto].
  (* checked: now *)
  - intros s q us a b s1 Ha IHa K L. destruct (IHa K (local_reached q L)) as [K1 [F1 S1]]. split; [auto |].
    intros t A. destruct (S1 t A) as [t1 [R1 G1]]; [intros g x; discriminate |].
    exists t1. split; [apply checked_now; auto | auto].
  (* checked: refused *)
  - intros s q us a d s1 Ha IHa K L. destruct (IHa K (local_reached q L)) as [K1 [F1 S1]]. split; [auto |].
    intros t A. destruct (S1 t A) as [t1 [R1 G1]]; [intros g x; discriminate |].
    exists t1. split; [apply checked_refused; auto | auto].
  (* checked: kept *)
  - intros s q us a f s1 Ha IHa K L. destruct (IHa K (local_reached q L)) as [K1 [F1 S1]].
    assert (Ff : fixed f) by (apply (F1 L); auto).
    split; [unfold kept_fixed, keep, with_place; simpl; intros c [e|H]; [subst; simpl; auto | apply K; auto] |].
    intros t A. destruct (S1 t A) as [t1 [R1 G1]]; [intros g e; inversion e; subst; left; auto |].
    exists (keep (with_place t (advance (place t))) (Pending q a f (scope t) (forces t) (open t) us (place t))).
    split; [eapply checked_kept; eauto |].
    open_grows A. rewrite <- Gs, <- Gfo, <- Go, <- Gc. apply grows_keep. apply grows_with_place. auto.
  (* checked: a conflict *)
  - intros s q us a d s1 Ha IHa K L. destruct (IHa K (local_reached q L)) as [K1 [F1 S1]]. split; [auto |].
    intros t A. destruct (S1 t A) as [t1 [R1 G1]]; [intros g x; discriminate |].
    exists t1. split; [apply checked_conflict; auto | auto].
  (* checked: bounded *)
  - intros s q us a s1 Ha IHa K L. destruct (IHa K (local_reached q L)) as [K1 [F1 S1]]. split; [auto |].
    intros t A. destruct (S1 t A) as [t1 [R1 G1]]; [intros g e; discriminate |].
    exists t1. split; [eapply checked_bounded; eauto | auto].
  (* wake: none *)
  - intros s K L. split; [auto |]. intros t A. exists t. split; [constructor | auto].
  (* wake: a check holds *)
  - intros s c cs s1 o s2 Hc IHc Hw IHw K L.
    destruct (L c (or_introl eq_refl)) as [Lc Fc].
    destruct (IHc ltac:(unfold kept_fixed, rescope; simpl; intros x H; apply K; eapply in_remove_one; eauto) Lc) as [K1 S1].
    destruct (IHw ltac:(unfold kept_fixed, back; simpl; auto) (fun x H => L x (or_intror H))) as [K2 S2].
    split; [auto |]. intros t A.
    destruct (S1 _ (grows_rescope _ _ c A)) as [t1 [R1 G1]].
    destruct (S2 _ (grows_back _ _ _ _ A G1)) as [t2 [R2 G2]].
    exists t2. split; [eapply wake_some; eauto | auto].
  (* wake: a check refuses *)
  - intros s c cs d s1 o s2 Hc IHc Hw IHw K L.
    destruct (L c (or_introl eq_refl)) as [Lc Fc].
    destruct (IHc ltac:(unfold kept_fixed, rescope; simpl; intros x H; apply K; eapply in_remove_one; eauto) Lc) as [K1 S1].
    destruct (IHw ltac:(unfold kept_fixed, back; simpl; auto) (fun x H => L x (or_intror H))) as [K2 S2].
    split; [auto |]. intros t A.
    destruct (S1 _ (grows_rescope _ _ c A)) as [t1 [R1 G1]].
    destruct (S2 _ (grows_back _ _ _ _ A G1)) as [t2 [R2 G2]].
    exists t2. split; [eapply wake_refused; eauto | auto].
Qed.

Theorem more_facts_same_run :
  forall s p o s1, run s p o s1 -> kept_fixed s -> only reads_any p ->
  kept_fixed s1 /\ (only reads_fixed p -> stops_fixed o) /\
  (forall t, grows s t -> stays_absent o -> exists t1, run t p o t1 /\ grows s1 t1).
Proof. apply locality_all. Qed.

(* ------------------------------------------- what a run adds is owned *)

Definition adds_owned (s s1 : state) := forall f v, find (facts s1) f = Some v -> find (facts s) f = None -> owned f.

Lemma adds_refl s : adds_owned s s.
Proof. intros f v e n. congruence. Qed.

Lemma adds_trans s s1 s2 : adds_owned s s1 -> adds_owned s1 s2 -> adds_owned s s2.
Proof.
  intros A B f v e n. destruct (find (facts s1) f) as [w|] eqn:E1; [eapply A; eauto | eapply B; eauto].
Qed.

Lemma adds_same s s1 : facts s1 = facts s -> adds_owned s s1.
Proof. intros E f v e n. rewrite E in e. congruence. Qed.

Lemma adds_tell s f v s1 : tell_fact improve s f v = Some s1 -> owned f -> adds_owned s s1.
Proof.
  unfold tell_fact. intros e O g x H N.
  destruct (find (facts s) f) as [w|] eqn:Fs;
    [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|]; inversion e; subst; simpl in H;
    try congruence; destruct (Nat.eqb g f) eqn:Eg; try congruence; apply Nat.eqb_eq in Eg; subst; auto.
Qed.

Ltac adds := repeat first
  [ apply adds_refl
  | apply adds_same; reflexivity
  | eapply adds_trans; [solve [eauto] |] ].

Theorem adds_all :
  (forall s p o s1, run s p o s1 -> kept_fixed s -> only reads_any p -> adds_owned s s1) /\
  (forall s q o s1, asked s q o s1 -> kept_fixed s -> reads_any (SAsk q) -> adds_owned s s1) /\
  (forall s q a o s1, rounds s q a o s1 -> kept_fixed s -> reach q -> adds_owned s s1) /\
  (forall s q us a o s1, checked s q us a o s1 -> kept_fixed s -> local q -> adds_owned s s1) /\
  (forall s cs o s1, wake s cs o s1 -> kept_fixed s -> (forall c, In c cs -> local (of_question c) /\ fixed (on c)) ->
     adds_owned s s1).
Proof.
  destruct locality_all as [Lrun [Lasked [Lrounds [Lchecked Lwake]]]].
  apply (design_loc improve final rule declare
    (fun s p o s1 _ => kept_fixed s -> only reads_any p -> adds_owned s s1)
    (fun s q o s1 _ => kept_fixed s -> reads_any (SAsk q) -> adds_owned s s1)
    (fun s q a o s1 _ => kept_fixed s -> reach q -> adds_owned s s1)
    (fun s q us a o s1 _ => kept_fixed s -> local q -> adds_owned s s1)
    (fun s cs o s1 _ => kept_fixed s -> (forall c, In c cs -> local (of_question c) /\ fixed (on c)) -> adds_owned s s1)).
  - intros. apply adds_refl.
  - intros s q k r s1 o s2 Ha IHa Hr IHr K O. inversion O as [| q' k' P Ok | | | |]; subst.
    destruct (Lasked _ _ _ _ Ha K P) as [K1 _].
    eapply adds_trans; [apply IHa; auto | apply IHr; auto].
  - intros s q k t0 s1 Ha IHa K O. inversion O as [| q' k' P Ok | | | |]; subst. apply IHa; auto.
  - intros s f v k s1 s2 o s3 M e Hw IHw Hr IHr K O. inversion O as [| | f' v' k' P Ok | | |]; subst. simpl in P.
    destruct (tell_frame improve s _ v s1 e) as [_ W1].
    assert (K1 : kept_fixed s1) by (unfold kept_fixed; rewrite W1; auto).
    assert (L : forall c, In c (woken s1 (fact_code f)) -> local (of_question c) /\ fixed (on c)) by (intros c Hc; apply K1; eapply woken_in; eauto).
    destruct (Lwake _ _ _ _ Hw K1 L) as [K2 _].
    eapply adds_trans; [eapply adds_tell; eauto |]. eapply adds_trans; [apply IHw; auto | apply IHr; auto].
  - intros s f v k s1 d s2 M e Hw IHw K O. inversion O as [| | f' v' k' P Ok | | |]; subst. simpl in P.
    destruct (tell_frame improve s _ v s1 e) as [_ W1].
    assert (K1 : kept_fixed s1) by (unfold kept_fixed; rewrite W1; auto).
    assert (L : forall c, In c (woken s1 (fact_code f)) -> local (of_question c) /\ fixed (on c)) by (intros c Hc; apply K1; eapply woken_in; eauto).
    eapply adds_trans; [eapply adds_tell; eauto | apply IHw; auto].
  - intros. apply adds_refl.
  - intros. apply adds_refl.
  - intros s q us a k s1 o s2 Hc IHc Hr IHr K O. inversion O as [| | | q' us' a' k' P Ok | |]; subst. simpl in P.
    destruct (Lchecked _ _ _ _ _ _ Hc K P) as [K1 _].
    eapply adds_trans; [apply IHc; auto | apply IHr; auto].
  - intros s q us a k d s1 Hc IHc K O. inversion O as [| | | q' us' a' k' P Ok | |]; subst. simpl in P. apply IHc; auto.
  - intros s q us a k t0 s1 Hc IHc K O. inversion O as [| | | q' us' a' k' P Ok | |]; subst. simpl in P. apply IHc; auto.
  - intros s p body k s0 r s1 o s2 e Hb IHb Hr IHr K O. inversion O as [| | | | p' b' k' P Ob Ok |]; subst.
    destruct (enter_open p s s0 e) as [_ [F0 [_ W0]]].
    assert (K0 : kept_fixed s0) by (unfold kept_fixed; rewrite W0; auto).
    destruct (Lrun _ _ _ _ Hb K0 Ob) as [K1 _].
    assert (Kr : kept_fixed (restore s s1)) by (unfold kept_fixed, restore; simpl; auto).
    eapply adds_trans; [apply adds_same; exact F0 |].
    eapply adds_trans; [apply IHb; auto |].
    eapply adds_trans; [apply adds_same; reflexivity | apply IHr; auto].
  - intros s p body k s0 t0 s1 e Hb IHb K O. inversion O as [| | | | p' b' k' P Ob Ok |]; subst.
    destruct (enter_open p s s0 e) as [_ [F0 [_ W0]]].
    assert (K0 : kept_fixed s0) by (unfold kept_fixed; rewrite W0; auto).
    eapply adds_trans; [apply adds_same; exact F0 |].
    eapply adds_trans; [apply IHb; auto | apply adds_same; reflexivity].
  - intros s p body k o s2 e Hr IHr K O. inversion O as [| | | | p' b' k' P Ob Ok |]; subst. apply IHr; auto.
  - intros s body k v s1 s2 o s3 Hb IHb W Hw IHw Hr IHr K O. inversion O as [| | | | | b' k' P Ob Ok]; subst.
    destruct (Lrun _ _ _ _ Hb (set_aside_kept s) Ob) as [K1 _].
    assert (Kj : kept_fixed (rejoined s s1)) by (unfold kept_fixed, rejoined; simpl; auto).
    destruct (Lwake _ _ _ _ Hw Kj K) as [K2 _].
    eapply adds_trans; [apply adds_same; reflexivity |].
    eapply adds_trans; [apply IHb; [apply set_aside_kept | auto] |].
    eapply adds_trans; [apply adds_same; reflexivity |].
    eapply adds_trans; [apply IHw; auto | apply IHr; auto].
  - intros s body k v s1 d s2 Hb IHb W Hw IHw K O. inversion O as [| | | | | b' k' P Ob Ok]; subst.
    assert (Kj : kept_fixed (rejoined s s1)) by (unfold kept_fixed, rejoined; simpl; auto).
    eapply adds_trans; [apply adds_same; reflexivity |].
    eapply adds_trans; [apply IHb; [apply set_aside_kept | auto] |].
    eapply adds_trans; [apply adds_same; reflexivity | apply IHw; auto].
  - intros s body k r s1 c cs Hb IHb W K O.
    rewrite (undo_set_aside improve final rule declare _ _ _ _ Hb). apply adds_same. reflexivity.
  - intros s body k d s1 o s2 Hb IHb W Hr IHr K O. inversion O as [| | | | | b' k' P Ob Ok]; subst.
    assert (Ku : kept_fixed (undo s (rejoined s s1))) by (unfold kept_fixed, undo; simpl; auto).
    eapply adds_trans; [| apply IHr; auto].
    rewrite (undo_set_aside improve final rule declare _ _ _ _ Hb). apply adds_same. reflexivity.
  - intros s body k d s1 o s2 Hb IHb Hr IHr K O. inversion O as [| | | | | b' k' P Ob Ok]; subst.
    assert (Ku : kept_fixed (undo s (rejoined s s1))) by (unfold kept_fixed, undo; simpl; auto).
    eapply adds_trans; [| apply IHr; auto].
    rewrite (undo_set_aside improve final rule declare _ _ _ _ Hb). apply adds_same. reflexivity.
  - intros s body k t0 s1 Hb IHb Nc K O.
    rewrite (undo_set_aside improve final rule declare _ _ _ _ Hb). apply adds_same. reflexivity.
  - intros s q o s1 e K Rq. apply adds_same.
    destruct q; simpl in e; inversion e; subst; auto.
  - intros s q us v r s1 Vw n Hr IHr Ks K Rq. destruct (refused r).
    + rewrite (undo_closed_rounds improve final rule declare _ _ _ _ _ _ Hr). apply adds_same. reflexivity.
    + eapply adds_trans; [apply IHr; [unfold kept_fixed, viewed; simpl; auto | auto] | apply adds_same; reflexivity].
  - intros s q us v d s1 c Vw n Hr IHr Kc K Rq. rewrite (undo_closed_rounds improve final rule declare _ _ _ _ _ _ Hr). apply adds_same. reflexivity.
  - intros s q us v t0 s1 Vw n Hr IHr K Rq. rewrite (undo_closed_rounds improve final rule declare _ _ _ _ _ _ Hr). apply adds_same. reflexivity.
  - intros. apply adds_same. reflexivity.
  - intros. apply adds_same. reflexivity.
  - intros. apply adds_same. reflexivity.
  - intros s q a r s1 H IH M K Rq.
    eapply adds_trans; [apply adds_same; reflexivity |].
    apply IH; [unfold kept_fixed, opened; simpl; auto | apply rules_read_any; auto].
  - intros s q x v s1 y o s2 H IH J N Ks _ IH2 K Rq. apply IH2; auto.
  - intros s q x v s1 y c H IH J N Kc K Rq.
    eapply adds_trans; [apply adds_same; reflexivity |].
    apply IH; [unfold kept_fixed, opened; simpl; auto | apply rules_read_any; auto].
  - intros s q a t0 s1 H IH K Rq.
    eapply adds_trans; [apply adds_same; reflexivity |].
    apply IH; [unfold kept_fixed, opened; simpl; auto | apply rules_read_any; auto].
  - intros s q us a b s1 Ha IHa K L. apply IHa; auto. simpl. apply local_reached. auto.
  - intros s q us a d s1 Ha IHa K L. apply IHa; auto. simpl. apply local_reached. auto.
  - intros s q us a f s1 Ha IHa K L. apply adds_same. reflexivity.
  - intros s q us a d s1 Ha IHa K L. apply IHa; auto. simpl. apply local_reached. auto.
  - intros s q us a s1 Ha IHa K L. apply IHa; auto. simpl. apply local_reached. auto.
  - intros. apply adds_refl.
  - intros s c cs s1 o s2 Hc IHc Hw IHw K L.
    destruct (L c (or_introl eq_refl)) as [Lc Fc].
    assert (Kc : kept_fixed (rescope s c)) by (unfold kept_fixed, rescope; simpl; intros x H; apply K; eapply in_remove_one; eauto).
    destruct (Lchecked _ _ _ _ _ _ Hc Kc Lc) as [K1 _].
    eapply adds_trans; [apply adds_same; reflexivity |].
    eapply adds_trans; [apply IHc; auto |].
    eapply adds_trans; [apply adds_same; reflexivity |].
    apply IHw; [unfold kept_fixed, back; simpl; auto | intros x H; apply L; right; auto].
  - intros s c cs d s1 o s2 Hc IHc Hw IHw K L.
    destruct (L c (or_introl eq_refl)) as [Lc Fc].
    assert (Kc : kept_fixed (rescope s c)) by (unfold kept_fixed, rescope; simpl; intros x H; apply K; eapply in_remove_one; eauto).
    destruct (Lchecked _ _ _ _ _ _ Hc Kc Lc) as [K1 _].
    eapply adds_trans; [apply adds_same; reflexivity |].
    eapply adds_trans; [apply IHc; auto |].
    eapply adds_trans; [apply adds_same; reflexivity |].
    apply IHw; [unfold kept_fixed, back; simpl; auto | intros x H; apply L; right; auto].
Qed.

End Locality.

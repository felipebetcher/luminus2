(* A block's run, given more of other blocks' facts, does the same.

   Over the design. The facts split into those the block owns (only it
   tells them), those fixed before the run, and the rest: facts other
   blocks tell, which the block may only read. Take two stores where the
   second has every fact of the first, and the same owned and fixed facts,
   place, frame, mark and kept checks (`grows`).

   - `locality_all`: a run from the first store, of a program that keeps
     the discipline below, is a run from the second with the same
     outcome, ending at a store again related by `grows`, provided that,
     where the run stops on a wait, the fact waited on is fixed or among
     those the second store lacks too (`gone`). In particular a run that
     gives an answer gives the same answer, telling the same facts, from
     any store that has more of other blocks' facts. `more_facts_same_run`
     is that for a run.

   The discipline, on what a question's rule may do:
   - every rule tells only facts the block owns;
   - a check is made only of a local question: one whose rule, and every
     rule it reaches, reads only owned and fixed facts.
   A rule may read any fact by asking it; a wait on a fact of another
   block then stops the run, which no check catches. A check that caught
   it would be kept on that fact, and kept from one store while it runs
   at once from the other: the two runs part. The general case, with
   checks of any question, is #1039's (`DPersists.v`). *)
From Stdlib Require Import List Arith.
From Proof Require Import Design DCore DSimulate.
Import ListNotations.

Section Locality.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Local Abbreviation run := (run improve final cells_of rule declare).
Local Abbreviation tried := (tried improve final cells_of rule declare).
Local Abbreviation labels := (labels improve final cells_of rule declare).
Local Abbreviation asked := (asked improve final cells_of rule declare).
Local Abbreviation rounds := (rounds improve final cells_of rule declare).
Local Abbreviation checked := (checked improve final cells_of rule declare).
Local Abbreviation wake := (wake improve final cells_of rule declare).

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

Hypothesis rules_read_any : forall q, reach q -> only reads_any (rule q).
Hypothesis local_rules_read_fixed : forall q, local q -> only reads_fixed (rule q).

(* Facts of other blocks the second store lacks too. *)
Variable gone : nat -> Prop.
Hypothesis gone_unowned : forall g, gone g -> ~ owned g.

Definition grows (s t : state) :=
  (forall f v, find (facts s) f = Some v -> find (facts t) f = Some v) /\
  (forall f, fixed f -> find (facts s) f = find (facts t) f) /\
  place s = place t /\ scope s = scope t /\ forces s = forces t /\ open s = open t /\ waiting s = waiting t /\
  mark s = mark t /\ (forall g, gone g -> find (facts t) g = None).

(* A run that stops waits on a fixed fact, or on one the second store
   lacks too. *)
Definition stays_absent (o : outcome) := forall g, o = Stops (Waits g) -> fixed g \/ gone g.

Definition stops_fixed (o : outcome) := forall g, o = Stops (Waits g) -> fixed g.

(* A kept check is of a local question and waits, if on anything, on a
   fixed fact. *)
Definition fit (c : pending) := local (of_question c) /\ forall f, on c = Some f -> fixed f.
Definition kept_fixed (s : state) := forall c, In c (waiting s) -> fit c.

Lemma reads_fixed_any st : reads_fixed st -> reads_any st.
Proof. destruct st as [q| | | |]; simpl; auto; destruct q; simpl; auto. Qed.

Lemma only_weaken p : only reads_fixed p -> only reads_any p.
Proof. induction 1; constructor; auto using reads_fixed_any. Qed.

Lemma only_ask_inv a q k : only a (Ask q k) -> a (SAsk q) /\ (forall r, only a (k r)).
Proof. intros H. inversion H; subst; auto. Qed.
Lemma only_tell_inv a f v k : only a (Tell f v k) -> a (STell f v) /\ only a k.
Proof. intros H. inversion H; subst; auto. Qed.
Lemma only_check_inv a q us x k : only a (Check q us x k) -> a (SCheck q us) /\ only a k.
Proof. intros H. inversion H; subst; auto. Qed.
Lemma only_put_inv a p b k : only a (Put p b k) -> a (SPut p) /\ only a b /\ (forall r, only a (k r)).
Proof. intros H. inversion H; subst; auto. Qed.
Lemma only_attempt_inv a b k : only a (Attempt b k) -> only a b /\ (forall r, only a (k r)).
Proof. intros H. inversion H; subst; auto. Qed.

(* ------------------------------------------------------ the store ops *)

Ltac open_grows A := let X := fresh "X" in
  pose proof A as X; unfold grows in X; destruct X as (Gf & Gx & Gc & Gs & Gfo & Go & Gw & Gm & Gg).
Ltac open_grows' A := let X := fresh "X" in
  pose proof A as X; unfold grows in X; destruct X as (Hf & Hx & Hc & Hs & Hfo & Ho & Hw & Hm & Hg).

Lemma mk_grows s t :
  (forall f v, find (facts s) f = Some v -> find (facts t) f = Some v) ->
  (forall f, fixed f -> find (facts s) f = find (facts t) f) ->
  place s = place t -> scope s = scope t -> forces s = forces t -> open s = open t -> waiting s = waiting t ->
  mark s = mark t -> (forall g, gone g -> find (facts t) g = None) -> grows s t.
Proof. intros; unfold grows; auto 10. Qed.

Ltac grows_by A B := open_grows A; open_grows' B; apply mk_grows; simpl; auto; congruence.
Ltac grows_by1 A := open_grows A; apply mk_grows; simpl; auto; congruence.

Lemma grows_restore s t s1 t1 : grows s t -> grows s1 t1 -> grows (restore s s1) (restore t t1).
Proof. intros A B. grows_by A B. Qed.
Lemma grows_with_place s t n : grows s t -> grows (with_place s n) (with_place t n).
Proof. intros A. grows_by1 A. Qed.
Lemma grows_back s t s1 t1 : grows s t -> grows s1 t1 -> grows (back s s1) (back t t1).
Proof. intros A B. grows_by A B. Qed.
Lemma grows_viewed s t v : grows s t -> grows (viewed s v) (viewed t v).
Proof. intros A. grows_by1 A. Qed.
Lemma grows_opened s t q a : grows s t -> grows (opened q a s) (opened q a t).
Proof. intros A. grows_by1 A. Qed.
Lemma grows_closed s t s1 t1 : grows s t -> grows s1 t1 -> grows (closed s s1) (closed t t1).
Proof. intros A B. grows_by A B. Qed.
Lemma grows_framed s t : grows s t -> grows (framed s) (framed t).
Proof. intros A. grows_by1 A. Qed.
Lemma grows_rejoined s t s1 t1 : grows s t -> grows s1 t1 -> grows (rejoined s s1) (rejoined t t1).
Proof. intros A B. grows_by A B. Qed.
Lemma grows_rescope s t c : grows s t -> grows (rescope s c) (rescope t c).
Proof. intros A. grows_by1 A. Qed.
Lemma grows_keep s t c : grows s t -> grows (keep s c) (keep t c).
Proof. intros A. grows_by1 A. Qed.
Lemma grows_readied s t c : grows s t -> grows (readied s c) (readied t c).
Proof. intros A. grows_by1 A. Qed.

Lemma grows_tell s t f v : grows s t -> owned f ->
  match tell_fact improve s f v, tell_fact improve t f v with
  | Some s1, Some t1 => grows s1 t1 | None, None => True | _, _ => False end.
Proof.
  intros A O. pose proof A as A'. open_grows A. assert (E : find (facts s) f = find (facts t) f) by (apply Gx; left; auto).
  unfold tell_fact. rewrite <- E.
  destruct (find (facts s) f) as [w|] eqn:Fs;
    [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|];
  first [ exact A' | exact I
        | apply mk_grows; simpl; auto;
          [ intros g x0; destruct (Nat.eqb g f); auto
          | intros g Fg; destruct (Nat.eqb g f); auto
          | intros g Gn; destruct (Nat.eqb g f) eqn:Eg; [apply Nat.eqb_eq in Eg; subst; exfalso; apply (gone_unowned f Gn O) | auto] ] ].
Qed.

Lemma made_inside_alike s t f : grows s t -> made_inside s f = made_inside t f.
Proof. intros A. open_grows A. unfold made_inside, maker. rewrite Go, Gm. auto. Qed.

Lemma grows_told s t f v : grows s t -> owned (fact_code f) ->
  match told improve cells_of s f v, told improve cells_of t f v with
  | Some s1, Some t1 => grows s1 t1 | None, None => True | _, _ => False end.
Proof.
  intros A O. unfold told. rewrite (made_inside_alike s t f A).
  destruct (andb _ _); [apply grows_tell; auto | auto].
Qed.

Lemma grows_enter s t p : grows s t ->
  match enter p s, enter p t with Some s1, Some t1 => grows s1 t1 | None, None => True | _, _ => False end.
Proof.
  intros A. open_grows A. destruct p; simpl.
  - apply mk_grows; simpl; auto; congruence.
  - apply mk_grows; simpl; auto; congruence.
  - rewrite Gs. destruct (nth_error (scope t) level) as [[ty d [k|]]|]; auto.
    apply mk_grows; simpl; auto; congruence.
  - apply mk_grows; simpl; auto; congruence.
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

(* What the design reads of a state to choose, it reads alike in two
   stores related by `grows`. *)
Lemma staged_alike s t : grows s t -> staged declare s = staged declare t.
Proof. intros A. open_grows A. unfold staged. rewrite Go. auto. Qed.

Lemma waits_outside_alike s t : grows s t -> waits_outside s (waiting s) = waits_outside t (waiting t).
Proof.
  intros A. assert (E : forall l, waits_outside s l = waits_outside t l).
  { induction l as [|c l IH]; simpl; auto.
    destruct (on c); [rewrite (made_inside_alike s t _ A) |]; rewrite IH; auto. }
  rewrite E. open_grows A. rewrite Gw. auto.
Qed.

Lemma blocked_alike s t : grows s t -> blocked declare s = blocked declare t.
Proof. intros A. unfold blocked. rewrite (waits_outside_alike s t A). open_grows A. rewrite Gw. auto. Qed.

Lemma settled_alike s t o : grows s t -> settled s o = settled t o.
Proof. intros A. unfold settled, settles. rewrite (waits_outside_alike s t A). auto. Qed.

Lemma still_kept_alike s t c : grows s t -> still_kept s c = still_kept t c.
Proof. intros A. open_grows A. unfold still_kept. rewrite Gw. auto. Qed.

(* ------------------------------------------------ the checks kept *)

Lemma in_remove_one x c l : In x (remove_one c l) -> In x l.
Proof.
  induction l as [|y l IH]; simpl; auto.
  destruct (same_check y c); [intros H; right; auto | intros [H|H]; [left | right]; auto].
Qed.

Lemma woken_in s f c : In c (woken s f) -> In c (waiting s).
Proof. unfold woken. intros H. apply filter_In in H. destruct H; auto. Qed.

Lemma committed_in s s1 c : In c (committed declare s s1) -> In c (waiting s).
Proof. unfold committed. destruct (staged declare s); [intros [] |]. intros H. apply filter_In in H. destruct H; auto. Qed.

Lemma committed_alike s t s1 t1 : kept_fixed s -> grows s t -> grows s1 t1 -> committed declare s s1 = committed declare t t1.
Proof.
  intros K A B. unfold committed. rewrite <- (staged_alike s t A). open_grows A. open_grows' B. rewrite <- Gw.
  destruct (staged declare s); auto.
  apply filter_ext_in. intros c In_c. destruct (on c) as [f|] eqn:Oc; auto.
  destruct (K c In_c) as [_ F]. specialize (F f Oc). rewrite (Gx f F), (Hx f F). auto.
Qed.

Lemma kept_same s s' : waiting s' = waiting s -> kept_fixed s -> kept_fixed s'.
Proof. intros e K c H. rewrite e in H. auto. Qed.

Lemma keep_kept s c : kept_fixed s -> fit c -> kept_fixed (keep s c).
Proof. intros K F x [e|H]; [subst; auto | auto]. Qed.

Lemma readied_kept s c : kept_fixed s -> fit c -> kept_fixed (readied s c).
Proof.
  intros K F x [e|Hx].
  - subst x. split; [apply F | intros f e; discriminate].
  - apply K. eapply in_remove_one; eauto.
Qed.

Lemma rescope_kept s c : kept_fixed s -> kept_fixed (rescope s c).
Proof. intros K x H. apply K. exact (in_remove_one x c (waiting s) H). Qed.

Lemma framed_kept s : kept_fixed (framed s).
Proof. intros c H. destruct H. Qed.

Lemma reading_stops s q g s1 :
  reading improve final s q = Some (Stops (Waits g), s1) -> reads_fixed (SAsk q) -> fixed g.
Proof.
  destruct q; simpl; try (intros e; inversion e; fail).
  - destruct (find (facts s) (fact_code f)) as [w|]; [destruct (at_least improve (fact_code f) v w)|]; intros e; inversion e; subst; auto.
  - destruct (find (facts s) (fact_code f)) as [w|]; [destruct (final (fact_code f) w)|]; intros e; inversion e; subst; auto.
Qed.

Lemma reading_waiting s q o s1 : reading improve final s q = Some (o, s1) -> waiting s1 = waiting s.
Proof. destruct q; simpl; intros e; try discriminate; inversion e; subst; auto. Qed.

(* Where the design stops on a kept check, the fact is one a kept check
   waits on. *)
Definition waits_fixed (l : list pending) := forall c, In c l -> forall g, on c = Some g -> fixed g.

Lemma kept_waits s : kept_fixed s -> waits_fixed (waiting s).
Proof. intros K c H. apply (K c H). Qed.

Lemma kept_inside_fixed st q o l f : waits_fixed l -> kept_inside st q o l = Some f -> fixed f.
Proof.
  induction l as [|c l IH]; simpl; [discriminate |]. intros K.
  assert (K' : waits_fixed l) by (intros x H; apply K; right; auto).
  destruct (on c) as [g|] eqn:Oc; [destruct (andb _ _)|]; intros e; auto.
  inversion e; subst. apply (K c (or_introl eq_refl)). auto.
Qed.

Lemma waits_outside_fixed s l f : waits_fixed l -> waits_outside s l = Some f -> fixed f.
Proof.
  induction l as [|c l IH]; simpl; [discriminate |]. intros K.
  assert (K' : waits_fixed l) by (intros x H; apply K; right; auto).
  destruct (on c) as [g|] eqn:Oc; [destruct (made_inside s (fact_of_code g))|]; intros e; auto.
  inversion e; subst. apply (K c (or_introl eq_refl)). auto.
Qed.

Lemma first_wait_fixed l f : waits_fixed l -> first_wait l = Some f -> fixed f.
Proof.
  induction l as [|c l IH]; simpl; [discriminate |]. intros K.
  assert (K' : waits_fixed l) by (intros x H; apply K; right; auto).
  destruct (on c) as [g|] eqn:Oc; intros e; auto.
  inversion e; subst. apply (K c (or_introl eq_refl)). auto.
Qed.

Lemma blocked_fixed s f : kept_fixed s -> blocked declare s = Some f -> fixed f.
Proof.
  intros K. unfold blocked. destruct (waits_outside s (waiting s)) eqn:W.
  - intros e. inversion e; subst. eapply waits_outside_fixed; [apply kept_waits; exact K | exact W].
  - destruct (next_item declare (waiting s)); [discriminate |]. apply first_wait_fixed. apply kept_waits. exact K.
Qed.

Lemma next_item_in l c : next_item declare l = Some c -> In c l.
Proof.
  revert c. induction l as [|x l IH]; simpl; [discriminate |]. intros c.
  destruct (on x); destruct (next_item declare l) as [c'|] eqn:N; intros e; try discriminate.
  - inversion e; subst. right. auto.
  - destruct (Design.before declare c' x); inversion e; subst; [right | left]; auto.
  - inversion e; subst. left. auto.
Qed.

Lemma settled_fixed s o : kept_fixed s -> stops_fixed o -> stops_fixed (settled s o).
Proof.
  intros K F g. unfold settled, settles.
  assert (Wf : forall f, waits_outside s (waiting s) = Some f -> fixed f)
    by (intros f W; exact (waits_outside_fixed s _ f (kept_waits s K) W)).
  destruct o as [[v|d]|[f| |a b p]]; try apply F;
    destruct (waits_outside s (waiting s)) eqn:W; try apply F; intros e; inversion e; subst; auto.
Qed.

Lemma settled_absent s o : stays_absent (settled s o) -> stays_absent o.
Proof.
  intros Sa g e. subst o. apply Sa. reflexivity.
Qed.

(* -------------------------------------------------- the simulation *)

Scheme run_loc := Induction for Design.run Sort Prop
  with tried_loc := Induction for Design.tried Sort Prop
  with labels_loc := Induction for Design.labels Sort Prop
  with asked_loc := Induction for Design.asked Sort Prop
  with rounds_loc := Induction for Design.rounds Sort Prop
  with checked_loc := Induction for Design.checked Sort Prop
  with wake_loc := Induction for Design.wake Sort Prop.
Combined Scheme design_loc from run_loc, tried_loc, labels_loc, asked_loc, rounds_loc, checked_loc, wake_loc.

Definition sim_run s p o s1 := kept_fixed s -> only reads_any p ->
  kept_fixed s1 /\ (only reads_fixed p -> stops_fixed o) /\
  (forall t, grows s t -> stays_absent o -> exists t1, run t p o t1 /\ grows s1 t1).
Definition sim_tried s p o s1 := kept_fixed s -> only reads_any p ->
  kept_fixed s1 /\ (only reads_fixed p -> stops_fixed o) /\
  (forall t, grows s t -> stays_absent o -> exists t1, tried t p o t1 /\ grows s1 t1).
Definition sim_labels s o s1 := kept_fixed s ->
  kept_fixed s1 /\ stops_fixed o /\ (forall t, grows s t -> exists t1, labels t o t1 /\ grows s1 t1).
Definition sim_asked s q o s1 := kept_fixed s -> reads_any (SAsk q) ->
  kept_fixed s1 /\ (reads_fixed (SAsk q) -> stops_fixed o) /\
  (forall t, grows s t -> stays_absent o -> exists t1, asked t q o t1 /\ grows s1 t1).
Definition sim_rounds s q a o s1 := kept_fixed s -> reach q ->
  kept_fixed s1 /\ (local q -> stops_fixed o) /\
  (forall t, grows s t -> stays_absent o -> exists t1, rounds t q a o t1 /\ grows s1 t1).
Definition sim_checked s q us a o s1 := kept_fixed s -> local q ->
  kept_fixed s1 /\ stops_fixed o /\ (forall t, grows s t -> exists t1, checked t q us a o t1 /\ grows s1 t1).
Definition sim_wake s cs o s1 := kept_fixed s -> (forall c, In c cs -> fit c) ->
  kept_fixed s1 /\ stops_fixed o /\ (forall t, grows s t -> exists t1, wake t cs o t1 /\ grows s1 t1).

Ltac no_wait := intros ? ?; discriminate.

Theorem locality_all :
  (forall s p o s1, run s p o s1 -> sim_run s p o s1) /\
  (forall s p o s1, tried s p o s1 -> sim_tried s p o s1) /\
  (forall s o s1, labels s o s1 -> sim_labels s o s1) /\
  (forall s q o s1, asked s q o s1 -> sim_asked s q o s1) /\
  (forall s q a o s1, rounds s q a o s1 -> sim_rounds s q a o s1) /\
  (forall s q us a o s1, checked s q us a o s1 -> sim_checked s q us a o s1) /\
  (forall s cs o s1, wake s cs o s1 -> sim_wake s cs o s1).
Proof.
  pose proof (undo_tried improve final cells_of rule declare) as Ut.
  pose proof (undo_closed_rounds improve final cells_of rule declare) as Uc.
  apply (design_loc improve final cells_of rule declare
    (fun s p o s1 _ => sim_run s p o s1) (fun s p o s1 _ => sim_tried s p o s1)
    (fun s o s1 _ => sim_labels s o s1) (fun s q o s1 _ => sim_asked s q o s1)
    (fun s q a o s1 _ => sim_rounds s q a o s1) (fun s q us a o s1 _ => sim_checked s q us a o s1)
    (fun s cs o s1 _ => sim_wake s cs o s1));
    unfold sim_run, sim_tried, sim_labels, sim_asked, sim_rounds, sim_checked, sim_wake.
  (* run: Ret *)
  - intros s r K O. split; [auto | split; [no_wait |]].
    intros t A _. exists t. split; [constructor | auto].
  (* Ask *)
  - intros s q k r s1 o s2 Hn Ha IHa Hr IHr K O. destruct (only_ask_inv _ _ _ O) as [P Ok].
    destruct (IHa K P) as [K1 [F1 S1]]. destruct (IHr K1 (Ok r)) as [K2 [F2 S2]].
    split; [auto | split].
    + intros Of. apply F2. apply (only_ask_inv _ _ _ Of).
    + intros t A Sa. destruct (S1 t A) as [t1 [R1 G1]]; [no_wait |].
      destruct (S2 t1 G1 Sa) as [t2 [R2 G2]]. exists t2. split; [eapply run_ask; eauto | auto].
  (* Ask, stops *)
  - intros s q k t0 s1 Hn Ha IHa K O. destruct (only_ask_inv _ _ _ O) as [P _].
    destruct (IHa K P) as [K1 [F1 S1]]. split; [auto | split].
    + intros Of. apply F1. apply (only_ask_inv _ _ _ Of).
    + intros t A Sa. destruct (S1 t A Sa) as [t1 [R1 G1]]. exists t1. split; [apply run_ask_stops; auto | auto].
  (* Ask, not yet *)
  - intros s q k o s1 Hn Hr IHr K O. destruct (only_ask_inv _ _ _ O) as [_ Ok].
    destruct (IHr (kept_same s _ eq_refl K) (Ok _)) as [K1 [F1 S1]]. split; [auto | split].
    + intros Of. apply F1. apply (only_ask_inv _ _ _ Of).
    + intros t A Sa. open_grows A. destruct (S1 _ (grows_with_place s t (advance (place s)) A) Sa) as [t1 [R1 G1]].
      exists t1. split; [apply run_ask_not_yet; [auto | rewrite <- Gc; auto] | auto].
  (* Tell *)
  - intros s f v k s1 s2 o s3 e Hw IHw Hr IHr K O. destruct (only_tell_inv _ _ _ _ O) as [P Ok]. simpl in P.
    destruct (tell_frame improve s _ v s1 (told_tell improve cells_of _ _ _ _ e)) as [_ [W1 _]].
    assert (K1 : kept_fixed s1) by (apply (kept_same s); auto).
    destruct (IHw K1 (fun c Hc => K1 c (woken_in _ _ _ Hc))) as [K2 [F2 S2]].
    destruct (IHr K2 Ok) as [K3 [F3 S3]]. split; [auto | split].
    + intros Of. apply F3. apply (only_tell_inv _ _ _ _ Of).
    + intros t A Sa. pose proof (grows_told s t f v A P) as T. rewrite e in T.
      destruct (told improve cells_of t f v) as [t1|] eqn:et; [| contradiction].
      destruct (S2 t1 T) as [t2 [R2 G2]].
      assert (Wk : woken t1 (fact_code f) = woken s1 (fact_code f)) by (unfold woken; open_grows T; rewrite Gw; auto).
      destruct (S3 t2 G2 Sa) as [t3 [R3 G3]].
      exists t3. split; [eapply run_tell; [exact et | rewrite Wk; exact R2 | exact R3] | auto].
  (* Tell, woken checks stop *)
  - intros s f v k s1 t0 s2 e Hw IHw K O. destruct (only_tell_inv _ _ _ _ O) as [P _]. simpl in P.
    destruct (tell_frame improve s _ v s1 (told_tell improve cells_of _ _ _ _ e)) as [_ [W1 _]].
    assert (K1 : kept_fixed s1) by (apply (kept_same s); auto).
    destruct (IHw K1 (fun c Hc => K1 c (woken_in _ _ _ Hc))) as [K2 [F2 S2]].
    split; [auto | split; [intros _; exact F2 |]].
    intros t A Sa. pose proof (grows_told s t f v A P) as T. rewrite e in T.
    destruct (told improve cells_of t f v) as [t1|] eqn:et; [| contradiction].
    destruct (S2 t1 T) as [t2 [R2 G2]].
    assert (Wk : woken t1 (fact_code f) = woken s1 (fact_code f)) by (unfold woken; open_grows T; rewrite Gw; auto).
    exists t2. split; [eapply run_tell_wake_stops; [exact et | rewrite Wk; exact R2] | auto].
  (* Tell, refused *)
  - intros s f v k e K O. destruct (only_tell_inv _ _ _ _ O) as [P _]. simpl in P.
    split; [auto | split; [no_wait |]].
    intros t A Sa. pose proof (grows_told s t f v A P) as T. rewrite e in T.
    destruct (told improve cells_of t f v) as [t1|] eqn:et; [contradiction |].
    open_grows A. exists t. split; [rewrite Gc; apply run_tell_refused; auto | auto].
  (* Check *)
  - intros s q us a k s1 o s2 Hst Hc IHc Hr IHr K O. destruct (only_check_inv _ _ _ _ _ O) as [P Ok]. simpl in P.
    destruct (IHc K P) as [K1 [F1 S1]]. destruct (IHr K1 Ok) as [K2 [F2 S2]]. split; [auto | split].
    + intros Of. apply F2. apply (only_check_inv _ _ _ _ _ Of).
    + intros t A Sa. destruct (S1 t A) as [t1 [R1 G1]]. destruct (S2 t1 G1 Sa) as [t2 [R2 G2]].
      exists t2. split; [eapply run_check; eauto | auto].
  (* Check, stops *)
  - intros s q us a k t0 s1 Hst Hc IHc K O. destruct (only_check_inv _ _ _ _ _ O) as [P _]. simpl in P.
    destruct (IHc K P) as [K1 [F1 S1]]. split; [auto | split; [intros _; exact F1 |]].
    intros t A Sa. destruct (S1 t A) as [t1 [R1 G1]]. exists t1. split; [apply run_check_stops; auto | auto].
  (* Check, of a later stage *)
  - intros s q us a k o s1 Hst Hr IHr K O. destruct (only_check_inv _ _ _ _ _ O) as [P Ok]. simpl in P.
    assert (Kk : kept_fixed (keep (with_place s (advance (place s))) (Pending q a None (scope s) (forces s) (open s) us (place s)))).
    { apply keep_kept; [apply (kept_same s); auto | split; [exact P | intros f e; discriminate]]. }
    destruct (IHr Kk Ok) as [K1 [F1 S1]]. split; [auto | split].
    + intros Of. apply F1. apply (only_check_inv _ _ _ _ _ Of).
    + intros t A Sa. pose proof A as A'. open_grows A.
      destruct (S1 (keep (with_place t (advance (place t))) (Pending q a None (scope t) (forces t) (open t) us (place t))))
        as [t1 [R1 G1]]; [rewrite <- Gc, <- Gs, <- Gfo, <- Go; apply grows_keep, grows_with_place; auto | auto |].
      exists t1. split; [apply run_check_later; auto | auto].
  (* Put *)
  - intros s p body k s0 r s1 o s2 e Hb IHb Hr IHr K O. destruct (only_put_inv _ _ _ _ O) as [P [Ob Ok]].
    destruct (enter_open p s s0 e) as [_ [_ [_ [W0 _]]]].
    destruct (IHb (kept_same s s0 W0 K) Ob) as [K1 [F1 S1]].
    destruct (IHr (kept_same s1 _ eq_refl K1) (Ok _)) as [K2 [F2 S2]]. split; [auto | split].
    + intros Of. apply F2. apply (only_put_inv _ _ _ _ Of).
    + intros t A Sa. pose proof (grows_enter s t p A) as T. rewrite e in T.
      destruct (enter p t) as [t0|] eqn:et; [| contradiction].
      destruct (S1 t0 T) as [t1 [R1 G1]]; [no_wait |].
      destruct (S2 _ (grows_restore _ _ _ _ A G1) Sa) as [t2 [R2 G2]].
      exists t2. split; [eapply run_put; eauto | auto].
  (* Put, stops *)
  - intros s p body k s0 t0 s1 e Hb IHb K O. destruct (only_put_inv _ _ _ _ O) as [P [Ob Ok]].
    destruct (enter_open p s s0 e) as [_ [_ [_ [W0 _]]]].
    destruct (IHb (kept_same s s0 W0 K) Ob) as [K1 [F1 S1]].
    split; [apply (kept_same s1); auto | split].
    + intros Of. apply F1. apply (only_put_inv _ _ _ _ Of).
    + intros t A Sa. pose proof (grows_enter s t p A) as T. rewrite e in T.
      destruct (enter p t) as [t2|] eqn:et; [| contradiction].
      destruct (S1 t2 T Sa) as [t1 [R1 G1]].
      exists (restore t t1). split; [eapply run_put_stops; eauto | apply grows_restore; auto].
  (* Put, refused *)
  - intros s p body k o s2 e Hr IHr K O. destruct (only_put_inv _ _ _ _ O) as [P [Ob Ok]].
    destruct (IHr K (Ok _)) as [K2 [F2 S2]]. split; [auto | split].
    + intros Of. apply F2. apply (only_put_inv _ _ _ _ Of).
    + intros t A Sa. pose proof (grows_enter s t p A) as T. rewrite e in T.
      destruct (enter p t) as [t0|] eqn:et; [contradiction |].
      destruct (S2 t A Sa) as [t2 [R2 G2]]. exists t2. split; [apply run_put_refused; auto | auto].
  (* Attempt, ok *)
  - intros s body k v s1 s2 o s3 Ht IHt Hw IHw Hr IHr K O. destruct (only_attempt_inv _ _ _ O) as [Ob Ok].
    destruct (IHt K Ob) as [K1 [F1 S1]].
    destruct (IHw K1 (fun c H => K c (committed_in _ _ _ H))) as [K2 [F2 S2]].
    destruct (IHr K2 (Ok _)) as [K3 [F3 S3]]. split; [auto | split].
    + intros Of. apply F3. apply (only_attempt_inv _ _ _ Of).
    + intros t A Sa. destruct (S1 t A) as [t1 [R1 G1]]; [no_wait |].
      destruct (S2 t1 G1) as [t2 [R2 G2]]. rewrite (committed_alike s t s1 t1 K A G1) in R2.
      destruct (S3 t2 G2 Sa) as [t3 [R3 G3]].
      exists t3. split; [eapply run_attempt_ok; eauto | auto].
  (* Attempt, what it wakes stops *)
  - intros s body k v s1 t0 s2 Ht IHt Hw IHw K O. destruct (only_attempt_inv _ _ _ O) as [Ob _].
    destruct (IHt K Ob) as [K1 [F1 S1]].
    destruct (IHw K1 (fun c H => K c (committed_in _ _ _ H))) as [K2 [F2 S2]].
    split; [auto | split; [intros _; exact F2 |]].
    intros t A Sa. destruct (S1 t A) as [t1 [R1 G1]]; [no_wait |].
    destruct (S2 t1 G1) as [t2 [R2 G2]]. rewrite (committed_alike s t s1 t1 K A G1) in R2.
    exists t2. split; [eapply run_attempt_wake_stops; eauto | auto].
  (* Attempt, refused *)
  - intros s body k d s1 o s2 Ht IHt Hr IHr K O. destruct (only_attempt_inv _ _ _ O) as [Ob Ok].
    destruct (IHt K Ob) as [K1 [F1 S1]].
    destruct (IHr (kept_same s _ eq_refl K) (Ok _)) as [K2 [F2 S2]]. split; [auto | split].
    + intros Of. apply F2. apply (only_attempt_inv _ _ _ Of).
    + intros t A Sa. destruct (S1 t A) as [t1 [R1 G1]]; [no_wait |].
      assert (U : grows (undo s s1) (undo t t1)).
      { rewrite (Ut _ _ _ _ Ht), (Ut _ _ _ _ R1). open_grows G1. rewrite Gc. apply grows_with_place. auto. }
      destruct (S2 _ U Sa) as [t2 [R2 G2]].
      exists t2. split; [eapply run_attempt_refused; eauto | auto].
  (* Attempt, a conflict taken back *)
  - intros s body k a b p s1 o s2 Ht IHt Hr IHr K O. destruct (only_attempt_inv _ _ _ O) as [Ob Ok].
    destruct (IHt K Ob) as [K1 [F1 S1]].
    destruct (IHr (kept_same s _ eq_refl K) (Ok _)) as [K2 [F2 S2]]. split; [auto | split].
    + intros Of. apply F2. apply (only_attempt_inv _ _ _ Of).
    + intros t A Sa. destruct (S1 t A) as [t1 [R1 G1]]; [no_wait |].
      assert (U : grows (undo s s1) (undo t t1)).
      { rewrite (Ut _ _ _ _ Ht), (Ut _ _ _ _ R1). open_grows G1. rewrite Gc. apply grows_with_place. auto. }
      destruct (S2 _ U Sa) as [t2 [R2 G2]].
      exists t2. split; [eapply run_attempt_conflict; eauto | auto].
  (* Attempt, stops *)
  - intros s body k t0 s1 Ht IHt Nc K O. destruct (only_attempt_inv _ _ _ O) as [Ob _].
    destruct (IHt K Ob) as [K1 [F1 S1]].
    split; [apply (kept_same s); auto | split].
    + intros Of. apply F1. apply (only_attempt_inv _ _ _ Of).
    + intros t A Sa. destruct (S1 t A Sa) as [t1 [R1 G1]].
      exists (undo t t1). split; [apply run_attempt_stops; auto |].
      rewrite (Ut _ _ _ _ Ht), (Ut _ _ _ _ R1). open_grows G1. rewrite Gc. apply grows_with_place. auto.
  (* tried: a trial *)
  - intros s body o s1 Hs Hr IHr K O. destruct (IHr K O) as [K1 [F1 S1]].
    split; [auto | split; [intros P; apply (settled_fixed s1 o K1 (F1 P)) |]].
    intros t A Sa. destruct (S1 t A (settled_absent s1 o Sa)) as [t1 [R1 G1]].
    exists t1. split; [| auto]. rewrite (settled_alike _ _ o G1).
    apply tried_trial; [rewrite <- (staged_alike s t A); auto | auto].
  (* a frame *)
  - intros s body v s1 o s2 Hs Hr IHr Hl IHl K O. destruct (IHr (framed_kept s) O) as [K1 [F1 S1]].
    destruct (IHl K1) as [K2 [F2 S2]]. split; [apply (kept_same s); auto | split].
    + intros _. apply (settled_fixed s2 _ K2). intros g e. destruct o as [r|t0]; simpl in e; [discriminate | apply (F2 g e)].
    + intros t A _. destruct (S1 (framed t) (grows_framed _ _ A)) as [t1 [R1 G1]]; [no_wait |].
      destruct (S2 t1 G1) as [t2 [R2 G2]]. exists (rejoined t t2). split; [| apply grows_rejoined; auto].
      rewrite (settled_alike _ _ _ G2).
      apply (tried_frame improve final cells_of rule declare t body v t1 o t2); [rewrite <- (staged_alike s t A); auto | exact R1 | exact R2].
  (* a frame's body taken back *)
  - intros s body o s1 Hs Hr IHr No K O. destruct (IHr (framed_kept s) O) as [K1 [F1 S1]].
    split; [apply (kept_same s); auto | split; [intros P; apply (settled_fixed s1 o K1 (F1 P)) |]].
    intros t A Sa. destruct (S1 (framed t) (grows_framed _ _ A) (settled_absent s1 o Sa)) as [t1 [R1 G1]].
    exists (rejoined t t1). split; [| apply grows_rejoined; auto].
    rewrite (settled_alike _ _ o G1). apply tried_frame_back; [rewrite <- (staged_alike s t A); auto | exact R1 | exact No].
  (* labels: done *)
  - intros s Hw K. split; [auto | split; [no_wait |]].
    intros t A. exists t. split; [apply labels_done; open_grows A; rewrite <- Gw; auto | auto].
  (* labels: waits *)
  - intros s f Hb K. split; [auto | split; [intros g e; inversion e; subst; eapply blocked_fixed; eauto |]].
    intros t A. exists t. split; [apply labels_waits; rewrite <- (blocked_alike s t A); auto | auto].
  (* labels: the next check *)
  - intros s c s1 o s2 Wo Nx Hc IHc Hl IHl K. pose proof (next_item_in _ _ Nx) as Hin.
    destruct (IHc (rescope_kept s c K) (proj1 (K c Hin))) as [K1 [F1 S1]].
    destruct (IHl (kept_same s1 _ eq_refl K1)) as [K2 [F2 S2]]. split; [auto | split; [auto |]].
    intros t A. destruct (S1 (rescope t c) (grows_rescope _ _ c A)) as [t1 [R1 G1]].
    destruct (S2 (back t t1) (grows_back _ _ _ _ A G1)) as [t2 [R2 G2]].
    exists t2. split; [| auto]. eapply labels_next; [rewrite <- (waits_outside_alike _ _ A); exact Wo | | exact R1 | exact R2].
    open_grows A. rewrite <- Gw. exact Nx.
  (* labels: the next check stops *)
  - intros s c t0 s1 Wo Nx Hc IHc K. pose proof (next_item_in _ _ Nx) as Hin.
    destruct (IHc (rescope_kept s c K) (proj1 (K c Hin))) as [K1 [F1 S1]].
    split; [apply (kept_same s1); auto | split; [exact F1 |]].
    intros t A. destruct (S1 (rescope t c) (grows_rescope _ _ c A)) as [t1 [R1 G1]].
    exists (back t t1). split; [| apply grows_back; auto].
    eapply labels_stops; [rewrite <- (waits_outside_alike _ _ A); exact Wo | | exact R1].
    open_grows A. rewrite <- Gw. exact Nx.
  (* asked: a reading *)
  - intros s q o s1 e K Rq. split; [apply (kept_same s); [apply (reading_waiting _ _ _ _ e) | exact K] | split].
    + intros P g eo. subst. eapply reading_stops; eauto.
    + intros t A Sa. destruct (grows_reading s t q o s1 A Sa e) as [t1 [e1 G1]].
      exists t1. split; [apply asked_here; auto | auto].
  (* asked: a rule's answer *)
  - intros s q us v r s1 Vw n Hr IHr Ki K Rq. simpl in Rq.
    destruct (IHr (kept_same s _ eq_refl K) Rq) as [K1 [F1 S1]].
    split; [destruct (refused r); [apply (kept_same s) | apply (kept_same s1)]; auto | split].
    + intros _ g e. destruct r as [w|]; [destruct (passes (declare q) w)|]; discriminate.
    + intros t A Sa. pose proof A as A'. open_grows A.
      destruct (S1 _ (grows_viewed _ _ v A')) as [t1 [R1 G1]]; [no_wait |].
      exists (if refused r then undo t (closed t t1) else closed t t1). split.
      * apply (asked_ruled improve final cells_of rule declare t q us v r t1); [rewrite <- Gs; auto | rewrite <- Go; auto | exact R1 |].
        intros Rr. open_grows' G1. rewrite <- Go, <- Hw, <- Gc. auto.
      * destruct (refused r); [| apply grows_closed; auto].
        rewrite (Uc _ _ _ _ _ _ Hr), (Uc _ _ _ _ _ _ R1). rewrite <- Gc. apply grows_with_place. auto.
  (* asked: refused with a check kept inside *)
  - intros s q us v d s1 c Vw n Hr IHr Ki K Rq. simpl in Rq.
    destruct (IHr (kept_same s _ eq_refl K) Rq) as [K1 [F1 S1]].
    split; [apply (kept_same s); auto | split].
    + intros _ g e. inversion e; subst. eapply kept_inside_fixed; [apply kept_waits; exact K1 | exact Ki].
    + intros t A Sa. pose proof A as A'. open_grows A.
      destruct (S1 _ (grows_viewed _ _ v A')) as [t1 [R1 G1]]; [no_wait |].
      exists (undo t (closed t t1)). split.
      * eapply asked_ruled_unsettled with (v := v) (s1 := t1); [rewrite <- Gs; auto | rewrite <- Go; auto | exact R1 |].
        open_grows' G1. rewrite <- Go, <- Hw, <- Gc. exact Ki.
      * rewrite (Uc _ _ _ _ _ _ Hr), (Uc _ _ _ _ _ _ R1). rewrite <- Gc. apply grows_with_place. auto.
  (* asked: the rule stops *)
  - intros s q us v t0 s1 Vw n Hr IHr K Rq. simpl in Rq.
    destruct (IHr (kept_same s _ eq_refl K) Rq) as [K1 [F1 S1]].
    split; [apply (kept_same s); auto | split].
    + intros P. apply F1. exact P.
    + intros t A Sa. pose proof A as A'. open_grows A.
      destruct (S1 _ (grows_viewed _ _ v A') Sa) as [t1 [R1 G1]].
      exists (undo t (closed t t1)).
      split; [eapply asked_ruled_stops with (v := v); [rewrite <- Gs; auto | rewrite <- Go; auto | exact R1] |].
      rewrite (Uc _ _ _ _ _ _ Hr), (Uc _ _ _ _ _ _ R1). rewrite <- Gc. apply grows_with_place. auto.
  (* asked: a cycle *)
  - intros s q us v a Vw e K Rq. split; [apply (kept_same s); auto | split; [intros _; no_wait |]].
    intros t A _. pose proof A as A'. open_grows A. exists (with_place t (advance (place t))).
    split; [eapply asked_cycle; [rewrite <- Gs; eauto | rewrite <- Go; eauto] | rewrite <- Gc; apply grows_with_place; auto].
  - intros s q us v Vw e K Rq. split; [apply (kept_same s); auto | split; [intros _; no_wait |]].
    intros t A _. pose proof A as A'. open_grows A. exists (with_place t (advance (place t))).
    split; [eapply asked_cycle_refused; [rewrite <- Gs; eauto | rewrite <- Go; eauto] | rewrite <- Gc; apply grows_with_place; auto].
  (* asked: no view *)
  - intros s q us Vw K Rq. split; [apply (kept_same s); auto | split; [intros _; no_wait |]].
    intros t A _. pose proof A as A'. open_grows A. exists (with_place t (advance (place t))).
    split; [apply asked_no_view; rewrite <- Gs; auto | rewrite <- Gc; apply grows_with_place; auto].
  (* rounds: found *)
  - intros s q a r s1 Hr IHr M K Rq.
    destruct (IHr (kept_same s _ eq_refl K) (rules_read_any _ Rq)) as [K1 [F1 S1]].
    split; [auto | split; [intros _; no_wait |]].
    intros t A _. assert (Ke : key_of q (scope s) = key_of q (scope t)) by (open_grows A; rewrite Gs; auto).
    rewrite Ke in S1. destruct (S1 _ (grows_opened _ _ _ a A)) as [t1 [R1 G1]]; [no_wait |].
    exists t1. split; [apply rounds_found; auto | auto].
  (* rounds: again *)
  - intros s q x v s1 y o s2 Hr IHr J N Ki Hr2 IHr2 K Rq.
    destruct (IHr (kept_same s _ eq_refl K) (rules_read_any _ Rq)) as [K1 [F1 S1]].
    destruct (IHr2 K Rq) as [K2 [F2 S2]]. split; [auto | split; [auto |]].
    intros t A Sa. assert (Ke : key_of q (scope s) = key_of q (scope t)) by (open_grows A; rewrite Gs; auto).
    rewrite Ke in S1, Ki.
    destruct (S1 _ (grows_opened _ _ _ (Some x) A)) as [t1 [R1 G1]]; [no_wait |].
    destruct (S2 t A Sa) as [t2 [R2 G2]].
    exists t2. split; [| auto]. eapply rounds_again; [exact R1 | exact J | exact N | | exact R2].
    open_grows A. open_grows' G1. rewrite <- Gc, <- Go, <- Hw. exact Ki.
  (* rounds: unsettled *)
  - intros s q x v s1 y c Hr IHr J N Ki K Rq.
    destruct (IHr (kept_same s _ eq_refl K) (rules_read_any _ Rq)) as [K1 [F1 S1]].
    split; [auto | split].
    + intros _ g e. inversion e; subst. eapply kept_inside_fixed; [apply kept_waits; exact K1 | exact Ki].
    + intros t A Sa. assert (Ke : key_of q (scope s) = key_of q (scope t)) by (open_grows A; rewrite Gs; auto).
      rewrite Ke in S1, Ki.
      destruct (S1 _ (grows_opened _ _ _ (Some x) A)) as [t1 [R1 G1]]; [no_wait |].
      exists t1. split; [| auto]. eapply rounds_unsettled; [exact R1 | exact J | exact N |].
      open_grows A. open_grows' G1. rewrite <- Gc, <- Go, <- Hw. exact Ki.
  (* rounds: stops *)
  - intros s q a t0 s1 Hr IHr K Rq.
    destruct (IHr (kept_same s _ eq_refl K) (rules_read_any _ Rq)) as [K1 [F1 S1]].
    split; [auto | split].
    + intros L. apply F1. apply local_rules_read_fixed. auto.
    + intros t A Sa. assert (Ke : key_of q (scope s) = key_of q (scope t)) by (open_grows A; rewrite Gs; auto).
      rewrite Ke in S1. destruct (S1 _ (grows_opened _ _ _ a A) Sa) as [t1 [R1 G1]].
      exists t1. split; [apply rounds_stops; auto | auto].
  (* checked: now *)
  - intros s q us a r s1 Ha IHa Ag K L. destruct (IHa K (local_reached _ L)) as [K1 [F1 S1]].
    split; [auto | split; [no_wait |]].
    intros t A. destruct (S1 t A) as [t1 [R1 G1]]; [no_wait |].
    exists t1. split; [eapply checked_now; eauto | auto].
  (* checked: fails *)
  - intros s q us a r s1 Ha IHa Ag K L. destruct (IHa K (local_reached _ L)) as [K1 [F1 S1]].
    split; [auto | split; [no_wait |]].
    intros t A. pose proof A as A'. open_grows A. destruct (S1 t A') as [t1 [R1 G1]]; [no_wait |].
    exists t1. split; [rewrite Gc; eapply checked_fails; eauto | auto].
  (* checked: kept *)
  - intros s q us a f s1 Ha IHa K L. destruct (IHa K (local_reached _ L)) as [K1 [F1 S1]].
    assert (Ff : fixed f) by (apply (F1 L f eq_refl)).
    split; [apply keep_kept; [apply (kept_same s); auto | split; [exact L | intros g e; inversion e; subst; exact Ff]] | split; [no_wait |]].
    intros t A. pose proof A as A'. open_grows A.
    destruct (S1 t A') as [t1 [R1 G1]]; [intros g e; inversion e; subst; left; exact Ff |].
    exists (keep (with_place t (advance (place t))) (Pending q a (Some f) (scope t) (forces t) (open t) us (place t))).
    split; [eapply checked_kept; eauto |].
    rewrite <- Gc, <- Gs, <- Gfo, <- Go. apply grows_keep, grows_with_place. auto.
  (* checked: stops *)
  - intros s q us a t0 s1 Ha IHa Nw K L. destruct (IHa K (local_reached _ L)) as [K1 [F1 S1]].
    assert (Sa : stays_absent (Stops t0)) by (intros g e; injection e as e; exfalso; exact (Nw g e)).
    split; [auto | split; [intros g e; injection e as e; exfalso; exact (Nw g e) |]].
    intros t A. destruct (S1 t A Sa) as [t1 [R1 G1]]. exists t1. split; [apply checked_stops; auto | auto].
  (* wake: none *)
  - intros s K _. split; [auto | split; [no_wait |]]. intros t A. exists t. split; [constructor | auto].
  (* wake: gone *)
  - intros s c cs o s1 Hk Hw IHw K Fc. destruct (IHw K (fun x H => Fc x (or_intror H))) as [K1 [F1 S1]].
    split; [auto | split; [auto |]]. intros t A. destruct (S1 t A) as [t1 [R1 G1]].
    exists t1. split; [apply wake_gone; [rewrite <- (still_kept_alike s t c A); auto | auto] | auto].
  (* wake: ready *)
  - intros s c cs o s1 Hk Hs Hw IHw K Fc.
    destruct (IHw (readied_kept s c K (Fc c (or_introl eq_refl))) (fun x H => Fc x (or_intror H))) as [K1 [F1 S1]].
    split; [auto | split; [auto |]]. intros t A. destruct (S1 _ (grows_readied _ _ c A)) as [t1 [R1 G1]].
    exists t1. split; [apply wake_ready; [rewrite <- (still_kept_alike s t c A); auto | auto | auto] | auto].
  (* wake: runs *)
  - intros s c cs s1 o s2 Hk Hs Hc IHc Hw IHw K Fc.
    destruct (IHc (rescope_kept s c K) (proj1 (Fc c (or_introl eq_refl)))) as [K1 [F1 S1]].
    destruct (IHw (kept_same s1 _ eq_refl K1) (fun x H => Fc x (or_intror H))) as [K2 [F2 S2]].
    split; [auto | split; [auto |]]. intros t A.
    destruct (S1 (rescope t c) (grows_rescope _ _ c A)) as [t1 [R1 G1]].
    destruct (S2 (back t t1) (grows_back _ _ _ _ A G1)) as [t2 [R2 G2]].
    exists t2. split; [eapply wake_some; [rewrite <- (still_kept_alike s t c A); auto | auto | exact R1 | exact R2] | auto].
  (* wake: stops *)
  - intros s c cs t0 s1 Hk Hs Hc IHc K Fc.
    destruct (IHc (rescope_kept s c K) (proj1 (Fc c (or_introl eq_refl)))) as [K1 [F1 S1]].
    split; [apply (kept_same s1); auto | split; [exact F1 |]]. intros t A.
    destruct (S1 (rescope t c) (grows_rescope _ _ c A)) as [t1 [R1 G1]].
    exists (back t t1). split; [eapply wake_stops; [rewrite <- (still_kept_alike s t c A); auto | auto | exact R1] | apply grows_back; auto].
Qed.

Corollary more_facts_same_run s p o s1 t :
  run s p o s1 -> kept_fixed s -> only reads_any p -> grows s t -> stays_absent o ->
  exists t1, run t p o t1 /\ grows s1 t1.
Proof. intros R K O A Sa. destruct (proj1 locality_all s p o s1 R K O) as [_ [_ S]]. apply S; auto. Qed.

End Locality.

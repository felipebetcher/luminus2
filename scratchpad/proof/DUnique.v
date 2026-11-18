(* No two checks kept at once share a place.

   A place is the steps of the rule being run, innermost first. Two
   relations order places. `suffix a b`: `b` is `a`, or a place reached
   inside the step `a`. `lies_left a b`: `a` and `b` share their outer
   steps up to one where `a` took the smaller step, so `a` was passed
   before `b` was reached. A run only goes `forward`: deeper, or on to a
   later step.

   The invariant over a state, for a bound `B` (the place a check run
   again stands at; [] for a whole run), is `kept_behind B s`:
   - the places of the kept checks are pairwise apart: none is a suffix of
     another, so none is equal to another;
   - each kept place lies left of the current place where it is inside
     `B`, and is no step that holds `B`.
   A fresh check is kept at the current place, which then advances. A
   check run again (`rescope`) runs with its own place as the bound: the
   checks kept beside it are apart from it, so none lies inside it. What
   a relation keeps lies inside a place kept before it or inside the part
   of `B` the run had still to reach (`covered`); for a check run again
   that is inside its own place, which was behind its waker.

   `kept_apart`: a run from a state where `kept_behind [] s` holds and
   the place is not empty ends with kept checks at pairwise distinct
   places. `start_apart` gives it from no check kept, and `settled_apart`
   for every settled verdict. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore.
Import ListNotations.

(* ---------------------------------------------------------- places *)

Definition suffix (a b : list nat) := exists x, b = x ++ a.
Definition lies_left (a b : list nat) := exists x y i j t, a = x ++ i :: t /\ b = y ++ j :: t /\ i < j.
Definition forward (p p1 : list nat) := suffix p p1 \/ lies_left p p1.
Definition incomparable (a b : list nat) := ~ suffix a b /\ ~ suffix b a.
(* A kept place `d` is behind the run at `p` bounded by `B`. *)
Definition behind (B p d : list nat) := (suffix B d -> lies_left d p) /\ ~ (suffix d B /\ d <> B).
(* A place on at the same depth: what a run does to its place. *)
Definition step (p p1 : list nat) := exists h h' t, p = h :: t /\ p1 = h' :: t /\ h <= h'.
Definition strictly_inside (B p : list nat) := suffix B p /\ B <> p.

Lemma suffix_refl a : suffix a a.
Proof. exists []. reflexivity. Qed.

Lemma suffix_trans a b c : suffix a b -> suffix b c -> suffix a c.
Proof. intros [x ->] [y ->]. exists (y ++ x). rewrite app_assoc. reflexivity. Qed.

Lemma suffix_nil a : suffix [] a.
Proof. exists a. rewrite app_nil_r. reflexivity. Qed.

Lemma app_eq_cases (x y a b : list nat) : x ++ a = y ++ b -> (exists w, a = w ++ b) \/ (exists w, b = w ++ a).
Proof.
  revert y. induction x as [|h x IH]; intros y E; simpl in E.
  - left. exists y. exact E.
  - destruct y as [|h' y]; simpl in E.
    + right. exists (h :: x). exact (eq_sym E).
    + inversion E. apply (IH y). assumption.
Qed.

Lemma suffix_comparable a b c : suffix a c -> suffix b c -> suffix a b \/ suffix b a.
Proof.
  intros [x Ex] [y Ey]. rewrite Ex in Ey. destruct (app_eq_cases x y a b Ey) as [[w Ew] | [w Ew]].
  - right. exists w. exact Ew.
  - left. exists w. exact Ew.
Qed.

Lemma suffix_antisym a b : suffix a b -> suffix b a -> a = b.
Proof.
  intros [x Ex] [y Ey].
  assert (L1 : length b = length x + length a) by (rewrite Ex, length_app; reflexivity).
  assert (L2 : length a = length y + length b) by (rewrite Ey, length_app; reflexivity).
  destruct x; [simpl in Ex; auto | simpl in L1; lia].
Qed.

Lemma cons_tail_eq (u v t : list nat) i j : u ++ i :: t = v ++ j :: t -> i = j.
Proof.
  intros E. assert (E' : (u ++ [i]) ++ t = (v ++ [j]) ++ t) by (rewrite <- !app_assoc; exact E).
  apply app_inv_tail in E'. apply app_inj_tail in E'. tauto.
Qed.

Lemma app_cons_cases (y y' t t' : list nat) j j' :
  y ++ j :: t = y' ++ j' :: t' ->
  (j = j' /\ t = t') \/ (exists w, t' = w ++ j :: t) \/ (exists w, t = w ++ j' :: t').
Proof.
  intros E. destruct (app_eq_cases _ _ _ _ E) as [[w Ew] | [w Ew]].
  - destruct w as [|h w]; simpl in Ew; injection Ew; intros; subst.
    + left. auto.
    + right. right. exists w. reflexivity.
  - destruct w as [|h w]; simpl in Ew; injection Ew; intros; subst.
    + left. auto.
    + right. left. exists w. reflexivity.
Qed.

Lemma lies_left_inside a b x : lies_left a b -> lies_left (x ++ a) b.
Proof.
  intros (u & v & i & j & t & -> & -> & L). exists (x ++ u), v, i, j, t.
  rewrite <- app_assoc. auto.
Qed.

Lemma lies_left_forward d p p1 : lies_left d p -> forward p p1 -> lies_left d p1.
Proof.
  intros (x & y & i & j & t & -> & -> & L) [[z ->] | (y' & z & j' & k & t' & E & -> & L')].
  - exists x, (z ++ y), i, j, t. rewrite <- app_assoc. auto.
  - destruct (app_cons_cases _ _ _ _ _ _ E) as [[<- <-] | [[w ->] | [w ->]]].
    + exists x, z, i, k, t. repeat split; try reflexivity; lia.
    + exists x, (z ++ k :: w), i, j, t. repeat split; try reflexivity; try lia. rewrite <- app_assoc. reflexivity.
    + exists (x ++ i :: w), z, j', k, t'. repeat split; try reflexivity; try lia. rewrite <- app_assoc. reflexivity.
Qed.

Lemma forward_trans a b c : forward a b -> forward b c -> forward a c.
Proof.
  intros [Sab | Lab] Fbc.
  - destruct Fbc as [Sbc | (x & y & i & j & t & Eb & Ec & L)].
    + left. eapply suffix_trans; eauto.
    + assert (Sit : suffix (i :: t) b) by (exists x; exact Eb).
      destruct (suffix_comparable _ _ _ Sab Sit) as [[w Ew] | [w Ew]].
      * destruct w as [|h w]; simpl in Ew.
        -- right. exists [], y, i, j, t. subst. auto.
        -- left. injection Ew; intros; subst. exists (y ++ j :: w). rewrite <- app_assoc. reflexivity.
      * right. exists w, y, i, j, t. auto.
  - right. eapply lies_left_forward; eauto.
Qed.

Lemma lies_left_apart a b : lies_left a b -> incomparable a b.
Proof.
  intros (x & y & i & j & t & -> & -> & L). split; intros [z E].
  - rewrite app_assoc in E. apply cons_tail_eq in E. lia.
  - rewrite app_assoc in E. apply cons_tail_eq in E. lia.
Qed.

Lemma incomparable_sym a b : incomparable a b -> incomparable b a.
Proof. intros [A C]. split; auto. Qed.

Lemma forward_refl p : forward p p.
Proof. left. apply suffix_refl. Qed.

Lemma forward_deeper p k : forward p (k :: p).
Proof. left. exists [k]. reflexivity. Qed.

Lemma forward_advance p : p <> [] -> forward p (advance p).
Proof.
  destruct p as [|h t]; [contradiction|]. intros _. right.
  exists [], [], h, (S h), t. repeat split; try reflexivity; lia.
Qed.

Lemma forward_closed p k : p <> [] -> forward (k :: p) (advance p).
Proof.
  destruct p as [|h t]; [contradiction|]. intros _. right.
  exists [k], [], h, (S h), t. repeat split; try reflexivity; lia.
Qed.

Lemma step_forward p p1 : step p p1 -> forward p p1.
Proof.
  intros (h & h' & t & -> & -> & L). destruct (Nat.eq_dec h h') as [<- | N].
  - apply forward_refl.
  - right. exists [], [], h, h', t. repeat split; try reflexivity; lia.
Qed.

Lemma step_refl p : p <> [] -> step p p.
Proof. destruct p as [|h t]; [contradiction|]. intros _. exists h, h, t. repeat split; try reflexivity; lia. Qed.

Lemma step_trans p p1 p2 : step p p1 -> step p1 p2 -> step p p2.
Proof.
  intros (h & h' & t & -> & -> & L) (g & g' & t' & E & -> & L'). injection E; intros; subst.
  exists h, g', t'. repeat split; try reflexivity; lia.
Qed.

Lemma step_advance p : p <> [] -> step p (advance p).
Proof. destruct p as [|h t]; [contradiction|]. intros _. exists h, (S h), t. repeat split; try reflexivity; lia. Qed.

Lemma strictly_inside_step B p p1 : strictly_inside B p -> step p p1 -> strictly_inside B p1.
Proof.
  intros [[x Ex] N] (h & h' & t & -> & -> & L).
  destruct x as [|y x]; simpl in Ex; [congruence|]. injection Ex; intros; subst.
  split.
  - exists (h' :: x). reflexivity.
  - intros E. assert (Hl : length (h' :: x ++ B) = length B) by (rewrite <- E; reflexivity).
    simpl in Hl. rewrite length_app in Hl. lia.
Qed.

Lemma strictly_inside_nonempty B p : strictly_inside B p -> p <> [].
Proof.
  intros [[x E] N] ->. apply eq_sym, app_eq_nil in E. destruct E; subst. contradiction.
Qed.

Lemma behind_inside B p d q : behind B p d -> suffix d q -> behind B p q.
Proof.
  intros [L U] Sdq. split.
  - intros SBq. destruct (suffix_comparable _ _ _ SBq Sdq) as [SBd | SdB].
    + destruct Sdq as [x ->]. apply lies_left_inside. auto.
    + destruct (list_eq_dec Nat.eq_dec d B) as [-> | N].
      * destruct Sdq as [x ->]. apply lies_left_inside. apply L. apply suffix_refl.
      * exfalso. apply U. auto.
  - intros [SqB N]. assert (SdB : suffix d B) by (eapply suffix_trans; eauto).
    destruct (list_eq_dec Nat.eq_dec d B) as [-> | N'].
    + apply N. apply suffix_antisym; auto.
    + apply U. auto.
Qed.

Lemma behind_forward B p p1 d : behind B p d -> forward p p1 -> behind B p1 d.
Proof. intros [L U] F. split; auto. intros S. eapply lies_left_forward; eauto. Qed.

Lemma behind_nonempty B p d : behind B p d -> d <> [].
Proof.
  intros [L U] ->. destruct B as [|b B].
  - destruct (L (suffix_refl [])) as (x & y & i & j & t & E & _). destruct x; discriminate.
  - apply U. split; [apply suffix_nil | discriminate].
Qed.

Lemma behind_apart B p e : behind B p e -> suffix B p -> incomparable e p.
Proof.
  intros [L U] SBp.
  assert (K : suffix B e -> incomparable e p) by (intros S; apply lies_left_apart; auto).
  split.
  - intros Sep. destruct (suffix_comparable _ _ _ SBp Sep) as [SBe | SeB].
    + apply (proj1 (K SBe)). exact Sep.
    + destruct (list_eq_dec Nat.eq_dec e B) as [-> | N].
      * apply (proj1 (K (suffix_refl _))). exact Sep.
      * apply U. auto.
  - intros Spe. apply (proj2 (K (suffix_trans _ _ _ SBp Spe))). exact Spe.
Qed.

Lemma behind_fresh B p : suffix B p -> p <> [] -> behind B (advance p) p.
Proof.
  intros SBp N. destruct p as [|h t]; [contradiction|]. split.
  - intros _. exists [], [], h, (S h), t. repeat split; try reflexivity; lia.
  - intros [SpB N']. apply N'. apply suffix_antisym; auto.
Qed.

(* ------------------------------------------------------ kept checks *)

Fixpoint apart (l : list pending) : Prop :=
  match l with
  | [] => True
  | c :: rest => (forall d, In d rest -> incomparable (at_place c) (at_place d)) /\ apart rest
  end.

Lemma same_path_eq a b : same_path a b = true -> a = b.
Proof.
  revert b; induction a as [|x a IH]; intros [|y b] E; simpl in E; try discriminate; auto.
  apply andb_prop in E as [E1 E2]. apply Nat.eqb_eq in E1. subst. f_equal. auto.
Qed.

Lemma same_path_refl a : same_path a a = true.
Proof. induction a; simpl; auto. rewrite Nat.eqb_refl. auto. Qed.

Lemma remove_one_in c l e : In e (remove_one c l) -> In e l.
Proof. induction l as [|x l IH]; simpl; auto. destruct (same_check x c); simpl; intuition. Qed.

Lemma apart_remove c l : apart l -> apart (remove_one c l).
Proof.
  induction l as [|x l IH]; simpl; auto. intros [A R]. destruct (same_check x c); auto.
  simpl. split; auto. intros d D. apply A. eapply remove_one_in; eauto.
Qed.

(* What is left beside a check taken out is apart from its place. *)
Lemma remove_one_apart c x l e : apart l -> In x l -> at_place x = at_place c -> In e (remove_one c l) ->
  incomparable (at_place e) (at_place c).
Proof.
  induction l as [|y l IH]; simpl; [tauto|]. intros [A R] X P.
  destruct (same_check y c) eqn:S.
  - intros E. unfold same_check in S. apply same_path_eq in S. rewrite <- S.
    apply incomparable_sym. apply A. exact E.
  - destruct X as [-> | X].
    + unfold same_check in S. rewrite P, same_path_refl in S. discriminate.
    + simpl. intros [-> | E].
      * rewrite <- P. apply A. exact X.
      * eapply IH; eauto.
Qed.

Lemma apart_nodup l : apart l -> NoDup (map at_place l).
Proof.
  induction l as [|c l IH]; simpl; intros H; [constructor|]. destruct H as [A R]. constructor; auto.
  intros I. apply in_map_iff in I as [d [E D]]. destruct (A d D) as [N _]. apply N. rewrite E. apply suffix_refl.
Qed.

Lemma still_kept_in s c : still_kept s c = true -> exists x, In x (waiting s) /\ at_place x = at_place c.
Proof.
  unfold still_kept. intros E. apply existsb_exists in E as [x [X E]]. apply andb_prop in E as [E _].
  exists x. split; auto. apply same_path_eq. exact E.
Qed.

Definition kept_behind (B : list nat) (s : state) :=
  apart (waiting s) /\ forall d, In d (waiting s) -> behind B (place s) (at_place d).

(* Each check kept in `s1` lies inside a check kept in `s`, or inside
   the part of `B` the run from `s` had still to reach. *)
Definition covered (B : list nat) (s s1 : state) :=
  forall d, In d (waiting s1) -> exists e,
    ((exists x, In x (waiting s) /\ at_place x = e) \/ (suffix B e /\ forward (place s) e)) /\ suffix e (at_place d).

Lemma kept_behind_moved B s s1 : kept_behind B s -> waiting s1 = waiting s -> forward (place s) (place s1) ->
  kept_behind B s1.
Proof. intros [A K] W F. unfold kept_behind. rewrite W. split; auto. intros d D. eapply behind_forward; eauto. Qed.

Lemma covered_kept B s s1 : (forall d, In d (waiting s1) -> In d (waiting s)) -> covered B s s1.
Proof. intros I d D. exists (at_place d). split; [left; exists d; auto | apply suffix_refl]. Qed.

Lemma covered_trans B s s1 s2 : covered B s s1 -> covered B s1 s2 -> forward (place s) (place s1) -> covered B s s2.
Proof.
  intros C1 C2 F d D. destruct (C2 d D) as [e [[[x [X <-]] | [Se Fe]] Sd]].
  - destruct (C1 x X) as [e' [O Se']]. exists e'. split; auto. eapply suffix_trans; eauto.
  - exists e. split; auto. right. split; auto. eapply forward_trans; eauto.
Qed.

Lemma covered_moved B s s' s1 s1' : covered B s s1 -> waiting s' = waiting s -> forward (place s') (place s) ->
  waiting s1' = waiting s1 -> covered B s' s1'.
Proof.
  intros C W F W1 d D. rewrite W1 in D. destruct (C d D) as [e [[[x [X <-]] | [Se Fe]] Sd]].
  - exists (at_place x). split; auto. left. exists x. rewrite W. auto.
  - exists e. split; auto. right. split; auto. eapply forward_trans; eauto.
Qed.

Lemma glue B s s1 s2 : covered B s s1 -> step (place s) (place s1) -> covered B s1 s2 -> step (place s1) (place s2) ->
  covered B s s2 /\ step (place s) (place s2).
Proof.
  intros C1 S1 C2 S2. split; [eapply covered_trans; eauto; apply step_forward; auto | eapply step_trans; eauto].
Qed.

Lemma glue_same B s s1 s2 : covered B s s1 -> place s1 = place s -> covered B s1 s2 -> covered B s s2.
Proof. intros C1 P C2. eapply covered_trans; eauto. rewrite P. apply forward_refl. Qed.

Lemma kept_behind_keep B s c : kept_behind B s -> suffix B (place s) -> place s <> [] -> at_place c = place s ->
  kept_behind B (keep (with_place s (advance (place s))) c).
Proof.
  intros [A K] S N P. unfold kept_behind, keep, with_place. simpl. split; [split|].
  - intros d D. rewrite P. apply incomparable_sym. eapply behind_apart; eauto.
  - exact A.
  - intros d [<- | D].
    + rewrite P. apply behind_fresh; auto.
    + eapply behind_forward; [apply K; exact D | apply forward_advance; exact N].
Qed.

Lemma covered_keep B s c : suffix B (place s) -> at_place c = place s ->
  covered B s (keep (with_place s (advance (place s))) c).
Proof.
  intros S P d D. simpl in D. destruct D as [<- | D].
  - exists (place s). split; [right; split; [exact S | apply forward_refl] | rewrite P; apply suffix_refl].
  - exists (at_place d). split; [left; exists d; auto | apply suffix_refl].
Qed.

(* A check run again is bounded by its own place: what is kept beside it
   is apart from it. *)
Lemma rescope_kept_behind B s c x : kept_behind B s -> In x (waiting s) -> at_place x = at_place c ->
  kept_behind (at_place c) (rescope s c) /\ at_place c <> [].
Proof.
  intros [A K] X P. split.
  - unfold kept_behind, rescope. simpl. split; [apply apart_remove; exact A|].
    intros e E. destruct (remove_one_apart c x _ e A X P E) as [N1 N2]. split.
    + intros S. contradiction.
    + intros [S _]. contradiction.
  - rewrite <- P. eapply behind_nonempty. apply K. exact X.
Qed.

(* What a check run again keeps lies inside its place, behind its waker. *)
Lemma woken_kept_behind B s c x s1 : kept_behind B s -> In x (waiting s) -> at_place x = at_place c ->
  kept_behind (at_place c) s1 -> covered (at_place c) (rescope s c) s1 ->
  kept_behind B (back s s1) /\ covered B s (back s s1).
Proof.
  intros [A K] X P [A1 K1] C.
  assert (G : forall d, In d (waiting s1) -> exists e, (exists y, In y (waiting s) /\ at_place y = e) /\ suffix e (at_place d)).
  { intros d D. destruct (C d D) as [e [[[y [Y <-]] | [Se _]] Sd]].
    - exists (at_place y). split; auto. exists y. split; auto. simpl in Y. eapply remove_one_in; eauto.
    - exists (at_place x). split; [exists x; auto | rewrite P; eapply suffix_trans; eauto]. }
  split.
  - unfold kept_behind, back; simpl. split; auto. intros d D. destruct (G d D) as [e [[y [Y <-]] Sd]].
    eapply behind_inside; eauto.
  - intros d D. unfold back in D; simpl in D. destruct (G d D) as [e [[y [Y <-]] Sd]].
    exists (at_place y). split; auto. left. exists y. auto.
Qed.

Lemma readied_kept_behind B s c x : kept_behind B s -> In x (waiting s) -> at_place x = at_place c ->
  kept_behind B (readied s c) /\ covered B s (readied s c).
Proof.
  intros [A K] X P. split.
  - unfold kept_behind, readied. simpl. split; [split|].
    + intros d D. apply incomparable_sym. eapply remove_one_apart; eauto.
    + apply apart_remove. exact A.
    + intros d [<- | D]; simpl.
      * rewrite <- P. apply K. exact X.
      * apply K. eapply remove_one_in; eauto.
  - intros d D. unfold readied in D; simpl in D. destruct D as [<- | D].
    + exists (at_place x). split; [left; exists x; auto | simpl; rewrite P; apply suffix_refl].
    + exists (at_place d). split; [left; exists d; split; [eapply remove_one_in; eauto | auto] | apply suffix_refl].
Qed.

(* What each relation keeps to, by the bound it is run under. *)
Definition runs_behind (s s1 : state) := forall B, strictly_inside B (place s) -> kept_behind B s ->
  kept_behind B s1 /\ covered B s s1 /\ step (place s) (place s1).
Definition asks_behind (s s1 : state) := forall B, suffix B (place s) -> place s <> [] -> kept_behind B s ->
  kept_behind B s1 /\ covered B s s1 /\ step (place s) (place s1).
Definition rounds_behind (s s1 : state) := forall B, suffix B (place s) -> kept_behind B s ->
  kept_behind B s1 /\ covered B s s1 /\ exists k, place s1 = k :: place s.
Definition wakes_behind (s s1 : state) := forall B, kept_behind B s ->
  kept_behind B s1 /\ covered B s s1 /\ place s1 = place s.

Section Unique.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Lemma next_item_in l c : next_item declare l = Some c -> In c l.
Proof.
  induction l as [|x l IH]; simpl; [discriminate|].
  destruct (on x) as [f|]; destruct (next_item declare l) as [c'|] eqn:N; intros E.
  - right. apply IH. congruence.
  - discriminate.
  - destruct (before declare c' x); injection E; intros; subst; [right; apply IH; congruence | left; reflexivity].
  - injection E; intros; subst. left. reflexivity.
Qed.

(* A check run again under a waker at bound `B`. *)
Lemma rerun B s c x s1 : kept_behind B s -> In x (waiting s) -> at_place x = at_place c ->
  asks_behind (rescope s c) s1 -> kept_behind B (back s s1) /\ covered B s (back s s1).
Proof.
  intros K X P H. destruct (rescope_kept_behind B s c x K X P) as [K0 N].
  destruct (H (at_place c) (suffix_refl _) N K0) as [K1 [C1 _]].
  eapply woken_kept_behind; eauto.
Qed.

Ltac moved K :=
  match type of K with kept_behind ?B ?s =>
    apply (kept_behind_moved B s); [exact K | first [reflexivity | congruence] | ]
  end.

Ltac same_state :=
  match goal with I : strictly_inside _ _ |- _ =>
    split; [assumption | split; [apply covered_kept; auto | apply step_refl; exact (strictly_inside_nonempty _ _ I)]]
  end.

Combined Scheme design_induction from run_induction, tried_induction, labels_induction, asked_induction,
  rounds_induction, checked_induction, wake_induction.

Theorem kept_behind_all :
  (forall s p o s1, run improve final cells_of rule declare s p o s1 -> runs_behind s s1) /\
  (forall s p o s1, tried improve final cells_of rule declare s p o s1 -> runs_behind s s1) /\
  (forall s o s1, labels improve final cells_of rule declare s o s1 -> wakes_behind s s1) /\
  (forall s q o s1, asked improve final cells_of rule declare s q o s1 -> asks_behind s s1) /\
  (forall s q a o s1, rounds improve final cells_of rule declare s q a o s1 -> rounds_behind s s1) /\
  (forall s q us a o s1, checked improve final cells_of rule declare s q us a o s1 -> asks_behind s s1) /\
  (forall s cs o s1, wake improve final cells_of rule declare s cs o s1 -> wakes_behind s s1).
Proof.
  apply (design_induction improve final cells_of rule declare
    (fun s p o s1 _ => runs_behind s s1)
    (fun s p o s1 _ => runs_behind s s1)
    (fun s o s1 _ => wakes_behind s s1)
    (fun s q o s1 _ => asks_behind s s1)
    (fun s q a o s1 _ => rounds_behind s s1)
    (fun s q us a o s1 _ => asks_behind s s1)
    (fun s cs o s1 _ => wakes_behind s s1)).
  (* run *)
  - intros s r B I K. same_state.
  - intros s q k r s1 o s2 e a IHa r0 IHr B I K.
    destruct (IHa B (proj1 I) (strictly_inside_nonempty _ _ I) K) as [K1 [C1 S1]].
    destruct (IHr B (strictly_inside_step _ _ _ I S1) K1) as [K2 [C2 S2]].
    split; [exact K2 | apply (glue _ _ _ _ C1 S1 C2 S2)].
  - intros s q k t s1 e a IHa B I K. exact (IHa B (proj1 I) (strictly_inside_nonempty _ _ I) K).
  - intros s q k o s1 e r IHr B I K.
    pose proof (step_advance _ (strictly_inside_nonempty _ _ I)) as S0.
    destruct (IHr B (strictly_inside_step _ _ _ I S0) (kept_behind_moved B s (with_place s (advance (place s))) K eq_refl (step_forward _ _ S0)))
      as [K2 [C2 S2]].
    split; [exact K2 | apply (glue _ _ (with_place s (advance (place s))) _); auto; apply covered_kept; auto].
  - intros s f v k s1 s2 o s3 e w IHw r IHr B I K.
    destruct (tell_frame _ _ _ _ _ (told_tell _ _ _ _ _ _ e)) as [_ [W1 P1]].
    assert (K1 : kept_behind B s1) by (moved K; rewrite P1; apply forward_refl).
    destruct (IHw B K1) as [K2 [C2 P2]].
    assert (I2 : strictly_inside B (place s2)) by congruence.
    destruct (IHr B I2 K2) as [K3 [C3 S3]].
    split; [exact K3 | apply (glue _ _ s2 _); auto].
    + eapply glue_same; [| exact P1 | exact C2]. apply covered_kept. rewrite W1. auto.
    + rewrite P2, P1. apply step_refl. exact (strictly_inside_nonempty _ _ I).
  - intros s f v k s1 t s2 e w IHw B I K.
    destruct (tell_frame _ _ _ _ _ (told_tell _ _ _ _ _ _ e)) as [_ [W1 P1]].
    assert (K1 : kept_behind B s1) by (moved K; rewrite P1; apply forward_refl).
    destruct (IHw B K1) as [K2 [C2 P2]].
    split; [exact K2 | split].
    + eapply glue_same; [| exact P1 | exact C2]. apply covered_kept. rewrite W1. auto.
    + rewrite P2, P1. apply step_refl. exact (strictly_inside_nonempty _ _ I).
  - intros s f v k B I K. same_state.
  - intros s q us a k s1 o s2 e c IHc r IHr B I K.
    destruct (IHc B (proj1 I) (strictly_inside_nonempty _ _ I) K) as [K1 [C1 S1]].
    destruct (IHr B (strictly_inside_step _ _ _ I S1) K1) as [K2 [C2 S2]].
    split; [exact K2 | apply (glue _ _ _ _ C1 S1 C2 S2)].
  - intros s q us a k t s1 e c IHc B I K. exact (IHc B (proj1 I) (strictly_inside_nonempty _ _ I) K).
  - intros s q us a k o s1 e r IHr B I K.
    pose proof (strictly_inside_nonempty _ _ I) as N.
    pose proof (step_advance _ N) as S0.
    destruct (IHr B (strictly_inside_step _ _ _ I S0) (kept_behind_keep B s (Pending q a None (scope s) (forces s) (open s) us (place s)) K (proj1 I) N eq_refl)) as [K2 [C2 S2]].
    split; [exact K2 | apply (glue _ _ _ _ (covered_keep B s (Pending q a None (scope s) (forces s) (open s) us (place s)) (proj1 I) eq_refl) S0 C2 S2)].
  - intros s p body k s0 r s1 o s2 e b IHb r0 IHr B I K.
    destruct (enter_open _ _ _ e) as [_ [_ [P0 [W0 _]]]].
    assert (K0 : kept_behind B s0) by (moved K; rewrite P0; apply forward_refl).
    destruct (IHb B ltac:(rewrite P0; exact I) K0) as [K1 [C1 S1]].
    assert (K1' : kept_behind B (restore s s1)) by (moved K1; apply forward_refl).
    destruct (IHr B (strictly_inside_step _ _ _ I ltac:(rewrite <- P0; exact S1)) K1') as [K2 [C2 S2]].
    split; [exact K2 | apply (glue _ _ (restore s s1) _); auto].
    + apply (covered_moved B s0 s s1 (restore s s1) C1); [congruence | rewrite P0; apply forward_refl | reflexivity].
    + rewrite <- P0. exact S1.
  - intros s p body k s0 t s1 e b IHb B I K.
    destruct (enter_open _ _ _ e) as [_ [_ [P0 [W0 _]]]].
    assert (K0 : kept_behind B s0) by (moved K; rewrite P0; apply forward_refl).
    destruct (IHb B ltac:(rewrite P0; exact I) K0) as [K1 [C1 S1]].
    split; [moved K1; apply forward_refl | split].
    + apply (covered_moved B s0 s s1 (restore s s1) C1); [congruence | rewrite P0; apply forward_refl | reflexivity].
    + simpl. rewrite <- P0. exact S1.
  - intros s p body k o s2 e r IHr B I K. exact (IHr B I K).
  - intros s body k v s1 s2 o s3 t IHt w IHw r IHr B I K.
    destruct (IHt B I K) as [K1 [C1 S1]].
    destruct (IHw B K1) as [K2 [C2 P2]].
    destruct (IHr B ltac:(rewrite P2; exact (strictly_inside_step _ _ _ I S1)) K2) as [K3 [C3 S3]].
    split; [exact K3 | apply (glue _ _ s2 _); auto].
    + eapply covered_trans; eauto. apply step_forward. exact S1.
    + rewrite P2. exact S1.
  - intros s body k v s1 t s2 tr IHt w IHw B I K.
    destruct (IHt B I K) as [K1 [C1 S1]].
    destruct (IHw B K1) as [K2 [C2 P2]].
    split; [exact K2 | split; [eapply covered_trans; eauto; apply step_forward; exact S1 | rewrite P2; exact S1]].
  - intros s body k d s1 o s2 t IHt r IHr B I K.
    destruct (IHt B I K) as [K1 [C1 S1]].
    pose proof (kept_behind_moved B s (undo s s1) K eq_refl (step_forward _ _ S1)) as Ku.
    destruct (IHr B (strictly_inside_step _ _ _ I S1) Ku) as [K2 [C2 S2]].
    split; [exact K2 | apply (glue _ _ (undo s s1) _); auto; apply covered_kept; auto].
  - intros s body k a b p s1 o s2 t IHt r IHr B I K.
    destruct (IHt B I K) as [K1 [C1 S1]].
    pose proof (kept_behind_moved B s (undo s s1) K eq_refl (step_forward _ _ S1)) as Ku.
    destruct (IHr B (strictly_inside_step _ _ _ I S1) Ku) as [K2 [C2 S2]].
    split; [exact K2 | apply (glue _ _ (undo s s1) _); auto; apply covered_kept; auto].
  - intros s body k t s1 tr IHt n B I K.
    destruct (IHt B I K) as [K1 [C1 S1]].
    split; [exact (kept_behind_moved B s (undo s s1) K eq_refl (step_forward _ _ S1)) | split; [apply covered_kept; auto | exact S1]].
  (* tried *)
  - intros s body o s1 st r IHr. exact IHr.
  - intros s body v s1 o s2 st r IHr l IHl B I K.
    pose proof (step_advance _ (strictly_inside_nonempty _ _ I)) as S0.
    assert (K0 : kept_behind B (framed s)) by (split; simpl; [exact Logic.I | intros d []]).
    destruct (IHr B (strictly_inside_step _ _ _ I S0) K0) as [K1 [_ S1]].
    destruct (IHl B K1) as [_ [_ P2]].
    assert (S : step (place s) (place s2)) by (rewrite P2; eapply step_trans; eauto).
    split; [exact (kept_behind_moved B s (rejoined s s2) K eq_refl (step_forward _ _ S)) | split; [apply covered_kept; auto | exact S]].
  - intros s body o s1 st r IHr n B I K.
    pose proof (step_advance _ (strictly_inside_nonempty _ _ I)) as S0.
    assert (K0 : kept_behind B (framed s)) by (split; simpl; [exact Logic.I | intros d []]).
    destruct (IHr B (strictly_inside_step _ _ _ I S0) K0) as [K1 [_ S1]].
    assert (S : step (place s) (place s1)) by (eapply step_trans; eauto).
    split; [exact (kept_behind_moved B s (rejoined s s1) K eq_refl (step_forward _ _ S)) | split; [apply covered_kept; auto | exact S]].
  (* labels *)
  - intros s e B K. split; [exact K | split; [apply covered_kept; auto | reflexivity]].
  - intros s f e B K. split; [exact K | split; [apply covered_kept; auto | reflexivity]].
  - intros s c s1 o s2 w n ch IHch l IHl B K.
    destruct (rerun B s c c s1 K (next_item_in _ _ n) eq_refl IHch) as [K1 C1].
    destruct (IHl B K1) as [K2 [C2 P2]].
    split; [exact K2 | split; [eapply glue_same; eauto | exact P2]].
  - intros s c t s1 w n ch IHch B K.
    destruct (rerun B s c c s1 K (next_item_in _ _ n) eq_refl IHch) as [K1 C1].
    split; [exact K1 | split; [exact C1 | reflexivity]].
  (* asked *)
  - intros s q o s1 e B S N K. destruct q; simpl in e; try discriminate; injection e; intros; subst;
      try (split; [exact K | split; [apply covered_kept; auto | apply step_refl; exact N]]).
    split; [moved K; apply forward_advance; exact N |
            split; [apply covered_kept; auto | apply step_advance; exact N]].
  - intros s q us v r s1 e1 e2 ro IHro k B S N K.
    assert (Kv : kept_behind B (viewed s v)) by (moved K; apply forward_refl).
    destruct (IHro B S Kv) as [K1 [C1 [h P1]]].
    destruct (refused r).
    + split; [moved K; apply forward_advance; exact N |
              split; [apply covered_kept; auto | apply step_advance; exact N]].
    + split; [| split; [eapply covered_moved; eauto; apply forward_refl | apply step_advance; exact N]].
      destruct K1 as [A1 B1]. split; [exact A1|]. intros d D. simpl.
      eapply behind_forward; [apply B1; exact D | rewrite P1; apply forward_closed; exact N].
  - intros s q us v d s1 c e1 e2 ro IHro k B S N K.
    split; [moved K; apply forward_advance; exact N |
            split; [apply covered_kept; auto | apply step_advance; exact N]].
  - intros s q us v t s1 e1 e2 ro IHro B S N K.
    split; [moved K; apply forward_advance; exact N |
            split; [apply covered_kept; auto | apply step_advance; exact N]].
  - intros s q us v a e1 e2 B S N K.
    split; [moved K; apply forward_advance; exact N |
            split; [apply covered_kept; auto | apply step_advance; exact N]].
  - intros s q us v e1 e2 B S N K.
    split; [moved K; apply forward_advance; exact N |
            split; [apply covered_kept; auto | apply step_advance; exact N]].
  - intros s q us e1 B S N K.
    split; [moved K; apply forward_advance; exact N |
            split; [apply covered_kept; auto | apply step_advance; exact N]].
  (* rounds *)
  - intros s q a r s1 ru IHru m B S K.
    assert (Ko : kept_behind B (opened (key_of q (scope s)) a s)) by (moved K; apply forward_deeper).
    assert (I : strictly_inside B (place (opened (key_of q (scope s)) a s))).
    { simpl. destruct S as [x E]. split; [exists (0 :: x); rewrite E; reflexivity |].
      intros E'. assert (Hl : length (0 :: place s) = length B) by (rewrite <- E'; reflexivity).
      rewrite E in Hl. simpl in Hl. rewrite length_app in Hl. lia. }
    destruct (IHru B I Ko) as [K1 [C1 (h & h' & t & E0 & E1 & _)]].
    simpl in E0. injection E0; intros; subst.
    split; [exact K1 | split; [eapply covered_moved; eauto; apply forward_deeper | exists h'; rewrite E1; f_equal; auto]].
  - intros s q x v s1 y o s2 ru IHru j ne k rr IHrr. exact IHrr.
  - intros s q x v s1 y c ru IHru j ne k B S K.
    assert (Ko : kept_behind B (opened (key_of q (scope s)) (Some x) s)) by (moved K; apply forward_deeper).
    assert (I : strictly_inside B (place (opened (key_of q (scope s)) (Some x) s))).
    { simpl. destruct S as [z E]. split; [exists (0 :: z); rewrite E; reflexivity |].
      intros E'. assert (Hl : length (0 :: place s) = length B) by (rewrite <- E'; reflexivity).
      rewrite E in Hl. simpl in Hl. rewrite length_app in Hl. lia. }
    destruct (IHru B I Ko) as [K1 [C1 (h & h' & t & E0 & E1 & _)]].
    simpl in E0. injection E0; intros; subst.
    split; [exact K1 | split; [eapply covered_moved; eauto; apply forward_deeper | exists h'; rewrite E1; f_equal; auto]].
  - intros s q a t s1 ru IHru B S K.
    assert (Ko : kept_behind B (opened (key_of q (scope s)) a s)) by (moved K; apply forward_deeper).
    assert (I : strictly_inside B (place (opened (key_of q (scope s)) a s))).
    { simpl. destruct S as [x E]. split; [exists (0 :: x); rewrite E; reflexivity |].
      intros E'. assert (Hl : length (0 :: place s) = length B) by (rewrite <- E'; reflexivity).
      rewrite E in Hl. simpl in Hl. rewrite length_app in Hl. lia. }
    destruct (IHru B I Ko) as [K1 [C1 (h & h' & t' & E0 & E1 & _)]].
    simpl in E0. injection E0; intros; subst.
    split; [exact K1 | split; [eapply covered_moved; eauto; apply forward_deeper | exists h'; rewrite E1; f_equal; auto]].
  (* checked *)
  - intros s q us a r s1 h IHh g. exact IHh.
  - intros s q us a r s1 h IHh g. exact IHh.
  - intros s q us a f s1 h IHh B S N K.
    split; [apply kept_behind_keep; auto |
            split; [apply covered_keep; auto | apply step_advance; exact N]].
  - intros s q us a t s1 h IHh n. exact IHh.
  (* wake *)
  - intros s B K. split; [exact K | split; [apply covered_kept; auto | reflexivity]].
  - intros s c cs o s1 g w IHw. exact IHw.
  - intros s c cs o s1 sk st w IHw B K.
    destruct (still_kept_in _ _ sk) as [x [X P]].
    destruct (readied_kept_behind B s c x K X P) as [K1 C1].
    destruct (IHw B K1) as [K2 [C2 P2]].
    split; [exact K2 | split; [eapply glue_same; eauto | exact P2]].
  - intros s c cs s1 o s2 sk st ch IHch w IHw B K.
    destruct (still_kept_in _ _ sk) as [x [X P]].
    destruct (rerun B s c x s1 K X P IHch) as [K1 C1].
    destruct (IHw B K1) as [K2 [C2 P2]].
    split; [exact K2 | split; [eapply glue_same; eauto | exact P2]].
  - intros s c cs t s1 sk st ch IHch B K.
    destruct (still_kept_in _ _ sk) as [x [X P]].
    destruct (rerun B s c x s1 K X P IHch) as [K1 C1].
    split; [exact K1 | split; [exact C1 | reflexivity]].
Qed.

Definition kept_behind_run := proj1 kept_behind_all.
Definition kept_behind_rounds := proj1 (proj2 (proj2 (proj2 (proj2 kept_behind_all)))).

(* A run from a state whose kept checks are apart and left of its place
   keeps checks at pairwise distinct places. *)
Theorem kept_apart s p o s1 :
  run improve final cells_of rule declare s p o s1 -> place s <> [] -> kept_behind [] s ->
  NoDup (map at_place (waiting s1)).
Proof.
  intros R N K. assert (I : strictly_inside [] (place s)) by (split; [apply suffix_nil | auto]).
  destruct (kept_behind_run _ _ _ _ R [] I K) as [[A _] _]. apply apart_nodup. exact A.
Qed.

Corollary start_apart p o s1 :
  run improve final cells_of rule declare at_start p o s1 -> NoDup (map at_place (waiting s1)).
Proof.
  intros R. apply (kept_apart _ _ _ _ R); [discriminate | split; simpl; [exact I | intros d []]].
Qed.

(* A question asked where no check is kept keeps checks at distinct
   places, whatever its place. *)
Lemma asked_apart s q o s1 :
  asked improve final cells_of rule declare s q o s1 -> waiting s = [] -> NoDup (map at_place (waiting s1)).
Proof.
  intros A W. assert (K : kept_behind [] s) by (split; rewrite W; simpl; [exact Logic.I | intros d []]).
  destruct A as [s q o s1 e | s q us v r s1 e1 e2 ro k | s q us v d s1 c e1 e2 ro k | s q us v t s1 e1 e2 ro
                | s q us v a e1 e2 | s q us v e1 e2 | s q us e1]; simpl; rewrite ?W; try constructor.
  - destruct q; simpl in e; try discriminate; injection e; intros; subst; simpl; rewrite W; constructor.
  - assert (Kv : kept_behind [] (viewed s v)) by (moved K; apply forward_refl).
    destruct (kept_behind_rounds _ _ _ _ _ ro [] (suffix_nil _) Kv) as [[A _] _].
    destruct (refused r); simpl; [rewrite W; constructor | apply apart_nodup; exact A].
Qed.

(* Every settled verdict comes of a run whose kept checks have distinct
   places. Its store keeps no check; its place may be any. *)
Corollary settled_apart s q v :
  settled_verdict improve final cells_of rule declare s q v ->
  exists o s1, run improve final cells_of rule declare s (Ask (Ruled q []) Ret) o s1 /\
    verdict_of o s1 = v /\ NoDup (map at_place (waiting s1)).
Proof.
  intros [W [o [s1 [R E]]]]. exists o, s1. split; [exact R | split; [exact E |]].
  inversion R; subst.
  - match goal with H : run _ _ _ _ _ _ (Ret _) _ _ |- _ => inversion H; subst end.
    eapply asked_apart; eauto.
  - eapply asked_apart; eauto.
  - match goal with H : run _ _ _ _ _ _ (Ret _) _ _ |- _ => inversion H; subst end.
    simpl. rewrite W. constructor.
Qed.

End Unique.

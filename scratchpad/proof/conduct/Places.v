(* A block's run does not depend on the conductor's step outside it. Two
   states that differ only in the last element of every place they hold
   run every program alike, up to the place a conflict names
   (`moved_runs`). So a block's try gives the same facts and an alike
   outcome at any step of the conductor, whatever checks wait around it
   (`block_try_moved`). *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore DSimulate.
Import ListNotations.

Local Hint Constructors Forall2 : core.

Lemma only_all p : only (fun _ => True) p.
Proof. induction p; constructor; auto. Qed.

Lemma same_path_eq a b : same_path a b = true <-> a = b.
Proof.
  revert b; induction a as [|x a IH]; intros [|y b]; simpl; split; intros H; try discriminate; auto.
  - apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H1. apply IH in H2. subst. reflexivity.
  - inversion H; subst. rewrite Nat.eqb_refl. apply IH. reflexivity.
Qed.

Lemma same_path_tail a b x y : same_path (a ++ [x]) (b ++ [x]) = same_path (a ++ [y]) (b ++ [y]).
Proof.
  destruct (same_path (a ++ [x]) (b ++ [x])) eqn:E1, (same_path (a ++ [y]) (b ++ [y])) eqn:E2; auto.
  - apply same_path_eq, app_inj_tail in E1 as [-> _]. rewrite (proj2 (same_path_eq _ _) eq_refl) in E2. discriminate.
  - apply same_path_eq, app_inj_tail in E2 as [-> _]. rewrite (proj2 (same_path_eq _ _) eq_refl) in E1. discriminate.
Qed.

Lemma block_place_last l x : block_place (l ++ [x]) = l.
Proof.
  unfold block_place. rewrite length_app. replace (pred (length l + length [x])) with (length l) by (simpl; lia).
  rewrite firstn_app, firstn_all, Nat.sub_diag. simpl. apply app_nil_r.
Qed.

Lemma kept_inside_start st st' q o l : block_place st = block_place st' -> kept_inside st q o l = kept_inside st' q o l.
Proof.
  intros E. induction l as [|c l IH]; simpl; auto.
  destruct (on c); auto. unfold made_since. rewrite E, IH. reflexivity.
Qed.

Lemma Forall2_filter {A B} (P : A -> B -> Prop) (f : A -> bool) (g : B -> bool) l m :
  (forall a b, P a b -> g b = f a) -> Forall2 P l m -> Forall2 P (filter f l) (filter g m).
Proof. intros H. induction 1 as [|a b l m Pab _ IH]; simpl; auto. rewrite (H _ _ Pab). destruct (f a); auto. Qed.

Lemma alike_refl o : outcome_alike o o.
Proof. destruct o as [r|[f| |a b p]]; simpl; auto. Qed.

Lemma alike_exact o o' : outcome_alike o o' -> (forall a b p, o <> Stops (Conflict a b p)) -> o' = o.
Proof.
  intros H N. destruct o as [r|[f| |a b p]]; simpl in H; try (symmetry; exact H).
  exfalso. eapply N. reflexivity.
Qed.

Lemma alike_conflict a b p o' : outcome_alike (Stops (Conflict a b p)) o' -> exists p', o' = Stops (Conflict a b p').
Proof. intros H. destruct o' as [r|[f| |a' b' p']]; simpl in H; try discriminate. destruct H as [-> ->]. eauto. Qed.

Lemma alike_stops x o' : outcome_alike (Stops x) o' -> exists y, o' = Stops y /\ outcome_alike (Stops x) (Stops y).
Proof.
  intros H. destruct x as [f| |a b p].
  - rewrite (alike_exact _ _ H) by discriminate. eexists; split; [reflexivity | apply alike_refl].
  - rewrite (alike_exact _ _ H) by discriminate. eexists; split; [reflexivity | apply alike_refl].
  - destruct (alike_conflict _ _ _ _ H) as [p' ->]. eauto.
Qed.

(* Where a block's try begins: its question alone open, nothing in force,
   no frame, at place `p`. *)
Definition rule_state (q : nat) (F : list (nat * nat)) (p : list nat) (W : list pending) : state :=
  State F p [] [] [(q, None)] W [].

Section Places.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
Variables k k' : nat.

Local Abbreviation run := (run improve final cells_of rule declare).
Local Abbreviation tried := (tried improve final cells_of rule declare).
Local Abbreviation labels := (labels improve final cells_of rule declare).
Local Abbreviation asked := (asked improve final cells_of rule declare).
Local Abbreviation rounds := (rounds improve final cells_of rule declare).
Local Abbreviation checked := (checked improve final cells_of rule declare).

(* A place ending in `k`, and the same place ending in `k'`. *)
Definition places_alike (p p' : list nat) := exists h r, p = h :: r ++ [k] /\ p' = h :: r ++ [k'].
Definition marks_alike (m m' : list nat) := (m = [] /\ m' = []) \/ places_alike m m'.
Definition pending_moved (c c' : pending) :=
  of_question c' = of_question c /\ told_answer c' = told_answer c /\ on c' = on c /\
  at_scope c' = at_scope c /\ at_forces c' = at_forces c /\ at_open c' = at_open c /\ of_uses c' = of_uses c /\
  1 <= length (at_open c) /\ places_alike (at_place c) (at_place c').
Definition moved (s t : state) :=
  facts t = facts s /\ scope t = scope s /\ forces t = forces s /\ open t = open s /\
  1 <= length (open s) /\ places_alike (place s) (place t) /\ marks_alike (mark s) (mark t) /\
  Forall2 pending_moved (waiting s) (waiting t).

Lemma alike_advance p p' : places_alike p p' -> places_alike (advance p) (advance p').
Proof. intros (h & r & -> & ->). exists (S h), r. split; reflexivity. Qed.

Lemma alike_push p p' : places_alike p p' -> places_alike (0 :: p) (0 :: p').
Proof. intros (h & r & -> & ->). exists 0, (h :: r). split; reflexivity. Qed.

Lemma alike_block p p' : places_alike p p' -> block_place p = block_place p'.
Proof. intros (h & r & -> & ->). exact (eq_trans (block_place_last (h :: r) k) (eq_sym (block_place_last (h :: r) k'))). Qed.

Lemma alike_cell kd ks p p' : places_alike p p' -> cell_name kd ks p = cell_name kd ks p'.
Proof.
  intros A. destruct kd; unfold cell_name; [rewrite (alike_block _ _ A); reflexivity |].
  destruct A as (h & r & -> & ->). reflexivity.
Qed.

Lemma marks_block m m' : marks_alike m m' -> block_place m = block_place m'.
Proof. intros [[-> ->] | A]; [reflexivity | apply alike_block, A]. Qed.

Lemma alike_same p q p' q' : places_alike p p' -> places_alike q q' -> same_path p q = same_path p' q'.
Proof. intros (h & r & -> & ->) (h2 & r2 & -> & ->). exact (same_path_tail (h :: r) (h2 :: r2) k k'). Qed.

Lemma alike_earlier p q p' q' : places_alike p p' -> places_alike q q' -> earlier (rev p) (rev q) = earlier (rev p') (rev q').
Proof.
  intros (h & r & -> & ->) (h2 & r2 & -> & ->).
  rewrite !app_comm_cons, !rev_unit. cbn [earlier]. rewrite !Nat.ltb_irrefl, !Nat.eqb_refl. reflexivity.
Qed.

Lemma pm_place c c' : pending_moved c c' -> places_alike (at_place c) (at_place c').
Proof. intros (_ & _ & _ & _ & _ & _ & _ & _ & P). exact P. Qed.

Lemma pm_on c c' : pending_moved c c' -> on c' = on c.
Proof. intros (_ & _ & O & _). exact O. Qed.

Lemma before_moved c1 c1' c2 c2' : pending_moved c1 c1' -> pending_moved c2 c2' -> before declare c1' c2' = before declare c1 c2.
Proof.
  intros P1 P2. unfold before, item_stage.
  rewrite (alike_earlier _ _ _ _ (pm_place _ _ P1) (pm_place _ _ P2)).
  destruct P1 as (Q1 & _), P2 as (Q2 & _). rewrite Q1, Q2. reflexivity.
Qed.

Lemma next_moved l m : Forall2 pending_moved l m ->
  match next_item declare l, next_item declare m with
  | Some c, Some c' => pending_moved c c' | None, None => True | _, _ => False end.
Proof.
  induction 1 as [|c c' l m P _ IH]; simpl; auto.
  rewrite (pm_on _ _ P). destruct (on c); [exact IH |].
  destruct (next_item declare l) as [d|], (next_item declare m) as [d'|]; try contradiction; auto.
  rewrite (before_moved _ _ _ _ IH P). destruct (before declare d c); auto.
Qed.

Lemma remove_moved c c' l m : pending_moved c c' -> Forall2 pending_moved l m ->
  Forall2 pending_moved (remove_one c l) (remove_one c' m).
Proof.
  intros Pc. induction 1 as [|x x' l m Px Ls IH]; simpl; auto.
  unfold same_check. rewrite (alike_same _ _ _ _ (pm_place _ _ Px) (pm_place _ _ Pc)).
  destruct (same_path (at_place x') (at_place c')); auto.
Qed.

Lemma first_moved l m : Forall2 pending_moved l m -> first_wait l = first_wait m.
Proof. induction 1 as [|x x' l m Px _ IH]; simpl; auto. rewrite (pm_on _ _ Px). destruct (on x); auto. Qed.

Lemma waits_moved s t l m : (forall f, made_inside s f = made_inside t f) -> Forall2 pending_moved l m ->
  waits_outside s l = waits_outside t m.
Proof.
  intros Hm. induction 1 as [|x x' l m Px _ IH]; simpl; auto.
  rewrite (pm_on _ _ Px). destruct (on x); [rewrite Hm; destruct (made_inside t _) |]; auto.
Qed.

Lemma made_moved s t : moved s t -> forall f, made_inside s f = made_inside t f.
Proof.
  intros (_ & _ & _ & O & _ & _ & Mk & _) f. unfold made_inside, maker.
  rewrite O, (marks_block _ _ Mk). reflexivity.
Qed.

Lemma moved_make F S X O P P' M M' W W' :
  1 <= length O -> places_alike P P' -> marks_alike M M' -> Forall2 pending_moved W W' ->
  moved (State F P S X O W M) (State F P' S X O W' M').
Proof. intros. unfold moved; simpl. repeat split; auto. Qed.

Ltac open_moved :=
  repeat match goal with
  | H : moved _ _ |- _ =>
      let a := fresh "E" in let b := fresh "E" in let c := fresh "E" in let d := fresh "E" in
      destruct H as (a & b & c & d & ? & ? & ? & ?); rewrite ?a, ?b, ?c, ?d
  end.

(* The hypotheses of `simulate`, one by one. *)

Lemma moved_conflict s t a b : moved s t -> outcome_alike (Stops (Conflict a b (place s))) (Stops (Conflict a b (place t))).
Proof. intros _. simpl. auto. Qed.

Lemma moved_with_place s t p p' : moved s t -> places_alike p p' -> moved (with_place s p) (with_place t p').
Proof. intros M A. unfold with_place. open_moved. apply moved_make; auto. Qed.

Lemma moved_reading s t q o s1 : moved s t -> True -> reading improve final s q = Some (o, s1) ->
  exists t1, reading improve final t q = Some (o, t1) /\ moved s1 t1.
Proof.
  intros M _ E. pose proof M as (Ef & Es & Ex & Eo & Len & Pl & Ml & Wl).
  destruct q; simpl in E |- *; try discriminate; injection E as <- <-;
    unfold entry, maker; rewrite ?Ef, ?Es, ?Ex, ?Eo; try rewrite <- (alike_cell _ _ _ _ Pl);
    eexists; (split; [reflexivity | try exact M]).
  apply moved_with_place; auto using alike_advance.
Qed.

Lemma moved_told s t f v : moved s t -> True ->
  match told improve cells_of s f v, told improve cells_of t f v with
  | Some s1, Some t1 => moved s1 t1 | None, None => True | _, _ => False end.
Proof.
  intros M _. unfold told. rewrite (made_moved _ _ M f).
  destruct (made_inside t f && holds_no_hole cells_of f v)%bool; auto.
  unfold tell_fact. pose proof M as (Ef & _). rewrite Ef.
  destruct (find (facts s) (fact_code f)) as [w|]; [destruct (improve (fact_code f) w v) as [u|]; [destruct (Nat.eqb u w)|] |];
    auto; open_moved; apply moved_make; auto.
Qed.

Lemma moved_enter s t p : moved s t -> True ->
  match enter p s, enter p t with Some s1, Some t1 => moved s1 t1 | None, None => True | _, _ => False end.
Proof.
  intros M _. destruct p as [ty|ty v|l v|c v]; simpl; unfold with_scope; open_moved;
    [| | destruct (nth_error (scope s) l) as [[ty d [kn|]]|] |]; auto; apply moved_make; auto.
Qed.

Lemma moved_restore s t s1 t1 : moved s t -> moved s1 t1 -> moved (restore s s1) (restore t t1).
Proof. intros M M1. unfold restore. open_moved. apply moved_make; auto. Qed.

Lemma moved_back s t s1 t1 : moved s t -> moved s1 t1 -> moved (back s s1) (back t t1).
Proof. intros M M1. unfold back. open_moved. apply moved_make; auto. Qed.

Lemma moved_undo s t s1 t1 : moved s t -> moved s1 t1 -> moved (with_place s (place s1)) (with_place t (place t1)).
Proof. intros M (_ & _ & _ & _ & _ & Pl & _). apply moved_with_place; auto. Qed.

Lemma moved_view s t (q : nat) us : moved s t -> True -> view_of (scope s) us = view_of (scope t) us.
Proof. intros (_ & Es & _) _. rewrite Es. reflexivity. Qed.

Lemma moved_viewed s t v : moved s t -> moved (viewed s v) (viewed t v).
Proof. intros M. unfold viewed. open_moved. apply moved_make; auto. Qed.

Lemma moved_open s t (q : nat) us v : moved s t -> True -> view_of (scope s) us = Some v ->
  find (open s) (key_of q v) = find (open t) (key_of q v).
Proof. intros (_ & _ & _ & Eo & _) _ _. rewrite Eo. reflexivity. Qed.

Lemma moved_opened s t q a : moved s t -> scope s = scope t -> moved (opened q a s) (opened q a t).
Proof. intros M _. unfold opened. open_moved. apply moved_make; simpl; auto using alike_push; lia. Qed.

Lemma moved_closed s t s1 t1 : moved s t -> moved s1 t1 -> moved (closed s s1) (closed t t1).
Proof. intros M M1. unfold closed. open_moved. apply moved_make; auto using alike_advance. Qed.

Lemma moved_keep s t q us a f : moved s t -> True ->
  moved (keep (with_place s (advance (place s))) (Pending q a f (scope s) (forces s) (open s) us (place s)))
        (keep (with_place t (advance (place t))) (Pending q a f (scope t) (forces t) (open t) us (place t))).
Proof.
  intros M _. unfold keep, with_place. open_moved. apply moved_make; simpl; auto using alike_advance.
  constructor; auto. unfold pending_moved; simpl. repeat split; auto.
Qed.

Lemma moved_kept_inside s t s1 t1 q : moved s t -> moved s1 t1 ->
  kept_inside (0 :: place s) q (open s) (waiting s1) = kept_inside (0 :: place t) q (open t) (waiting t1).
Proof.
  intros (_ & _ & _ & Eo & _ & Pl & _) (_ & _ & _ & _ & _ & _ & _ & W1).
  rewrite Eo, (kept_inside_start (0 :: place s) (0 :: place t)) by exact (alike_block _ _ (alike_push _ _ Pl)).
  apply (kept_inside_alike pending_moved); auto.
  intros c c' (_ & _ & On & _ & _ & Op & _). auto.
Qed.

Lemma moved_waiting s t : moved s t -> Forall2 pending_moved (waiting s) (waiting t).
Proof. intros (_ & _ & _ & _ & _ & _ & _ & W). exact W. Qed.

Lemma moved_woken s t f : moved s t -> Forall2 pending_moved (woken s f) (woken t f).
Proof.
  intros M. unfold woken. apply Forall2_filter; [| apply moved_waiting; auto].
  intros c c' P. rewrite (pm_on _ _ P). reflexivity.
Qed.

Lemma moved_still_kept s t c c' : moved s t -> pending_moved c c' -> still_kept s c = still_kept t c'.
Proof.
  intros M Pc. unfold still_kept. induction (moved_waiting _ _ M) as [|x x' l m Px _ IH]; simpl; auto.
  unfold same_check in *. rewrite IH, (alike_same _ _ _ _ (pm_place _ _ Px) (pm_place _ _ Pc)), (pm_on _ _ Px), (pm_on _ _ Pc).
  reflexivity.
Qed.

Lemma moved_rescope s t c c' : moved s t -> pending_moved c c' ->
  moved (rescope s c) (rescope t c') /\ of_question c' = of_question c /\ told_answer c' = told_answer c /\
  of_uses c' = of_uses c /\ True.
Proof.
  intros M P. pose proof (remove_moved _ _ _ _ P (moved_waiting _ _ M)) as Wr.
  pose proof P as (Q & T & On & Sc & Fo & Op & Us & Len & Pl).
  unfold rescope. open_moved. rewrite Sc, Fo, Op. split; [apply moved_make; auto | repeat split; auto].
Qed.

Lemma moved_readied s t c c' : moved s t -> pending_moved c c' -> moved (readied s c) (readied t c').
Proof.
  intros M P. pose proof (remove_moved _ _ _ _ P (moved_waiting _ _ M)) as Wr.
  pose proof P as (Q & T & On & Sc & Fo & Op & Us & Len & Pl).
  unfold readied. open_moved. apply moved_make; auto.
  constructor; auto. unfold pending_moved; simpl. repeat split; auto.
Qed.

Lemma moved_staged s t : moved s t -> staged declare s = staged declare t.
Proof. intros (_ & _ & _ & Eo & _). unfold staged. rewrite Eo. reflexivity. Qed.

Lemma moved_framed s t : moved s t -> moved (framed s) (framed t).
Proof. intros M. unfold framed. open_moved. apply moved_make; auto using alike_advance. right. auto using alike_advance. Qed.

Lemma moved_rejoined s t s1 t1 : moved s t -> moved s1 t1 -> moved (rejoined s s1) (rejoined t t1).
Proof. intros M M1. unfold rejoined. open_moved. apply moved_make; auto. Qed.

Lemma moved_committed s t s1 t1 : moved s t -> moved s1 t1 ->
  Forall2 pending_moved (committed declare s s1) (committed declare t t1).
Proof.
  intros M M1. unfold committed. rewrite (moved_staged _ _ M). destruct (staged declare t); auto.
  pose proof (moved_waiting _ _ M) as W. destruct M as (Ef & _), M1 as (Ef1 & _).
  apply Forall2_filter; auto. intros c c' P. rewrite (pm_on _ _ P), Ef, Ef1. reflexivity.
Qed.

Lemma moved_waits_outside s t : moved s t -> waits_outside s (waiting s) = waits_outside t (waiting t).
Proof. intros M. apply waits_moved; [apply made_moved | apply moved_waiting]; auto. Qed.

Lemma moved_blocked s t : moved s t -> blocked declare s = blocked declare t.
Proof.
  intros M. unfold blocked. rewrite (moved_waits_outside _ _ M). destruct (waits_outside t (waiting t)); auto.
  pose proof (moved_waiting _ _ M) as W. pose proof (next_moved _ _ W) as N.
  destruct (next_item declare (waiting s)), (next_item declare (waiting t)); try contradiction; auto.
  apply first_moved; auto.
Qed.

Lemma moved_next s t : moved s t ->
  match next_item declare (waiting s), next_item declare (waiting t) with
  | Some c, Some c' => pending_moved c c' | None, None => True | _, _ => False end.
Proof. intros M. apply next_moved, moved_waiting; auto. Qed.

Theorem moved_runs : forall s p o s1, run s p o s1 -> forall t, moved s t ->
  exists o' t1, run t p o' t1 /\ outcome_alike o o' /\ moved s1 t1.
Proof.
  intros s p o s1 H t M.
  exact (simulate improve final cells_of rule declare (fun _ => True) (fun q => only_all (rule q))
    moved pending_moved outcome_alike alike_refl alike_exact alike_conflict moved_conflict
    moved_reading moved_told moved_enter moved_restore moved_back moved_undo
    moved_view moved_viewed moved_open moved_opened moved_closed moved_keep moved_kept_inside
    moved_woken moved_waiting moved_still_kept moved_rescope moved_readied moved_staged
    moved_framed moved_rejoined moved_committed moved_blocked moved_waits_outside moved_next
    (fun _ _ _ => I) s p o s1 H (only_all p) t M).
Qed.

(* Choosing, which `simulate` reaches only inside a run. *)

Lemma moved_rounds s q a o s1 : rounds s q a o s1 -> forall t, moved s t -> scope s = scope t ->
  exists o' t1, rounds t q a o' t1 /\ outcome_alike o o' /\ moved s1 t1.
Proof.
  induction 1 as [s q a r s1 H J | s q x v s1 y o s2 H J N Ks _ IH | s q x v s1 y c H J N Kc | s q a t0 s1 H];
    intros t M Sc.
  - destruct (moved_runs _ _ _ _ H _ (moved_opened _ _ (key_of q (scope s)) a M Sc)) as [o1 [t1 [Run1 [RO1 M1]]]].
    rewrite (alike_exact _ _ RO1) in Run1 by discriminate.
    exists (Gives r), t1. split; [rewrite Sc in *; apply rounds_found; auto | split; [apply alike_refl | exact M1]].
  - destruct (moved_runs _ _ _ _ H _ (moved_opened _ _ (key_of q (scope s)) (Some x) M Sc)) as [o1 [t1 [Run1 [RO1 M1]]]].
    rewrite (alike_exact _ _ RO1) in Run1 by discriminate.
    pose proof (moved_kept_inside _ _ _ _ (key_of q (scope s)) M M1) as K. rewrite Ks in K. symmetry in K.
    destruct (IH t M Sc) as [o2 [t2 [Run2 [RO2 M2]]]].
    exists o2, t2. split; [rewrite Sc in *; eapply rounds_again; eauto | auto].
  - destruct (moved_runs _ _ _ _ H _ (moved_opened _ _ (key_of q (scope s)) (Some x) M Sc)) as [o1 [t1 [Run1 [RO1 M1]]]].
    rewrite (alike_exact _ _ RO1) in Run1 by discriminate.
    pose proof (moved_kept_inside _ _ _ _ (key_of q (scope s)) M M1) as K. rewrite Kc in K. symmetry in K.
    exists (Stops (Waits c)), t1. split; [rewrite Sc in *; eapply rounds_unsettled; eauto | split; [apply alike_refl | exact M1]].
  - destruct (moved_runs _ _ _ _ H _ (moved_opened _ _ (key_of q (scope s)) a M Sc)) as [o1 [t1 [Run1 [RO1 M1]]]].
    destruct (alike_stops _ _ RO1) as [t' [-> RO']].
    exists (Stops t'), t1. split; [rewrite Sc in *; apply rounds_stops; auto | auto].
Qed.

Lemma moved_asked s Q o s1 : asked s Q o s1 -> forall t, moved s t ->
  exists o' t1, asked t Q o' t1 /\ outcome_alike o o' /\ moved s1 t1.
Proof.
  intros H t M. pose proof M as (_ & Es & _ & Eo & _).
  destruct H as [s' Q' o0 s10 E | s' q us v r s10 Vs Nf Hr Ks | s' q us v d s10 c Vs Nf Hr Kc
                | s' q us v t0 s10 Vs Nf Hr | s' q us v a Vs Fa | s' q us v Vs Fa | s' q us Vs].
  - destruct (moved_reading _ _ _ _ _ M I E) as [t1 [E1 M1]].
    exists o0, t1. split; [apply asked_here; auto | split; [apply alike_refl | exact M1]].
  - destruct (moved_rounds _ _ _ _ _ Hr (viewed t v) (moved_viewed _ _ v M) eq_refl) as [o1 [t1 [Run1 [RO1 M1]]]].
    rewrite (alike_exact _ _ RO1) in Run1 by discriminate.
    exists (Gives (match r with Ok w => if passes (declare q) w then Ok w else Refused not_passed | _ => r end)),
           (if refused r then undo t (closed t t1) else closed t t1). split.
    { eapply asked_ruled; eauto; [rewrite Es; auto | rewrite Eo; auto |].
      intros Rr. pose proof (moved_kept_inside _ _ _ _ (key_of q v) (moved_viewed _ _ v M) M1) as K. simpl in K.
      rewrite <- K. auto. }
    split; [apply alike_refl |].
    destruct (refused r); [| apply moved_closed; auto].
    rewrite (undo_closed_rounds improve final cells_of rule declare _ _ _ _ _ _ Hr),
            (undo_closed_rounds improve final cells_of rule declare _ _ _ _ _ _ Run1).
    exact (moved_undo _ _ _ _ M (moved_closed _ _ _ _ M M1)).
  - destruct (moved_rounds _ _ _ _ _ Hr (viewed t v) (moved_viewed _ _ v M) eq_refl) as [o1 [t1 [Run1 [RO1 M1]]]].
    rewrite (alike_exact _ _ RO1) in Run1 by discriminate.
    pose proof (moved_kept_inside _ _ _ _ (key_of q v) (moved_viewed _ _ v M) M1) as K. simpl in K. rewrite Kc in K.
    exists (Stops (Waits c)), (undo t (closed t t1)).
    split; [eapply asked_ruled_unsettled; eauto; [rewrite Es; auto | rewrite Eo; auto] |].
    split; [apply alike_refl |].
    rewrite (undo_closed_rounds improve final cells_of rule declare _ _ _ _ _ _ Hr),
            (undo_closed_rounds improve final cells_of rule declare _ _ _ _ _ _ Run1).
    exact (moved_undo _ _ _ _ M (moved_closed _ _ _ _ M M1)).
  - destruct (moved_rounds _ _ _ _ _ Hr (viewed t v) (moved_viewed _ _ v M) eq_refl) as [o1 [t1 [Run1 [RO1 M1]]]].
    destruct (alike_stops _ _ RO1) as [t' [-> RO']].
    exists (Stops t'), (undo t (closed t t1)).
    split; [eapply asked_ruled_stops; eauto; [rewrite Es; auto | rewrite Eo; auto] |].
    split; [exact RO' |].
    rewrite (undo_closed_rounds improve final cells_of rule declare _ _ _ _ _ _ Hr),
            (undo_closed_rounds improve final cells_of rule declare _ _ _ _ _ _ Run1).
    exact (moved_undo _ _ _ _ M (moved_closed _ _ _ _ M M1)).
  - exists (Gives (Ok a)), (with_place t (advance (place t))).
    split; [eapply asked_cycle; [rewrite Es; eauto | rewrite Eo; eauto] |].
    split; [apply alike_refl | apply moved_with_place; [exact M | apply alike_advance, M]].
  - exists (Gives (Refused asks_itself)), (with_place t (advance (place t))).
    split; [eapply asked_cycle_refused; [rewrite Es; eauto | rewrite Eo; eauto] |].
    split; [apply alike_refl | apply moved_with_place; [exact M | apply alike_advance, M]].
  - exists (Gives (Refused no_entry)), (with_place t (advance (place t))).
    split; [apply asked_no_view; rewrite Es; auto |].
    split; [apply alike_refl | apply moved_with_place; [exact M | apply alike_advance, M]].
Qed.

Lemma moved_checked s q us a o s1 : checked s q us a o s1 -> forall t, moved s t ->
  exists o' t1, checked t q us a o' t1 /\ outcome_alike o o' /\ moved s1 t1.
Proof.
  intros H t M.
  destruct H as [s' q' us' a' r s10 Hq G | s' q' us' a' r s10 Hq G | s' q' us' a' f s10 Hq | s' q' us' a' t0 s10 Hq Nw].
  - destruct (moved_asked _ _ _ _ Hq _ M) as [o1 [t1 [A1 [RO1 M1]]]]. rewrite (alike_exact _ _ RO1) in A1 by discriminate.
    exists (Gives (Ok 0)), t1. split; [eapply checked_now; eauto | split; [apply alike_refl | exact M1]].
  - destruct (moved_asked _ _ _ _ Hq _ M) as [o1 [t1 [A1 [RO1 M1]]]]. rewrite (alike_exact _ _ RO1) in A1 by discriminate.
    exists (Stops (Conflict q' a' (place t))), t1. split; [eapply checked_fails; eauto | split; [simpl; auto | exact M1]].
  - destruct (moved_asked _ _ _ _ Hq _ M) as [o1 [t1 [A1 [RO1 M1]]]]. rewrite (alike_exact _ _ RO1) in A1 by discriminate.
    exists (Gives (Ok 0)), (keep (with_place t (advance (place t))) (Pending q' a' (Some f) (scope t) (forces t) (open t) us' (place t))).
    split; [eapply checked_kept; eauto | split; [apply alike_refl | apply moved_keep; auto]].
  - destruct (moved_asked _ _ _ _ Hq _ M) as [o1 [t1 [A1 [RO1 M1]]]].
    destruct (alike_stops _ _ RO1) as [t' [-> RO']].
    exists (Stops t'), t1. split; [| auto]. apply checked_stops; auto.
    intros f e. subst. destruct t0 as [g| |a'' b'' p''].
    + exact (Nw g eq_refl).
    + discriminate (alike_exact _ _ RO' ltac:(discriminate)).
    + destruct (alike_conflict _ _ _ _ RO') as [p' e]. discriminate.
Qed.

Lemma moved_labels s o s1 : labels s o s1 -> forall t, moved s t ->
  exists o' t1, labels t o' t1 /\ outcome_alike o o' /\ moved s1 t1.
Proof.
  induction 1 as [s E | s f B | s c s1 o s2 Wo Nx Hc _ IH | s c t0 s1 Wo Nx Hc]; intros t M.
  - exists (Gives (Ok 0)), t. split; [apply labels_done | split; [apply alike_refl | exact M]].
    pose proof (moved_waiting _ _ M) as W. rewrite E in W. inversion W. reflexivity.
  - exists (Stops (Waits f)), t. split; [apply labels_waits; rewrite <- (moved_blocked _ _ M); auto | split; [apply alike_refl | exact M]].
  - pose proof (moved_next _ _ M) as Nt. rewrite Nx in Nt.
    destruct (next_item declare (waiting t)) as [c'|] eqn:Nx'; [| contradiction].
    destruct (moved_rescope _ _ _ _ M Nt) as [M' [Q [T' [U _]]]].
    destruct (moved_checked _ _ _ _ _ _ Hc _ M') as [o1 [t1 [C1 [RO1 M1]]]].
    rewrite (alike_exact _ _ RO1) in C1 by discriminate.
    destruct (IH _ (moved_back _ _ _ _ M M1)) as [o2 [t2 [L2 [RO2 M2]]]].
    exists o2, t2. split; [eapply labels_next; [rewrite <- (moved_waits_outside _ _ M); eauto | eauto | rewrite Q, T', U; eauto | eauto] | auto].
  - pose proof (moved_next _ _ M) as Nt. rewrite Nx in Nt.
    destruct (next_item declare (waiting t)) as [c'|] eqn:Nx'; [| contradiction].
    destruct (moved_rescope _ _ _ _ M Nt) as [M' [Q [T' [U _]]]].
    destruct (moved_checked _ _ _ _ _ _ Hc _ M') as [o1 [t1 [C1 [RO1 M1]]]].
    destruct (alike_stops _ _ RO1) as [t' [-> RO']].
    exists (Stops t'), (back t t1).
    split; [eapply labels_stops; [rewrite <- (moved_waits_outside _ _ M); eauto | eauto | rewrite Q, T', U; eauto] |].
    split; [exact RO' | apply moved_back; auto].
Qed.

(* A body taken back settles alike: what it waits on outside its frame
   is read alike. *)
Lemma settled_moved s t o o' : moved s t -> outcome_alike o o' -> outcome_alike (settled s o) (settled t o').
Proof.
  intros M A. unfold settled, settles. rewrite (moved_waits_outside _ _ M).
  destruct o as [[v|d]|[f| |a b p]].
  - rewrite (alike_exact _ _ A) by discriminate. apply alike_refl.
  - rewrite (alike_exact _ _ A) by discriminate. apply alike_refl.
  - rewrite (alike_exact _ _ A) by discriminate. apply alike_refl.
  - rewrite (alike_exact _ _ A) by discriminate. apply alike_refl.
  - destruct (alike_conflict _ _ _ _ A) as [p' ->].
    destruct (waits_outside t (waiting t)); [apply alike_refl | exact A].
Qed.

(* A block's try at the conductor's step `k`, and at `k'`: its frame sets
   the checks waiting around it aside, so they may differ too. *)
Theorem block_try_moved q F W W' body o s1 :
  stage_of_key declare q = 0 ->
  tried (rule_state q F [0; k] W) body o s1 ->
  exists o' s1', tried (rule_state q F [0; k'] W') body o' s1' /\ outcome_alike o o' /\
    facts s1' = facts s1 /\ waiting s1 = W /\ waiting s1' = W'.
Proof.
  intros Z H.
  assert (St : forall p V, staged declare (rule_state q F p V) = false)
    by (intros; unfold staged, rule_state; cbn -[stage_of_key]; rewrite Z; reflexivity).
  assert (M : moved (framed (rule_state q F [0; k] W)) (framed (rule_state q F [0; k'] W'))).
  { unfold framed, rule_state. apply moved_make; simpl; auto.
    - exists 1, []. split; reflexivity.
    - right. exists 1, []. split; reflexivity. }
  remember (rule_state q F [0; k] W) as s0 eqn:Es0.
  destruct H as [s' b o0 s10 Sg _ | s' b v s10 o0 s2 Sg Hr Hl | s' b o0 s10 Sg Hr No];
    subst s'; try (rewrite St in Sg; discriminate).
  - destruct (moved_runs _ _ _ _ Hr _ M) as [o1 [t1 [R1 [RO1 M1]]]]. rewrite (alike_exact _ _ RO1) in R1 by discriminate.
    destruct (moved_labels _ _ _ Hl _ M1) as [o2 [t2 [L2 [RO2 M2]]]].
    exists (settled t2 (match o2 with Gives _ => Gives (Ok v) | Stops t' => Stops t' end)), (rejoined (rule_state q F [0; k'] W') t2).
    split; [eapply tried_frame; [apply St | exact R1 | exact L2] |].
    split; [| split; [apply M2 | split; reflexivity]].
    apply settled_moved; [exact M2 |].
    destruct o0 as [r|x].
    + rewrite (alike_exact _ _ RO2) by discriminate. apply alike_refl.
    + destruct (alike_stops _ _ RO2) as [y [-> RO']]. exact RO'.
  - destruct (moved_runs _ _ _ _ Hr _ M) as [o1 [t1 [R1 [RO1 M1]]]].
    exists (settled t1 o1), (rejoined (rule_state q F [0; k'] W') t1).
    split; [apply tried_frame_back; [apply St | exact R1 |] |].
    + intros w e. subst o1. apply (No w). destruct o0 as [r|x].
      * rewrite (alike_exact _ _ RO1) by discriminate. auto.
      * destruct (alike_stops _ _ RO1) as [y [e _]]. discriminate.
    + split; [apply settled_moved; auto | split; [apply M1 | split; reflexivity]].
Qed.

End Places.

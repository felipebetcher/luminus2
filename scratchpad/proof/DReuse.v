(* Reuse with records, over the design.

   A record is a set of items: facts, entries of the scope at a level,
   contexts in force, questions open; with the depth where the answer was
   found. Beside its items a record holds the place and the mark of the
   innermost frame: more than a new cell reads the place (a frame's mark,
   settling through `made_since`, which kept check is which, the place a
   conflict names), so no record leaves it out. A program whose every
   reading and tell is at an item of the record (an entry at a level the
   answer opened itself needs none) gives the same outcome on every state
   that agrees with the record. A guard is a `Final` read in its rule's
   program, so the record holds what it sees as a fact. Every tell is of
   a fact of the record, so the facts outside it stay as the run found
   them; the simulation carries that (`related`). Which items a record
   must hold, and that no fewer will do, is `record_is_forced` and
   `cutoff_is_forced`; that one check reads each,
   `check_reads_every_item`. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore DSimulate DNeeded DCutoff.
Import ListNotations.

Inductive item := IFact (f : nat) | IEntry (level : nat) | IForce (slot : nat) | IOpen (q : nat).

Section Reuse.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
Variable record : item -> Prop.
Variable depth0 : nat.

Definition level_read l := depth0 <= l \/ record (IEntry l).

Definition recorded (st : step) : Prop :=
  match st with
  | SAsk (AtLeast f _) | SAsk (Final f) | STell f _ => record (IFact (fact_code f))
  | SAsk (TypeAt l) | SAsk (ValueAt l) | SAsk (KnownAt l) | SPut (Refine l _) => level_read l
  | SAsk (InForce c) => record (IForce c)
  | SAsk (Ruled q us) | SCheck q us => record (IOpen q) /\ Forall level_read us
  | _ => True
  end.

Definition inforce_of (x : list (nat * option nat)) c := match find x c with Some o => o | None => None end.

Definition scope_agrees (a b : list binding) :=
  length a = length b /\ forall l, level_read l -> nth_error a l = nth_error b l.

Definition pending_agrees (c c' : pending) :=
  of_question c = of_question c' /\ told_answer c = told_answer c' /\ on c = on c' /\
  scope_agrees (at_scope c) (at_scope c') /\
  (forall k, record (IForce k) -> inforce_of (at_forces c) k = inforce_of (at_forces c') k) /\
  at_open c = at_open c' /\ of_uses c = of_uses c' /\ Forall level_read (of_uses c) /\
  at_place c = at_place c'.

Definition agrees (s t : state) :=
  (forall f, record (IFact f) -> find (facts s) f = find (facts t) f) /\
  place s = place t /\ mark s = mark t /\ scope_agrees (scope s) (scope t) /\
  (forall c, record (IForce c) -> inforce_of (forces s) c = inforce_of (forces t) c) /\
  open s = open t /\
  Forall2 pending_agrees (waiting s) (waiting t).

(* Two states that agree, whose facts outside the record are those of
   `s0` and `t0`. *)
Definition unrecorded_kept (s0 t0 a b : state) :=
  forall f, ~ record (IFact f) -> find (facts a) f = find (facts s0) f /\ find (facts b) f = find (facts t0) f.
Definition related (s0 t0 a b : state) := agrees a b /\ unrecorded_kept s0 t0 a b.

Lemma unrecorded_from s0 t0 a b a1 b1 :
  unrecorded_kept s0 t0 a b -> facts a1 = facts a -> facts b1 = facts b -> unrecorded_kept s0 t0 a1 b1.
Proof. intros U Ea Eb f N. rewrite Ea, Eb. apply U, N. Qed.

Lemma pending_parts c c' : pending_agrees c c' ->
  on c = on c' /\ at_place c = at_place c' /\ item_stage declare c = item_stage declare c' /\ at_open c = at_open c'.
Proof. intros [Q [_ [O [_ [_ [Oc [_ [_ Pl]]]]]]]]. unfold item_stage. rewrite Q. auto. Qed.

(* What reads a kept check through its fact, question and place reads
   agreeing checks alike. *)
Lemma agrees_filter_by (g g' : pending -> bool) l m :
  (forall c c', pending_agrees c c' -> g c = g' c') -> Forall2 pending_agrees l m ->
  Forall2 pending_agrees (filter g l) (filter g' m).
Proof.
  intros G. induction 1 as [|c c' l m P _ IH]; simpl; auto. rewrite (G _ _ P). destruct (g' c'); auto.
Qed.

Lemma agrees_remove c c' l m :
  pending_agrees c c' -> Forall2 pending_agrees l m -> Forall2 pending_agrees (remove_one c l) (remove_one c' m).
Proof.
  intros Pc. induction 1 as [|a a' l m P F IH]; simpl; auto.
  destruct (pending_parts _ _ P) as [_ [Pl _]], (pending_parts _ _ Pc) as [_ [Pl' _]].
  unfold same_check. rewrite Pl, Pl'. destruct (same_path _ _); auto.
Qed.

Lemma still_kept_agrees s t c c' : Forall2 pending_agrees (waiting s) (waiting t) -> pending_agrees c c' ->
  still_kept s c = still_kept t c'.
Proof.
  intros W Pc. unfold still_kept. destruct (pending_parts _ _ Pc) as [O [Pl _]].
  generalize dependent (waiting t). generalize (waiting s). intros l m W.
  induction W as [|a a' l m P _ IH]; simpl; auto. destruct (pending_parts _ _ P) as [O' [Pl' _]].
  unfold same_check in *. rewrite O, Pl, O', Pl' in *. f_equal. exact IH.
Qed.

Lemma next_item_agrees l m : Forall2 pending_agrees l m ->
  match next_item declare l, next_item declare m with
  | Some c, Some c' => pending_agrees c c' | None, None => True | _, _ => False end.
Proof.
  induction 1 as [|c c' l m P _ IH]; simpl; auto. destruct (pending_parts _ _ P) as [O [Pl [St _]]]. rewrite O.
  destruct (on c'); [exact IH |].
  destruct (next_item declare l) as [d|], (next_item declare m) as [d'|]; try contradiction; auto.
  destruct (pending_parts _ _ IH) as [_ [Pd [Sd _]]]. unfold before. rewrite St, Sd, Pl, Pd.
  destruct (_ || _)%bool; auto.
Qed.

Lemma waits_outside_agrees s t l m : (forall f, made_inside s f = made_inside t f) -> Forall2 pending_agrees l m ->
  waits_outside s l = waits_outside t m.
Proof.
  intros Mi. induction 1 as [|c c' l m P _ IH]; simpl; auto. destruct (pending_parts _ _ P) as [O _]. rewrite O.
  destruct (on c'); [rewrite Mi, IH |]; auto.
Qed.

Lemma first_wait_agrees l m : Forall2 pending_agrees l m -> first_wait l = first_wait m.
Proof.
  induction 1 as [|c c' l m P _ IH]; simpl; auto. destruct (pending_parts _ _ P) as [O _]. rewrite O.
  destruct (on c'); auto.
Qed.

Lemma find_after_tell s f v s1 f' :
  tell_fact improve s f v = Some s1 -> f' <> f -> find (facts s1) f' = find (facts s) f'.
Proof.
  unfold tell_fact. intros e N.
  destruct (find (facts s) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|];
    inversion e; subst; simpl; auto; apply Nat.eqb_neq in N; rewrite N; auto.
Qed.

Lemma nth_set_here {A} (l : list A) i x y : nth_error l i = Some x -> nth_error (set_nth l i y) i = Some y.
Proof. revert i. induction l; intros [|i] e; simpl in *; try discriminate; auto. Qed.

(* A question names the same view on two scopes that agree at the levels
   it uses. *)
Lemma view_agrees a b us : (forall l, In l us -> nth_error a l = nth_error b l) -> view_of a us = view_of b us.
Proof.
  induction us as [|l us IH]; simpl; intros E; auto.
  rewrite (E l (or_introl eq_refl)), IH; auto.
Qed.

Hypothesis frame_recorded : forall q, record (IOpen q).

Ltac ag := split; [|split; [|split; [|split; [|split; [|split]]]]].
Ltac keeps U := eapply unrecorded_from; [exact U | reflexivity | reflexivity].

(* What a simulation over the record asks of each step, shown once for
   `simulate` and `simulate_found` alike. *)
Section Related.
Variables s0 t0 : state.
Local Abbreviation R := (related s0 t0).

Lemma related_start : agrees s0 t0 -> R s0 t0.
Proof. intros A. split; [exact A | intros f _; split; reflexivity]. Qed.

Lemma related_conflict s t a b : R s t -> Stops (Conflict a b (place s)) = Stops (Conflict a b (place t)).
Proof. intros [[_ [Fp _]] _]. rewrite Fp. reflexivity. Qed.

Lemma related_reading s t q o s1 :
  R s t -> recorded (SAsk q) -> reading improve final s q = Some (o, s1) ->
  exists t1, reading improve final t q = Some (o, t1) /\ R s1 t1.
Proof.
  intros A P e. pose proof A as [[Ff [Fp [Fm [[Fl Fs] [Fx [Fo Fw]]]]]] U].
  destruct q; simpl in e; try discriminate; inversion e; subst; clear e; simpl in P.
  - exists t. simpl. rewrite (Ff (fact_code f) P). auto.
  - exists t. simpl. rewrite (Ff (fact_code f) P). auto.
  - exists t. simpl. rewrite Fl. auto.
  - exists t. simpl. unfold entry. rewrite (Fs level P). auto.
  - exists t. simpl. unfold entry. rewrite (Fs level P). auto.
  - exists t. simpl. unfold entry. rewrite (Fs level P). auto.
  - exists t. simpl. specialize (Fx slot P). unfold inforce_of in Fx.
    split; auto. f_equal. f_equal. f_equal. f_equal.
    repeat match goal with |- context [find (forces ?x) slot] => destruct (find (forces x) slot) as [[]|] end;
      simpl in *; subst; congruence.
  - exists (with_place t (advance (place t))). simpl. unfold maker. rewrite Fp, Fo. split; auto.
    split; [| keeps U]. unfold agrees, with_place; simpl. ag; auto; try congruence. exact (conj Fl Fs).
Qed.

Lemma related_told s t f v :
  R s t -> recorded (STell f v) ->
  match told improve cells_of s f v, told improve cells_of t f v with
  | Some s1, Some t1 => R s1 t1 | None, None => True | _, _ => False end.
Proof.
  intros [Ag U] P. pose proof Ag as [Ff [Fp [Fm [Fsc [Fx [Fo Fw]]]]]]. simpl in P.
  assert (M : made_inside s f = made_inside t f) by (unfold made_inside, maker; rewrite Fm, Fo; reflexivity).
  unfold told. rewrite M. destruct (made_inside t f && holds_no_hole cells_of f v)%bool; [| exact I].
  set (k := fact_code f) in *. pose proof (Ff k P) as E.
  destruct (tell_fact improve s k v) as [s1|] eqn:ea, (tell_fact improve t k v) as [t1|] eqn:eb; auto.
  - destruct (tell_frame improve s k v s1 ea) as [[x1 [x2 [x3 x5]]] [x4 x6]],
      (tell_frame improve t k v t1 eb) as [[y1 [y2 [y3 y5]]] [y4 y6]].
    split.
    + unfold agrees. ag.
      * intros f' R'. destruct (Nat.eq_dec f' k); [subst |].
        -- revert ea eb. unfold tell_fact. rewrite E. intros ea eb.
           destruct (find (facts t) k) as [w|]; [destruct (improve k w v) as [u|]; [destruct (Nat.eqb u w)|]|];
             inversion ea; inversion eb; subst; simpl; rewrite ?Nat.eqb_refl; try congruence; auto.
        -- rewrite (find_after_tell _ _ _ _ _ ea), (find_after_tell _ _ _ _ _ eb); auto.
      * rewrite x6, y6. exact Fp.
      * rewrite x5, y5. exact Fm.
      * rewrite x1, y1. exact Fsc.
      * intros c R'. unfold inforce_of. rewrite x2, y2. apply Fx. auto.
      * rewrite x3, y3. exact Fo.
      * rewrite x4, y4. exact Fw.
    + intros f' N. assert (f' <> k) by (intros e; subst; contradiction).
      rewrite (find_after_tell _ _ _ _ _ ea), (find_after_tell _ _ _ _ _ eb) by auto. apply U, N.
  - revert ea eb. unfold tell_fact. rewrite E. intros ea eb.
    destruct (find (facts t) k) as [w|]; [destruct (improve k w v) as [u|]; [destruct (Nat.eqb u w)|]|]; congruence.
  - revert ea eb. unfold tell_fact. rewrite E. intros ea eb.
    destruct (find (facts t) k) as [w|]; [destruct (improve k w v) as [u|]; [destruct (Nat.eqb u w)|]|]; congruence.
Qed.

Lemma related_enter s t p :
  R s t -> recorded (SPut p) ->
  match enter p s, enter p t with Some s1, Some t1 => R s1 t1 | None, None => True | _, _ => False end.
Proof.
  intros [Ag U] P. pose proof Ag as [Ff [Fp [Fm [[Fl Fs] [Fx [Fo Fw]]]]]].
  destruct p; simpl in *.
  - split; [| keeps U]. unfold agrees, with_scope; simpl. ag; auto.
    unfold scope_agrees. rewrite !length_app. simpl. split; [lia |].
    intros l R'. destruct (Nat.lt_ge_cases l (length (scope s))).
    + rewrite !nth_error_app1 by lia. auto.
    + rewrite !nth_error_app2 by lia. rewrite Fl. auto.
  - split; [| keeps U]. unfold agrees, with_scope; simpl. ag; auto.
    unfold scope_agrees. rewrite !length_app. simpl. split; [lia |].
    intros l R'. destruct (Nat.lt_ge_cases l (length (scope s))).
    + rewrite !nth_error_app1 by lia. auto.
    + rewrite !nth_error_app2 by lia. rewrite Fl. auto.
  - pose proof (Fs level P) as Eb. rewrite <- Eb. destruct (nth_error (scope s) level) as [[t' d []]|] eqn:n; auto.
    split; [| keeps U]. unfold agrees, with_scope; simpl. ag; auto.
    unfold scope_agrees. rewrite !length_set_nth. split; [auto |].
    intros l R'. destruct (Nat.eq_dec l level); [subst |].
    + rewrite (nth_set_here _ _ _ _ n), (nth_set_here _ _ (Binding t' d None)); auto; congruence.
    + rewrite !nth_set_other by auto. auto.
  - split; [| keeps U]. unfold agrees; simpl. ag; auto.
    + exact (conj Fl Fs).
    + intros c R'. unfold inforce_of. simpl. destruct (Nat.eqb c slot); auto. apply Fx. auto.
Qed.

Ltac rd H := let Ff := fresh "Ff" in let Fp := fresh "Fp" in let Fm := fresh "Fm" in let Fsc := fresh "Fsc" in
  let Fx := fresh "Fx" in let Fo := fresh "Fo" in let Fw := fresh "Fw" in let U := fresh "U" in
  destruct H as [[Ff [Fp [Fm [Fsc [Fx [Fo Fw]]]]]] U].

Lemma related_restore s t s1 t1 : R s t -> R s1 t1 -> R (restore s s1) (restore t t1).
Proof. intros A A1. rd A. rd A1. split; [| keeps U0]. unfold restore, agrees; simpl. ag; auto. Qed.

Lemma related_back s t s1 t1 : R s t -> R s1 t1 -> R (back s s1) (back t t1).
Proof. intros A A1. rd A. rd A1. split; [| keeps U0]. unfold back, agrees; simpl. ag; auto. Qed.

Lemma related_undo s t s1 t1 : R s t -> R s1 t1 -> R (with_place s (place s1)) (with_place t (place t1)).
Proof. intros A A1. rd A. rd A1. split; [| keeps U]. unfold with_place, agrees; simpl. ag; auto. Qed.

Lemma related_view s t q us : R s t -> recorded (SAsk (Ruled q us)) -> view_of (scope s) us = view_of (scope t) us.
Proof.
  intros [[_ [_ [_ [[Fl Fs] _]]]] _] [_ L]. apply view_agrees. rewrite Forall_forall in L.
  intros l I. apply Fs, L, I.
Qed.

Lemma related_viewed s t v : R s t -> R (viewed s v) (viewed t v).
Proof.
  intros A. rd A. split; [| keeps U]. unfold viewed, agrees; simpl. ag; auto. exact (conj eq_refl (fun _ _ => eq_refl)).
Qed.

Lemma related_open s t q us v : R s t -> recorded (SAsk (Ruled q us)) -> view_of (scope s) us = Some v ->
  find (open s) (key_of q v) = find (open t) (key_of q v).
Proof. intros A _ _. rd A. rewrite Fo. reflexivity. Qed.

Lemma related_opened s t k a : R s t -> scope s = scope t -> R (opened k a s) (opened k a t).
Proof. intros A _. rd A. split; [| keeps U]. unfold opened, agrees; simpl. ag; auto; congruence. Qed.

Lemma related_closed s t s1 t1 : R s t -> R s1 t1 -> R (closed s s1) (closed t t1).
Proof. intros A A1. rd A. rd A1. split; [| keeps U0]. unfold closed, agrees; simpl. ag; auto; congruence. Qed.

Lemma related_keep s t q us a f :
  R s t -> recorded (SCheck q us) ->
  R (keep (with_place s (advance (place s))) (Pending q a f (scope s) (forces s) (open s) us (place s)))
    (keep (with_place t (advance (place t))) (Pending q a f (scope t) (forces t) (open t) us (place t))).
Proof.
  intros A [_ L]. rd A. split; [| keeps U]. unfold keep, with_place, agrees; simpl. ag; auto; try congruence.
  constructor; auto. unfold pending_agrees; simpl. repeat split; auto; apply Fsc.
Qed.

Lemma related_kept_inside s t s1 t1 k : R s t -> R s1 t1 ->
  kept_inside (0 :: place s) k (open s) (waiting s1) = kept_inside (0 :: place t) k (open t) (waiting t1).
Proof.
  intros A A1. rd A. rd A1. rewrite Fp, Fo. apply kept_inside_alike with (P := pending_agrees); auto.
  intros c c' Pc. destruct (pending_parts _ _ Pc) as [On [_ [_ Oc]]]. auto.
Qed.

Lemma related_woken s t f : R s t -> Forall2 pending_agrees (woken s f) (woken t f).
Proof.
  intros A. rd A. unfold woken. apply agrees_filter_by; auto.
  intros c c' Pc. destruct (pending_parts _ _ Pc) as [On _]. rewrite On. reflexivity.
Qed.

Lemma related_waiting s t : R s t -> Forall2 pending_agrees (waiting s) (waiting t).
Proof. intros A. rd A. exact Fw. Qed.

Lemma related_still_kept s t c c' : R s t -> pending_agrees c c' -> still_kept s c = still_kept t c'.
Proof. intros A Pc. rd A. apply still_kept_agrees; auto. Qed.

Lemma related_rescope s t c c' : R s t -> pending_agrees c c' ->
  R (rescope s c) (rescope t c') /\ of_question c' = of_question c /\ told_answer c' = told_answer c /\
  of_uses c' = of_uses c /\ recorded (SCheck (of_question c) (of_uses c)).
Proof.
  intros A P'. rd A. pose proof P' as [Q [T [On [Sc [Fo' [Oc [Uc [Lc Pl]]]]]]]].
  split; [| split; [auto | split; [auto | split; [auto | split; [apply frame_recorded | exact Lc]]]]].
  split; [| keeps U]. unfold rescope, agrees; simpl. ag; auto. apply agrees_remove; auto.
Qed.

Lemma related_readied s t c c' : R s t -> pending_agrees c c' -> R (readied s c) (readied t c').
Proof.
  intros A P'. rd A. pose proof P' as [Q [T [On [Sc [Fo' [Oc [Uc [Lc Pl]]]]]]]].
  split; [| keeps U]. unfold readied, agrees; simpl. ag; auto. constructor; [| apply agrees_remove; auto].
  exact (conj Q (conj T (conj eq_refl (conj Sc (conj Fo' (conj Oc (conj Uc (conj Lc Pl)))))))).
Qed.

Lemma related_staged s t : R s t -> staged declare s = staged declare t.
Proof. intros A. rd A. unfold staged. rewrite Fo. reflexivity. Qed.

Lemma related_framed s t : R s t -> R (framed s) (framed t).
Proof. intros A. rd A. split; [| keeps U]. unfold framed, agrees; simpl. ag; auto; congruence. Qed.

Lemma related_rejoined s t s1 t1 : R s t -> R s1 t1 -> R (rejoined s s1) (rejoined t t1).
Proof. intros A A1. rd A. rd A1. split; [| keeps U0]. unfold rejoined, agrees; simpl. ag; auto. Qed.

(* A frame wakes alike: a fact the record holds has one answer in both
   before and after, and one it does not hold has not changed in
   either. *)
Lemma related_committed s t s1 t1 : R s t -> R s1 t1 ->
  Forall2 pending_agrees (committed declare s s1) (committed declare t t1).
Proof.
  intros A A1. pose proof (related_staged _ _ A) as St. rd A. rd A1. unfold committed. rewrite St.
  destruct (staged declare t); [constructor |]. apply agrees_filter_by; auto.
  intros c c' Pc. destruct (pending_parts _ _ Pc) as [On _]. rewrite <- On.
  destruct (on c) as [f|]; [| reflexivity].
  match goal with |- ?x = ?y => destruct (Bool.bool_dec x y) as [e|N]; [exact e | exfalso] end.
  assert (D : ~ ~ (record (IFact f) \/ ~ record (IFact f))) by tauto.
  apply D. intros [Hr|Hn]; apply N.
  - rewrite (Ff f Hr), (Ff0 f Hr). reflexivity.
  - destruct (U f Hn) as [Ua Ub], (U0 f Hn) as [Ua' Ub']. rewrite Ua, Ub, Ua', Ub', !Nat.eqb_refl. reflexivity.
Qed.

Lemma related_made_inside s t : R s t -> forall f, made_inside s f = made_inside t f.
Proof. intros A f. rd A. unfold made_inside, maker. rewrite Fo, Fm. reflexivity. Qed.

Lemma related_waits_outside s t : R s t -> waits_outside s (waiting s) = waits_outside t (waiting t).
Proof. intros A. pose proof (related_made_inside _ _ A) as M. rd A. apply waits_outside_agrees; auto. Qed.

Lemma related_next s t : R s t ->
  match next_item declare (waiting s), next_item declare (waiting t) with
  | Some c, Some c' => pending_agrees c c' | None, None => True | _, _ => False end.
Proof. intros A. rd A. apply next_item_agrees. exact Fw. Qed.

Lemma related_blocked s t : R s t -> blocked declare s = blocked declare t.
Proof.
  intros A. pose proof (related_waits_outside _ _ A) as Wo. pose proof (related_next _ _ A) as Nx. rd A.
  unfold blocked. rewrite Wo, (first_wait_agrees _ _ Fw).
  destruct (next_item declare (waiting s)), (next_item declare (waiting t)); try contradiction; auto.
Qed.

End Related.

Ltac shared s t :=
  first
  [ exact (related_conflict s t) | exact (related_reading s t) | exact (related_told s t)
  | exact (related_enter s t) | exact (related_restore s t) | exact (related_back s t)
  | exact (related_undo s t) | exact (related_view s t) | exact (related_viewed s t)
  | exact (related_open s t) | exact (related_opened s t) | exact (related_closed s t)
  | exact (related_keep s t) | exact (related_kept_inside s t) | exact (related_woken s t)
  | exact (related_waiting s t) | exact (related_still_kept s t) | exact (related_rescope s t)
  | exact (related_readied s t) | exact (related_staged s t) | exact (related_framed s t)
  | exact (related_rejoined s t) | exact (related_committed s t) | exact (related_blocked s t)
  | exact (related_waits_outside s t) | exact (related_next s t)
  | exact (fun q us (P : recorded (SCheck q us)) => P)
  | solve [intros; subst; eauto] ].

Theorem reuse_is_sound s p o s1 t :
  (forall q, only recorded (rule q)) -> only recorded p ->
  agrees s t -> run improve final cells_of rule declare s p o s1 -> exists t1, run improve final cells_of rule declare t p o t1.
Proof.
  intros Ru O A H.
  destruct (simulate improve final cells_of rule declare recorded Ru (related s t) pending_agrees eq)
    with (s := s) (p := p) (o := o) (s1 := s1) (t := t) as [o' [t1 [H1 [E _]]]];
    try solve [shared s t | auto | apply related_start; auto].
  all: subst; eauto.
Qed.

(* The record with cutoff: the program's own steps read only items of the
   record, and each question it asks is found again, giving what it gave
   and leaving states that agree, with the facts outside the record as
   they were before it. Nothing is asked of what the inner rules read. *)
Theorem cutoff_is_sound s p o s1 t :
  (forall a b q us o a1, agrees a b -> asked improve final cells_of rule declare a (Ruled q us) o a1 ->
     exists b1, asked improve final cells_of rule declare b (Ruled q us) o b1 /\ related a b a1 b1) ->
  only recorded p ->
  agrees s t -> run improve final cells_of rule declare s p o s1 -> exists t1, run improve final cells_of rule declare t p o t1.
Proof.
  intros Found O A H.
  assert (Again : forall a b q us o0 a1, related s t a b -> recorded (SAsk (Ruled q us)) ->
    asked improve final cells_of rule declare a (Ruled q us) o0 a1 ->
    exists o' b1, asked improve final cells_of rule declare b (Ruled q us) o' b1 /\ o0 = o' /\ related s t a1 b1).
  { intros a b q us o0 a1 [Ag U] _ Ha. destruct (Found a b q us o0 a1 Ag Ha) as [b1 [Hb [Ag1 U1]]].
    exists o0, b1. split; [exact Hb | split; [reflexivity | split; [exact Ag1 |]]].
    intros f N. destruct (U f N), (U1 f N). split; congruence. }
  destruct (simulate_found improve final cells_of rule declare recorded (related s t) pending_agrees eq)
    with (s := s) (p := p) (o := o) (s1 := s1) (t := t) as [o' [t1 [H1 [E _]]]];
    try solve [exact Again | shared s t | auto | apply related_start; auto].
  all: subst; eauto.
Qed.

(* A record that holds a fact its run told does not agree with the store
   that run left, where the tell changed that fact: a sound memory runs
   the question again. So a second ask that would tell a told-once fact
   another value refuses, with memory as without. *)
Theorem memory_asks_again s s1 k :
  record (IFact k) -> find (facts s1) k <> find (facts s) k -> ~ agrees s s1.
Proof. intros R N [Ff _]. apply N. symmetry. apply Ff. exact R. Qed.
End Reuse.

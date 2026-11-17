(* Reuse: what an answer read is what it depends on.

   A record is a set of items of the state where the answer was found: a
   fact, an entry of the scope at a level, a context in force, the count
   of cells, whether a question is open. `within` runs a program under a
   record: each look and each edit that reads must be at an item of it.
   An entry at a level the answer's own extent opened needs no item: the
   answer opened it itself. The depth where the answer was found is kept
   with it, as the engine compares it where an answer bound a variable.

   - `reuse_is_sound`: a run under a record gives the same answer on every
     state that agrees with it on the record's items. So an answer is
     given again wherever what it read gives the same; memory changes no
     answer.
   - `record_is_minimal`: for every kind of item, a state that differs at
     that item alone changes the answer of some rule that reads only it.
     So no record that leaves out an item read is sound.
   - Two rules of recording, as the engine had them, are refuted with a
     counterexample each: `failed_reads_dropped_is_unsound` (a failed
     attempt's reads taken back with its writes) and
     `unknown_unrecorded_is_unsound` (a variable found not known left out
     of the record). Two more: `depth_unrecorded_is_unsound` (a level
     looked at past the depth, recorded nowhere) and
     `refused_tell_is_a_read` (a tell whose join may refuse reads the
     fact).

   The facts told here join by a semilattice, so a tell never refuses and
   reads nothing; `refused_tell_is_a_read` is the case where it may. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Model Coverage Guarantees.
Import ListNotations.

Inductive item := IEntry (level : nat) | IForce (slot : nat) | ICells | IOpen (q : nat) | IFact (f : nat).

Section Reuse.
Variable j : nat -> nat -> nat.
Local Abbreviation join := (Guarantees.join j).
Variable rule : nat -> prog.
(* The record, and the depth where the answer was found. *)
Variable record : item -> Prop.
Variable depth0 : nat.
(* How the engine records: a failed attempt's reads kept, and a variable
   found not known recorded. Both true is the rule proved sound. *)
Variable keep_failed keep_unknown : bool.

Definition level_read (l : nat) := depth0 <= l \/ record (IEntry l).

Definition entry_unknown (s : state) (l : nat) :=
  match nth_error (scope s) l with Some b => known b = None | None => False end.

Definition looked (s : state) (q : question) : Prop :=
  match q with
  | Fact f => record (IFact f)
  | Ruled q => record (IOpen q)
  | Depth => True
  | TypeAt l | ValueAt l => level_read l
  | KnownAt l => level_read l \/ (keep_unknown = false /\ entry_unknown s l)
  | InForce c => record (IForce c)
  | NewCell => record ICells
  end.

Definition put_read (p : put) : Prop :=
  match p with Refine l _ => level_read l | _ => True end.

Inductive within : state -> prog -> result -> state -> Prop :=
  | within_ret s r : within s (Ret r) r s
  | within_ask s q k r s1 r2 s2 :
      asked_within s q r s1 -> within s1 (k r) r2 s2 -> within s (Ask q k) r2 s2
  | within_tell s f v k s1 r2 s2 :
      tell_fact join s f v = Some s1 -> within s1 (k (Ok 0)) r2 s2 -> within s (Tell f v k) r2 s2
  | within_put s p body k s0 r s1 r2 s2 :
      put_read p -> enter p s = Some s0 -> within s0 body r s1 -> within (restore s s1) (k r) r2 s2 ->
      within s (Put p body k) r2 s2
  | within_put_refused s p body k r2 s2 :
      put_read p -> enter p s = None -> within s (k Wrong) r2 s2 -> within s (Put p body k) r2 s2
  | within_attempt s body k r s1 r2 s2 :
      within s body r s1 -> within (settle s s1 r) (k r) r2 s2 -> within s (Attempt body k) r2 s2
  | within_attempt_unread s body k r s1 r2 s2 :
      keep_failed = false -> ok r = false -> run join rule s body r s1 ->
      within (settle s s1 r) (k r) r2 s2 -> within s (Attempt body k) r2 s2
with asked_within : state -> question -> result -> state -> Prop :=
  | asked_within_here s q r s1 : looked s q -> reading s q = Some (r, s1) -> asked_within s q r s1
  | asked_within_ruled s q r s1 :
      record (IOpen q) -> ~ In q (open s) -> within (opened q s) (rule q) r s1 ->
      asked_within s (Ruled q) r (settle s (closed s s1) r)
  | asked_within_cycle s q : record (IOpen q) -> In q (open s) -> asked_within s (Ruled q) Wrong s.

Scheme within_mut := Induction for within Sort Prop
  with asked_within_mut := Induction for asked_within Sort Prop.

(* A run under a record is a run. *)
Theorem within_is_run :
  forall s p r s1, within s p r s1 -> run join rule s p r s1.
Proof.
  apply (within_mut (fun s p r s1 _ => run join rule s p r s1) (fun s q r s1 _ => asked join rule s q r s1));
    intros.
  - constructor.
  - eapply run_ask; eauto.
  - eapply run_tell; eauto.
  - eapply run_put; eauto.
  - eapply run_put_refused; eauto.
  - eapply run_attempt; eauto.
  - eapply run_attempt; eauto.
  - apply asked_here; auto.
  - apply asked_ruled; auto.
  - apply asked_cycle; auto.
Qed.

(* Two states that agree on the record, with the answer's own extent the
   same in both. *)
Definition agrees (a b : state) : Prop :=
  (forall f, record (IFact f) -> find (facts a) f = find (facts b) f) /\
  (record ICells -> cells a = cells b) /\
  depth0 <= length (scope a) /\ length (scope a) = length (scope b) /\
  (forall l, level_read l -> nth_error (scope a) l = nth_error (scope b) l) /\
  (forall c, record (IForce c) -> inforce a c = inforce b c) /\
  (forall q, record (IOpen q) -> (In q (open a) <-> In q (open b))).

Lemma tell_agrees a b f v :
  agrees a b -> exists a1 b1, tell_fact join a f v = Some a1 /\ tell_fact join b f v = Some b1 /\ agrees a1 b1.
Proof.
  intros [Ff [Fc [Fd [Fl [Fs [Fx Fo]]]]]].
  destruct (tell_find j a f v 0) as [a1 [ea _]], (tell_find j b f v 0) as [b1 [eb _]].
  exists a1, b1. split; [auto | split; [auto |]].
  destruct (tell_frame _ _ _ _ _ ea) as [ac [as_ [ax ao]]], (tell_frame _ _ _ _ _ eb) as [bc [bs [bx bo]]].
  unfold agrees, inforce in *. rewrite ac, as_, ax, ao, bc, bs, bx, bo.
  split; [| repeat split; auto].
  intros f' R. destruct (tell_find j a f v f') as [a' [ea' Ea]], (tell_find j b f v f') as [b' [eb' Eb]].
  rewrite ea in ea'; rewrite eb in eb'. inversion ea'; inversion eb'; subst. rewrite Ea, Eb.
  destruct (Nat.eqb f' f) eqn:x; [apply Nat.eqb_eq in x; subst; rewrite Ff | apply Ff]; auto.
  all: apply Fo; auto.
Qed.

Lemma nth_set {A} (l : list A) i x i' :
  nth_error (set_nth l i x) i' = if Nat.eqb i' i then (if i <? length l then Some x else None) else nth_error l i'.
Proof.
  revert i i'. induction l as [|y l IH]; intros [|i] [|i']; simpl; auto;
    try (destruct (Nat.eqb _ _); auto; fail).
  all: rewrite IH; destruct (Nat.eqb i' i); auto.
Qed.

Lemma agrees_scope a b x y :
  agrees a b -> depth0 <= length x -> length x = length y ->
  (forall l, level_read l -> nth_error x l = nth_error y l) -> agrees (with_scope a x) (with_scope b y).
Proof. intros [Ff [Fc [Fd [Fl [Fs [Fx Fo]]]]]] ? ? ?. unfold agrees, inforce in *; simpl. auto 8. Qed.

Lemma agrees_forces a b x y :
  agrees a b -> (forall c, record (IForce c) -> inforce (with_forces a x) c = inforce (with_forces b y) c) ->
  agrees (with_forces a x) (with_forces b y).
Proof. intros [Ff [Fc [Fd [Fl [Fs [Fx Fo]]]]]] ?. unfold agrees in *; simpl. auto 8. Qed.

Lemma push_agrees a b x :
  agrees a b -> agrees (with_scope a (scope a ++ [x])) (with_scope b (scope b ++ [x])).
Proof.
  intros A. pose proof A as [Ff [Fc [Fd [Fl [Fs [Fx Fo]]]]]]. apply agrees_scope; auto; rewrite ?length_app; try lia.
  intros l R. destruct (Nat.lt_ge_cases l (length (scope a))).
  - rewrite !nth_error_app1 by lia. auto.
  - rewrite !nth_error_app2 by lia. rewrite Fl. auto.
Qed.

Lemma enter_agrees a b p :
  agrees a b -> put_read p ->
  match enter p a, enter p b with
  | Some a1, Some b1 => agrees a1 b1 | None, None => True | _, _ => False end.
Proof.
  intros A P. pose proof A as [Ff [Fc [Fd [Fl [Fs [Fx Fo]]]]]]. destruct p; simpl in *.
  - apply push_agrees; auto.
  - apply push_agrees; auto.
  - rewrite <- (Fs level P). destruct (nth_error (scope a) level) as [[t d []]|] eqn:n; auto.
    apply agrees_scope; [auto | rewrite length_set_nth; auto | rewrite !length_set_nth; auto |].
    intros l R. rewrite !nth_set, Fl. destruct (Nat.eqb l level); auto.
  - apply agrees_forces; auto. intros c R. unfold inforce. simpl. destruct (Nat.eqb c slot); auto. apply Fx. auto.
Qed.

Lemma inforce_code s c :
  match find (forces s) c with Some o => code o | None => 0 end = code (inforce s c).
Proof. unfold inforce. destruct (find (forces s) c); auto. Qed.

Lemma reading_agrees a b q r a1 :
  keep_unknown = true -> agrees a b -> looked a q -> reading a q = Some (r, a1) ->
  exists b1, reading b q = Some (r, b1) /\ agrees a1 b1.
Proof.
  intros U A L e. pose proof A as [Ff [Fc [Fd [Fl [Fs [Fx Fo]]]]]].
  destruct q; simpl in L, e; try discriminate; inversion e; subst; clear e.
  - exists b. simpl. rewrite Ff; auto.
  - exists b. simpl. rewrite Fl. auto.
  - exists b. unfold entry_reading. simpl. rewrite Fs; auto.
  - exists b. unfold entry_reading. simpl. rewrite Fs; auto.
  - exists b. unfold entry_reading. simpl. rewrite Fs; auto. destruct L as [L|[L _]]; [auto | congruence].
  - exists b. simpl. rewrite !inforce_code, (Fx slot L). auto.
  - exists (with_cells b (S (cells b))). simpl. rewrite Fc; auto. split; auto.
    unfold agrees, with_cells, inforce in *; simpl. rewrite <- (Fc L). repeat split; auto; apply Fo; auto.
Qed.

(* An answer found under a record is the answer on every state that
   agrees with the record. *)
Ltac agrees_split := split; [|split; [|split; [|split; [|split; [|split]]]]].

Theorem reuse_is_sound :
  keep_failed = true -> keep_unknown = true ->
  forall s p r s1, within s p r s1 -> forall t, agrees s t -> exists t1, run join rule t p r t1 /\ agrees s1 t1.
Proof.
  intros KF KU.
  apply (within_mut
    (fun s p r s1 _ => forall t, agrees s t -> exists t1, run join rule t p r t1 /\ agrees s1 t1)
    (fun s q r s1 _ => forall t, agrees s t -> exists t1, asked join rule t q r t1 /\ agrees s1 t1)).
  - intros s r t A. exists t. split; [constructor | auto].
  - intros s q k r s1 r2 s2 _ IH1 _ IH2 t A.
    destruct (IH1 t A) as [t1 [H1 A1]]. destruct (IH2 t1 A1) as [t2 [H2 A2]].
    exists t2. split; [eapply run_ask; eauto | auto].
  - intros s f v k s1 r2 s2 e _ IH t A.
    destruct (tell_agrees s t f v A) as [a1 [b1 [ea [eb A1]]]]. rewrite e in ea. inversion ea; subst.
    destruct (IH b1 A1) as [t2 [H2 A2]]. exists t2. split; [eapply run_tell; eauto | auto].
  - intros s p body k s0 r s1 r2 s2 P e _ IH1 _ IH2 t A.
    pose proof (enter_agrees s t p A P) as T. rewrite e in T.
    destruct (enter p t) as [t0|] eqn:et; [|contradiction].
    destruct (IH1 t0 T) as [t1 [H1 A1]].
    assert (AR : agrees (restore s s1) (restore t t1)).
    { destruct A as [Ff [Fc [Fd [Fl [Fs [Fx Fo]]]]]], A1 as [Ff' [Fc' [Fd' [Fl' [Fs' [Fx' Fo']]]]]].
      unfold agrees, restore, inforce in *; simpl. agrees_split; auto. }
    destruct (IH2 _ AR) as [t2 [H2 A2]]. exists t2. split; [eapply run_put; eauto | auto].
  - intros s p body k r2 s2 P e _ IH t A.
    pose proof (enter_agrees s t p A P) as T. rewrite e in T.
    destruct (enter p t) as [t0|] eqn:et; [contradiction|].
    destruct (IH t A) as [t2 [H2 A2]]. exists t2. split; [eapply run_put_refused; eauto | auto].
  - intros s body k r s1 r2 s2 Hb IH1 _ IH2 t A.
    destruct (IH1 t A) as [t1 [H1 A1]].
    assert (AS : agrees (settle s s1 r) (settle t t1 r)).
    { unfold settle. destruct (ok r); auto.
      rewrite (undo_restores _ _ _ _ _ _ (within_is_run _ _ _ _ Hb)), (undo_restores _ _ _ _ _ _ H1).
      destruct A as [Ff [Fc [Fd [Fl [Fs [Fx Fo]]]]]], A1 as [Ff' [Fc' [Fd' [Fl' [Fs' [Fx' Fo']]]]]].
      unfold agrees, with_cells, inforce in *; simpl. agrees_split; auto. }
    destruct (IH2 _ AS) as [t2 [H2 A2]]. exists t2. split; [eapply run_attempt; eauto | auto].
  - intros. congruence.
  - intros s q r s1 L e t A. destruct (reading_agrees s t q r s1 KU A L e) as [t1 [e1 A1]].
    exists t1. split; [apply asked_here; auto | auto].
  - intros s q r s1 R n Hb IH t A.
    pose proof A as [Ff [Fc [Fd [Fl [Fs [Fx Fo]]]]]].
    assert (n' : ~ In q (open t)) by (rewrite <- (Fo q R); auto).
    assert (AO : agrees (opened q s) (opened q t)).
    { unfold agrees, opened, with_open, inforce in *; simpl. agrees_split; auto.
      intros q0 R0. split; intros [x|x]; auto; right; apply (Fo q0); auto. }
    destruct (IH _ AO) as [t1 [H1 A1]].
    exists (settle t (closed t t1) r). split; [apply asked_ruled; auto |].
    unfold settle. destruct (ok r).
    + destruct A1 as [Ff' [Fc' [Fd' [Fl' [Fs' [Fx' Fo']]]]]].
      unfold agrees, closed, with_open, inforce in *; simpl. agrees_split; auto.
    + rewrite (undo_closed _ _ _ _ _ _ _ (within_is_run _ _ _ _ Hb)), (undo_closed _ _ _ _ _ _ _ H1).
      destruct A1 as [Ff' [Fc' [Fd' [Fl' [Fs' [Fx' Fo']]]]]].
      unfold agrees, with_cells, inforce in *; simpl. agrees_split; auto.
  - intros s q R i t A. exists t. split; [| auto].
    apply asked_cycle. destruct A as [_ [_ [_ [_ [_ [_ Fo]]]]]]. apply (Fo q R). auto.
Qed.

End Reuse.

(* ------------------------------------------------ nothing coarser *)

Definition nothing (_ : item) := False.
Definition only_item (i : item) (x : item) := x = i.

Lemma agrees_nothing j1 s t :
  facts s = facts t \/ True -> length (scope s) = length (scope t) -> j1 <= length (scope s) ->
  (forall l, j1 <= l -> nth_error (scope s) l = nth_error (scope t) l) ->
  agrees nothing j1 s t.
Proof.
  intros _ L D N. unfold agrees, level_read, nothing. repeat split; intros; try contradiction; auto.
  destruct H; [auto | contradiction].
Qed.

Lemma determined j rule s p r s1 r' t1 :
  run (Guarantees.join j) rule s p r s1 -> run (Guarantees.join j) rule s p r' t1 -> r' = r.
Proof. intros H H'. destruct (deterministic _ _ _ _ _ _ H _ _ H'). auto. Qed.

(* Each kind of item is needed in a record: a state that agrees with the
   one where the answer was found on every other item, and differs at it,
   gives another answer. *)
Theorem record_is_minimal j :
  (* an entry of the scope *)
  (let s := State [] 0 [Binding 1 None None] [] [] in let t := State [] 0 [Binding 2 None None] [] [] in
   within j (fun _ => Ret Wrong) (only_item (IEntry 0)) 1 true true s (Ask (TypeAt 0) Ret) (Ok 1) s /\
   agrees nothing 1 s t /\ run (Guarantees.join j) (fun _ => Ret Wrong) t (Ask (TypeAt 0) Ret) (Ok 2) t) /\
  (* a context in force *)
  (let s := State [] 0 [] [] [] in let t := State [] 0 [] [(0, Some 0)] [] in
   within j (fun _ => Ret Wrong) (only_item (IForce 0)) 0 true true s (Ask (InForce 0) Ret) (Ok 0) s /\
   agrees nothing 0 s t /\ run (Guarantees.join j) (fun _ => Ret Wrong) t (Ask (InForce 0) Ret) (Ok 1) t) /\
  (* the count of cells *)
  (let s := State [] 0 [] [] [] in let t := State [] 1 [] [] [] in
   within j (fun _ => Ret Wrong) (only_item ICells) 0 true true s (Ask NewCell Ret) (Ok 0) (with_cells s 1) /\
   agrees nothing 0 s t /\ run (Guarantees.join j) (fun _ => Ret Wrong) t (Ask NewCell Ret) (Ok 1) (with_cells t 2)) /\
  (* a question open *)
  (let s := State [] 0 [] [] [] in let t := State [] 0 [] [] [0] in
   within j (fun _ => Ret (Ok 0)) (only_item (IOpen 0)) 0 true true s (Ask (Ruled 0) Ret) (Ok 0) s /\
   agrees nothing 0 s t /\ run (Guarantees.join j) (fun _ => Ret (Ok 0)) t (Ask (Ruled 0) Ret) Wrong t) /\
  (* a fact *)
  (let s := State [] 0 [] [] [] in let t := State [(0, 0)] 0 [] [] [] in
   within j (fun _ => Ret Wrong) (only_item (IFact 0)) 0 true true s (Ask (Fact 0) Ret) (Waits 0) s /\
   agrees nothing 0 s t /\ run (Guarantees.join j) (fun _ => Ret Wrong) t (Ask (Fact 0) Ret) (Ok 0) t).
Proof.
  intros; cbv zeta; repeat match goal with |- _ /\ _ => split end; simpl.
  all: try (apply agrees_nothing; simpl; auto; intros [|l] ?; simpl; auto; lia).
  all: try (eapply within_ask; [apply asked_within_here; [simpl; unfold level_read, only_item; auto | reflexivity] | constructor]).
  all: try (eapply run_ask; [apply asked_here; reflexivity | constructor]).
  - replace (State [] 0 [] [] []) with (settle (State [] 0 [] [] []) (closed (State [] 0 [] [] []) (opened 0 (State [] 0 [] [] []))) (Ok 0)) at 2 by reflexivity.
    eapply within_ask; [apply asked_within_ruled; [reflexivity | simpl; tauto | constructor] | constructor].
  - eapply run_ask; [apply asked_cycle; simpl; auto | constructor].
Qed.

(* --------------------------------- the rules of recording refuted *)

(* A failed attempt's reads taken back with its writes: the answer depends
   on the attempt failing, and the failure on the type read. *)
Definition tries_type : prog :=
  Attempt (Ask (TypeAt 0) (fun r => match r with Ok 1 => Ret Wrong | _ => Ret (Ok 0) end)) Ret.

Theorem failed_reads_dropped_is_unsound j :
  let s := State [] 0 [Binding 1 None None] [] [] in
  let t := State [] 0 [Binding 2 None None] [] [] in
  within j (fun _ => Ret Wrong) nothing 1 false true s tries_type Wrong s /\
  agrees nothing 1 s t /\
  run (Guarantees.join j) (fun _ => Ret Wrong) t tries_type (Ok 0) t.
Proof.
  intros; cbv zeta; repeat match goal with |- _ /\ _ => split end.
  - eapply within_attempt_unread with (r := Wrong) (s1 := s); auto.
    + eapply run_ask; [apply asked_here; reflexivity | constructor].
    + constructor.
  - apply agrees_nothing; simpl; auto. intros [|l] ?; simpl; auto; lia.
  - eapply run_attempt; [eapply run_ask; [apply asked_here; reflexivity | constructor] | constructor].
Qed.

(* A variable found not known left out of the record. *)
Theorem unknown_unrecorded_is_unsound j :
  let s := State [] 0 [Binding 0 None None] [] [] in
  let t := State [] 0 [Binding 0 None (Some 5)] [] [] in
  within j (fun _ => Ret Wrong) nothing 1 true false s (Ask (KnownAt 0) Ret) (Ok 0) s /\
  agrees nothing 1 s t /\
  run (Guarantees.join j) (fun _ => Ret Wrong) t (Ask (KnownAt 0) Ret) (Ok 6) t.
Proof.
  intros; cbv zeta; repeat match goal with |- _ /\ _ => split end.
  - eapply within_ask; [apply asked_within_here; [simpl; right; split; reflexivity | reflexivity] | constructor].
  - apply agrees_nothing; simpl; auto. intros [|l] ?; simpl; auto; lia.
  - eapply run_ask; [apply asked_here; reflexivity | constructor].
Qed.

(* A level looked at past the depth, where the depth is not recorded: the
   engine took a level at or past where the answer began for one of its
   own, recorded nowhere. Where the depth differs, the answer does. *)
Theorem depth_unrecorded_is_unsound j :
  let s := State [] 0 [] [] [] in
  let t := State [] 0 [Binding 7 None None] [] [] in
  within j (fun _ => Ret Wrong) nothing 0 true true s (Ask (TypeAt 0) Ret) Wrong s /\
  facts s = facts t /\ cells s = cells t /\ forces s = forces t /\ open s = open t /\
  run (Guarantees.join j) (fun _ => Ret Wrong) t (Ask (TypeAt 0) Ret) (Ok 7) t.
Proof.
  intros; cbv zeta; repeat match goal with |- _ /\ _ => split end.
  - eapply within_ask; [apply asked_within_here; [simpl; left; auto | reflexivity] | constructor].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - eapply run_ask; [apply asked_here; reflexivity | constructor].
Qed.

(* A tell whose join may refuse reads the fact: two states that differ only
   in a fact the program never asks give two answers. *)
Definition same_or_refuse (a b : nat) : option nat := if Nat.eqb a b then Some a else None.

Theorem refused_tell_is_a_read :
  let p := Attempt (Tell 0 2 Ret) Ret in
  run same_or_refuse (fun _ => Ret Wrong) (State [(0, 1)] 0 [] [] []) p Wrong (State [(0, 1)] 0 [] [] []) /\
  run same_or_refuse (fun _ => Ret Wrong) (State [] 0 [] [] []) p (Ok 0) (State [(0, 2)] 0 [] [] []).
Proof.
  split.
  - eapply run_attempt; [eapply run_tell_refused; [reflexivity | constructor] | constructor].
  - eapply run_attempt; [eapply run_tell; [reflexivity | constructor] | constructor].
Qed.

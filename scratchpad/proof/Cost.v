(* Cost: the engine's work for a rule is within a constant of what the
   rule does, and no engine that keeps the same guarantees does
   asymptotically less.

   The measure: each interaction a rule makes (an ask, a tell, a put, an
   attempt) is one step of the rule, and costs the engine a constant
   (a lookup, a push, a mark), measured in the Rust prototype. Beyond
   that the engine does two kinds of work that are not one per step:
   taking back what a failed body did, and checking that a kept answer
   still holds.

   - `work_is_linear`: the entries a run takes back are at most the
     entries it wrote, and it writes at most one per step. So taking back
     costs at most the steps, and the engine's work is at most twice the
     steps, plus the checks.
   - `check_reads_every_item`: any check that decides soundly whether an
     answer may be given again, by looking at the state one item at a
     time, looks at every item of the record before it says yes. So the
     engine's check, which looks at each item once, does the least any
     check can.
   - `restoring_writes_every_change`: taking a store back to where it was
     by writing one place at a time writes at least once each place that
     changed. So taking back by popping what was written is within a
     constant of the least.
   With `record_is_minimal` (Reuse.v), every step must be answered: there
   is a rule whose answer depends on any one answer it was given. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Model.
Import ListNotations.

(* ------------------------------------------------ the engine's work *)

Section Work.
Variable join : nat -> nat -> option nat.
Variable rule : nat -> prog.

(* A run, with the steps of its program and of every rule it runs, the
   entries it wrote to the log of facts, and the entries it took back. *)
Inductive counted : state -> prog -> result -> state -> nat -> nat -> nat -> Prop :=
  | counted_ret s r : counted s (Ret r) r s 0 0 0
  | counted_ask s q k r s1 r2 s2 n1 w1 u1 n2 w2 u2 :
      asked_counted s q r s1 n1 w1 u1 -> counted s1 (k r) r2 s2 n2 w2 u2 ->
      counted s (Ask q k) r2 s2 (S (n1 + n2)) (w1 + w2) (u1 + u2)
  | counted_tell s f v k s1 r2 s2 n w u :
      tell_fact join s f v = Some s1 -> counted s1 (k (Ok 0)) r2 s2 n w u ->
      counted s (Tell f v k) r2 s2 (S n) (length (facts s1) - length (facts s) + w) u
  | counted_tell_refused s f v k r2 s2 n w u :
      tell_fact join s f v = None -> counted s (k Wrong) r2 s2 n w u -> counted s (Tell f v k) r2 s2 (S n) w u
  | counted_put s p body k s0 r s1 r2 s2 n1 w1 u1 n2 w2 u2 :
      enter p s = Some s0 -> counted s0 body r s1 n1 w1 u1 -> counted (restore s s1) (k r) r2 s2 n2 w2 u2 ->
      counted s (Put p body k) r2 s2 (S (n1 + n2)) (w1 + w2) (u1 + u2)
  | counted_put_refused s p body k r2 s2 n w u :
      enter p s = None -> counted s (k Wrong) r2 s2 n w u -> counted s (Put p body k) r2 s2 (S n) w u
  | counted_attempt s body k r s1 r2 s2 n1 w1 u1 n2 w2 u2 :
      counted s body r s1 n1 w1 u1 -> counted (settle s s1 r) (k r) r2 s2 n2 w2 u2 ->
      counted s (Attempt body k) r2 s2 (S (n1 + n2)) (w1 + w2)
        (u1 + (if ok r then 0 else length (facts s1) - length (facts s)) + u2)
with asked_counted : state -> question -> result -> state -> nat -> nat -> nat -> Prop :=
  | asked_counted_here s q r s1 : reading s q = Some (r, s1) -> asked_counted s q r s1 0 0 0
  | asked_counted_ruled s q r s1 n w u :
      ~ In q (open s) -> counted (opened q s) (rule q) r s1 n w u ->
      asked_counted s (Ruled q) r (settle s (closed s s1) r) n w
        (u + if ok r then 0 else length (facts s1) - length (facts s))
  | asked_counted_cycle s q : In q (open s) -> asked_counted s (Ruled q) Wrong s 0 0 0.

Scheme counted_mut := Induction for counted Sort Prop
  with asked_counted_mut := Induction for asked_counted Sort Prop.

Lemma counted_is_run :
  forall s p r s1 n w u, counted s p r s1 n w u -> run join rule s p r s1.
Proof.
  apply (counted_mut (fun s p r s1 _ _ _ _ => run join rule s p r s1) (fun s q r s1 _ _ _ _ => asked join rule s q r s1));
    intros.
  - constructor.
  - eapply run_ask; eauto.
  - eapply run_tell; eauto.
  - eapply run_tell_refused; eauto.
  - eapply run_put; eauto.
  - eapply run_put_refused; eauto.
  - eapply run_attempt; eauto.
  - apply asked_here; auto.
  - apply asked_ruled; auto.
  - apply asked_cycle; auto.
Qed.

Lemma tell_writes s f v s1 :
  tell_fact join s f v = Some s1 -> length (facts s) <= length (facts s1) <= S (length (facts s)).
Proof.
  unfold tell_fact. destruct (find (facts s) f) as [x|]; [destruct (join x v) as [y|]; [destruct (Nat.eqb y x)|]|];
    intros e; inversion e; subst; simpl; lia.
Qed.

Lemma enter_facts p s s0 : enter p s = Some s0 -> facts s0 = facts s.
Proof.
  destruct p; simpl; [| | destruct (nth_error (scope s) level) as [[? ? []]|] |]; intros e; inversion e; auto.
Qed.

(* What a run takes back is at most what it wrote; it writes at most one
   entry a step; and the log after it is the log before, with what it
   wrote and did not take back. *)
Theorem work_is_linear :
  forall s p r s1 n w u, counted s p r s1 n w u ->
  u <= w /\ w <= n /\ length (facts s1) + u = length (facts s) + w.
Proof.
  apply (counted_mut
    (fun s p r s1 n w u _ => u <= w /\ w <= n /\ length (facts s1) + u = length (facts s) + w)
    (fun s q r s1 n w u _ => u <= w /\ w <= n /\ length (facts s1) + u = length (facts s) + w)).
  - intros. lia.
  - intros. lia.
  - intros s f v k s1 r2 s2 n w u e _ IH. pose proof (tell_writes _ _ _ _ e). lia.
  - intros. lia.
  - intros s p body k s0 r s1 r2 s2 n1 w1 u1 n2 w2 u2 e _ IH1 _ IH2.
    rewrite (enter_facts _ _ _ e) in IH1. unfold restore in IH2. simpl in IH2. lia.
  - intros. lia.
  - intros s body k r s1 r2 s2 n1 w1 u1 n2 w2 u2 c1 IH1 _ IH2.
    destruct (grows join rule _ _ _ _ (counted_is_run _ _ _ _ _ _ _ c1)) as [[l e] _].
    unfold settle, undo in IH2. destruct (ok r); simpl in IH2; [lia |].
    rewrite length_skipn in IH2. rewrite e, length_app in *. lia.
  - intros s q r s1 e. destruct q; simpl in e; inversion e; subst; simpl; lia.
  - intros s q r s1 n w u N c1 IH.
    destruct (grows join rule _ _ _ _ (counted_is_run _ _ _ _ _ _ _ c1)) as [[l e] _].
    unfold settle, closed, opened, undo, with_open in *. destruct (ok r); simpl in *.
    + lia.
    + rewrite length_skipn. rewrite e, length_app in *. lia.
  - intros. lia.
Qed.

End Work.

(* --------------------------------------------- what any check must do *)

Section Check.
(* A state seen as the value at each item; a record, a list of items. *)
Variable item value : Type.
Hypothesis item_eq : forall a b : item, {a = b} + {a <> b}.
(* Every item can take two values. *)
Variable other : value -> value.
Hypothesis other_differs : forall v, other v <> v.

(* A check: it looks at one item at a time, and at the end says whether
   the answer may be given again. *)
Inductive check := Look (i : item) (next : value -> check) | Say (b : bool).

Fixpoint says (c : check) (t : item -> value) : bool :=
  match c with Look i next => says (next (t i)) t | Say b => b end.

Fixpoint looked_at (c : check) (t : item -> value) : list item :=
  match c with Look i next => i :: looked_at (next (t i)) t | Say _ => [] end.

(* Sound: it says yes only where every item of the record is as it was. *)
Definition sound (s : item -> value) (record : list item) (c : check) :=
  forall t, says c t = true -> forall i, In i record -> t i = s i.

Lemma same_path c (t t' : item -> value) :
  (forall i, In i (looked_at c t) -> t' i = t i) -> says c t' = says c t /\ looked_at c t' = looked_at c t.
Proof.
  induction c as [i next IH | b]; simpl; intros A; auto.
  rewrite (A i (or_introl eq_refl)). destruct (IH (t i)) as [e1 e2]; [intros x H; apply A; auto |].
  rewrite e1, e2. auto.
Qed.

(* A sound check that gives an answer again where it was found looks at
   every item of its record on the way. *)
Theorem check_reads_every_item s record c :
  sound s record c -> says c s = true -> forall i, In i record -> In i (looked_at c s).
Proof.
  intros S Y i R. destruct (in_dec item_eq i (looked_at c s)) as [|n]; auto. exfalso.
  set (t := fun x => if item_eq x i then other (s x) else s x).
  destruct (same_path c s t) as [e1 _].
  - intros x H. unfold t. destruct (item_eq x i); subst; [contradiction | auto].
  - rewrite Y in e1. specialize (S t e1 i R). unfold t in S.
    destruct (item_eq i i); [apply (other_differs (s i)); auto | auto].
Qed.

End Check.

(* ------------------------------------ what any taking back must write *)

Section Restore.
Variable place value : Type.
Hypothesis place_eq : forall a b : place, {a = b} + {a <> b}.

Definition write (w : place * value) (s : place -> value) : place -> value :=
  fun x => if place_eq x (fst w) then snd w else s x.

Definition write_all (ws : list (place * value)) (s : place -> value) :=
  fold_left (fun acc w => write w acc) ws s.

Lemma keep_all (a : place) l :
  ~ In a l -> filter (fun y => if place_eq y a then false else true) l = l.
Proof.
  induction l as [|y l IH]; simpl; intros n; auto.
  destruct (place_eq y a); [subst; exfalso; apply n; left; auto |]. rewrite IH; auto.
Qed.

Lemma drop_one (a : place) l :
  NoDup l -> length l <= S (length (filter (fun y => if place_eq y a then false else true) l)).
Proof.
  induction 1 as [|x l n D IH]; simpl; [lia |].
  destruct (place_eq x a); simpl; [subst; rewrite keep_all; auto | lia].
Qed.

(* Taking a store back by writing one place at a time writes at least as
   many times as there are places that changed. *)
Theorem restoring_writes_every_change ws : forall (changed : list place) s1 s,
  NoDup changed -> (forall x, In x changed -> s1 x <> s x) ->
  (forall x, write_all ws s1 x = s x) -> length changed <= length ws.
Proof.
  induction ws as [|w ws IH]; simpl; intros changed s1 s D C E.
  - destruct changed as [|x l]; simpl; [lia |]. exfalso. apply (C x); [left |]; auto.
  - set (rest := filter (fun x => if place_eq x (fst w) then false else true) changed).
    assert (L : length changed <= S (length rest)) by (apply drop_one; auto).
    assert (R : length rest <= length ws).
    { apply (IH rest (write w s1) s).
      - unfold rest. apply NoDup_filter. auto.
      - intros x H. unfold rest in H. apply filter_In in H. destruct H as [H1 H2].
        unfold write. destruct (place_eq x (fst w)); [discriminate | apply C; auto].
      - auto. }
    lia.
Qed.

End Restore.

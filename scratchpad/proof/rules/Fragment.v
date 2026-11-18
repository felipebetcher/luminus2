(* Runs that keep no check: persistence, blocks and waking there.

   The fragment is a property of a run: no check it makes is kept, so
   every check is decided where it is made, and every wait is a stop.
   That is the kernel's: it gathers what it judges and judges each item
   at a fixed end, and across blocks it refuses or waits whole, never
   keeping a check. Where a language's rules make no `Check` of a
   question of a later stage and every check's question reads only facts
   final when it is made, its runs are in the fragment; as a property of
   the run it is `keeps_none`, read off where a run goes (`occurs`).

   - `lockstep`: two stores alike but for facts `D` where the second is
     at least as far up the join, a run from the first that never waits
     on a fact of `D` and, inside an attempt it opened, tells none that
     stands: the same run from the second, same outcome and same steps,
     facts alike but on `D`; or the second stops in a conflict, where the
     first told a fact of `D` that the second's join refuses.
   - `persistence_kept_none` (P-mono): in the fragment, a question that
     answers from a store answers the same from a store above it holding
     no fact of a hole made where it runs that the first lacks, ending
     above; or the second stops in a conflict.
   - `persistence_exact_kept_none` (P-exact): in the fragment, a block's
     question asked at the top, from a store and that store with facts
     other blocks own and committed: the same outcome, conflicts
     included, and the same tells.
   - `nothing_woken` (W): in the fragment, from a store with no check
     kept, every tell wakes no check and every frame commits none: there
     is no order of waking to choose.
   `lockstep` and `nothing_woken` are proved; `persistence_kept_none`
   and `persistence_exact_kept_none` are admitted, their proof stopped
   while the rules of execution are chosen again.
   - `persistence_kept_none` and `persistence_exact_kept_none` are what
     conduct/'s order of blocks and the three kinds of feature rest on,
     for blocks and languages in the fragment. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore Persistence.
Import ListNotations.

(* What happens in a run: a question asked, read where the engine
   answers it; a fact told, and whether inside an attempt the run
   opened; a check kept. *)
Inductive event :=
  | Asked (q : question) (at_ : state)
  | Told (f : fact) (v : nat) (in_attempt : bool) (at_ : state)
  | Kept (q : nat) (at_ : state).

Section Occurs.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Local Abbreviation run := (run improve final cells_of rule declare).
Local Abbreviation tried := (tried improve final cells_of rule declare).
Local Abbreviation asked := (asked improve final cells_of rule declare).
Local Abbreviation checked := (checked improve final cells_of rule declare).
Local Abbreviation wake := (wake improve final cells_of rule declare).
Local Abbreviation told := (told improve cells_of).

(* `occurs b s p e`: e happens in the run of p from s; b says whether
   inside an attempt opened on the way. *)
Inductive occurs : bool -> state -> prog -> event -> Prop :=
  | o_ask b s q k : asked_now declare q = true -> occurs b s (Ask q k) (Asked q s)
  | o_ask_in b s q k e : asked_now declare q = true -> occurs_asked b s q e -> occurs b s (Ask q k) e
  | o_ask_after b s q k r s1 e :
      asked_now declare q = true -> asked s q (Gives r) s1 -> occurs b s1 (k r) e -> occurs b s (Ask q k) e
  | o_ask_not_yet b s q k e :
      asked_now declare q = false -> occurs b (with_place s (advance (place s))) (k (Refused not_yet)) e -> occurs b s (Ask q k) e
  | o_tell b s f v k : occurs b s (Tell f v k) (Told f v b s)
  | o_tell_wake b s f v k s1 e : told s f v = Some s1 -> occurs_wake b s1 (woken s1 (fact_code f)) e -> occurs b s (Tell f v k) e
  | o_tell_after b s f v k s1 s2 e :
      told s f v = Some s1 -> wake s1 (woken s1 (fact_code f)) (Gives (Ok 0)) s2 -> occurs b s2 k e -> occurs b s (Tell f v k) e
  | o_check_in b s q us a k e : stage (declare q) = 0 -> occurs_checked b s q us a e -> occurs b s (Check q us a k) e
  | o_check_after b s q us a k s1 e :
      stage (declare q) = 0 -> checked s q us a (Gives (Ok 0)) s1 -> occurs b s1 k e -> occurs b s (Check q us a k) e
  | o_check_later b s q us a k : 0 < stage (declare q) -> occurs b s (Check q us a k) (Kept q s)
  | o_check_later_after b s q us a k e :
      0 < stage (declare q) ->
      occurs b (keep (with_place s (advance (place s))) (Pending q a None (scope s) (forces s) (open s) us (place s))) k e ->
      occurs b s (Check q us a k) e
  | o_put_body b s p body k s0 e : enter p s = Some s0 -> occurs b s0 body e -> occurs b s (Put p body k) e
  | o_put_after b s p body k s0 r s1 e :
      enter p s = Some s0 -> run s0 body (Gives r) s1 -> occurs b (restore s s1) (k r) e -> occurs b s (Put p body k) e
  | o_put_refused b s p body k e : enter p s = None -> occurs b s (k (Refused put_refused)) e -> occurs b s (Put p body k) e
  | o_attempt_in b s body k e : occurs_tried s body e -> occurs b s (Attempt body k) e
  | o_attempt_wake b s body k v s1 e :
      tried s body (Gives (Ok v)) s1 -> occurs_wake b s1 (committed declare s s1) e -> occurs b s (Attempt body k) e
  | o_attempt_ok b s body k v s1 s2 e :
      tried s body (Gives (Ok v)) s1 -> wake s1 (committed declare s s1) (Gives (Ok 0)) s2 ->
      occurs b s2 (k (Ok v)) e -> occurs b s (Attempt body k) e
  | o_attempt_refused b s body k d s1 e :
      tried s body (Gives (Refused d)) s1 -> occurs b (undo s s1) (k (Refused d)) e -> occurs b s (Attempt body k) e
  | o_attempt_conflict b s body k x y p s1 e :
      tried s body (Stops (Conflict x y p)) s1 -> occurs b (undo s s1) (k (Refused conflicted)) e -> occurs b s (Attempt body k) e
(* Inside an attempt's body: always inside. *)
with occurs_tried : state -> prog -> event -> Prop :=
  | o_trial s body e : staged declare s = true -> occurs true s body e -> occurs_tried s body e
  | o_frame s body e : staged declare s = false -> occurs true (framed s) body e -> occurs_tried s body e
  | o_frame_labels s body v s1 e :
      staged declare s = false -> run (framed s) body (Gives (Ok v)) s1 -> occurs_labels s1 e -> occurs_tried s body e
with occurs_labels : state -> event -> Prop :=
  | o_labels_in s c e :
      waits_outside s (waiting s) = None -> next_item declare (waiting s) = Some c ->
      occurs_checked true (rescope s c) (of_question c) (of_uses c) (told_answer c) e -> occurs_labels s e
  | o_labels_after s c s1 e :
      waits_outside s (waiting s) = None -> next_item declare (waiting s) = Some c ->
      checked (rescope s c) (of_question c) (of_uses c) (told_answer c) (Gives (Ok 0)) s1 ->
      occurs_labels (back s s1) e -> occurs_labels s e
with occurs_asked : bool -> state -> question -> event -> Prop :=
  | o_asked_rounds b s q us v e :
      view_of (scope s) us = Some v -> find (open s) (key_of q v) = None ->
      occurs_rounds b (viewed s v) q (assumed (declare q)) e -> occurs_asked b s (Ruled q us) e
with occurs_rounds : bool -> state -> nat -> option nat -> event -> Prop :=
  | o_rounds_in b s q a e : occurs b (opened (key_of q (scope s)) a s) (rule q) e -> occurs_rounds b s q a e
  | o_rounds_again b s q x v s1 y e :
      run (opened (key_of q (scope s)) (Some x) s) (rule q) (Gives (Ok v)) s1 ->
      join_of (declare q) x v = Some y -> y <> x ->
      kept_inside (0 :: place s) (key_of q (scope s)) (open s) (waiting s1) = None ->
      occurs_rounds b s q (Some y) e -> occurs_rounds b s q (Some x) e
with occurs_checked : bool -> state -> nat -> list nat -> nat -> event -> Prop :=
  | o_checked_ask b s q us a : occurs_checked b s q us a (Asked (Ruled q us) s)
  | o_checked_in b s q us a e : occurs_asked b s (Ruled q us) e -> occurs_checked b s q us a e
  | o_checked_kept b s q us a f s1 : asked s (Ruled q us) (Stops (Waits f)) s1 -> occurs_checked b s q us a (Kept q s)
with occurs_wake : bool -> state -> list pending -> event -> Prop :=
  | o_wake_in b s c cs e :
      still_kept s c = true -> item_stage declare c = 0 ->
      occurs_checked b (rescope s c) (of_question c) (of_uses c) (told_answer c) e -> occurs_wake b s (c :: cs) e
  | o_wake_after b s c cs s1 e :
      still_kept s c = true -> item_stage declare c = 0 ->
      checked (rescope s c) (of_question c) (of_uses c) (told_answer c) (Gives (Ok 0)) s1 ->
      occurs_wake b (back s s1) cs e -> occurs_wake b s (c :: cs) e
  | o_wake_gone b s c cs e : still_kept s c = false -> occurs_wake b s cs e -> occurs_wake b s (c :: cs) e
  | o_wake_ready b s c cs e :
      still_kept s c = true -> 0 < item_stage declare c -> occurs_wake b (readied s c) cs e -> occurs_wake b s (c :: cs) e.

(* The fragment: the run keeps no check. *)
Definition keeps_none (s : state) (p : prog) := forall q x, ~ occurs false s p (Kept q x).

(* Two stores alike but for the facts `D`, where the second is at least
   as far up each one's join. *)
Definition alike_but (D : nat -> Prop) (s t : state) :=
  same_frame s t /\ waiting s = waiting t /\
  (forall f, ~ D f -> find (facts s) f = find (facts t) f) /\
  (forall f v, D f -> find (facts s) f = Some v -> exists w, find (facts t) f = Some w /\ up improve f v w).

(* What `lockstep` asks of the run from the first store: no read waits on
   a fact of `D`, and inside an attempt it opened no tell of a fact of
   `D` stands. *)
Definition clean (D : nat -> Prop) (s : state) (p : prog) :=
  (forall b q x f x1, occurs b s p (Asked q x) -> reading improve final x q = Some (Stops (Waits f), x1) -> ~ D f) /\
  (forall f v x x1, occurs false s p (Told f v true x) -> told x f v = Some x1 -> ~ D (fact_code f)).

Scheme occurs_induction := Induction for occurs Sort Prop
  with occurs_tried_induction := Induction for occurs_tried Sort Prop
  with occurs_labels_induction := Induction for occurs_labels Sort Prop
  with occurs_asked_induction := Induction for occurs_asked Sort Prop
  with occurs_rounds_induction := Induction for occurs_rounds Sort Prop
  with occurs_checked_induction := Induction for occurs_checked Sort Prop
  with occurs_wake_induction := Induction for occurs_wake Sort Prop.

(* ------------------------------------------------------ determinism *)

(* Each relation gives one outcome and one state: the rules of the design
   are told apart by what they read. *)
Lemma blocked_none s c : waits_outside s (waiting s) = None -> next_item declare (waiting s) = Some c -> blocked declare s = None.
Proof. unfold blocked. intros -> ->. reflexivity. Qed.

Lemma blocked_empty s : waiting s = [] -> blocked declare s = None.
Proof. unfold blocked. intros ->. reflexivity. Qed.

Lemma next_empty s c : waiting s = [] -> next_item declare (waiting s) = Some c -> False.
Proof. intros ->. discriminate. Qed.

Ltac det_use_ih :=
  repeat match goal with
  | IH : forall _ _, _ -> _ = _ /\ _ = _, H : _ |- _ =>
      let E1 := fresh in let E2 := fresh in
      destruct (IH _ _ H) as [E1 E2]; clear IH H; subst;
      try discriminate E1;
      try (injection E1; clear E1; intros; subst)
  | H : ?a = Some _, H' : ?a = Some _ |- _ => rewrite H in H'; injection H'; clear H'; intros; subst
  | H : ?a = Some _, H' : ?a = None |- _ => rewrite H in H'; discriminate H'
  end.

Ltac det_close :=
  try (split; reflexivity);
  try congruence;
  try (exfalso; lia);
  try (match goal with H : forall a b p, ?t <> Conflict a b p |- _ => exfalso; eapply H; reflexivity end);
  try (match goal with H : forall v, ?o <> Gives (Ok v) |- _ => exfalso; eapply H; reflexivity end);
  try (match goal with H : forall f, ?t <> Waits f |- _ => exfalso; eapply H; reflexivity end);
  try (match goal with H : blocked _ ?s = Some _, H' : waiting ?s = [] |- _ => rewrite (blocked_empty _ H') in H; discriminate H end);
  try (match goal with H : blocked _ ?s = Some _, H' : waits_outside ?s (waiting ?s) = None, H'' : next_item _ (waiting ?s) = Some _ |- _ =>
         rewrite (blocked_none _ _ H' H'') in H; discriminate H end);
  try (match goal with H : waiting ?s = [], H' : next_item _ (waiting ?s) = Some _ |- _ => rewrite H in H'; discriminate H' end);
  try (match goal with H : reading _ _ _ (Ruled _ _) = _ |- _ => simpl in H; discriminate H end);
  try (match goal with H : refused _ = true -> ?x = None, H' : ?x = Some _ |- _ =>
         rewrite H in H' by reflexivity; discriminate H' end).

Ltac clear_derivations :=
  repeat match goal with
  | H : Design.run _ _ _ _ _ _ _ _ _ |- _ => clear H
  | H : Design.tried _ _ _ _ _ _ _ _ _ |- _ => clear H
  | H : Design.labels _ _ _ _ _ _ _ _ |- _ => clear H
  | H : Design.asked _ _ _ _ _ _ _ _ _ |- _ => clear H
  | H : Design.rounds _ _ _ _ _ _ _ _ _ _ |- _ => clear H
  | H : Design.checked _ _ _ _ _ _ _ _ _ _ _ |- _ => clear H
  | H : Design.wake _ _ _ _ _ _ _ _ _ |- _ => clear H
  end.

Ltac det_proof scheme :=
  apply (scheme improve final cells_of rule declare
    (fun s p o s1 _ => forall o' s1', run s p o' s1' -> o' = o /\ s1' = s1)
    (fun s p o s1 _ => forall o' s1', tried s p o' s1' -> o' = o /\ s1' = s1)
    (fun s o s1 _ => forall o' s1', labels improve final cells_of rule declare s o' s1' -> o' = o /\ s1' = s1)
    (fun s q o s1 _ => forall o' s1', asked s q o' s1' -> o' = o /\ s1' = s1)
    (fun s q a o s1 _ => forall o' s1', rounds improve final cells_of rule declare s q a o' s1' -> o' = o /\ s1' = s1)
    (fun s q us a o s1 _ => forall o' s1', checked s q us a o' s1' -> o' = o /\ s1' = s1)
    (fun s cs o s1 _ => forall o' s1', wake s cs o' s1' -> o' = o /\ s1' = s1));
  intros; match goal with H : _ |- _ => revert H end; clear_derivations; intros HD;
  inversion HD; subst; clear HD; det_use_ih; det_close.

Theorem det_run s p o s1 o' s1' : run s p o s1 -> run s p o' s1' -> o' = o /\ s1' = s1.
Proof. intros H; revert o' s1'; revert s p o s1 H; det_proof run_induction. Qed.
Theorem det_tried s p o s1 o' s1' : tried s p o s1 -> tried s p o' s1' -> o' = o /\ s1' = s1.
Proof. intros H; revert o' s1'; revert s p o s1 H; det_proof tried_induction. Qed.
Theorem det_asked s q o s1 o' s1' : asked s q o s1 -> asked s q o' s1' -> o' = o /\ s1' = s1.
Proof. intros H; revert o' s1'; revert s q o s1 H; det_proof asked_induction. Qed.
Theorem det_rounds s q a o s1 o' s1' :
  rounds improve final cells_of rule declare s q a o s1 -> rounds improve final cells_of rule declare s q a o' s1' -> o' = o /\ s1' = s1.
Proof. intros H; revert o' s1'; revert s q a o s1 H; det_proof rounds_induction. Qed.
Theorem det_checked s q us a o s1 o' s1' : checked s q us a o s1 -> checked s q us a o' s1' -> o' = o /\ s1' = s1.
Proof. intros H; revert o' s1'; revert s q us a o s1 H; det_proof checked_induction. Qed.
Theorem det_wake s cs o s1 o' s1' : wake s cs o s1 -> wake s cs o' s1' -> o' = o /\ s1' = s1.
Proof. intros H; revert o' s1'; revert s cs o s1 H; det_proof wake_induction. Qed.
Theorem det_labels s o s1 o' s1' :
  labels improve final cells_of rule declare s o s1 -> labels improve final cells_of rule declare s o' s1' -> o' = o /\ s1' = s1.
Proof. intros H; revert o' s1'; revert s o s1 H; det_proof labels_induction. Qed.


(* ------------------------------------------- runs that keep no check *)

Create HintDb occ.
Local Hint Constructors occurs occurs_tried occurs_labels occurs_asked occurs_rounds occurs_checked occurs_wake : occ.

Lemma still_kept_empty s c : waiting s = [] -> still_kept s c = false.
Proof. unfold still_kept. intros ->. reflexivity. Qed.

Lemma woken_empty s f : waiting s = [] -> woken s f = [].
Proof. unfold woken. intros ->. reflexivity. Qed.

Lemma committed_empty s s1 : waiting s = [] -> committed declare s s1 = [].
Proof. unfold committed. intros ->. destruct (staged declare s); reflexivity. Qed.

Lemma told_waiting s f v s1 : told s f v = Some s1 -> waiting s1 = waiting s.
Proof. intros e. apply (tell_frame improve _ _ _ _ (told_tell _ _ _ _ _ _ e)). Qed.

Ltac keeps_sub K :=
  intros ? ? ?; eapply K; eauto with occ.

Ltac empty_steps K :=
  repeat match goal with
  | IH : forall b : bool, waiting ?x = [] -> _ -> waiting ?y = [] |- _ =>
      assert (waiting y = []) by
        (eapply IH; [simpl; congruence | keeps_sub K]); clear IH
  | IH : waiting ?x = [] -> _ -> waiting ?y = [] |- _ =>
      assert (waiting y = []) by
        (eapply IH; [simpl; congruence | keeps_sub K]); clear IH
  end.

Ltac empty_pre :=
  repeat match goal with
  | e : told _ _ _ = Some _ |- _ => pose proof (told_waiting _ _ _ _ e); revert e
  | e : enter _ _ = Some _ |- _ => destruct (enter_open _ _ _ e) as [_ [_ [_ [? _]]]]; revert e
  end; intros.

Ltac empty_close K :=
  simpl in *; try (destruct (refused _)); simpl; try congruence;
  try (exfalso; eapply K; eauto with occ; fail);
  try (match goal with H : still_kept ?s _ = true, H' : waiting ?s = [] |- _ =>
         rewrite (still_kept_empty _ _ H') in H; discriminate H end);
  try (match goal with H : waiting ?s = [], H' : next_item _ (waiting ?s) = Some _ |- _ => rewrite H in H'; discriminate H' end);
  try (match goal with H : reading _ _ ?s ?q = Some (_, ?s1) |- _ => destruct q; simpl in H; inversion H; subst; simpl; congruence end).

Ltac empty_proof scheme :=
  apply (scheme improve final cells_of rule declare
    (fun s p o s1 _ => forall b, waiting s = [] -> (forall q x, ~ occurs b s p (Kept q x)) -> waiting s1 = [])
    (fun s p o s1 _ => waiting s = [] -> (forall q x, ~ occurs_tried s p (Kept q x)) -> waiting s1 = [])
    (fun s o s1 _ => waiting s = [] -> (forall q x, ~ occurs_labels s (Kept q x)) -> waiting s1 = [])
    (fun s q o s1 _ => forall b, waiting s = [] -> (forall q' x, ~ occurs_asked b s q (Kept q' x)) -> waiting s1 = [])
    (fun s q a o s1 _ => forall b, waiting s = [] -> (forall q' x, ~ occurs_rounds b s q a (Kept q' x)) -> waiting s1 = [])
    (fun s q us a o s1 _ => forall b, waiting s = [] -> (forall q' x, ~ occurs_checked b s q us a (Kept q' x)) -> waiting s1 = [])
    (fun s cs o s1 _ => forall b, waiting s = [] -> (forall q' x, ~ occurs_wake b s cs (Kept q' x)) -> waiting s1 = []));
  intros; empty_pre;
  match goal with K : forall _ _, ~ _ |- _ => empty_steps K; empty_close K end.

Theorem empty_run s p o s1 b : run s p o s1 -> waiting s = [] -> (forall q x, ~ occurs b s p (Kept q x)) -> waiting s1 = [].
Proof. intros H; revert b; revert s p o s1 H; empty_proof run_induction. Qed.
Theorem empty_tried s p o s1 : tried s p o s1 -> waiting s = [] -> (forall q x, ~ occurs_tried s p (Kept q x)) -> waiting s1 = [].
Proof. intros H; revert s p o s1 H; empty_proof tried_induction. Qed.
Theorem empty_labels s o s1 : labels improve final cells_of rule declare s o s1 -> waiting s = [] ->
  (forall q x, ~ occurs_labels s (Kept q x)) -> waiting s1 = [].
Proof. intros H; revert s o s1 H; empty_proof labels_induction. Qed.
Theorem empty_asked s q o s1 b : asked s q o s1 -> waiting s = [] -> (forall q' x, ~ occurs_asked b s q (Kept q' x)) -> waiting s1 = [].
Proof. intros H; revert b; revert s q o s1 H; empty_proof asked_induction. Qed.
Theorem empty_rounds s q a o s1 b : rounds improve final cells_of rule declare s q a o s1 -> waiting s = [] ->
  (forall q' x, ~ occurs_rounds b s q a (Kept q' x)) -> waiting s1 = [].
Proof. intros H; revert b; revert s q a o s1 H; empty_proof rounds_induction. Qed.
Theorem empty_checked s q us a o s1 b : checked s q us a o s1 -> waiting s = [] ->
  (forall q' x, ~ occurs_checked b s q us a (Kept q' x)) -> waiting s1 = [].
Proof. intros H; revert b; revert s q us a o s1 H; empty_proof checked_induction. Qed.
Theorem empty_wake s cs o s1 b : wake s cs o s1 -> waiting s = [] -> (forall q' x, ~ occurs_wake b s cs (Kept q' x)) -> waiting s1 = [].
Proof. intros H; revert b; revert s cs o s1 H; empty_proof wake_induction. Qed.

Definition at_state (e : event) : state := match e with Asked _ x | Told _ _ _ x | Kept _ x => x end.

(* Every state where something happens in a run that keeps no check from
   a store with none kept has none kept. *)
Ltac derive_empty K :=
  repeat match goal with
  | H : Design.run _ _ _ _ _ ?x _ _ ?y |- _ =>
      lazymatch goal with _ : waiting y = [] |- _ => fail | _ => idtac end;
      assert (waiting y = []) by (eapply empty_run; [exact H | simpl; congruence | keeps_sub K])
  | H : Design.tried _ _ _ _ _ ?x _ _ ?y |- _ =>
      lazymatch goal with _ : waiting y = [] |- _ => fail | _ => idtac end;
      assert (waiting y = []) by (eapply empty_tried; [exact H | simpl; congruence | keeps_sub K])
  | H : Design.asked _ _ _ _ _ ?x _ _ ?y |- _ =>
      lazymatch goal with _ : waiting y = [] |- _ => fail | _ => idtac end;
      assert (waiting y = []) by (eapply empty_asked; [exact H | simpl; congruence | keeps_sub K])
  | H : Design.checked _ _ _ _ _ ?x _ _ _ _ ?y |- _ =>
      lazymatch goal with _ : waiting y = [] |- _ => fail | _ => idtac end;
      assert (waiting y = []) by (eapply empty_checked; [exact H | simpl; congruence | keeps_sub K])
  | H : Design.wake _ _ _ _ _ ?x _ _ ?y |- _ =>
      lazymatch goal with _ : waiting y = [] |- _ => fail | _ => idtac end;
      assert (waiting y = []) by (eapply empty_wake; [exact H | simpl; congruence | keeps_sub K])
  end.

Ltac occ_empty_proof scheme :=
  apply (scheme
    (fun b s p e _ => waiting s = [] -> (forall q x, ~ occurs b s p (Kept q x)) -> waiting (at_state e) = [])
    (fun s p e _ => waiting s = [] -> (forall q x, ~ occurs_tried s p (Kept q x)) -> waiting (at_state e) = [])
    (fun s e _ => waiting s = [] -> (forall q x, ~ occurs_labels s (Kept q x)) -> waiting (at_state e) = [])
    (fun b s q e _ => waiting s = [] -> (forall q' x, ~ occurs_asked b s q (Kept q' x)) -> waiting (at_state e) = [])
    (fun b s q a e _ => waiting s = [] -> (forall q' x, ~ occurs_rounds b s q a (Kept q' x)) -> waiting (at_state e) = [])
    (fun b s q us a e _ => waiting s = [] -> (forall q' x, ~ occurs_checked b s q us a (Kept q' x)) -> waiting (at_state e) = [])
    (fun b s cs e _ => waiting s = [] -> (forall q' x, ~ occurs_wake b s cs (Kept q' x)) -> waiting (at_state e) = []));
  intros; empty_pre;
  match goal with K : forall _ _, ~ _ |- _ =>
    derive_empty K;
    try (match goal with IH : waiting ?x = [] -> _ -> waiting (at_state _) = [] |- _ =>
           apply IH; [simpl; congruence | keeps_sub K] end);
    empty_close K
  end;
  try (match goal with H : waiting ?x = [], H' : occurs_wake _ ?x (woken ?x _) _ |- _ => rewrite (woken_empty _ _ H) in H'; inversion H' end);
  try (match goal with H : waiting ?x = [], H' : occurs_wake _ _ (committed _ ?x _) _ |- _ => rewrite (committed_empty _ _ H) in H'; inversion H' end).

Theorem occurs_empty b s p e : occurs b s p e -> waiting s = [] -> (forall q x, ~ occurs b s p (Kept q x)) -> waiting (at_state e) = [].
Proof. intros H; revert b s p e H; occ_empty_proof occurs_induction. Qed.

Hypothesis laws : join_laws improve.
Hypothesis kept_final : final_is_kept improve final.

Definition conflict (o : outcome) := exists a b p, o = Stops (Conflict a b p).

(* ------------------------------------------------------------ lockstep *)

(* What reads only the frame and the checks kept reads the same of two
   states alike. *)
Lemma made_inside_same s t f : open s = open t -> mark s = mark t -> made_inside s f = made_inside t f.
Proof. intros Ho Hm. unfold made_inside, maker. rewrite Ho, Hm. reflexivity. Qed.

Lemma waits_outside_same s t l : open s = open t -> mark s = mark t -> waits_outside s l = waits_outside t l.
Proof.
  intros Ho Hm. induction l as [|c l IH]; simpl; auto.
  destruct (on c); auto. rewrite (made_inside_same s t _ Ho Hm), IH. reflexivity.
Qed.

Lemma blocked_same s t : open s = open t -> mark s = mark t -> waiting s = waiting t -> blocked declare s = blocked declare t.
Proof. intros Ho Hm Hw. unfold blocked. rewrite Hw, (waits_outside_same s t _ Ho Hm). reflexivity. Qed.

Lemma settled_same s t o : open s = open t -> mark s = mark t -> waiting s = waiting t -> settled s o = settled t o.
Proof.
  intros Ho Hm Hw. unfold settled, settles.
  destruct o as [[]|[]]; auto; rewrite Hw, (waits_outside_same s t _ Ho Hm); reflexivity.
Qed.

Lemma staged_same s t : open s = open t -> staged declare s = staged declare t.
Proof. intros Ho. unfold staged. rewrite Ho. reflexivity. Qed.

Lemma still_kept_same s t c : waiting s = waiting t -> still_kept s c = still_kept t c.
Proof. intros Hw. unfold still_kept. rewrite Hw. reflexivity. Qed.

Lemma woken_same s t f : waiting s = waiting t -> woken s f = woken t f.
Proof. intros Hw. unfold woken. rewrite Hw. reflexivity. Qed.

(* A tell: what it leaves of the facts. *)
Lemma tell_none s f v : tell_fact improve s f v = None -> exists w, find (facts s) f = Some w /\ improve f w v = None.
Proof.
  unfold tell_fact. destruct (find (facts s) f) as [w|]; [| discriminate].
  destruct (improve f w v) as [u|] eqn:E; [destruct (Nat.eqb u w); discriminate | eauto].
Qed.

Lemma tell_none_of s f v w : find (facts s) f = Some w -> improve f w v = None -> tell_fact improve s f v = None.
Proof. unfold tell_fact. intros -> ->. reflexivity. Qed.

Lemma tell_some s f v s1 : tell_fact improve s f v = Some s1 ->
  (forall g, g <> f -> find (facts s1) g = find (facts s) g) /\
  match find (facts s) f with
  | None => find (facts s1) f = Some v
  | Some w => exists u, improve f w v = Some u /\ find (facts s1) f = Some u
  end.
Proof.
  unfold tell_fact. destruct (find (facts s) f) as [w|] eqn:F.
  - destruct (improve f w v) as [u|] eqn:E; [| discriminate].
    destruct (Nat.eqb u w) eqn:U; intros e; inversion e; subst; simpl.
    + apply Nat.eqb_eq in U. subst. split; auto. exists w. auto.
    + split; [intros g G; apply Nat.eqb_neq in G; rewrite G; reflexivity |].
      exists u. rewrite Nat.eqb_refl. auto.
  - intros e; inversion e; subst; simpl.
    split; [intros g G; apply Nat.eqb_neq in G; rewrite G; reflexivity | rewrite Nat.eqb_refl; reflexivity].
Qed.

Section Lockstep.
Variable D : nat -> Prop.

(* The facts of `D` where a run leaves them as they were. *)
Definition unch (s s1 : state) := forall f, D f -> find (facts s1) f = find (facts s) f.
Definition incl (A B : event -> Prop) := forall e, A e -> B e.
Definition reads_clean (A : event -> Prop) :=
  forall q x f x1, A (Asked q x) -> reading improve final x q = Some (Stops (Waits f), x1) -> ~ D f.
Definition tells_clean (A : event -> Prop) :=
  forall f v x x1, A (Told f v true x) -> told x f v = Some x1 -> ~ D (fact_code f).
Definition tells_none (A : event -> Prop) :=
  forall f v b x x1, A (Told f v b x) -> told x f v = Some x1 -> ~ D (fact_code f).
Definition exits (A : event -> Prop) :=
  exists f v x x1, A (Told f v false x) /\ told x f v = Some x1 /\ D (fact_code f).
Definition same_run (b : bool) (A : event -> Prop) (o o' : outcome) (s s1 t t1 : state) :=
  (o' = o /\ alike_but D s1 t1 /\ (tells_none A -> unch s s1 /\ unch t t1)) \/
  (b = false /\ conflict o' /\ exits A).

Lemma reads_incl A B : incl A B -> reads_clean B -> reads_clean A.
Proof. intros I R q x f x1 H. apply (R q x f x1 (I _ H)). Qed.
Lemma tells_incl A B : incl A B -> tells_clean B -> tells_clean A.
Proof. intros I R f v x x1 H. apply (R f v x x1 (I _ H)). Qed.
Lemma none_incl A B : incl A B -> tells_none B -> tells_none A.
Proof. intros I R f v b x x1 H. apply (R f v b x x1 (I _ H)). Qed.
Lemma exits_incl A B : incl A B -> exits A -> exits B.
Proof. intros I (f & v & x & x1 & H & T & Df). exists f, v, x, x1. auto. Qed.

Lemma unch_refl s : unch s s.
Proof. intros f _. reflexivity. Qed.
Lemma unch_trans s s1 s2 : unch s s1 -> unch s1 s2 -> unch s s2.
Proof. intros A B f Df. rewrite (B f Df). apply A. exact Df. Qed.
Lemma unch_facts s s1 x y : facts x = facts s -> facts y = facts s1 -> unch s s1 -> unch x y.
Proof. intros A B U f Df. rewrite A, B. apply U. exact Df. Qed.

Ltac al_open H :=
  let H' := fresh in pose proof H as H';
  destruct H' as [[?Ep [?Esc [?Efo [?Eop ?Emk]]]] [?Ew [?En ?Ed]]].

Ltac al_build :=
  split; [unfold same_frame; simpl; repeat split; congruence |
  split; [simpl; congruence | split; simpl; [first [assumption | intros; congruence] | first [assumption | intros; eauto]]]].

Lemma alike_facts s t x y : alike_but D s t -> same_frame x y -> waiting x = waiting y ->
  facts x = facts s -> facts y = facts t -> alike_but D x y.
Proof.
  intros [_ [_ [N U]]] F W Ex Ey. split; [exact F | split; [exact W | split]]; rewrite Ex, Ey; auto.
Qed.

(* Tells from two states alike. *)
Lemma told_alike_none s t f v : alike_but D s t -> told s f v = None -> told t f v = None.
Proof.
  intros Al. al_open Al. unfold told. rewrite (made_inside_same s t f Eop Emk).
  destruct (made_inside t f && holds_no_hole cells_of f v)%bool; [| reflexivity].
  intros N. destruct (tell_none _ _ _ N) as [w [F I]].
  destruct (tell_fact improve t (fact_code f) v) as [t1|] eqn:T; [exfalso | reflexivity].
  destruct (tell_some _ _ _ _ T) as [_ M].
  assert (ND : ~ D (fact_code f)).
  { intros Df. destruct (Ed _ _ Df F) as [w' [F' U]]. rewrite F' in M. destruct M as [u [I' _]].
    rewrite (conflict_stays improve laws _ _ _ _ I U) in I'. discriminate. }
  rewrite <- (En _ ND), F in M. destruct M as [u [I' _]]. congruence.
Qed.

Lemma told_alike_kept s t f v s1 : alike_but D s t -> told s f v = Some s1 -> ~ D (fact_code f) ->
  exists t1, told t f v = Some t1 /\ alike_but D s1 t1 /\ unch s s1 /\ unch t t1.
Proof.
  intros Al. al_open Al. unfold told. rewrite (made_inside_same s t f Eop Emk).
  destruct (made_inside t f && holds_no_hole cells_of f v)%bool; [| discriminate].
  intros Ts ND.
  destruct (tell_fact improve t (fact_code f) v) as [t1|] eqn:T.
  2:{ destruct (tell_none _ _ _ T) as [w [F I]]. rewrite <- (En _ ND) in F.
      rewrite (tell_none_of _ _ _ _ F I) in Ts. discriminate. }
  exists t1. split; [reflexivity |].
  destruct (tell_some _ _ _ _ Ts) as [Ns Ms]. destruct (tell_some _ _ _ _ T) as [Nt Mt].
  destruct (tell_frame improve _ _ _ _ Ts) as [[Fs1 [Fs2 [Fs3 Fs4]]] [Ws Ps]].
  destruct (tell_frame improve _ _ _ _ T) as [[Ft1 [Ft2 [Ft3 Ft4]]] [Wt Pt]].
  assert (Same : find (facts s1) (fact_code f) = find (facts t1) (fact_code f)).
  { rewrite (En _ ND) in Ms. destruct (find (facts t) (fact_code f)).
    - destruct Ms as [u [I1 E1]], Mt as [u' [I2 E2]]. congruence.
    - congruence. }
  split; [| split].
  - split; [unfold same_frame; repeat split; congruence | split; [congruence | split]].
    + intros g Ng. destruct (Nat.eq_dec g (fact_code f)) as [->|G]; [exact Same |].
      rewrite (Ns g G), (Nt g G). apply En. exact Ng.
    + intros g w Dg. assert (G : g <> fact_code f) by (intros ->; contradiction).
      rewrite (Ns g G), (Nt g G). apply Ed. exact Dg.
  - intros g Dg. assert (G : g <> fact_code f) by (intros ->; contradiction). apply Ns. exact G.
  - intros g Dg. assert (G : g <> fact_code f) by (intros ->; contradiction). apply Nt. exact G.
Qed.

Lemma told_alike_moved s t f v s1 : alike_but D s t -> told s f v = Some s1 -> D (fact_code f) ->
  told t f v = None \/ exists t1, told t f v = Some t1 /\ alike_but D s1 t1.
Proof.
  intros Al. al_open Al. unfold told. rewrite (made_inside_same s t f Eop Emk).
  destruct (made_inside t f && holds_no_hole cells_of f v)%bool; [| discriminate].
  intros Ts Df.
  destruct (tell_fact improve t (fact_code f) v) as [t1|] eqn:T; [right | left; reflexivity].
  exists t1. split; [reflexivity |].
  destruct (tell_some _ _ _ _ Ts) as [Ns Ms]. destruct (tell_some _ _ _ _ T) as [Nt Mt].
  destruct (tell_frame improve _ _ _ _ Ts) as [[Fs1 [Fs2 [Fs3 Fs4]]] [Ws Ps]].
  destruct (tell_frame improve _ _ _ _ T) as [[Ft1 [Ft2 [Ft3 Ft4]]] [Wt Pt]].
  split; [unfold same_frame; repeat split; congruence | split; [congruence | split]].
  - intros g Ng. assert (G : g <> fact_code f) by (intros ->; contradiction).
    rewrite (Ns g G), (Nt g G). apply En. exact Ng.
  - intros g w Dg. destruct (Nat.eq_dec g (fact_code f)) as [->|G].
    + intros E. destruct (find (facts s) (fact_code f)) as [ws|] eqn:Fs.
      * destruct Ms as [u [I1 E1]]. rewrite E1 in E. injection E as <-.
        destruct (Ed _ _ Df Fs) as [wt [Ft U]]. rewrite Ft in Mt. destruct Mt as [u' [I2 E2]].
        exists u'. split; [exact E2 |].
        apply (improve_least improve laws _ _ _ _ _ I1).
        -- eapply up_trans; [exact laws | exact U | eapply improve_up; [exact laws | exact I2]].
        -- eapply improve_up_right; [exact laws | exact I2].
      * rewrite Ms in E. injection E as <-.
        destruct (find (facts t) (fact_code f)) as [wt|].
        -- destruct Mt as [u' [I2 E2]]. exists u'. split; [exact E2 | eapply improve_up_right; [exact laws | exact I2]].
        -- exists v. split; [exact Mt | apply up_refl; exact laws].
    + rewrite (Ns g G), (Nt g G). apply Ed. exact Dg.
Qed.

Lemma code_inj a b : code a = code b -> a = b.
Proof. destruct a, b; simpl; intros E; congruence. Qed.

Lemma filter_same {A} (f g : A -> bool) l : (forall a, f a = g a) -> filter f l = filter g l.
Proof. intros E. induction l as [|a l IH]; simpl; auto. rewrite E, IH. reflexivity. Qed.

Lemma committed_alike s t s1 t1 : alike_but D s t -> alike_but D s1 t1 -> unch s s1 -> unch t t1 ->
  committed declare s s1 = committed declare t t1.
Proof.
  intros Al Al1 U V. al_open Al. al_open Al1. unfold committed. rewrite (staged_same s t Eop), Ew.
  destruct (staged declare t); [reflexivity |]. apply filter_same. intros c.
  destruct (on c) as [f|]; [| reflexivity].
  destruct (Nat.eqb (code (find (facts s1) f)) (code (find (facts s) f))) eqn:A;
  destruct (Nat.eqb (code (find (facts t1) f)) (code (find (facts t) f))) eqn:B; auto; exfalso;
  apply Nat.eqb_eq in A || apply Nat.eqb_eq in B; apply code_inj in A || apply code_inj in B;
  apply Nat.eqb_neq in A || apply Nat.eqb_neq in B.
  - assert (ND : ~ D f) by (intros Df; apply B; rewrite (V f Df); reflexivity).
    apply B. rewrite <- (En _ ND), <- (En0 _ ND), A. reflexivity.
  - assert (ND : ~ D f) by (intros Df; apply A; rewrite (U f Df); reflexivity).
    apply A. rewrite (En _ ND), (En0 _ ND), B. reflexivity.
Qed.

Lemma enter_alike p s t s0 : alike_but D s t -> enter p s = Some s0 ->
  exists t0, enter p t = Some t0 /\ alike_but D s0 t0 /\ facts s0 = facts s /\ facts t0 = facts t.
Proof.
  intros Al. al_open Al. destruct p as [ty|ty va|l va|c va]; simpl; rewrite ?Esc.
  - intros e; inversion e; subst. eexists; split; [reflexivity |]. split; [| auto].
    eapply alike_facts; [exact Al | unfold same_frame; simpl; repeat split; congruence | simpl; congruence | reflexivity | reflexivity].
  - intros e; inversion e; subst. eexists; split; [reflexivity |]. split; [| auto].
    eapply alike_facts; [exact Al | unfold same_frame; simpl; repeat split; congruence | simpl; congruence | reflexivity | reflexivity].
  - destruct (nth_error (scope t) l) as [[ty d [kn|]]|]; intros e; inversion e; subst.
    eexists; split; [reflexivity |]. split; [| auto].
    eapply alike_facts; [exact Al | unfold same_frame; simpl; repeat split; congruence | simpl; congruence | reflexivity | reflexivity].
  - intros e; inversion e; subst. eexists; split; [reflexivity |]. split; [| auto].
    eapply alike_facts; [exact Al | unfold same_frame; simpl; repeat split; congruence | simpl; congruence | reflexivity | reflexivity].
Qed.

Lemma enter_alike_none p s t : alike_but D s t -> enter p s = None -> enter p t = None.
Proof.
  intros Al. al_open Al. destruct p as [ty|ty va|l va|c va]; simpl; rewrite ?Esc; try discriminate.
  destruct (nth_error (scope t) l) as [[? ? []]|]; auto; discriminate.
Qed.

(* A reading that does not wait on a fact of `D` reads the same. *)
Lemma reading_alike s t q o s1 : alike_but D s t -> reading improve final s q = Some (o, s1) ->
  (forall f, o = Stops (Waits f) -> ~ D f) ->
  exists t1, reading improve final t q = Some (o, t1) /\ alike_but D s1 t1 /\ facts s1 = facts s /\ facts t1 = facts t.
Proof.
  intros Al. al_open Al.
  assert (Same : forall x y : outcome, x = y -> exists t1, Some (y, t) = Some (x, t1) /\ alike_but D s t1 /\ facts s = facts s /\ facts t1 = facts t)
    by (intros x y ->; exists t; auto).
  destruct q as [f v|f|k us| |l|l|l|c|kind]; simpl; intros e; try discriminate e; injection e as <- <-; intros W.
  - set (F := fact_code f) in *.
    destruct (find (facts s) F) as [w|] eqn:Fs; [destruct (at_least improve F v w) eqn:A |].
    + apply Same. destruct (find (facts t) F) as [w'|] eqn:Ft; [destruct (at_least improve F v w') eqn:A' |];
        [reflexivity | exfalso | exfalso].
      * assert (ND : ~ D F).
        { intros Df. destruct (Ed _ _ Df Fs) as [w2 [F2 U]]. rewrite Ft in F2. injection F2 as <-.
          apply (at_least_reads_up improve) in A.
          assert (A2 : at_least improve F v w' = true)
            by (apply (at_least_reads_up improve); eapply up_trans; [exact laws | exact A | exact U]).
          congruence. }
        rewrite <- (En _ ND), Fs in Ft. injection Ft as <-. congruence.
      * assert (ND : ~ D F) by (intros Df; destruct (Ed _ _ Df Fs) as [w2 [F2 U]]; congruence).
        rewrite <- (En _ ND), Fs in Ft. congruence.
    + assert (ND : ~ D F) by (apply W; reflexivity). rewrite <- (En _ ND), Fs, A. apply Same; reflexivity.
    + assert (ND : ~ D F) by (apply W; reflexivity). rewrite <- (En _ ND), Fs. apply Same; reflexivity.
  - set (F := fact_code f) in *.
    destruct (find (facts s) F) as [w|] eqn:Fs; [destruct (final F w) eqn:A |].
    + assert (Ft : find (facts t) F = Some w).
      { destruct (find (facts t) F) as [w'|] eqn:Ft.
        - destruct (Nat.eq_dec w' w) as [->|Ne]; [reflexivity | exfalso].
          assert (ND : ~ D F).
          { intros Df. destruct (Ed _ _ Df Fs) as [w2 [F2 U]]. rewrite Ft in F2. injection F2 as <-.
            unfold up in U. apply Ne. exact (kept_final _ _ _ _ A U). }
          rewrite <- (En _ ND), Fs in Ft. congruence.
        - exfalso. assert (ND : ~ D F) by (intros Df; destruct (Ed _ _ Df Fs) as [w2 [F2 U]]; congruence).
          rewrite <- (En _ ND), Fs in Ft. congruence. }
      rewrite Ft, A. apply Same; reflexivity.
    + assert (ND : ~ D F) by (apply W; reflexivity). rewrite <- (En _ ND), Fs, A. apply Same; reflexivity.
    + assert (ND : ~ D F) by (apply W; reflexivity). rewrite <- (En _ ND), Fs. apply Same; reflexivity.
  - rewrite Esc. apply Same; reflexivity.
  - unfold entry. rewrite Esc. apply Same; reflexivity.
  - unfold entry. rewrite Esc. apply Same; reflexivity.
  - unfold entry. rewrite Esc. apply Same; reflexivity.
  - rewrite Efo. apply Same; reflexivity.
  - unfold maker. rewrite Eop, Ep. eexists; split; [reflexivity |]. split; [| auto].
    eapply alike_facts; [exact Al | unfold same_frame; simpl; repeat split; congruence | simpl; congruence | reflexivity | reflexivity].
Qed.

(* Inside an attempt every tell is inside one. *)
Definition flag (e : event) := match e with Told _ _ b _ => b | _ => true end.

Ltac flag_proof scheme :=
  apply (scheme
    (fun b s p e _ => b = true -> flag e = true)
    (fun s p e _ => flag e = true)
    (fun s e _ => flag e = true)
    (fun b s q e _ => b = true -> flag e = true)
    (fun b s q a e _ => b = true -> flag e = true)
    (fun b s q us a e _ => b = true -> flag e = true)
    (fun b s cs e _ => b = true -> flag e = true)); intros; simpl; auto.

Lemma flag_run b s p e : occurs b s p e -> b = true -> flag e = true.
Proof. revert b s p e; flag_proof occurs_induction. Qed.
Lemma flag_tried s p e : occurs_tried s p e -> flag e = true.
Proof. revert s p e; flag_proof occurs_tried_induction. Qed.
Lemma flag_labels s e : occurs_labels s e -> flag e = true.
Proof. revert s e; flag_proof occurs_labels_induction. Qed.
Lemma flag_checked b s q us a e : occurs_checked b s q us a e -> b = true -> flag e = true.
Proof. revert b s q us a e; flag_proof occurs_checked_induction. Qed.

Lemma none_of_clean A : (forall e, A e -> flag e = true) -> tells_clean A -> tells_none A.
Proof. intros F C f v b x x1 H. pose proof (F _ H) as E. simpl in E. subst. apply (C f v x x1 H). Qed.

Definition P_run s p o s1 := forall t b, alike_but D s t -> reads_clean (occurs b s p) -> tells_clean (occurs b s p) ->
  exists o' t1, run t p o' t1 /\ same_run b (occurs b s p) o o' s s1 t t1.
Definition P_tried s p o s1 := forall t, alike_but D s t -> reads_clean (occurs_tried s p) -> tells_clean (occurs_tried s p) ->
  exists t1, tried t p o t1 /\ alike_but D s1 t1 /\ unch s s1 /\ unch t t1.
Definition P_labels s o s1 := forall t, alike_but D s t -> reads_clean (occurs_labels s) -> tells_clean (occurs_labels s) ->
  exists t1, labels improve final cells_of rule declare t o t1 /\ alike_but D s1 t1 /\ unch s s1 /\ unch t t1.
Definition P_asked s q o s1 := forall t b, alike_but D s t -> reads_clean (occurs_asked b s q) -> tells_clean (occurs_asked b s q) ->
  (forall f x1, reading improve final s q = Some (Stops (Waits f), x1) -> ~ D f) ->
  exists o' t1, asked t q o' t1 /\ same_run b (occurs_asked b s q) o o' s s1 t t1.
Definition P_rounds s q a o s1 := forall t b, alike_but D s t -> reads_clean (occurs_rounds b s q a) -> tells_clean (occurs_rounds b s q a) ->
  exists o' t1, rounds improve final cells_of rule declare t q a o' t1 /\ same_run b (occurs_rounds b s q a) o o' s s1 t t1.
Definition P_checked s q us a o s1 := forall t b, alike_but D s t -> reads_clean (occurs_checked b s q us a) ->
  tells_clean (occurs_checked b s q us a) ->
  exists o' t1, checked t q us a o' t1 /\ same_run b (occurs_checked b s q us a) o o' s s1 t t1.
Definition P_wake s cs o s1 := forall t b, alike_but D s t -> reads_clean (occurs_wake b s cs) -> tells_clean (occurs_wake b s cs) ->
  exists o' t1, wake t cs o' t1 /\ same_run b (occurs_wake b s cs) o o' s s1 t t1.

Ltac incl_tac := intros ? ?; eauto with occ.

(* Apply an induction hypothesis to the second state. *)
Ltac go IH t b Al RC TC S :=
  pose proof (IH _ b Al) as S;
  specialize (S ltac:(eapply reads_incl; [| exact RC]; incl_tac));
  specialize (S ltac:(eapply tells_incl; [| exact TC]; incl_tac)).
Ltac go_in IH t Al RC TC S :=
  pose proof (IH _ Al) as S;
  specialize (S ltac:(eapply reads_incl; [| exact RC]; incl_tac));
  specialize (S ltac:(eapply tells_incl; [| exact TC]; incl_tac)).

Ltac exit_tac := right; split; [assumption | split; [assumption | eapply exits_incl; [| eassumption]; incl_tac]].

Ltac unch_get N :=
  repeat match goal with U : tells_none _ -> unch _ _ /\ unch _ _ |- _ =>
    let a := fresh "Ua" in let b := fresh "Ub" in
    destruct (U ltac:(eapply none_incl; [| exact N]; incl_tac)) as [a b]; clear U end.

Ltac unch_close :=
  split; let f := fresh "f" in let Df := fresh "Df" in intros f Df; unfold unch in *;
  repeat match goal with U : forall g, D g -> _ |- _ => specialize (U f Df) end; simpl in *; congruence.



Definition marked {P : Prop} (h : P) := True.

Ltac open_all :=
  repeat match goal with A : alike_but D _ _ |- _ =>
    lazymatch goal with _ : marked A |- _ => fail | _ => idtac end;
    al_open A; assert (marked A) by exact I end.

Ltac al_fin :=
  open_all;
  match goal with A : alike_but D ?x ?y |- alike_but D _ _ =>
    apply (alike_facts x y _ _ A); [unfold same_frame; simpl; repeat split; congruence | simpl; congruence | simpl; congruence | simpl; congruence]
  end.

Ltac fin :=
  left; split; [reflexivity | split; [al_fin | let N := fresh "N" in intros N; unch_get N; unch_close]].

Lemma undo_t s p o s1 : tried s p o s1 -> undo s s1 = with_place s (place s1).
Proof. apply undo_tried. Qed.
Lemma undo_r s v q a o s1 :
  rounds improve final cells_of rule declare (viewed s v) q a o s1 -> undo s (closed s s1) = with_place s (advance (place s)).
Proof. apply undo_closed_rounds. Qed.

Hypothesis D_dec : forall f, D f \/ ~ D f.

Lemma tell_step b s t f v s1 : alike_but D s t -> told s f v = Some s1 -> (b = true -> ~ D (fact_code f)) ->
  (exists t1, told t f v = Some t1 /\ alike_but D s1 t1 /\ (~ D (fact_code f) -> unch s s1 /\ unch t t1)) \/
  (b = false /\ told t f v = None /\ D (fact_code f)).
Proof.
  intros Al Ts B. destruct (D_dec (fact_code f)) as [Df|ND].
  - destruct b; [exfalso; exact (B eq_refl Df) |].
    destruct (told_alike_moved _ _ _ _ _ Al Ts Df) as [N | (t1 & T & A)]; [right; auto |].
    left. exists t1. split; [exact T | split; [exact A | intros ND; contradiction]].
  - left. destruct (told_alike_kept _ _ _ _ _ Al Ts ND) as (t1 & T & A & U & V). exists t1. auto.
Qed.

Ltac ra_tac RC := let Hr := fresh in intros ? ? Hr; eapply RC; [| exact Hr]; eauto with occ.
Ltac ra_none := let Hr := fresh in intros ? ? Hr; simpl in Hr; discriminate Hr.

Ltac exit_tac' := right; split; [assumption | split; [first [assumption | do 3 eexists; reflexivity] | eapply exits_incl; [| eassumption]; incl_tac]].

Ltac in_none S :=
  let N := fresh in
  match type of S with tells_none (occurs true ?s ?p) -> _ =>
    assert (N : tells_none (occurs true s p))
      by (apply none_of_clean; [intros ? ?; eapply flag_run; eauto | eapply tells_incl; [| eassumption]; incl_tac])
  | tells_none (occurs_checked true ?s ?q ?us ?a) -> _ =>
    assert (N : tells_none (occurs_checked true s q us a))
      by (apply none_of_clean; [intros ? ?; eapply flag_checked; eauto | eapply tells_incl; [| eassumption]; incl_tac])
  end; destruct (S N) as [?Ua ?Ub]; clear S N.

Theorem lockstep_all : forall s p o s1, run s p o s1 -> P_run s p o s1.
Proof.
  apply (run_induction improve final cells_of rule declare
    (fun s p o s1 _ => P_run s p o s1) (fun s p o s1 _ => P_tried s p o s1) (fun s o s1 _ => P_labels s o s1)
    (fun s q o s1 _ => P_asked s q o s1) (fun s q a o s1 _ => P_rounds s q a o s1)
    (fun s q us a o s1 _ => P_checked s q us a o s1) (fun s cs o s1 _ => P_wake s cs o s1)).
  - (* run_ret *) intros s r t b Al RC TC. open_all. exists (Gives r), t. split; [constructor | fin].
  - (* run_ask *) intros s q k r s1 o s2 Hn Ha IHa Hk IHk t b Al RC TC. open_all.
    go IHa t b Al RC TC S1. specialize (S1 ltac:(ra_tac RC)).
    destruct S1 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf [Cf Ex]]]).
    + open_all. go IHk t1 b Al1 RC TC S2. destruct S2 as (o2 & t2 & R2 & [[-> [Al2 U2]] | [Bf [Cf Ex]]]).
      * exists o, t2. split; [eapply run_ask; eauto | fin].
      * exists o2, t2. split; [eapply run_ask; eauto | exit_tac'].
    + pose proof Cf as (ca & cb & cp & ->). exists (Stops (Conflict ca cb cp)), t1.
      split; [eapply run_ask_stops; eauto | exit_tac'].
  - (* run_ask_stops *) intros s q k st s1 Hn Ha IHa t b Al RC TC. open_all.
    go IHa t b Al RC TC S1. specialize (S1 ltac:(ra_tac RC)).
    destruct S1 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf [Cf Ex]]]).
    + exists (Stops st), t1. split; [eapply run_ask_stops; eauto | fin].
    + pose proof Cf as (ca & cb & cp & ->). exists (Stops (Conflict ca cb cp)), t1.
      split; [eapply run_ask_stops; eauto | exit_tac'].
  - (* run_ask_not_yet *) intros s q k o s1 Hn Hk IHk t b Al RC TC. open_all.
    assert (Al' : alike_but D (with_place s (advance (place s))) (with_place t (advance (place t)))) by al_fin.
    go IHk (with_place t (advance (place t))) b Al' RC TC S0. destruct S0 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf [Cf Ex]]]).
    + exists o, t1. split; [eapply run_ask_not_yet; eauto | fin].
    + exists o1, t1. split; [eapply run_ask_not_yet; eauto | exit_tac'].
  - (* run_tell *) intros s f v k s1 s2 o s3 Ht Hw IHw Hk IHk t b Al RC TC. open_all.
    destruct (tell_step b s t f v s1 Al Ht ltac:(intros ->; intros Df; eapply TC; [eapply o_tell | exact Ht | exact Df]))
      as [(t1 & Tt & Al1 & U1) | (-> & Tt & Df)].
    + assert (U1' : tells_none (occurs b s (Tell f v k)) -> unch s s1 /\ unch t t1)
        by (intros N; apply U1; intros Df; eapply N; [eapply o_tell | exact Ht | exact Df]). clear U1.
      open_all. assert (Wk : woken t1 (fact_code f) = woken s1 (fact_code f)) by (apply woken_same; congruence).
      go IHw t1 b Al1 RC TC S1. destruct S1 as (o1 & t2 & R1 & [[-> [Al2 U2]] | [Bf [Cf Ex]]]).
      * open_all. go IHk t2 b Al2 RC TC S2. destruct S2 as (o2 & t3 & R2 & [[-> [Al3 U3]] | [Bf [Cf Ex]]]).
        -- exists o, t3. split; [eapply run_tell; [exact Tt | rewrite Wk; exact R1 | exact R2] | fin].
        -- exists o2, t3. split; [eapply run_tell; [exact Tt | rewrite Wk; exact R1 | exact R2] | exit_tac'].
      * pose proof Cf as (ca & cb & cp & ->). exists (Stops (Conflict ca cb cp)), t2.
        split; [eapply run_tell_wake_stops; [exact Tt | rewrite Wk; exact R1] | exit_tac'].
    + exists (Stops (Conflict (fact_code f) v (place t))), t. split; [eapply run_tell_refused; exact Tt |].
      right. split; [reflexivity | split; [do 3 eexists; reflexivity | exists f, v, s, s1; split; [eapply o_tell | split; assumption]]].
  - (* run_tell_wake_stops *) intros s f v k s1 st s2 Ht Hw IHw t b Al RC TC. open_all.
    destruct (tell_step b s t f v s1 Al Ht ltac:(intros ->; intros Df; eapply TC; [eapply o_tell | exact Ht | exact Df]))
      as [(t1 & Tt & Al1 & U1) | (-> & Tt & Df)].
    + assert (U1' : tells_none (occurs b s (Tell f v k)) -> unch s s1 /\ unch t t1)
        by (intros N; apply U1; intros Df; eapply N; [eapply o_tell | exact Ht | exact Df]). clear U1.
      open_all. assert (Wk : woken t1 (fact_code f) = woken s1 (fact_code f)) by (apply woken_same; congruence).
      go IHw t1 b Al1 RC TC S1. destruct S1 as (o1 & t2 & R1 & [[-> [Al2 U2]] | [Bf [Cf Ex]]]).
      * exists (Stops st), t2. split; [eapply run_tell_wake_stops; [exact Tt | rewrite Wk; exact R1] | fin].
      * pose proof Cf as (ca & cb & cp & ->). exists (Stops (Conflict ca cb cp)), t2.
        split; [eapply run_tell_wake_stops; [exact Tt | rewrite Wk; exact R1] | exit_tac'].
    + exists (Stops (Conflict (fact_code f) v (place t))), t. split; [eapply run_tell_refused; exact Tt |].
      right. split; [reflexivity | split; [do 3 eexists; reflexivity | exists f, v, s, s1; split; [eapply o_tell | split; assumption]]].
  - (* run_tell_refused *) intros s f v k Ht t b Al RC TC. open_all.
    exists (Stops (Conflict (fact_code f) v (place s))), t. split; [rewrite Ep; eapply run_tell_refused; eapply told_alike_none; eauto | fin].
  - (* run_check *) intros s q us a k s1 o s2 Hs Hc IHc Hk IHk t b Al RC TC. open_all.
    go IHc t b Al RC TC S1. destruct S1 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf [Cf Ex]]]).
    + go IHk t1 b Al1 RC TC S2. destruct S2 as (o2 & t2 & R2 & [[-> [Al2 U2]] | [Bf [Cf Ex]]]).
      * exists o, t2. split; [eapply run_check; eauto | fin].
      * exists o2, t2. split; [eapply run_check; eauto | exit_tac'].
    + pose proof Cf as (ca & cb & cp & ->). exists (Stops (Conflict ca cb cp)), t1.
      split; [eapply run_check_stops; eauto | exit_tac'].
  - (* run_check_stops *) intros s q us a k st s1 Hs Hc IHc t b Al RC TC. open_all.
    go IHc t b Al RC TC S1. destruct S1 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf [Cf Ex]]]).
    + exists (Stops st), t1. split; [eapply run_check_stops; eauto | fin].
    + pose proof Cf as (ca & cb & cp & ->). exists (Stops (Conflict ca cb cp)), t1.
      split; [eapply run_check_stops; eauto | exit_tac'].
  - (* run_check_later *) intros s q us a k o s1 Hs Hk IHk t b Al RC TC. open_all.
    assert (Al' : alike_but D (keep (with_place s (advance (place s))) (Pending q a None (scope s) (forces s) (open s) us (place s)))
                              (keep (with_place t (advance (place t))) (Pending q a None (scope t) (forces t) (open t) us (place t))))
      by al_fin.
    go IHk t b Al' RC TC S0. destruct S0 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf [Cf Ex]]]).
    + exists o, t1. split; [eapply run_check_later; eauto | fin].
    + exists o1, t1. split; [eapply run_check_later; eauto | exit_tac'].
  - (* run_put *) intros s p body k s0 r s1 o s2 He Hb IHb Hk IHk t b Al RC TC. open_all.
    destruct (enter_alike p s t s0 Al He) as (t0 & Te & Al0 & F0 & G0).
    go IHb t0 b Al0 RC TC S1. destruct S1 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf [Cf Ex]]]).
    + assert (Al' : alike_but D (restore s s1) (restore t t1)) by al_fin.
      go IHk t b Al' RC TC S2. destruct S2 as (o2 & t2 & R2 & [[-> [Al2 U2]] | [Bf [Cf Ex]]]).
      * exists o, t2. split; [eapply run_put; eauto | fin].
      * exists o2, t2. split; [eapply run_put; eauto | exit_tac'].
    + pose proof Cf as (ca & cb & cp & ->). exists (Stops (Conflict ca cb cp)), (restore t t1).
      split; [eapply run_put_stops; eauto | exit_tac'].
  - (* run_put_stops *) intros s p body k s0 st s1 He Hb IHb t b Al RC TC. open_all.
    destruct (enter_alike p s t s0 Al He) as (t0 & Te & Al0 & F0 & G0).
    go IHb t0 b Al0 RC TC S1. destruct S1 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf [Cf Ex]]]).
    + exists (Stops st), (restore t t1). split; [eapply run_put_stops; eauto | fin].
    + pose proof Cf as (ca & cb & cp & ->). exists (Stops (Conflict ca cb cp)), (restore t t1).
      split; [eapply run_put_stops; eauto | exit_tac'].
  - (* run_put_refused *) intros s p body k o s2 He Hk IHk t b Al RC TC. open_all.
    go IHk t b Al RC TC S0. destruct S0 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf [Cf Ex]]]).
    + exists o, t1. split; [eapply run_put_refused; [eapply enter_alike_none; eauto | eauto] | fin].
    + exists o1, t1. split; [eapply run_put_refused; [eapply enter_alike_none; eauto | eauto] | exit_tac'].
  - (* run_attempt_ok *) intros s body k v s1 s2 o s3 Ht IHt Hw IHw Hk IHk t b Al RC TC. open_all.
    go_in IHt t Al RC TC S1. destruct S1 as (t1 & R1 & Al1 & Ua1 & Ub1).
    pose proof (committed_alike s t s1 t1 Al Al1 Ua1 Ub1) as Cm.
    go IHw t1 b Al1 RC TC S2. destruct S2 as (o2 & t2 & R2 & [[-> [Al2 U2]] | [Bf [Cf Ex]]]).
    + go IHk t2 b Al2 RC TC S3. destruct S3 as (o3 & t3 & R3 & [[-> [Al3 U3]] | [Bf [Cf Ex]]]).
      * exists o, t3. split; [eapply run_attempt_ok; [exact R1 | rewrite <- Cm; exact R2 | exact R3] | fin].
      * exists o3, t3. split; [eapply run_attempt_ok; [exact R1 | rewrite <- Cm; exact R2 | exact R3] | exit_tac'].
    + pose proof Cf as (ca & cb & cp & ->). exists (Stops (Conflict ca cb cp)), t2.
      split; [eapply run_attempt_wake_stops; [exact R1 | rewrite <- Cm; exact R2] | exit_tac'].
  - (* run_attempt_wake_stops *) intros s body k v s1 st s2 Ht IHt Hw IHw t b Al RC TC. open_all.
    go_in IHt t Al RC TC S1. destruct S1 as (t1 & R1 & Al1 & Ua1 & Ub1).
    pose proof (committed_alike s t s1 t1 Al Al1 Ua1 Ub1) as Cm.
    go IHw t1 b Al1 RC TC S2. destruct S2 as (o2 & t2 & R2 & [[-> [Al2 U2]] | [Bf [Cf Ex]]]).
    + exists (Stops st), t2. split; [eapply run_attempt_wake_stops; [exact R1 | rewrite <- Cm; exact R2] | fin].
    + pose proof Cf as (ca & cb & cp & ->). exists (Stops (Conflict ca cb cp)), t2.
      split; [eapply run_attempt_wake_stops; [exact R1 | rewrite <- Cm; exact R2] | exit_tac'].
  - (* run_attempt_refused *) intros s body k d s1 o s2 Ht IHt Hk IHk t b Al RC TC. open_all.
    go_in IHt t Al RC TC S1. destruct S1 as (t1 & R1 & Al1 & Ua1 & Ub1).
    assert (Fs : facts (undo s s1) = facts s) by (rewrite (undo_t _ _ _ _ Ht); reflexivity).
    assert (Ft : facts (undo t t1) = facts t) by (rewrite (undo_t _ _ _ _ R1); reflexivity).
    assert (Al' : alike_but D (undo s s1) (undo t t1))
      by (rewrite (undo_t _ _ _ _ Ht), (undo_t _ _ _ _ R1); al_fin).
    go IHk t b Al' RC TC S2. destruct S2 as (o2 & t2 & R2 & [[-> [Al2 U2]] | [Bf [Cf Ex]]]).
    + exists o, t2. split; [eapply run_attempt_refused; eauto | fin].
    + exists o2, t2. split; [eapply run_attempt_refused; eauto | exit_tac'].
  - (* run_attempt_conflict *) intros s body k ca cb cp s1 o s2 Ht IHt Hk IHk t b Al RC TC. open_all.
    go_in IHt t Al RC TC S1. destruct S1 as (t1 & R1 & Al1 & Ua1 & Ub1).
    assert (Fs : facts (undo s s1) = facts s) by (rewrite (undo_t _ _ _ _ Ht); reflexivity).
    assert (Ft : facts (undo t t1) = facts t) by (rewrite (undo_t _ _ _ _ R1); reflexivity).
    assert (Al' : alike_but D (undo s s1) (undo t t1))
      by (rewrite (undo_t _ _ _ _ Ht), (undo_t _ _ _ _ R1); al_fin).
    go IHk t b Al' RC TC S2. destruct S2 as (o2 & t2 & R2 & [[-> [Al2 U2]] | [Bf [Cf Ex]]]).
    + exists o, t2. split; [eapply run_attempt_conflict; eauto | fin].
    + exists o2, t2. split; [eapply run_attempt_conflict; eauto | exit_tac'].
  - (* run_attempt_stops *) intros s body k st s1 Ht IHt Hnc t b Al RC TC. open_all.
    go_in IHt t Al RC TC S1. destruct S1 as (t1 & R1 & Al1 & Ua1 & Ub1).
    assert (Fs : facts (undo s s1) = facts s) by (rewrite (undo_t _ _ _ _ Ht); reflexivity).
    assert (Ft : facts (undo t t1) = facts t) by (rewrite (undo_t _ _ _ _ R1); reflexivity).
    assert (Al' : alike_but D (undo s s1) (undo t t1))
      by (rewrite (undo_t _ _ _ _ Ht), (undo_t _ _ _ _ R1); al_fin).
    exists (Stops st), (undo t t1). split; [eapply run_attempt_stops; eauto | fin].
  - (* tried_trial *) intros s body o s1 Hst Hr IHr t Al RC TC. open_all.
    go IHr t true Al RC TC S0. destruct S0 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf _]]); [| discriminate Bf].
    in_none U1. open_all. exists t1. split; [| split; [exact Al1 | auto]].
    rewrite (settled_same s1 t1 o) by congruence. apply tried_trial; [rewrite <- (staged_same s t) by congruence; exact Hst | exact R1].
  - (* tried_frame *) intros s body v s1 o s2 Hst Hr IHr Hl IHl t Al RC TC. open_all.
    assert (Al' : alike_but D (framed s) (framed t)) by al_fin.
    go IHr t true Al' RC TC S0. destruct S0 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf _]]); [| discriminate Bf].
    in_none U1. go_in IHl t1 Al1 RC TC S2. destruct S2 as (t2 & R2 & Al2 & Uc & Ud). open_all.
    exists (rejoined t t2). split.
    + rewrite (settled_same s2 t2) by congruence. eapply tried_frame; [rewrite <- (staged_same s t) by congruence; exact Hst | exact R1 | exact R2].
    + split; [al_fin | unch_close].
  - (* tried_frame_back *) intros s body o s1 Hst Hr IHr Hno t Al RC TC. open_all.
    assert (Al' : alike_but D (framed s) (framed t)) by al_fin.
    go IHr t true Al' RC TC S0. destruct S0 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf _]]); [| discriminate Bf].
    in_none U1. open_all. exists (rejoined t t1). split.
    + rewrite (settled_same s1 t1) by congruence. eapply tried_frame_back; [rewrite <- (staged_same s t) by congruence; exact Hst | exact R1 | exact Hno].
    + split; [al_fin | unch_close].
  - (* labels_done *) intros s Hw t Al RC TC. open_all. exists t. split; [apply labels_done; congruence |].
    split; [exact Al | split; apply unch_refl].
  - (* labels_waits *) intros s f Hb t Al RC TC. open_all. exists t. split; [apply labels_waits; rewrite <- Hb; symmetry; apply blocked_same; congruence |].
    split; [exact Al | split; apply unch_refl].
  - (* labels_next *) intros s c s1 o s2 Hwo Hni Hc IHc Hl IHl t Al RC TC. open_all.
    assert (Al' : alike_but D (rescope s c) (rescope t c)) by al_fin.
    go IHc t true Al' RC TC S0. destruct S0 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf _]]); [| discriminate Bf].
    in_none U1. assert (Alb : alike_but D (back s s1) (back t t1)) by al_fin.
    go_in IHl t Alb RC TC S2. destruct S2 as (t2 & R2 & Al2 & Uc & Ud).
    exists t2. split; [| split; [exact Al2 | unch_close]].
    eapply labels_next; [rewrite <- Ew, <- (waits_outside_same s t) by congruence; exact Hwo | rewrite <- Ew; exact Hni | exact R1 | exact R2].
  - (* labels_stops *) intros s c st s1 Hwo Hni Hc IHc t Al RC TC. open_all.
    assert (Al' : alike_but D (rescope s c) (rescope t c)) by al_fin.
    go IHc t true Al' RC TC S0. destruct S0 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf _]]); [| discriminate Bf].
    in_none U1. exists (back t t1). split; [| split; [al_fin | unch_close]].
    eapply labels_stops; [rewrite <- Ew, <- (waits_outside_same s t) by congruence; exact Hwo | rewrite <- Ew; exact Hni | exact R1].
  - (* asked_here *) intros s q o s1 Hr t b Al RC TC RA. open_all.
    destruct (reading_alike s t q o s1 Al Hr ltac:(intros ? ->; eapply RA; exact Hr)) as (t1 & Tr & Al1 & F1 & G1).
    exists o, t1. split; [apply asked_here; exact Tr | fin].
  - (* asked_ruled *) intros s q us v r s1 Hv Hf Hr IHr Hk t b Al RC TC RA. open_all.
    assert (Al' : alike_but D (viewed s v) (viewed t v)) by al_fin.
    go IHr t b Al' RC TC S0. destruct S0 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf [Cf Ex]]]).
    + open_all. pose proof (undo_r _ _ _ _ _ _ Hr) as Us. pose proof (undo_r _ _ _ _ _ _ R1) as Ut.
      exists (Gives (match r with Ok w => if passes (declare q) w then Ok w else Refused not_passed | _ => r end)),
        (if refused r then undo t (closed t t1) else closed t t1).
      split.
      * eapply asked_ruled; [rewrite <- Esc; exact Hv | rewrite <- Eop; exact Hf | exact R1 |].
        rewrite <- Ep, <- Eop, <- Ew0. exact Hk.
      * destruct (refused r); rewrite ?Us, ?Ut; fin.
    + pose proof Cf as (ca & cb & cp & ->). exists (Stops (Conflict ca cb cp)), (undo t (closed t t1)).
      split; [eapply asked_ruled_stops; [rewrite <- Esc; exact Hv | rewrite <- Eop; exact Hf | exact R1] | exit_tac'].
  - (* asked_ruled_unsettled *) intros s q us v d s1 c Hv Hf Hr IHr Hk t b Al RC TC RA. open_all.
    assert (Al' : alike_but D (viewed s v) (viewed t v)) by al_fin.
    go IHr t b Al' RC TC S0. destruct S0 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf [Cf Ex]]]).
    + open_all. pose proof (undo_r _ _ _ _ _ _ Hr) as Us. pose proof (undo_r _ _ _ _ _ _ R1) as Ut.
      exists (Stops (Waits c)), (undo t (closed t t1)). split.
      * eapply asked_ruled_unsettled; [rewrite <- Esc; exact Hv | rewrite <- Eop; exact Hf | exact R1 |].
        rewrite <- Ep, <- Eop, <- Ew0. exact Hk.
      * rewrite Us, Ut. fin.
    + pose proof Cf as (ca & cb & cp & ->). exists (Stops (Conflict ca cb cp)), (undo t (closed t t1)).
      split; [eapply asked_ruled_stops; [rewrite <- Esc; exact Hv | rewrite <- Eop; exact Hf | exact R1] | exit_tac'].
  - (* asked_ruled_stops *) intros s q us v st s1 Hv Hf Hr IHr t b Al RC TC RA. open_all.
    assert (Al' : alike_but D (viewed s v) (viewed t v)) by al_fin.
    go IHr t b Al' RC TC S0. destruct S0 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf [Cf Ex]]]).
    + open_all. pose proof (undo_r _ _ _ _ _ _ Hr) as Us. pose proof (undo_r _ _ _ _ _ _ R1) as Ut.
      exists (Stops st), (undo t (closed t t1)). split.
      * eapply asked_ruled_stops; [rewrite <- Esc; exact Hv | rewrite <- Eop; exact Hf | exact R1].
      * rewrite Us, Ut. fin.
    + pose proof Cf as (ca & cb & cp & ->). exists (Stops (Conflict ca cb cp)), (undo t (closed t t1)).
      split; [eapply asked_ruled_stops; [rewrite <- Esc; exact Hv | rewrite <- Eop; exact Hf | exact R1] | exit_tac'].
  - (* asked_cycle *) intros s q us v a Hv Hf t b Al RC TC RA. open_all.
    exists (Gives (Ok a)), (with_place t (advance (place t))).
    split; [eapply asked_cycle; [rewrite <- Esc; exact Hv | rewrite <- Eop; exact Hf] | fin].
  - (* asked_cycle_refused *) intros s q us v Hv Hf t b Al RC TC RA. open_all.
    exists (Gives (Refused asks_itself)), (with_place t (advance (place t))).
    split; [eapply asked_cycle_refused; [rewrite <- Esc; exact Hv | rewrite <- Eop; exact Hf] | fin].
  - (* asked_no_view *) intros s q us Hv t b Al RC TC RA. open_all.
    exists (Gives (Refused no_entry)), (with_place t (advance (place t))).
    split; [eapply asked_no_view; rewrite <- Esc; exact Hv | fin].
  - (* rounds_found *) intros s q a r s1 Hr IHr Hj t b Al RC TC. open_all.
    assert (Al' : alike_but D (opened (key_of q (scope s)) a s) (opened (key_of q (scope s)) a t)) by al_fin.
    go IHr t b Al' RC TC S0. destruct S0 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf [Cf Ex]]]).
    + exists (Gives r), t1. split; [eapply rounds_found; [rewrite <- Esc; exact R1 | exact Hj] | fin].
    + pose proof Cf as (ca & cb & cp & ->). exists (Stops (Conflict ca cb cp)), t1.
      split; [eapply rounds_stops; rewrite <- Esc; exact R1 | exit_tac'].
  - (* rounds_again *) intros s q x v s1 y o s2 Hr IHr Hj Hy Hk Hr2 IHr2 t b Al RC TC. open_all.
    assert (Al' : alike_but D (opened (key_of q (scope s)) (Some x) s) (opened (key_of q (scope s)) (Some x) t)) by al_fin.
    go IHr t b Al' RC TC S0. destruct S0 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf [Cf Ex]]]).
    + open_all. go IHr2 t b Al RC TC S2. destruct S2 as (o2 & t2 & R2 & [[-> [Al2 U2]] | [Bf [Cf Ex]]]).
      * exists o, t2. split; [| fin].
        eapply rounds_again; [rewrite <- Esc; exact R1 | exact Hj | exact Hy | | exact R2].
        rewrite <- Ep, <- Esc, <- Eop, <- Ew0. exact Hk.
      * exists o2, t2. split; [| exit_tac'].
        eapply rounds_again; [rewrite <- Esc; exact R1 | exact Hj | exact Hy | | exact R2].
        rewrite <- Ep, <- Esc, <- Eop, <- Ew0. exact Hk.
    + pose proof Cf as (ca & cb & cp & ->). exists (Stops (Conflict ca cb cp)), t1.
      split; [eapply rounds_stops; rewrite <- Esc; exact R1 | exit_tac'].
  - (* rounds_unsettled *) intros s q x v s1 y c Hr IHr Hj Hy Hk t b Al RC TC. open_all.
    assert (Al' : alike_but D (opened (key_of q (scope s)) (Some x) s) (opened (key_of q (scope s)) (Some x) t)) by al_fin.
    go IHr t b Al' RC TC S0. destruct S0 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf [Cf Ex]]]).
    + open_all. exists (Stops (Waits c)), t1. split; [| fin].
      eapply rounds_unsettled; [rewrite <- Esc; exact R1 | exact Hj | exact Hy |].
      rewrite <- Ep, <- Esc, <- Eop, <- Ew0. exact Hk.
    + pose proof Cf as (ca & cb & cp & ->). exists (Stops (Conflict ca cb cp)), t1.
      split; [eapply rounds_stops; rewrite <- Esc; exact R1 | exit_tac'].
  - (* rounds_stops *) intros s q a st s1 Hr IHr t b Al RC TC. open_all.
    assert (Al' : alike_but D (opened (key_of q (scope s)) a s) (opened (key_of q (scope s)) a t)) by al_fin.
    go IHr t b Al' RC TC S0. destruct S0 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf [Cf Ex]]]).
    + exists (Stops st), t1. split; [eapply rounds_stops; rewrite <- Esc; exact R1 | fin].
    + pose proof Cf as (ca & cb & cp & ->). exists (Stops (Conflict ca cb cp)), t1.
      split; [eapply rounds_stops; rewrite <- Esc; exact R1 | exit_tac'].
  - (* checked_now *) intros s q us a r s1 Ha IHa Hg t b Al RC TC. open_all.
    go IHa t b Al RC TC S0. specialize (S0 ltac:(ra_none)).
    destruct S0 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf [Cf Ex]]]).
    + exists (Gives (Ok 0)), t1. split; [eapply checked_now; eauto | fin].
    + pose proof Cf as (ca & cb & cp & ->). exists (Stops (Conflict ca cb cp)), t1.
      split; [eapply checked_stops; [exact R1 | intros ? ?; discriminate] | exit_tac'].
  - (* checked_fails *) intros s q us a r s1 Ha IHa Hg t b Al RC TC. open_all.
    go IHa t b Al RC TC S0. specialize (S0 ltac:(ra_none)).
    destruct S0 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf [Cf Ex]]]).
    + exists (Stops (Conflict q a (place t))), t1. rewrite Ep. split; [eapply checked_fails; eauto | fin].
    + pose proof Cf as (ca & cb & cp & ->). exists (Stops (Conflict ca cb cp)), t1.
      split; [eapply checked_stops; [exact R1 | intros ? ?; discriminate] | exit_tac'].
  - (* checked_kept *) intros s q us a f s1 Ha IHa t b Al RC TC. open_all.
    go IHa t b Al RC TC S0. specialize (S0 ltac:(ra_none)).
    destruct S0 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf [Cf Ex]]]).
    + exists (Gives (Ok 0)), (keep (with_place t (advance (place t))) (Pending q a (Some f) (scope t) (forces t) (open t) us (place t))).
      split; [eapply checked_kept; eauto |]. left. split; [reflexivity | split; [al_fin | intros _; unch_close]].
    + pose proof Cf as (ca & cb & cp & ->). exists (Stops (Conflict ca cb cp)), t1.
      split; [eapply checked_stops; [exact R1 | intros ? ?; discriminate] | exit_tac'].
  - (* checked_stops *) intros s q us a st s1 Ha IHa Hnw t b Al RC TC. open_all.
    go IHa t b Al RC TC S0. specialize (S0 ltac:(ra_none)).
    destruct S0 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf [Cf Ex]]]).
    + exists (Stops st), t1. split; [eapply checked_stops; eauto | fin].
    + pose proof Cf as (ca & cb & cp & ->). exists (Stops (Conflict ca cb cp)), t1.
      split; [eapply checked_stops; [exact R1 | intros ? ?; discriminate] | exit_tac'].
  - (* wake_none *) intros s t b Al RC TC. open_all. exists (Gives (Ok 0)), t. split; [constructor | fin].
  - (* wake_gone *) intros s c cs o s1 Hk Hw IHw t b Al RC TC. open_all.
    go IHw t b Al RC TC S0. destruct S0 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf [Cf Ex]]]).
    + exists o, t1. split; [eapply wake_gone; [rewrite <- (still_kept_same s t) by congruence; exact Hk | exact R1] | fin].
    + exists o1, t1. split; [eapply wake_gone; [rewrite <- (still_kept_same s t) by congruence; exact Hk | exact R1] | exit_tac'].
  - (* wake_ready *) intros s c cs o s1 Hk Hst Hw IHw t b Al RC TC. open_all.
    assert (Al' : alike_but D (readied s c) (readied t c)) by al_fin.
    go IHw t b Al' RC TC S0. destruct S0 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf [Cf Ex]]]).
    + exists o, t1. split; [eapply wake_ready; [rewrite <- (still_kept_same s t) by congruence; exact Hk | exact Hst | exact R1] | fin].
    + exists o1, t1. split; [eapply wake_ready; [rewrite <- (still_kept_same s t) by congruence; exact Hk | exact Hst | exact R1] | exit_tac'].
  - (* wake_some *) intros s c cs s1 o s2 Hk Hst Hc IHc Hw IHw t b Al RC TC. open_all.
    assert (Al' : alike_but D (rescope s c) (rescope t c)) by al_fin.
    go IHc t b Al' RC TC S0. destruct S0 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf [Cf Ex]]]).
    + assert (Alb : alike_but D (back s s1) (back t t1)) by al_fin.
      go IHw t b Alb RC TC S2. destruct S2 as (o2 & t2 & R2 & [[-> [Al2 U2]] | [Bf [Cf Ex]]]).
      * exists o, t2. split; [eapply wake_some; [rewrite <- (still_kept_same s t) by congruence; exact Hk | exact Hst | exact R1 | exact R2] | fin].
      * exists o2, t2. split; [eapply wake_some; [rewrite <- (still_kept_same s t) by congruence; exact Hk | exact Hst | exact R1 | exact R2] | exit_tac'].
    + pose proof Cf as (ca & cb & cp & ->). exists (Stops (Conflict ca cb cp)), (back t t1).
      split; [eapply wake_stops; [rewrite <- (still_kept_same s t) by congruence; exact Hk | exact Hst | exact R1] | exit_tac'].
  - (* wake_stops *) intros s c cs st s1 Hk Hst Hc IHc t b Al RC TC. open_all.
    assert (Al' : alike_but D (rescope s c) (rescope t c)) by al_fin.
    go IHc t b Al' RC TC S0. destruct S0 as (o1 & t1 & R1 & [[-> [Al1 U1]] | [Bf [Cf Ex]]]).
    + exists (Stops st), (back t t1). split; [eapply wake_stops; [rewrite <- (still_kept_same s t) by congruence; exact Hk | exact Hst | exact R1] | fin].
    + pose proof Cf as (ca & cb & cp & ->). exists (Stops (Conflict ca cb cp)), (back t t1).
      split; [eapply wake_stops; [rewrite <- (still_kept_same s t) by congruence; exact Hk | exact Hst | exact R1] | exit_tac'].
Qed.


End Lockstep.


(* ------------------------------------------- a read that waits stops *)

(* In a run that keeps no check, nothing catches a wait: a read that
   waits makes the outcome that wait. *)
Ltac wp_det :=
  repeat match goal with
  | H1 : Design.run _ _ _ _ _ ?s ?p _ _, H2 : Design.run _ _ _ _ _ ?s ?p _ _ |- _ =>
      let E1 := fresh in let E2 := fresh in destruct (det_run _ _ _ _ _ _ H1 H2) as [E1 E2]; clear H2; subst;
      try discriminate E1; try (injection E1; clear E1; intros; subst)
  | H1 : Design.tried _ _ _ _ _ ?s ?p _ _, H2 : Design.tried _ _ _ _ _ ?s ?p _ _ |- _ =>
      let E1 := fresh in let E2 := fresh in destruct (det_tried _ _ _ _ _ _ H1 H2) as [E1 E2]; clear H2; subst;
      try discriminate E1; try (injection E1; clear E1; intros; subst)
  | H1 : Design.asked _ _ _ _ _ ?s ?p _ _, H2 : Design.asked _ _ _ _ _ ?s ?p _ _ |- _ =>
      let E1 := fresh in let E2 := fresh in destruct (det_asked _ _ _ _ _ _ H1 H2) as [E1 E2]; clear H2; subst;
      try discriminate E1; try (injection E1; clear E1; intros; subst)
  | H1 : Design.checked _ _ _ _ _ ?s ?q ?us ?a _ _, H2 : Design.checked _ _ _ _ _ ?s ?q ?us ?a _ _ |- _ =>
      let E1 := fresh in let E2 := fresh in destruct (det_checked _ _ _ _ _ _ _ _ H1 H2) as [E1 E2]; clear H2; subst;
      try discriminate E1; try (injection E1; clear E1; intros; subst)
  | H1 : Design.wake _ _ _ _ _ ?s ?p _ _, H2 : Design.wake _ _ _ _ _ ?s ?p _ _ |- _ =>
      let E1 := fresh in let E2 := fresh in destruct (det_wake _ _ _ _ _ _ H1 H2) as [E1 E2]; clear H2; subst;
      try discriminate E1; try (injection E1; clear E1; intros; subst)
  | H : ?a = Some _, H' : ?a = Some _ |- _ => rewrite H in H'; injection H'; clear H'; intros; subst
  | H : ?a = Some _, H' : ?a = None |- _ => rewrite H in H'; discriminate H'
  | H : ?a = true, H' : ?a = false |- _ => rewrite H in H'; discriminate H'
  end.

Lemma asked_reading s q o s1 o' x : asked s q o s1 -> reading improve final s q = Some (o', x) -> o = o'.
Proof. intros H; inversion H; subst; simpl; intros E; congruence. Qed.

Ltac wp_ih K :=
  repeat match goal with
  | IH : forall (b : bool) q x f x1, _ -> _ -> _ -> _ = Stops (Waits _), Hocc : _ (Asked _ _), Hr : reading _ _ _ _ = _ |- _ =>
      let E := fresh in pose proof (IH _ _ _ _ _ Hocc Hr) as E; specialize (E ltac:(keeps_sub K)); clear IH;
      first [discriminate E | subst | injection E; clear E; intros; subst]
  | IH : forall q x f x1, _ -> _ -> _ -> _ = Stops (Waits _), Hocc : _ (Asked _ _), Hr : reading _ _ _ _ = _ |- _ =>
      let E := fresh in pose proof (IH _ _ _ _ Hocc Hr) as E; specialize (E ltac:(keeps_sub K)); clear IH;
      first [discriminate E | subst | injection E; clear E; intros; subst]
  end.

Ltac wp_close K :=
  try reflexivity;
  try (exfalso; lia);
  try (exfalso; eapply K; eauto with occ; fail);
  try (match goal with H : asked _ ?q ?o _, Hr : reading _ _ _ ?q = Some _ |- _ =>
         let E := fresh in pose proof (asked_reading _ _ _ _ _ _ H Hr) as E; congruence end);
  try (match goal with H : reading _ _ _ (Ruled _ _) = _ |- _ => simpl in H; discriminate H end);
  try (match goal with H : forall a b p, ?t <> Conflict a b p |- _ => exfalso; eapply H; reflexivity end);
  try (match goal with H : forall v, ?o <> Gives (Ok v) |- _ => exfalso; eapply H; reflexivity end);
  try (match goal with H : blocked _ ?s = Some _, H' : waits_outside ?s (waiting ?s) = None, H'' : next_item _ (waiting ?s) = Some _ |- _ =>
         rewrite (blocked_none _ _ H' H'') in H; discriminate H end);
  try (match goal with H : waiting ?s = [], H' : next_item _ (waiting ?s) = Some _ |- _ => rewrite H in H'; discriminate H' end);
  try (match goal with H : join_of _ ?x ?v = Some ?x, H' : join_of _ ?x ?v = Some ?y, H'' : ?y <> ?x |- _ =>
         rewrite H in H'; injection H'; intros; subst; contradiction end);
  try congruence.

Ltac wp_proof scheme :=
  apply (scheme improve final cells_of rule declare
    (fun s p o s1 _ => forall b q x f x1, occurs b s p (Asked q x) -> reading improve final x q = Some (Stops (Waits f), x1) ->
       (forall q' y, ~ occurs b s p (Kept q' y)) -> o = Stops (Waits f))
    (fun s p o s1 _ => forall q x f x1, occurs_tried s p (Asked q x) -> reading improve final x q = Some (Stops (Waits f), x1) ->
       (forall q' y, ~ occurs_tried s p (Kept q' y)) -> o = Stops (Waits f))
    (fun s o s1 _ => forall q x f x1, occurs_labels s (Asked q x) -> reading improve final x q = Some (Stops (Waits f), x1) ->
       (forall q' y, ~ occurs_labels s (Kept q' y)) -> o = Stops (Waits f))
    (fun s q0 o s1 _ => forall b q x f x1, occurs_asked b s q0 (Asked q x) -> reading improve final x q = Some (Stops (Waits f), x1) ->
       (forall q' y, ~ occurs_asked b s q0 (Kept q' y)) -> o = Stops (Waits f))
    (fun s q0 a o s1 _ => forall b q x f x1, occurs_rounds b s q0 a (Asked q x) -> reading improve final x q = Some (Stops (Waits f), x1) ->
       (forall q' y, ~ occurs_rounds b s q0 a (Kept q' y)) -> o = Stops (Waits f))
    (fun s q0 us a o s1 _ => forall b q x f x1, occurs_checked b s q0 us a (Asked q x) -> reading improve final x q = Some (Stops (Waits f), x1) ->
       (forall q' y, ~ occurs_checked b s q0 us a (Kept q' y)) -> o = Stops (Waits f))
    (fun s cs o s1 _ => forall b q x f x1, occurs_wake b s cs (Asked q x) -> reading improve final x q = Some (Stops (Waits f), x1) ->
       (forall q' y, ~ occurs_wake b s cs (Kept q' y)) -> o = Stops (Waits f)));
  intros; match goal with K : forall _ _, ~ _, Ho : _ (Asked _ _) |- _ =>
    inversion Ho; subst; wp_det; wp_ih K; wp_close K end.

Theorem wait_stops s p o s1 b q x f x1 : run s p o s1 -> occurs b s p (Asked q x) ->
  reading improve final x q = Some (Stops (Waits f), x1) -> (forall q' y, ~ occurs b s p (Kept q' y)) -> o = Stops (Waits f).
Proof.
  intros H; revert b q x f x1; revert s p o s1 H. wp_proof run_induction.
Qed.


(* ------------------------------------------ where a tell can stand *)

Ltac frame_auto :=
  unfold frame_same, opened_on in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H | H : exists _, _ |- _ => destruct H end;
  unfold frame_same, restore, undo, closed, opened, viewed, keep, with_place, framed, rejoined, back, readied in *; simpl in *;
  repeat split; congruence.

Ltac extent_cases :=
  intros; try frame_auto;
  try (match goal with e : told _ _ _ = Some _ |- _ => destruct (tell_frame improve _ _ _ _ (told_tell _ _ _ _ _ _ e)) as [[? [? [? ?]]] _] end; frame_auto);
  try (match goal with e : enter _ _ = Some _ |- _ => destruct (enter_open _ _ _ e) as [? [_ [_ [_ ?]]]] end; frame_auto);
  try (match goal with e : reading _ _ _ ?qq = Some _ |- _ => destruct qq; simpl in e; inversion e; subst; frame_auto end);
  try (match goal with |- context [refused ?r] => destruct (refused r); frame_auto end);
  try (match goal with |- context [match ?x with Gives _ => _ | Stops _ => _ end] => destruct x; frame_auto end);
  unfold opened_on, frame_same, opened in *; simpl in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H | H : exists _, _ |- _ => destruct H end;
    (split; [congruence | split; [congruence | split; [congruence | eexists; eauto]]]).

Ltac extent_proof scheme :=
  apply (scheme improve final cells_of rule declare
    (fun s p o s1 _ => frame_same s s1)
    (fun s p o s1 _ => frame_same s s1)
    (fun s o s1 _ => frame_same s s1)
    (fun s q o s1 _ => frame_same s s1)
    (fun s q a o s1 _ => opened_on q s s1)
    (fun s q us a o s1 _ => frame_same s s1)
    (fun s f o s1 _ => frame_same s s1)); extent_cases.

Lemma extent_asked s q o s1 : asked s q o s1 -> frame_same s s1.
Proof. revert s q o s1; extent_proof asked_induction. Qed.
Lemma extent_checked s q us a o s1 : checked s q us a o s1 -> frame_same s s1.
Proof. revert s q us a o s1; extent_proof checked_induction. Qed.
Lemma extent_wake s cs o s1 : wake s cs o s1 -> frame_same s s1.
Proof. revert s cs o s1; extent_proof wake_induction. Qed.

Section Shape.
Variable P0 : list nat.

(* A place reached inside a question's rule asked at place `P0`. *)
Definition pshape (pl : list nat) := exists l h, pl = l ++ h :: P0.

Lemma pshape_advance p : pshape p -> pshape (advance p).
Proof.
  intros (l & h & ->). destruct l as [|x l]; simpl.
  - exists [], (S h). reflexivity.
  - exists (S x :: l), h. reflexivity.
Qed.

Lemma pshape_zero p : pshape p -> pshape (0 :: p).
Proof. intros (l & h & ->). exists (0 :: l), h. reflexivity. Qed.

Ltac place_proof scheme :=
  apply (scheme improve final cells_of rule declare
    (fun s p o s1 _ => pshape (place s) -> pshape (place s1))
    (fun s p o s1 _ => pshape (place s) -> pshape (place s1))
    (fun s o s1 _ => pshape (place s) -> pshape (place s1))
    (fun s q o s1 _ => pshape (place s) -> pshape (place s1))
    (fun s q a o s1 _ => pshape (place s) -> pshape (place s1))
    (fun s q us a o s1 _ => pshape (place s) -> pshape (place s1))
    (fun s f o s1 _ => pshape (place s) -> pshape (place s1)));
  intros;
  repeat match goal with
  | e : told _ _ _ = Some _ |- _ => destruct (tell_frame improve _ _ _ _ (told_tell _ _ _ _ _ _ e)) as [_ [_ ?]]; revert e
  | e : enter _ _ = Some _ |- _ => destruct (enter_open _ _ _ e) as [_ [_ [? _]]]; revert e
  end; intros;
  try (match goal with H : reading _ _ _ ?q = Some _ |- _ => destruct q; simpl in H; inversion H; subst end);
  simpl in *; try (destruct (refused _)); simpl;
  repeat match goal with H : place ?x = place ?y |- _ => rewrite H in * end;
  eauto 8 using pshape_advance, pshape_zero.

Lemma place_run s p o s1 : run s p o s1 -> pshape (place s) -> pshape (place s1).
Proof. revert s p o s1; place_proof run_induction. Qed.
Lemma place_tried s p o s1 : tried s p o s1 -> pshape (place s) -> pshape (place s1).
Proof. revert s p o s1; place_proof tried_induction. Qed.
Lemma place_asked s q o s1 : asked s q o s1 -> pshape (place s) -> pshape (place s1).
Proof. revert s q o s1; place_proof asked_induction. Qed.
Lemma place_checked s q us a o s1 : checked s q us a o s1 -> pshape (place s) -> pshape (place s1).
Proof. revert s q us a o s1; place_proof checked_induction. Qed.
Lemma place_wake s cs o s1 : wake s cs o s1 -> pshape (place s) -> pshape (place s1).
Proof. revert s cs o s1; place_proof wake_induction. Qed.

End Shape.


Section Shape2.
Variables (P0 : list nat) (O0 : list (nat * option nat)) (K : nat).
Hypothesis K_stage : stage_of_key declare K = 0.

(* A state inside the rule of the question `K` asked at place `P0` on
   top of the questions `O0`, in a run that keeps no check: every
   question opened since is of stage 0, so no attempt is a trial. *)
Definition oshape (op : list (nat * option nat)) :=
  exists l a, op = l ++ (K, a) :: O0 /\ Forall (fun p => stage_of_key declare (fst p) = 0) l.
Definition shape (b : bool) (x : state) :=
  waiting x = [] /\ oshape (open x) /\ pshape P0 (place x) /\ (b = true -> pshape P0 (mark x)).

Lemma shape_staged b x : shape b x -> staged declare x = false.
Proof.
  intros [_ [(l & a & E & F) _]]. unfold staged. rewrite E.
  destruct l as [|[k a'] l]; simpl; [rewrite K_stage; reflexivity |].
  inversion F; subst. simpl in *. match goal with H : stage_of_key _ k = 0 |- _ => rewrite H end. reflexivity.
Qed.

Lemma key_stage q sc : stage_of_key declare (key_of q sc) = stage (declare q).
Proof. unfold stage_of_key, key_of. rewrite Cantor.cancel_of_to. reflexivity. Qed.

Lemma shape_frame b x y : shape b x -> waiting y = [] -> frame_same x y -> pshape P0 (place y) -> shape b y.
Proof.
  intros [_ [O [_ M]]] W [_ [_ [Eo Em]]] P. split; [exact W | split; [rewrite Eo; exact O | split; [exact P |]]].
  rewrite Em. exact M.
Qed.

Lemma shape_run b x p o y : run x p o y -> shape b x -> (forall q z, ~ occurs b x p (Kept q z)) -> shape b y.
Proof.
  intros H Sx Kp. apply (shape_frame b x y Sx); [exact (empty_run _ _ _ _ _ H (proj1 Sx) Kp) | exact (extent _ _ _ _ _ _ _ _ _ H) |].
  apply (place_run _ _ _ _ _ H). apply Sx.
Qed.
Lemma shape_tried b x p o y : tried x p o y -> shape b x -> (forall q z, ~ occurs_tried x p (Kept q z)) -> shape b y.
Proof.
  intros H Sx Kp. apply (shape_frame b x y Sx); [exact (empty_tried _ _ _ _ H (proj1 Sx) Kp) | exact (extent_tried _ _ _ _ _ _ _ _ _ H) |].
  apply (place_tried _ _ _ _ _ H). apply Sx.
Qed.
Lemma shape_asked b x q o y : asked x q o y -> shape b x -> (forall q' z, ~ occurs_asked b x q (Kept q' z)) -> shape b y.
Proof.
  intros H Sx Kp. apply (shape_frame b x y Sx); [exact (empty_asked _ _ _ _ _ H (proj1 Sx) Kp) | exact (extent_asked _ _ _ _ H) |].
  apply (place_asked _ _ _ _ _ H). apply Sx.
Qed.
Lemma shape_checked b x q us a o y : checked x q us a o y -> shape b x -> (forall q' z, ~ occurs_checked b x q us a (Kept q' z)) -> shape b y.
Proof.
  intros H Sx Kp. apply (shape_frame b x y Sx); [exact (empty_checked _ _ _ _ _ _ _ H (proj1 Sx) Kp) | exact (extent_checked _ _ _ _ _ _ H) |].
  apply (place_checked _ _ _ _ _ _ _ H). apply Sx.
Qed.
Lemma shape_wake b x cs o y : wake x cs o y -> shape b x -> (forall q' z, ~ occurs_wake b x cs (Kept q' z)) -> shape b y.
Proof.
  intros H Sx Kp. apply (shape_frame b x y Sx); [exact (empty_wake _ _ _ _ _ H (proj1 Sx) Kp) | exact (extent_wake _ _ _ _ H) |].
  apply (place_wake _ _ _ _ _ H). apply Sx.
Qed.

Definition ev_ok (e : event) := match e with Told _ _ b x => shape b x | _ => True end.

Ltac shape_unfold := unfold shape, oshape in *; simpl in *.

Theorem occurs_shape b s p e : occurs b s p e -> shape b s -> (forall q x, ~ occurs b s p (Kept q x)) -> ev_ok e.
Proof.
  intros H; revert b s p e H.
  apply (occurs_induction
    (fun b s p e _ => shape b s -> (forall q x, ~ occurs b s p (Kept q x)) -> ev_ok e)
    (fun s p e _ => shape false s -> (forall q x, ~ occurs_tried s p (Kept q x)) -> ev_ok e)
    (fun s e _ => waiting s = [] -> ev_ok e)
    (fun b s q e _ => shape b s -> (forall k us, q = Ruled k us -> stage (declare k) = 0) ->
       (forall q' x, ~ occurs_asked b s q (Kept q' x)) -> ev_ok e)
    (fun b s q a e _ => shape b s -> stage (declare q) = 0 -> (forall q' x, ~ occurs_rounds b s q a (Kept q' x)) -> ev_ok e)
    (fun b s q us a e _ => shape b s -> stage (declare q) = 0 -> (forall q' x, ~ occurs_checked b s q us a (Kept q' x)) -> ev_ok e)
    (fun b s cs e _ => waiting s = [] -> ev_ok e)).
  - (* o_ask *) intros. exact I.
  - (* o_ask_in *) intros b s q k e Hn Ho IH Sh Kp. apply IH; [exact Sh | | keeps_sub Kp].
    intros k' us' ->. simpl in Hn. apply Nat.eqb_eq in Hn. exact Hn.
  - (* o_ask_after *) intros b s q k r s1 e Hn Ha Ho IH Sh Kp. apply IH; [| keeps_sub Kp].
    eapply shape_asked; [exact Ha | exact Sh | keeps_sub Kp].
  - (* o_ask_not_yet *) intros b s q k e Hn Ho IH Sh Kp. apply IH; [| keeps_sub Kp].
    destruct Sh as (W & O & P & M). split; [exact W | split; [exact O | split; [apply pshape_advance; exact P | exact M]]].
  - (* o_tell *) intros. simpl. assumption.
  - (* o_tell_wake *) intros b s f v k s1 e Ht Ho IH Sh Kp. apply IH.
    rewrite (told_waiting _ _ _ _ Ht). apply Sh.
  - (* o_tell_after *) intros b s f v k s1 s2 e Ht Hw Ho IH Sh Kp. apply IH; [| keeps_sub Kp].
    destruct (tell_frame improve _ _ _ _ (told_tell _ _ _ _ _ _ Ht)) as [Fr [Wt Pt]].
    assert (S1 : shape b s1) by (apply (shape_frame b s s1 Sh); [rewrite Wt; apply Sh | exact Fr | rewrite Pt; apply Sh]).
    eapply shape_wake; [exact Hw | exact S1 | keeps_sub Kp].
  - (* o_check_in *) intros b s q us a k e Hs Ho IH Sh Kp. apply IH; [exact Sh | exact Hs | keeps_sub Kp].
  - (* o_check_after *) intros b s q us a k s1 e Hs Hc Ho IH Sh Kp. apply IH; [| keeps_sub Kp].
    eapply shape_checked; [exact Hc | exact Sh | keeps_sub Kp].
  - (* o_check_later *) intros. exact I.
  - (* o_check_later_after *) intros b s q us a k e Hs Ho IH Sh Kp. exfalso. eapply Kp. eapply o_check_later. exact Hs.
  - (* o_put_body *) intros b s p body k s0 e He Ho IH Sh Kp. apply IH; [| keeps_sub Kp].
    destruct (enter_open _ _ _ He) as (Eo & _ & Ep & Ew & Em).
    destruct Sh as (W & O & P & M). split; [congruence | split; [rewrite Eo; exact O | split; [rewrite Ep; exact P | rewrite Em; exact M]]].
  - (* o_put_after *) intros b s p body k s0 r s1 e He Hb Ho IH Sh Kp. apply IH; [| keeps_sub Kp].
    destruct (enter_open _ _ _ He) as (Eo & _ & Ep & Ew & Em).
    assert (S0 : shape b s0).
    { destruct Sh as (W & O & P & M). split; [congruence | split; [rewrite Eo; exact O | split; [rewrite Ep; exact P | rewrite Em; exact M]]]. }
    pose proof (shape_run _ _ _ _ _ Hb S0 ltac:(keeps_sub Kp)) as (W1 & O1 & P1 & M1).
    destruct Sh as (W & O & P & M). split; [exact W1 | split; [exact O | split; [exact P1 | exact M1]]].
  - (* o_put_refused *) intros b s p body k e He Ho IH Sh Kp. apply IH; [exact Sh | keeps_sub Kp].
  - (* o_attempt_in *) intros b s body k e Ho IH Sh Kp. apply IH; [| keeps_sub Kp].
    destruct Sh as (W & O & P & M). split; [exact W | split; [exact O | split; [exact P | discriminate]]].
  - (* o_attempt_wake *) intros b s body k v s1 e Ht Ho IH Sh Kp. apply IH.
    rewrite (committed_empty _ _ (proj1 Sh)) in Ho. inversion Ho.
  - (* o_attempt_ok *) intros b s body k v s1 s2 e Ht Hw Ho IH Sh Kp. apply IH; [| keeps_sub Kp].
    assert (S1 : shape b s1) by (eapply shape_tried; [exact Ht | exact Sh | keeps_sub Kp]).
    eapply shape_wake; [exact Hw | exact S1 | keeps_sub Kp].
  - (* o_attempt_refused *) intros b s body k d s1 e Ht Ho IH Sh Kp. apply IH; [| keeps_sub Kp].
    assert (S1 : shape b s1) by (eapply shape_tried; [exact Ht | exact Sh | keeps_sub Kp]).
    rewrite (undo_t _ _ _ _ Ht). destruct (extent_tried _ _ _ _ _ _ _ _ _ Ht) as (_ & _ & Eo & Em).
    destruct Sh as (W & O & P & M), S1 as (W1 & O1 & P1 & M1).
    split; [exact W | split; [exact O | split; [exact P1 | exact M]]].
  - (* o_attempt_conflict *) intros b s body k x y p s1 e Ht Ho IH Sh Kp. apply IH; [| keeps_sub Kp].
    assert (S1 : shape b s1) by (eapply shape_tried; [exact Ht | exact Sh | keeps_sub Kp]).
    rewrite (undo_t _ _ _ _ Ht). destruct (extent_tried _ _ _ _ _ _ _ _ _ Ht) as (_ & _ & Eo & Em).
    destruct Sh as (W & O & P & M), S1 as (W1 & O1 & P1 & M1).
    split; [exact W | split; [exact O | split; [exact P1 | exact M]]].
  - (* o_trial *) intros s body e Hst Ho IH Sh Kp. rewrite (shape_staged _ _ Sh) in Hst. discriminate.
  - (* o_frame *) intros s body e Hst Ho IH Sh Kp. apply IH; [| keeps_sub Kp].
    destruct Sh as (W & O & P & M). split; [reflexivity | split; [exact O | split; [apply pshape_advance; exact P | intros _; apply pshape_advance; exact P]]].
  - (* o_frame_labels *) intros s body v s1 e Hst Hr Ho IH Sh Kp. apply IH.
    apply (empty_run _ _ _ _ true Hr); [reflexivity | keeps_sub Kp].
  - (* o_labels_in *) intros s c e Hwo Hni Ho IH W. rewrite W in Hni. discriminate.
  - (* o_labels_after *) intros s c s1 e Hwo Hni Hc Ho IH W. rewrite W in Hni. discriminate.
  - (* o_asked_rounds *) intros b s q us v e Hv Hf Ho IH Sh St Kp. apply IH; [exact Sh | exact (St _ _ eq_refl) | keeps_sub Kp].
  - (* o_rounds_in *) intros b s q a e Ho IH Sh St Kp. apply IH; [| keeps_sub Kp].
    destruct Sh as (W & (l & a' & E & F) & P & M). split; [exact W | split; [| split; [apply pshape_zero; exact P | exact M]]].
    exists ((key_of q (scope s), a) :: l), a'. simpl. rewrite E. split; [reflexivity |].
    constructor; [simpl; rewrite key_stage; exact St | exact F].
  - (* o_rounds_again *) intros b s q x v s1 y e Hr Hj Hy Hk Ho IH Sh St Kp. apply IH; [exact Sh | exact St | keeps_sub Kp].
  - (* o_checked_ask *) intros. exact I.
  - (* o_checked_in *) intros b s q us a e Ho IH Sh St Kp. apply IH; [exact Sh | intros k us' E; injection E as -> ->; exact St | keeps_sub Kp].
  - (* o_checked_kept *) intros. exact I.
  - (* o_wake_in *) intros b s c cs e Hk Hst Ho IH W. rewrite (still_kept_empty _ _ W) in Hk. discriminate.
  - (* o_wake_after *) intros b s c cs s1 e Hk Hst Hc Ho IH W. rewrite (still_kept_empty _ _ W) in Hk. discriminate.
  - (* o_wake_gone *) intros b s c cs e Hk Ho IH W. apply IH. exact W.
  - (* o_wake_ready *) intros b s c cs e Hk Hst Ho IH W. rewrite (still_kept_empty _ _ W) in Hk. discriminate.
Qed.

End Shape2.


(* What a question asked at the top of a run reaches: its rule, run on
   top of it. *)
Lemma rounds_inner b s q a e : occurs_rounds b s q a e ->
  exists a', occurs b (opened (key_of q (scope s)) a' s) (rule q) e /\
    (forall e', occurs b (opened (key_of q (scope s)) a' s) (rule q) e' -> occurs_rounds b s q a e').
Proof.
  induction 1 as [b s q a e Ho | b s q x v s1 y e Hr Hj Hy Hk Ho IH].
  - exists a. split; [exact Ho | intros e' H'; apply o_rounds_in; exact H'].
  - destruct IH as (a' & Ho' & I). exists a'. split; [exact Ho' |].
    intros e' H'. eapply o_rounds_again; eauto.
Qed.

Lemma told_top s q us f v b' x :
  occurs false s (Ask (Ruled q us) Ret) (Told f v b' x) -> waiting s = [] ->
  (forall q' y, ~ occurs false s (Ask (Ruled q us) Ret) (Kept q' y)) ->
  exists v0, view_of (scope s) us = Some v0 /\ shape (place s) (open s) (key_of q v0) b' x.
Proof.
  intros H W Kp. inversion H as [| b0 s0 q0 k0 e0 Hn Ha | b0 s0 q0 k0 r s1 e0 Hn Ha Ho | b0 s0 q0 k0 e0 Hn Ho | | | | | | | | | | | | | | |]; subst.
  - inversion Ha as [b1 s1 q1 us1 v0 e1 Hv Hf Hr]; subst.
    destruct (rounds_inner _ _ _ _ _ Hr) as (a' & Hi & I). simpl in Hi.
    exists v0. split; [exact Hv |].
    assert (St : stage (declare q) = 0) by (simpl in Hn; apply Nat.eqb_eq in Hn; exact Hn).
    apply (occurs_shape (place s) (open s) (key_of q v0) ltac:(rewrite key_stage; exact St) false _ _ _ Hi).
    + split; [exact W | split; [exists [], a'; split; [reflexivity | constructor] | split; [exists [], 0; reflexivity | discriminate]]].
    + intros q' y Hk. apply (Kp q' y). apply o_ask_in; [exact Hn |]. eapply o_asked_rounds; [exact Hv | exact Hf |]. apply I. exact Hk.
  - inversion Ho.
  - inversion Ho.
Qed.

Lemma told_inside x f v x1 : told x f v = Some x1 -> made_inside x f = true.
Proof. unfold told. destruct (made_inside x f); [auto | discriminate]. Qed.

Lemma fact_of_code_fact_code f : fact_of_code (fact_code f) = f.
Proof.
  destruct f as [b n|n]; unfold fact_of_code, fact_code.
  - assert (O : Nat.odd (2 * Cantor.to_nat (b, n)) = false) by (rewrite Nat.odd_mul; reflexivity).
    rewrite O, Nat.div2_double, Cantor.cancel_of_to. reflexivity.
  - assert (O : Nat.odd (S (2 * n)) = true) by (rewrite Nat.odd_succ, Nat.even_mul; reflexivity).
    rewrite O, Nat.div2_succ_double. reflexivity.
Qed.

Lemma fact_code_inj f g : fact_code f = fact_code g -> f = g.
Proof. intros E. rewrite <- (fact_of_code_fact_code f), <- (fact_of_code_fact_code g), E. reflexivity. Qed.

Lemma outermost_cons h l : l <> [] -> outermost (h :: l) = outermost l.
Proof. destruct l; [contradiction | reflexivity]. Qed.

Lemma outermost_app l m : m <> [] -> outermost (l ++ m) = outermost m.
Proof.
  intros M. induction l as [|h l IH]; [reflexivity |]. change ((h :: l) ++ m) with (h :: (l ++ m)).
  rewrite outermost_cons; [exact IH |]. destruct l, m; simpl; congruence.
Qed.

Lemma maker_shape P0 O0 K b x : shape P0 O0 K b x -> outermost (maker x) = outermost (K :: map fst O0).
Proof.
  intros (_ & (l & a & E & _) & _). unfold maker. rewrite E, map_app. simpl. apply outermost_app. discriminate.
Qed.

Lemma same_path_eq a b : same_path a b = true -> a = b.
Proof.
  revert b. induction a as [|x a IH]; intros [|y b]; simpl; try discriminate; auto.
  intros E. apply andb_prop in E as [E1 E2]. apply Nat.eqb_eq in E1. rewrite E1, (IH b E2). reflexivity.
Qed.

Lemma same_path_refl a : same_path a a = true.
Proof. induction a; simpl; [reflexivity | rewrite Nat.eqb_refl; exact IHa]. Qed.

(* `at_or_after p (h :: t)`: `p` ends in `h' :: t` with `h <= h'`. *)
Lemma at_or_after_ends p h t : at_or_after p (h :: t) = true -> exists pre h', p = pre ++ h' :: t /\ h <= h'.
Proof.
  unfold at_or_after. intros E. apply andb_prop in E as [_ E].
  destruct (skipn (length p - length (h :: t)) p) as [|h' t'] eqn:S; [discriminate |].
  apply andb_prop in E as [E1 E2]. apply Nat.leb_le in E1. apply same_path_eq in E2. subst t'.
  exists (firstn (length p - length (h :: t)) p), h'. split; [| exact E1].
  rewrite <- S. symmetry. apply firstn_skipn.
Qed.

Lemma at_or_after_of p pre h' h t : p = pre ++ h' :: t -> h <= h' -> at_or_after p (h :: t) = true.
Proof.
  intros -> L. unfold at_or_after. rewrite length_app. cbn [length].
  replace (length pre + S (length t) - S (length t)) with (length pre) by lia.
  rewrite skip_front. rewrite (proj2 (Nat.leb_le (S (length t)) (length pre + S (length t)))) by lia.
  rewrite (proj2 (Nat.leb_le h h')) by exact L. rewrite same_path_refl. reflexivity.
Qed.

Lemma block_place_cons x q : q <> [] -> block_place (x :: q) = x :: block_place q.
Proof. destruct q; [contradiction |]. intros _. reflexivity. Qed.

Lemma block_place_app l h B : block_place (l ++ h :: B) = l ++ block_place (h :: B).
Proof.
  induction l as [|x l IH]; [reflexivity |]. simpl. rewrite block_place_cons; [rewrite IH; reflexivity |].
  destruct l; discriminate.
Qed.

(* A hole made at or after the mark of a frame opened inside the
   question's rule is made at or after the question's place. *)
Lemma at_or_after_inside p l h P0 :
  at_or_after p (block_place (l ++ h :: P0)) = true -> at_or_after p (block_place (0 :: P0)) = true.
Proof.
  destruct P0 as [|c P0]; [reflexivity |].
  rewrite block_place_app, !block_place_cons by discriminate.
  intros E. destruct l as [|x l].
  - simpl in E. destruct (at_or_after_ends _ _ _ E) as (pre & h' & -> & _).
    eapply at_or_after_of; [reflexivity | lia].
  - simpl in E. destruct (at_or_after_ends _ _ _ E) as (pre & h' & -> & _).
    eapply (at_or_after_of _ (pre ++ h' :: l) h); [rewrite <- app_assoc; reflexivity | lia].
Qed.

Theorem lockstep D s t p o s1 :
  (forall f, D f \/ ~ D f) ->
  run s p o s1 -> alike_but D s t -> clean D s p ->
  exists o' t1, run t p o' t1 /\ ((o' = o /\ alike_but D s1 t1) \/
    (conflict o' /\ exists f v x x1, occurs false s p (Told f v false x) /\ told x f v = Some x1 /\ D (fact_code f))).
Proof.
  intros Dd H Al [RC TC].
  destruct (lockstep_all D Dd s p o s1 H t false Al (fun q x f x1 => RC false q x f x1) TC)
    as (o' & t1 & R & [[E [A _]] | [_ [C X]]]).
  - exists o', t1. auto.
  - exists o', t1. split; [exact R | right; split; [exact C | exact X]].
Qed.

(* (P-mono) in the fragment. *)
Theorem persistence_kept_none s q us r s1 t :
  run s (Ask (Ruled q us) Ret) (Gives r) s1 -> waiting s = [] -> keeps_none s (Ask (Ruled q us) Ret) ->
  above improve s t -> fresh_for s q us t ->
  exists o t1, run t (Ask (Ruled q us) Ret) o t1 /\ ((o = Gives r /\ above improve s1 t1) \/ conflict o).
Admitted.

(* (P-exact) in the fragment. *)
Theorem persistence_exact_kept_none b s t o s1 :
  open s = [] -> waiting s = [] -> others_committed final b s t ->
  run s (Ask (Ruled b []) Ret) o s1 -> keeps_none s (Ask (Ruled b []) Ret) ->
  (match o with Gives _ | Stops (Conflict _ _ _) => True | _ => False end) ->
  exists t1, run t (Ask (Ruled b []) Ret) o t1 /\ ends_with_others s1 t t1.
Admitted.

(* (W) in the fragment: nothing is woken. *)
Theorem nothing_woken s p o s1 :
  run s p o s1 -> waiting s = [] -> keeps_none s p ->
  waiting s1 = [] /\
  (forall b f v x x1, occurs false s p (Told f v b x) -> told x f v = Some x1 -> woken x1 (fact_code f) = []).
Proof.
  intros H W K. split; [exact (empty_run _ _ _ _ false H W K) |].
  intros b f v x x1 Ho e. apply woken_empty. rewrite (told_waiting _ _ _ _ e).
  exact (occurs_empty _ _ _ _ Ho W K).
Qed.

End Occurs.

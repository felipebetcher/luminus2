(* The memory over the machine: an answer taken from a record is the answer
   the run would give where it is taken.

   A run is the work of one question: the task that entered its rule, from
   the step that enters it to the step that returns its answer, with the
   checks it made. Where the run is kept (`compiler/crates/luminus_machine`,
   memory.rs), it opened no attempt, made no hole, ran no round and made
   no item. Then each task of the run is a task below the place the
   question was asked at: what the run pushed (`local`) over what was there
   (`base`): the asker's frames, contexts, questions open, place and group.

   `step_moves` is the theorem: a task of a run steps alike over any two
   bases where what it reads of the machine and of the base answers alike,
   and the step leaves the local part alike over both. What it reads:
   - a fact, by `AtLeast` or `Final`, through its group;
   - a context in force (`InForce`), where the run did not put it;
   - whether a question it asks is open, and what it assumes;
   - how a tell goes: it stands, or it fails; it never waits where the
     record is taken.
   Nothing else: the view is the key's, the place and the questions the run
   opened are its own. So a record that holds each of those holds every
   step of the run, and the run done again where the record is taken does
   what it did. *)
From Stdlib Require Import List Arith Bool Permutation Lia.
From Proof Require Import Design Machine Invariants Independence Alike Respect.
Import ListNotations.

Section Memory.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable whole : nat -> option nat.
Variable cells_of : nat -> list nat.
Variable shape_of : nat -> shape.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Local Abbreviation step_task := (step_task improve final cells_of shape_of rule declare).
Local Abbreviation seen := (seen improve).
Local Abbreviation back_to := (back_to improve declare).


(* ------------------------------------------------------------ a run's tasks *)

(* A frame the run pushed: the asker of a question inside the run or the
   outside of a put, with what the run had put and opened, and its place;
   or the end of a check the run made. *)
Inductive lframe :=
  | LBack (k : result -> prog) (q : option nat) (sc : list binding) (fo op : list (nat * option nat))
          (pl : list nat) (st : nat)
  | LCheck (q a : nat).

(* A task of the run, the part of it the run made. [lmain] tells the task
   that entered the question's rule from a check it made. *)
Record local := Local {
  lprog : prog;
  lstack : list lframe;
  lscope : list binding;
  lforces : list (nat * option nat);
  lopen : list (nat * option nat);
  lplace : list nat;
  lstage : nat;
  lmain : bool;
}.

(* Where the question was asked: the frames under the run (the asker's,
   to return to, first), the contexts, the questions open, the place and
   the group of the asker. *)
Record base := Base {
  bstack : list frame;
  bforces : list (nat * option nat);
  bopen : list (nat * option nat);
  bplace : list nat;
  bgroup : list nat;
}.

Definition frame_in (b : base) (f : lframe) : frame :=
  match f with
  | LBack k q sc fo op pl st => Back k q sc (fo ++ bforces b) (op ++ bopen b) (pl ++ bplace b) st
  | LCheck q a => CheckOf q a
  end.

(* The task a local task is, over a base. *)
Definition task_in (b : base) (l : local) : task :=
  Task (lprog l) (map (frame_in b) (lstack l) ++ (if lmain l then bstack b else []))
       (lscope l) (lforces l ++ bforces b) (lopen l ++ bopen b) (bgroup b) (lplace l ++ bplace b) (lstage l).

(* A base a question is asked over: the asker's frame on top. *)
Definition sound_base (b : base) :=
  exists k q sc pl st rest, bstack b = Back k (Some q) sc (bforces b) (bopen b) pl st :: rest.

(* What a run's task has opened and where it stands are never empty: it is
   inside the question's rule, at a place of its own. *)
Definition sound_frame (f : lframe) :=
  match f with LBack _ _ _ _ op pl _ => op <> [] /\ pl <> [] | LCheck _ _ => True end.
Definition sound_local (l : local) := lopen l <> [] /\ lplace l <> [] /\ Forall sound_frame (lstack l).

(* A step a kept run takes: no attempt, no hole, no round, no item. *)
Definition kept_kind (b : base) (l : local) : Prop :=
  match lprog l with
  | Attempt _ _ => False
  | Ask (NewCell Hole) _ => False
  | Ask (Ruled q us) _ =>
      assumed (declare q) = None \/
      match view_of (lscope l) us with
      | Some v => find (lopen l ++ bopen b) (key_of q v) <> None
      | None => True
      end
  | Check q _ _ _ => stage (declare q) = 0
  | _ => True
  end.

(* What the step reads of the machine and the base, alike over two. *)
Definition looks_alike (m : machine) (b : base) (m' : machine) (b' : base) (l : local) : Prop :=
  match lprog l with
  | Ask (AtLeast f v) _ =>
      forall w, seen m (task_in b l) (fact_code f) = Some w -> at_least improve (fact_code f) v w = true ->
      exists w', seen m' (task_in b' l) (fact_code f) = Some w' /\ at_least improve (fact_code f) v w' = true
  | Ask (Final f) _ =>
      forall w, seen m (task_in b l) (fact_code f) = Some w -> final (fact_code f) w = true ->
      seen m' (task_in b' l) (fact_code f) = Some w
  | Ask (Ruled q us) _ =>
      forall v, view_of (lscope l) us = Some v ->
      find (lopen l ++ bopen b) (key_of q v) = find (lopen l ++ bopen b') (key_of q v)
  | Ask (InForce c) _ => find (lforces l ++ bforces b) c = find (lforces l ++ bforces b') c
  | _ => True
  end.

Definition with_prog (l : local) (p : prog) :=
  Local p (lstack l) (lscope l) (lforces l) (lopen l) (lplace l) (lstage l) (lmain l).

(* How a tell went: it stood, told in the group or already held, and the
   task goes on; or it failed, in the attempt around. *)
Definition tell_went (m : machine) (j : nat) (t : task) (c v : nat) (t' : task) (m1 : machine) :=
  (exists m0, (m0 = m \/ told_in improve shape_of m (group_of t) c v = Some m0) /\ m1 = replace m0 j [t']) \/
  m1 = conflict m (group_of t) (Clash c v).

(* ------------------------------------------------------------ lists *)

Lemma advance_app (p r : list nat) : p <> [] -> advance (p ++ r) = advance p ++ r.
Proof. destruct p; [contradiction | reflexivity]. Qed.

Lemma here_app (p r : list nat) : p <> [] -> here (p ++ r) = here p.
Proof. destruct p; [contradiction | reflexivity]. Qed.

Lemma hd_keys_app (o r : list (nat * option nat)) : o <> [] -> hd_error (map fst (o ++ r)) = hd_error (map fst o).
Proof. destruct o; [contradiction | reflexivity]. Qed.

Lemma find_app {A} (l r : list (nat * A)) k : find (l ++ r) k = match find l k with Some x => Some x | None => find r k end.
Proof. induction l as [| [k' v] l IH]; simpl; [reflexivity |]. destruct (Nat.eqb k k'); [reflexivity | exact IH]. Qed.

(* A put enters alike over any base: it changes the scope, and puts a
   context in front of those in force. *)
Definition no_base := Base [] [] [] [] [].

Lemma task_in_no_base l : forces_of (task_in no_base l) = lforces l.
Proof. simpl. apply app_nil_r. Qed.

Lemma entered_put_base b l p :
  entered_put (task_in b l) p =
  option_map (fun x => (fst x, snd x ++ bforces b)) (entered_put (task_in no_base l) p).
Proof.
  destruct p as [t | t v | lv v | c v]; unfold entered_put; simpl; try (rewrite app_nil_r; reflexivity).
  destruct (nth_error (lscope l) lv) as [[ty d [kn |]] |]; simpl; try reflexivity. rewrite app_nil_r. reflexivity.
Qed.

(* ------------------------------------------------------------ one step *)

Lemma prog_in b l : prog_of (task_in b l) = lprog l.
Proof. reflexivity. Qed.

Lemma stays_in b l p : stays (task_in b l) p = task_in b (with_prog l p).
Proof. reflexivity. Qed.

Lemma goes_on_in b l p : lplace l <> [] -> goes_on (task_in b l) p = task_in b (Local p (lstack l) (lscope l) (lforces l) (lopen l) (advance (lplace l)) (lstage l) (lmain l)).
Proof. intro N. unfold goes_on, task_in; simpl. rewrite advance_app by exact N. reflexivity. Qed.

(* A tell's step: it stands and the task goes on, or it fails. *)
Lemma tell_goes m i t f v k m1 :
  prog_of t = Tell f v k -> step_task m i t = Some m1 -> tell_went m i t (fact_code f) v (stays t k) m1.
Proof.
  intros P S. unfold Machine.step_task in S. rewrite P in S. cbv zeta in S. unfold tell_went.
  destruct (negb (holds_no_hole cells_of f v)); [injection S as <-; right; reflexivity |].
  destruct (made_here m (group_of t) (fact_code f)).
  - destruct (told_in improve shape_of m (group_of t) (fact_code f) v) as [m0 |] eqn:T; injection S as <-;
      [left; exists m0; split; [right; reflexivity | reflexivity] | right; reflexivity].
  - destruct (_ || _); [injection S as <-; right; reflexivity |].
    destruct (negb (made_around m (group_of t) (fact_code f))); [discriminate |].
    destruct (held improve m (group_of t) (fact_code f)) as [w |]; [| discriminate].
    destruct (improve (fact_code f) w v) as [u |]; [| injection S as <-; right; reflexivity].
    destruct (Nat.eqb u w); [| discriminate]. injection S as <-. left. exists m. split; [left |]; reflexivity.
Qed.

Ltac finish := repeat split; try reflexivity; try apply Forall_nil; try assumption.

(* The step of a run's task, over two bases: the same local tasks come of
   it over both, or a tell whose outcome is each machine's, or the run's
   answer returned to each asker, or a check of the run that fails in
   each. *)
Theorem step_moves m i b l m1 m' j b' :
  sound_base b -> sound_base b' -> sound_local l -> kept_kind b l ->
  nth_error (tasks m) i = Some (task_in b l) -> nth_error (tasks m') j = Some (task_in b' l) ->
  looks_alike m b m' b' l ->
  step_task m i (task_in b l) = Some m1 ->
  (exists ls, m1 = replace m i (map (task_in b) ls) /\
              step_task m' j (task_in b' l) = Some (replace m' j (map (task_in b') ls)) /\
              Forall sound_local ls) \/
  (exists f v k, lprog l = Tell f v k /\ sound_local (with_prog l k) /\
     tell_went m i (task_in b l) (fact_code f) v (task_in b (with_prog l k)) m1 /\
     forall m1', step_task m' j (task_in b' l) = Some m1' ->
                 tell_went m' j (task_in b' l) (fact_code f) v (task_in b' (with_prog l k)) m1') \/
  (exists r, lprog l = Ret r /\ lstack l = [] /\ lmain l = true /\
     m1 = back_to m i (task_in b l) r /\ step_task m' j (task_in b' l) = Some (back_to m' j (task_in b' l) r)) \/
  (exists q a r rest, lprog l = Ret r /\ lstack l = LCheck q a :: rest /\ agrees declare q a r = false /\
     m1 = conflict m (bgroup b) (Unmet q a) /\ step_task m' j (task_in b' l) = Some (conflict m' (bgroup b') (Unmet q a))).
Proof.
  intros Sb Sb' [On [Pn Fr]] K Hi Hj L S. pose proof S as S0.
  assert (So : forall p, sound_local (with_prog l p)) by (intro p; split; [exact On | split; [exact Pn | exact Fr]]).
  assert (Sg : forall p, sound_local (Local p (lstack l) (lscope l) (lforces l) (lopen l) (advance (lplace l)) (lstage l) (lmain l)))
    by (intro p; split; [exact On | split; [destruct (lplace l); discriminate | exact Fr]]).
  unfold kept_kind, looks_alike in *.
  unfold Machine.step_task in S |- *. rewrite !prog_in in S |- *. cbv zeta in S |- *.
  destruct (lprog l) as [r | q k | f v k | q us a k | pu body k | body k] eqn:P.
  - (* a task returns *)
    change (stack (task_in b l)) with (map (frame_in b) (lstack l) ++ (if lmain l then bstack b else [])) in S.
    change (stack (task_in b' l)) with (map (frame_in b') (lstack l) ++ (if lmain l then bstack b' else [])).
    destruct (lstack l) as [| fr stk'] eqn:Stk.
    + destruct (lmain l) eqn:Mn.
      * destruct Sb as (k0 & q0 & sc0 & pl0 & st0 & rest0 & Eb).
        destruct Sb' as (k1 & q1 & sc1 & pl1 & st1 & rest1 & Eb').
        cbn [map app] in S |- *. rewrite Eb in S. rewrite Eb'. injection S as <-.
        right; right; left. exists r. finish.
      * cbn [map app] in S |- *. injection S as <-. left. exists []. unfold Machine.back_to.
        change (stack (task_in b l)) with (map (frame_in b) (lstack l) ++ (if lmain l then bstack b else [])).
        change (stack (task_in b' l)) with (map (frame_in b') (lstack l) ++ (if lmain l then bstack b' else [])).
        rewrite Stk, Mn. finish.
    + inversion Fr as [| ? ? Ff Fr']; subst.
      unfold Machine.back_to in S |- *.
      change (stack (task_in b l)) with (map (frame_in b) (lstack l) ++ (if lmain l then bstack b else [])) in S.
      change (stack (task_in b' l)) with (map (frame_in b') (lstack l) ++ (if lmain l then bstack b' else [])).
      rewrite Stk in S |- *.
      destruct fr as [k0 q0 sc0 fo0 op0 pl0 st0 | q0 a0]; cbn [map app frame_in] in S |- *.
      * destruct Ff as [On0 Pn0]. destruct q0 as [q0 |]; injection S as <-.
        -- left. exists [Local (k0 (passed declare q0 r)) stk' sc0 fo0 op0 (advance pl0) st0 (lmain l)].
           split; [| split]; [unfold task_in; cbn; rewrite advance_app by exact Pn0; reflexivity
                             | unfold task_in; cbn; rewrite advance_app by exact Pn0; reflexivity |].
           constructor; [| constructor]. split; [exact On0 | split; [destruct pl0; discriminate | exact Fr']].
        -- left. exists [Local (k0 r) stk' sc0 fo0 op0 (lplace l) st0 (lmain l)].
           split; [| split]; [reflexivity | reflexivity |].
           constructor; [| constructor]. split; [exact On0 | split; [exact Pn | exact Fr']].
      * destruct (agrees declare q0 a0 r) eqn:Ag.
        -- injection S as <-. left. exists []. finish.
        -- injection S as <-. right; right; right. exists q0, a0, r, stk'. finish.
  - (* a task asks *)
    destruct q as [f v | f | q us | | lv | lv | lv | c | [|]].
    + (* at least *)
      destruct (seen m (task_in b l) (fact_code f)) as [w |] eqn:E; [| discriminate].
      destruct (at_least improve (fact_code f) v w) eqn:A; [| discriminate]. injection S as <-.
      destruct (L w eq_refl A) as (w' & E' & A'). rewrite E', A'.
      left. exists [with_prog l (k (Ok 0))]. finish. constructor; [apply So | constructor].
    + (* final *)
      destruct (seen m (task_in b l) (fact_code f)) as [w |] eqn:E; [| discriminate].
      destruct (final (fact_code f) w) eqn:A; [| discriminate]. injection S as <-.
      rewrite (L w eq_refl A), A. left. exists [with_prog l (k (Ok w))]. finish. constructor; [apply So | constructor].
    + (* a question a rule answers *)
      assert (Ck : match stack (task_in b l) with CheckOf q' _ :: _ => Nat.eqb q q' | _ => false end =
                   match stack (task_in b' l) with CheckOf q' _ :: _ => Nat.eqb q q' | _ => false end).
      { change (stack (task_in b l)) with (map (frame_in b) (lstack l) ++ (if lmain l then bstack b else [])).
        change (stack (task_in b' l)) with (map (frame_in b') (lstack l) ++ (if lmain l then bstack b' else [])).
        destruct (lstack l) as [| [] ?]; cbn; [| reflexivity | reflexivity].
        destruct (lmain l); [| reflexivity].
        destruct Sb as (? & ? & ? & ? & ? & ? & ->). destruct Sb' as (? & ? & ? & ? & ? & ? & ->). reflexivity. }
      rewrite <- Ck.
      destruct (Nat.ltb 0 (stage (declare q)) && negb (match stack (task_in b l) with CheckOf q' _ :: _ => Nat.eqb q q' | _ => false end)).
      * injection S as <-. left. rewrite !goes_on_in by exact Pn.
        exists [Local (k (Refused not_yet)) (lstack l) (lscope l) (lforces l) (lopen l) (advance (lplace l)) (lstage l) (lmain l)].
        finish. constructor; [apply Sg | constructor].
      * unfold Machine.enter_rule in S |- *.
        change (scope_of (task_in b l)) with (lscope l) in S. change (scope_of (task_in b' l)) with (lscope l).
        destruct (view_of (lscope l) us) as [vw |] eqn:V.
        2:{ injection S as <-. left. rewrite !goes_on_in by exact Pn.
            exists [Local (k (Refused no_entry)) (lstack l) (lscope l) (lforces l) (lopen l) (advance (lplace l)) (lstage l) (lmain l)].
            finish. constructor; [apply Sg | constructor]. }
        change (open_of (task_in b l)) with (lopen l ++ bopen b) in S. change (open_of (task_in b' l)) with (lopen l ++ bopen b').
        rewrite <- (L vw eq_refl).
        destruct (find (lopen l ++ bopen b) (key_of q vw)) as [[x |] |] eqn:F.
        -- injection S as <-. left. rewrite !goes_on_in by exact Pn.
           exists [Local (k (Ok x)) (lstack l) (lscope l) (lforces l) (lopen l) (advance (lplace l)) (lstage l) (lmain l)].
           finish. constructor; [apply Sg | constructor].
        -- injection S as <-. left. rewrite !goes_on_in by exact Pn.
           exists [Local (k (Refused asks_itself)) (lstack l) (lscope l) (lforces l) (lopen l) (advance (lplace l)) (lstage l) (lmain l)].
           finish. constructor; [apply Sg | constructor].
        -- destruct (assumed (declare q)) as [x |] eqn:As.
           ++ exfalso. destruct K as [K | K]; congruence.
           ++ injection S as <-. left.
              exists [Local (rule q) (LBack k (Some q) (lscope l) (lforces l) (lopen l) (lplace l) (lstage l) :: lstack l) vw
                            (lforces l) ((key_of q vw, None) :: lopen l) (0 :: lplace l) (stage (declare q)) (lmain l)].
              finish. constructor; [| constructor]. split; [discriminate | split; [discriminate |]].
              constructor; [split; assumption | exact Fr].
    + (* depth *)
      injection S as <-. left. exists [with_prog l (k (reading (task_in b l) Depth))]. finish. constructor; [apply So | constructor].
    + injection S as <-. left. exists [with_prog l (k (reading (task_in b l) (TypeAt lv)))]. finish. constructor; [apply So | constructor].
    + injection S as <-. left. exists [with_prog l (k (reading (task_in b l) (ValueAt lv)))]. finish. constructor; [apply So | constructor].
    + injection S as <-. left. exists [with_prog l (k (reading (task_in b l) (KnownAt lv)))]. finish. constructor; [apply So | constructor].
    + (* a context in force *)
      injection S as <-. left. exists [with_prog l (k (reading (task_in b l) (InForce c)))]. finish.
      * unfold reading. change (forces_of (task_in b l)) with (lforces l ++ bforces b).
        change (forces_of (task_in b' l)) with (lforces l ++ bforces b'). rewrite L. reflexivity.
      * constructor; [apply So | constructor].
    + (* a hole: a kept run makes none *)
      contradiction.
    + (* a name: named by the run's question and its place in it *)
      cbv zeta in S |- *. injection S as <-. left.
      assert (N : cell_name Name (map fst (open_of (task_in b l))) (place_of (task_in b l)) =
                  cell_name Name (map fst (open_of (task_in b' l))) (place_of (task_in b' l))).
      { unfold cell_name. change (open_of (task_in b l)) with (lopen l ++ bopen b).
        change (open_of (task_in b' l)) with (lopen l ++ bopen b').
        change (place_of (task_in b l)) with (lplace l ++ bplace b). change (place_of (task_in b' l)) with (lplace l ++ bplace b').
        rewrite !hd_keys_app, !here_app by assumption. reflexivity. }
      rewrite <- N, !goes_on_in by exact Pn.
      exists [Local (k (Ok (cell_name Name (map fst (open_of (task_in b l))) (place_of (task_in b l))))) (lstack l) (lscope l)
                    (lforces l) (lopen l) (advance (lplace l)) (lstage l) (lmain l)].
      finish. constructor; [apply Sg | constructor].
  - (* a tell: its outcome is each machine's *)
    right; left. exists f, v, k. split; [reflexivity | split; [apply So |]].
    split; [rewrite <- stays_in; apply (tell_goes m i (task_in b l) f v k m1); [rewrite prog_in; exact P | exact S0] |].
    intros m1' S'. rewrite <- stays_in. apply (tell_goes m' j (task_in b' l) f v k m1'); [rewrite prog_in; exact P | unfold Machine.step_task; rewrite prog_in, P; cbv zeta; exact S'].
  - (* a check of the first stage: a task beside *)
    rewrite K in S |- *. cbn in S |- *. injection S as <-. left. rewrite !goes_on_in by exact Pn.
    exists [Local k (lstack l) (lscope l) (lforces l) (lopen l) (advance (lplace l)) (lstage l) (lmain l);
            Local (Ask (Ruled q us) (fun r => Ret r)) [LCheck q a] (lscope l) (lforces l) (lopen l) (lplace l) (lstage l) false].
    finish. constructor; [apply Sg | constructor; [| constructor]].
    split; [exact On | split; [exact Pn | constructor; [exact I | constructor]]].
  - (* a put *)
    rewrite (entered_put_base b l pu) in S. rewrite (entered_put_base b' l pu).
    destruct (entered_put (task_in no_base l) pu) as [[sc' fo'] |] eqn:E; cbn [option_map fst snd] in S |- *.
    + injection S as <-. left.
      exists [Local body (LBack k None (lscope l) (lforces l) (lopen l) (lplace l) (lstage l) :: lstack l) sc' fo' (lopen l) (lplace l) (lstage l) (lmain l)].
      finish. constructor; [| constructor]. split; [exact On | split; [exact Pn |]].
      constructor; [split; assumption | exact Fr].
    + injection S as <-. left. rewrite !goes_on_in by exact Pn.
      exists [Local (k (Refused put_refused)) (lstack l) (lscope l) (lforces l) (lopen l) (advance (lplace l)) (lstage l) (lmain l)].
      finish. constructor; [apply Sg | constructor].
  - (* an attempt: a kept run opens none *)
    contradiction.
Qed.


(* ------------------------------------------------------------ a task of a run is its local part *)

Lemma frame_in_inj b f f' : frame_in b f = frame_in b f' -> f = f'.
Proof.
  destruct f, f'; simpl; intro E; try discriminate; injection E; intros; subst;
    repeat match goal with H : _ ++ _ = _ ++ _ |- _ => apply app_inv_tail in H end; subst; reflexivity.
Qed.

Lemma map_frame_in_inj b l l' : map (frame_in b) l = map (frame_in b) l' -> l = l'.
Proof.
  revert l'; induction l as [| f l IH]; intros [| f' l'] E; simpl in E; try discriminate; [reflexivity |].
  injection E as E1 E2. apply frame_in_inj in E1. f_equal; [exact E1 | apply IH, E2].
Qed.

(* No frame a run pushed is the asker's: it has opened a question more. *)
Lemma frame_in_not_asker b f k q sc pl st :
  sound_frame f -> frame_in b f <> Back k q sc (bforces b) (bopen b) pl st.
Proof.
  destruct f as [k0 q0 sc0 fo op pl0 st0 | q0 a0]; simpl; [intros [On _] E | intros _ E; discriminate].
  injection E as _ _ _ _ Eo _ _. apply (f_equal (@length _)) in Eo. rewrite length_app in Eo.
  destruct op; [contradiction | simpl in Eo; lia].
Qed.

Lemma stack_in_inj b stk stk' (mn mn' : bool) :
  sound_base b -> Forall sound_frame stk -> Forall sound_frame stk' ->
  map (frame_in b) stk ++ (if mn then bstack b else []) = map (frame_in b) stk' ++ (if mn' then bstack b else []) ->
  stk = stk' /\ mn = mn'.
Proof.
  intros (k & q & sc & pl & st & rest & Eb) F F'.
  assert (Side : forall s s', Forall sound_frame s' -> map (frame_in b) s ++ bstack b <> map (frame_in b) s').
  { intros s s' Fs E. rewrite Eb in E. revert s' Fs E. induction s as [| x s IH]; intros [| y s'] Fs E; simpl in E; try discriminate.
    - inversion Fs; subst. injection E as E _. symmetry in E. revert E. apply frame_in_not_asker. assumption.
    - inversion Fs; subst. injection E as _ E. apply (IH s'); assumption. }
  destruct mn, mn'; intro E.
  - apply app_inv_tail in E. split; [apply (map_frame_in_inj b), E | reflexivity].
  - rewrite app_nil_r in E. exfalso. apply (Side stk stk' F' E).
  - rewrite app_nil_r in E. exfalso. apply (Side stk' stk F (eq_sym E)).
  - rewrite !app_nil_r in E. split; [apply (map_frame_in_inj b), E | reflexivity].
Qed.

(* Over a base the asker stands on, a task of a run is its local part. *)
Lemma task_in_inj b l l' : sound_base b -> sound_local l -> sound_local l' -> task_in b l = task_in b l' -> l = l'.
Proof.
  intros Sb (_ & _ & F) (_ & _ & F') E. unfold task_in in E. injection E as Ep Es Esc Ef Eo Epl Est.
  apply app_inv_tail in Ef, Eo, Epl. destruct (stack_in_inj b _ _ _ _ Sb F F' Es) as [Ek Em].
  destruct l, l'; simpl in *; subst; reflexivity.
Qed.

Lemma map_task_in_inj b ls ls' :
  sound_base b -> Forall sound_local ls -> Forall sound_local ls' -> map (task_in b) ls = map (task_in b) ls' -> ls = ls'.
Proof.
  intros Sb F. revert ls'. induction F as [| l ls Sl F IH]; intros [| l' ls'] F' E; simpl in E; try discriminate; [reflexivity |].
  inversion F' as [| ? ? Sl' F2]; subst.
  assert (E1 : task_in b l = task_in b l') by exact (f_equal (fun x => hd (task_in b l) x) E).
  assert (E2 : map (task_in b) ls = map (task_in b) ls') by exact (f_equal (@tl _) E).
  f_equal; [exact (task_in_inj b l l' Sb Sl Sl' E1) | exact (IH ls' F2 E2)].
Qed.

Lemma replace_inj m i ts ts' : replace m i ts = replace m i ts' -> ts = ts'.
Proof. unfold replace, with_tasks. intro E. injection E as E. apply app_inv_tail in E. exact E. Qed.


(* ------------------------------------------------------------ readings of the groups *)

(* What a step reads of the machine, it reads of its groups (and of the
   verdicts, for a block that has left): two machines with the same
   groups read alike. *)
Section Same.
Variables (m m' : machine).
Hypothesis G : groups m = groups m'.

Lemma find_group_same g : find_group m g = find_group m' g.
Proof. unfold find_group. rewrite G. reflexivity. Qed.
Lemma up_of_same g : up_of m g = up_of m' g.
Proof. unfold up_of. rewrite find_group_same. reflexivity. Qed.
Lemma kind_of_same g : kind_of m g = kind_of m' g.
Proof. unfold kind_of. rewrite find_group_same. reflexivity. Qed.
Lemma layer_of_same g : layer_of m g = layer_of m' g.
Proof. unfold layer_of. rewrite find_group_same. reflexivity. Qed.
Lemma made_of_same g : made_of m g = made_of m' g.
Proof. unfold made_of. rewrite find_group_same. reflexivity. Qed.
Lemma chain_same g : chain m g = chain m' g.
Proof. unfold chain. rewrite <- G. symmetry. apply climb_agree. intros x _. symmetry. apply up_of_same. Qed.
Lemma within_same g a : within m g a = within m' g a.
Proof. unfold within. rewrite chain_same. reflexivity. Qed.
Lemma through_same g : through m g = through m' g.
Proof. unfold through. rewrite kind_of_same. reflexivity. Qed.
Lemma frame_of_same g : frame_of m g = frame_of m' g.
Proof. unfold frame_of. rewrite chain_same. f_equal. apply filter_ext_in. intros x _. rewrite through_same. reflexivity. Qed.
Lemma upto_frame_same l : upto_frame m l = upto_frame m' l.
Proof. induction l as [| x l IH]; simpl; [reflexivity |]. rewrite through_same, IH. reflexivity. Qed.
Lemma to_frame_same g : to_frame m g = to_frame m' g.
Proof. unfold to_frame. rewrite chain_same. apply upto_frame_same. Qed.
Lemma upto_round_same l : upto_round m l = upto_round m' l.
Proof. induction l as [| x l IH]; simpl; [reflexivity |]. rewrite kind_of_same, IH. reflexivity. Qed.
Lemma held_in_same gs f : held_in improve m gs f = held_in improve m' gs f.
Proof. unfold held_in. induction gs as [| x gs IH]; simpl; [reflexivity |]. rewrite IH, layer_of_same. reflexivity. Qed.
Lemma is_block_same g : is_block m g = is_block m' g.
Proof. unfold is_block. rewrite kind_of_same. reflexivity. Qed.
Lemma made_here_same g f : made_here m g f = made_here m' g f.
Proof.
  unfold made_here. rewrite frame_of_same, kind_of_same, to_frame_same. destruct (fact_of_code f); [reflexivity |].
  apply existsb_ext_in. intros x _. rewrite made_of_same. reflexivity.
Qed.
Lemma made_around_same g f : made_around m g f = made_around m' g f.
Proof.
  unfold made_around. destruct (fact_of_code f); [reflexivity |]. rewrite chain_same.
  apply existsb_ext_in. intros x _. rewrite made_of_same. reflexivity.
Qed.
Lemma made_inside_same g f : made_inside m g f = made_inside m' g f.
Proof.
  unfold made_inside. rewrite <- G. destruct (fact_of_code f); apply existsb_ext_in; intros h _;
    [destruct (kind h) |]; rewrite ?within_same; reflexivity.
Qed.
Lemma round_around_same h : round_around m h = round_around m' h.
Proof. unfold round_around. rewrite chain_same. apply find_ext. intro x. unfold is_round. rewrite kind_of_same. reflexivity. Qed.
Lemma held_same g f : held improve m g f = held improve m' g f.
Proof.
  unfold held. rewrite chain_same, held_in_same. f_equal. apply filter_ext_in. intros x _.
  rewrite round_around_same. destruct (round_around m' x); [apply made_inside_same | reflexivity].
Qed.
End Same.


(* ------------------------------------------------------------ a tell, read off the groups *)

(* How a tell goes: it stands, with the machine it leaves; it fails; or
   it waits. The step of a tell in Machine.v, which reads of the task its
   group and its block. *)
Inductive tell_result := Stands (m : machine) | Fails | Waits.

Definition tell_on (m : machine) (t : task) (f : fact) (v : nat) : tell_result :=
  let g := group_of t in
  let c := fact_code f in
  if negb (holds_no_hole cells_of f v) then Fails
  else if made_here m g c then
    match told_in improve shape_of m g c v with Some m1 => Stands m1 | None => Fails end
  else
    let own := match f with Owned b _ => Nat.eqb b (block_of t) | Made c => is_hole c end in
    let outside_try := match f with Owned _ _ => is_block m (frame_of m g) | Made _ => false end in
    if negb own || outside_try then Fails
    else if negb (made_around m g c) then Waits
    else match held improve m g c with
         | Some w => match improve c w v with
                     | None => Fails
                     | Some u => if Nat.eqb u w then Stands m else Waits
                     end
         | None => Waits
         end.

Lemma tell_step m i t f v k :
  prog_of t = Tell f v k ->
  step_task m i t = match tell_on m t f v with
                    | Stands m1 => Some (replace m1 i [stays t k])
                    | Fails => Some (conflict m (group_of t) (Clash (fact_code f) v))
                    | Waits => None
                    end.
Proof.
  intro P. unfold Machine.step_task, tell_on. rewrite P. cbv zeta.
  destruct (negb (holds_no_hole cells_of f v)); [reflexivity |].
  destruct (made_here m (group_of t) (fact_code f)); [destruct (told_in improve shape_of m (group_of t) (fact_code f) v); reflexivity |].
  destruct (_ || _); [reflexivity |]. destruct (negb (made_around m (group_of t) (fact_code f))); [reflexivity |].
  destruct (held improve m (group_of t) (fact_code f)) as [w |]; [| reflexivity].
  destruct (improve (fact_code f) w v) as [u |]; [| reflexivity]. destruct (Nat.eqb u w); reflexivity.
Qed.

Lemma tell_on_same m t t' f v :
  group_of t = group_of t' -> block_of t = block_of t' -> tell_on m t f v = tell_on m t' f v.
Proof. intros G B. unfold tell_on. rewrite G, B. reflexivity. Qed.

(* A tell reads only the groups: the tasks of the machine go through it. *)
Definition with_tasks_after ts r := match r with Stands m1 => Stands (with_tasks m1 ts) | r => r end.

Lemma told_in_tasks m ts g f v :
  told_in improve shape_of (with_tasks m ts) g f v = option_map (fun m1 => with_tasks m1 ts) (told_in improve shape_of m g f v).
Proof.
  assert (G : groups (with_tasks m ts) = groups m) by reflexivity.
  unfold told_in. rewrite (chain_same _ _ G), (upto_round_same _ _ G), (held_in_same _ _ G), (layer_of_same _ _ G).
  assert (T : forall x, tell_in (with_tasks m ts) g f x = with_tasks (tell_in m g f x) ts).
  { intro x. unfold tell_in. rewrite (find_group_same _ _ G). destruct (find_group m g); reflexivity. }
  destruct (negb _); [reflexivity |].
  simpl. destruct (find (layer_of m g) f) as [o |]; [| rewrite T; reflexivity].
  destruct (improve f o v) as [x |]; [| reflexivity]. destruct (Nat.eqb x o); [reflexivity | rewrite T; reflexivity].
Qed.

Lemma tell_on_tasks m ts t f v : tell_on (with_tasks m ts) t f v = with_tasks_after ts (tell_on m t f v).
Proof.
  assert (G : groups (with_tasks m ts) = groups m) by reflexivity.
  unfold tell_on. rewrite (made_here_same _ _ G), (is_block_same _ _ G), (frame_of_same _ _ G), (made_around_same _ _ G),
    (held_same _ _ G), told_in_tasks.
  destruct (negb (holds_no_hole cells_of f v)); [reflexivity |].
  destruct (made_here m (group_of t) (fact_code f)); [destruct (told_in improve shape_of m (group_of t) (fact_code f) v); reflexivity |].
  destruct (_ || _); [reflexivity |]. destruct (negb (made_around m (group_of t) (fact_code f))); [reflexivity |].
  destruct (held improve m (group_of t) (fact_code f)) as [w |]; [| reflexivity].
  destruct (improve (fact_code f) w v) as [u |]; [| reflexivity]. destruct (Nat.eqb u w); reflexivity.
Qed.

Lemma seen_tasks m ts t f : seen (with_tasks m ts) t f = seen m t f.
Proof. assert (G : groups (with_tasks m ts) = groups m) by reflexivity. unfold Machine.seen. rewrite (held_same _ _ G). reflexivity. Qed.

Lemma looks_tasks m0 b l m ts b' : looks_alike m0 b m b' l -> looks_alike m0 b (with_tasks m ts) b' l.
Proof. unfold looks_alike. destruct (lprog l) as [| [] | | | |]; try exact (fun x => x); rewrite ?seen_tasks; exact (fun x => x). Qed.

Lemma outermost_app_nonempty (a r : list nat) : r <> [] -> outermost (a ++ r) = outermost r.
Proof.
  intro N. induction a as [| x a IH]; [reflexivity |]. simpl. rewrite IH.
  destruct (a ++ r) eqn:E; [destruct a; [contradiction | discriminate] | reflexivity].
Qed.

(* A task of a run tells as its asker would: in the asker's group, for the
   asker's block. *)
Lemma tell_on_in m b l t f v :
  bopen b <> [] -> group_of t = bgroup b -> open_of t = bopen b ->
  tell_on m (task_in b l) f v = tell_on m t f v.
Proof.
  intros N G O. apply tell_on_same; [symmetry; exact G |]. unfold block_of. rewrite O.
  change (open_of (task_in b l)) with (lopen l ++ bopen b). rewrite map_app, outermost_app_nonempty; [reflexivity |].
  destruct (bopen b); [contradiction | discriminate].
Qed.

(* ------------------------------------------------------------ the record, taken *)

(* A step a run took, over the base [b1] it was asked on: a task of the
   run, by its local part, stepping in a machine to local tasks; telling;
   or the run's own task answering its asker. *)
Inductive entry :=
  | Moved (m : machine) (i : nat) (l : local) (ls : list local)
  | Told (l : local) (f : fact) (v : nat) (k : prog)
  | Answered (l : local) (r : result).

Section Record.
Variables (b1 b2 : base) (asker : task).

(* What the asker gets back for [r]. *)
Definition answer_of (b : base) (r : result) : task :=
  match bstack b with
  | Back k (Some q) sc fo op pl st :: rest => Task (k (passed declare q r)) rest sc fo op (bgroup b) (advance pl) st
  | _ => asker
  end.

(* A step that is neither a tell, nor the answer, nor a check failing. *)
Definition moves_kind (l : local) :=
  match lprog l with
  | Tell _ _ _ => False
  | Ret r => match lstack l with [] => lmain l = false | LCheck q a :: _ => agrees declare q a r = true | _ => True end
  | _ => True
  end.

(* The run, as it went from the pool [P] of its tasks: each step one of
   them took, until none is left. *)
Fixpoint went (P : list local) (es : list entry) : Prop :=
  match es with
  | [] => P = []
  | Moved m i l ls :: rest =>
      (exists n, nth_error P n = Some l /\ went (ls ++ without n P) rest) /\ moves_kind l /\
      nth_error (tasks m) i = Some (task_in b1 l) /\ step_task m i (task_in b1 l) = Some (replace m i (map (task_in b1) ls)) /\
      kept_kind b1 l /\ Forall sound_local ls
  | Told l f v k :: rest => (exists n, nth_error P n = Some l /\ went (with_prog l k :: without n P) rest) /\ lprog l = Tell f v k
  | Answered l r :: rest =>
      (exists n, nth_error P n = Some l /\ went (without n P) rest) /\ lprog l = Ret r /\ lstack l = [] /\ lmain l = true
  end.

(* The record holds where it is taken, from the machine [m]: what each
   step read answers there as it did, and each tell stands or fails,
   never waits. A tell that fails ends the run. *)
Fixpoint holds_from (m : machine) (es : list entry) : Prop :=
  match es with
  | [] => True
  | Moved m0 _ l _ :: rest => looks_alike m0 b1 m b2 l /\ holds_from m rest
  | Told _ f v _ :: rest => match tell_on m asker f v with Stands m1 => holds_from m1 rest | Fails => True | Waits => False end
  | Answered _ _ :: rest => holds_from m rest
  end.

(* What taking the record does: its tells told in turn, as the asker
   would, and its answers given. *)
Inductive taking := Took (m : machine) (rs : list result) | Failed (m : machine) (c v : nat) | Stuck.

Fixpoint take (m : machine) (es : list entry) : taking :=
  match es with
  | [] => Took m []
  | Moved _ _ _ _ :: rest => take m rest
  | Told _ f v _ :: rest =>
      match tell_on m asker f v with
      | Stands m1 => take m1 rest
      | Fails => Failed m (fact_code f) v
      | Waits => Stuck
      end
  | Answered _ r :: rest => match take m rest with Took m1 rs => Took m1 (r :: rs) | x => x end
  end.

Local Abbreviation reaches := (reaches improve final whole cells_of shape_of rule declare).

Lemma reaches_trans x y z : reaches x y -> reaches y z -> reaches x z.
Proof.
  induction 1 as [x | x y' y E R IH | x y' y E R IH]; intro Z;
    [exact Z | eapply reaches_step; [exact E | apply IH, Z] | eapply reaches_past; [exact E | apply IH, Z]].
Qed.

Lemma reaches_one x i t y : nth_error (tasks x) i = Some t -> step_task x i t = Some y -> reaches x y.
Proof. intros H S. eapply reaches_past; [left; exists i, t; split; eassumption | apply reaches_here]. Qed.

Lemma in_without_l {A} n (l : list A) x : In x (without n l) -> In x l.
Proof.
  unfold without. intro H. apply in_app_or in H as [H | H].
  - rewrite <- (firstn_skipn n l). apply in_or_app. left. exact H.
  - rewrite <- (firstn_skipn (S n) l). apply in_or_app. right. exact H.
Qed.

Lemma forall_without {A} (p : A -> Prop) n l : Forall p l -> Forall p (without n l).
Proof. rewrite !Forall_forall. intros H x Hx. apply H, (in_without_l n), Hx. Qed.

Lemma forall_nth {A} (p : A -> Prop) n l x : Forall p l -> nth_error l n = Some x -> p x.
Proof. rewrite Forall_forall. intros H E. apply H. eapply nth_error_In. exact E. Qed.

(* The run's own task answering: its asker goes on. *)
Lemma answer_step M i l r :
  sound_base b2 -> lprog l = Ret r -> lstack l = [] -> lmain l = true ->
  step_task M i (task_in b2 l) = Some (replace M i [answer_of b2 r]).
Proof.
  intros (k & q & sc & pl & st & rest & Eb) Pr Ps Pm. unfold Machine.step_task. rewrite prog_in, Pr. cbv zeta.
  change (stack (task_in b2 l)) with (map (frame_in b2) (lstack l) ++ (if lmain l then bstack b2 else [])).
  rewrite Ps, Pm, Eb. simpl. unfold Machine.back_to.
  change (stack (task_in b2 l)) with (map (frame_in b2) (lstack l) ++ (if lmain l then bstack b2 else [])).
  rewrite Ps, Pm, Eb. unfold answer_of. rewrite Eb. reflexivity.
Qed.

Lemma in_tasks_at (X : list task) P A R n l :
  Permutation X (map (task_in b2) P ++ A ++ R) -> nth_error P n = Some l -> exists i, nth_error X i = Some (task_in b2 l).
Proof.
  intros Pm H. apply In_nth_error. apply (Permutation_in _ (Permutation_sym Pm)). apply in_or_app. left.
  apply in_map. eapply nth_error_In. exact H.
Qed.

Lemma without_map_perm (X : list task) P A R n l i :
  Permutation X (map (task_in b2) P ++ A ++ R) -> nth_error P n = Some l -> nth_error X i = Some (task_in b2 l) ->
  Permutation (without i X) (map (task_in b2) (without n P) ++ A ++ R).
Proof.
  intros Pm Hn Hi. apply (Permutation_cons_inv (a := task_in b2 l)).
  eapply Permutation_trans; [apply Permutation_sym, without_perm, Hi |]. eapply Permutation_trans; [exact Pm |].
  destruct (nth_error_split P n Hn) as (l1 & l2 & -> & Len).
  assert (W : without n (l1 ++ l :: l2) = l1 ++ l2).
  { unfold without. rewrite firstn_app, skipn_app, <- Len, Nat.sub_diag, firstn_all, (skipn_all2 l1) by lia.
    rewrite Nat.sub_succ_l, Nat.sub_diag by lia. simpl. rewrite app_nil_r. reflexivity. }
  rewrite W, !map_app. simpl. rewrite <- !app_assoc. simpl. apply Permutation_sym, Permutation_middle.
Qed.

(* Taken where it holds, the record is the run done again: from the
   machine where the run's first task stands, the run's steps reach the
   machine the take leaves, up to the order of the tasks. *)
Theorem replays m P es (X A R : list task) :
  sound_base b1 -> sound_base b2 -> bopen b2 <> [] -> group_of asker = bgroup b2 -> open_of asker = bopen b2 ->
  Forall sound_local P -> went P es -> holds_from m es ->
  Permutation X (map (task_in b2) P ++ A ++ R) ->
  match take m es with
  | Took m1 rs => exists X1, reaches (with_tasks m X) (with_tasks m1 X1) /\
                             Permutation X1 (map (answer_of b2) rs ++ A ++ R)
  | Failed m1 c v => exists X1, reaches (with_tasks m X) (conflict (with_tasks m1 X1) (bgroup b2) (Clash c v))
  | Stuck => False
  end.
Proof.
  intros Sb1 Sb2 On2 Ga Oa. revert m P X A.
  induction es as [| e es IH]; intros m P X A SP W H Pm.
  - simpl in W. subst P. simpl. exists X. split; [apply reaches_here | exact Pm].
  - destruct e as [m0 i0 l ls | l f v k | l r].
    + (* a step of a task of the run *)
      destruct W as ((n & Hn & W) & Mk & Hi0 & S0 & K & Sls). destruct H as [Lk H]. simpl (take m _).
      destruct (in_tasks_at X P A R n l Pm Hn) as [i Hi].
      assert (Sl : sound_local l) by exact (forall_nth _ n P l SP Hn).
      destruct (step_moves m0 i0 b1 l _ (with_tasks m X) i b2 Sb1 Sb2 Sl K Hi0 Hi (looks_tasks _ _ _ _ _ _ Lk) S0)
        as [(ls' & E1 & S1 & Sls') | [(f & v & k & Pt & _) | [(r & Pr & Ps & Pmn & _) | (q & a & r & rest & Pr & Ps & Ag & _)]]].
      * apply replace_inj in E1. apply (map_task_in_inj b1) in E1; [| exact Sb1 | exact Sls | exact Sls']. subst ls'.
        assert (Pm' : Permutation (map (task_in b2) ls ++ without i X) (map (task_in b2) (ls ++ without n P) ++ A ++ R)).
        { rewrite map_app, <- app_assoc. apply Permutation_app_head. eapply without_map_perm; eassumption. }
        assert (SP' : Forall sound_local (ls ++ without n P)) by (apply Forall_app; split; [exact Sls | apply forall_without, SP]).
        specialize (IH m _ _ A SP' W H Pm').
        destruct (take m es) as [m1 rs | m1 c v |];
          [destruct IH as (X1 & R1 & P1); exists X1; split; [| exact P1] | destruct IH as (X1 & R1); exists X1 | contradiction];
          (eapply reaches_trans; [eapply reaches_one; [exact Hi | exact S1] | exact R1]).
      * unfold moves_kind in Mk. rewrite Pt in Mk. contradiction.
      * unfold moves_kind in Mk. rewrite Pr, Ps, Pmn in Mk. discriminate.
      * unfold moves_kind in Mk. rewrite Pr, Ps, Ag in Mk. discriminate.
    + (* a tell *)
      destruct W as ((n & Hn & W) & Pt). simpl in H |- *.
      destruct (in_tasks_at X P A R n l Pm Hn) as [i Hi].
      assert (Sl : sound_local l) by exact (forall_nth _ n P l SP Hn).
      pose proof (tell_step (with_tasks m X) i (task_in b2 l) f v k Pt) as St.
      rewrite tell_on_tasks, (tell_on_in m b2 l asker f v On2 Ga Oa) in St.
      destruct (tell_on m asker f v) as [m1 | |] eqn:T; simpl in St; [| | contradiction].
      * assert (Pm' : Permutation (task_in b2 (with_prog l k) :: without i X)
                                  (map (task_in b2) (with_prog l k :: without n P) ++ A ++ R)).
        { simpl. apply perm_skip. eapply without_map_perm; eassumption. }
        assert (SP' : Forall sound_local (with_prog l k :: without n P)).
        { constructor; [| apply forall_without, SP]. destruct Sl as (? & ? & ?). split; [| split]; assumption. }
        specialize (IH m1 _ _ A SP' W H Pm').
        destruct (take m1 es) as [m2 rs | m2 c w |];
          [destruct IH as (X1 & R1 & P1); exists X1; split; [| exact P1] | destruct IH as (X1 & R1); exists X1 | contradiction];
          (eapply reaches_trans; [eapply reaches_one; [exact Hi | exact St] | exact R1]).
      * exists X. eapply reaches_one; [exact Hi | exact St].
    + (* the run's answer *)
      destruct W as ((n & Hn & W) & Pr & Ps & Pmn). simpl in H.
      destruct (in_tasks_at X P A R n l Pm Hn) as [i Hi].
      pose proof (answer_step (with_tasks m X) i l r Sb2 Pr Ps Pmn) as St.
      assert (Pm' : Permutation (answer_of b2 r :: without i X) (map (task_in b2) (without n P) ++ (answer_of b2 r :: A) ++ R)).
      { eapply Permutation_trans; [apply perm_skip; eapply without_map_perm; eassumption |].
        rewrite app_assoc. simpl. rewrite <- app_assoc. apply Permutation_middle. }
      specialize (IH m _ _ _ (forall_without _ n P SP) W H Pm'). simpl.
      destruct (take m es) as [m1 rs | m1 c v |];
        [destruct IH as (X1 & R1 & P1); exists X1;
           split; [| simpl; eapply Permutation_trans; [exact P1 | simpl; apply Permutation_sym, Permutation_middle]]
        | destruct IH as (X1 & R1); exists X1 | contradiction];
        (eapply reaches_trans; [eapply reaches_one; [exact Hi | exact St] | exact R1]).
Qed.

End Record.

End Memory.

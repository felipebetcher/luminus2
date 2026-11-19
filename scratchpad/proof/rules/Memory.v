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
From Stdlib Require Import List Arith Bool.
From Proof Require Import Design Machine.
Import ListNotations.

Section Memory.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Local Abbreviation step_task := (step_task improve final cells_of rule declare).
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
Definition sound_base (b : base) := exists k q sc fo op pl st rest, bstack b = Back k (Some q) sc fo op pl st :: rest.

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
  (exists m0, (m0 = m \/ told_in improve m (group_of t) c v = Some m0) /\ m1 = replace m0 j [t']) \/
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
  - destruct (told_in improve m (group_of t) (fact_code f) v) as [m0 |] eqn:T; injection S as <-;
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
      * destruct Sb as (k0 & q0 & sc0 & fo0 & op0 & pl0 & st0 & rest0 & Eb).
        destruct Sb' as (k1 & q1 & sc1 & fo1 & op1 & pl1 & st1 & rest1 & Eb').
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
        destruct Sb as (? & ? & ? & ? & ? & ? & ? & ? & ->). destruct Sb' as (? & ? & ? & ? & ? & ? & ? & ? & ->). reflexivity. }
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

End Memory.

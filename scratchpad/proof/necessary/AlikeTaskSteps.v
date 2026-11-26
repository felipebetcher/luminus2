(* `alike_steps_alike` (EngineStatements.v): the cases of `AtLeast`,
   `FinalValue`, `Bound` and `Ask`, by `alike_steps_alike_by`
   (AlikeSteps.v), proved in the form `alike_steps_alike_by_given`: of a
   task in no equation's run, between two well-formed alike states the
   second of which faults no more than the first.

   - The reads are proved (`alike_steps_alike_read`): the other state's
     task alike reads the same, and the step replaces the task alone
     (`replaces_alone`, over `alike_after`, AlikeEdits.v).
   - `Ask` is proved but where its question assumes something of itself
     (`alike_steps_alike_ask_given_holds`), which opens a round; that case
     (`alike_steps_alike_round`) rests on the search's check of pairs of
     reached states (`PAIRS=1 sh search/holes.sh`, the tally
     `alike_steps_alike (pairs of states reached) Ask`).
   - A task in an equation's run rests on the same check, as in
     AlikeSteps.v.

   `Ask`'s case as `alike_steps_alike_by` is false of a state no run
   reaches, which is why `alike_steps_alike` takes both states reached: `alike`
   holds tasks as a set, so a state may hold a task twice, and where it
   asks a question that assumes something of itself, each copy opens a
   round of one name. The form `_given` takes both states well formed,
   which holds no two tasks of one name. *)
From Stdlib Require Import List Permutation.
From Proof Require Import Engine EngineStatements fixpoint.Information necessary.AlikeSteps
  fixpoint.AtLeast fixpoint.FinalValue fixpoint.Bound fixpoint.Ask fixpoint.lemmas.Foundations fixpoint.lemmas.AlikeEdits.
From Proof Require fixpoint.lemmas.KeepsNone fixpoint.lemmas.Covering fixpoint.lemmas.Reads.
Import ListNotations.

Section TaskSteps.
Variable L : language.

Definition alike_steps_alike_at_least : Prop := alike_steps_alike_by L is_at_least.
Definition alike_steps_alike_final_value : Prop := alike_steps_alike_by L is_final_value.
Definition alike_steps_alike_bound : Prop := alike_steps_alike_by L is_bound.
Definition alike_steps_alike_ask : Prop := alike_steps_alike_by L is_ask.

(* `Ask`'s case where the other state is reached as well. *)
Definition alike_steps_alike_ask_given : Prop :=
  forall s1 s2 i t r, laws L -> reached L s1 -> reached L s2 -> mode_of s1 = Running -> alike L s1 s2 -> fault_free L s1 ->
    nth_error (tasks s1) i = Some t -> is_ask (program t) -> step_task L s1 i t = Some r ->
    exists s2', runs L s2 s2' /\ alike L (step_ends L r) s2'.

(* ------------------------------------------------------------ the reads, proved

   A read by `AtLeast`, `FinalValue` or `Bound`, of a task in no
   equation's run, between two well-formed alike states the second of
   which faults no more than the first (`alike_steps_alike_by_given`):
   the other state's task alike reads the same, for a running state
   keeps no conflict, a view's facts hold the same values layer by layer
   (`group_alike`), the blocks gone are one set, and a decision is the
   view's (`views_alike`); the step replaces the task alone
   (`alike_after`). *)

Lemma keeps_none s : wf L s -> mode_of s = Running -> fixpoint.lemmas.Covering.keeps_no_conflict s.
Proof.
  intros W M h Hh. apply fixpoint.lemmas.KeepsNone.group_keeps_none_iff.
  destruct (proj1 (fixpoint.lemmas.KeepsNone.calm_iff s M) (wf_running_keeps_none L s W)) as (_ & G & _).
  apply fixpoint.lemmas.KeepsNone.group_keeps_none_iff. now rewrite (G h Hh).
Qed.

Lemma gone_alike s1 s2 b : alike L s1 s2 -> gone s2 b = gone s1 b.
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & V & _). unfold gone.
  destruct (existsb _ (verdicts s1)) eqn:E1.
  - apply existsb_exists in E1 as (e & He & Ee). apply existsb_exists. exists e. split; [exact (Permutation_in _ V He)|exact Ee].
  - destruct (existsb _ (verdicts s2)) eqn:E2; [|reflexivity]. exfalso.
    apply existsb_exists in E2 as (e & He & Ee).
    assert (T : existsb (fun e => block_eqb (fst e) b) (verdicts s1) = true)
      by (apply existsb_exists; exists e; split; [exact (Permutation_in _ (Permutation_sym V) He)|exact Ee]).
    congruence.
Qed.

Lemma holds_joined f a b : holds (joined L f a b) = match join L f (holds a) (holds b) with Some v => v | None => holds b end.
Proof. unfold joined. now destruct (join L f (holds a) (holds b)). Qed.

Section Views.
Variables (s1 s2 : state) (g : list nat).
Hypotheses (W1 : wf L s1) (W2 : wf L s2) (A : alike L s1 s2).
Hypotheses (F : find_group s1 g <> None) (U : failed_at s1 g = false).

(* What a view holds of a fact, the other's holds at the same value. *)
Lemma held_alike f : option_map holds (held L s2 g f) = option_map holds (held L s1 g f).
Proof.
  unfold held. rewrite <- (chain_same L s1 s2 W1 W2 A g F U).
  assert (Ly : forall y, In y (chain s1 g) ->
            option_rel told_alike (assoc fact_eqb (layer_facts s1 y) f) (assoc fact_eqb (layer_facts s2 y) f)).
  { intros y Hy. destruct (find_group s1 y) as [k|] eqn:Ek; [|exfalso; exact (chain_found L s1 g W1 F y Hy Ek)].
    destruct (unfailed_on_chain L s1 g y W1 U Hy) as [Fy Fa].
    destruct (find_partner L s1 s2 W2 A y k Ek Fa) as (k2 & Ek2 & G).
    unfold layer_facts. rewrite Ek, Ek2.
    assert (Nk : is_failed k = false).
    { destruct (is_failed k) eqn:E; [|reflexivity]. exfalso.
      assert (T : existsb (fun x => match find_group s1 x with Some h => is_failed h | None => false end) (chain s1 y) = true)
        by (apply existsb_exists; exists y; split; [apply chain_has|now rewrite Ek]).
      unfold failed_at in Fy. congruence. }
    unfold group_alike_top in G. unfold is_failed in Nk.
    destruct (main k) as [[]|]; try discriminate Nk; destruct G as (_ & _ & _ & _ & Fc & _); exact (Fc f). }
  revert Ly. generalize (chain s1 g) as l. induction l as [|y l IH]; intros Ly; [reflexivity|]. cbn.
  pose proof (IH (fun z Hz => Ly z (or_intror Hz))) as I. pose proof (Ly y (or_introl eq_refl)) as Y.
  destruct (assoc fact_eqb (layer_facts s1 y) f) as [v1|], (assoc fact_eqb (layer_facts s2 y) f) as [v2|]; try contradiction;
    [|exact I].
  destruct Y as [Hv _].
  destruct (fold_right _ None l) as [w2|], (fold_right _ None l) as [w1|]; cbn in I |- *; try discriminate; [|now rewrite Hv].
  injection I as Hw. now rewrite !holds_joined, Hw, Hv.
Qed.

(* A read of a fact, a decision or a threshold, by tasks alike, answers
   alike. *)
Lemma read_alike t u : task_alike t u -> group_of t = g -> mode_of s1 = Running ->
  (exists f v k, program t = AtLeast f v k) \/ (exists f k, program t = FinalValue f k) \/ (exists x k, program t = Bound x k) ->
  read L s2 u = read L s1 t.
Proof.
  intros (Pu & _ & _ & Gu & _ & Wu & _) Gt M Hp. pose proof (alike_mode L s1 s2 A) as M2.
  assert (C : forall s, wf L s -> mode_of s = Running -> forall x, conflicting_in L s g x = false)
    by (intros s W Ms x; exact (fixpoint.lemmas.Covering.unmarked L s g x (keeps_none s W Ms))).
  assert (Sn : forall f, option_map holds (seen L s2 u f) = option_map holds (seen L s1 t f)).
  { intros f. unfold seen. rewrite <- Wu, <- Gu, Gt, (gone_alike s1 s2 _ A).
    destruct (block_eqb _ _ || gone s1 _); [exact (held_alike f)|reflexivity]. }
  unfold read. cbv zeta. rewrite <- Pu, <- Gu, Gt.
  destruct Hp as [(f & v & k & ->)|[(f & k & ->)|(x & k & ->)]]; rewrite (C s1 W1 M), (C s2 W2 (eq_trans (eq_sym M2) M)).
  - specialize (Sn f). destruct (seen L s2 u f), (seen L s1 t f); cbn in Sn; try discriminate; [|reflexivity].
    injection Sn as ->. reflexivity.
  - specialize (Sn f). destruct (seen L s2 u f), (seen L s1 t f); cbn in Sn; try discriminate; [|reflexivity].
    injection Sn as ->. reflexivity.
  - destruct (find_group s1 g) as [h|] eqn:Eh; [|contradiction]. destruct (find_group_some s1 g h Eh) as [Hh Gh].
    pose proof A as (_ & _ & _ & Vw & _). rewrite <- Gh in U. destruct (Vw h Hh U) as (_ & _ & _ & D & _).
    rewrite Gh in D. now rewrite (D (decided_hole x)).
Qed.
End Views.

Ltac keeps := unfold made_in, posting, edit_group;
  first [reflexivity | match goal with |- context [find_group ?a ?b] => destruct (find_group a b) end; reflexivity].
Ltac routine := first [ unfold replace, with_choices, posting; cbn [tasks with_tasks]; rewrite ?fixpoint.lemmas.Reads.tasks_edit_group; reflexivity
                      | keeps ].

(* A step that replaces its task alone, by tasks alike in both states, of
   no equation's run, keeps them alike. *)
Lemma replaces_alone s1 s2 i j t u ns ns' : mode_of s1 = Running -> alike L s1 s2 -> wf L s1 -> wf L s2 -> fault_free L s2 ->
  nth_error (tasks s1) i = Some t -> nth_error (tasks s2) j = Some u -> task_alike t u -> joined_by t = None ->
  Forall2 task_alike ns ns' -> (forall w, In w ns -> joined_by w = None) ->
  step_task L s2 j u = Some (replace s2 j ns') ->
  exists s2', runs L s2 s2' /\ alike L (step_ends L (replace s1 i ns)) s2'.
Proof.
  intros M A W1 W2 F2 Ht Hu Tu Jt Fn Jn S2.
  assert (M2 : mode_of s2 = Running) by exact (eq_trans (eq_sym (alike_mode L s1 s2 A)) M).
  apply (finish L s2 j u _ _ F2 M2 Hu S2).
  - apply (alike_after L s1 s2 (replace s1 i ns) (replace s2 j ns')
             (fun _ => []) i j t u ns ns' W1 W2 A (edits_same s1) (edits_same s2) Ht Hu Tu Jt); try routine.
    + exact Fn.
    + exact Jn.
    + exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 A)))))).
    + apply (made_same L s1 s2); [exact A|intros; apply made_around_with_tasks..].
  - apply (fun E => proj2 (step_ends_edit L (fun _ => []) s1 _ E (wf_refuted_failed L s1 W1))); exact (edits_same s1).
  - apply (fun E => proj2 (step_ends_edit L (fun _ => []) s2 _ E (wf_refuted_failed L s2 W2))); exact (edits_same s2).
Qed.

(* The case of a read, which replaces its task alone. *)
Lemma alike_steps_alike_read (P : prog -> Prop) :
  (forall p, P p -> (exists f v k, p = AtLeast f v k) \/ (exists f k, p = FinalValue f k) \/ (exists x k, p = Bound x k)) ->
  alike_steps_alike_by_given L P.
Proof.
  intros HP s1 s2 i t r _ _ M A F1 W1 W2 F2 Qt Ht Pt Hs. pose proof (HP _ Pt) as Hp.
  pose proof (plain_joined t Qt) as Jt. pose proof (unfailed_step L _ _ _ _ Hs) as U. pose proof (fixpoint.lemmas.Reads.step_not_ready L _ _ _ _ Hs) as Rt.
  destruct (partner_task L _ _ _ _ A Ht U Jt) as (j & u & Hu & Tu).
  pose proof Tu as (Pu & Su & Au & Gu & Nu & Wu & Ou & Du).
  assert (Qu : in_equation (stack u) = false) by (rewrite <- Su; exact Qt).
  pose proof (group_found L s1 t W1 (nth_error_In _ _ Ht)) as G1.
  assert (U2 : failed_at s2 (group_of u) = false) by (rewrite <- Gu; exact (failed_same L s1 s2 W1 W2 A _ G1 U)).
  assert (M2 : mode_of s2 = Running) by exact (eq_trans (eq_sym (alike_mode L s1 s2 A)) M).
  pose proof (read_alike s1 s2 (group_of t) W1 W2 A G1 U t u Tu eq_refl M Hp) as R.
  assert (Sp : forall s k j, in_equation (stack k) = false -> failed_at s (group_of k) = false ->
             (exists f v k', program k = AtLeast f v k') \/ (exists f k', program k = FinalValue f k') \/ (exists x k', program k = Bound x k') ->
             step_task L s j k = match read L s k with Some (p, from) => Some (replace s j [reading s k p from]) | None => None end).
  { intros s k j' Qk Uk Hk. unfold step_task. cbv zeta. rewrite (waits_plain k Qk).
    destruct Hk as [(f & v & k' & Pk)|[(f & k' & Pk)|(x & k' & Pk)]];
      unfold ready_choice; rewrite Pk; cbn [writes]; rewrite Bool.andb_false_r, Uk; reflexivity. }
  rewrite (Sp s1 t i Qt U Hp) in Hs. destruct (read L s1 t) as [[p from]|] eqn:R1; [|discriminate Hs].
  injection Hs as <-.
  assert (S2 : step_task L s2 j u = Some (replace s2 j [reading s2 u p from])).
  { rewrite (Sp s2 u j Qu U2) by (now rewrite <- Pu). now rewrite R. }
  assert (Tr : task_alike (reading s1 t p from) (reading s2 u p from)).
  { unfold reading, kept_sources. rewrite M, M2. repeat split; cbn; try congruence; apply Du. }
  exact (replaces_alone s1 s2 i j t u [reading s1 t p from] [reading s2 u p from] M A W1 W2 F2 Ht Hu Tu Jt
           (Forall2_cons _ _ Tr (Forall2_nil _)) (fun w Hw => ltac:(destruct Hw as [<-|[]]; unfold joined_by, reading; cbn; exact Jt)) S2).
Qed.

Theorem alike_steps_alike_at_least_given_holds : alike_steps_alike_by_given L is_at_least.
Proof. apply alike_steps_alike_read. intros p H; now left. Qed.
Theorem alike_steps_alike_final_value_given_holds : alike_steps_alike_by_given L is_final_value.
Proof. apply alike_steps_alike_read. intros p H; now right; left. Qed.
Theorem alike_steps_alike_bound_given_holds : alike_steps_alike_by_given L is_bound.
Proof. apply alike_steps_alike_read. intros p H; now right; right. Qed.

(* ------------------------------------------------------------ `Ask`

   A question answered above, or entered under the task, replaces the
   task alone, as a read does. A question that assumes something of
   itself opens a round: a group of the task's name, its start, and the
   waiter of the task (`enter_rule`). That case is left open
   (`alike_steps_alike_round`): it needs `alike_after` for a group
   opened, fresh, under a group of the state, which `edits` does not
   cover, and the round's kind holds its start task with what the task's
   run read (`depends`), which `alike` reads only as a set. It rests on
   the search's check of pairs of reached states (`alike_steps_alike
   (pairs of states reached) Ask`). *)

Definition alike_steps_alike_round : Prop :=
  forall s1 s2 i t r q k x, laws L -> reached L s1 -> mode_of s1 = Running -> alike L s1 s2 -> fault_free L s1 ->
    wf L s1 -> wf L s2 -> fault_free L s2 -> in_equation (stack t) = false ->
    nth_error (tasks s1) i = Some t -> program t = Ask q k -> assoc question_eqb (asked t) q = None -> assumption L q = Some x ->
    step_task L s1 i t = Some r -> exists s2', runs L s2 s2' /\ alike L (step_ends L r) s2'.

Theorem alike_steps_alike_ask_given_holds : alike_steps_alike_round -> alike_steps_alike_by_given L is_ask.
Proof.
  intros Round s1 s2 i t r La R1 M A F1 W1 W2 F2 Qt Ht (q & k & Hp) Hs.
  pose proof Hs as Hs0. pose proof (plain_joined t Qt) as Jt. pose proof (unfailed_step L _ _ _ _ Hs) as U. pose proof (fixpoint.lemmas.Reads.step_not_ready L _ _ _ _ Hs) as Rt.
  destruct (partner_task L _ _ _ _ A Ht U Jt) as (j & u & Hu & Tu).
  pose proof Tu as (Pu & Su & Au & Gu & Nu & Wu & Ou & Du).
  assert (Qu : in_equation (stack u) = false) by (rewrite <- Su; exact Qt).
  pose proof (group_found L s1 t W1 (nth_error_In _ _ Ht)) as G1.
  assert (U2 : failed_at s2 (group_of u) = false) by (rewrite <- Gu; exact (failed_same L s1 s2 W1 W2 A _ G1 U)).
  assert (St : forall s v j', in_equation (stack v) = false -> ready_choice L v = false -> failed_at s (group_of v) = false ->
             program v = Ask q k -> step_task L s j' v = Some (enter_rule L s j' v q k)).
  { intros s v j' Qv Rv Uv Pv. unfold step_task. cbv zeta. rewrite (waits_plain v Qv), Rv, Uv, Pv. reflexivity. }
  rewrite (St s1 t i Qt Rt U Hp) in Hs. injection Hs as <-.
  pose proof (St s2 u j Qu (eq_trans (ready_alike L t u Tu) Rt) U2 (eq_trans (eq_sym Pu) Hp)) as S2.
  assert (Go : forall p, Forall2 task_alike [goes_on t p] [goes_on u p] /\ (forall w, In w [goes_on t p] -> joined_by w = None)).
  { intros p. split; [constructor; [now apply goes_on_alike|constructor]|]. intros w [<-|[]]. unfold joined_by, goes_on. cbn. exact Jt. }
  assert (Un : forall z, enter_rule L s2 j u q k = z -> step_task L s2 j u = Some z) by (intros z <-; exact S2).
  clear S2. unfold enter_rule at 1 in Un.
  rewrite <- Au in Un. try rewrite <- Nu in Un; try rewrite <- Su in Un; try rewrite <- Gu in Un; try rewrite <- Wu in Un; try rewrite <- Ou in Un.
  destruct (assoc question_eqb (asked t) q) as [[a|]|] eqn:Q.
  - unfold enter_rule. rewrite Q.
    exact (replaces_alone s1 s2 i j t u _ _ M A W1 W2 F2 Ht Hu Tu Jt (proj1 (Go _)) (proj2 (Go _)) (Un _ eq_refl)).
  - unfold enter_rule. rewrite Q.
    exact (replaces_alone s1 s2 i j t u _ _ M A W1 W2 F2 Ht Hu Tu Jt (proj1 (Go _)) (proj2 (Go _)) (Un _ eq_refl)).
  - destruct (assumption L q) as [x|] eqn:X.
    + exact (Round s1 s2 i t _ q k x La R1 M A F1 W1 W2 F2 Qt Ht Hp Q X Hs0).
    + unfold enter_rule. rewrite Q, X. cbv zeta.
      pose proof (Un _ eq_refl) as S2.
      refine (replaces_alone s1 s2 i j t u _ _ M A W1 W2 F2 Ht Hu Tu Jt _ _ S2).
      * constructor; [|constructor]. repeat split; cbn; try reflexivity; apply Du.
      * intros w [<-|[]]. exact Jt.
Qed.
End TaskSteps.

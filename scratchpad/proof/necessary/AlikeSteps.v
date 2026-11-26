(* `alike_steps_alike` (EngineStatements.v), split by verb: its case of
   a step of a task whose program [P] admits, before the step's end. The
   statement is assembled from the cases of every verb and of a group's
   own steps.

   - `alike_steps_alike_tell` and `alike_steps_alike_ret` rest on the
     search's check of pairs of reached states (`PAIRS=1 sh
     search/holes.sh`, the tallies `alike_steps_alike (pairs of states
     reached) Tell` and `Ret`). A proof needs the tell's meeting to read
     the views alone, of states whose layers differ: its classes,
     canonical members, the equations posted around, and the refutation
     at the end of the step.
   - `MakeHole`, `MakeDecided`, `Post` and `Require` are proved, of a task
     in no equation's run, where both states are well formed and the
     second faults no more than the first (`alike_steps_alike_by_given`):
     the other state's task alike takes the same step, and two alike
     states edited alike stay alike (`alike_after`,
     fixpoint/lemmas/AlikeEdits.v). A task in an equation's run keeps
     what it writes in its frame (`keeping`); that case rests on the
     search's pair check. Neither premise is read by a step: every
     reached state is well formed (`wf_reached`), and two alike states
     fault alike, which the assembly needs of every case. *)
From Stdlib Require Import List Relations.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.Tell fixpoint.Ret fixpoint.MakeHole
  fixpoint.MakeDecided fixpoint.Post fixpoint.Require fixpoint.KnownBy fixpoint.lemmas.Foundations fixpoint.lemmas.AlikeEdits.
From Proof Require fixpoint.lemmas.Assembly fixpoint.lemmas.Reads fixpoint.lemmas.Heads.
Import ListNotations.

Section AlikeSteps.
Variable L : language.

Definition alike_steps_alike_by (P : prog -> Prop) : Prop :=
  forall s1 s2 i t r, laws L -> reached L s1 -> mode_of s1 = Running -> alike L s1 s2 -> fault_free L s1 ->
    nth_error (tasks s1) i = Some t -> P (program t) -> step_task L s1 i t = Some r ->
    exists s2', runs L s2 s2' /\ alike L (step_ends L r) s2'.

Definition alike_steps_alike_tell : Prop := alike_steps_alike_by is_tell.
Definition alike_steps_alike_ret : Prop := alike_steps_alike_by is_ret.

(* The case, of a task that is not an equation's run, between two
   well-formed states the second of which faults no more than the first. *)
Definition alike_steps_alike_by_given (P : prog -> Prop) : Prop :=
  forall s1 s2 i t r, laws L -> reached L s1 -> mode_of s1 = Running -> alike L s1 s2 -> fault_free L s1 ->
    wf L s1 -> wf L s2 -> fault_free L s2 -> in_equation (stack t) = false ->
    nth_error (tasks s1) i = Some t -> P (program t) -> step_task L s1 i t = Some r ->
    exists s2', runs L s2 s2' /\ alike L (step_ends L r) s2'.

(* ------------------------------------------------------------ the frame of each case *)

Lemma partner_task s1 s2 i t : alike L s1 s2 -> nth_error (tasks s1) i = Some t -> failed_at s1 (group_of t) = false ->
  joined_by t = None -> exists j u, nth_error (tasks s2) j = Some u /\ task_alike t u.
Proof.
  intros A Ht F J. pose proof (proj1 A t (nth_error_In _ _ Ht) F) as H. unfold holds_task_here in H. rewrite J in H.
  destruct H as (u & Hu & Tu). destruct (In_nth_error _ _ Hu) as (j & Hj). now exists j, u.
Qed.

Lemma goes_on_alike t u p : task_alike t u -> task_alike (goes_on t p) (goes_on u p).
Proof. intros (P & S & A & G & N & W & O & D). repeat split; cbn; try congruence; apply D. Qed.

Lemma joined_alike t u : task_alike t u -> joined_by u = joined_by t.
Proof. intros (_ & S & _). unfold joined_by. now rewrite S. Qed.

(* The other state takes its task's step, which ends where it is. *)
Lemma finish s2 j u r1 r2 : fault_free L s2 -> mode_of s2 = Running -> nth_error (tasks s2) j = Some u ->
  step_task L s2 j u = Some r2 -> alike L r1 r2 -> step_ends L r1 = r1 -> step_ends L r2 = r2 ->
  exists s2', runs L s2 s2' /\ alike L (step_ends L r1) s2'.
Proof.
  intros (F & Fn) M Hu S A E1 E2. exists r2. split; [|now rewrite E1].
  apply rt_step. unfold step, steps. rewrite F, Fn, M. rewrite <- E2. apply in_map, in_or_app; left.
  unfold propagation_steps. apply in_flat_map. exists (j, u). split; [exact (fixpoint.lemmas.Assembly.in_indexed _ j u Hu)|].
  cbn. rewrite S. now left.
Qed.

Lemma unfailed_step s i t r : step_task L s i t = Some r -> failed_at s (group_of t) = false.
Proof. unfold step_task. cbv zeta. destruct (waits_for_ever t); [intros E; discriminate E|]. destruct (ready_choice L t); [intros E; discriminate E|]. destruct (failed_at s (group_of t)); [intros E; discriminate E|reflexivity]. Qed.

Lemma group_found s t : wf L s -> In t (tasks s) -> find_group s (group_of t) <> None.
Proof.
  intros W Ht. pose proof (wf_tasks_in_groups L s W) as T. unfold tasks_in_groups in T. rewrite forallb_forall in T.
  destruct (proj1 (existsb_exists _ _) (T t Ht)) as (h & Hh & E). unfold find_group. intros N.
  pose proof (find_none _ _ N h Hh) as N'. cbn beta in N'. congruence.
Qed.

Ltac keeps := unfold made_in, posting, edit_group;
  first [reflexivity | match goal with |- context [find_group ?a ?b] => destruct (find_group a b) end; reflexivity].

Lemma plain_joined t : in_equation (stack t) = false -> joined_by t = None.
Proof. unfold joined_by, in_equation. destruct (equation_run (stack t)); [discriminate|reflexivity]. Qed.

Lemma plain_keeping st w : in_equation st = false -> keeping st w = None.
Proof. induction st as [|[] st IH]; intros J; try discriminate; try reflexivity; cbn in J |- *; now rewrite IH. Qed.

Lemma waits_plain t : in_equation (stack t) = false -> waits_for_ever t = false.
Proof. intros J. unfold waits_for_ever. now rewrite J. Qed.

(* Two tasks alike are alike ready to open a choice's trial: it reads the
   task's program, its frames and what it asked. *)
Lemma ready_alike t u : task_alike t u -> ready_choice L u = ready_choice L t.
Proof. intros (P & S & A & _). unfold ready_choice, is_choice_run. now rewrite P, S, A. Qed.

Lemma made_by_plain s i t x p : in_equation (stack t) = false -> made_by s i t x p = replace (made_in s (group_of t) x) i [goes_on t p].
Proof. intros J. unfold made_by. now rewrite plain_keeping. Qed.


(* ------------------------------------------------------------ the cases *)


(* A hole made: what each view made grows alike, by the chain, which two
   alike states share. *)
Lemma alike_made s1 s2 i j t u x p : wf L s1 -> wf L s2 -> alike L s1 s2 ->
  nth_error (tasks s1) i = Some t -> nth_error (tasks s2) j = Some u -> task_alike t u -> joined_by t = None ->
  failed_at s1 (group_of t) = false ->
  alike L (replace (made_in s1 (group_of t) x) i [goes_on t p]) (replace (made_in s2 (group_of u) x) j [goes_on u p]).
Proof.
  intros W1 W2 A Ht Hu Tu Jt Ft.
  assert (Gu : group_of u = group_of t) by exact (eq_sym (proj1 (proj2 (proj2 (proj2 Tu))))).  rewrite Gu.
  pose proof (wf_names_apart L s1 W1) as D1. pose proof (wf_names_apart L s2 W2) as D2.
  pose proof (group_found s1 t W1 (nth_error_In _ _ Ht)) as G1.
  pose proof (group_found s2 u W2 (nth_error_In _ _ Hu)) as G2. rewrite Gu in G2.
  apply (alike_after L s1 s2 (replace (made_in s1 (group_of t) x) i [goes_on t p]) (replace (made_in s2 (group_of t) x) j [goes_on u p])
           (fun _ => []) i j t u [goes_on t p] [goes_on u p] W1 W2 A
           (made_in_edits s1 _ x D1) (made_in_edits s2 _ x D2) Ht Hu Tu Jt).
  1, 2: unfold replace, made_in; cbn [tasks with_tasks]; now rewrite fixpoint.lemmas.Reads.tasks_edit_group.
  1: constructor; [now apply goes_on_alike|constructor].
  1: intros w [<-|[]]; exact Jt.
  1-12: keeps.
  - change (same_set (filter (fun e => negb (failed_at s1 (fst e))) (choices (made_in s1 (group_of t) x)))
                     (filter (fun e => negb (failed_at s2 (fst e))) (choices (made_in s2 (group_of t) x)))).
    replace (choices (made_in s1 (group_of t) x)) with (choices s1) by keeps.
    replace (choices (made_in s2 (group_of t) x)) with (choices s2) by keeps.
    exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 A)))))).

  - intros h Hh Fh y. unfold replace. rewrite !made_around_with_tasks.
    rewrite (made_around_made_in s1 _ x _ y D1 G1), (made_around_made_in s2 _ x _ y D2 G2).
    pose proof A as (_ & _ & _ & V & _). destruct (V h Hh Fh) as (_ & _ & _ & _ & M). rewrite M. f_equal. f_equal.
    unfold within. rewrite (chain_same L s1 s2 W1 W2 A (gid h)); [reflexivity| |exact Fh].
    rewrite (fixpoint.lemmas.Covering.find_group_named s1 h (wf_groups_apart L s1 W1) Hh). discriminate.
Qed.


Lemma alike_mode s1 s2 : alike L s1 s2 -> mode_of s1 = mode_of s2.
Proof. intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & M). exact M. Qed.

Lemma same_set_cons {A} (x : A) a b : same_set a b -> same_set (x :: a) (x :: b).
Proof. intros [I1 I2]. split; apply incl_cons; try (now left); apply incl_tl; assumption. Qed.

(* A step that edits no group but what it posts or makes leaves the views
   of the groups their holes made, by `alike`, where it makes none. *)
Lemma made_same s1 s2 r1 r2 : alike L s1 s2 -> (forall g y, made_around r1 g y = made_around s1 g y) ->
  (forall g y, made_around r2 g y = made_around s2 g y) ->
  forall h, In h (groups s1) -> failed_at s1 (gid h) = false -> forall y, made_around r1 (gid h) y = made_around r2 (gid h) y.
Proof.
  intros A M1 M2 h Hh Fh y. rewrite M1, M2. pose proof A as (_ & _ & _ & V & _). exact (proj2 (proj2 (proj2 (proj2 (V h Hh Fh)))) y).
Qed.

Ltac routine := first [ unfold replace, with_choices, posting; cbn [tasks with_tasks]; rewrite ?fixpoint.lemmas.Reads.tasks_edit_group; reflexivity
                      | keeps ].

(* The frame of a case: the task's partner in the other state, and that
   the other state is not failed where it steps. *)
Ltac frame Hs Ht A W1 W2 Jt :=
  let U := fresh "U" in let j := fresh "j" in let u := fresh "u" in let Hu := fresh "Hu" in let Tu := fresh "Tu" in
  pose proof (unfailed_step _ _ _ _ Hs) as U;
  pose proof (fixpoint.lemmas.Reads.step_not_ready L _ _ _ _ Hs) as Rt;
  destruct (partner_task _ _ _ _ A Ht U Jt) as (j & u & Hu & Tu).

Theorem alike_steps_alike_make_hole_given_holds : alike_steps_alike_by_given is_make_hole.
Proof.
  intros s1 s2 i t r _ _ M A F1 W1 W2 F2 Qt Ht (w & k & Hp) Hs. pose proof (plain_joined t Qt) as Jt. frame Hs Ht A W1 W2 Jt.
  pose proof Tu as (Pu & _ & _ & Gu & _ & Wu & _).
  assert (Ju : joined_by u = None) by (rewrite (joined_alike t u Tu); exact Jt).
  assert (Qu : in_equation (stack u) = false) by (rewrite <- (proj1 (proj2 Tu)); exact Qt).
  assert (U2 : failed_at s2 (group_of u) = false)
    by (rewrite <- Gu; exact (failed_same L s1 s2 W1 W2 A _ (group_found s1 t W1 (nth_error_In _ _ Ht)) U)).
  set (x := Described (works_for t) (Opened w)).
  assert (S1 : r = replace (made_in s1 (group_of t) x) i [goes_on t (k x)]).
  { unfold step_task in Hs. cbv zeta in Hs. rewrite (waits_plain t Qt), Rt, U, Hp in Hs. cbv beta iota zeta in Hs. rewrite made_by_plain in Hs by exact Qt. unfold x. congruence. }
  assert (S2 : step_task L s2 j u = Some (replace (made_in s2 (group_of u) x) j [goes_on u (k x)])).
  { unfold step_task. cbv zeta. rewrite (waits_plain u Qu), (eq_trans (ready_alike t u Tu) Rt), U2, <- Pu, Hp. cbv beta iota zeta. rewrite made_by_plain by exact Qu. unfold x. now rewrite Wu. }
  subst r. apply (finish s2 j u _ _ F2 (eq_trans (eq_sym (alike_mode s1 s2 A)) M) Hu S2).
  - exact (alike_made s1 s2 i j t u x (k x) W1 W2 A Ht Hu Tu Jt U).
  - apply (fun E => proj2 (step_ends_edit L (fun _ => []) s1 _ E (wf_refuted_failed L s1 W1))); exact (made_in_edits s1 _ x (wf_names_apart L s1 W1)).
  - apply (fun E => proj2 (step_ends_edit L (fun _ => []) s2 _ E (wf_refuted_failed L s2 W2))); exact (made_in_edits s2 _ x (wf_names_apart L s2 W2)).
Qed.

Theorem alike_steps_alike_make_decided_given_holds : alike_steps_alike_by_given is_make_decided.
Proof.
  intros s1 s2 i t r _ _ M A F1 W1 W2 F2 Qt Ht (w & k & Hp) Hs. pose proof (plain_joined t Qt) as Jt. frame Hs Ht A W1 W2 Jt.
  pose proof Tu as (Pu & _ & _ & Gu & _ & Wu & _).
  assert (Ju : joined_by u = None) by (rewrite (joined_alike t u Tu); exact Jt).
  assert (Qu : in_equation (stack u) = false) by (rewrite <- (proj1 (proj2 Tu)); exact Qt).
  assert (U2 : failed_at s2 (group_of u) = false)
    by (rewrite <- Gu; exact (failed_same L s1 s2 W1 W2 A _ (group_found s1 t W1 (nth_error_In _ _ Ht)) U)).
  set (d := DecidedHole (works_for t) w). set (x := decided_hole d).
  assert (S1 : r = replace (made_in s1 (group_of t) x) i [goes_on t (k d)]).
  { unfold step_task in Hs. cbv zeta in Hs. rewrite (waits_plain t Qt), Rt, U, Hp in Hs. cbv beta iota zeta in Hs. rewrite made_by_plain in Hs by exact Qt. unfold x, d. congruence. }
  assert (S2 : step_task L s2 j u = Some (replace (made_in s2 (group_of u) x) j [goes_on u (k d)])).
  { unfold step_task. cbv zeta. rewrite (waits_plain u Qu), (eq_trans (ready_alike t u Tu) Rt), U2, <- Pu, Hp. cbv beta iota zeta. rewrite made_by_plain by exact Qu. unfold x, d. now rewrite Wu. }
  subst r. apply (finish s2 j u _ _ F2 (eq_trans (eq_sym (alike_mode s1 s2 A)) M) Hu S2).
  - exact (alike_made s1 s2 i j t u x (k d) W1 W2 A Ht Hu Tu Jt U).
  - apply (fun E => proj2 (step_ends_edit L (fun _ => []) s1 _ E (wf_refuted_failed L s1 W1))); exact (made_in_edits s1 _ x (wf_names_apart L s1 W1)).
  - apply (fun E => proj2 (step_ends_edit L (fun _ => []) s2 _ E (wf_refuted_failed L s2 W2))); exact (made_in_edits s2 _ x (wf_names_apart L s2 W2)).
Qed.

Theorem alike_steps_alike_require_given_holds : alike_steps_alike_by_given is_require.
Proof.
  intros s1 s2 i t r _ _ M A F1 W1 W2 F2 Qt Ht (q & a & k & Hp) Hs. pose proof (plain_joined t Qt) as Jt. frame Hs Ht A W1 W2 Jt.
  pose proof Tu as (Pu & Su & Au & Gu & Nu & Wu & Ou & Du).
  assert (Ju : joined_by u = None) by (rewrite (joined_alike t u Tu); exact Jt).
  assert (Qu : in_equation (stack u) = false) by (rewrite <- (proj1 (proj2 Tu)); exact Qt).
  assert (U2 : failed_at s2 (group_of u) = false)
    by (rewrite <- Gu; exact (failed_same L s1 s2 W1 W2 A _ (group_found s1 t W1 (nth_error_In _ _ Ht)) U)).
  set (ask t := Task (Ask q (fun r => Ret r)) [RequireOf q a] (asked t) (group_of t) (0 :: name t) (works_for t) (origin_of t) (depends t)).
  assert (S1 : r = replace s1 i [goes_on t k; ask t]).
  { unfold step_task in Hs. cbv zeta in Hs. rewrite (waits_plain t Qt), Rt, U, Hp in Hs. cbv beta iota zeta in Hs. unfold ask. congruence. }
  assert (S2 : step_task L s2 j u = Some (replace s2 j [goes_on u k; ask u])).
  { unfold step_task. cbv zeta. rewrite (waits_plain u Qu), (eq_trans (ready_alike t u Tu) Rt), U2, <- Pu, Hp. reflexivity. }
  subst r. apply (finish s2 j u _ _ F2 (eq_trans (eq_sym (alike_mode s1 s2 A)) M) Hu S2).
  - apply (alike_after L s1 s2 (replace s1 i [goes_on t k; ask t]) (replace s2 j [goes_on u k; ask u])
             (fun _ => []) i j t u [goes_on t k; ask t] [goes_on u k; ask u] W1 W2 A (edits_same s1) (edits_same s2) Ht Hu Tu Jt);
      try routine.
    + constructor; [now apply goes_on_alike|]. constructor; [|constructor].
      unfold ask. repeat split; cbn; try congruence; apply Du.
    + intros w [<-|[<-|[]]]; [exact Jt|reflexivity].
    + exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 A)))))).
    + apply (made_same s1 s2); [exact A|intros; apply made_around_with_tasks..].
  - apply (fun E => proj2 (step_ends_edit L (fun _ => []) s1 _ E (wf_refuted_failed L s1 W1))); exact (edits_same s1).
  - apply (fun E => proj2 (step_ends_edit L (fun _ => []) s2 _ E (wf_refuted_failed L s2 W2))); exact (edits_same s2).
Qed.

Theorem alike_steps_alike_known_by_given_holds : alike_steps_alike_by_given is_known_by.
Proof.
  intros s1 s2 i t r _ _ M A F1 W1 W2 F2 Qt Ht (a & body & k & Hp) Hs. pose proof (plain_joined t Qt) as Jt. frame Hs Ht A W1 W2 Jt.
  pose proof Tu as (Pu & Su & Au & Gu & Nu & Wu & Ou & Du).
  assert (Ju : joined_by u = None) by (rewrite (joined_alike t u Tu); exact Jt).
  assert (Qu : in_equation (stack u) = false) by (rewrite <- (proj1 (proj2 Tu)); exact Qt).
  assert (U2 : failed_at s2 (group_of u) = false)
    by (rewrite <- Gu; exact (failed_same L s1 s2 W1 W2 A _ (group_found s1 t W1 (nth_error_In _ _ Ht)) U)).
  set (entered t := Task body (KnownByOf a k (asked t) :: stack t) (asked t) (group_of t) (advance (name t))
                         (works_for t) (origin_of t) (depends t)).
  assert (S1 : r = replace s1 i [entered t]).
  { unfold step_task in Hs. cbv zeta in Hs. rewrite (waits_plain t Qt), Rt, U, Hp in Hs. cbv beta iota zeta in Hs. unfold entered. congruence. }
  assert (S2 : step_task L s2 j u = Some (replace s2 j [entered u])).
  { unfold step_task. cbv zeta. rewrite (waits_plain u Qu), (eq_trans (ready_alike t u Tu) Rt), U2, <- Pu, Hp. reflexivity. }
  subst r. apply (finish s2 j u _ _ F2 (eq_trans (eq_sym (alike_mode s1 s2 A)) M) Hu S2).
  - apply (alike_after L s1 s2 (replace s1 i [entered t]) (replace s2 j [entered u])
             (fun _ => []) i j t u [entered t] [entered u] W1 W2 A (edits_same s1) (edits_same s2) Ht Hu Tu Jt);
      try routine.
    + constructor; [|constructor]. unfold entered. repeat split; cbn; try congruence; apply Du.
    + intros w [<-|[]]. unfold entered, joined_by. cbn. exact Jt.
    + exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 A)))))).
    + apply (made_same s1 s2); [exact A|intros; apply made_around_with_tasks..].
  - apply (fun E => proj2 (step_ends_edit L (fun _ => []) s1 _ E (wf_refuted_failed L s1 W1))); exact (edits_same s1).
  - apply (fun E => proj2 (step_ends_edit L (fun _ => []) s2 _ E (wf_refuted_failed L s2 W2))); exact (edits_same s2).
Qed.

(* Posting changes no view's holes made, whatever else the step does to
   the tasks and the choices. *)
Lemma made_around_post x c b h y : names_apart x ->
  (forall ts, made_around (with_tasks (posting x c b) ts) h y = made_around x h y) /\
  (forall cs, made_around (with_choices (posting x c b) cs) h y = made_around x h y).
Proof.
  intros D. split; intros; rewrite <- (made_around_posting x c b h y D); apply fixpoint.lemmas.Heads.made_around_groups; reflexivity.
Qed.

Theorem alike_steps_alike_post_given_holds : alike_steps_alike_by_given is_post.
Proof.
  intros s1 s2 i t r _ _ M A F1 W1 W2 F2 Qt Ht (a & k & Hp) Hs. pose proof (plain_joined t Qt) as Jt. frame Hs Ht A W1 W2 Jt.
  pose proof Tu as (Pu & Su & Au & Gu & Nu & Wu & Ou & Du).
  assert (Ju : joined_by u = None) by (rewrite (joined_alike t u Tu); exact Jt).
  assert (Qu : in_equation (stack u) = false) by (rewrite <- Su; exact Qt).
  set (g := group_of t). assert (Gt : group_of u = g) by (unfold g; congruence).
  pose proof (group_found s1 t W1 (nth_error_In _ _ Ht)) as G1. fold g in G1, U.
  assert (U2 : failed_at s2 g = false) by exact (failed_same L s1 s2 W1 W2 A _ G1 U).
  pose proof (wf_names_apart L s1 W1) as D1. pose proof (wf_names_apart L s2 W2) as D2.
  assert (Ps : posted_here s2 g (Performed a) = posted_here s1 g (Performed a))
    by exact (eq_sym (posted_here_same L s1 s2 g a W1 W2 A G1 U)).
  set (act w := Task (perform L a) [ActionOf a] [] g (0 :: word_of_action a :: 1 :: g) (works_for w) (Performing a) (depends w)).
  assert (Ta : task_alike (act t) (act u)) by (unfold act; repeat split; cbn; try congruence; apply Du).
  assert (Ch : same_set (filter (fun e => negb (failed_at s1 (fst e))) (choices s1)) (filter (fun e => negb (failed_at s2 (fst e))) (choices s2)))
    by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 A)))))).
  set (x1 := replace s1 i [goes_on t k]). set (x2 := replace s2 j [goes_on u k]).
  assert (Mx : forall x s h y, x = replace s i [goes_on t k] \/ x = replace s j [goes_on u k] -> made_around x h y = made_around s h y)
    by (intros x s h y [->| ->]; apply made_around_with_tasks).
  unfold step_task in Hs. cbv zeta in Hs. fold g in Hs. rewrite (waits_plain t Qt), Rt, U, Hp in Hs. cbv beta iota zeta in Hs.
  rewrite plain_keeping in Hs by exact Qt. fold g in Hs.
  assert (Step2 : step_task L s2 j u = Some (post_in L x2 g a (works_for u) (depends u))).
  { unfold step_task. cbv zeta. rewrite (waits_plain u Qu), (eq_trans (ready_alike t u Tu) Rt), Gt, U2, <- Pu, Hp. cbv beta iota zeta.
    rewrite plain_keeping by exact Qu. reflexivity. }
  unfold post_in in Hs, Step2.
  replace (posted_here x2 g (Performed a)) with (posted_here s1 g (Performed a)) in Step2 by (symmetry; exact Ps).
  change (posted_here (replace s1 i [goes_on t k]) g (Performed a)) with (posted_here s1 g (Performed a)) in Hs. fold x1 in Hs. cbv zeta in Hs, Step2.
  set (add := fun g' => if same_path g' g then [Performed a] else []).
  assert (E1 : edits add s1 (posting x1 g (Performed a))) by exact (posting_edits x1 g (Performed a) D1).
  assert (E2 : edits add s2 (posting x2 g (Performed a))) by exact (posting_edits x2 g (Performed a) D2).
  destruct (posted_here s1 g (Performed a)) eqn:P1; cbv beta iota in Hs, Step2.
  - assert (E : r = x1) by congruence. subst r.
    apply (finish s2 j u _ _ F2 (eq_trans (eq_sym (alike_mode s1 s2 A)) M) Hu Step2).
    + apply (alike_after L s1 s2 x1 x2 (fun _ => []) i j t u [goes_on t k] [goes_on u k] W1 W2 A (edits_same s1) (edits_same s2)
               Ht Hu Tu Jt); try routine.
      * constructor; [now apply goes_on_alike|constructor].
      * intros w [<-|[]]; exact Jt.
      * exact Ch.
      * apply (made_same s1 s2); [exact A|intros; apply made_around_with_tasks..].
    + apply (fun E => proj2 (step_ends_edit L (fun _ => []) s1 _ E (wf_refuted_failed L s1 W1))); exact (edits_same s1).
    + apply (fun E => proj2 (step_ends_edit L (fun _ => []) s2 _ E (wf_refuted_failed L s2 W2))); exact (edits_same s2).
  - destruct (Nat.eqb (stage L a) 0); cbv beta iota in Hs, Step2.
    + assert (E : r = with_tasks (posting x1 g (Performed a)) (act t :: tasks (posting x1 g (Performed a)))) by (unfold act; congruence).
      subst r.
      apply (finish s2 j u _ _ F2 (eq_trans (eq_sym (alike_mode s1 s2 A)) M) Hu Step2).
      * apply (alike_after L s1 s2 (with_tasks (posting x1 g (Performed a)) (act t :: tasks (posting x1 g (Performed a))))
                 (with_tasks (posting x2 g (Performed a)) (act u :: tasks (posting x2 g (Performed a))))
                 add i j t u [act t; goes_on t k] [act u; goes_on u k] W1 W2 A E1 E2 Ht Hu Tu Jt); try routine.
        -- constructor; [exact Ta|constructor; [now apply goes_on_alike|constructor]].
        -- intros w [<-|[<-|[]]]; [reflexivity|exact Jt].
        -- cbn [choices with_tasks]. replace (choices (posting x1 g (Performed a))) with (choices s1) by keeps.
           replace (choices (posting x2 g (Performed a))) with (choices s2) by keeps. exact Ch.
        -- apply (made_same s1 s2); [exact A| |]; intros h y;
             [rewrite (proj1 (made_around_post x1 g (Performed a) h y D1))|rewrite (proj1 (made_around_post x2 g (Performed a) h y D2))];
             apply made_around_with_tasks.
      * apply (fun E => proj2 (step_ends_edit L add s1 _ E (wf_refuted_failed L s1 W1))); exact E1.
      * apply (fun E => proj2 (step_ends_edit L add s2 _ E (wf_refuted_failed L s2 W2))); exact E2.
    + assert (E : r = with_choices (posting x1 g (Performed a)) ((g, a) :: choices (posting x1 g (Performed a)))) by congruence.
      subst r. apply (finish s2 j u _ _ F2 (eq_trans (eq_sym (alike_mode s1 s2 A)) M) Hu Step2).
      * apply (alike_after L s1 s2 (with_choices (posting x1 g (Performed a)) ((g, a) :: choices (posting x1 g (Performed a))))
                 (with_choices (posting x2 g (Performed a)) ((g, a) :: choices (posting x2 g (Performed a))))
                 add i j t u [goes_on t k] [goes_on u k] W1 W2 A E1 E2 Ht Hu Tu Jt); try routine.
        -- constructor; [now apply goes_on_alike|constructor].
        -- intros w [<-|[]]; exact Jt.
        -- cbn [choices with_choices]. replace (choices (posting x1 g (Performed a))) with (choices s1) by keeps.
           replace (choices (posting x2 g (Performed a))) with (choices s2) by keeps.
           cbn. rewrite U, U2. cbn. apply same_set_cons, Ch.
        -- apply (made_same s1 s2); [exact A| |]; intros h y;
             [rewrite (proj2 (made_around_post x1 g (Performed a) h y D1))|rewrite (proj2 (made_around_post x2 g (Performed a) h y D2))];
             apply made_around_with_tasks.
      * apply (fun E => proj2 (step_ends_edit L add s1 _ E (wf_refuted_failed L s1 W1))); exact E1.
      * apply (fun E => proj2 (step_ends_edit L add s2 _ E (wf_refuted_failed L s2 W2))); exact E2.
Qed.
End AlikeSteps.

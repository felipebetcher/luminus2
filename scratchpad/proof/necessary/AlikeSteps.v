(* `alike_steps_alike` (EngineStatements.v), split by verb: its case of
   a step of a task whose program [P] admits, before the step's end. The
   statement is assembled from the cases of every verb and of a group's
   own steps.

   - `alike_steps_alike_tell` rests on the search's check of pairs of
     reached states (`PAIRS=1 sh search/holes.sh`, the tally
     `alike_steps_alike (pairs of states reached) Tell`). A proof needs
     the tell's meeting to read the views alone, of states whose layers
     differ: its classes, canonical members, the equations posted around,
     and the refutation at the end of the step.
   - `alike_steps_alike_ret` is false: an equation task held by its
     classes alone accepts where the other state has no task
     (fixpoint/findings/alike_steps_alike_ret-tell.md).
   - `MakeHole`, `MakeDecided`, `Post` and `Require` are proved, of a task
     that is not an equation's run, where both states are well formed and
     the second faults no more than the first
     (`alike_steps_alike_by_given`): the other state's task alike takes
     the same step, and two alike states edited alike stay alike
     (`alike_after`, fixpoint/lemmas/AlikeEdits.v). A task of an
     equation's run that posts or requires writes before the equation
     accepts, and a state that holds the equation by its classes alone
     has no task to match it, the cause of the finding above; that case
     rests on the search's pair check. Neither premise is read by a step:
     every reached state is well formed (`wf_reached`), and two alike
     states fault alike, which the order track's assembly needs of every
     case. *)
From Stdlib Require Import List Relations.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.Tell fixpoint.Ret fixpoint.MakeHole
  fixpoint.MakeDecided fixpoint.Post fixpoint.Require fixpoint.lemmas.Foundations fixpoint.lemmas.AlikeEdits.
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
    wf L s1 -> wf L s2 -> fault_free L s2 -> joined_by t = None ->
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
Proof. unfold step_task. cbv zeta. destruct (waits_for_ever t); [intros E; discriminate E|]. destruct (failed_at s (group_of t)); [intros E; discriminate E|reflexivity]. Qed.

Lemma group_found s t : wf L s -> In t (tasks s) -> find_group s (group_of t) <> None.
Proof.
  intros W Ht. pose proof (wf_tasks_in_groups L s W) as T. unfold tasks_in_groups in T. rewrite forallb_forall in T.
  destruct (proj1 (existsb_exists _ _) (T t Ht)) as (h & Hh & E). unfold find_group. intros N.
  pose proof (find_none _ _ N h Hh) as N'. cbn beta in N'. congruence.
Qed.

Ltac keeps := unfold made_in, posting, edit_group;
  first [reflexivity | match goal with |- context [find_group ?a ?b] => destruct (find_group a b) end; reflexivity].

(* ------------------------------------------------------------ the cases *)

Lemma made_by_plain s i t x p : joined_by t = None -> made_by s i t x p = replace (made_in s (group_of t) x) i [goes_on t p].
Proof. unfold made_by, joined_by. destruct (stack t) as [|[] ?]; intros J; try discriminate; reflexivity. Qed.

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
Lemma waits_plain t : joined_by t = None -> waits_for_ever t = false.
Proof. unfold waits_for_ever, joined_by. destruct (stack t) as [|[] ?]; intros J; try discriminate; reflexivity. Qed.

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
  destruct (partner_task _ _ _ _ A Ht U Jt) as (j & u & Hu & Tu).

Theorem alike_steps_alike_make_hole_given_holds : alike_steps_alike_by_given is_make_hole.
Proof.
  intros s1 s2 i t r _ _ M A F1 W1 W2 F2 Jt Ht (w & k & Hp) Hs. frame Hs Ht A W1 W2 Jt.
  pose proof Tu as (Pu & _ & _ & Gu & _ & Wu & _).
  assert (Ju : joined_by u = None) by (rewrite (joined_alike t u Tu); exact Jt).
  assert (U2 : failed_at s2 (group_of u) = false)
    by (rewrite <- Gu; exact (failed_same L s1 s2 W1 W2 A _ (group_found s1 t W1 (nth_error_In _ _ Ht)) U)).
  set (x := Described (works_for t) (Opened w)).
  assert (S1 : r = replace (made_in s1 (group_of t) x) i [goes_on t (k x)]).
  { unfold step_task in Hs. cbv zeta in Hs. rewrite (waits_plain t Jt), U, Hp in Hs. cbv beta iota zeta in Hs. rewrite made_by_plain in Hs by exact Jt. unfold x. congruence. }
  assert (S2 : step_task L s2 j u = Some (replace (made_in s2 (group_of u) x) j [goes_on u (k x)])).
  { unfold step_task. cbv zeta. rewrite (waits_plain u Ju), U2, <- Pu, Hp. cbv beta iota zeta. rewrite made_by_plain by exact Ju. unfold x. now rewrite Wu. }
  subst r. apply (finish s2 j u _ _ F2 (eq_trans (eq_sym (alike_mode s1 s2 A)) M) Hu S2).
  - exact (alike_made s1 s2 i j t u x (k x) W1 W2 A Ht Hu Tu Jt U).
  - apply (fun E => proj2 (step_ends_edit L (fun _ => []) s1 _ E (wf_refuted_failed L s1 W1))); exact (made_in_edits s1 _ x (wf_names_apart L s1 W1)).
  - apply (fun E => proj2 (step_ends_edit L (fun _ => []) s2 _ E (wf_refuted_failed L s2 W2))); exact (made_in_edits s2 _ x (wf_names_apart L s2 W2)).
Qed.

Theorem alike_steps_alike_make_decided_given_holds : alike_steps_alike_by_given is_make_decided.
Proof.
  intros s1 s2 i t r _ _ M A F1 W1 W2 F2 Jt Ht (w & k & Hp) Hs. frame Hs Ht A W1 W2 Jt.
  pose proof Tu as (Pu & _ & _ & Gu & _ & Wu & _).
  assert (Ju : joined_by u = None) by (rewrite (joined_alike t u Tu); exact Jt).
  assert (U2 : failed_at s2 (group_of u) = false)
    by (rewrite <- Gu; exact (failed_same L s1 s2 W1 W2 A _ (group_found s1 t W1 (nth_error_In _ _ Ht)) U)).
  set (d := DecidedHole (works_for t) w). set (x := decided_hole d).
  assert (S1 : r = replace (made_in s1 (group_of t) x) i [goes_on t (k d)]).
  { unfold step_task in Hs. cbv zeta in Hs. rewrite (waits_plain t Jt), U, Hp in Hs. cbv beta iota zeta in Hs. rewrite made_by_plain in Hs by exact Jt. unfold x, d. congruence. }
  assert (S2 : step_task L s2 j u = Some (replace (made_in s2 (group_of u) x) j [goes_on u (k d)])).
  { unfold step_task. cbv zeta. rewrite (waits_plain u Ju), U2, <- Pu, Hp. cbv beta iota zeta. rewrite made_by_plain by exact Ju. unfold x, d. now rewrite Wu. }
  subst r. apply (finish s2 j u _ _ F2 (eq_trans (eq_sym (alike_mode s1 s2 A)) M) Hu S2).
  - exact (alike_made s1 s2 i j t u x (k d) W1 W2 A Ht Hu Tu Jt U).
  - apply (fun E => proj2 (step_ends_edit L (fun _ => []) s1 _ E (wf_refuted_failed L s1 W1))); exact (made_in_edits s1 _ x (wf_names_apart L s1 W1)).
  - apply (fun E => proj2 (step_ends_edit L (fun _ => []) s2 _ E (wf_refuted_failed L s2 W2))); exact (made_in_edits s2 _ x (wf_names_apart L s2 W2)).
Qed.

Theorem alike_steps_alike_require_given_holds : alike_steps_alike_by_given is_require.
Proof.
  intros s1 s2 i t r _ _ M A F1 W1 W2 F2 Jt Ht (q & a & k & Hp) Hs. frame Hs Ht A W1 W2 Jt.
  pose proof Tu as (Pu & Su & Au & Gu & Nu & Wu & Ou & Du).
  assert (Ju : joined_by u = None) by (rewrite (joined_alike t u Tu); exact Jt).
  assert (U2 : failed_at s2 (group_of u) = false)
    by (rewrite <- Gu; exact (failed_same L s1 s2 W1 W2 A _ (group_found s1 t W1 (nth_error_In _ _ Ht)) U)).
  set (ask t := Task (Ask q (fun r => Ret r)) [RequireOf q a] (asked t) (group_of t) (0 :: name t) (works_for t) (origin_of t) (depends t)).
  assert (S1 : r = replace s1 i [goes_on t k; ask t]).
  { unfold step_task in Hs. cbv zeta in Hs. rewrite (waits_plain t Jt), U, Hp in Hs. cbv beta iota zeta in Hs. unfold ask. congruence. }
  assert (S2 : step_task L s2 j u = Some (replace s2 j [goes_on u k; ask u])).
  { unfold step_task. cbv zeta. rewrite (waits_plain u Ju), U2, <- Pu, Hp. reflexivity. }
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

Lemma made_around_choice x c b n ts cs h y : names_apart x ->
  made_around (with_choices (replace (posting x c b) n ts) cs) h y = made_around x h y.
Proof.
  intros D. rewrite <- (made_around_posting x c b h y D). apply fixpoint.lemmas.Heads.made_around_groups. reflexivity.
Qed.

Theorem alike_steps_alike_post_given_holds : alike_steps_alike_by_given is_post.
Proof.
  intros s1 s2 i t r _ _ M A F1 W1 W2 F2 Jt Ht (a & k & Hp) Hs. frame Hs Ht A W1 W2 Jt.
  pose proof Tu as (Pu & Su & Au & Gu & Nu & Wu & Ou & Du).
  assert (Ju : joined_by u = None) by (rewrite (joined_alike t u Tu); exact Jt).
  set (g := group_of t). assert (Gt : group_of u = g) by (unfold g; congruence).
  pose proof (group_found s1 t W1 (nth_error_In _ _ Ht)) as G1. fold g in G1, U.
  assert (U2 : failed_at s2 g = false) by exact (failed_same L s1 s2 W1 W2 A _ G1 U).
  pose proof (wf_names_apart L s1 W1) as D1. pose proof (wf_names_apart L s2 W2) as D2.
  assert (Ps : posted_here s2 g (Performed a) = posted_here s1 g (Performed a))
    by exact (eq_sym (posted_here_same L s1 s2 g a W1 W2 A G1 U)).
  set (act t := Task (perform L a) [ActionOf a] [] (group_of t) (0 :: word_of_action a :: 1 :: group_of t) (works_for t)
                     (Performing a) (depends t)).
  assert (Ta : task_alike (act t) (act u)) by (unfold act; repeat split; cbn; try congruence; apply Du).
  assert (Ch : same_set (filter (fun e => negb (failed_at s1 (fst e))) (choices s1)) (filter (fun e => negb (failed_at s2 (fst e))) (choices s2)))
    by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 A)))))).
  unfold step_task in Hs. cbv zeta in Hs. fold g in Hs. rewrite (waits_plain t Jt), U, Hp in Hs. cbv beta iota zeta in Hs. fold g in Hs.
  assert (Step2 : step_task L s2 j u =
    Some (if posted_here s2 g (Performed a) then replace s2 j [goes_on u k]
          else if Nat.eqb (stage L a) 0
               then replace (posting s2 g (Performed a)) j [goes_on u k; act u]
               else with_choices (replace (posting s2 g (Performed a)) j [goes_on u k]) ((g, a) :: choices (posting s2 g (Performed a))))).
  { unfold step_task. cbv zeta. rewrite (waits_plain u Ju), Gt, U2, <- Pu, Hp. cbv beta iota zeta.
    destruct (posted_here s2 g (Performed a)); [reflexivity|]. destruct (Nat.eqb _ _); unfold act; rewrite ?Gt; reflexivity. }
  rewrite Ps in Step2. destruct (posted_here s1 g (Performed a)) eqn:P1.
  - assert (E : r = replace s1 i [goes_on t k]) by congruence. subst r.
    apply (finish s2 j u _ _ F2 (eq_trans (eq_sym (alike_mode s1 s2 A)) M) Hu Step2).
    + apply (alike_after L s1 s2 (replace s1 i [goes_on t k]) (replace s2 j [goes_on u k])
               (fun _ => []) i j t u [goes_on t k] [goes_on u k] W1 W2 A (edits_same s1) (edits_same s2) Ht Hu Tu Jt);
        try routine.
      * constructor; [now apply goes_on_alike|constructor].
      * intros w [<-|[]]; exact Jt.
      * exact Ch.
      * apply (made_same s1 s2); [exact A|intros; apply made_around_with_tasks..].
    + apply (fun E => proj2 (step_ends_edit L (fun _ => []) s1 _ E (wf_refuted_failed L s1 W1))); exact (edits_same s1).
    + apply (fun E => proj2 (step_ends_edit L (fun _ => []) s2 _ E (wf_refuted_failed L s2 W2))); exact (edits_same s2).
  - set (add := fun g' => if same_path g' g then [Performed a] else []).
    assert (E1 := posting_edits s1 g (Performed a) D1). assert (E2 := posting_edits s2 g (Performed a) D2).
    destruct (Nat.eqb (stage L a) 0).
    + assert (E : r = replace (posting s1 g (Performed a)) i [goes_on t k; act t]) by (unfold act; congruence). subst r.
      apply (finish s2 j u _ _ F2 (eq_trans (eq_sym (alike_mode s1 s2 A)) M) Hu Step2).
      * apply (alike_after L s1 s2 (replace (posting s1 g (Performed a)) i [goes_on t k; act t])
                 (replace (posting s2 g (Performed a)) j [goes_on u k; act u]) add i j t u [goes_on t k; act t] [goes_on u k; act u]
                 W1 W2 A E1 E2 Ht Hu Tu Jt);
          try routine.
        -- constructor; [now apply goes_on_alike|constructor; [exact Ta|constructor]].
        -- intros w [<-|[<-|[]]]; [exact Jt|reflexivity].
        -- unfold replace; cbn [choices with_tasks].
           replace (choices (posting s1 g (Performed a))) with (choices s1) by keeps.
           replace (choices (posting s2 g (Performed a))) with (choices s2) by keeps. exact Ch.
        -- apply (made_same s1 s2); [exact A| |]; intros h y; unfold replace; rewrite made_around_with_tasks;
             apply made_around_posting; assumption.
      * apply (fun E => proj2 (step_ends_edit L add s1 _ E (wf_refuted_failed L s1 W1))); exact E1.
      * apply (fun E => proj2 (step_ends_edit L add s2 _ E (wf_refuted_failed L s2 W2))); exact E2.
    + assert (E : r = with_choices (replace (posting s1 g (Performed a)) i [goes_on t k]) ((g, a) :: choices (posting s1 g (Performed a))))
        by congruence. subst r.
      apply (finish s2 j u _ _ F2 (eq_trans (eq_sym (alike_mode s1 s2 A)) M) Hu Step2).
      * apply (alike_after L s1 s2 (with_choices (replace (posting s1 g (Performed a)) i [goes_on t k]) ((g, a) :: choices (posting s1 g (Performed a))))
                 (with_choices (replace (posting s2 g (Performed a)) j [goes_on u k]) ((g, a) :: choices (posting s2 g (Performed a))))
                 add i j t u [goes_on t k] [goes_on u k] W1 W2 A E1 E2 Ht Hu Tu Jt); try routine.
        -- constructor; [now apply goes_on_alike|constructor].
        -- intros w [<-|[]]; exact Jt.
        -- cbn [choices with_choices]. replace (choices (posting s1 g (Performed a))) with (choices s1) by keeps.
           replace (choices (posting s2 g (Performed a))) with (choices s2) by keeps.
           cbn. rewrite U, U2. cbn. apply same_set_cons, Ch.
        -- apply (made_same s1 s2); [exact A| |]; intros h y; apply made_around_choice; assumption.
      * apply (fun E => proj2 (step_ends_edit L add s1 _ E (wf_refuted_failed L s1 W1))); exact E1.
      * apply (fun E => proj2 (step_ends_edit L add s2 _ E (wf_refuted_failed L s2 W2))); exact E2.
Qed.

End AlikeSteps.

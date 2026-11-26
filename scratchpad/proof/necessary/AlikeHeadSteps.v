(* `alike_steps_alike` (EngineStatements.v): the cases of `HeadOf`,
   `Decide`, `TellFact` and `Attempt`, by `alike_steps_alike_by`
   (AlikeSteps.v).

   - `Attempt` is proved, in the form `alike_steps_alike_by_given` of
     AlikeSteps.v, given that a running run keeps no sources in its
     tasks (`running_sources_none`), which the search checks on every
     running state it reaches. An attempt never steps in an equation's
     run (`waits_for_ever`), so the form leaves nothing out there. The
     task's partner in the other state is the same task: `task_alike`
     reads sources as a set, and the waiter the attempt leaves holds the
     task whole, which `alike` compares whole. Both states take the task
     away alike (`alike_after`, fixpoint/lemmas/AlikeEdits.v), then open
     the same fresh group, body and waiter (`alike_opened`): the new
     group's view is its parent's with an empty layer, every other view
     is as it was, and the end of the step finds no cycle to refute
     (`step_ends_o`).
   - `HeadOf`, `Decide` and `TellFact` rest on the search's check of
     pairs of reached states (`PAIRS=1 sh search/holes.sh`, the tallies
     `alike_steps_alike (pairs of states reached) HeadOf`, `Decide` and
     `TellFact`; `facts/tell_beside_attempt_in_either_order` reaches a
     tell of a fact from two alike states).
     A read by head that finds no imitation in its class, and a
     decision, tell through the meeting (`equated`), which must read the
     views alone: the missing lemma, which `Tell`'s case lacks too. A
     decision that meets another, and a fact told whose view then
     clashes, fail a group in both states; a fact told joins into its
     group's layer. What is missing there is that alike states stay
     alike where the same group fails in both, and where the same value
     is told of a fact into alike layers. A read by head also adds to
     its layer's heads read, which `alike_after`'s edits keep as they
     were. *)
From Stdlib Require Import List Bool PeanoNat Permutation Relations.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.lemmas.Foundations fixpoint.lemmas.General
  fixpoint.lemmas.AlikeEdits necessary.AlikeSteps fixpoint.HeadOf fixpoint.Decide fixpoint.TellFact fixpoint.Attempt.
From Proof Require fixpoint.lemmas.Chains fixpoint.lemmas.Reads fixpoint.lemmas.Covering necessary.AlikeAssembly.
From Proof Require Import fixpoint.lemmas.Asides.
Import ListNotations.

Section HeadSteps.
Variable L : language.

Definition alike_steps_alike_head_of : Prop := alike_steps_alike_by L is_head_of.
Definition alike_steps_alike_decide : Prop := alike_steps_alike_by L is_decide.
Definition alike_steps_alike_tell_fact : Prop := alike_steps_alike_by L is_tell_fact.
Definition alike_steps_alike_attempt : Prop := alike_steps_alike_by L is_attempt.
End HeadSteps.

(* ------------------------------------------------------------ a group opened *)

(* [x] with a group opened in front, a task and a waiter. *)
Definition opened (x : state) (T : task) (G : group) (Wt : waiter) : state :=
  State (T :: tasks x) (G :: groups x) (Wt :: awaiting x) (choices x) (aside x) (verdicts x) (conflicts x) (faulted x) (mode_of x).

Lemma flat_map_ext_in' {A B} (f g : A -> list B) l : (forall x, In x l -> f x = g x) -> flat_map f l = flat_map g l.
Proof. induction l as [|a l IH]; intros H; cbn; [reflexivity|]. rewrite H by now left. now rewrite IH by (intros; apply H; now right). Qed.

Lemma find_ext_in {A} (f g : A -> bool) l : (forall x, In x l -> f x = g x) -> find f l = find g l.
Proof. induction l as [|a l IH]; intros H; cbn; [reflexivity|]. rewrite H by now left. destruct (g a); [reflexivity|]. apply IH. intros; apply H; now right. Qed.

(* A cycle is read off a view's store and the store's values alone. *)
Lemma grown_store L n s1 s2 g1 g2 seen : store_at s1 g1 = store_at s2 g2 -> grown L n s1 g1 seen = grown L n s2 g2 seen.
Proof.
  intros E. revert seen; induction n as [|n IH]; intros seen; [reflexivity|]. cbn [grown].
  unfold class_of. rewrite E. destruct (filter _ _); [reflexivity|]. apply IH.
Qed.

Lemma cycle_in_store L s1 s2 g1 g2 : store_at s1 g1 = store_at s2 g2 -> store_values s1 = store_values s2 ->
  cycle_in L s1 g1 = cycle_in L s2 g2.
Proof.
  intros E V. unfold cycle_in, reached_from, universe. rewrite E, V.
  rewrite (filter_ext' _ (fun v => let cl := class_of s2 g2 v in
                                existsb (fun u => match shape_of L u with IsHole _ => true | _ => false end) cl &&
                                match shape_of L v with
                                | HeadOver _ ps => existsb (fun u => existsb (value_eqb u) cl)
                                                     (grown L (S (length (flat_map (subterms L) (ps ++ store_values s2)))) s2 g2 ps)
                                | _ => false end)).
  - destruct (least_by _ _); [|reflexivity]. unfold class_of at 1. rewrite E. reflexivity.
  - intros v. cbv zeta. unfold class_of at 1 2. rewrite E. fold (class_of s2 g2 v). destruct (shape_of L v); try reflexivity.
    now rewrite (grown_store L _ s1 s2 g1 g2 _ E).
Qed.

Section Opened.
Variable L : language.
Variables (s x : state) (T : task) (Wt : waiter) (n g : list nat) (k : kind) (p : option place).
Let G := Group n g k p [] [] [] [] None [] [] [] [] [] None.
Let o := opened x T G Wt.
Hypotheses (Ws : wf L s) (Gx : groups x = groups s).
Hypothesis Fresh : ~ In n (map gid (groups s)).
Hypothesis Up : In g (map gid (groups s)).
Hypothesis Ug : failed_at s g = false.

Lemma ng : n <> g. Proof. intros ->. exact (Fresh Up). Qed.

Lemma find_o y : find_group o y = if same_path n y then Some G else find_group x y.
Proof. reflexivity. Qed.

Lemma not_n y : In y (map gid (groups s)) -> same_path n y = false.
Proof. intros H. destruct (same_path n y) eqn:E; [|reflexivity]. apply same_path_eq in E. subst. contradiction. Qed.

Lemma chain_x y : chain x y = chain s y.
Proof. apply chain_groups, Gx. Qed.

(* A name on a chain of [s] is its start or a group. *)
Lemma on_chain y z : In z (chain s y) -> z = y \/ In z (map gid (groups s)).
Proof. intros H. exact (fixpoint.lemmas.Reads.climb_in L s _ y z Ws H). Qed.

Lemma up_o y : same_path n y = false -> up_of o y = up_of x y.
Proof. intros E. unfold up_of. rewrite find_o, E. reflexivity. Qed.

Lemma up_x z : up_of x z = up_of s z.
Proof. unfold up_of, find_group. now rewrite Gx. Qed.

Lemma chain_o y : y <> n -> chain o y = chain x y.
Proof.
  intros Ny. unfold chain. rewrite (climb_groups _ x s y Gx), Gx.
  apply fixpoint.lemmas.Reads.climb_agree.
  - intros z Hz. fold (chain s y) in Hz. rewrite up_o, up_x; [reflexivity|].
    destruct (on_chain y z Hz) as [E|H]; [subst z|exact (not_n z H)].
    destruct (same_path n y) eqn:E; [apply same_path_eq in E; congruence|reflexivity].
  - exact (fixpoint.lemmas.Chains.chain_stops L s y Ws (fixpoint.lemmas.Reads.wf_rooted L s Ws)).
  - cbn [groups o opened length]. rewrite Gx. constructor. constructor.
Qed.

Lemma find_x y : find_group x y = find_group s y.
Proof. unfold find_group. now rewrite Gx. Qed.

Lemma rooted_s : fixpoint.lemmas.Chains.rooted s.
Proof. exact (fixpoint.lemmas.Reads.wf_rooted L s Ws). Qed.

Lemma n_none : find_group s n = None.
Proof.
  destruct (find_group s n) as [h|] eqn:F; [|reflexivity]. exfalso. apply Fresh.
  destruct (find_group_some s n h F) as [Hh <-]. now apply in_map.
Qed.

Lemma n_root : n <> [].
Proof. intros E. destruct rooted_s as (r & Fr & _). pose proof n_none as N. rewrite E in N. rewrite N in Fr. discriminate. Qed.

Lemma root_unfailed : failed_at s [] = false.
Proof.
  destruct (failed_at s []) eqn:E; [|reflexivity].
  rewrite (fixpoint.lemmas.Chains.failed_below L s g [] Ws rooted_s (fixpoint.lemmas.Chains.root_in_chain L s g Ws rooted_s) E) in Ug.
  discriminate.
Qed.

Lemma chain_fresh : chain s n = [n; []].
Proof.
  unfold chain. destruct rooted_s as (r & Fr & Ur). pose proof (find_group_some s [] r Fr) as [Hr _].
  destruct (length (groups s)) as [|m] eqn:N; [destruct (groups s); [contradiction|discriminate]|].
  rewrite fixpoint.lemmas.Chains.climb_step. unfold fixpoint.lemmas.Chains.stops, up_of. rewrite n_none.
  destruct (same_path [] n) eqn:E; [apply same_path_eq in E; exfalso; exact (n_root (eq_sym E))|].
  f_equal. apply fixpoint.lemmas.Chains.climb_root. exact rooted_s.
Qed.

Lemma ne_n y : y <> n -> same_path n y = false.
Proof. intros N. destruct (same_path n y) eqn:E; [apply same_path_eq in E; congruence|reflexivity]. Qed.

(* On the chain of a name but [n], no name is [n]. *)
Lemma chain_not_n y z : y <> n -> In z (chain x y) -> z <> n.
Proof.
  intros N H E. rewrite E in H. rewrite chain_x in H. destruct (on_chain y n H) as [E'|E']; [congruence|exact (Fresh E')].
Qed.

Lemma chain_on : chain o n = n :: chain x g.
Proof.
  unfold chain at 1. cbn [groups o opened length]. rewrite fixpoint.lemmas.Chains.climb_step.
  unfold fixpoint.lemmas.Chains.stops. unfold up_of at 1 2. rewrite find_o, same_path_refl. cbn [up G].
  destruct (same_path g n) eqn:Eg; [apply same_path_eq in Eg; exfalso; exact (ng (eq_sym Eg))|]. f_equal. unfold chain.
  symmetry. apply climb_same. intros z Hz. fold (chain x g) in Hz. symmetry. apply up_o.
  apply ne_n. exact (chain_not_n g z (fun E => ng (eq_sym E)) Hz).
Qed.

Lemma failed_o y : failed_at o y = failed_at x y.
Proof.
  destruct (list_eq_dec Nat.eq_dec y n) as [Ey|N]; [rewrite Ey|].
  - unfold failed_at. rewrite chain_on. cbn [existsb]. rewrite find_o, same_path_refl. cbn [is_failed G main orb].
    replace (existsb _ (chain x g)) with (failed_at x g).
    + rewrite (failed_at_of_groups x s g Gx), Ug. rewrite chain_x, chain_fresh. cbn. rewrite find_x, n_none.
      pose proof root_unfailed as R. unfold failed_at, chain in R. rewrite (fixpoint.lemmas.Chains.climb_root s _ rooted_s) in R. cbn in R.
      rewrite orb_false_r in R. rewrite find_x, R. reflexivity.
    + unfold failed_at. apply fixpoint.lemmas.Reads.existsb_ext_in. intros z Hz.
      rewrite find_o, (ne_n z (chain_not_n g z (fun E => ng (eq_sym E)) Hz)). reflexivity.
  - unfold failed_at. rewrite (chain_o y N). apply fixpoint.lemmas.Reads.existsb_ext_in. intros z Hz.
    rewrite find_o, (ne_n z (chain_not_n y z N Hz)). reflexivity.
Qed.

Lemma up_on : up_of o n = g.
Proof. unfold up_of. rewrite find_o, same_path_refl. reflexivity. Qed.

Lemma failed_x y : failed_at x y = failed_at s y.
Proof. apply failed_at_of_groups, Gx. Qed.

Lemma failed_above_o y : failed_above o y = failed_above x y.
Proof.
  destruct (list_eq_dec Nat.eq_dec y n) as [Ey|N]; [rewrite Ey|].
  - unfold failed_above. rewrite up_on, failed_o, failed_x, Ug, andb_false_r.
    unfold up_of. rewrite find_x, n_none. rewrite failed_x, root_unfailed, andb_false_r. reflexivity.
  - unfold failed_above. rewrite (up_o y (ne_n y N)), failed_o. reflexivity.
Qed.

(* Each layer but [n]'s, as [x] holds it. *)
Lemma layer_o (F : group -> list (fact * told)) y : y <> n ->
  match find_group o y with Some h => F h | None => [] end = match find_group x y with Some h => F h | None => [] end.
Proof. intros N. rewrite find_o, (ne_n y N). reflexivity. Qed.

Lemma eqs_o y : y <> n -> layer_equations o y = layer_equations x y.
Proof. intros N. unfold layer_equations. rewrite find_o, (ne_n y N). reflexivity. Qed.
Lemma facts_o y : y <> n -> layer_facts o y = layer_facts x y.
Proof. intros N. unfold layer_facts. rewrite find_o, (ne_n y N). reflexivity. Qed.
Lemma made_o y : y <> n -> made_of o y = made_of x y.
Proof. intros N. unfold made_of. rewrite find_o, (ne_n y N). reflexivity. Qed.

Lemma store_o y : y <> n -> store_at o y = store_at x y.
Proof.
  intros N. unfold store_at. rewrite (chain_o y N). apply flat_map_ext_in'. intros z Hz. exact (eqs_o z (chain_not_n y z N Hz)).
Qed.
Lemma store_on : store_at o n = store_at x g.
Proof.
  unfold store_at. rewrite chain_on. cbn [flat_map]. unfold layer_equations at 1. rewrite find_o, same_path_refl. cbn [app equations G].
  apply flat_map_ext_in'. intros z Hz. exact (eqs_o z (chain_not_n g z (fun E => ng (eq_sym E)) Hz)).
Qed.

Lemma class_o y v : y <> n -> class_of o y v = class_of x y v.
Proof. intros N. unfold class_of. now rewrite (store_o y N). Qed.
Lemma class_on v : class_of o n v = class_of x g v.
Proof. unfold class_of. now rewrite store_on. Qed.
Lemma same_class_o y a b : y <> n -> same_class o y a b = same_class x y a b.
Proof. intros N. unfold same_class. now rewrite (class_o y a N). Qed.

Lemma held_o y f : y <> n -> held L o y f = held L x y f.
Proof.
  intros N. unfold held. rewrite (chain_o y N). assert (H0 : forall z, In z (chain x y) -> z <> n) by exact (fun z => chain_not_n y z N). revert H0. induction (chain x y) as [|z l IH]; intros H; [reflexivity|].
  cbn. rewrite IH by (intros w Hw; apply H; now right). rewrite (facts_o z (H z (or_introl eq_refl))). reflexivity.
Qed.
Lemma held_on f : held L o n f = held L x g f.
Proof.
  unfold held. rewrite chain_on. cbn [fold_right]. unfold layer_facts at 1. rewrite find_o, same_path_refl. cbn [assoc facts G].
  assert (H0 : forall z, In z (chain x g) -> z <> n) by exact (fun z => chain_not_n g z (fun E => ng (eq_sym E))). revert H0. induction (chain x g) as [|z l IH]; intros H; [reflexivity|].
  cbn. rewrite IH by (intros w Hw; apply H; now right). rewrite (facts_o z (H z (or_introl eq_refl))). reflexivity.
Qed.

Lemma sources_o y v : y <> n -> subject_sources L o y v = subject_sources L x y v.
Proof. intros N. unfold subject_sources. destruct v; [now rewrite (class_o y v N), (store_o y N)|now rewrite (held_o y f N)]. Qed.
Lemma sources_on v : subject_sources L o n v = subject_sources L x g v.
Proof. unfold subject_sources. destruct v; [now rewrite class_on, store_on|now rewrite held_on]. Qed.

Lemma decision_o y z : y <> n -> decision_of L o y z = decision_of L x y z.
Proof.
  intros N. unfold decision_of. rewrite (chain_o y N). cbv zeta.
  erewrite (find_ext_in _ _ (chain x y)); [|intros h H; rewrite (eqs_o h (chain_not_n y h N H)); reflexivity].
  destruct (find _ (chain x y)) as [h|] eqn:F; [|reflexivity]. apply find_some in F as [Hh _].
  now rewrite (eqs_o h (chain_not_n y h N Hh)).
Qed.

Lemma decision_on z : decision_of L o n z = decision_of L x g z.
Proof.
  unfold decision_of. rewrite chain_on. cbv zeta. cbn [find]. unfold layer_equations at 1. rewrite find_o, same_path_refl. cbn [flat_map equations G].
  erewrite (find_ext_in _ _ (chain x g)); [|intros h H; rewrite (eqs_o h (chain_not_n g h (fun E => ng (eq_sym E)) H)); reflexivity].
  destruct (find _ (chain x g)) as [h|] eqn:F; [|reflexivity]. apply find_some in F as [Hh _].
  now rewrite (eqs_o h (chain_not_n g h (fun E => ng (eq_sym E)) Hh)).
Qed.

Lemma made_around_o y z : y <> n -> made_around o y z = made_around x y z.
Proof.
  intros N. unfold made_around. rewrite (chain_o y N). apply fixpoint.lemmas.Reads.existsb_ext_in. intros h H.
  now rewrite (made_o h (chain_not_n y h N H)).
Qed.
Lemma made_around_on z : made_around o n z = made_around x g z.
Proof.
  unfold made_around. rewrite chain_on. cbn [existsb]. unfold made_of at 1. rewrite find_o, same_path_refl. cbn [made G existsb orb].
  apply fixpoint.lemmas.Reads.existsb_ext_in. intros h H. now rewrite (made_o h (chain_not_n g h (fun E => ng (eq_sym E)) H)).
Qed.

Lemma kept_in_o y w a src : y <> n -> kept_in o y w a src <-> kept_in x y w a src.
Proof.
  intros N. unfold kept_in. rewrite find_o, (ne_n y N).
  split; intros (from & b & K & S & R); exists from, b; (split; [exact K|split; [|exact R]]);
    destruct a as [a|], b as [b|]; try exact S; unfold same_subject in *; destruct a, b; try exact S;
    first [rewrite (same_class_o y _ _ N) in S|rewrite (same_class_o y _ _ N)]; exact S.
Qed.
Lemma kept_in_on w a src : kept_in o n w a src <-> False.
Proof. unfold kept_in. rewrite find_o, same_path_refl. cbn. split; [intros (_ & _ & [] & _)|intros []]. Qed.

Lemma marked_as_o y kd a : y <> n -> marked_as o y kd a = marked_as x y kd a.
Proof.
  intros N. unfold marked_as, entries_around. rewrite (chain_o y N).
  rewrite (flat_map_ext_in' _ (fun h => match find_group x h with Some k => met_here k | None => [] end));
    [|intros h H; rewrite find_o, (ne_n h (chain_not_n y h N H)); reflexivity].
  apply existsb_ext. intros e. destruct (snd e) as [b|]; [|reflexivity]. unfold same_subject.
  destruct a, b; try reflexivity. now rewrite (same_class_o y _ _ N).
Qed.

Lemma store_values_o : store_values o = store_values x.
Proof. reflexivity. Qed.

Lemma cycle_o y : y <> n -> cycle_in L o y = cycle_in L x y.
Proof. intros N. apply cycle_in_store; [exact (store_o y N)|exact store_values_o]. Qed.
Lemma cycle_on : cycle_in L o n = cycle_in L x g.
Proof. apply cycle_in_store; [exact store_on|exact store_values_o]. Qed.

Lemma up_not_n y : up_of x y <> n.
Proof.
  intros E. rewrite up_x in E. pose proof (fixpoint.lemmas.Reads.up_in_groups L s y Ws) as H. rewrite E in H. exact (Fresh H).
Qed.

Lemma refutation_o y : y <> n -> refutation L o y = refutation L x y.
Proof.
  intros N. unfold refutation. rewrite failed_o, (cycle_o y N), (up_o y (ne_n y N)), (cycle_o _ (up_not_n y)).
  destruct (cycle_in L x y) as [[z v]|]; [|reflexivity]. destruct (cycle_in L x (up_of x y)); [reflexivity|].
  now rewrite (marked_as_o y _ _ N).
Qed.
Lemma refutation_on : refutation L o n = None.
Proof.
  unfold refutation. rewrite up_on, cycle_on, (cycle_o g (fun E => ng (eq_sym E))).
  destruct (same_path n [] || failed_at o n); [reflexivity|]. destruct (cycle_in L x g) as [[z v]|]; reflexivity.
Qed.

(* A group opened fresh ends its step where it is. *)
Lemma step_ends_o : step_ends L o = o.
Proof.
  assert (N : forall y, In y (map gid (groups o)) -> refutation L o y = None).
  { intros y Hy. destruct (list_eq_dec Nat.eq_dec y n) as [Ey|Ny]; [rewrite Ey; exact refutation_on|].
    rewrite (refutation_o y Ny), (refutation_groups L x s y Gx).
    cbn [groups o opened map] in Hy. destruct Hy as [Ey|Hy]; [cbn in Ey; congruence|]. rewrite Gx in Hy.
    apply in_map_iff in Hy as (h & <- & Hh). pose proof (wf_refuted_failed L s Ws) as R. unfold refuted_failed in R.
    rewrite forallb_forall in R. specialize (R h Hh). destruct (refutation L s (gid h)); [discriminate|reflexivity]. }
  unfold step_ends. cbn [refuted]. rewrite filter_none_in; [reflexivity|]. intros y Hy. now rewrite (N y Hy).
Qed.

Lemma failed_on : failed_at o n = false.
Proof. rewrite failed_o. unfold failed_at. rewrite chain_x, chain_fresh. cbn. rewrite find_x, n_none.
  pose proof root_unfailed as R. unfold failed_at, chain in R. rewrite (fixpoint.lemmas.Chains.climb_root s _ rooted_s) in R. cbn in R.
  rewrite orb_false_r in R. rewrite find_x, R. reflexivity. Qed.
Lemma failed_x_on : failed_at x n = false.
Proof. rewrite <- failed_o. exact failed_on. Qed.
Lemma failed_above_on : failed_above o n = false.
Proof. unfold failed_above. rewrite up_on, failed_o, failed_x, Ug, andb_false_r. reflexivity. Qed.

Lemma group_not_n h : In h (groups x) -> gid h <> n.
Proof. intros Hh E. apply Fresh. rewrite <- Gx, <- E. now apply in_map. Qed.

Lemma task_not_n w : In w (tasks s) -> group_of w <> n.
Proof.
  intros Hw E. pose proof (wf_tasks_in_groups L s Ws) as Tg. unfold tasks_in_groups in Tg. rewrite forallb_forall in Tg.
  pose proof (Tg w Hw) as Tw. apply existsb_exists in Tw as (h & Hh & Eh). apply same_path_eq in Eh. apply Fresh. rewrite <- E, <- Eh. now apply in_map.
Qed.
End Opened.

Lemma task_alike_self t : task_alike t t.
Proof. repeat split; apply incl_refl. Qed.

Lemma group_alike_self h : main h = None -> group_alike_top h h.
Proof.
  intros M. unfold group_alike_top. rewrite M. unfold group_alike. repeat split; try reflexivity; try apply incl_refl.
  intros f. destruct (assoc fact_eqb (facts h) f) as [v|]; cbn; [split; [reflexivity|split; apply incl_refl]|exact I].
Qed.

Section Two.
Variable L : language.
Variables (s1 x1 s2 x2 : state) (T : task) (Wt : waiter) (n g : list nat) (k : kind) (p : option place).
Local Abbreviation G := (Group n g k p [] [] [] [] None [] [] [] [] [] None).
Hypotheses (W1 : wf L s1) (W2 : wf L s2) (G1 : groups x1 = groups s1) (G2 : groups x2 = groups s2).
Hypotheses (F1 : ~ In n (map gid (groups s1))) (F2 : ~ In n (map gid (groups s2))).
Hypotheses (U1 : In g (map gid (groups s1))) (U2 : In g (map gid (groups s2))).
Hypotheses (V1 : failed_at s1 g = false) (V2 : failed_at s2 g = false).
Hypotheses (I1 : incl (tasks x1) (tasks s1)) (I2 : incl (tasks x2) (tasks s2)).
Hypotheses (JT : joined_by T = None) (WG : fst (fst Wt) = n).
Hypotheses (A1 : aside x1 = aside s1) (A2 : aside x2 = aside s2).

Ltac o1 lem := rewrite (lem L s1 x1 T Wt n g k p) by assumption.
Ltac o2 lem := rewrite (lem L s2 x2 T Wt n g k p) by assumption.

(* What the first held of the second, opened alike, it holds. *)
Lemma held_opened sa xa sb xb :
  wf L sa -> groups xa = groups sa -> ~ In n (map gid (groups sa)) -> In g (map gid (groups sa)) -> failed_at sa g = false ->
  incl (tasks xa) (tasks sa) -> wf L sb -> groups xb = groups sb -> ~ In n (map gid (groups sb)) ->
  (forall w, In w (tasks xa) -> failed_at xa (group_of w) = false -> holds_task_here L xb w) ->
  forall w, In w (tasks (opened xa T G Wt)) -> failed_at (opened xa T G Wt) (group_of w) = false -> holds_task_here L (opened xb T G Wt) w.
Proof.
  intros Wa Ga Fa Ua Va Ia Wb Gb Fb H w [<-|Hw] Fw.
  - unfold holds_task_here. rewrite JT. exists T. split; [now left|apply task_alike_self].
  - assert (Nw : group_of w <> n) by exact (task_not_n L sa n Wa Fa w (Ia w Hw)).
    rewrite (failed_o L sa xa T Wt n g k p Wa Ga Fa Ua Va) in Fw.
    pose proof (H w Hw Fw) as Hh. unfold holds_task_here in Hh |- *. destruct (joined_by w) as [[c d]|].
    + cbv zeta in Hh |- *. destruct Hh as (t' & a' & b' & Ht' & J & Eg & E). exists t', a', b'.
      split; [now right|]. split; [exact J|]. split; [exact Eg|].
      unfold same_member in E |- *. rewrite !(same_class_o L sb xb T Wt n g k p Wb Gb Fb (group_of w) _ _ Nw). exact E.
    + destruct Hh as (u & Hu & Au). exists u. split; [now right|exact Au].
Qed.

Theorem alike_opened : alike L x1 x2 -> alike L (opened x1 T G Wt) (opened x2 T G Wt).
Proof.
  intros A. pose proof A as (T1 & T2 & (l & P & Gl) & Vw & Aw & Ch & X & Ve & C1 & C2 & F & M).
  pose proof (failed_o L s1 x1 T Wt n g k p W1 G1 F1 U1 V1) as Fo1. pose proof (failed_o L s2 x2 T Wt n g k p W2 G2 F2 U2 V2) as Fo2.
  pose proof (failed_above_o L s1 x1 T Wt n g k p W1 G1 F1 U1 V1) as Fa1. pose proof (failed_above_o L s2 x2 T Wt n g k p W2 G2 F2 U2 V2) as Fa2.
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]]].
  - exact (held_opened s1 x1 s2 x2 W1 G1 F1 U1 V1 I1 W2 G2 F2 T1).
  - exact (held_opened s2 x2 s1 x1 W2 G2 F2 U2 V2 I2 W1 G1 F1 T2).
  - cbn [groups opened filter gid].
    rewrite (failed_above_on L s1 x1 T Wt n g k p W1 G1 F1 U1 V1), (failed_above_on L s2 x2 T Wt n g k p W2 G2 F2 U2 V2). cbn [negb].
    rewrite (filter_ext' _ _ (groups x1) (fun h => f_equal negb (Fa1 (gid h)))), (filter_ext' _ _ (groups x2) (fun h => f_equal negb (Fa2 (gid h)))).
    exists (Group n g k p [] [] [] [] None [] [] [] [] [] None :: l). split; [apply perm_skip, P|constructor; [apply group_alike_self; reflexivity|exact Gl]].
  - intros h [<-|Hh] Fh.
    + cbn [gid]. pose proof U1 as U1'. apply in_map_iff in U1' as (hg & Eg & Hg). rewrite <- G1 in Hg.
      assert (Fg : failed_at x1 (gid hg) = false) by (rewrite Eg, (failed_at_of_groups x1 s1 g G1); exact V1).
      destruct (Vw hg Hg Fg) as (Cv & Sv & Kv & Dv & Mv). rewrite Eg in Cv, Sv, Kv, Dv, Mv.
      split; [|split; [|split; [|split]]].
      * intros v w. rewrite (class_on L s1 x1 T Wt n g k p W1 G1 F1 U1), (class_on L s2 x2 T Wt n g k p W2 G2 F2 U2). apply Cv.
      * intros v src. rewrite (sources_on L s1 x1 T Wt n g k p W1 G1 F1 U1), (sources_on L s2 x2 T Wt n g k p W2 G2 F2 U2). apply Sv.
      * intros w a src. rewrite (kept_in_on x1 T Wt n g k p), (kept_in_on x2 T Wt n g k p). reflexivity.
      * intros z. rewrite (decision_on L s1 x1 T Wt n g k p W1 G1 F1 U1), (decision_on L s2 x2 T Wt n g k p W2 G2 F2 U2). apply Dv.
      * intros z. rewrite (made_around_on L s1 x1 T Wt n g k p W1 G1 F1 U1), (made_around_on L s2 x2 T Wt n g k p W2 G2 F2 U2). apply Mv.
    + pose proof (group_not_n s1 x1 n G1 F1 h Hh) as Nh. rewrite Fo1 in Fh.
      destruct (Vw h Hh Fh) as (Cv & Sv & Kv & Dv & Mv). split; [|split; [|split; [|split]]].
      * intros v w. rewrite (class_o L s1 x1 T Wt n g k p W1 G1 F1 _ _ Nh), (class_o L s2 x2 T Wt n g k p W2 G2 F2 _ _ Nh). apply Cv.
      * intros v src. rewrite (sources_o L s1 x1 T Wt n g k p W1 G1 F1 _ _ Nh), (sources_o L s2 x2 T Wt n g k p W2 G2 F2 _ _ Nh). apply Sv.
      * intros w a src. rewrite (kept_in_o L s1 x1 T Wt n g k p W1 G1 F1 _ _ _ _ Nh), (kept_in_o L s2 x2 T Wt n g k p W2 G2 F2 _ _ _ _ Nh). apply Kv.
      * intros z. rewrite (decision_o L s1 x1 T Wt n g k p W1 G1 F1 _ _ Nh), (decision_o L s2 x2 T Wt n g k p W2 G2 F2 _ _ Nh). apply Dv.
      * intros z. rewrite (made_around_o L s1 x1 T Wt n g k p W1 G1 F1 _ _ Nh), (made_around_o L s2 x2 T Wt n g k p W2 G2 F2 _ _ Nh). apply Mv.
  - cbn [awaiting opened filter]. rewrite Fo1, Fo2, WG, (failed_x_on L s1 x1 T Wt n g k p W1 G1 F1 U1 V1),
      (failed_x_on L s2 x2 T Wt n g k p W2 G2 F2 U2 V2). cbn [negb].
    rewrite (filter_ext' _ _ (awaiting x1) (fun e => f_equal negb (Fo1 _))), (filter_ext' _ _ (awaiting x2) (fun e => f_equal negb (Fo2 _))).
    apply same_set_cons, Aw.
  - cbn [choices opened].
    rewrite (filter_ext' _ _ (choices x1) (fun e => f_equal negb (Fo1 _))), (filter_ext' _ _ (choices x2) (fun e => f_equal negb (Fo2 _))).
    exact Ch.
  - apply (asides_alike_same x1 x2 (opened x1 T G Wt) (opened x2 T G Wt) eq_refl eq_refl); [intros; apply Fo1|intros; apply Fo2| |exact X].
    intros e He. rewrite A1 in He.
    pose proof (wf_asides_held L s1 W1) as Ah. unfold asides_held in Ah. rewrite forallb_forall in Ah.
    specialize (Ah e He). destruct (find_group s1 (trial_of e)) as [h|] eqn:Fe; [|discriminate].
    assert (Tg : In (trial_of e) (map gid (groups s1))) by (rewrite <- (proj2 (find_group_some s1 _ h Fe)); apply in_map, (find_group_some s1 _ h Fe)).
    assert (Cg : In (up_of s1 (trial_of e)) (map gid (groups s1))) by exact (up_in L s1 _ W1 Tg).
    assert (Sn : same_path n (trial_of e) = false)
      by (destruct (same_path n (trial_of e)) eqn:E; [apply same_path_eq in E; rewrite E in F1; contradiction (F1 Tg)|reflexivity]).
    assert (Ux : up_of x1 (trial_of e) = up_of s1 (trial_of e)) by (unfold up_of, find_group; now rewrite G1).
    assert (Cn : up_of s1 (trial_of e) <> n) by (intros E; apply F1; rewrite <- E; exact Cg).
    split.
    + unfold up_of, find_group, opened. cbn [groups find gid]. rewrite Sn. reflexivity.
    + rewrite Ux. o1 store_o. reflexivity.
  - exact Ve.
  - exact C1.
  - exact C2.
  - exact F.
  - exact M.
Qed.
End Two.

Section AttemptCase.
Variable L : language.

(* A running run keeps no sources in its tasks: a reached state's, where
   it runs. *)
Definition running_sources_none : Prop :=
  forall s t, laws L -> reached L s -> mode_of s = Running -> In t (tasks s) -> depends t = [].

Lemma task_eq t u : task_alike t u -> depends t = depends u -> t = u.
Proof.
  intros H D. destruct H as (P & S & A & G & N & W & O & _).
  destruct t, u; cbn in P, S, A, G, N, W, O, D. subst. reflexivity.
Qed.

Lemma gat_kind h k : group_alike_top h k -> kind_of_group h = kind_of_group k.
Proof. unfold group_alike_top, group_alike. destruct (main h) as [[]|]; intros H; apply H. Qed.

(* The frame of a group and its kind read alike in two alike states. *)
Lemma frame_kind_same s1 s2 g : wf L s1 -> wf L s2 -> alike L s1 s2 -> find_group s1 g <> None -> failed_at s1 g = false ->
  kind_at s1 (frame_of s1 g) = kind_at s2 (frame_of s2 g).
Proof.
  intros W1 W2 A Fg U. pose proof (chain_same L s1 s2 W1 W2 A g Fg U) as C.
  assert (K : forall y, In y (chain s1 g) -> kind_at s1 y = kind_at s2 y).
  { intros y Hy. destruct (find_group s1 y) as [h|] eqn:Eh; [|exfalso; exact (chain_found L s1 g W1 Fg y Hy Eh)].
    destruct (find_partner L s1 s2 W2 A y h Eh (proj2 (unfailed_on_chain L s1 g y W1 U Hy))) as (h2 & Eh2 & Gh).
    unfold kind_at. rewrite Eh, Eh2. exact (gat_kind _ _ Gh). }
  assert (Fr : frame_of s1 g = frame_of s2 g).
  { unfold frame_of. rewrite <- C. f_equal. apply filter_ext_in. intros y Hy. unfold through. now rewrite (K y Hy). }
  rewrite <- Fr. apply K. unfold frame_of. destruct (filter _ (chain s1 g)) as [|y l] eqn:E; [apply chain_has|].
  cbn. assert (Hy : In y (filter (fun h => negb (through s1 h)) (chain s1 g))) by (rewrite E; now left).
  apply filter_In in Hy. apply Hy.
Qed.

Lemma attempt_fresh s t : wf L s -> In t (tasks s) -> (exists body k, program t = Attempt body k) ->
  ~ In (advance (name t)) (map gid (groups s)).
Proof.
  intros W Ht (body & k & Hp) Hin. pose proof (wf_opened_fresh L s W) as Hf. unfold opened_fresh in Hf. rewrite forallb_forall in Hf.
  specialize (Hf t Ht). rewrite Hp in Hf. rewrite negb_true_iff in Hf.
  apply in_map_iff in Hin as (h & E & Hh). pose proof (fixpoint.lemmas.Reads.existsb_false_in _ _ h Hf Hh) as X.
  cbn [existsb] in X. rewrite E, same_path_refl in X. discriminate X.
Qed.

Lemma task_group_in s t : wf L s -> In t (tasks s) -> In (group_of t) (map gid (groups s)).
Proof.
  intros W Ht. pose proof (wf_tasks_in_groups L s W) as Tg. unfold tasks_in_groups in Tg. rewrite forallb_forall in Tg.
  pose proof (Tg t Ht) as Tt. apply existsb_exists in Tt as (h & Hh & E). apply same_path_eq in E. rewrite <- E. now apply in_map.
Qed.

Lemma attempted_opened s i t body k :
  attempted L s i t body k =
  opened (replace s i []) (Task body [MainOf (advance (name t))] (asked t) (advance (name t)) (0 :: advance (name t)) (works_for t) (origin_of t) (depends t))
    (Group (advance (name t)) (group_of t)
       (if match kind_at s (frame_of s (group_of t)) with OfBlock _ => Nat.eqb (length (asked t)) 1 && match name t with 0 :: _ => true | _ => false end | _ => false end
        then Try (works_for t) else Frame) (run_place L t) [] [] [] [] None [] [] [] [] [] None)
    (advance (name t), k, Task (program t) (stack t) (asked t) (group_of t) (advance (advance (name t))) (works_for t) (origin_of t) (depends t)).
Proof. reflexivity. Qed.

Theorem alike_steps_alike_attempt_given_holds : running_sources_none -> alike_steps_alike_by_given L is_attempt.
Proof.
  intros Hd s1 s2 i t r Hl Hr M A F1 W1 W2 F2 Qt Ht (body & k & Hp) Hs. pose proof (plain_joined t Qt) as Jt.
  pose proof (unfailed_step L _ _ _ _ Hs) as U. pose proof (fixpoint.lemmas.Reads.step_not_ready L _ _ _ _ Hs) as Rt.
  destruct (partner_task L _ _ _ _ A Ht U Jt) as (j & u & Hu & Tu).
  assert (Dt : depends t = []) by exact (Hd s1 t Hl Hr M (nth_error_In _ _ Ht)).
  assert (Du : depends u = []) by (destruct (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Tu))))))) as [_ D2];
                                    rewrite Dt in D2; destruct (depends u) as [|z l]; [reflexivity|destruct (D2 z (or_introl eq_refl))]).
  assert (E : u = t) by (symmetry; apply task_eq; [exact Tu|congruence]). subst u.
  pose proof (group_found L s1 t W1 (nth_error_In _ _ Ht)) as G1.
  assert (U2 : failed_at s2 (group_of t) = false) by exact (failed_same L s1 s2 W1 W2 A _ G1 U).
  assert (Cs : choosing L t = false).
  { unfold step_task in Hs. cbv zeta in Hs. rewrite (waits_plain t Qt), Rt, U, Hp in Hs. destruct (choosing L t); [discriminate|reflexivity]. }
  assert (S1 : r = attempted L s1 i t body k).
  { unfold step_task in Hs. cbv zeta in Hs. rewrite (waits_plain t Qt), Rt, U, Hp, Cs in Hs. congruence. }
  assert (S2 : step_task L s2 j t = Some (attempted L s2 j t body k)).
  { unfold step_task. cbv zeta. rewrite (waits_plain t Qt), Rt, U2, Hp, Cs. reflexivity. }
  assert (Kf : kind_at s1 (frame_of s1 (group_of t)) = kind_at s2 (frame_of s2 (group_of t)))
    by exact (frame_kind_same s1 s2 _ W1 W2 A G1 U).
  subst r. rewrite attempted_opened in S2 |- *. rewrite <- Kf in S2.
  pose proof (attempt_fresh s1 t W1 (nth_error_In _ _ Ht) (ex_intro _ body (ex_intro _ k Hp))) as Fr1.
  pose proof (attempt_fresh s2 t W2 (nth_error_In _ _ Hu) (ex_intro _ body (ex_intro _ k Hp))) as Fr2.
  pose proof (task_group_in s1 t W1 (nth_error_In _ _ Ht)) as Up1. pose proof (task_group_in s2 t W2 (nth_error_In _ _ Hu)) as Up2.
  assert (Ar : alike L (replace s1 i []) (replace s2 j [])).
  { apply (alike_after L s1 s2 (replace s1 i []) (replace s2 j []) (fun _ => []) i j t t [] [] W1 W2 A (edits_same s1) (edits_same s2) Ht Hu Tu Jt);
      try reflexivity.
    - constructor.
    - intros w [].
    - exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 A)))))).
    - apply (made_same L s1 s2); [exact A|intros; apply made_around_with_tasks..]. }
  apply (finish L s2 j t _ _ F2 (eq_trans (eq_sym (alike_mode L s1 s2 A)) M) Hu S2).
  - apply alike_opened with (s1 := s1) (s2 := s2); try assumption; try reflexivity;
      intros w Hw; exact (fixpoint.lemmas.Reads.in_of_without _ _ _ Hw).
  - exact (step_ends_o L s1 (replace s1 i []) _ _ _ _ _ _ W1 eq_refl Fr1 Up1 U).
  - exact (step_ends_o L s2 (replace s2 j []) _ _ _ _ _ _ W2 eq_refl Fr2 Up2 U2).
Qed.

(* The case in the form the assembly takes it (AlikeAssembly.v). *)
Theorem alike_steps_alike_attempt_assembled : wf_reached L -> necessary.AlikeAssembly.alike_faults_alike L -> running_sources_none ->
  necessary.AlikeAssembly.alike_steps_alike_by_given L is_attempt.
Proof.
  intros Wr Ff Hd s1 s2 i t r Hl R1 R2 M A F1 Ht Hp Hs.
  assert (Qt : in_equation (stack t) = false).
  { destruct Hp as (body & k & Hp). unfold step_task in Hs. cbv zeta in Hs. unfold waits_for_ever, opens_outside in Hs.
    rewrite Hp in Hs. destruct (in_equation (stack t)); [discriminate|reflexivity]. }
  pose proof (eq_trans (eq_sym (alike_mode L s1 s2 A)) M) as M2.
  exact (alike_steps_alike_attempt_given_holds Hd s1 s2 i t r Hl R1 M A F1 (Wr s1 Hl R1 M) (Wr s2 Hl R2 M2)
           (necessary.AlikeAssembly.fault_free_alike L Ff s1 s2 Hl R1 R2 M A F1) Qt Ht Hp Hs).
Qed.
End AttemptCase.

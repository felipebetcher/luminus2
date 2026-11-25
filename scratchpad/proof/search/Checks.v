(* The statements of layer 1, as checks the search runs on what it
   reaches: each a boolean of the same premises and conclusion as its
   Prop, over Engine.v's own functions, so the rules stay written once.

   A check answers [PremiseFails] where a premise fails, which is no
   counterexample, [Held] or [Broken]. A Prop quantified over every item,
   task or state is checked over the ones the caller gives: the items of
   a state, the states of one run, the items of every state the run's
   start reaches by propagation (`known`), which soundness says are
   derivable.

   Tasks hold functions, so no Rocq function decides that two are equal.
   [same] is that equality, given by the search: the same bytes.
   Reflection.v proves each boolean written for a Prop is that Prop,
   where [same] is equality.

   Cost: a check of a state is linear in its items times the cost of
   `covered` of one, which reads a chain and a class; a check of a run
   is that times the run's length. *)
From Stdlib Require Import List Arith Bool PeanoNat Btauto FunctionalExtensionality.
From Proof Require Import Engine EngineStatements fixpoint.Information.
Import ListNotations.
Open Scope bool_scope.

Inductive verdict := PremiseFails | Held | Broken.

(* What the search's explorer takes for a step: a task's, with its index
   and the state before the end of the step, or a decision or a fault. *)
Inductive label := ByTask (i : nat) (t : task) (raw : state) | ByDecision | ByFault.

Section Checks.
Variable L : language.
Variable same : forall {A : Type}, A -> A -> bool.
(* `well_formed L`, which the search gives kept once for each state it
   reaches, as many checks read it of one state. *)
Variable wf_b : state -> bool.

Definition member {A} (x : A) (l : list A) : bool := existsb (same x) l.
Definition same_list {A} (a b : list A) : bool := forallb (fun x => member x b) a && forallb (fun x => member x a) b.
(* A notation, so that the conclusion is worked out only where the
   premise holds. *)
Abbreviation check premise conclusion := (if premise then if conclusion then Held else Broken else PremiseFails).
Definition stepped (x : task * option state) : bool := match snd x with Some _ => true | None => false end.
Definition option_same {A} (eqb : A -> A -> bool) (a b : option A) : bool :=
  match a, b with Some x, Some y => eqb x y | None, None => true | _, _ => false end.

(* ------------------------------------------------------------ the steps *)

(* `steps`, each step labelled by what took it; explaining, the one step
   the explanation takes, as a decision. *)
Definition labelled_steps (s : state) : list (label * state) :=
  match faulted s with
  | Some _ => []
  | None => match fault_now L s with
            | Some f => [(ByFault, with_fault s f)]
            | None =>
                match mode_of s with
                | Running =>
                    map (fun e => let '(i, t, r) := e in (ByTask i t r, step_ends L r))
                        (flat_map (fun e => match step_task L s (fst e) (snd e) with Some r => [(fst e, snd e, r)] | None => [] end)
                                  (indexed (tasks s))) ++
                    map (fun r => (ByDecision, step_ends L r)) (decision_steps L s)
                | Explaining => map (fun r => (ByDecision, step_ends L r)) (explaining_step L s)
                end
            end
  end.

Lemma labelled_steps_are_steps s : map snd (labelled_steps s) = steps L s.
Proof.
  unfold labelled_steps, steps, propagation_steps.
  destruct (faulted s); [reflexivity|]. destruct (fault_now L s); [reflexivity|].
  destruct (mode_of s); [|now rewrite map_map].
  rewrite !map_app, !map_map. f_equal.
  induction (indexed (tasks s)) as [|[i t] rest IH]; [reflexivity|].
  cbn. destruct (step_task L s i t); cbn; [f_equal|]; exact IH.
Qed.

Definition at_rest_b (s : state) : bool :=
  forallb (fun e => match step_task L s (fst e) (snd e) with Some _ => false | None => true end) (indexed (tasks s)).
Definition fault_free_b (s : state) : bool :=
  match faulted s, fault_now L s with None, None => true | _, _ => false end.
Definition running (s : state) : bool := match mode_of s with Running => true | Explaining => false end.
Definition names_apart_b (s : state) : bool := distinct_paths (map gid (groups s)).

(* `well_formed`, split into the parts that read no task and those that
   do: a check that reads it of one information with each of its tasks
   in turn works out the first once. *)
Definition wf_apart_from_tasks (s : state) : bool :=
  groups_apart s && ends_after_main s && root_without_cycle L s && refuted_failed L s && parents_held s &&
  chains_reach_root s && waiters_apart s && choices_apart s && root_held s && rounds_standing s && facts_apart s &&
  decisions_name_holes L s && decisions_agree L s && views_bounded L s && running_keeps_none s && asides_held s.
Definition wf_of_tasks (s : state) : bool := opened_fresh s && tasks_in_groups s && tasks_apart s && names_owned s.
Lemma well_formed_split s : well_formed L s = wf_apart_from_tasks s && wf_of_tasks s.
Proof.
  unfold well_formed, wf_apart_from_tasks, wf_of_tasks.
  generalize (groups_apart s), (ends_after_main s), (opened_fresh s), (root_without_cycle L s), (refuted_failed L s),
    (parents_held s), (chains_reach_root s), (tasks_in_groups s), (tasks_apart s), (waiters_apart s), (choices_apart s),
    (root_held s), (rounds_standing s), (facts_apart s), (decisions_name_holes L s), (decisions_agree L s),
    (views_bounded L s), (names_owned s), (running_keeps_none s), (asides_held s); intros; btauto.
Qed.
(* The parts that read no task are the same with any tasks. *)
Lemma climb_with_tasks n s ts g : climb n (with_tasks s ts) g = climb n s g.
Proof. revert g; induction n as [|n IH]; intros g; cbn; [reflexivity|]. now rewrite IH. Qed.
Lemma chain_with_tasks s ts : chain (with_tasks s ts) = chain s.
Proof. apply functional_extensionality; intros g. apply climb_with_tasks. Qed.
Lemma failed_at_with_tasks s ts : failed_at (with_tasks s ts) = failed_at s.
Proof. unfold failed_at. now rewrite chain_with_tasks. Qed.
Lemma store_at_with_tasks s ts : store_at (with_tasks s ts) = store_at s.
Proof. unfold store_at. now rewrite chain_with_tasks. Qed.
Lemma class_of_with_tasks s ts : class_of (with_tasks s ts) = class_of s.
Proof. unfold class_of. now rewrite store_at_with_tasks. Qed.
Lemma grown_with_tasks n s ts g seen : grown L n (with_tasks s ts) g seen = grown L n s g seen.
Proof.
  revert seen; induction n as [|n IH]; intros seen; cbn -[class_of]; [reflexivity|]. rewrite class_of_with_tasks.
  destruct (filter _ _); [reflexivity|]. apply IH.
Qed.
Lemma find_ext {A} (f g : A -> bool) l : (forall x, f x = g x) -> find f l = find g l.
Proof. intros E; induction l as [|x l IH]; cbn; [reflexivity|]. now rewrite E, IH. Qed.
Lemma cycle_in_with_tasks s ts : cycle_in L (with_tasks s ts) = cycle_in L s.
Proof.
  apply functional_extensionality; intros g. unfold cycle_in, reached_from.
  rewrite class_of_with_tasks, store_at_with_tasks.
  erewrite filter_ext; [reflexivity|]. intros v; cbv beta.
  destruct (shape_of L v); try reflexivity. now rewrite grown_with_tasks.
Qed.
Lemma same_class_with_tasks s ts : same_class (with_tasks s ts) = same_class s.
Proof. unfold same_class. now rewrite class_of_with_tasks. Qed.
Lemma marked_as_with_tasks s ts : marked_as (with_tasks s ts) = marked_as s.
Proof.
  unfold marked_as, entries_around, same_subject. rewrite chain_with_tasks, same_class_with_tasks. reflexivity.
Qed.
Lemma conflicting_in_with_tasks s ts : conflicting_in L (with_tasks s ts) = conflicting_in L s.
Proof. unfold conflicting_in, marked. now rewrite marked_as_with_tasks. Qed.
Lemma apart_from_tasks_with_tasks s ts : wf_apart_from_tasks (with_tasks s ts) = wf_apart_from_tasks s.
Proof.
  unfold wf_apart_from_tasks, root_without_cycle, refuted_failed, refutation, chains_reach_root, decisions_agree,
    views_bounded, view_join.
  rewrite ?cycle_in_with_tasks, ?failed_at_with_tasks, ?store_at_with_tasks, ?chain_with_tasks, ?class_of_with_tasks,
    ?marked_as_with_tasks, ?conflicting_in_with_tasks. reflexivity.
Qed.
(* [wf_with s] is `well_formed` of [s] with any one task of its own. *)
Definition wf_with (s : state) : task -> bool :=
  let apart := wf_apart_from_tasks s in fun t => apart && wf_of_tasks (with_tasks s [t]).

(* ------------------------------------------------------------ the order *)

Definition task_alike_b (t u : task) : bool :=
  same (program t) (program u) && same (stack t) (stack u) && same (asked t) (asked u) &&
  same_path (group_of t) (group_of u) && same_path (name t) (name u) && block_eqb (works_for t) (works_for u) &&
  same (origin_of t) (origin_of u) && same_list (depends t) (depends u).

(* `holds_task_here`. *)
Definition holds_task_here_b (s : state) (t : task) : bool :=
  match joined_by t with
  | Some (a, b) =>
      let g := group_of t in
      existsb (fun t' => match joined_by t' with
                         | Some (a', b') => same_path (group_of t') g &&
                             ((same_member L s g a a' && same_member L s g b b') || (same_member L s g a b' && same_member L s g b a'))
                         | None => false
                         end) (tasks s)
  | None => existsb (task_alike_b t) (tasks s)
  end.
(* `holds_task`. *)
Definition holds_task_b (s : state) (t : task) : bool :=
  match joined_by t with
  | Some (a, b) => same_class s (group_of t) a b || holds_task_here_b s t
  | None => holds_task_here_b s t
  end.

(* `covered`; [covered_b s] reads the items of [s] once. *)
Definition covered_b (s : state) : item -> bool :=
  let its := items_of s in
  fun i =>
  match item_group i with Some g => failed_at s g | None => false end ||
  match i with
  | IEquality g e =>
      if by_rule e then match decided_side L e with
                        | Some (x, v) => option_same value_eqb (decision_of L s g x) (Some v)
                        | None => same_class s g (one e) (other e)
                        end
      else same_class s g (one e) (other e)
  | IFact g f v => match held L s g f with
                   | Some w => match join L f (holds v) (holds w) with Some u => value_eqb u (holds w) | None => false end
                   | None => false
                   end
  | IPosted _ (Equated _ _) => true
  | IMade g x => made_around s g x
  | IPosted g (Performed a) => posted_here s g (Performed a)
  | IStepped _ => true
  | ITask t => holds_task_b s t
  | _ => member i its
  end.

Definition is_task (i : item) : bool := match i with ITask _ => true | _ => false end.

(* `below`, but of the tasks. *)
Definition below_but_tasks (s s' : state) : bool :=
  let cov := covered_b s' in forallb (fun i => is_task i || cov i) (items_of s).

(* The names [g] is inside by the groups [known] holds, [g] first: what
   `inside_derivably` reads, over the groups known derivable. *)
Fixpoint around_known (fuel : nat) (known : list item) (g : list nat) : list (list nat) :=
  match fuel with
  | 0 => [g]
  | S n => g :: flat_map (fun i => match i with
                                   | IGroup g' u _ _ => if same_path g g' && negb (same_path u g) then around_known n known u else []
                                   | _ => [] end) known
  end.

Definition groups_in (l : list item) : list item := filter (fun i => match i with IGroup _ _ _ _ => true | _ => false end) l.

(* `covered_by_run`, [run] being [s0 :: H] and [gk] the groups known
   derivable. *)
Definition covered_by_run_b (run : list state) (gk : list item) (s : state) : item -> bool :=
  let cov := covered_b s in
  fun i =>
  cov i ||
  match item_group i with
  | Some g => existsb (failed_at s) (around_known (S (length gk)) gk g)
  | None => false
  end ||
  match i with
  | ITask t => existsb (fun a => member t (tasks a)) run && negb (existsb (fun u => same_path (name u) (name t)) (tasks s))
  | _ => false
  end.

(* ------------------------------------------------------------ what a state may be assumed *)

(* The names a statement over every name reads: [], each group's, and
   one name of no group, longer than any group's. Every other name of no
   group reads what that one reads: its chain is itself, which holds
   nothing, then the same names. *)
Definition name_of_none (s : state) : list nat := repeat 0 (S (list_max (map (@length nat) (map gid (groups s))))).
Definition names_read (s : state) : list (list nat) := [] :: name_of_none s :: map gid (groups s).

(* `clash_free`: the values a view's layers hold of a fact have an upper
   bound. The bound tried is their join (`view_join`), and each of them:
   by the laws, where they have a bound, their join is one. *)
Definition clash_free_b (s : state) : bool :=
  forallb (fun g =>
    failed_at s g ||
    forallb (fun f =>
      let vs := flat_map (fun x => match assoc fact_eqb (layer_facts s x) f with Some v => [holds v] | None => [] end) (chain s g) in
      let candidates := match view_join L s g f with HeldAt w => w :: vs | _ => vs end in
      existsb (fun w => forallb (fun v => option_same value_eqb (join L f v w) (Some w)) vs) candidates)
      (flat_map (fun x => map fst (layer_facts s x)) (chain s g)))
    (names_read s).

(* No conflict mark a read can see: no view keeps one of a fact, nor of a
   class that holds a hole, by that view's classes. *)
Definition unmarked_b (s : state) : bool :=
  forallb (fun g => forallb (fun e => match snd e with
                                      | Some (OfFact _) => false
                                      | Some (OfValue v) => negb (existsb (fun u => match shape_of L u with IsHole _ => true | _ => false end)
                                                                          (class_of s g v))
                                      | None => true
                                      end) (entries_around s g)) (names_read s).
Definition quiet_b (s : state) : bool := unmarked_b s && clash_free_b s.

(* `one_head_each`: a hole no equality names is its own class, one
   value. *)
Definition one_head_each_b (s : state) : bool :=
  forallb (fun g => forallb (fun x => Nat.leb (length (heads_of L s g x)) 1)
                            (holes_of L (flat_map (fun e => [one e; other e]) (store_at s g))))
          (names_read s).

(* ------------------------------------------------------------ alike *)

(* Each of [a] matched to one of [b] by [r], every one of [b] used. *)
Fixpoint matched {A} (r : A -> A -> bool) (a b : list A) : bool :=
  match a with
  | [] => match b with [] => true | _ => false end
  | x :: a' => existsb (fun e => r x (snd e) && matched r a' (without (fst e) b)) (indexed b)
  end.

Definition told_alike_b (a b : told) : bool := value_eqb (holds a) (holds b) && same_list (told_by a) (told_by b).
Definition same_values (a b : list value) : bool :=
  forallb (fun x => existsb (value_eqb x) b) a && forallb (fun x => existsb (value_eqb x) a) b.
Definition group_alike_b (h k : group) : bool :=
  same_path (gid h) (gid k) && same_path (up h) (up k) && same (kind_of_group h) (kind_of_group k) &&
  same (opened_at h) (opened_at k) &&
  forallb (fun f => option_same told_alike_b (assoc fact_eqb (facts h) f) (assoc fact_eqb (facts k) f))
          (map fst (facts h ++ facts k)) &&
  same_list (kept_makers h) (kept_makers k) && same (main h) (main k) && same_path (ends h) (ends k) &&
  same_list (frozen h) (frozen k) && same_list (heads_read h) (heads_read k) &&
  same_list (filter (fun a => match a with Performed _ => true | Equated _ _ => false end) (posted h))
            (filter (fun a => match a with Performed _ => true | Equated _ _ => false end) (posted k)).
Definition group_alike_top_b (h k : group) : bool :=
  match main h with
  | Some Failed => same_path (gid h) (gid k) && same_path (up h) (up k) && same (kind_of_group h) (kind_of_group k) &&
                   same (main h) (main k)
  | _ => group_alike_b h k
  end.

(* `kept_in` of [g] in [s1], held in [s2]: each conflict [g] keeps, each
   source of it, kept of a class alike in [s2]. *)
Definition kept_here (s : state) g : list (conflict * option subject) :=
  match find_group s g with Some h => met_here h | None => [] end.
Definition kept_in_b (s : state) g (w : met) (x : option subject) (src : option source) : bool :=
  existsb (fun e => same (what_of (fst e)) w &&
                    match x, snd e with Some a, Some b => same_subject s g a b | None, None => true | _, _ => false end &&
                    match src with Some u => member u (from_of (fst e)) | None => true end) (kept_here s g).
Definition kept_alike_b (s1 s2 : state) g : bool :=
  forallb (fun e => kept_in_b s2 g (what_of (fst e)) (snd e) None &&
                    forallb (fun u => kept_in_b s2 g (what_of (fst e)) (snd e) (Some u)) (from_of (fst e))) (kept_here s1 g).
(* `views_alike` of [g]: over the values the two stores name (a value
   neither names is its own class in both), the holes they decide and the
   holes made on the two chains. *)
Definition views_alike_b (s1 s2 : state) (g : list nat) : bool :=
  let eqs := store_at s1 g ++ store_at s2 g in
  let vs := flat_map (fun e => [one e; other e]) eqs in
  let decided := flat_map (fun e => match decided_side L e with Some (x, _) => [x] | None => [] end) (filter by_rule eqs) in
  let made_holes := flat_map (made_of s1) (chain s1 g) ++ flat_map (made_of s2) (chain s2 g) in
  forallb (fun v => same_values (class_of s1 g v) (class_of s2 g v)) vs &&
  forallb (fun v => same_list (subject_sources L s1 g (OfValue v)) (subject_sources L s2 g (OfValue v))) vs &&
  kept_alike_b s1 s2 g && kept_alike_b s2 s1 g &&
  forallb (fun x => option_same value_eqb (decision_of L s1 g x) (decision_of L s2 g x)) decided &&
  forallb (fun x => Bool.eqb (made_around s1 g x) (made_around s2 g x)) made_holes.

(* The classes two lists of equations make alike: over the values they
   name, a value neither names being its own class in both. *)
Definition closures_alike_b (l1 l2 : list equality) : bool :=
  forallb (fun v => same_values (class_in l1 v) (class_in l2 v)) (flat_map (fun e => [one e; other e]) (l1 ++ l2)).
(* `kept_aside_alike` and `waiter_alike`. *)
Definition kept_aside_alike_b (s : state) c (gs1 gs2 : list group) (h k : group) : bool :=
  group_alike_b h k && same_list (made h) (made k) && same_list (met_here h) (met_here k) &&
  closures_alike_b (aside_store (S (length gs1)) s c gs1 (gid h)) (aside_store (S (length gs2)) s c gs2 (gid k)).
Definition waiter_alike_b (e f : waiter) : bool := same (fst e) (fst f) && task_alike_b (snd e) (snd f).
(* `aside_alike`, by the trials set aside one in another, every one of
   them. *)
Fixpoint aside_alike_b (s : state) c (o1 o2 : list group) (a b : set_aside) {struct a} : bool :=
  match a, b with
  | Aside x (Saved ts gs ws cs xs), Aside y (Saved ts' gs' ws' cs' xs') =>
      same_path x y && matched task_alike_b ts ts' && matched (kept_aside_alike_b s c (gs ++ o1) (gs' ++ o2)) gs gs' &&
      matched waiter_alike_b ws ws' && matched same cs cs' &&
      matched (aside_alike_b s c (gs ++ o1) (gs' ++ o2)) xs xs'
  end.
(* Each conflict of [a] alike one of [b]: what met, and its sources as a
   set. *)
Definition conflicts_alike_b (a b : list conflict) : bool :=
  forallb (fun c => existsb (fun d => same (what_of c) (what_of d) && same_list (from_of c) (from_of d)) b) a.
(* `alike`. *)
Definition alike_b (s1 s2 : state) : bool :=
  forallb (fun h => failed_at s1 (gid h) || views_alike_b s1 s2 (gid h)) (groups s1) &&
  forallb (fun t => failed_at s1 (group_of t) || holds_task_here_b s2 t) (tasks s1) &&
  forallb (fun t => failed_at s2 (group_of t) || holds_task_here_b s1 t) (tasks s2) &&
  matched group_alike_top_b (filter (fun h => negb (failed_above s1 (gid h))) (groups s1))
                            (filter (fun h => negb (failed_above s2 (gid h))) (groups s2)) &&
  same_list (filter (fun e => negb (failed_at s1 (fst (fst e)))) (awaiting s1))
            (filter (fun e => negb (failed_at s2 (fst (fst e)))) (awaiting s2)) &&
  same_list (filter (fun e => negb (failed_at s1 (fst e))) (choices s1)) (filter (fun e => negb (failed_at s2 (fst e))) (choices s2)) &&
  matched (fun e1 e2 => aside_alike_b s1 (up_of s1 (trial_of e1)) [] [] e1 e2)
          (filter (fun e => negb (failed_at s1 (trial_of e))) (aside s1))
          (filter (fun e => negb (failed_at s2 (trial_of e))) (aside s2)) && matched same (verdicts s1) (verdicts s2) &&
  conflicts_alike_b (conflicts s1) (conflicts s2) && conflicts_alike_b (conflicts s2) (conflicts s1) &&
  same (faulted s1) (faulted s2) && same (mode_of s1) (mode_of s2).

(* ------------------------------------------------------------ the states *)

Definition wf_clash_free_check (s : state) : verdict := check (wf_b s) (clash_free_b s).
Definition covered_refl_check (s : state) : verdict :=
  check (wf_b s && clash_free_b s) (forallb (covered_b s) (items_of s)).
(* What `covered_refl_given` adds to `covered_refl`'s premises: no group
   keeps a conflict. *)
Definition keeps_no_conflict_check (s : state) : verdict :=
  check (wf_b s) (forallb (fun h => match met_here h with [] => true | _ => false end) (groups s)).

(* ------------------------------------------------------------ the steps *)

(* The step of the task [t] at [i] of [s], on the information alone. *)
Definition on_items (I : list item) (t : task) : option state := step_task L (with_tasks (state_of I) [t]) 0 t.

(* Information and what is worked out of it once, as several checks read
   it: the state it holds, `well_formed` of that state with each of its
   tasks, and the end of each task's step on it, where it has one. *)
Record information := Information {
  info_items : list item;
  info_state : state;
  info_wf : task -> bool;
  info_steps : list (task * option state) }.
Definition inform (I : list item) : information :=
  let sI := state_of I in
  Information I sI (wf_with sI)
              (map (fun t => (t, option_map (step_ends L) (step_task L (with_tasks sI [t]) 0 t))) (tasks sI)).
(* `wf_items`, [inf] being the information of [s]'s items. *)
Definition wf_items_check (s : state) (inf : information) : verdict :=
  check (wf_b s) (forallb (info_wf inf) (tasks s)).

(* The end of the step of [t] on the information, where it has one. *)
Definition step_on (inf : information) (t : task) : option state :=
  match find (fun x => same (fst x) t) (info_steps inf) with
  | Some x => snd x
  | None => option_map (step_ends L) (on_items (info_items inf) t)
  end.

(* `local`, of the step of [t] of [s]: [e] the end of the state it steps
   to, as `labelled_steps` gives it. *)
Definition local_check (s : state) (inf : information) (t : task) (e : state) : verdict :=
  let its := info_items inf in
  check (running s && wf_b s)
        (match step_on inf t with
         | Some s'' => let its'' := items_of s'' in
                       forallb (fun j => member j its || member j its'') (items_of e)
         | None => false
         end).

(* `grows`. *)
Definition grows_check (s : state) (t : task) (e : state) : verdict :=
  check (running s && wf_b s && match faulted e with None => true | Some _ => false end)
        (let cov := covered_b e in forallb (fun j => same j (ITask t) || cov j) (items_of s)).

(* `wf_steps`, of any step. *)
Definition wf_steps_check (s s' : state) : verdict := check (running s && wf_b s) (wf_b s').

(* `ends_grow`, on [r], a step before its end, [e] its end: of each item
   [r] covers. *)
Definition ends_grow_check (r e : state) : verdict :=
  check (names_apart_b r)
        (let before := covered_b r in let after := covered_b e in
         forallb (fun j => negb (before j) || after j) (items_of r)).

(* `ends_read_groups`, of [r] and the state of its groups and conflicts
   alone. *)
Definition ends_read_groups_check (r e1 : state) : verdict :=
  let r2 := State [] (groups r) [] [] [] [] (conflicts r) None (mode_of r) in
  let e2 := step_ends L r2 in
  check true (same (groups e1) (groups e2) && same (conflicts e1) (conflicts e2) && same (tasks e1) (tasks r) &&
              same (awaiting e1) (awaiting r) && same (choices e1) (choices r) && same (aside e1) (aside r) &&
              same (verdicts e1) (verdicts r) && same (faulted e1) (faulted r)).

(* The meetings a state's tasks ask: a tell's hole and value, and a
   decision's, in the task's group, with whether its rule decided it. *)
Definition meetings_of (s : state) : list (list nat * value * value * bool) :=
  flat_map (fun t => match program t with
                     | Tell x v _ => [(group_of t, of_hole L x, v, false)]
                     | Decide x v _ => [(group_of t, of_hole L (decided_hole x), v, true)]
                     | _ => [] end) (tasks s).
Definition meet (s : state) (m : list nat * value * value * bool) : state :=
  let '(g, a, b, r) := m in equate L (meeting_depth L s a b) s g (Teller [] None) None r a b.

(* `meeting_grows`, of each item of [s] that [s] covers. *)
Definition meeting_grows_check (s : state) m : verdict :=
  let '(g, a, b, r) := m in
  check (names_apart_b s &&
         (negb r || match decided_side L (Equality a b [] true) with
                    | Some (x, _) => match decision_of L s g x with None => true | Some _ => false end
                    | None => true
                    end))
        (let before := covered_b s in let after := covered_b (meet s m) in
         forallb (fun j => negb (before j) || after j) (items_of s)).
(* `meeting_joins`, at the depth `equated` gives it. *)
Definition meeting_joins_check (s : state) m : verdict :=
  let '(g, a, b, _) := m in
  check (names_apart_b s && match find_group s g with Some _ => true | None => false end)
        (same_class (meet s m) g a b).
(* `meeting_reads_groups`, of [s] and the state of its groups alone. *)
Definition meeting_reads_groups_check (s : state) m : verdict :=
  let s2 := State [] (groups s) [] [] [] [] [] None (mode_of s) in
  let r1 := meet s m in
  let r2 := meet s2 m in
  let added := tasks r2 in
  check true (same (groups r1) (groups r2) && same (tasks r1) (added ++ tasks s) &&
              forallb (fun t => match joined_by t with Some _ => true | None => false end) added &&
              same (awaiting r1) (awaiting s) && same (choices r1) (choices s) && same (aside r1) (aside s) &&
              same (verdicts r1) (verdicts s) && same (conflicts r1) (conflicts s) && same (faulted r1) (faulted s)).

(* Of the step of each task the information [inf] holds, on it and on
   more, [J], where `rises`'s premises hold: [concl] of the more and the
   task. *)
Definition rises_with (inf : information) (J : list item) (concl : state -> task -> bool) : list (task * verdict) :=
  let I := info_items inf in
  let sI := info_state inf in
  let sJ := state_of J in
  let covJ := covered_b sJ in
  let wf_J := wf_with sJ in
  (* worked out once, where some task steps *)
  let premises := existsb stepped (info_steps inf) &&
                  forallb (fun j => is_task j ||
                                   match item_group j with
                                   | Some g => existsb (failed_at sJ) (chain sI g)
                                   | None => false
                                   end || covJ j) I &&
                  quiet_b sJ && one_head_each_b sJ in
  map (fun x => let t := fst x in
                (t, match snd x with
                    | Some _ =>
                        check (negb (failed_at sJ (group_of t)) && info_wf inf t && wf_J t && premises) (concl sJ t)
                    | None => PremiseFails
                    end)) (info_steps inf).
(* `rises`: the task steps on the more. *)
Definition rises_checks (inf : information) (J : list item) : list (task * verdict) :=
  rises_with inf J (fun sJ t => match step_task L (with_tasks sJ [t]) 0 t with Some _ => true | None => false end).
(* `chain_unfailed`, the premise the reads' `rises` take
   (../fixpoint/lemmas/Reads.v): no group on the less's chain of the
   task's group has failed in the more. *)
Definition chain_unfailed_checks (inf : information) (J : list item) : list (task * verdict) :=
  rises_with inf J (fun sJ t => forallb (fun x => negb (failed_at sJ x)) (chain (info_state inf) (group_of t))).

(* `covered_transitive`, from [s1] to [s2], of each item [js] holds that
   [s1] covers. *)
Definition covered_transitive_check (s1 s2 : state) (js : list item) : verdict :=
  check (wf_b s1 && wf_b s2 && clash_free_b s2 && below_but_tasks s1 s2)
        (let c1 := covered_b s1 in let c2 := covered_b s2 in forallb (fun j => is_task j || negb (c1 j) || c2 j) js).

(* ------------------------------------------------------------ the runs *)

(* Of a run [s0 :: H] that ends in [s]: [run] is [s0 :: H], [s] its last
   state, and [known] what is known derivable from [s0]. *)
Definition start_of (run : list state) (s : state) : state := hd s run.
Definition from_start (run : list state) (s : state) : bool :=
  let s0 := start_of run s in running s0 && wf_b s0.
Definition resting (run : list state) (s : state) : bool := from_start run s && at_rest_b s && fault_free_b s.

(* `start_kept`, of any state of a run. *)
Definition start_kept_check (run : list state) (s : state) : verdict :=
  check (from_start run s && match faulted s with None => true | Some _ => false end)
        (let cov := covered_b s in forallb (fun i => is_task i || cov i) (items_of (start_of run s))).

(* `run_covers`. *)
Definition run_covers_check (run : list state) (s : state) : verdict :=
  check (resting run s) (let cov := covered_b s in forallb (fun a => forallb (fun j => is_task j || cov j) (items_of a)) run).

(* `completeness`, of every item known derivable. *)
Definition completeness_check (run : list state) (known : list item) (s : state) : verdict :=
  check (resting run s) (forallb (covered_by_run_b run (groups_in known) s) known).

(* `closed`, of the step of each task of [a], a state reached from the
   run's start, on its items: they are derivable, and so is what the step
   adds, whose groups `inside_derivably` reads too. *)
Definition closed_checks (run : list state) (known : list item) (s : state) (inf : information) : list (task * verdict) :=
  let gk := groups_in known in
  let premises := existsb stepped (info_steps inf) && resting run s &&
                  forallb (covered_by_run_b run gk s) (info_items inf) in
  map (fun x => let t := fst x in
                (t, match snd x with
                    | Some e =>
                        check (info_wf inf t && premises)
                              (let added := items_of e in
                               let c := covered_by_run_b run (groups_in added ++ gk) s in c (IStepped t) && forallb c added)
                    | None => PremiseFails
                    end)) (info_steps inf).

(* `rest_is_frontier`, of each task of [s] and each state of the run that
   holds it, known reached from the start: where the task steps on that
   state's items, [IStepped t] is derivable. *)
Definition frontier_checks (run : list state) (s : state) : list (task * state * verdict) :=
  let premises := resting run s && one_head_each_b s in
  flat_map (fun t =>
    map (fun a => (t, a, check (negb (failed_at s (group_of t)) && premises)
                               (let sA := with_tasks (state_of (items_of a)) [t] in
                                negb (wf_b sA) || match step_task L sA 0 t with Some _ => false | None => true end)))
        (filter (fun a => member t (tasks a)) run))
    (tasks s).

(* `fixed_point_alike` and `propagation_ends_alike`, of two states at rest
   from one start. *)
Definition ends_alike_check (s0 s1 s2 : state) : verdict :=
  check (running s0 && wf_b s0 && at_rest_b s1 && at_rest_b s2 && fault_free_b s1 && fault_free_b s2 &&
         one_head_each_b s1 && one_head_each_b s2)
        (alike_b s1 s2).

(* `left_by_its_step`. [taken] is the steps the run took, each from its
   state, with the index and the task: the witness is looked for among
   them first, then among every step from every state of the run. *)
Definition left_by_its_step_check (run : list state) (taken : list (state * nat * task)) (s : state) : verdict :=
  let steps_to_run b i t := match step_task L b i t with Some b' => member (step_ends L b') run | None => false end in
  check (resting run s)
        (forallb (fun a => forallb (fun t =>
           member t (tasks s) || failed_at s (group_of t) ||
           existsb (fun e => let '(b, i, u) := e in
                             same u t && match nth_error (tasks b) i with Some v => same v t | None => false end &&
                             steps_to_run b i t) taken ||
           existsb (fun b => existsb (fun e => same (snd e) t && steps_to_run b (fst e) t) (indexed (tasks b))) run)
           (tasks a)) run).

(* `names_are_points`, of every task known derivable. *)
Definition names_are_points_check (run : list state) (known : list item) (s : state) : verdict :=
  check (resting run s)
        (forallb (fun i => match i with
                           | ITask t => forallb (fun u => negb (same_path (name u) (name t)) || failed_at s (group_of u) ||
                                                          holds_task_b s t) (tasks s)
                           | _ => true
                           end) known).

(* `ends_covered`, of [r], a step of the run before its end, and [e], its
   end. *)
Definition ends_covered_check (run : list state) (s r e : state) : verdict :=
  let cov := covered_b s in
  check (resting run s && wf_b s && running r && forallb cov (items_of r)) (forallb cov (items_of e)).

End Checks.

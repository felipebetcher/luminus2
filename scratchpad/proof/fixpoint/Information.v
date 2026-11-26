(* The end of propagation as a least fixed point, as LVars and Datalog are
   proved. The contract the lemmas of this directory are proved against.

   Information. What a state holds, as items (`items_of`): each group with
   its facts, its equalities, the holes it made, what was posted in it, its
   outcome, its freezes, its reads by head and its marks; each task at its
   point in its run; each attempt waiting, each choice, each verdict.

   The order (`covered`). A state holds an item where it holds the same, or
   more: a fact at least as high by its lattice, in the group's view; an
   equality by the closure of the group's view, and one its rule decided by
   the same decision; a hole made and an action posted by the view; a
   task as `holds_task` reads it (EngineStatements.v), an equation task by
   the two classes it joins, an action's run by the run around where the
   action is posted around; the pairs a tell met not
   at all; and everything inside a group that failed, a conflict being the
   top of the group's lattice. `below s s'`: everything [s] holds, [s']
   holds.

   The operator (`operator`). What every task's step adds, taken on a state
   built from the information given (`state_of`): Engine.v's own step, so
   the rules are written once. Every read is by threshold
   (`reads_are_thresholds`), and the language's equation is an
   equivalence read by the classes it joins (`equation_law`), so what a
   step adds rises with the information it is taken on.

   The least fixed point (`derivable`): what the start holds, closed under
   the operator. An item [IStepped t] says the task at [t] has a step on
   what is derivable; a task at [t] without one is at the frontier, where
   every run that rests leaves it.

   Soundness: every state a run reaches holds only what is derivable.
   Completeness: where no task can step, the state holds everything
   derivable, but the points a task has passed. With the two, every run
   that rests holds the fixed point, so two of them are alike. Each is
   split, by verb, in the files beside this one: what a step reads
   (`local`), that it keeps what the state held (`grows`), and that a state
   at rest is closed under it (`closed`). *)
From Stdlib Require Import List Arith Bool PeanoNat Relations.
From Proof Require Import Engine EngineStatements.
Import ListNotations.

(* ------------------------------------------------------------ items *)

Inductive item :=
  | IGroup (g up : list nat) (k : kind) (at_ : option place)
  | ITask (t : task)
  | IStepped (t : task)
  | IWaiter (w : waiter)
  | IChoice (c : chosen)
  | IVerdict (b : block) (r : result)
  | IFact (g : list nat) (f : fact) (v : told)
  | IEquality (g : list nat) (e : equality)
  | IMade (g : list nat) (x : hole)
  | IPosted (g : list nat) (a : act)
  | IMain (g : list nat) (o : outcome) (ends : list nat)
  | IFrozen (g : list nat) (x : target) (v : value)
  | IKept (g : list nat) (e : conflict * option subject)
  | IMark (g : list nat) (x : hole)
  | IGivenUp (g : list nat) (e : hole * conflict)
  | IForHole (g : list nat) (x : hole)
  | IAside (e : set_aside)
  | IConflict (c : conflict).

Definition group_items (h : group) : list item :=
  IGroup (gid h) (up h) (kind_of_group h) (opened_at h) ::
  map (fun e => IFact (gid h) (fst e) (snd e)) (facts h) ++
  map (IEquality (gid h)) (equations h) ++
  map (IMade (gid h)) (made h) ++
  map (IPosted (gid h)) (posted h) ++
  (match main h with Some o => [IMain (gid h) o (ends h)] | None => [] end) ++
  map (fun e => IFrozen (gid h) (fst e) (snd e)) (frozen h) ++
  map (IKept (gid h)) (met_here h) ++
  map (IMark (gid h)) (kept_makers h) ++
  map (IGivenUp (gid h)) (trials_given_up h) ++
  map (IForHole (gid h)) (match for_hole h with Some x => [x] | None => [] end).

Definition items_of (s : state) : list item :=
  flat_map group_items (groups s) ++ map ITask (tasks s) ++ map IWaiter (awaiting s) ++ map IChoice (choices s) ++
  map (fun e => IVerdict (fst e) (snd e)) (verdicts s) ++ map IAside (aside s) ++ map IConflict (conflicts s).

(* The group [g] the items [I] hold, its parts in the order they are listed. *)
Definition group_from (I : list item) (g up : list nat) (k : kind) (at_ : option place) : group :=
  let mine {A} (pick : item -> option A) := flat_map (fun i => match pick i with Some a => [a] | None => [] end) I in
  let main_end := mine (fun i => match i with IMain g' o e => if same_path g g' then Some (o, e) else None | _ => None end) in
  Group g up k at_
        (mine (fun i => match i with IFact g' f v => if same_path g g' then Some (f, v) else None | _ => None end))
        (mine (fun i => match i with IEquality g' e => if same_path g g' then Some e else None | _ => None end))
        (mine (fun i => match i with IMade g' x => if same_path g g' then Some x else None | _ => None end))
        (mine (fun i => match i with IPosted g' a => if same_path g g' then Some a else None | _ => None end))
        (option_map fst (hd_error main_end))
        (match hd_error main_end with Some (_, e) => e | None => [] end)
        (mine (fun i => match i with IFrozen g' x v => if same_path g g' then Some (x, v) else None | _ => None end))
        (mine (fun i => match i with IKept g' e => if same_path g g' then Some e else None | _ => None end))
        (mine (fun i => match i with IMark g' x => if same_path g g' then Some x else None | _ => None end))
        (mine (fun i => match i with IGivenUp g' e => if same_path g g' then Some e else None | _ => None end))
        (hd_error (mine (fun i => match i with IForHole g' x => if same_path g g' then Some x else None | _ => None end))).

(* The state the items [I] hold, running. *)
Definition state_of (I : list item) : state :=
  let all {A} (pick : item -> option A) := flat_map (fun i => match pick i with Some a => [a] | None => [] end) I in
  State (all (fun i => match i with ITask t => Some t | _ => None end))
        (all (fun i => match i with IGroup g up k a => Some (group_from I g up k a) | _ => None end))
        (all (fun i => match i with IWaiter w => Some w | _ => None end))
        (all (fun i => match i with IChoice c => Some c | _ => None end))
        (all (fun i => match i with IAside e => Some e | _ => None end))
        (all (fun i => match i with IVerdict b r => Some (b, r) | _ => None end))
        (all (fun i => match i with IConflict c => Some c | _ => None end))
        None Running.

Section Information.
Variable L : language.

(* ------------------------------------------------------------ what reached states keep *)

(* Well-formed (`well_formed`, Engine.v): every state a run reaches. *)
Definition wf (s : state) : Prop := well_formed L s = true.

(* No two groups share a name: the part of [wf] that what reads the groups
   alone needs. *)
Definition names_apart (s : state) : Prop := distinct_paths (map gid (groups s)) = true.
(* Each part of [wf], read alone. *)
Ltac wf_part := intros H; unfold wf, well_formed, well_formed_apart_from_tasks, well_formed_tasks in H; repeat rewrite andb_true_iff in H; tauto.
Lemma wf_groups_apart s : wf s -> groups_apart s = true. Proof. wf_part. Qed.
Lemma wf_ends_after_main s : wf s -> ends_after_main s = true. Proof. wf_part. Qed.
Lemma wf_opened_fresh s : wf s -> opened_fresh s = true. Proof. wf_part. Qed.
Lemma wf_root_without_cycle s : wf s -> root_without_cycle L s = true. Proof. wf_part. Qed.
Lemma wf_refuted_failed s : wf s -> refuted_failed L s = true. Proof. wf_part. Qed.
Lemma wf_parents_held s : wf s -> parents_held s = true. Proof. wf_part. Qed.
Lemma wf_chains_reach_root s : wf s -> chains_reach_root s = true. Proof. wf_part. Qed.
Lemma wf_tasks_in_groups s : wf s -> tasks_in_groups s = true. Proof. wf_part. Qed.
Lemma wf_tasks_apart s : wf s -> tasks_apart s = true. Proof. wf_part. Qed.
Lemma wf_waiters_apart s : wf s -> waiters_apart s = true. Proof. wf_part. Qed.
Lemma wf_choices_apart s : wf s -> choices_apart s = true. Proof. wf_part. Qed.
Lemma wf_root_held s : wf s -> root_held s = true. Proof. wf_part. Qed.
Lemma wf_rounds_standing s : wf s -> rounds_standing s = true. Proof. wf_part. Qed.
Lemma wf_facts_apart s : wf s -> facts_apart s = true. Proof. wf_part. Qed.
Lemma wf_decisions_name_holes s : wf s -> decisions_name_holes L s = true. Proof. wf_part. Qed.
Lemma wf_decisions_agree s : wf s -> decisions_agree L s = true. Proof. wf_part. Qed.
Lemma wf_views_bounded s : wf s -> views_bounded L s = true. Proof. wf_part. Qed.
Lemma wf_names_owned s : wf s -> names_owned s = true. Proof. wf_part. Qed.
Lemma wf_bodies_unanswered s : wf s -> bodies_unanswered s = true. Proof. wf_part. Qed.
Lemma wf_running_keeps_none s : wf s -> running_keeps_none s = true. Proof. wf_part. Qed.
Lemma wf_asides_held s : wf s -> asides_held s = true. Proof. wf_part. Qed.
Lemma wf_names_apart s : wf s -> names_apart s.
Proof. exact (wf_groups_apart s). Qed.

(* No clash outside a failed group: what the layers of a view hold of a
   fact has an upper bound, so their join, which `held` reads, is defined
   in any order (the join being associative). Three values that join two
   by two may have no join of all three; one bound rules that out.
   Quiet: that, and no conflict mark; the reads by threshold then rise
   with the information (as `grows` asks of `reads_are_thresholds`). *)
Definition clash_free (s : state) : Prop :=
  forall g f, failed_at s g = false ->
    exists w, forall x v, In x (chain s g) -> assoc fact_eqb (layer_facts s x) f = Some v -> join L f (holds v) w = Some w.
Definition quiet (s : state) : Prop := (forall g x, conflicting_in L s g x = false) /\ clash_free s.

(* ------------------------------------------------------------ the order *)

(* The group an item is of. *)
Definition item_group (i : item) : option (list nat) :=
  match i with
  | IGroup g _ _ _ | IFact g _ _ | IEquality g _ | IMade g _ | IPosted g _ | IMain g _ _
  | IFrozen g _ _ | IKept g _ | IMark g _ | IGivenUp g _ | IForHole g _ => Some g
  | ITask t | IStepped t => Some (group_of t)
  | IWaiter w => Some (group_of (snd w))
  | IChoice c => Some (fst c)
  | IVerdict _ _ | IAside _ | IConflict _ => None
  end.
(* Whether [s] holds the item [i], or more. *)
Definition covered (s : state) (i : item) : Prop :=
  (exists g, item_group i = Some g /\ failed_at s g = true) \/
  match i with
  (* an equality its rule decided: only by the same decision; any other by
     the closure *)
  | IEquality g e =>
      if by_rule e then match decided_side L e with
                        | Some (x, v) => decision_of L s g x = Some v
                        | None => same_class s g (one e) (other e) = true
                        end
      else same_class s g (one e) (other e) = true
  | IFact g f v => exists w, held L s g f = Some w /\ join L f (holds v) (holds w) = Some (holds w)
  | IPosted _ (Equated _ _) => True
  (* a hole made and an action posted, by the view: what is made or posted
     around a group, a step inside it does not make or post again *)
  | IMade g x => made_around s g x = true
  | IPosted g (Performed a) => posted_here s g (Performed a) = true
  | IStepped _ => True
  | ITask t => holds_task L s t
  | _ => In i (items_of s)
  end.

(* The information order on states. *)
Definition below (s s' : state) : Prop := forall i, In i (items_of s) -> covered s' i.

(* ------------------------------------------------------------ the operator and its fixed point *)

(* What every task the items [I] hold adds by its step, taken on the state
   they hold, and that it has a step. *)
Definition operator (I : list item) : list item :=
  I ++ flat_map (fun j => match j with
                          | ITask t => match step_task L (with_tasks (state_of I) [t]) 0 t with
                                       | Some s' => IStepped t :: items_of (step_ends L s')
                                       | None => []
                                       end
                          | _ => []
                          end) I.

Variable s0 : state.

(* The least fixed point of the operator above what [s0] holds, each step
   taken on well-formed information. *)
Inductive derivable : item -> Prop :=
  | from_start i : In i (items_of s0) -> derivable i
  | by_step (I : list item) (t : task) (s' : state) (i : item) :
      (forall j, In j I -> derivable j) -> In (ITask t) I -> wf (with_tasks (state_of I) [t]) ->
      step_task L (with_tasks (state_of I) [t]) 0 t = Some s' ->
      In i (IStepped t :: items_of (step_ends L s')) -> derivable i.

(* ------------------------------------------------------------ runs *)

(* A run of propagation from [s0] to [s], through the states [H]. *)
Inductive path : state -> list state -> state -> Prop :=
  | path_here s : path s [] s
  | path_step s s1 H s2 : propagation_step L s s1 -> path s1 H s2 -> path s (s1 :: H) s2.

(* No task can step. *)
Definition at_rest (s : state) : Prop :=
  forall i t, nth_error (tasks s) i = Some t -> step_task L s i t = None.

(* [g] is [x] or inside it, by the groups derivable: a group's parent
   never moves in propagation, so this is the chain of a group a run may
   never have opened. *)
Inductive inside_derivably : list nat -> list nat -> Prop :=
  | inside_here g : inside_derivably g g
  | inside_up g u k a x : derivable (IGroup g u k a) -> inside_derivably u x -> inside_derivably g x.

(* What a state a run rests in holds of an item: as [covered]; an item of
   a group inside one failed at rest, which a run that failed it first
   never opened; a task at a point the run passed, by its name, which no
   task of the end holds. *)
Definition covered_by_run (H : list state) (s : state) (i : item) : Prop :=
  covered s i \/
  (exists g x, item_group i = Some g /\ inside_derivably g x /\ failed_at s x = true) \/
  match i with
  | ITask t => exists a, In a (s0 :: H) /\ In t (tasks a) /\ ~ (exists u, In u (tasks s) /\ name u = name t)
  | _ => False
  end.

(* ------------------------------------------------------------ the statements, by verb *)

(* What a step of a task whose program [P] admits reads: the items of the
   state, and nothing of the other tasks; so what it adds is what the
   operator adds on what the state holds. *)
Definition local (P : prog -> Prop) : Prop :=
  forall s i t s', laws L -> mode_of s = Running -> wf s -> nth_error (tasks s) i = Some t -> P (program t) ->
    step_task L s i t = Some s' ->
    exists s'', step_task L (with_tasks (state_of (items_of s)) [t]) 0 t = Some s'' /\
      forall j, In j (items_of (step_ends L s')) -> In j (items_of s) \/ In j (items_of (step_ends L s'')).

(* A step keeps everything the state held but the task that stepped: what
   it told only rises. *)
Definition grows (P : prog -> Prop) : Prop :=
  forall s i t s', laws L -> mode_of s = Running -> wf s -> nth_error (tasks s) i = Some t -> P (program t) ->
    step_task L s i t = Some s' -> faulted (step_ends L s') = None ->
    forall j, In j (items_of s) -> j <> ITask t -> covered (step_ends L s') j.

(* A state a run rests in, which holds what the run derived before, holds
   what a step of such a task adds on any derivable information it holds. *)
Definition closed (P : prog -> Prop) : Prop :=
  forall H s I t s'', laws L -> mode_of s0 = Running -> wf s0 -> reached L s0 -> path s0 H s -> at_rest s -> fault_free L s ->
    (forall j, In j I -> derivable j) -> (forall j, In j I -> covered_by_run H s j) ->
    In (ITask t) I -> P (program t) -> wf (with_tasks (state_of I) [t]) ->
    step_task L (with_tasks (state_of I) [t]) 0 t = Some s'' ->
    forall j, In j (IStepped t :: items_of (step_ends L s'')) -> covered_by_run H s j.

(* Nothing on the less information's chain of the task's group has failed
   in the more. *)
Definition chain_unfailed (I J : list item) (t : task) : Prop :=
  forall x, In x (chain (state_of I) (group_of t)) -> failed_at (state_of J) x = false.

(* A step enabled on some information is enabled on more, where nothing
   on the less's chain of the task's group has failed in the more, both
   are well formed, the more is quiet and no class holds two heads: every
   read is by threshold. Both well formed, the chain of the task's group
   is the same in both: every group on it is in the less, and so in the
   more under the same parent. The more covers what the less holds but
   its tasks, which the step reads none of but its own, and what lies
   inside a group the more has failed, which no step outside reads.
   Without the chain unfailed, a parent the more has failed is not
   covered, nor what it holds, and the more may hold the group under
   another parent (`rises_at_least_fails`,
   fixpoint/lemmas/ReadsCounterexamples.v). *)
Definition rises (P : prog -> Prop) : Prop :=
  forall I J t s', laws L -> P (program t) ->
    (forall j, In j I -> (forall u, j <> ITask u) ->
       (forall g x, item_group j = Some g -> In x (chain (state_of I) g) -> failed_at (state_of J) x = false) ->
       covered (state_of J) j) ->
    chain_unfailed I J t ->
    wf (with_tasks (state_of I) [t]) -> wf (with_tasks (state_of J) [t]) -> quiet (state_of J) -> one_head_each L (state_of J) ->
    step_task L (with_tasks (state_of I) [t]) 0 t = Some s' ->
    exists s'', step_task L (with_tasks (state_of J) [t]) 0 t = Some s''.

(* ------------------------------------------------------------ the statements, assembled *)

(* Soundness: a run from [s0] holds only what is derivable. *)
Definition soundness : Prop :=
  forall s, laws L -> mode_of s0 = Running -> wf s0 -> propagates L s0 s -> forall i, In i (items_of s) -> derivable i.

(* What [s0] holds, every state of a run holds, but its tasks. *)
Definition start_kept : Prop :=
  forall H s, laws L -> mode_of s0 = Running -> wf s0 -> path s0 H s -> faulted s = None ->
    forall i, In i (items_of s0) -> (forall t, i <> ITask t) -> covered s i.

(* Completeness: a run that rests holds everything derivable, but the
   points a task passed. *)
Definition completeness : Prop :=
  forall H s, laws L -> mode_of s0 = Running -> wf s0 -> reached L s0 -> path s0 H s -> at_rest s -> fault_free L s ->
    forall i, derivable i -> covered_by_run H s i.

(* A task a resting run holds, outside a failed group, is at the frontier:
   it has no step on what is derivable. *)
Definition rest_is_frontier : Prop :=
  forall H s t, laws L -> mode_of s0 = Running -> wf s0 -> reached L s0 -> path s0 H s -> at_rest s -> fault_free L s -> one_head_each L s ->
    In t (tasks s) -> failed_at s (group_of t) = false -> ~ derivable (IStepped t).

(* Two runs that rest each hold exactly the fixed point, so they are alike. *)
Definition fixed_point_alike : Prop :=
  forall H1 s1 H2 s2, laws L -> mode_of s0 = Running -> wf s0 -> reached L s0 -> path s0 H1 s1 -> path s0 H2 s2 ->
    at_rest s1 -> at_rest s2 -> fault_free L s1 -> fault_free L s2 -> one_head_each L s1 -> one_head_each L s2 ->
    alike L s1 s2.

(* ------------------------------------------------------------ the lemmas `closed` rests on *)

(* The run: a state a run rests in covers what any state of the run held,
   but its tasks. *)
Definition run_covers : Prop :=
  forall H s a j, laws L -> mode_of s0 = Running -> wf s0 -> path s0 H s -> at_rest s -> fault_free L s ->
    In a (s0 :: H) -> In j (items_of a) -> (forall t, j <> ITask t) -> covered s j.

(* A well-formed running state with no clash outside a failed group
   covers what it holds: `held` falls back on a clash. Explaining, a class
   that met a conflict takes in decisions it does not meet, and covers
   none of them (`covered_refl_fails`,
   fixpoint/lemmas/CoveringCounterexamples.v). *)
Definition covered_refl : Prop :=
  forall s j, laws L -> wf s -> mode_of s = Running -> clash_free s -> In j (items_of s) -> covered s j.

(* Covering is transitive, between well-formed states, into one with no
   clash outside a failed group: then each group on a chain of the first
   is in the second under the same parent. Of what is not a task: a
   task is carried by `holds_task` where the tasks are covered too. *)
Definition covered_transitive : Prop :=
  forall s1 s2 j, laws L -> wf s1 -> wf s2 -> clash_free s2 ->
    (forall i, In i (items_of s1) -> (forall t, i <> ITask t) -> covered s2 i) ->
    covered s1 j -> (forall t, j <> ITask t) -> covered s2 j.

(* A task a state of a run holds and the end does not, outside a group
   failed at the end, left the run by its own step. *)
Definition left_by_its_step : Prop :=
  forall H s a t, laws L -> mode_of s0 = Running -> wf s0 -> reached L s0 -> path s0 H s -> at_rest s -> fault_free L s ->
    In a (s0 :: H) -> In t (tasks a) -> ~ In t (tasks s) -> failed_at s (group_of t) = false ->
    exists b i b', In b (s0 :: H) /\ nth_error (tasks b) i = Some t /\ step_task L b i t = Some b' /\
      In (step_ends L b') (s0 :: H).

(* A name is a point: from one start, a derivable task and a task a run
   rests with, of one name, outside a group failed at rest, are one task,
   as `holds_task` reads it. *)
Definition names_are_points : Prop :=
  forall H s t u, laws L -> mode_of s0 = Running -> wf s0 -> reached L s0 -> path s0 H s -> at_rest s -> fault_free L s ->
    derivable (ITask t) -> In u (tasks s) -> name u = name t -> failed_at s (group_of u) = false -> holds_task L s t.

(* The end of a step: a state a run rests in, well formed (so every group
   whose view holds a cycle has failed), that covers some items of a
   running state covers what `step_ends` adds to them. *)
Definition ends_covered : Prop :=
  forall H s r, laws L -> mode_of s0 = Running -> wf s0 -> path s0 H s -> at_rest s -> fault_free L s -> wf s ->
    mode_of r = Running ->
    (forall j, In j (items_of r) -> covered s j) -> forall j, In j (items_of (step_ends L r)) -> covered s j.

End Information.

(* ------------------------------------------------------------ well-formed, kept *)

(* The start is well formed, and every step of a run that is not
   explaining keeps it; an explaining run lists a conflict outside a
   trial and goes on, so a refuted group need not have failed. *)
Definition wf_start (L : language) : Prop :=
  forall m bs given, wf L (start L m bs given).
Definition wf_steps (L : language) : Prop :=
  forall s s', laws L -> mode_of s = Running -> wf L s -> step L s s' -> wf L s'.
(* So every state a running run reaches is. *)
Definition wf_reached (L : language) : Prop :=
  forall s, laws L -> reached L s -> mode_of s = Running -> wf L s.
(* A well-formed state has no clash outside a failed group: its views'
   values join (`views_bounded`), and the join is associative. *)
Definition wf_clash_free (L : language) : Prop :=
  forall s, laws L -> wf L s -> clash_free L s.

(* The information a well-formed state holds is well formed, with any one
   of its tasks: `state_of` gives its groups back as they were. *)
Definition wf_items (L : language) : Prop :=
  forall s t, wf L s -> mode_of s = Running -> In t (tasks s) -> wf L (with_tasks (state_of (items_of s)) [t]).

(* The end of propagation, from the fixed point at every start. *)
Definition ends_from_the_fixed_point (L : language) : Prop :=
  wf_reached L ->
  (forall s0, reached L s0 -> mode_of s0 = Running -> fixed_point_alike L s0) -> propagation_ends_alike L.

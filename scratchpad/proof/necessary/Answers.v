(* What a run must answer. The statements of EngineStatements.v say that
   every order ends alike; these say what the end is, from what a run
   means (../kernel-on-machine/engine.md, sections 7, 9 and 10):

   - `refusal_reaches_its_work`: a refusal returned to an action's run, a
     required answer's check or an equation's run is met where the run
     stands: it fails the attempt, or, explaining, is kept there, or the
     run faults. Nothing drops it.
   - `refused_exactly_where_its_work_refused`: a block that ends, in any
     end, is refused exactly where its own work, outside every attempt,
     returned a refusal (an action's, a required answer's, an equation's,
     its question's) or met a conflict, on the explaining run.
   - `answers_its_run`: a block that answers answers what its question's
     run returned, read through its store, and names no hole.
   - `root_holds_values_alone`: Root's layer holds facts alone, each a
     value with no source: the facts given, and those blocks that answered
     gave. So no block's explanation reads where another's work told.
   - `root_moves_only_by_an_answer`: Root's facts move only in a step that
     gives a block an answer. A block refused gives nothing.
   - `stuck_wakes_never`: a group a barrier refuses as stuck is one no
     other step can wake.
   - `undecided_only_on_each_other`: at an end, a block with no verdict
     waits, every task of it, on facts of blocks with no verdict either.
   - `roots_stand_in_its_work`: each root of a block's explanation stands
     at places of the block's own runs.

   The first is proved below. The others are of whole runs, or of every
   step function, and rest on the search (search/checks_answers.ml), which
   checks each on every step or every end it reaches, running and
   explaining; their counts are in ../NECESSARY.md. *)
From Stdlib Require Import List Bool Lia.
From Proof Require Import Engine EngineStatements fixpoint.lemmas.Foundations fixpoint.lemmas.Equate necessary.Explanation.
Import ListNotations.

Section Answers.
Variable L : language.

Definition is_refusal (r : result) : bool := match r with Ok _ => false | _ => true end.

(* A return of [t] that its frame does not pass to a rule: an action's
   refusal, a required answer answered otherwise, an equation refused. *)
Definition refused_return (t : task) : bool :=
  match program t, stack t with
  | Ret r, ActionOf _ :: _ | Ret r, EquationOf _ _ _ _ :: _ | Ret r, ChoiceOf _ :: _ => is_refusal r
  | Ret r, RequireOf q a :: _ => negb (agrees L q a r)
  | _, _ => false
  end.

(* The conflicts [g] keeps, explaining. *)
Definition kept_at (s : state) g : list (conflict * option subject) :=
  match find_group s g with Some h => met_here h | None => [] end.

Definition refusal_reaches_its_work : Prop :=
  forall s i t s', nth_error (tasks s) i = Some t -> refused_return t = true ->
    find_group s (attempt_of s (group_of t)) <> None ->
    step_task L s i t = Some s' ->
    faulted s' <> None \/ failed_at s' (attempt_of s (group_of t)) = true \/
    length (kept_at s (attempt_of s (group_of t))) < length (kept_at s' (attempt_of s (group_of t))).

(* The block whose own work [g] is: its try or its group is the attempt
   [g] is in. *)
Definition own_work (s : state) g : option block :=
  match kind_at s (attempt_of s g) with Try b | OfBlock b => Some b | _ => None end.
(* The task the explaining step takes, where it is a task's: the earliest
   name that can step (`explaining_step`). *)
Definition taken (s : state) (t : task) : Prop :=
  exists i r, nth_error (tasks s) i = Some t /\ step_task L s i t = Some r /\
    forall j u r', nth_error (tasks s) j = Some u -> step_task L s j u = Some r' -> earlier L (name u) (name t) = false.
(* [b]'s own work returns a refusal in [s], explaining: a task taken that
   returns one to an action, a required answer or an equation, or its
   question's run refused. *)
Definition refuses_here (s : state) (b : block) : Prop :=
  exists t, In t (tasks s) /\
    ((taken s t /\ refused_return t = true /\ own_work s (group_of t) = Some b) \/
     (works_for t = b /\ exists r rest, program t = Ret r /\ stack t = BlockOf b :: rest /\ is_refusal r = true)).

Definition refused_exactly_where_its_work_refused : Prop :=
  forall bs given e, laws L -> blocks_give_their_try L ->
    runs L (start L Explaining bs given) e -> at_end L e -> faulted e = None ->
    forall b r, In b bs ->
      (verdict_of e b = Some r \/
       exists s, runs L (start L Running bs given) s /\ at_end L s /\ faulted s = None /\ verdict_of s b = Some r) ->
      (is_refusal r = true <->
       (exists x, runs L (start L Explaining bs given) x /\ runs L x e /\ refuses_here x b) \/ kept_of e b <> []).

(* A value with no hole in it, down to the parts no head takes apart. *)
Fixpoint holds_no_hole (fuel : nat) (v : value) : bool :=
  match fuel, shape_of L v with
  | _, IsHole _ => false
  | S n, HeadOver _ ps => forallb (holds_no_hole n) ps
  | _, _ => true
  end.

Definition answers_its_run : Prop :=
  forall s s' b w, laws L -> reached L s -> step L s s' -> faulted s' = None ->
    verdict_of s b = None -> verdict_of s' b = Some (Ok w) ->
    holds_no_hole (S (depth L w)) w = true /\
    exists t v rest, In t (tasks s) /\ program t = Ret (Ok v) /\ stack t = BlockOf b :: rest /\
      w = value_settled L s (group_of t) v.

Definition root_holds_values_alone : Prop :=
  forall s h, laws L -> reached L s -> find_group s [] = Some h ->
    equations h = [] /\ made h = [] /\ posted h = [] /\ Forall (fun e => told_by (snd e) = []) (facts h).

Definition root_values (s : state) : list (fact * value) :=
  map (fun e => (fst e, holds (snd e))) (layer_facts s []).
Definition root_moves_only_by_an_answer : Prop :=
  forall s s', laws L -> reached L s -> step L s s' -> faulted s' = None ->
    root_values s <> root_values s' ->
    exists b v, verdict_of s b = None /\ verdict_of s' b = Some (Ok v).

(* A barrier's decision is to refuse the stuck groups inside it: no
   choice, no read at a barrier, no settled read of an open hole. *)
Definition refuses_stuck (s : state) g : Prop :=
  own_step L s g = None /\ ready_barrier L s g = true /\
  (forall c, In c (choices s) -> within s (fst c) g = false) /\
  (forall t, In t (tasks s) -> within s (group_of t) g = true -> reads_whole L s g t = None /\ reads_open L s g t = false).
Definition stuck_wakes_never : Prop :=
  forall s g d s2, laws L -> reached L s -> fault_free L s -> settled L s g = true -> refuses_stuck s g ->
    group_decision L s g = Some d -> step L s s2 -> s2 <> step_ends L d -> faulted s2 = None ->
    forall c, In c (stuck_inside s g) -> find_group s2 c <> None -> failed_at s2 c = false ->
    forall i t, nth_error (tasks s2) i = Some t -> within s2 (group_of t) c = true -> step_task L s2 i t = None.

Definition undecided_only_on_each_other : Prop :=
  forall m bs given s, laws L -> runs L (start L m bs given) s -> at_end L s -> faulted s = None ->
    forall b, In b bs -> verdict_of s b = None ->
      (exists t, In t (tasks s) /\ works_for t = b) /\
      forall t, In t (tasks s) -> works_for t = b ->
        waits_on L s t <> [] /\ forall x, In x (waits_on L s t) -> exists f, x = OnFact f /\ verdict_of s (owner L f) = None.

Definition roots_stand_in_its_work : Prop :=
  forall bs given e, laws L -> runs L (start L Explaining bs given) e -> at_end L e -> faulted e = None ->
    forall b c p, In c (roots_of L e b) -> In (Some p) (places_of (from_of c)) ->
      exists x t, runs L (start L Explaining bs given) x /\ runs L x e /\ In t (tasks x) /\ works_for t = b /\
                  run_place L t = Some p.

(* ------------------------------------------------------------ the proof of the first *)

(* A conflict met in [g] fails the attempt [g] is in, or is kept there. *)
Lemma met_conflict_meets s g c on : find_group s (attempt_of s g) <> None ->
  failed_at (met_conflict s g c on) (attempt_of s g) = true \/
  length (kept_at s (attempt_of s g)) < length (kept_at (met_conflict s g c on) (attempt_of s g)).
Proof.
  intros Hx. destruct (find_group s (attempt_of s g)) as [hh|] eqn:F; [|now destruct Hx].
  unfold met_conflict. destruct (explained s g); cbv zeta.
  - right. unfold kept_at. rewrite F. erewrite find_group_edit; [|exact F|intros k; reflexivity].
    rewrite same_path_refl. cbn. lia.
  - left. unfold failed_at. apply existsb_exists. exists (attempt_of s g). split.
    + apply chain_has.
    + erewrite find_group_edit; [|exact F|intros k; exact (proj1 (failed_by_keeps _ _ k))].
      destruct (failed_by_keeps (mode_of s) c hh) as (_ & _ & _ & _ & _ & _ & X). now rewrite same_path_refl.
Qed.

(* The tasks replaced, the groups are the same: so are the attempt and
   what it keeps. *)
Lemma attempt_of_groups s1 s2 g : groups s1 = groups s2 -> attempt_of s1 g = attempt_of s2 g.
Proof.
  intros H. unfold attempt_of. rewrite (chain_groups _ _ g H). f_equal. apply filter_ext. intros x.
  unfold is_round, kind_at, find_group. now rewrite H.
Qed.

Lemma met_conflict_replaced s i ts g c on : find_group s (attempt_of s g) <> None ->
  failed_at (met_conflict (replace s i ts) g c on) (attempt_of s g) = true \/
  length (kept_at s (attempt_of s g)) < length (kept_at (met_conflict (replace s i ts) g c on) (attempt_of s g)).
Proof.
  intros Hx. assert (A : attempt_of (replace s i ts) g = attempt_of s g) by (now apply attempt_of_groups).
  assert (K : kept_at (replace s i ts) (attempt_of s g) = kept_at s (attempt_of s g)) by reflexivity.
  assert (F : find_group (replace s i ts) (attempt_of s g) = find_group s (attempt_of s g)) by reflexivity.
  rewrite <- F, <- A in Hx. pose proof (met_conflict_meets (replace s i ts) g c on Hx) as M. now rewrite A, K in M.
Qed.

Theorem refusal_reaches_its_work_holds : refusal_reaches_its_work.
Proof.
  intros s i t s' _ Hr Hx Hs. unfold step_task in Hs. cbv zeta in Hs.
  destruct (waits_for_ever t); [discriminate|]. destruct (ready_choice L t); [discriminate|]. destruct (failed_at s (group_of t)); [discriminate|].
  unfold refused_return in Hr. destruct (program t) as [r| | | | | | | | | | | | | | |]; try discriminate.
  destruct (stack t) as [|fr rest] eqn:St; [discriminate|].
  assert (E : back_to L s i t r = s') by (destruct fr; congruence).
  subst s'. unfold back_to. rewrite St.
  destruct fr as [| | |q a|a b about kept|a| |a]; try discriminate.
  - apply Bool.negb_true_iff in Hr. rewrite Hr. right. now apply met_conflict_replaced.
  - destruct r as [v|d|]; [discriminate| |]; (destruct about as [x|]; [left; cbn; discriminate|right; now apply met_conflict_replaced]).
  - destruct r as [v|d|]; [discriminate| |]; right; now apply met_conflict_replaced.
  - destruct r as [v|d|]; [discriminate| |]; right; now apply met_conflict_replaced.
Qed.

End Answers.

(* What the engine of Engine.v must be proved to do, by layer. Each is a
   proposition, none proved: each becomes `Theorem name : name.` once it
   is. README.md says which are worth a proof and which the search
   carries as a stated assumption.

   Layer 1: propagation. Every read answers what stays true as the store
   grows, and propagation reaches one state in every order.
   Layer 2: barriers. A decision is a function of the stable state, and a
   whole run ends alike in every order, by induction over barriers. The
   imitation is canonical, and equating against it gives the closure that
   equating every pair gives (Necessity.v).
   Layer 3: trials. A trial holds its frame, ends alike in every order,
   and gives the frame back as it was where it fails.
   Layer 4: the explanation. Its roots, and so the error, are the same in
   every order.

   Ending is an assumption, as in Wakes.v: each fact improves finitely
   often, each round's answer rises finitely often, and a run reaches
   finitely many questions, actions, holes and values. *)
From Stdlib Require Import List Arith Bool PeanoNat Permutation Relations.
From Proof Require Import Engine.
Import ListNotations.

Section Statements.
Variable L : language.

(* ------------------------------------------------------------ runs *)

Definition step (s s' : state) : Prop := In s' (steps L s).
Definition runs := clos_refl_trans state step.
Definition reached (s : state) : Prop := exists m bs given, runs (start L m bs given) s.
Definition at_end (s : state) : Prop := steps L s = [].
Definition fault_free (s : state) : Prop := faulted s = None /\ fault_now L s = None.

Definition propagation_step (s s' : state) : Prop :=
  fault_free s /\ In s' (map (step_ends L) (propagation_steps L s)).
Definition decision_step (s s' : state) : Prop :=
  fault_free s /\ In s' (map (step_ends L) (decision_steps L s)).
Definition propagates := clos_refl_trans state propagation_step.

(* ------------------------------------------------------------ alike *)

Definition same_set {A} (a b : list A) := incl a b /\ incl b a.
Definition option_rel {A} (R : A -> A -> Prop) (a b : option A) : Prop :=
  match a, b with Some x, Some y => R x y | None, None => True | _, _ => False end.
Definition alike_lists {A} (R : A -> A -> Prop) (a b : list A) : Prop :=
  exists b', Permutation b b' /\ Forall2 R a b'.

Definition told_alike (a b : told) : Prop := holds a = holds b /\ same_set (told_by a) (told_by b).
Definition task_alike (t u : task) : Prop :=
  program t = program u /\ stack t = stack u /\ asked t = asked u /\ group_of t = group_of u /\
  name t = name u /\ works_for t = works_for u /\ origin_of t = origin_of u /\ same_set (depends t) (depends u).
Definition group_alike (h k : group) : Prop :=
  gid h = gid k /\ up h = up k /\ kind_of_group h = kind_of_group k /\ opened_at h = opened_at k /\
  (forall f, option_rel told_alike (assoc fact_eqb (facts h) f) (assoc fact_eqb (facts k) f)) /\
  same_set (kept_makers h) (kept_makers k) /\ main h = main k /\ ends h = ends k /\
  same_set (frozen h) (frozen k) /\
  (* the actions it posted, each of which it runs; which equations it met,
     no read sees *)
  same_set (filter (fun a => match a with Performed _ => true | Equated _ _ => false end) (posted h))
           (filter (fun a => match a with Performed _ => true | Equated _ _ => false end) (posted k)).
(* What a group's view holds of what is told and made: its classes, where
   each comes from, the conflicts it keeps, its decisions and the holes
   made on its chain. A layer's own share follows the order (a tell or a
   hole the view around already holds adds nothing to the layer), the view
   does not. Which pairs a tell met no read sees. *)
(* A conflict a group keeps, as its view reads it: what it met, a class
   by any of its values, and each source, whichever entry holds it. *)
Definition kept_in (s : state) (g : list nat) (w : met) (x : option subject) (src : option source) : Prop :=
  exists from y, (match find_group s g with Some h => In (Conflict w from, y) (met_here h) | None => False end) /\
    match x, y with Some a, Some b => same_subject s g a b = true | None, None => True | _, _ => False end /\
    match src with Some u => In u from | None => True end.
Definition views_alike (s1 s2 : state) (g : list nat) : Prop :=
  (forall v w, In w (class_of s1 g v) <-> In w (class_of s2 g v)) /\
  (* where each class comes from, every equation of it told *)
  (forall v src, In src (subject_sources L s1 g (OfValue v)) <-> In src (subject_sources L s2 g (OfValue v))) /\
  (forall w x src, kept_in s1 g w x src <-> kept_in s2 g w x src) /\
  (forall x, decision_of L s1 g x = decision_of L s2 g x) /\
  (forall x, made_around s1 g x = made_around s2 g x).
(* The two values an equation task joins. *)
Definition joined_by (t : task) : option (value * value) :=
  equation_run (stack t).

(* Two members of an equation one as the law reads them
   (`equation_law`): two values by their class, a hole only as itself, an
   equation with a hole member being that hole told the other side. *)
Definition same_member (s : state) g (a a' : value) : bool :=
  if is_value L a && is_value L a' then same_class s g a a' else value_eqb a a'.
(* Whether [s] holds the task [t] now: an equation task by a task of its
   group joining the same two members, either way round, whichever values
   of a class a meeting handed each, which no read sees; any other task as
   a task alike. `alike` reads a task so: an equation's run writes into its
   own group's layer when it accepts, so a state that holds its two
   classes one by other means holds other work. *)
Definition holds_task_here (s : state) (t : task) : Prop :=
  match joined_by t with
  | Some (a, b) =>
      let g := group_of t in
      exists t' a' b', In t' (tasks s) /\ joined_by t' = Some (a', b') /\ group_of t' = g /\
        ((same_member s g a a' && same_member s g b b') || (same_member s g a b' && same_member s g b a')) = true
  | None => exists u, In u (tasks s) /\ task_alike t u
  end.
(* Whether [s] holds the task [t], or more: held now, or an equation task
   whose two classes [s] holds one, which is what it runs for. The
   information order (fixpoint/Information.v) reads a task so: a run that
   accepted is covered by what it joined. *)
Definition holds_task (s : state) (t : task) : Prop :=
  match joined_by t with
  | Some (a, b) => same_class s (group_of t) a b = true \/ holds_task_here s t
  | None => holds_task_here s t
  end.

(* A failed group is the top of its lattice: of it, its name, place, kind
   and failure; nothing inside it is read. *)
Definition group_alike_top (h k : group) : Prop :=
  match main h with
  | Some Failed => gid h = gid k /\ up h = up k /\ kind_of_group h = kind_of_group k /\ main h = main k
  | _ => group_alike h k
  end.
(* The equations a group [k] a trial set aside reads once given back
   (`given_back`): its own layer and those of the groups set aside around
   it ([gs]), then the view of the trial's frame [c] in [s]. *)
Fixpoint aside_store (fuel : nat) (s : state) (c : list nat) (gs : list group) (k : list nat) : list equality :=
  match fuel with
  | 0 => store_at s c
  | S n => match find (fun h => same_path (gid h) k) gs with
           | Some h => equations h ++ aside_store n s c gs (up h)
           | None => store_at s c
           end
  end.
(* A group set aside, as a trial gives it back: what `group_alike` reads,
   its holes made and conflicts kept as sets, and its classes as its layer
   and those set aside around it make them over the view of the trial's
   frame in [s]. Which layer holds an equation follows the order, as it
   does in a view; the classes do not. *)
Definition kept_aside_alike (s : state) (c : list nat) (gs1 gs2 : list group) (h k : group) : Prop :=
  group_alike h k /\ same_set (made h) (made k) /\ same_set (met_here h) (met_here k) /\
  forall v w, In w (class_in (aside_store (S (length gs1)) s c gs1 (gid h)) v) <->
              In w (class_in (aside_store (S (length gs2)) s c gs2 (gid k)) v).
(* A waiter set aside: its group and continuation, and its task alike. *)
Definition waiter_alike (e f : waiter) : Prop := fst e = fst f /\ task_alike (snd e) (snd f).
(* What a trial set aside, read as the state's own is: its lists as
   multisets, each task, waiter and group alike, its groups by what they
   give back over the view of the trial's frame [c] in [s], [o1] and [o2]
   the groups set aside around them. *)
Inductive saved_alike (s : state) (c : list nat) : list group -> list group -> saved -> saved -> Prop :=
  | saved_alike_lists o1 o2 ts gs ws cs xs ts' gs' ws' cs' xs' :
      alike_lists task_alike ts ts' -> alike_lists (kept_aside_alike s c (gs ++ o1) (gs' ++ o2)) gs gs' ->
      alike_lists waiter_alike ws ws' -> Permutation cs cs' ->
      (exists ys, Permutation xs' ys /\ Forall2 (aside_alike s c (gs ++ o1) (gs' ++ o2)) xs ys) ->
      saved_alike s c o1 o2 (Saved ts gs ws cs xs) (Saved ts' gs' ws' cs' xs')
with aside_alike (s : state) (c : list nat) : list group -> list group -> set_aside -> set_aside -> Prop :=
  | aside_alike_same o1 o2 n w w' : saved_alike s c o1 o2 w w' -> aside_alike s c o1 o2 (Aside n w) (Aside n w').
(* Two copies set aside alike, of a trial that has not failed, read over
   the first state's view of the trial's frame, which `alike` holds alike
   in the second. *)
Definition asides_alike (s1 s2 : state) : Prop :=
  alike_lists (fun e1 e2 => aside_alike s1 (up_of s1 (trial_of e1)) [] [] e1 e2)
              (filter (fun e => negb (failed_at s1 (trial_of e))) (aside s1))
              (filter (fun e => negb (failed_at s2 (trial_of e))) (aside s2)).
(* Two states alike: the same parts outside a failed group; tasks each held
   by the other; the groups as a multiset, and the view of each by what it
   holds, not by which layer holds it; waiters and choices as sets, no two
   of them sharing a group in a well-formed state; and where something
   came from read as a set. *)
Definition alike (s1 s2 : state) : Prop :=
  (forall t, In t (tasks s1) -> failed_at s1 (group_of t) = false -> holds_task_here s2 t) /\
  (forall t, In t (tasks s2) -> failed_at s2 (group_of t) = false -> holds_task_here s1 t) /\
  alike_lists group_alike_top (filter (fun h => negb (failed_above s1 (gid h))) (groups s1))
                              (filter (fun h => negb (failed_above s2 (gid h))) (groups s2)) /\
  (forall h, In h (groups s1) -> failed_at s1 (gid h) = false -> views_alike s1 s2 (gid h)) /\
  same_set (filter (fun e => negb (failed_at s1 (fst (fst e)))) (awaiting s1))
           (filter (fun e => negb (failed_at s2 (fst (fst e)))) (awaiting s2)) /\
  same_set (filter (fun e => negb (failed_at s1 (fst e))) (choices s1)) (filter (fun e => negb (failed_at s2 (fst e))) (choices s2)) /\
  asides_alike s1 s2 /\ Permutation (verdicts s1) (verdicts s2) /\
  (forall c, In c (conflicts s1) -> exists d, In d (conflicts s2) /\ what_of c = what_of d /\ same_set (from_of c) (from_of d)) /\
  (forall d, In d (conflicts s2) -> exists c, In c (conflicts s1) /\ what_of c = what_of d /\ same_set (from_of c) (from_of d)) /\
  faulted s1 = faulted s2 /\ mode_of s1 = mode_of s2.

(* What a run is for: each block's verdict, and what Root holds. *)
Definition verdict_of (s : state) (b : block) : option result := assoc block_eqb (verdicts s) b.
Definition observed_alike (s1 s2 : state) : Prop :=
  (forall b, verdict_of s1 b = verdict_of s2 b) /\
  (forall x, settled_value L s1 [] x = settled_value L s2 [] x) /\
  (forall f, option_map holds (held L s1 [] f) = option_map holds (held L s2 [] f)).

(* Alike inside group [c]: what is inside it, and the choices posted
   there. *)
Definition alike_inside (c : list nat) (s1 s2 : state) : Prop :=
  alike_lists task_alike (filter (fun t => within s1 (group_of t) c) (tasks s1))
                         (filter (fun t => within s2 (group_of t) c) (tasks s2)) /\
  alike_lists group_alike (filter (fun h => within s1 (gid h) c) (groups s1))
                          (filter (fun h => within s2 (gid h) c) (groups s2)) /\
  Permutation (filter (fun e => within s1 (fst e) c) (choices s1)) (filter (fun e => within s2 (fst e) c) (choices s2)).

(* ------------------------------------------------------------ what is assumed for ending *)

(* Wakes.v's assumption, `every_order_ends`: each fact's join rises
   finitely often. *)
Definition improves_finitely : Prop :=
  forall f, well_founded (fun b a => join L f a b = Some b /\ a <> b).
(* The same of each round's answer. *)
Definition rounds_rise_finitely : Prop :=
  forall q, well_founded (fun b a => answer_join L q a b = Some b /\ a <> b).
(* A run reaches finitely many questions, actions, holes and values. *)
Definition finitely_many (s0 : state) : Prop :=
  exists (qs : list question) (acts : list action) (hs : list hole),
    forall s, runs s0 s ->
      (forall t e, In t (tasks s) -> In e (asked t) -> In (fst e) qs) /\
      (forall h a, In h (groups s) -> In (Performed a) (posted h) -> In a acts) /\
      (forall h x, In h (groups s) -> In x (made h) -> In x hs).

(* ------------------------------------------------------------ layer 1: propagation *)

(* What every read sees grows: the groups keep their chains, each fact
   is seen at least as high, each class keeps its head or gains a second
   (a fault), each decided hole keeps its value, and no block that left
   comes back. *)
Definition grows (s s2 : state) : Prop :=
  (forall g, find_group s g <> None -> chain s g = chain s2 g) /\
  (forall g x, conflicting_in L s g x = false /\ conflicting_in L s2 g x = false) /\
  (forall b, gone s b = true -> gone s2 b = true) /\
  (forall t f w, seen L s t f = Some w ->
     exists w2, seen L s2 t f = Some w2 /\ join L f (holds w) (holds w2) = Some (holds w2)) /\
  (forall g x h, class_head L s g x = Some h -> class_head L s2 g x = Some h \/ 1 < length (heads_of L s2 g x)) /\
  (forall g x w, decision_of L s g x = Some w -> decision_of L s2 g x = Some w).

(* Every read a rule can make by threshold answers what stays true as the
   store grows: the same program to go on with; but a read of a head
   where the class has come to hold a second head, which the tell that
   joined them meets as unequal (`equation_task`). *)
Definition reads_are_thresholds : Prop :=
  forall s s2 t p from, laws L -> grows s s2 -> read L s t = Some (p, from) ->
    (exists from2, read L s2 t = Some (p, from2)) \/
    (exists x k, program t = HeadOf x k /\ 1 < length (heads_of L s2 (group_of t) x)).

(* The reads of an absence are a barrier's alone: a task steps on one
   only where a barrier of its chain froze what it reads. *)
Definition barrier_reads_wait_for_a_barrier : Prop :=
  forall s i t, (exists x k, program t = SettledValue x k) \/ (exists f k, program t = WholeValue f k) ->
    step_task L s i t <> None -> exists x, barrier_target (program t) = Some x /\ frozen_at s (group_of t) x <> None.

(* Wherever a group holds a freeze that its view no longer reads, the
   state holds a fault: no step goes on past a frozen value moved. A
   value that met a conflict, explaining, is the top of its class or
   fact, which a read waits on for ever: its moving is no fault. That a
   group keeps what it froze, but where a trial around it fails, is the
   barriers' (layer 2). *)
Definition frozen_stays : Prop :=
  forall s h x v, In h (groups s) -> In (x, v) (frozen h) -> conflicting_in L s (gid h) x = false ->
    frozen_now L s (gid h) x <> Some v -> fault_now L s <> None.

(* A step is taken alike from alike states. *)
(* Running: the explanation takes one order, by names, and is no run
   the search merges. *)
(* `holds_task_here` reads an equation task by the classes it joins, so a
   run partway is alike one not begun, and the step that accepts it is
   matched by the other's run to its end: a step is matched by a run,
   which may be none. The other state is reached too: `alike` holds tasks
   as a set, and a state no run reaches may hold a task twice, each copy
   of which opens a round of one name (necessary/AlikeTaskSteps.v). *)
Definition alike_steps_alike : Prop :=
  forall s1 s2 s1', laws L -> reached s1 -> reached s2 -> mode_of s1 = Running -> alike s1 s2 -> step s1 s1' ->
    exists s2', runs s2 s2' /\ alike s1' s2'.

(* No class a view of [s] holds has two heads, but in a failed group. A
   state a step reaches holds two only where the tell that joined them
   met them as unequal: in a failed group, in a class that met the
   conflict explaining, or at a hole two makers side by side met, whose
   equation still runs. *)
Definition one_head_each (s : state) : Prop := forall g x, failed_at s g = false -> length (heads_of L s g x) <= 1.

(* Propagation reaches one state in every order. *)
Definition propagation_ends_alike : Prop :=
  forall s s1 s2, laws L -> reached s -> mode_of s = Running ->
    propagates s s1 -> (forall s', ~ propagation_step s1 s') -> fault_free s1 -> one_head_each s1 ->
    propagates s s2 -> (forall s', ~ propagation_step s2 s') -> fault_free s2 -> one_head_each s2 ->
    alike s1 s2.

(* ------------------------------------------------------------ layer 2: barriers *)

(* A barrier's decision is a function of its stable state: alike states
   take alike decisions. *)
Definition decision_reads_the_stable_state : Prop :=
  forall s1 s2 g, laws L -> reached s1 -> reached s2 -> alike s1 s2 ->
    settled L s1 g = true -> ready_barrier L s1 g = true ->
    settled L s2 g = true /\ ready_barrier L s2 g = true /\
    option_rel alike (barrier_step L s1 g) (barrier_step L s2 g).

(* A decision ready at [g] stays ready, and the same, whatever else
   steps: nothing outside a settled barrier moves what it reads. With
   propagation ending alike this is the step of the induction over
   barriers. *)
Definition decision_waits_for_no_one : Prop :=
  forall s s1 s2 g, laws L -> reached s -> mode_of s = Running ->
    settled L s g = true -> ready_barrier L s g = true ->
    (exists d, barrier_step L s g = Some d /\ s1 = step_ends L d) ->
    step s s2 -> s2 <> s1 -> fault_free s1 -> fault_free s2 ->
    exists s3 s4, step s1 s3 /\ step s2 s4 /\ alike s3 s4.

(* Every two steps meet again, where neither faults: local confluence. *)
Definition steps_diamond : Prop :=
  forall s s1 s2, laws L -> reached s -> mode_of s = Running ->
    step s s1 -> step s s2 -> fault_free s1 -> fault_free s2 ->
    alike s1 s2 \/ exists s3 s4, step s1 s3 /\ step s2 s4 /\ alike s3 s4.

(* Two runs that end without a fault end alike. *)
Definition every_order_ends_alike : Prop :=
  forall bs given s1 s2, laws L ->
    runs (start L Running bs given) s1 -> at_end s1 -> faulted s1 = None ->
    runs (start L Running bs given) s2 -> at_end s2 -> faulted s2 = None ->
    observed_alike s1 s2.

(* Every run ends, under the assumptions above. *)
Definition every_order_ends : Prop :=
  forall m bs given, laws L -> improves_finitely -> rounds_rise_finitely -> finitely_many (start L m bs given) ->
    Acc (fun b a => step a b) (start L m bs given).

(* A read of a hole's head answers the hole's own imitation at its
   class's head: a function of the hole and the head alone. *)
Definition head_is_the_imitation : Prop :=
  forall s t x k p from, program t = HeadOf x k -> read L s t = Some (p, from) ->
    exists h n, class_head L s (group_of t) x = Some (h, n) /\ p = k (imitation L x h n).

(* Every value of [v]'s class in [g]'s view with a head has a head of the
   key [k] over [n] parts. *)
Definition one_shape (s : state) (g : list nat) (v : value) (k : head) (n : nat) : Prop :=
  forall u h' us, In u (class_of s g v) -> shape_of L u = HeadOver h' us -> head_key L h' = k /\ length us = n.

(* Two values of one key in one class have their parts in one class,
   part by part, wherever no equation of the language runs: so a read may
   go through any value of the head, the canonical member among them. Of
   a view that has not failed, of a class that met no conflict and whose
   values with a head have one head over one number of parts: a class
   that met a conflict, and explaining a group that failed, take in what
   is told of them and meet it no more, and a read by head reads a class
   of one head (`one_head_parts_one`, necessary/Classes.v). *)
Definition one_head_parts_one : Prop :=
  forall s g v w h h' ps qs i p q, laws L -> reached s ->
    (forall t, In t (tasks s) -> in_equation (stack t) = false) ->
    failed_at s g = false -> marked s g (OfValue v) = false -> one_shape s g v (head_key L h) (length ps) ->
    same_class s g v w = true -> shape_of L v = HeadOver h ps -> shape_of L w = HeadOver h' qs ->
    nth_error ps i = Some p -> nth_error qs i = Some q ->
    same_class s g p q = true.

(* What a read of a hole sees is a function of the closure alone: two
   views that hold the same classes read the same head and settle at the
   same value, whichever equations made them. *)
Definition reads_see_the_closure : Prop :=
  forall s1 s2 g x, laws L ->
    (forall v w, In w (class_of s1 g v) <-> In w (class_of s2 g v)) ->
    class_head L s1 g x = class_head L s2 g x /\ settled_value L s1 g x = settled_value L s2 g x.

(* A class with an imitation settles at it, read through: the settled
   value does not depend on which value was told first. *)
Definition settled_through_the_imitation : Prop :=
  forall s g x h n, laws L -> reached s -> class_head L s g x = Some (h, n) ->
    exists parts, settled_value L s g x = Some (rebuild L h parts) /\ length parts = n.

(* ------------------------------------------------------------ layer 3: trials *)

(* The run at [i] of the choice [a], ready to write, and its trial
   opened: the trial is named [advance (name t)]. *)
Definition ready_at (s : state) (i : nat) (t : task) (a : action) : Prop :=
  nth_error (tasks s) i = Some t /\ ready_choice L t = true /\ choice_run (stack t) = Some a.
Definition opened (s : state) (i : nat) (t : task) (a : action) : state := open_trial L s i t a.
(* The trial [n] ends at the step from [s] to [r]. *)
Definition trial_ends (n : list nat) (s r : state) : Prop :=
  step s r /\ find_group s n <> None /\ find_group r n = None.

(* While a trial is open, nothing of its frame steps beside it: every
   group of the frame outside the trial stays as it is. *)
Definition trial_holds_its_frame : Prop :=
  forall s s' n a, laws L -> reached s -> kind_at s n = Trial a -> step s s' -> kind_at s' n = Trial a ->
    forall g, within s g (up_of s n) = true -> within s g n = false -> find_group s' g = find_group s g.

(* A trial given up leaves its frame as it was before it opened; a trial
   kept leaves it its layer joined. *)
Definition trial_given_back_or_kept : Prop :=
  forall s i t a s' r, laws L -> reached s -> ready_at s i t a ->
    runs (opened s i t a) s' -> trial_ends (advance (name t)) s' r -> fault_free r ->
    alike_inside (group_of t) r (replace s i []) \/
    exists v, alike_inside (group_of t) r (step_ends L (keep L s' (advance (name t)) v)).

(* A trial ends alike in every order. *)
Definition trial_ends_alike : Prop :=
  forall s i t a s1 s2 r1 r2, laws L -> reached s -> ready_at s i t a ->
    runs (opened s i t a) s1 -> trial_ends (advance (name t)) s1 r1 -> fault_free r1 ->
    runs (opened s i t a) s2 -> trial_ends (advance (name t)) s2 r2 -> fault_free r2 ->
    alike_inside (group_of t) r1 r2.

(* A trial that holds to the end and wrote something is kept only once
   no choice is left inside it, posted, running or a frame's stage: a later
   choice with no answer fails it, and its opener tries the next
   candidate. A trial that wrote nothing holds nothing: no later failure
   rests on it. *)
Definition holds_to_end_kept_last : Prop :=
  forall s n a v h, reached s -> kind_at s n = Trial a -> holds_to_end L a = true ->
    find_group s n = Some h -> wrote h = true ->
    In (step_ends L (keep L s n v)) (steps L s) ->
    (forall e, In e (choices s) -> within s (fst e) n = false) /\
    (forall t, In t (tasks s) -> is_choice_run t || reads_until t = true -> within s (group_of t) n = false).

(* A barrier with a read of a class that holds a value inside it answers
   that read before it takes a choice: the program's own values are read
   before a choice may add to them. *)
Definition reads_of_a_value_first : Prop :=
  forall s g s', laws L -> reached s -> barrier_step L s g = Some s' -> reads_first L s g = true ->
    choices s' = choices s.

(* A barrier answers a frame "not known" only in its turn: no read of a
   value is left to answer inside it, and no choice before the frame's
   action is left posted there. So a frame's stage comes in the barrier's
   one order, the same in every order of the steps. *)
Definition frames_cut_in_order : Prop :=
  forall s g i t a s', laws L -> reached s -> nth_error (tasks s) i = Some t -> within s (group_of t) g = true ->
    staged L t = Some a -> barrier_step L s g = Some s' -> cut s i a = Some s' ->
    reads_first L s g = false /\
    (forall e, In e (choices s) -> within s (fst e) g = true -> choice_before L (snd e) a = false).

(* A trial is kept only once its barrier has no read of a value left to
   answer, so what those reads meet is met in the trial and gives it
   back. *)
Definition trial_kept_after_its_reads : Prop :=
  forall s n a v, laws L -> reached s -> kind_at s n = Trial a -> own_step L s n = Some (keep L s n v) ->
    reads_first L s n = false.

(* A trial of a choice held to the end names no hole for its cause: the
   language passes over a candidate given up, so neither the trial nor
   what it hands up is a root a stuck read rests on (`cause_hole`). *)
Definition held_trial_leaves_no_cause : Prop :=
  forall s h a, laws L -> reached s -> In h (groups s) -> kind_of_group h = Trial a ->
    holds_to_end L a = true -> for_hole h = None.

(* ------------------------------------------------------------ layer 4: the explanation *)

Definition places_of (l : list source) : list (option place) :=
  flat_map (fun x => match x with FromRun p => [p] | _ => [] end) l.
Definition rests_on_a_conflict (l : list source) : bool :=
  existsb (fun x => match x with AfterConflict _ => true | _ => false end) l.
(* A root: a conflict that rests on no other. *)
Definition is_root (c : conflict) : bool := negb (rests_on_a_conflict (from_of c)).
(* The explanation read through the store (`explanation`, Engine.v). *)
Definition roots (s : state) : list conflict := filter is_root (explanation L s).
Definition first_place (c : conflict) : option place :=
  match least placed_lt (places_of (from_of c)) with Some p => p | None => None end.
(* The roots at the least first place: the first of the definition's
   errors, by the order by structure of what met. A definition says every
   root, each at its place, in the order of the source
   (`language/errors.md`); the set of them is the same in every order by
   `roots_order_free`. *)
Definition least_roots (s : state) : list conflict :=
  match least (fun a b => placed_lt (first_place a) (first_place b)) (roots s) with
  | Some c => filter (fun d => placed_eqb (first_place d) (first_place c)) (roots s)
  | None => []
  end.
Definition conflict_alike (c d : conflict) : Prop :=
  what_of c = what_of d /\ same_set (places_of (from_of c)) (places_of (from_of d)).
Definition same_conflicts (a b : list conflict) : Prop :=
  (forall c, In c a -> exists d, In d b /\ conflict_alike c d) /\ (forall d, In d b -> exists c, In c a /\ conflict_alike c d).

(* The roots of an explanation are the same in every order; so are the
   least, and so the error. *)
Definition roots_order_free : Prop :=
  forall bs given s1 s2, laws L ->
    runs (start L Explaining bs given) s1 -> at_end s1 -> faulted s1 = None ->
    runs (start L Explaining bs given) s2 -> at_end s2 -> faulted s2 = None ->
    same_conflicts (roots s1) (roots s2).
Definition error_order_free : Prop :=
  forall bs given s1 s2, laws L ->
    runs (start L Explaining bs given) s1 -> at_end s1 -> faulted s1 = None ->
    runs (start L Explaining bs given) s2 -> at_end s2 -> faulted s2 = None ->
    same_conflicts (least_roots s1) (least_roots s2).

(* A stuck group and a choice that found no answer carry the place of
   what met them, so no root of those kinds is of no place but where its
   opener's run stands nowhere. *)
Definition conflicts_placed : Prop :=
  forall bs given s b c, laws L ->
    runs (start L Explaining bs given) s -> at_end s -> faulted s = None -> In c (explanation_of L s b) ->
    match what_of c with
    | Stuck _ | Unanswered _ => exists p, In (FromRun p) (from_of c)
    | _ => True
    end.

(* A state with what the explanation keeps beside the run left out: every
   source, and the mode. *)
Definition task_without_sources (t : task) : task :=
  Task (program t) (stack t) (asked t) (group_of t) (name t) (works_for t) (origin_of t) [].
Definition group_without_sources (h : group) : group :=
  Group (gid h) (up h) (kind_of_group h) (opened_at h) (map (fun e => (fst e, Told (holds (snd e)) [])) (facts h))
        (map (fun e => Equality (one e) (other e) [] (by_rule e)) (equations h)) (made h) (posted h) (main h) (ends h)
        (frozen h) (met_here h) (kept_makers h) (trials_given_up h) (for_hole h).
Definition waiter_without_sources (e : waiter) : waiter := let '(a, k, t) := e in (a, k, task_without_sources t).
Fixpoint saved_without_sources (x : saved) : saved :=
  match x with
  | Saved ts gs ws cs xs =>
      Saved (map task_without_sources ts) (map group_without_sources gs) (map waiter_without_sources ws) cs
            ((fix asides (l : list set_aside) : list set_aside :=
                match l with [] => [] | Aside n w :: rest => Aside n (saved_without_sources w) :: asides rest end) xs)
  end.
Definition as_run (s : state) : state :=
  State (map task_without_sources (tasks s)) (map group_without_sources (groups s)) (map waiter_without_sources (awaiting s))
        (choices s) (map (fun e => match e with Aside n w => Aside n (saved_without_sources w) end) (aside s))
        (verdicts s) [] (faulted s) Running.

(* Until its first conflict, the explanation is the run, but for what it
   keeps beside it: a step of the explanation is one of the run, up to
   the tells the explaining run keeps for where they come from, which add
   nothing to a closure. *)
Definition explanation_is_the_run : Prop :=
  forall s s', explanation L s = [] -> mode_of s = Explaining -> step s s' -> explanation L s' = [] ->
    exists r, step (as_run s) r /\ alike r (as_run s').

End Statements.

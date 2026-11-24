(* The engine: one model. What the theorems are about, what the search
   runs by extraction, and what the Rust follows.

   `steps s` is every state the engine may step to from [s]; "s steps to
   s'" is [In s' (steps s)]. Every order the engine may run in is a path
   through it.

   What a rule can write (`prog`), and nothing else:
   - tell: a fact a value (`TellFact`), a hole a value (`Tell`), a hole
     its rule decides its value (`Decide`);
   - read by threshold: an answer (`Ask`), a fact at least a value
     (`AtLeast`), a fact's final value (`FinalValue`), a hole's head
     (`HeadOf`), a decided hole's value (`Bound`);
   - post an action (`Post`): run once where it is posted and in every
     group inside; one of a later stage is a choice, taken at a barrier;
   - require an answer (`Require`), try a body (`Attempt`), make a hole
     (`MakeHole`, `MakeDecided`);
   - read at a barrier only: a hole's settled value (`SettledValue`) and
     a fact frozen whole (`WholeValue`). The Rust lets only an action's
     run reach them.
   A read either answers or waits in place. No read sees an absence:
   propagation is LVars' (Kuper and Newton, FHPC 2013), and every read of
   an absence is a barrier's (Kuper et al., "Freeze after writing", POPL
   2014).

   What the language gives the engine (`language`): a value's shape (a
   hole, a head over parts, a value no head takes apart, a value whose
   head waits on a hole), a head rebuilt over parts, each fact's lattice,
   each question's rule and the join of its answers, each action's run,
   stage and place, the equation of two values the engine cannot take
   apart, and the order by structure of values and of actions. Its laws
   are `laws`.

   The holes. A hole is named by its block and what its maker says of it
   (`Described`), or, as a part of an imitation, by the hole, the head
   and the index (`Part`). A tell of a value of head H to a hole x binds
   x to its imitation, H over the parts (x, H, i), made in every group
   that made x, and takes the value apart against it in the same step,
   down through every head. Only a pair the tell cannot take apart (two
   heads, or a value of shape `Other` or `Waits`) is the language's
   equation, run as a task, handed (imitation, value) where the class
   has an imitation and the two in the order by structure where it has
   none. A read of a hole's head answers x's own imitation at the class's
   head: a function of x and the head alone (`HeadOf`).

   Order. Propagation needs none. A barrier takes one decision, the first
   that applies: the least choice (stage, then place, then the order by
   structure) opens its trial; else every frozen read is answered; else
   the least settled read of an open hole answers "not proved"; else the
   stuck groups at the least place are refused, at once.

   Faults of the rules end the run, in no order a rule can catch: a
   frozen fact moved (`FedBack`), a class read by head that holds two
   heads (`TwoHeads`), a decided hole told otherwise than its rule
   (`Twice`), and a conflict at a hole that two makers side by side each
   made and told (`OneHoleTwoUnknowns`): a description that leaves out
   what tells two unknowns apart.

   Explanation. A run in `Explaining` mode is the same `steps` with a
   conflict kept beside the run in place of failing its attempt: the
   conflict is listed with the sources of both sides, the fact or class
   it met is marked, and a read of it waits for ever. A conflict in a
   trial fails the trial as it does in `Running`.

   Groups are named by the place their body starts in the run (`gid`), as
   Machine.v names them; that name is the engine's and no decision reads
   its order but the engine's own, which reads only the state. *)
From Stdlib Require Import List Arith Bool PeanoNat.
Import ListNotations.
Open Scope bool_scope.

(* ------------------------------------------------------------ data *)

(* What the language declares, as the engine holds it: a word it derives
   and never shows. *)
Inductive value := Value (word : nat).
Inductive head := Head (word : nat).
Inductive question := Question (word : nat).
Inductive action := Action (word : nat).
Inductive fact := Fact (word : nat).
Inductive block := Block (word : nat).

Definition value_eqb (a b : value) := match a, b with Value x, Value y => Nat.eqb x y end.
Definition head_eqb (a b : head) := match a, b with Head x, Head y => Nat.eqb x y end.
Definition question_eqb (a b : question) := match a, b with Question x, Question y => Nat.eqb x y end.
Definition action_eqb (a b : action) := match a, b with Action x, Action y => Nat.eqb x y end.
Definition fact_eqb (a b : fact) := match a, b with Fact x, Fact y => Nat.eqb x y end.
Definition block_eqb (a b : block) := match a, b with Block x, Block y => Nat.eqb x y end.

(* A place in the text, compared as the text is. *)
Record place := Place { statement : nat; node : nat; inside : nat }.
Definition place_lt (p q : place) : bool :=
  Nat.ltb (statement p) (statement q) ||
  (Nat.eqb (statement p) (statement q) &&
   (Nat.ltb (node p) (node q) || (Nat.eqb (node p) (node q) && Nat.ltb (inside p) (inside q)))).
(* A run with no place stands after every run that has one. *)
Definition placed_lt (p q : option place) : bool :=
  match p, q with Some a, Some b => place_lt a b | Some _, None => true | _, _ => false end.
Definition placed_eqb (p q : option place) : bool := negb (placed_lt p q) && negb (placed_lt q p).

(* What a maker says of a hole: whether its rule alone decides it is its
   type. *)
Inductive description := Opened (word : nat) | Decides (word : nat).
Definition description_eqb (a b : description) :=
  match a, b with Opened x, Opened y | Decides x, Decides y => Nat.eqb x y | _, _ => false end.

Inductive hole :=
  | Described (b : block) (d : description)
  | Part (whole : hole) (h : head) (index : nat).
Fixpoint hole_eqb (a b : hole) : bool :=
  match a, b with
  | Described b d, Described b' d' => block_eqb b b' && description_eqb d d'
  | Part x h i, Part y k j => hole_eqb x y && head_eqb h k && Nat.eqb i j
  | _, _ => false
  end.
(* A hole its rule decides: only `Decide` binds it, only `Bound` reads it. *)
Inductive decided := DecidedHole (b : block) (word : nat).
Definition decided_hole (x : decided) : hole := match x with DecidedHole b w => Described b (Decides w) end.
Definition is_decided (x : hole) : bool := match x with Described _ (Decides _) => true | _ => false end.

(* What the holes read of a value: a function of the value alone. *)
Inductive shape :=
  | IsHole (x : hole)                     (* the value is this hole *)
  | HeadOver (h : head) (parts : list value)  (* one with another of head h exactly where their parts are *)
  | Other                                 (* compared only by the language's equation *)
  | Waits.                                (* its head waits on a hole; the language's equation tells it *)

Inductive result := Ok (v : value) | Refused (d : value).

(* ------------------------------------------------------------ the rule's verbs *)

Inductive prog :=
  | Ret (r : result)
  | Ask (q : question) (k : result -> prog)
  | Require (q : question) (a : value) (k : prog)
  | AtLeast (f : fact) (v : value) (k : prog)
  | FinalValue (f : fact) (k : value -> prog)
  | HeadOf (x : hole) (k : value -> prog)
  | Bound (x : decided) (k : value -> prog)
  | MakeHole (word : nat) (k : hole -> prog)
  | MakeDecided (word : nat) (k : decided -> prog)
  | Tell (x : hole) (v : value) (k : prog)
  | TellFact (f : fact) (v : value) (k : prog)
  | Decide (x : decided) (v : value) (k : prog)
  | Post (a : action) (k : prog)
  | Attempt (body : prog) (k : result -> prog)
  | SettledValue (x : hole) (k : option value -> prog)
  | WholeValue (f : fact) (k : value -> prog).

(* ------------------------------------------------------------ the language *)

Record language := Language {
  shape_of : value -> shape;
  rebuild : head -> list value -> value;
  of_hole : hole -> value;
  (* each fact's lattice: a join in no order, None refusing; its final
     values; for a fact read whole, its least value *)
  join : fact -> value -> value -> option value;
  is_final : fact -> value -> bool;
  whole : fact -> option value;
  owner : fact -> block;
  (* a question's rule, the join of two of its answers, and what it
     assumes of itself where answering it asks it again *)
  rule : question -> prog;
  answer_join : question -> value -> value -> option value;
  assumption : question -> option value;
  block_question : block -> question;
  (* an action's run, its stage (0 propagates, a later one is a choice),
     its place, and whether its trial is kept only once no choice is left
     inside it *)
  perform : action -> prog;
  stage : action -> nat;
  place_of_action : action -> option place;
  holds_to_end : action -> bool;
  (* the equation of two values the tell does not take apart *)
  equation : value -> value -> prog;
  (* the order by structure: variant, then field by field *)
  value_before : value -> value -> bool;
  action_before : action -> action -> bool;
}.

(* What the language promises, and the net checks on the values it
   meets. *)
Definition strict_total {A} (lt : A -> A -> bool) : Prop :=
  (forall a, lt a a = false) /\
  (forall a b c, lt a b = true -> lt b c = true -> lt a c = true) /\
  (forall a b, a <> b -> lt a b = true \/ lt b a = true).
Definition laws (L : language) : Prop :=
  (forall x, shape_of L (of_hole L x) = IsHole x) /\
  (forall h ps, shape_of L (rebuild L h ps) = HeadOver h ps) /\
  (forall v x, shape_of L v = IsHole x -> v = of_hole L x) /\
  (forall v h ps, shape_of L v = HeadOver h ps -> v = rebuild L h ps) /\
  (* each fact's join: idempotent, commutative, associative *)
  (forall f a, join L f a a = Some a) /\
  (forall f a b, join L f a b = join L f b a) /\
  (forall f a b c, match join L f a b with Some x => join L f x c | None => None end =
                   match join L f b c with Some y => join L f a y | None => None end) /\
  (* nothing above a final value *)
  (forall f v w u, is_final L f v = true -> join L f v w = Some u -> u = v) /\
  (* a fact read whole: its least value is the identity, its join total *)
  (forall f z, whole L f = Some z -> (forall a, join L f z a = Some a) /\ forall a b, join L f a b <> None) /\
  (forall q a b, answer_join L q a b = answer_join L q b a) /\
  strict_total (value_before L) /\ strict_total (action_before L).

(* ------------------------------------------------------------ the parts of a state *)

(* What a wait is on. *)
Inductive target := OnFact (f : fact) | OnHole (x : hole).
Definition target_eqb (a b : target) :=
  match a, b with OnFact f, OnFact g => fact_eqb f g | OnHole x, OnHole y => hole_eqb x y | _, _ => false end.

(* What a conflict met. *)
Inductive met :=
  | Clash (f : fact) (held told : value)   (* a fact's join refused *)
  | Unequal (a b : value)                  (* the language's equation refused *)
  | Unmet (q : question) (a : value)       (* a required answer, answered otherwise *)
  | Cycle (x : hole) (v : value)           (* a hole bound to a value that reaches it *)
  | Stuck (waited : list target)           (* a group refused as stuck *)
  | Unanswered (a : action).               (* a choice whose run found no answer *)

(* A conflict and where each of its sides comes from: the places of the
   runs that told it, and the conflicts a decision it rests on was taken
   after. *)
Inductive conflict := Conflict (what : met) (one other : list source)
with source := FromRun (at_ : option place) | AfterConflict (c : conflict).

(* What a layer holds of a fact or a hole, with where it comes from; and,
   for a binding of a hole a maker described, the group it was kept from
   where that group made the hole and the group it came into did not. *)
Record told := Told { holds : value; told_by : list source; kept_from_maker : option (list nat) }.

(* The run a task belongs to. *)
Inductive origin := Own (b : block) | Performing (a : action) | Equating (a b : value) (about : option hole).

(* What a task returns to. *)
Inductive frame :=
  | Back (k : result -> prog) (asked : list (question * option value)) (name : list nat)
  | MainOf (g : list nat)
  | RequireOf (q : question) (a : value)
  | EquationOf (a b : value) (about : option hole)
  | ActionOf (a : action)
  | BlockOf (b : block).

Record task := Task {
  program : prog;
  stack : list frame;
  asked : list (question * option value);  (* the questions open above it, with what each assumes *)
  group_of : list nat;
  name : list nat;                          (* where it stands in its run: the groups it opens are named so *)
  works_for : block;
  origin_of : origin;
  depends : list source;                    (* what its run read: kept in the explanation *)
}.

Inductive kind :=
  | Root
  | OfBlock (b : block)                     (* a block's work *)
  | Try (b : block)                         (* a block's try: its facts are told here *)
  | Frame                                   (* an attempt *)
  | Trial (chosen : action)                 (* the trial of a choice *)
  | Round (q : question) (assumed : value) (start : task).

(* What is posted in a group: it runs once in it and in each group inside. *)
Inductive act := Performed (a : action) | Equated (a b : value).
Definition act_eqb (x y : act) :=
  match x, y with
  | Performed a, Performed b => action_eqb a b
  | Equated a b, Equated c d => value_eqb a c && value_eqb b d
  | _, _ => false
  end.

Record group := Group {
  gid : list nat;
  up : list nat;                            (* the group around; Root is its own *)
  kind_of_group : kind;
  opened_at : option place;                 (* its opener's run's place *)
  facts : list (fact * told);               (* what was told in it of a block's facts, the latest first *)
  bindings : list (hole * told);            (* what it binds of the holes, the latest first *)
  made : list hole;                         (* the holes made in it *)
  posted : list act;
  main : option result;                     (* what its body answered *)
  ends : list nat;                          (* where its body ended *)
  frozen : list (target * value);           (* what it froze at a barrier *)
  heads_read : list hole;                   (* the holes a rule read by head in it *)
  conflicting : list target;                (* in the explanation: what met a conflict here *)
}.

Definition waiter := (list nat * (result -> prog) * task)%type.
Definition chosen := (list nat * action)%type.   (* a choice posted, and the group it was posted in *)

Inductive saved := Saved (ts : list task) (gs : list group) (ws : list waiter) (cs : list chosen) (xs : list set_aside)
with set_aside := Aside (trial : list nat) (what : saved).
Definition trial_of (e : set_aside) := match e with Aside x _ => x end.

Inductive fault :=
  | FedBack (f : target) (frozen_in : list nat)
  | TwoHeads (x : hole) (h k : head)
  | OneHoleTwoUnknowns (x : hole)
  | Twice (x : decided).

Inductive mode := Running | Explaining.

Record state := State {
  tasks : list task;                        (* every task, able to step or waiting *)
  groups : list group;
  awaiting : list waiter;                   (* an attempt waiting for its group *)
  choices : list chosen;                    (* choices not yet taken *)
  aside : list set_aside;                   (* what a trial took from its frame *)
  verdicts : list (block * result);         (* a block with one has left *)
  conflicts : list conflict;                (* in the explanation: every conflict met *)
  faulted : option fault;
  mode_of : mode;
}.

Definition with_tasks s ts := State ts (groups s) (awaiting s) (choices s) (aside s) (verdicts s) (conflicts s) (faulted s) (mode_of s).
Definition with_groups s gs := State (tasks s) gs (awaiting s) (choices s) (aside s) (verdicts s) (conflicts s) (faulted s) (mode_of s).
Definition with_awaiting s ws := State (tasks s) (groups s) ws (choices s) (aside s) (verdicts s) (conflicts s) (faulted s) (mode_of s).
Definition with_choices s cs := State (tasks s) (groups s) (awaiting s) cs (aside s) (verdicts s) (conflicts s) (faulted s) (mode_of s).
Definition with_verdicts s v := State (tasks s) (groups s) (awaiting s) (choices s) (aside s) v (conflicts s) (faulted s) (mode_of s).
Definition with_conflicts s c := State (tasks s) (groups s) (awaiting s) (choices s) (aside s) (verdicts s) c (faulted s) (mode_of s).
Definition with_fault s f := State [] (groups s) [] [] [] (verdicts s) (conflicts s) (Some f) (mode_of s).

(* ------------------------------------------------------------ lists and names *)

Fixpoint assoc {A B} (eqb : A -> A -> bool) (l : list (A * B)) (k : A) : option B :=
  match l with [] => None | (k', v) :: rest => if eqb k k' then Some v else assoc eqb rest k end.
Fixpoint same_path (a b : list nat) : bool :=
  match a, b with [], [] => true | x :: a', y :: b' => Nat.eqb x y && same_path a' b' | _, _ => false end.
Definition advance (p : list nat) : list nat := match p with h :: t => S h :: t | [] => [1] end.
Definition without {A} (i : nat) (l : list A) := firstn i l ++ skipn (S i) l.
Definition indexed {A} (l : list A) := combine (seq 0 (length l)) l.
Definition least {A} (lt : A -> A -> bool) (l : list A) : option A :=
  fold_left (fun acc x => match acc with Some y => if lt x y then Some x else acc | None => Some x end) l None.
Fixpoint earlier_path (p q : list nat) : bool :=
  match p, q with
  | [], _ :: _ => true
  | h :: t, h' :: t' => Nat.ltb h h' || (Nat.eqb h h' && earlier_path t t')
  | _, _ => false
  end.
(* The engine's own order of its names: what is earlier in the run. *)
Definition earlier (p q : list nat) := earlier_path (rev p) (rev q).

Section Engine.
Variable L : language.

Definition run_place (t : task) : option place :=
  match origin_of t with Performing a => place_of_action L a | _ => None end.
Definition run_action (t : task) : option action :=
  match origin_of t with Performing a => Some a | _ => None end.

(* ------------------------------------------------------------ groups *)

Definition find_group (s : state) g : option group := find (fun h => same_path (gid h) g) (groups s).
Definition up_of (s : state) g := match find_group s g with Some h => up h | None => [] end.
Definition kind_at (s : state) g := match find_group s g with Some h => kind_of_group h | None => Root end.

(* [g] and every group around it, innermost first. *)
Fixpoint climb (fuel : nat) (s : state) g : list (list nat) :=
  match fuel with
  | 0 => [g]
  | S n => if same_path (up_of s g) g then [g] else g :: climb n s (up_of s g)
  end.
Definition chain (s : state) g := climb (length (groups s)) s g.
Definition within (s : state) g a : bool := existsb (same_path a) (chain s g).
Definition strictly (s : state) g a : bool := within s g a && negb (same_path g a).

(* A trial and a round are seen through: their work is their frame's. *)
Definition through (s : state) g := match kind_at s g with Trial _ | Round _ _ _ => true | _ => false end.
Definition is_round (s : state) g := match kind_at s g with Round _ _ _ => true | _ => false end.
Definition frame_of (s : state) g := hd g (filter (fun h => negb (through s h)) (chain s g)).
Fixpoint upto_frame (s : state) (l : list (list nat)) : list (list nat) :=
  match l with [] => [] | h :: rest => if through s h then h :: upto_frame s rest else [h] end.
Definition to_frame (s : state) g := upto_frame s (chain s g).
(* The attempt [g] is in: a conflict fails it. *)
Definition attempt_of (s : state) g := hd g (filter (fun x => negb (is_round s x)) (chain s g)).
Definition in_trial (s : state) g := existsb (fun x => match kind_at s x with Trial _ => true | _ => false end) (chain s g).

Definition layer_facts (s : state) g := match find_group s g with Some h => facts h | None => [] end.
Definition layer_bindings (s : state) g := match find_group s g with Some h => bindings h | None => [] end.
Definition made_of (s : state) g := match find_group s g with Some h => made h | None => [] end.
Definition posted_of (s : state) g := match find_group s g with Some h => posted h | None => [] end.
Definition conflicting_in (s : state) g (x : target) : bool :=
  existsb (fun h => match find_group s h with Some k => existsb (target_eqb x) (conflicting k) | None => false end) (chain s g).

(* The block whose work [g] is. *)
Definition block_around (s : state) g : block :=
  match find (fun x => match kind_at s x with Try _ | OfBlock _ => true | _ => false end) (chain s g) with
  | Some x => match kind_at s x with Try b | OfBlock b => b | _ => Block 0 end
  | None => Block 0
  end.

(* A block has left once its question has answered. *)
Definition gone (s : state) (b : block) : bool := existsb (fun e => block_eqb (fst e) b) (verdicts s).

(* ------------------------------------------------------------ facts *)

(* Made inside [g]: a hole made in a group inside it; a block's fact,
   where the block's group or try is inside it. *)
Definition made_inside (s : state) g (x : target) : bool :=
  match x with
  | OnHole y => existsb (fun h => within s (gid h) g && existsb (hole_eqb y) (made h)) (groups s)
  | OnFact f => existsb (fun h => within s (gid h) g &&
                                  match kind_of_group h with
                                  | Try b | OfBlock b => block_eqb b (owner L f)
                                  | _ => false end) (groups s)
  end.
Definition made_around (s : state) g (y : hole) : bool :=
  existsb (fun h => existsb (hole_eqb y) (made_of s h)) (chain s g).

(* A fact as [g] sees it: the layers from Root in, joined, but those a
   round between keeps provisional. *)
Definition joined (f : fact) (a b : told) : told :=
  match join L f (holds a) (holds b) with
  | Some v => Told v (told_by a ++ told_by b) None
  | None => b
  end.
Definition round_around (s : state) h := find (is_round s) (chain s h).
Definition held (s : state) g (f : fact) : option told :=
  fold_right (fun h acc =>
                match assoc fact_eqb (layer_facts s h) f, acc with
                | Some v, Some w => Some (joined f w v)
                | Some v, None => Some v
                | None, _ => acc
                end) None
             (filter (fun h => match round_around s h with Some r => made_inside s r (OnFact f) | None => true end) (chain s g)).
(* A block's fact is seen by its own block, and by the others once it has
   left. *)
Definition seen (s : state) (t : task) (f : fact) : option told :=
  if block_eqb (owner L f) (works_for t) || gone s (owner L f) then held s (group_of t) f else None.
(* What [g] holds of a fact read whole. *)
Definition held_whole (s : state) g (f : fact) : option value :=
  match held s g f with Some v => Some (holds v) | None => whole L f end.

(* ------------------------------------------------------------ the holes *)

Inductive lead := AtHole (x : hole) | AtValue (v : value).

(* What [g] sees of the holes: the bindings of its chain, its own first. *)
Definition store_at (s : state) g : list (hole * told) := flat_map (layer_bindings s) (chain s g).
Definition walk_fuel (st : list (hole * told)) := S (length st).
Fixpoint walk (fuel : nat) (st : list (hole * told)) (x : hole) : lead :=
  match fuel with
  | 0 => AtHole x
  | S n => match assoc hole_eqb st x with
           | None => AtHole x
           | Some w => match shape_of L (holds w) with IsHole y => walk n st y | _ => AtValue (holds w) end
           end
  end.
Definition resolve (st : list (hole * told)) (v : value) : lead :=
  match shape_of L v with IsHole x => walk (walk_fuel st) st x | _ => AtValue v end.
(* As `resolve`, but a hole its rule decides is where a tell ends. *)
Fixpoint walk_tell (fuel : nat) (st : list (hole * told)) (x : hole) : lead :=
  match fuel with
  | 0 => AtHole x
  | S n => if is_decided x then AtHole x else
           match assoc hole_eqb st x with
           | None => AtHole x
           | Some w => match shape_of L (holds w) with IsHole y => walk_tell n st y | _ => AtValue (holds w) end
           end
  end.
Definition resolve_tell (st : list (hole * told)) (v : value) : lead :=
  match shape_of L v with IsHole x => walk_tell (walk_fuel st) st x | _ => AtValue v end.

(* The hole a read of [x] waits on: the end of its bindings. *)
Definition root_of (s : state) g (x : hole) : hole :=
  match walk (walk_fuel (store_at s g)) (store_at s g) x with AtHole y => y | AtValue _ => x end.

(* The imitation of [x] at head [h] with [n] parts: one value for each hole
   and head, the same in every order. *)
Definition imitation (x : hole) (h : head) (n : nat) : value :=
  rebuild L h (map (fun i => of_hole L (Part x h i)) (seq 0 n)).
(* The hole [v] is the imitation of, where it is one. *)
Definition imitation_of (v : value) : option hole :=
  match shape_of L v with
  | HeadOver h ((p :: _) as ps) =>
      match shape_of L p with
      | IsHole (Part x _ 0) => if value_eqb v (imitation x h (length ps)) then Some x else None
      | _ => None
      end
  | _ => None
  end.
Definition is_imitation (v : value) : bool := match imitation_of v with Some _ => true | None => false end.

(* Whether [x] is reached from [v] through the bindings of [st]. *)
Fixpoint occurs (fuel : nat) (st : list (hole * told)) (x : hole) (v : value) : bool :=
  match fuel with
  | 0 => true                               (* cut short counts as reached, so a limit refuses *)
  | S n => match resolve st v with
           | AtHole y => hole_eqb x y
           | AtValue w => match shape_of L w with
                          | HeadOver _ ps => existsb (occurs n st x) ps
                          | _ => false
                          end
           end
  end.

(* The equations posted on [g]'s chain. The tell meets every one, so a
   value that joins a class meets what the class will hold; a read sees
   only those that hold ([held]): taken apart by the tell, or accepted by
   the language's equation, whose task has ended. One still running
   holds nothing yet: it may refuse. *)
Definition running_equation (s : state) (x y : value) : bool :=
  existsb (fun t => match stack t with EquationOf a b _ :: _ => value_eqb a x && value_eqb b y | _ => false end) (tasks s).
Definition equations_of (s : state) g (held : bool) : list (value * value) :=
  flat_map (fun h => flat_map (fun a => match a with
                                         | Equated x y => if held && running_equation s x y then [] else [(x, y)]
                                         | _ => [] end) (posted_of s h)) (chain s g).
(* The least of [l] by [lt], where [lt] orders by structure: a choice
   of one of several values that reads no order of the state. *)
Definition least_by {A} (lt : A -> A -> bool) (l : list A) : option A :=
  match l with [] => None | x :: rest => Some (fold_left (fun lo u => if lt u lo then u else lo) rest x) end.
Fixpoint equal_through (fuel : nat) (eqs : list (value * value)) (seen : list value) : list value :=
  match fuel with
  | 0 => seen
  | S n =>
      let has v := existsb (value_eqb v) seen in
      let next := flat_map (fun e => let '(a, b) := e in
                                     if has a && negb (has b) then [b]
                                     else if has b && negb (has a) then [a] else []) eqs in
      match next with [] => seen | _ => equal_through n eqs (next ++ seen) end
  end.
(* What [g]'s view holds one with [v]: the closure of the bindings of its
   chain and the equations posted there, whichever was told first. *)
Definition class_of (s : state) g (held : bool) (v : value) : list value :=
  let eqs := map (fun e => (of_hole L (fst e), holds (snd e))) (store_at s g) ++ equations_of s g held in
  equal_through (S (length eqs)) eqs [v].
Definition values_in (l : list value) : list value :=
  filter (fun u => match shape_of L u with IsHole _ => false | _ => true end) l.
(* The values of [x]'s class, as a read sees it. *)
Definition class_values (s : state) g (x : hole) : list value := values_in (class_of s g true (of_hole L x)).
(* The heads [x]'s class holds, each once, with its number of parts. *)
Definition heads_of (s : state) g (x : hole) : list (head * nat) :=
  fold_left (fun acc v => match shape_of L v with
                          | HeadOver h ps => if existsb (fun e => head_eqb (fst e) h) acc then acc else acc ++ [(h, length ps)]
                          | _ => acc end) (class_values s g x) [].
(* The head of [x]'s class, where it holds exactly one. *)
Definition class_head (s : state) g (x : hole) : option (head * nat) :=
  match heads_of s g x with [e] => Some e | _ => None end.

(* The value [g] settles [x] at: its imitation, each part read through;
   for a class of values no head takes apart, the least by structure;
   none where [x] leads to no value. *)
Fixpoint settled_fuel (fuel : nat) (s : state) g (x : hole) : option value :=
  match class_values s g x with
  | [] => None
  | w :: rest =>
      match class_head s g x, fuel with
      | Some (h, n), S m =>
          Some (rebuild L h (map (fun i => let p := Part x h i in
                                           match settled_fuel m s g p with Some u => u | None => of_hole L p end) (seq 0 n)))
      | _, _ => Some (fold_left (fun lo u => if value_before L u lo then u else lo) rest w)
      end
  end.
Definition settled_value (s : state) g (x : hole) : option value :=
  settled_fuel (walk_fuel (store_at s g)) s g x.

(* ------------------------------------------------------------ editing *)

Definition set_group (s : state) (h : group) :=
  with_groups s (map (fun x => if same_path (gid x) (gid h) then h else x) (groups s)).
Definition edit_group (s : state) g (edit : group -> group) :=
  match find_group s g with Some h => set_group s (edit h) | None => s end.
Definition with_made h m := Group (gid h) (up h) (kind_of_group h) (opened_at h) (facts h) (bindings h) m (posted h) (main h) (ends h) (frozen h) (heads_read h) (conflicting h).
Definition with_posted h p := Group (gid h) (up h) (kind_of_group h) (opened_at h) (facts h) (bindings h) (made h) p (main h) (ends h) (frozen h) (heads_read h) (conflicting h).
Definition with_facts h fs := Group (gid h) (up h) (kind_of_group h) (opened_at h) fs (bindings h) (made h) (posted h) (main h) (ends h) (frozen h) (heads_read h) (conflicting h).
Definition with_bindings h bs := Group (gid h) (up h) (kind_of_group h) (opened_at h) (facts h) bs (made h) (posted h) (main h) (ends h) (frozen h) (heads_read h) (conflicting h).
Definition with_main h r e := Group (gid h) (up h) (kind_of_group h) (opened_at h) (facts h) (bindings h) (made h) (posted h) (Some r) e (frozen h) (heads_read h) (conflicting h).
Definition with_frozen h z := Group (gid h) (up h) (kind_of_group h) (opened_at h) (facts h) (bindings h) (made h) (posted h) (main h) (ends h) z (heads_read h) (conflicting h).
Definition with_heads_read h r := Group (gid h) (up h) (kind_of_group h) (opened_at h) (facts h) (bindings h) (made h) (posted h) (main h) (ends h) (frozen h) r (conflicting h).
Definition with_conflicting h c := Group (gid h) (up h) (kind_of_group h) (opened_at h) (facts h) (bindings h) (made h) (posted h) (main h) (ends h) (frozen h) (heads_read h) c.
Definition with_up h u := Group (gid h) u (kind_of_group h) (opened_at h) (facts h) (bindings h) (made h) (posted h) (main h) (ends h) (frozen h) (heads_read h) (conflicting h).

Definition made_in (s : state) g (x : hole) :=
  edit_group s g (fun h => if existsb (hole_eqb x) (made h) then h else with_made h (x :: made h)).
Definition posting (s : state) g (a : act) := edit_group s g (fun h => with_posted h (a :: posted h)).
Definition posted_around (s : state) g (a : act) : bool :=
  existsb (fun h => existsb (act_eqb a) (posted_of s h)) (chain s g).
Definition bind_in (s : state) g (x : hole) (v : told) := edit_group s g (fun h => with_bindings h ((x, v) :: bindings h)).

Definition replace (s : state) (i : nat) (ts : list task) := with_tasks s (ts ++ without i (tasks s)).
Definition stays (t : task) (p : prog) :=
  Task p (stack t) (asked t) (group_of t) (name t) (works_for t) (origin_of t) (depends t).
Definition goes_on (t : task) (p : prog) :=
  Task p (stack t) (asked t) (group_of t) (advance (name t)) (works_for t) (origin_of t) (depends t).
Definition reading (t : task) (p : prog) (from : list source) :=
  Task p (stack t) (asked t) (group_of t) (name t) (works_for t) (origin_of t) (from ++ depends t).
Definition moved (t : task) g :=
  Task (program t) (stack t) (asked t) g (name t) (works_for t) (origin_of t) (depends t).
(* What a tell of [t] carries: its run's place and what its run read. *)
Definition sources_of (t : task) : list source := FromRun (run_place t) :: depends t.

(* ------------------------------------------------------------ a group ends *)

Definition resume (s : state) g (r : result) (at_ : option (list nat)) :=
  match find (fun e => same_path (fst (fst e)) g) (awaiting s) with
  | Some (_, k, t) =>
      let p := match at_ with Some p => p | None => name t end in
      with_awaiting (with_tasks s (Task (k r) (stack t) (asked t) (group_of t) p (works_for t) (origin_of t) (depends t) :: tasks s))
                    (filter (fun e => negb (same_path (fst (fst e)) g)) (awaiting s))
  | None => s
  end.

(* [g] and everything inside it gone; what waits for [g] stays. *)
Definition cleared (s : state) g :=
  let ins x := within s x g in
  State (filter (fun t => negb (ins (group_of t))) (tasks s))
        (filter (fun h => negb (ins (gid h))) (groups s))
        (filter (fun e => same_path (fst (fst e)) g || negb (ins (group_of (snd e)))) (awaiting s))
        (filter (fun e => negb (ins (fst e))) (choices s))
        (filter (fun e => negb (ins (trial_of e))) (aside s))
        (verdicts s) (conflicts s) (faulted s) (mode_of s).

(* A group ends refused: cleared, its frame given back what a trial took,
   a block's verdict written, and the attempt waiting for it resumed. *)
Definition ended (s : state) g (r : result) :=
  let s0 := cleared s g in
  let s1 := match kind_at s g with OfBlock b => with_verdicts s0 ((b, r) :: verdicts s0) | _ => s0 end in
  let s2 := match find (fun e => same_path (trial_of e) g) (aside s) with
            | Some (Aside _ (Saved ts gs ws cs xs)) =>
                State (ts ++ tasks s1) (gs ++ groups s1) (ws ++ awaiting s1) (cs ++ choices s1) (xs ++ aside s1)
                      (verdicts s1) (conflicts s1) (faulted s1) (mode_of s1)
            | None => s1
            end in
  resume s2 g r None.

(* The one refusal a failed or stuck group gives. *)
Definition taken_back : value := Value 0.
Definition drop (s : state) g := ended s g (Refused taken_back).

(* A conflict met in [g]. Running, the attempt [g] is in fails. In the
   explanation, a conflict inside a trial fails it as it does running;
   any other is listed, and what it met is marked in [g], where a read of
   it waits for ever. *)
Definition met_conflict (s : state) g (c : conflict) (on : option target) : state :=
  match mode_of s with
  | Running => drop s (attempt_of s g)
  | Explaining =>
      if in_trial s g then drop s (attempt_of s g)
      else let s1 := with_conflicts s (c :: conflicts s) in
           match on with
           | Some x => edit_group s1 g (fun h => with_conflicting h (x :: conflicting h))
           | None => s1
           end
  end.

(* ------------------------------------------------------------ the tell *)

(* How many calls deep a tell goes within one step. Where it stops, the
   pair goes to the language's equation as a task, which tells the same:
   the bound changes how many steps a tell takes, never what it tells. *)
Definition tell_fuel : nat := 256.

(* The holes made deeper are bound to the holes made outer; of two made
   in one group, by the engine's own order of names. No read sees which. *)
Definition depth_of (s : state) g (y : hole) : nat :=
  match find (fun h => existsb (hole_eqb y) (made_of s h)) (chain s g) with Some h => length (chain s h) | None => 0 end.
Fixpoint hole_lt (a b : hole) : bool :=
  match a, b with
  | Described (Block x) d, Described (Block y) e =>
      let w d := match d with Opened n => 2 * n | Decides n => S (2 * n) end in
      Nat.ltb x y || (Nat.eqb x y && Nat.ltb (w d) (w e))
  | Described _ _, Part _ _ _ => true
  | Part _ _ _, Described _ _ => false
  | Part x (Head h) i, Part y (Head k) j =>
      hole_lt x y || (hole_eqb x y && (Nat.ltb h k || (Nat.eqb h k && Nat.ltb i j)))
  end.

(* The language's equation of [a] and [b], posted in [g]: the imitation
   first where one is, else the two in the order by structure. *)
Definition oriented (a b : value) : value * value :=
  if is_imitation a then (a, b) else if is_imitation b then (b, a)
  else if value_before L b a then (b, a) else (a, b).
(* Who tells: what the tell rests on, and the hole two makers beside each
   other met at, where the tell is that meeting. *)
Record teller := Teller { told_from : list source; about : option hole }.

Definition equation_task (s : state) g (by_ : teller) (a b : value) : state :=
  let '(x, y) := oriented a b in
  if value_eqb x y || posted_around s g (Equated x y) then s
  else let s1 := posting s g (Equated x y) in
       with_tasks s1 (Task (equation L x y) [EquationOf x y (about by_)] [] g (0 :: g) (block_around s g)
                           (Equating x y (about by_)) (told_from by_) :: tasks s1).

(* Two values of one head over as many parts: the pairs of their parts. *)
Definition taken_apart (a b : value) : option (list (value * value)) :=
  match shape_of L a, shape_of L b with
  | HeadOver h xs, HeadOver k ys =>
      if head_eqb h k && Nat.eqb (length xs) (length ys) then Some (combine xs ys) else None
  | _, _ => None
  end.

(* The parts of [x]'s imitation at [h], made in [g] and in every group
   that made [x], so a part is outer wherever [x] is. *)
Definition make_parts (s : state) g (x : hole) (h : head) (n : nat) : state :=
  let parts := map (fun i => Part x h i) (seq 0 n) in
  let makers := g :: map gid (filter (fun k => existsb (hole_eqb x) (made k)) (groups s)) in
  fold_left (fun s' k => fold_left (fun s'' p => made_in s'' k p) parts s') makers s.

(* A hole a maker described, which [g] made, where the binding [g] sees
   of it was kept from another group that made it too: two makers side
   by side, neither inside the other, each with an unknown of its own. *)
Definition is_opened (x : hole) : bool := match x with Described _ (Opened _) => true | _ => false end.
Definition two_makers (s : state) g (x : hole) : bool :=
  is_opened x &&
  match find (fun h => match assoc hole_eqb (layer_bindings s h) x with Some _ => true | None => false end) (chain s g) with
  | Some at_ =>
      match assoc hole_eqb (layer_bindings s at_) x with
      | Some (Told _ _ (Some _)) =>
          existsb (fun h => strictly s h at_ && existsb (hole_eqb x) (made_of s h)) (chain s g)
      | _ => false
      end
  | None => false
  end.
(* The hole a tell of [a = b] in [g] meets two makers at, if any. *)
Definition meeting (s : state) g (by_ : teller) (a b : value) : teller :=
  match about by_ with
  | Some _ => by_
  | None =>
      let at_ v := match shape_of L v with IsHole x => if two_makers s g x then Some x else None | _ => None end in
      match at_ a with
      | Some x => Teller (told_from by_) (Some x)
      | None => Teller (told_from by_) (at_ b)
      end
  end.

(* The tell, in one step.
   [equated]: [a = b] told in [g]. Of two holes, the one made deeper is
   bound to the other; a hole and a value, the hole is told the value; two
   values, their classes meet. A tell that would bind a decided hole is
   the fault `Twice`.
   [told_value]: [x] told [w]. Where [w] is a head over parts, [x] is bound
   to its imitation, the parts made in every group that made [x], and [w]
   meets the imitation. Where [w] waits, [x] is bound to it and the
   language's equation of the two runs, which waits on what [w] waits on
   and tells [x] its head. Where [w] reaches [x], [x] is bound to it as it
   is: a cycle the step ends on.
   [meet_one]: two values. One head: taken apart here. Else the
   language's equation.
   [meet_classes]: two classes. Where one holds an imitation, every value
   of the other meets it alone; else every pair.
   [bound]: [x] bound to [v] in [g]; each group inside [g] that binds [x]
   too meets the two values. Where the binding was kept from a group that
   made [x], and the group inside made [x] too and is not inside it, the
   meeting is of two makers side by side.
   A tell that meets two makers carries the hole down to every equation
   it posts; where such an equation refuses, the run ends at the fault
   `OneHoleTwoUnknowns`, in whichever order the makers met. *)
Fixpoint equated (n : nat) (s : state) g (by0 : teller) (a b : value) {struct n} : state :=
  let by_ := meeting s g by0 a b in
  match n with
  | 0 => equation_task s g by_ a b
  | S m =>
      let st := store_at s g in
      match resolve_tell st a, resolve_tell st b with
      | AtHole x, AtHole y =>
          if hole_eqb x y then s
          else if is_decided x && is_decided y then
            match x with Described bl (Decides w) => with_fault s (Twice (DecidedHole bl w)) | _ => s end
          else if is_decided x then bound m s g by_ None y (of_hole L x)
          else if is_decided y then bound m s g by_ None x (of_hole L y)
          else if Nat.ltb (depth_of s g x) (depth_of s g y) || (Nat.eqb (depth_of s g x) (depth_of s g y) && hole_lt x y)
               then bound m s g by_ None y (of_hole L x) else bound m s g by_ None x (of_hole L y)
      | AtHole x, AtValue w | AtValue w, AtHole x =>
          match x with
          | Described bl (Decides d) => with_fault s (Twice (DecidedHole bl d))
          | _ => told_value m s g by_ x w
          end
      | AtValue v, AtValue w => if value_eqb v w then s else meet_classes m s g by_ v w
      end
  end
with told_value (n : nat) (s : state) g (by_ : teller) (x : hole) (w : value) {struct n} : state :=
  match n with
  | 0 => equation_task s g by_ (of_hole L x) w
  | S m =>
      let st := store_at s g in
      match shape_of L w with
      | HeadOver h ((_ :: _) as ps) =>
          if occurs (S (length st) * S (length ps)) st x w then bound m s g by_ None x w
          else
            let s1 := make_parts s g x h (length ps) in
            let i := imitation x h (length ps) in
            meet_one m (bound m s1 g by_ None x i) g by_ i w
      | Waits => equation_task (bound m s g by_ None x w) g by_ (of_hole L x) w
      | _ => bound m s g by_ None x w
      end
  end
with meet_one (n : nat) (s : state) g (by_ : teller) (a b : value) {struct n} : state :=
  match n with
  | 0 => equation_task s g by_ a b
  | S m =>
      let '(x, y) := oriented a b in
      if value_eqb x y || posted_around s g (Equated x y) then s
      else match taken_apart x y with
           | Some pairs => fold_left (fun s' e => equated m s' g by_ (fst e) (snd e)) pairs (posting s g (Equated x y))
           | None => equation_task s g by_ x y
           end
  end
with meet_classes (n : nat) (s : state) g (by_ : teller) (a b : value) {struct n} : state :=
  match n with
  | 0 => equation_task s g by_ a b
  | S m =>
      (* a hole of a class needs no meeting: what it is bound to is in it *)
      let values v := values_in (class_of s g false v) in
      let one v := least_by (value_before L) (filter is_imitation (values v)) in
      match one a, one b with
      | Some i, _ => fold_left (fun s' b' => meet_one m s' g by_ i b') (values b) s
      | None, Some j => fold_left (fun s' a' => meet_one m s' g by_ j a') (values a) s
      | None, None => fold_left (fun s' a' => fold_left (fun s'' b' => meet_one m s'' g by_ a' b') (values b) s')
                                (values a) s
      end
  end
with bound (n : nat) (s : state) g (by_ : teller) (kept_from : option (list nat)) (x : hole) (v : value) {struct n} : state :=
  match n with
  | 0 => equation_task s g by_ (of_hole L x) v
  | S m =>
      let s1 := bind_in s g x (Told v (told_from by_) kept_from) in
      fold_left (fun s' h => if strictly s1 (gid h) g then
                               match assoc hole_eqb (bindings h) x with
                               | Some w =>
                                   let two := match kept_from with
                                              | Some c => is_opened x && made_inside s1 (gid h) (OnHole x) && negb (within s1 (gid h) c)
                                              | None => false end in
                                   meet_classes m s' (gid h) (if two then Teller (told_from by_) (Some x) else by_) (holds w) v
                               | None => s'
                               end
                             else s') (groups s1) s1
  end.
Definition tell (s : state) g (from : list source) a b := equated tell_fuel s g (Teller from None) a b.

(* A decided hole bound by its rule: where [g] binds it already to
   another value, the fault `Twice`. *)
Definition decide (s : state) g from (x : decided) (v : value) : state :=
  match assoc hole_eqb (store_at s g) (decided_hole x) with
  | Some w => if value_eqb (holds w) v then s else with_fault s (Twice x)
  | None => bound tell_fuel s g (Teller from None) None (decided_hole x) v
  end.

(* What a group binds of the holes made outside it, against the store
   around: entailed, or waiting on the holes the store around leaves
   unbound. *)
Inductive script := Entailed | Pending (xs : list hole).
Definition script_of (s : state) g : script :=
  match kind_at s g with
  | Root => Entailed
  | _ =>
      let around := store_at s (up_of s g) in
      match filter (fun x => negb (made_inside s g (OnHole x)) && match assoc hole_eqb around x with Some _ => false | None => true end)
                   (map fst (layer_bindings s g)) with
      | [] => Entailed
      | xs => Pending xs
      end
  end.

(* ------------------------------------------------------------ facts told *)

Definition fact_tell_in (s : state) g (f : fact) (v : told) :=
  edit_group s g (fun h => with_facts h ((f, v) :: facts h)).
(* [v] told of [f] in [g]: None where it conflicts with what [g]'s chain
   to the innermost round holds; else [g]'s layer holds the join. *)
Fixpoint upto_round (s : state) (l : list (list nat)) : list (list nat) :=
  match l with [] => [] | h :: rest => if is_round s h then [h] else h :: upto_round s rest end.
Definition told_in (s : state) g (f : fact) (v : told) : option state :=
  let around := fold_right (fun h acc => match assoc fact_eqb (layer_facts s h) f, acc with
                                         | Some a, Some b => Some (joined f b a) | Some a, None => Some a | None, _ => acc end)
                           None (upto_round s (chain s g)) in
  let fits := match around with Some w => match join L f (holds w) (holds v) with Some _ => true | None => false end | None => true end in
  if negb fits then None else
  match assoc fact_eqb (layer_facts s g) f with
  | None => Some (fact_tell_in s g f v)
  | Some o => match join L f (holds o) (holds v) with
              | Some x => Some (if value_eqb x (holds o) then s else fact_tell_in s g f (Told x (told_by o ++ told_by v) None))
              | None => None
              end
  end.

(* Where a tell of a block's fact is taken: in the block's try, or, for a
   fact read whole, in a group inside the try. *)
Definition takes_tell (s : state) g (f : fact) : bool :=
  match kind_at s (frame_of s g) with
  | Try b => block_eqb b (owner L f)
  | _ => match whole L f with
         | Some _ => existsb (fun h => match kind_of_group h with
                                       | Try b => block_eqb b (owner L f) && within s (frame_of s g) (gid h)
                                       | _ => false end) (groups s)
         | None => false
         end
  end.

(* ------------------------------------------------------------ keeping a group *)

(* [g]'s layer joined into [u]: its facts fact by fact, then each hole [g]
   binds that [u]'s view leaves unbound. *)
Definition join_into (s : state) u g : state + (fact * told) :=
  let latest := fold_left (fun acc e => if existsb (fun x => fact_eqb (fst x) (fst e)) acc then acc else acc ++ [e]) (layer_facts s g) [] in
  match fold_right (fun e acc => match acc with
                                 | inr x => inr x
                                 | inl s' => let '(f, v) := e in match told_in s' u f v with Some s'' => inl s'' | None => inr (f, v) end
                                 end) (inl s) (rev latest) with
  | inr x => inr x
  | inl s1 => inl (fold_left (fun s' e => let '(x, v) := e in
                                         match assoc hole_eqb (store_at s' u) x with
                                         | Some _ => s'
                                         | None =>
                                             let from_maker := if is_opened x && made_inside s' g (OnHole x)
                                                               then Some g else kept_from_maker v in
                                             bound tell_fuel s' u (Teller (told_by v) None) from_maker x (holds v)
                                         end) (layer_bindings s g) s1)
  end.

(* Every group, task, waiter and choice inside [g] moved to [n]. *)
Definition rehomed (s : state) g n : state :=
  let into x := if same_path x g then n else x in
  State (map (fun t => moved t (into (group_of t))) (tasks s))
        (map (fun h => with_up h (into (up h))) (groups s))
        (map (fun e => let '(a, k, t) := e in (a, k, moved t (into (group_of t)))) (awaiting s))
        (map (fun e => (into (fst e), snd e)) (choices s))
        (aside s) (verdicts s) (conflicts s) (faulted s) (mode_of s).

(* A group kept: its layer joined into the group around, what it made and
   posted and what is still inside it moved there. Where a join refuses,
   the group around meets the conflict. *)
Definition keep (s : state) g (v : value) :=
  let u := up_of s g in
  match join_into s u g with
  | inr (f, w) => met_conflict s u (Conflict (Clash f (match held s u f with Some o => holds o | None => holds w end) (holds w))
                                         (match held s u f with Some o => told_by o | None => [] end) (told_by w)) (Some (OnFact f))
  | inl s1 =>
      let s2 := edit_group s1 u (fun h => with_posted h (filter (fun a => negb (existsb (act_eqb a) (posted h))) (posted_of s g) ++ posted h)) in
      let s3 := fold_left (fun s' x => made_in s' u x) (made_of s g) s2 in
      let s4 := rehomed s3 g u in
      let s5 := State (tasks s4) (filter (fun h => negb (same_path (gid h) g)) (groups s4)) (awaiting s4) (choices s4)
                      (filter (fun e => negb (same_path (trial_of e) g)) (aside s4)) (verdicts s4) (conflicts s4) (faulted s4) (mode_of s4) in
      resume s5 g (Ok v) (match kind_at s g with Frame | Try _ => Some (match find_group s g with Some h => ends h | None => [] end) | _ => None end)
  end.

(* ------------------------------------------------------------ the step of a task *)

(* A required answer agrees where the question's join takes the two as
   one. *)
Definition agrees (q : question) (a : value) (r : result) : bool :=
  match r with Ok w => match answer_join L q a w with Some _ => true | None => false end | Refused _ => false end.

Definition round_kept (h : group) : bool :=
  match kind_of_group h, main h with
  | Round q x _, Some (Ok v) => match answer_join L q x v with Some y => value_eqb y x | None => false end
  | _, _ => false
  end.

(* A task returns [r] to its top frame. *)
Definition back_to (s : state) (i : nat) (t : task) (r : result) : state :=
  match stack t with
  | [] => replace s i []
  | Back k op nm :: rest =>
      replace s i [Task (k r) rest op (group_of t) (advance nm) (works_for t) (origin_of t) (depends t)]
  | MainOf g :: _ =>
      match find_group s g with
      | Some h =>
          let h' := with_main h r (name t) in
          let s1 := set_group (replace s i []) h' in
          match r with Ok v => if round_kept h' then keep s1 g v else s1 | Refused _ => s1 end
      | None => replace s i []
      end
  | RequireOf q a :: _ =>
      if agrees q a r then replace s i []
      else met_conflict (replace s i []) (group_of t) (Conflict (Unmet q a) (sources_of t) []) None
  | EquationOf a b about :: _ =>
      match r, about with
      | Ok _, _ => replace s i []
      | Refused _, Some x => with_fault (replace s i []) (OneHoleTwoUnknowns x)
      | Refused _, None => met_conflict (replace s i []) (group_of t) (Conflict (Unequal a b) (sources_of t) []) None
      end
  | ActionOf _ :: _ => replace s i []
  | BlockOf b :: _ => let s1 := replace s i [] in keep (with_verdicts s1 ((b, r) :: verdicts s1)) (group_of t) (Value 0)
  end.

(* [t] at [i] asks [q]: answered at once where [q] is open above it, else
   its rule runs under it; a question that assumes something of itself
   runs its rule in a round. *)
Definition enter_rule (s : state) (i : nat) (t : task) (q : question) (k : result -> prog) : state :=
  match assoc question_eqb (asked t) q with
  | Some (Some a) => replace s i [goes_on t (k (Ok a))]
  | Some None => replace s i [goes_on t (k (Refused taken_back))]
  | None =>
      let at_ := 0 :: name t in
      let back := Back k (asked t) (name t) in
      match assumption L q with
      | None =>
          replace s i [Task (rule L q) (back :: stack t) ((q, None) :: asked t) (group_of t) at_ (works_for t) (origin_of t) (depends t)]
      | Some x =>
          let start := Task (rule L q) [MainOf at_] ((q, Some x) :: asked t) at_ at_ (works_for t) (origin_of t) (depends t) in
          let s1 := replace s i [] in
          State (start :: tasks s1)
                (Group at_ (group_of t) (Round q x start) (run_place t) [] [] [] [] None [] [] [] [] :: groups s1)
                ((at_, fun r => Ret r, Task (Ret (Ok x)) (back :: stack t) (asked t) (group_of t) (name t) (works_for t) (origin_of t) (depends t))
                   :: awaiting s1)
                (choices s1) (aside s1) (verdicts s1) (conflicts s1) (faulted s1) (mode_of s1)
      end
  end.

(* An attempt of [t] opens a group: a block's try where it is the first
   step of the block's question, else a frame. *)
Definition attempted (s : state) (i : nat) (t : task) (body : prog) (k : result -> prog) : state :=
  let n := advance (name t) in
  let g := group_of t in
  let first := match name t with 0 :: _ => true | _ => false end in
  let try_ := match kind_at s (frame_of s g) with OfBlock _ => Nat.eqb (length (asked t)) 1 && first | _ => false end in
  let s1 := replace s i [] in
  State (Task body [MainOf n] (asked t) n n (works_for t) (origin_of t) (depends t) :: tasks s1)
        (Group n g (if try_ then Try (works_for t) else Frame) (run_place t) [] [] [] [] None [] [] [] [] :: groups s1)
        ((n, k, Task (program t) (stack t) (asked t) g (advance n) (works_for t) (origin_of t) (depends t)) :: awaiting s1)
        (choices s1) (aside s1) (verdicts s1) (conflicts s1) (faulted s1) (mode_of s1).

(* A task of a choice's run: its attempts are trials. *)
Definition choosing (t : task) : bool :=
  match origin_of t with Performing a => Nat.ltb 0 (stage L a) | _ => false end.
Definition opener (t : task) : bool :=
  match program t with Attempt _ _ => choosing t | _ => false end.

Definition answering (t : task) : bool :=
  match program t, stack t with
  | Ret _, [BlockOf _] => true
  | Ret _, MainOf g :: _ => negb (same_path (group_of t) g)
  | _, _ => false
  end.

(* The holes a value names, as told. *)
Fixpoint holes_in (fuel : nat) (v : value) : list hole :=
  match fuel with
  | 0 => []
  | S n => match shape_of L v with
           | IsHole x => [x]
           | HeadOver _ ps => flat_map (holes_in n) ps
           | _ => []
           end
  end.

(* What a read by threshold answers: the program it goes on with, and
   where what it read comes from; None where it waits. A fact at least a
   value; a fact's final value; a hole's own imitation at its class's
   head; a decided hole's value. What met a conflict in the explanation
   is never read. *)
Definition read (s : state) (t : task) : option (prog * list source) :=
  let g := group_of t in
  match program t with
  | AtLeast f v k =>
      if conflicting_in s g (OnFact f) then None else
      match seen s t f with
      | Some w => match join L f v (holds w) with
                  | Some u => if value_eqb u (holds w) then Some (k, told_by w) else None
                  | None => None
                  end
      | None => None
      end
  | FinalValue f k =>
      if conflicting_in s g (OnFact f) then None else
      match seen s t f with
      | Some w => if is_final L f (holds w) then Some (k (holds w), told_by w) else None
      | None => None
      end
  | HeadOf x k =>
      if conflicting_in s g (OnHole (root_of s g x)) then None else
      match class_head s g x with Some (h, n) => Some (k (imitation x h n), []) | None => None end
  | Bound x k =>
      match assoc hole_eqb (store_at s g) (decided_hole x) with
      | Some w => Some (k (holds w), told_by w)
      | None => None
      end
  | _ => None
  end.

(* One step of a task; None where it waits. *)
Definition step_task (s : state) (i : nat) (t : task) : option state :=
  let g := group_of t in
  match program t with
  | Ret r =>
      match stack t with
      | [BlockOf _] =>
          (* a block's question answers once nothing else of the block runs,
             from the block's own group: one a trial took waits to be given
             back *)
          if existsb (fun e => negb (Nat.eqb (fst e) i) && within s (group_of (snd e)) g) (indexed (tasks s))
             || existsb (fun h => strictly s (gid h) g) (groups s)
             || existsb (fun e => within s (fst e) g) (choices s)
             || negb (same_path (up_of s g) [])
          then None else Some (back_to s i t r)
      | MainOf g' :: _ => if same_path g g' then Some (back_to s i t r) else None
      | _ => Some (back_to s i t r)
      end
  | Ask q k => Some (enter_rule s i t q k)
  | Require q a k =>
      Some (replace s i [goes_on t k; Task (Ask q (fun r => Ret r)) [RequireOf q a] (asked t) g (name t) (works_for t) (origin_of t) (depends t)])
  | AtLeast _ _ _ | FinalValue _ _ | Bound _ _ =>
      match read s t with Some (p, from) => Some (replace s i [reading t p from]) | None => None end
  | HeadOf x _ =>
      (* x's imitation meets the value of its class at that head: entailed,
         and what joins x's parts to the class; x itself is not told, so a
         decided hole is read as any *)
      match read s t with
      | Some (p, _) =>
          let s1 := edit_group (replace s i [stays t p]) g (fun k => with_heads_read k (x :: heads_read k)) in
          match class_head s g x with
          | Some (h, n) =>
              let i0 := imitation x h n in
              match least_by (value_before L) (filter (fun v => match shape_of L v with HeadOver h' _ => head_eqb h h' | _ => false end) (class_values s g x)) with
              | Some w => if value_eqb w i0 then Some s1
                          else Some (meet_one tell_fuel (make_parts s1 g x h n) g (Teller (sources_of t) None) i0 w)
              | None => Some s1
              end
          | None => Some s1
          end
      | None => None
      end
  | MakeHole w k =>
      let x := Described (works_for t) (Opened w) in Some (replace (made_in s g x) i [goes_on t (k x)])
  | MakeDecided w k =>
      let x := DecidedHole (works_for t) w in Some (replace (made_in s g (decided_hole x)) i [goes_on t (k x)])
  | Tell x v k =>
      (* a tell that names a hole made nowhere around waits until it is *)
      if forallb (made_around s g) (x :: holes_in (S (length (store_at s g)) * 64) v)
      then let about := match origin_of t with Equating _ _ x' => x' | _ => None end in
           Some (equated tell_fuel (replace s i [stays t k]) g (Teller (sources_of t) about) (of_hole L x) v)
      else None
  | TellFact f v k =>
      let c := Conflict (Clash f (match held s g f with Some o => holds o | None => v end) v)
                        (match held s g f with Some o => told_by o | None => [] end) (sources_of t) in
      if takes_tell s g f then
        match told_in s g f (Told v (sources_of t) None) with
        | Some s1 => Some (replace s1 i [stays t k])
        | None => Some (met_conflict (replace s i [stays t k]) g c (Some (OnFact f)))
        end
      else if negb (block_eqb (owner L f) (works_for t)) then Some (met_conflict (replace s i [stays t k]) g c (Some (OnFact f)))
      else
        (* the block's own fact in an attempt inside its try is asked *)
        match held s g f with
        | Some w => match join L f (holds w) v with
                    | None => Some (met_conflict (replace s i [stays t k]) g c (Some (OnFact f)))
                    | Some u => if value_eqb u (holds w) then Some (replace s i [stays t k]) else None
                    end
        | None => None
        end
  | Decide x v k =>
      if made_around s g (decided_hole x) then Some (decide (replace s i [stays t k]) g (sources_of t) x v) else None
  | Post a k =>
      if posted_around s g (Performed a) then Some (replace s i [goes_on t k])
      else let s1 := posting s g (Performed a) in
           if Nat.eqb (stage L a) 0
           then Some (replace s1 i [goes_on t k; Task (perform L a) [ActionOf a] [] g (0 :: g) (works_for t) (Performing a) (depends t)])
           else Some (with_choices (replace s1 i [goes_on t k]) ((g, a) :: choices s1))
  (* an attempt in a choice's run is a trial, opened by its attempt's
     group once it is settled (`own_step`) *)
  | Attempt body k => if choosing t then None else Some (attempted s i t body k)
  (* read at a barrier: `freeze` and `not_proved` answer them *)
  | SettledValue _ _ | WholeValue _ _ => None
  end.

(* ------------------------------------------------------------ stability *)

(* What a waiting task waits on. *)
Definition waits_on (s : state) (t : task) : list target :=
  let g := group_of t in
  match program t with
  | AtLeast f _ _ | FinalValue f _ | TellFact f _ _ | WholeValue f _ => [OnFact f]
  | HeadOf x _ | SettledValue x _ => [OnHole (root_of s g x)]
  | Bound x _ | Decide x _ _ => [OnHole (decided_hole x)]
  | Tell x v _ => map OnHole (filter (fun y => negb (made_around s g y)) (x :: holes_in (S (length (store_at s g)) * 64) v))
  | _ => []
  end.
Definition can_step (s : state) (i : nat) (t : task) : bool := match step_task s i t with Some _ => true | None => false end.
Definition has_left (s : state) (x : target) : bool := match x with OnFact f => gone s (owner L f) | OnHole _ => false end.

(* Nothing inside [g] can step, and nothing outside [home] can still wake
   a task inside it: each waits on something made inside [home], or of a
   block that has left, or on what met a conflict. *)
Definition stable_in (s : state) g home : bool :=
  forallb (fun e => let '(i, t) := e in
                    negb (within s (group_of t) g) ||
                    (negb (can_step s i t) &&
                     (answering t || opener t ||
                      existsb (fun x => made_inside s home x || has_left s x || conflicting_in s (group_of t) x) (waits_on s t))))
          (indexed (tasks s)) &&
  forallb (fun h => negb (within s (gid h) g) ||
                    match script_of s (gid h) with Pending xs => forallb (fun x => made_inside s home (OnHole x)) xs | Entailed => true end)
          (groups s).
Definition stable (s : state) g : bool := stable_in s g (frame_of s g).
Definition stable_alone (s : state) g : bool := stable_in s g g.

(* A round that cannot take its step yet. *)
Definition throws (h : group) : bool :=
  match kind_of_group h, main h with
  | Round q x _, Some (Ok v) => match answer_join L q x v with Some y => negb (value_eqb y x) | None => true end
  | Round _ _ _, Some (Refused _) => true
  | _, _ => false
  end.
Definition deferring (s : state) (h : group) : bool :=
  match kind_of_group h, main h with
  | Round _ _ _, None => true
  | Round _ _ _, Some _ =>
      throws h && negb (stable_alone s (gid h) &&
                        forallb (fun x => negb (strictly s (gid x) (gid h)) || negb (stable s (gid x))) (groups s))
  | _, _ => false
  end.

(* A round whose answer moved: cleared, and the next starts from the
   joined answer. *)
Definition again (s : state) g (q : question) (y : value) (start : task) :=
  let begun := Task (program start) (stack start) ((q, Some y) :: tl (asked start)) g (name start) (works_for start)
                    (origin_of start) (depends start) in
  let s1 := cleared s g in
  State (begun :: tasks s1) (Group g (up_of s g) (Round q y begun) (run_place start) [] [] [] [] None [] [] [] [] :: groups s1)
        (awaiting s1) (choices s1) (aside s1) (verdicts s1) (conflicts s1) (faulted s1) (mode_of s1).

(* ------------------------------------------------------------ trials *)

(* A trial [n] opened in [g] for the choice [a]: it takes what is inside
   [g], sets a copy aside to give back where it fails, and runs [body].
   Nothing of [g] runs beside it (Oz's search runs a clone). *)
Definition opened_trial (s : state) g n (a : action) (body : task) (waiting : option waiter) : state :=
  let x := strictly s in
  let ins y := within s y g in
  let saved := Saved (filter (fun u => ins (group_of u)) (tasks s))
                     (filter (fun h => x (gid h) g) (groups s))
                     (filter (fun e => x (fst (fst e)) g) (awaiting s))
                     (filter (fun e => ins (fst e)) (choices s))
                     (filter (fun e => x (trial_of e) g) (aside s)) in
  let s1 := rehomed s g n in
  State (body :: tasks s1)
        (Group n g (Trial a) (place_of_action L a) [] [] [] [] None [] [] [] [] :: groups s1)
        (match waiting with Some w => w :: awaiting s1 | None => awaiting s1 end)
        (choices s1) (Aside n saved :: aside s1) (verdicts s1) (conflicts s1) (faulted s1) (mode_of s1).

(* The trial of the choice [a] posted in [c]: the choice's run is its
   body. *)
Definition open_trial (s : state) (c : list nat) (a : action) : state :=
  let n := 0 :: c in
  opened_trial s c n a (Task (perform L a) [MainOf n] [] n (0 :: n) (block_around s c) (Performing a) (map AfterConflict (conflicts s))) None.

(* An attempt of a choice's run, at [i]: a trial in the attempt's group,
   which the attempt waits for. A candidate a choice tries is kept or
   given back as a whole, with every later choice it holds. *)
Definition open_candidate (s : state) (i : nat) (t : task) (body : prog) (k : result -> prog) (a : action) : state :=
  let n := advance (name t) in
  let g := group_of t in
  opened_trial (replace s i []) g n a (Task body [MainOf n] (asked t) n (0 :: n) (works_for t) (origin_of t) (depends t))
               (Some (n, k, Task (program t) (stack t) (asked t) g (advance n) (works_for t) (origin_of t) (depends t))).

Definition least_at {A} (ok : A -> bool) (lt : A -> A -> bool) (l : list A) : option nat :=
  option_map fst (least (fun a b => lt (snd a) (snd b)) (filter (fun e => ok (snd e)) (indexed l))).


(* ------------------------------------------------------------ a group's own steps *)

(* The steps a settled group takes that read only its own work: give its
   body's refusal; keep a trial whose body answered (one that holds to the
   end only once no choice is left in it); start a round again whose
   answer moved; keep a group whose body answered with nothing left in
   it. *)
Definition own_step (s : state) g : option state :=
  match find_group s g with
  | None => None
  | Some h => if deferring s h then None else
      let busy := existsb (fun t => within s (group_of t) g) (tasks s)
                  || existsb (fun x => strictly s (gid x) g) (groups s) in
      let choices_left := existsb (fun e => within s (fst e) g) (choices s) in
      let waited_for := existsb (fun e => same_path (fst (fst e)) g) (awaiting s) in
      match least_at (fun t => same_path (attempt_of s (group_of t)) g && opener t) (fun a b => earlier (name a) (name b)) (tasks s) with
      | Some i =>
          match nth_error (tasks s) i with
          | Some t => match program t, origin_of t with
                      | Attempt body k, Performing a => Some (open_candidate s i t body k a)
                      | _, _ => None end
          | None => None
          end
      | None =>
      match main h, kind_of_group h with
      (* a choice's run that found no answer fails the attempt around it *)
      | Some (Refused d), Trial a =>
          if waited_for then Some (ended s g (Refused d))
          else Some (met_conflict (ended s g (Refused d)) (up_of s g) (Conflict (Unanswered a) [] []) None)
      | Some (Refused d), _ => Some (ended s g (Refused d))
      | Some (Ok v), Trial a => if holds_to_end L a && choices_left then None else Some (keep s g v)
      | Some (Ok v), Round q x start =>
          match answer_join L q x v with
          | Some y => Some (again s g q y start)
          | None => Some (ended s g (Refused taken_back))
          end
      | Some (Ok v), _ => if negb (busy || choices_left) then Some (keep s g v) else None
      | None, _ => None
      end
      end
  end.

(* ------------------------------------------------------------ a barrier's decision *)

Definition is_barrier (s : state) g := match kind_at s g with Try _ | OfBlock _ | Trial _ => true | _ => false end.

(* The order of choices: the least stage, then the earliest place, then
   the order by structure. *)
Definition choice_before (a b : action) : bool :=
  Nat.ltb (stage L a) (stage L b) ||
  (Nat.eqb (stage L a) (stage L b) &&
   (placed_lt (place_of_action L a) (place_of_action L b) ||
    (placed_eqb (place_of_action L a) (place_of_action L b) && action_before L a b))).

(* What [t], inside [g], waits to read at a barrier, with the group that
   answers it: a fact read whole; a hole's settled value; the head of a
   class whose values no head takes apart. The innermost group on [t]'s
   line inside [g], but a round, where it was told or made. *)
Definition reads_whole (s : state) g (t : task) : option (list nat * target) :=
  let at_ x := option_map (fun y => (y, x))
                 (find (fun y => within s y g && negb (is_round s y) &&
                                 match x with OnHole z => made_around s y z | OnFact f => takes_tell s y f end)
                       (chain s (group_of t))) in
  match program t with
  | WholeValue f _ => match whole L f with Some _ => at_ (OnFact f) | None => None end
  | SettledValue x _ => match at_ (OnHole x) with
                        | Some (y, z) => match settled_value s y x with Some _ => Some (y, z) | None => None end
                        | None => None end
  | HeadOf x _ =>
      let vs := class_values s (group_of t) x in
      match vs with
      | _ :: _ => if forallb (fun v => match shape_of L v with Other => true | _ => false end) vs then at_ (OnHole x) else None
      | [] => None
      end
  | _ => None
  end.
Definition frozen_now (s : state) y (x : target) : option value :=
  match x with OnHole z => settled_value s y z | OnFact f => held_whole s y f end.
Definition answered (s : state) y (x : target) (v : value) (t : task) : task :=
  let after := map AfterConflict (conflicts s) in
  if negb (within s (group_of t) y) then t else
  match program t, x with
  | WholeValue f k, OnFact f' => if fact_eqb f f' then reading t (k v) after else t
  | SettledValue z k, OnHole z' => if hole_eqb z z' then reading t (k (Some v)) after else t
  | HeadOf z k, OnHole z' => if hole_eqb z z' then reading t (k v) after else t
  | _, _ => t
  end.
(* [y] freezes [x] at what it holds, and every reader inside [y] reads it. *)
Definition freeze (s : state) (e : list nat * target) : state :=
  let '(y, x) := e in
  match find_group s y, frozen_now s y x with
  | Some h, Some v =>
      let s1 := if existsb (fun e => target_eqb (fst e) x) (frozen h) then s else set_group s (with_frozen h ((x, v) :: frozen h)) in
      with_tasks s1 (map (answered s y x v) (tasks s1))
  | _, _ => s
  end.

(* A settled read of a hole that leads to no value: "not proved". *)
Definition reads_open (s : state) g (t : task) : bool :=
  match program t with
  | SettledValue x _ => existsb (fun y => within s y g && negb (is_round s y) && made_around s y x
                                         && match settled_value s y x with Some _ => false | None => true end)
                                (chain s (group_of t))
  | _ => false
  end.
Definition run_before (a b : task) : bool :=
  placed_lt (run_place a) (run_place b) ||
  (placed_eqb (run_place a) (run_place b) &&
   match run_action a, run_action b with Some x, Some y => action_before L x y | Some _, None => true | _, _ => false end).
(* The groups a stuck [g] refuses: those inside it with nothing open
   inside, a trial counted whole; or [g] itself. *)
Definition stuck_inside (s : state) g : list (list nat) :=
  if through s g then [g] else
  let inner := filter (fun h => strictly s (gid h) g) (groups s) in
  let hidden h := existsb (fun x => through s (gid x) && strictly s h (gid x)) inner in
  let leaf h := through s h || negb (existsb (fun x => strictly s (gid x) h) inner) in
  match filter (fun h => leaf h && negb (hidden h)) (map gid inner) with [] => [g] | l => l end.
Definition opened_at_of (s : state) g := match find_group s g with Some h => opened_at h | None => None end.
Definition waited (s : state) g : list target :=
  flat_map (waits_on s) (filter (fun t => within s (group_of t) g) (tasks s)).
(* Every stuck group at the least place, refused at once. *)
Definition refuse_stuck (s : state) (gs : list (list nat)) : state :=
  match least (fun a b => placed_lt (opened_at_of s a) (opened_at_of s b)) gs with
  | None => s
  | Some first =>
      let at_least := filter (fun c => placed_eqb (opened_at_of s c) (opened_at_of s first)) gs in
      fold_left (fun s' c => let s'' := match mode_of s' with
                                        | Explaining => with_conflicts s' (Conflict (Stuck (waited s' c)) (map AfterConflict (conflicts s')) [] :: conflicts s')
                                        | Running => s' end in
                             drop s'' c) at_least s
  end.

(* The decision of a settled barrier: the first that applies. Each reads
   an absence. *)
Definition barrier_step (s : state) g : option state :=
  match least (fun a b => choice_before (snd a) (snd b)) (filter (fun e => within s (fst e) g) (choices s)) with
  | Some (c, a) => Some (open_trial (with_choices s (filter (fun e => negb (same_path (fst e) c && action_eqb (snd e) a)) (choices s))) c a)
  | None =>
      match flat_map (fun t => if within s (group_of t) g then match reads_whole s g t with Some e => [e] | None => [] end else []) (tasks s) with
      | e :: es => Some (fold_left freeze (e :: es) s)
      | [] =>
          match least_at (fun t => within s (group_of t) g && reads_open s g t) run_before (tasks s) with
          | Some i => match nth_error (tasks s) i with
                      | Some t => match program t with
                                  | SettledValue _ k => Some (replace s i [reading t (k None) (map AfterConflict (conflicts s))])
                                  | _ => None end
                      | None => None
                      end
          | None => Some (refuse_stuck s (stuck_inside s g))
          end
      end
  end.

Definition ready_own (s : state) g := stable s g && match own_step s g with Some _ => true | None => false end.
Definition ready_barrier (s : state) g := stable s g && is_barrier s g && match own_step s g with Some _ => false | None => true end.
(* Settled: stable, and no group inside it has a step to take. *)
Definition settled (s : state) g : bool :=
  stable s g && forallb (fun h => negb (strictly s (gid h) g) || negb (ready_own s (gid h) || ready_barrier s (gid h))) (groups s).

(* ------------------------------------------------------------ faults and the end of a step *)

(* Every group whose view holds a cycle its group around does not fails,
   the earliest first. *)
Definition cycle_in (st : list (hole * told)) : option (hole * told) :=
  find (fun e => let '(x, v) := e in
                 match shape_of L (holds v) with
                 | HeadOver _ ps => occurs (S (length st) * S (length ps)) (filter (fun b => negb (hole_eqb (fst b) x)) st) x (holds v)
                 | _ => false end) st.
Definition refutation (s : state) g : option (hole * told) :=
  if same_path g [] then None else
  match cycle_in (store_at s g), cycle_in (store_at s (up_of s g)) with Some e, None => Some e | _, _ => None end.
Fixpoint refuted (fuel : nat) (s : state) : state :=
  match fuel with
  | 0 => s
  | S n => match least earlier (filter (fun g => match refutation s g with Some _ => true | None => false end) (map gid (groups s))) with
           | Some g => match refutation s g with
                       | Some (x, v) => refuted n (met_conflict s g (Conflict (Cycle x (holds v)) (told_by v) []) (Some (OnHole x)))
                       | None => s
                       end
           | None => s
           end
  end.
Definition step_ends (s : state) := refuted (S (length (groups s))) s.

(* A fault the state holds: a frozen read moved, or a class read by head
   holding two heads. *)
Definition fault_now (s : state) : option fault :=
  match find (fun e => let '(y, (x, v)) := e in negb (match frozen_now s y x with Some w => value_eqb w v | None => false end))
             (flat_map (fun h => map (fun e => (gid h, e)) (frozen h)) (groups s)) with
  | Some (y, (x, _)) => Some (FedBack x y)
  | None =>
      let readers := flat_map (fun h => map (fun x => (gid h, x)) (heads_read h)) (groups s) ++
                     flat_map (fun t => match program t with HeadOf x _ => [(group_of t, x)] | _ => [] end) (tasks s) in
      (* two heads the language took as one: none of the class's equations
         still runs, which may yet refuse *)
      let settling g x := let members := class_of s g false (of_hole L x) in
                          existsb (fun t => match stack t with
                                            | EquationOf a b _ :: _ => existsb (value_eqb a) members || existsb (value_eqb b) members
                                            | _ => false end) (tasks s) in
      match find (fun e => Nat.ltb 1 (length (heads_of s (fst e) (snd e))) && negb (settling (fst e) (snd e))) readers with
      | Some (g, x) => match heads_of s g x with (h, _) :: (k, _) :: _ => Some (TwoHeads x h k) | _ => None end
      | None => None
      end
  end.

(* ------------------------------------------------------------ the step *)

(* The steps of propagation: a task's, and a settled group's own. *)
Definition propagation_steps (s : state) : list state :=
  flat_map (fun e => match step_task s (fst e) (snd e) with Some s' => [s'] | None => [] end) (indexed (tasks s)) ++
  flat_map (fun h => if same_path (gid h) [] || negb (settled s (gid h)) then [] else
                     match own_step s (gid h) with Some s' => [s'] | None => [] end) (groups s).
(* The decisions: a settled barrier's, where it has no step of its own. *)
Definition decision_steps (s : state) : list state :=
  flat_map (fun h => if same_path (gid h) [] || negb (settled s (gid h) && ready_barrier s (gid h)) then [] else
                     match barrier_step s (gid h) with Some s' => [s'] | None => [] end) (groups s).

(* Every state the engine may step to. *)
Definition steps (s : state) : list state :=
  match faulted s with
  | Some _ => []
  | None => match fault_now s with
            | Some f => [with_fault s f]
            | None => map step_ends (propagation_steps s ++ decision_steps s)
            end
  end.

(* The start: each block's question asked once, by a task in a group of
   the block's own. Root's layer holds what is given. *)
Definition start (m : mode) (blocks : list block) (given : list (fact * value)) : state :=
  let bs := combine (seq 1 (length blocks)) blocks in
  State (map (fun e => Task (Ask (block_question L (snd e)) (fun r => Ret r)) [BlockOf (snd e)] [] [fst e] [fst e] (snd e) (Own (snd e)) []) bs)
        (map (fun e => Group [fst e] [] (OfBlock (snd e)) None [] [] [] [] None [] [] [] []) bs ++
         [Group [] [] Root None (map (fun e => (fst e, Told (snd e) [] None)) given) [] [] [] None [] [] [] []])
        [] [] [] [] [] None m.

(* Take the step [pick] says, of those there are: the search's and the
   Rust's evaluator. *)
Fixpoint run (fuel : nat) (pick : nat -> nat) (s : state) : state :=
  match fuel with
  | 0 => s
  | S n => match steps s with
           | [] => s
           | s0 :: _ as es => run n pick (match nth_error es (pick (length es)) with Some s' => s' | None => s0 end)
           end
  end.

End Engine.

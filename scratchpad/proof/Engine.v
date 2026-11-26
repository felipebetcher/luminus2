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
     a fact frozen whole (`WholeValue`), read once a barrier of the view
     froze it. The Rust lets only an action's run reach them. A settled
     read of a hole nothing told waits;
   - run a body until a stage (`KnownBy`): the body's answer, or "not
     known" where a barrier finds it still waiting once no choice before
     the stage of the frame's action is left. This is the one read of an
     absence a rule makes: a choice's run reads by its own stage by naming
     its own choice.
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
   and the index (`Part`). A layer holds the equations told in it as a
   set; a class is their closure, and every read reads a class alone
   ("the holes", below). A tell that joins two classes meets their
   canonical members: two values of one head are taken apart in the same
   step, down through every head; two heads are unequal there and then,
   since the language's equation of two heads refuses reading nothing
   (`value_laws`); any other pair (a value of shape `Other` or `Waits`)
   is the language's equation, run as a task, whose acceptance joins the
   two classes. So a class at rest holds one head at most. A read of a hole's head answers
   the hole's own imitation at the class's head, H over the parts
   (x, H, i), made in every group that made x: a function of x and the
   head alone (`HeadOf`). A decided hole is read by its decision, its
   rule's (`Bound`), and so is its head: the read waits for the decision,
   and where that is a head, reads it as it is, so its parts are the holes
   its rule wrote, and no part hole names one of them again; where it is
   no head, the class's imitation is read as any hole's. Its class is any
   class.

   Order. Propagation needs none. A barrier takes one decision, the first
   that applies: every read of a hole whose class holds a value is
   frozen, and every read of it in the view reads that, whenever it comes
   (`frozen_read`); else the least choice (stage, then place, then the
   order by structure) is taken, or the least frame is answered "not
   known" where no choice before its action is left; else a fact read
   whole is frozen; else the stuck groups at the least place are refused,
   at once.

   Blocks. Each block's question runs in a group of its own under Root. A
   block reads another's fact once that block has left (`seen`), and
   nothing else of it: a block that answers leaves with its facts, each a
   value read through its store, and a block refused leaves none; its
   holes and what it posted end with it (`leave`). So a barrier inside a
   block reads nothing another block writes but the facts it waits for.

   Faults of the rules end the run, in no order a rule can catch: a
   frozen fact moved (`FedBack`), a conflict at a hole that two makers
   side by side each made and told (`OneHoleTwoUnknowns`): a description
   that leaves out what tells two unknowns apart; and a value
   whose parts do not lie below it by the language's own measure
   (`Unmeasured`), where a walk down it cannot end. Of several faults
   a state holds, the least by structure is named.

   Explanation. A run in `Explaining` mode takes one of the steps
   `Running` may take, by the engine's own names (`explaining_step`),
   keeping where each tell comes from: the place of its run and the names
   of what that run read (`source`). A conflict in an attempt or a trial
   fails it as in `Running`. A conflict of a block's own work, its try or
   its group, is kept on the class or fact it met instead (`explained`):
   a read of that waits for ever, what is told of it after is taken in,
   and it rests on the conflicts met before it of what its run read.
   Whether it rests on one is read from what it carried when met, so
   nothing told after it makes it rest on another. Everything the
   explanation reads goes through the reader's chain, so no block reads
   another's conflicts. Where the work's store is discarded, a conflict
   is read through it (`resolved_here`); the roots are the conflicts that
   rest on no other. The engine refuses with a result of its own
   (`TakenBack`); a block that answers it meets the conflict `GivenUp`,
   so a refused block always leaves a conflict, whoever passed the
   refusal on.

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
  | HeadOver (h : head) (parts : list value)  (* one with another of h's key exactly where their parts are one and the language's equation holds of the two; never with another of another key *)
  | Other                                 (* compared only by the language's equation *)
  | Waits.                                (* its head waits on a hole; the language's equation tells it *)

(* What a run comes to: an answer, a rule's refusal, or the engine's
   (`TakenBack`): its attempt failed or was stuck, or its question was
   asked again inside itself with nothing assumed. A rule passes the
   engine's on; a block that answers it meets `GivenUp`. *)
Inductive result := Ok (v : value) | Refused (d : value) | TakenBack.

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
  | SettledValue (x : hole) (k : value -> prog)
  | WholeValue (f : fact) (k : value -> prog)
  (* runs [body] until the stage of [a]: [k] with what the body gives,
     where it gives it; [k None] where a barrier finds the body still
     waiting once no choice before [a] is left. The body is dropped there,
     and what it wrote stands, as any run's work does. *)
  | KnownBy (a : action) (body : prog) (k : option result -> prog).

(* ------------------------------------------------------------ the language *)

Record language := Language {
  shape_of : value -> shape;
  (* how deep a value goes: each of its parts lies below it (`value_laws`),
     so a walk down a value ends on this measure *)
  depth : value -> nat;
  rebuild : head -> list value -> value;
  (* what two values of one head share: the head with what the language's
     equation reads beside the parts left out, a level, a binder's name.
     Two values of one key are taken apart part by part and compared by
     the equation; two of two keys are never one *)
  head_key : head -> head;
  (* the head of a hole's imitation at a key: of that key, what the key
     leaves out the hole's own, so a read of a class's head reads only
     its key, never which value of it came first *)
  own_head : hole -> head -> head;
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
  (* where a question stands in the source, where it is about a part of
     it: the place a run of its rule tells at *)
  place_of_question : question -> option place;
  holds_to_end : action -> bool;
  (* the hole a choice is a way of finding, where it names one *)
  choice_hole : action -> option hole;
  (* the equation of two values the tell does not take apart *)
  equation : value -> value -> prog;
  (* the order by structure: variant, then field by field *)
  value_before : value -> value -> bool;
  action_before : action -> action -> bool;
}.

(* What the language promises of its values, its facts and its orders, and
   the net checks on the values it meets; with its equation's law
   (`equation_law`, after the engine), `laws`. *)
Definition strict_total {A} (lt : A -> A -> bool) : Prop :=
  (forall a, lt a a = false) /\
  (forall a b c, lt a b = true -> lt b c = true -> lt a c = true) /\
  (forall a b, lt a b = false -> lt b a = false -> a = b).
(* Two values of two keys, or of one key at two numbers of parts. *)
Definition unmatched (L : language) (a b : value) : bool :=
  match shape_of L a, shape_of L b with
  | HeadOver h xs, HeadOver k ys => negb (head_eqb (head_key L h) (head_key L k) && Nat.eqb (length xs) (length ys))
  | _, _ => false
  end.
Definition value_laws (L : language) : Prop :=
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
  strict_total (value_before L) /\ strict_total (action_before L) /\
  (* two keys, or one key at two numbers of parts, are never one: their
     equation refuses at once, reading nothing, so the tell meets them as
     unequal without running it *)
  (forall a b, unmatched L a b = true -> exists d, equation L a b = Ret (Refused d)) /\
  (* a value's parts lie below it *)
  (forall v h ps, shape_of L v = HeadOver h ps -> forall p, In p ps -> depth L p < depth L v) /\
  (* a key is its own key, and a hole's own head at a key is of that key *)
  (forall h, head_key L (head_key L h) = head_key L h) /\
  (forall x h, head_key L (own_head L x h) = head_key L h).

(* ------------------------------------------------------------ the parts of a state *)

(* What a wait is on. *)
Inductive target := OnFact (f : fact) | OnHole (x : hole).
Definition target_eqb (a b : target) :=
  match a, b with OnFact f, OnFact g => fact_eqb f g | OnHole x, OnHole y => hole_eqb x y | _, _ => false end.

(* What a conflict met. A conflict names no value: which two values of a
   class met first follows the order, and its places say where it comes
   from. *)
Inductive met :=
  | Clash (f : fact)                       (* a fact's join refused *)
  | Unequal                                (* a class the language's equation refused, or two decisions *)
  | Unmet (q : question) (a : value)       (* a required answer, answered otherwise *)
  | Cycle                                  (* a class that holds a value that reaches it *)
  | Stuck (waited : list target)           (* a group refused as stuck *)
  | Unanswered (a : action)                (* an action whose run found no answer: a choice's, or one of stage 0 *)
  | GivenUp.                               (* a block that answered the engine's refusal *)

(* What a run read: a value, read through its class, or a fact. *)
Inductive subject := OfValue (v : value) | OfFact (f : fact).

(* Where something comes from: the place of the run that told it, what
   that run read, the conflicts a decision it rests on was taken after,
   or, for a conflict, the block whose work met it. What was read is
   named, not copied: what it was told grows, and a copy would hold what
   it held when read, which follows the order. The explanation reads the
   names through the store at its end (`resolved_here`). *)
Inductive source := FromRun (at_ : option place) | ReadOf (x : subject) | AfterConflict (what : met) | InWork (b : block).
Inductive conflict := Conflict (what : met) (from : list source).
Definition what_of (c : conflict) : met := match c with Conflict w _ => w end.
Definition from_of (c : conflict) : list source := match c with Conflict _ l => l end.
(* The names a list of sources holds. *)
Definition reads_named (l : list source) : list subject := flat_map (fun x => match x with ReadOf y => [y] | _ => [] end) l.

(* What a layer holds of a fact, with where it comes from. *)
Record told := Told { holds : value; told_by : list source }.

(* An equality a layer holds: two values one, a hole being a value, in no
   order; where it comes from; and whether it is a decided hole's
   decision, its rule's. *)
Record equality := Equality { one : value; other : value; because : list source; by_rule : bool }.

(* The run a task belongs to. *)
Inductive origin := Own (b : block) | Performing (a : action) | Equating (a b : value) (about : option hole).

(* What an equation's run would write, kept in its frame until it
   accepts: a tell, a hole made, a hole's head read (with the head and
   its number of parts, which make its imitation), a fact told, an action
   posted, a decision. *)
Inductive kept_write :=
  | KeptTell (a b : value) | KeptMade (x : hole) | KeptRead (x : hole) (h : head) (n : nat)
  | KeptFact (f : fact) (v : value) | KeptPost (a : action) | KeptDecide (x : decided) (v : value).

(* What a task returns to. *)
Inductive frame :=
  | Back (k : result -> prog) (asked : list (question * option value)) (name : list nat)
  (* a round run inside an equation's run, in its task: the question, what
     it assumes, where it returns, and how many writes the run had kept
     when it began *)
  | RoundOf (q : question) (assumed : value) (k : result -> prog) (asked : list (question * option value)) (name : list nat) (mark : nat)
  | MainOf (g : list nat)
  | RequireOf (q : question) (a : value)
  | EquationOf (a b : value) (about : option hole) (kept : list kept_write)
  | ActionOf (a : action)
  | BlockOf (b : block)
  (* a choice's run that has written nothing yet: it reads and waits in
     the group the choice was posted in, and its trial is opened where it
     first writes *)
  | ChoiceOf (a : action)
  (* a body run until the stage of [a] (`KnownBy`): it returns to [k],
     with the questions open where it began; the body goes on in the
     run's own names, as it opens no question *)
  | KnownByOf (a : action) (k : option result -> prog) (asked : list (question * option value)).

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

(* What a group's body came to: an answer, or a conflict, the top of the
   group's lattice, which no later answer moves. *)
Inductive outcome := Answered (r : result) | Failed.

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
  equations : list equality;                (* what was told in it of the holes *)
  made : list hole;                         (* the holes made in it *)
  posted : list act;
  main : option outcome;                    (* what its body came to *)
  ends : list nat;                          (* where its body ended *)
  frozen : list (target * value);           (* what it froze at a barrier *)
  met_here : list (conflict * option subject);  (* in the explanation: the conflicts of a block's own work, with what each met *)
  kept_makers : list hole;                  (* holes a maker described that a group kept into this one made *)
  trials_given_up : list (hole * conflict);        (* in the explanation: the cause of each choice's trial given up inside it, with the hole the choice was for *)
  for_hole : option hole;                   (* of a choice's trial, the hole its cause is for (`cause_hole`) *)
}.

Definition waiter := (list nat * (result -> prog) * task)%type.
Definition chosen := (list nat * action)%type.   (* a choice posted, and the group it was posted in *)

Inductive saved := Saved (ts : list task) (gs : list group) (ws : list waiter) (cs : list chosen) (xs : list set_aside)
with set_aside := Aside (trial : list nat) (what : saved).
Definition trial_of (e : set_aside) := match e with Aside x _ => x end.

Inductive fault :=
  | FedBack (f : target) (frozen_in : list nat)
  | OneHoleTwoUnknowns (x : hole)
  | Unmeasured (v : value).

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
Definition with_fault s f := State [] (groups s) [] [] [] (verdicts s) (conflicts s) (Some f) (mode_of s).

(* ------------------------------------------------------------ lists and names *)

Fixpoint assoc {A B} (eqb : A -> A -> bool) (l : list (A * B)) (k : A) : option B :=
  match l with [] => None | (k', v) :: rest => if eqb k k' then Some v else assoc eqb rest k end.
Fixpoint same_path (a b : list nat) : bool :=
  match a, b with [], [] => true | x :: a', y :: b' => Nat.eqb x y && same_path a' b' | _, _ => false end.
(* A name is a position in a run, read from the right: the run's own name,
   then the position in it. A step that names advances the position by two,
   so a position is even; an action's run is named under the odd mark 1
   and the action, an equation's under 3 and its two values, and a trial
   of a group under 5, so no two runs share a name and every group a step
   opens has a name no group holds (`well_formed`). *)
Definition advance (p : list nat) : list nat := match p with h :: t => S (S h) :: t | [] => [2] end.
Definition word_of_value (v : value) : nat := match v with Value w => w end.
Definition word_of_action (a : action) : nat := match a with Action w => w end.
Definition without {A} (i : nat) (l : list A) := firstn i l ++ skipn (S i) l.
Definition indexed {A} (l : list A) := combine (seq 0 (length l)) l.
Definition least {A} (lt : A -> A -> bool) (l : list A) : option A :=
  fold_left (fun acc x => match acc with Some y => if lt x y then Some x else acc | None => Some x end) l None.
(* What a word of a name holds, read from the run's name outward: the
   name of a block's run, a position or a mark, the action of a run under
   the mark 1, or the values of an equation under 3, the first of two or
   the last. *)
Inductive name_word := RunWord | PositionWord | ActionWord | ValueWord (first : bool).
Definition after_word (k : name_word) (h : nat) : name_word :=
  match k with
  | PositionWord => if Nat.eqb h 1 then ActionWord else if Nat.eqb h 3 then ValueWord true else PositionWord
  | ValueWord true => ValueWord false
  | _ => PositionWord
  end.
(* A list read as a set: in the order [lt], each once, where [lt] is
   strict and total. What a list holds, named so, reads no order it was
   built in. *)
Fixpoint insert_by {A} (lt : A -> A -> bool) (x : A) (l : list A) : list A :=
  match l with
  | [] => [x]
  | y :: rest => if lt y x then y :: insert_by lt x rest else if lt x y then x :: l else l
  end.
Definition as_set {A} (lt : A -> A -> bool) (l : list A) : list A := fold_right (insert_by lt) [] l.
(* The order of what the language names by a word and gives no order of
   its own: the word's, a function of what it names. *)
Definition fact_before (a b : fact) := match a, b with Fact x, Fact y => Nat.ltb x y end.

Section Engine.
Variable L : language.

(* The engine's own order of its names: what is earlier in the run. A
   number by its value; an action or a value by the language's order by
   structure, never by its word: a word says nothing of what it names but
   that it is that, so its order would be the order a language first met
   its values in, which a run before this one may have decided. Two names
   agree up to where they differ, so they read the word there alike. *)
Fixpoint earlier_from (k : name_word) (p q : list nat) : bool :=
  match p, q with
  | [], _ :: _ => true
  | h :: t, h' :: t' =>
      if Nat.eqb h h' then earlier_from (after_word k h) t t'
      else match k with
           | ActionWord => action_before L (Action h) (Action h')
           | ValueWord _ => value_before L (Value h) (Value h')
           | _ => Nat.ltb h h'
           end
  | _, _ => false
  end.
Definition earlier (p q : list nat) := earlier_from RunWord (rev p) (rev q).

(* Where a run stands: at the innermost question it answers that the
   language places, else at its action's place. A question's rule runs in
   its asker's task, so that is where a tell or a conflict is in the
   source, whoever asked. *)
Definition run_place (t : task) : option place :=
  match find (fun q => match place_of_question L q with Some _ => true | None => false end) (map fst (asked t)) with
  | Some q => place_of_question L q
  | None => match origin_of t with Performing a => place_of_action L a | _ => None end
  end.
Definition run_action (t : task) : option action :=
  match origin_of t with Performing a => Some a | _ => None end.
(* Targets in an order by structure: holes first, by their values, then
   facts. *)
Definition target_before (a b : target) : bool :=
  match a, b with
  | OnHole x, OnHole y => value_before L (of_hole L x) (of_hole L y)
  | OnHole _, OnFact _ => true
  | OnFact f, OnFact g => fact_before f g
  | OnFact _, OnHole _ => false
  end.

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
Definition layer_equations (s : state) g := match find_group s g with Some h => equations h | None => [] end.
Definition made_of (s : state) g := match find_group s g with Some h => made h | None => [] end.
Definition kept_makers_of (s : state) g := match find_group s g with Some h => kept_makers h | None => [] end.
Definition posted_of (s : state) g := match find_group s g with Some h => posted h | None => [] end.

(* The block whose work [g] is. *)
Definition block_around (s : state) g : block :=
  match find (fun x => match kind_at s x with Try _ | OfBlock _ => true | _ => false end) (chain s g) with
  | Some x => match kind_at s x with Try b | OfBlock b => b | _ => Block 0 end
  | None => Block 0
  end.

(* A group that met a conflict, or one inside it: nothing in it steps any
   more but its own end. *)
Definition is_failed (h : group) : bool := match main h with Some Failed => true | _ => false end.
Definition failed_at (s : state) g : bool :=
  existsb (fun x => match find_group s x with Some h => is_failed h | None => false end) (chain s g).
Definition failed_above (s : state) g : bool := negb (same_path (up_of s g) g) && failed_at s (up_of s g).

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

(* A fact as [g] sees it: the layers of its chain, from Root in, joined. *)
Definition joined (f : fact) (a b : told) : told :=
  match join L f (holds a) (holds b) with
  | Some v => Told v (told_by a ++ told_by b)
  | None => b
  end.
Definition held (s : state) g (f : fact) : option told :=
  fold_right (fun h acc =>
                match assoc fact_eqb (layer_facts s h) f, acc with
                | Some v, Some w => Some (joined f w v)
                | Some v, None => Some v
                | None, _ => acc
                end) None (chain s g).
(* A block's fact is seen by its own block, and by the others once it has
   left. *)
Definition seen (s : state) (t : task) (f : fact) : option told :=
  if block_eqb (owner L f) (works_for t) || gone s (owner L f) then held s (group_of t) f else None.
(* What [g] holds of a fact read whole. *)
Definition held_whole (s : state) g (f : fact) : option value :=
  match held s g f with Some v => Some (holds v) | None => whole L f end.

(* ------------------------------------------------------------ the holes

   A layer holds the equations told in it, in no order: pairs of values, a
   hole being a value. What a group's view holds one is their closure over
   the layers of its chain, a value's class (`class_of`). Every read of a
   hole reads its class and nothing else, so two orders that tell the same
   equations read alike, whichever was told first: the store is a set
   that only grows, an LVar.

   What the Rust keeps. Per view, a union-find over the values told, each
   root with the class's canonical member (`canonical`): the least of its
   values with a head where it has one, else the least of its values;
   whether it holds a second head, a head at another number of parts
   being another head; and whether it holds a value that waits and no
   head. A merge is the
   union's cost and one comparison of the two members, so the member is
   kept in O(1) per merge, a comparison costing the prefix two values
   share. Each class also keeps the groups inside the view that hold
   equations on it of their own. A tell costs one find per side, one
   union, and the consequences of that union (`equate`): one meeting of the
   two canonical members, in the view and in each group inside it that
   holds more of either class; a meeting is two values of one head taken
   apart part by part, or one equation of the language's, run as a task.
   No consequence walks a class. A read of a hole's head is one find and
   the class's head; of its settled value, one find per part read
   through, with the roots of the classes it is inside on the way down,
   where a class met again is not read through. Which member is canonical no read sees: the Rust may keep any
   value of the class's head, or the least. *)

Definition store_at (s : state) g : list equality := flat_map (layer_equations s) (chain s g).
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
(* The class of [v] in a list of equations: their closure from [v]. *)
Definition class_in (l : list equality) (v : value) : list value :=
  let eqs := map (fun e => (one e, other e)) l in equal_through (S (length eqs)) eqs [v].
Definition class_of (s : state) g (v : value) : list value := class_in (store_at s g) v.
Definition same_class (s : state) g (a b : value) : bool := existsb (value_eqb b) (class_of s g a).
Definition values_in (l : list value) : list value :=
  filter (fun u => match shape_of L u with IsHole _ => false | _ => true end) l.
Definition holes_of (l : list value) : list hole :=
  flat_map (fun u => match shape_of L u with IsHole x => [x] | _ => [] end) l.
Definition class_values (s : state) g (x : hole) : list value := values_in (class_of s g (of_hole L x)).

(* What met a conflict in the explanation, as [g]'s view reads it: a fact,
   or every value of a class that holds a value a conflict met. A read of
   it waits for ever. *)
Definition same_subject (s : state) g (x y : subject) : bool :=
  match x, y with
  | OfFact f, OfFact f' => fact_eqb f f'
  | OfValue v, OfValue w => same_class s g v w
  | _, _ => false
  end.
Definition entries_around (s : state) g : list (conflict * option subject) :=
  flat_map (fun h => match find_group s h with Some k => met_here k | None => [] end) (chain s g).
(* [x] met a conflict whose kind [kind] takes, in [g]'s view. *)
Definition marked_as (s : state) g (kind : met -> bool) (x : subject) : bool :=
  existsb (fun e => kind (what_of (fst e)) && match snd e with Some y => same_subject s g x y | None => false end)
          (entries_around s g).
Definition marked (s : state) g (x : subject) : bool := marked_as s g (fun _ => true) x.
Definition subject_of (x : target) : subject := match x with OnFact f => OfFact f | OnHole y => OfValue (of_hole L y) end.
Definition conflicting_in (s : state) g (x : target) : bool := marked s g (subject_of x).
Definition is_unequal (w : met) : bool := match w with Unequal => true | _ => false end.
Definition is_cycle (w : met) : bool := match w with Cycle => true | _ => false end.

(* The least of [l] by [lt], where [lt] orders by structure: a choice of
   one of several values that reads no order of the state. *)
Definition least_by {A} (lt : A -> A -> bool) (l : list A) : option A :=
  match l with [] => None | x :: rest => Some (fold_left (fun lo u => if lt u lo then u else lo) rest x) end.
(* The heads values have, each with its number of parts, each such pair
   once: a head at another number of parts is another head, so what the
   list holds is a function of the values as a set, and no value of a
   class is read for having been told first. *)
Definition heads_in (vs : list value) : list (head * nat) :=
  fold_left (fun acc v => match shape_of L v with
                          | HeadOver h ps => let k := head_key L h in
                                             if existsb (fun e => head_eqb (fst e) k && Nat.eqb (snd e) (length ps)) acc
                                             then acc else acc ++ [(k, length ps)]
                          | _ => acc end) vs [].
(* The key of a class's values, with their number of parts, where they
   have one: what a read of the class's head reads. *)
Definition the_head (vs : list value) : option (head * nat) := match heads_in vs with [e] => Some e | _ => None end.
Definition has_head (k : head) (v : value) : bool := match shape_of L v with HeadOver h' _ => head_eqb k (head_key L h') | _ => false end.
Definition heads_of (s : state) g (x : hole) := heads_in (class_values s g x).
(* No class of [g]'s view holds two heads: so is every view at rest, the
   tell meeting two heads as unequal (`equation_task`). *)
Definition one_head_in (s : state) g : Prop := forall v, length (heads_in (values_in (class_of s g v))) <= 1.
Definition class_head (s : state) g (x : hole) := the_head (class_values s g x).
(* The canonical member of a class's values: the least of those of its
   key, where it has one, else the least. *)
Definition canonical (vs : list value) : option value :=
  match the_head vs with
  | Some (h, _) => least_by (value_before L) (filter (has_head h) vs)
  | None => least_by (value_before L) vs
  end.

(* The imitation of [x] at the key [h] with [n] parts: [x]'s own head of
   that key over its parts, one value for each hole and key, the same in
   every order and whichever value of the key the class met first. *)
Definition imitation (x : hole) (h : head) (n : nat) : value :=
  rebuild L (own_head L x h) (map (fun i => of_hole L (Part x h i)) (seq 0 n)).

(* A value and every value below it, down its parts: the language's
   measure (`depth`) bounds the walk, each part lying below its value. *)
Fixpoint below_values (n : nat) (v : value) : list value :=
  match n with
  | 0 => [v]
  | S m => v :: match shape_of L v with HeadOver _ ps => flat_map (below_values m) ps | _ => [] end
  end.
Definition subterms (v : value) : list value := below_values (S (depth L v)) v.
(* Every value the equalities of a state name, with every value below one:
   the values a walk through the classes of any view can meet, so the
   measure of such a walk, each round of which meets one more. *)
Definition store_values (s : state) : list value :=
  flat_map (fun h => flat_map (fun e => [one e; other e]) (equations h)) (groups s).
Definition universe (s : state) (vs : list value) : list value := flat_map subterms (vs ++ store_values s).

(* The value [v]'s class settles at in [g]: where it has a head, its
   canonical member with each part read through; else its least value;
   else, where it holds no value, its least hole. [above] holds a value
   of each class the walk is inside: a class met again there settles at
   its canonical member, not read through. So the walk ends on the
   classes it reads, each met once on a way down, and its answer is a
   function of them alone. *)
Fixpoint settled_in (fuel : nat) (s : state) g (above : list value) (v : value) : value :=
  let cl := class_of s g v in
  match fuel, canonical (values_in cl) with
  | S m, Some c =>
      match the_head (values_in cl), shape_of L c with
      | Some _, HeadOver h ps =>
          if existsb (fun u => existsb (value_eqb u) cl) above then c
          else rebuild L h (map (settled_in m s g (v :: above)) ps)
      | _, _ => c
      end
  | _, Some c => c
  | _, None => match least_by (value_before L) cl with Some u => u | None => v end
  end.
(* [v] read through [g]'s classes: each hole in it, and [v] itself,
   settled. Each class on a way down holds a value of the universe, and
   no two of them are one, so the fuel is never what ends the walk. *)
Definition value_settled (s : state) g (v : value) : value :=
  settled_in (S (length (universe s [v]))) s g [] v.
(* The value [x] is settled at in [g]; none where its class holds no
   value. *)
Definition settled_value (s : state) g (x : hole) : option value :=
  match class_values s g x with
  | [] => None
  | _ => Some (value_settled s g (of_hole L x))
  end.

(* The other side of an equation that names [x] as one. *)
Definition is_side (x : hole) (e : equality) : option value :=
  if value_eqb (one e) (of_hole L x) then Some (other e)
  else if value_eqb (other e) (of_hole L x) then Some (one e) else None.
(* The hole an equality its rule decided is of, and its value: the hole
   is on either side, as `oriented` put it. *)
Definition decided_side (e : equality) : option (hole * value) :=
  match shape_of L (one e), shape_of L (other e) with
  | IsHole x, _ => Some (x, other e)
  | _, IsHole x => Some (x, one e)
  | _, _ => None
  end.
(* The decision of [x] an equality holds: its value, where the equality
   was decided by rule and its hole is [x]. *)
Definition decision_in (x : hole) (e : equality) : option value :=
  if by_rule e then match decided_side e with Some (y, v) => if hole_eqb x y then Some v else None | None => None end
  else None.
(* A decided hole's decision in [g]'s view: what its rule told in the
   innermost layer that decides it, where every decision of it there
   agrees; none where two disagree, which is a conflict
   (`two_decisions`) that no order of telling settles. *)
Definition decision_of (s : state) g (x : hole) : option value :=
  let decisions h := flat_map (fun e => match decision_in x e with Some w => [w] | None => [] end) (layer_equations s h) in
  match find (fun h => match decisions h with [] => false | _ => true end) (chain s g) with
  | Some h => match decisions h with w :: rest => if forallb (value_eqb w) rest then Some w else None | [] => None end
  | None => None
  end.

(* How [x]'s head is read in [g]: a decided hole by its decision, where
   that is a head, which names its parts; else by the imitation at the
   class's head. None where it waits: a decided hole for its decision, any
   other for a head. *)
Inductive head_read := HeadOfDecision (w : value) | HeadOfClass (h : head) (n : nat).
Definition head_read_of (s : state) g (x : hole) : option head_read :=
  let imitated := option_map (fun e => HeadOfClass (fst e) (snd e)) (class_head s g x) in
  if is_decided x then
    match decision_of s g x with
    | Some w => match shape_of L w with HeadOver _ _ => Some (HeadOfDecision w) | _ => imitated end
    | None => None
    end
  else imitated.

(* What a walk from [seen] through [g]'s classes meets: each value's
   class, and the parts of each of its members, round by round until a
   round meets nothing new. Each round meets a value of the universe, so
   as many rounds as it has end the walk (`reached_from`). *)
Definition parts_of (v : value) : list value := match shape_of L v with HeadOver _ ps => ps | _ => [] end.
Fixpoint grown (n : nat) (s : state) g (seen : list value) : list value :=
  match n with
  | 0 => seen
  | S m =>
      let next := filter (fun w => negb (existsb (value_eqb w) seen))
                         (flat_map (fun u => let c := class_of s g u in c ++ flat_map parts_of c) seen) in
      match next with [] => seen | _ => grown m s g (next ++ seen) end
  end.
Definition reached_from (s : state) g (start : list value) : list value :=
  grown (S (length (universe s start))) s g start.
(* A cycle [g]'s view holds, a value no term is: the least value of a
   head whose part reaches its own class, a class that holds a hole; with
   the least hole of that class. *)
Definition cycle_in (s : state) g : option (hole * value) :=
  let sides := flat_map (fun e => [one e; other e]) (store_at s g) in
  let cyclic v := let cl := class_of s g v in
                   existsb (fun u => match shape_of L u with IsHole _ => true | _ => false end) cl &&
                   match shape_of L v with
                   | HeadOver _ ps => existsb (fun u => existsb (value_eqb u) cl) (reached_from s g ps)
                   | _ => false end in
  match least_by (value_before L) (filter cyclic sides) with
  | Some v => match least_by (value_before L) (filter (fun u => match shape_of L u with IsHole _ => true | _ => false end) (class_of s g v)) with
              | Some u => match shape_of L u with IsHole x => Some (x, v) | _ => None end
              | None => None
              end
  | None => None
  end.

(* ------------------------------------------------------------ editing *)

Definition set_group (s : state) (h : group) :=
  with_groups s (map (fun x => if same_path (gid x) (gid h) then h else x) (groups s)).
Definition edit_group (s : state) g (edit : group -> group) :=
  match find_group s g with Some h => set_group s (edit h) | None => s end.
Definition with_made h m := Group (gid h) (up h) (kind_of_group h) (opened_at h) (facts h) (equations h) m (posted h) (main h) (ends h) (frozen h) (met_here h) (kept_makers h) (trials_given_up h) (for_hole h).
Definition with_posted h p := Group (gid h) (up h) (kind_of_group h) (opened_at h) (facts h) (equations h) (made h) p (main h) (ends h) (frozen h) (met_here h) (kept_makers h) (trials_given_up h) (for_hole h).
Definition with_facts h fs := Group (gid h) (up h) (kind_of_group h) (opened_at h) fs (equations h) (made h) (posted h) (main h) (ends h) (frozen h) (met_here h) (kept_makers h) (trials_given_up h) (for_hole h).
Definition with_equations h es := Group (gid h) (up h) (kind_of_group h) (opened_at h) (facts h) es (made h) (posted h) (main h) (ends h) (frozen h) (met_here h) (kept_makers h) (trials_given_up h) (for_hole h).
Definition with_main h r e := Group (gid h) (up h) (kind_of_group h) (opened_at h) (facts h) (equations h) (made h) (posted h) (Some (Answered r)) e (frozen h) (met_here h) (kept_makers h) (trials_given_up h) (for_hole h).
Definition with_frozen h z := Group (gid h) (up h) (kind_of_group h) (opened_at h) (facts h) (equations h) (made h) (posted h) (main h) (ends h) z (met_here h) (kept_makers h) (trials_given_up h) (for_hole h).
Definition with_met_here h c := Group (gid h) (up h) (kind_of_group h) (opened_at h) (facts h) (equations h) (made h) (posted h) (main h) (ends h) (frozen h) c (kept_makers h) (trials_given_up h) (for_hole h).
Definition with_failed h := Group (gid h) (up h) (kind_of_group h) (opened_at h) (facts h) (equations h) (made h) (posted h) (Some Failed) (ends h) (frozen h) (met_here h) (kept_makers h) (trials_given_up h) (for_hole h).
Definition with_trials_given_up h c := Group (gid h) (up h) (kind_of_group h) (opened_at h) (facts h) (equations h) (made h) (posted h) (main h) (ends h) (frozen h) (met_here h) (kept_makers h) c (for_hole h).
Definition with_up h u := Group (gid h) u (kind_of_group h) (opened_at h) (facts h) (equations h) (made h) (posted h) (main h) (ends h) (frozen h) (met_here h) (kept_makers h) (trials_given_up h) (for_hole h).

Definition made_in (s : state) g (x : hole) :=
  edit_group s g (fun h => if existsb (hole_eqb x) (made h) then h else with_made h (x :: made h)).
Definition posting (s : state) g (a : act) := edit_group s g (fun h => with_posted h (a :: posted h)).
Definition posted_around (s : state) g (a : act) : bool :=
  existsb (fun h => existsb (act_eqb a) (posted_of s h)) (chain s g).
(* [g]'s own layer posted [a]: a group runs what it posts, once; a group
   inside reads that run through its view, and runs it again only where
   it posts it itself, in its own view, which holds more. *)
Definition posted_here (s : state) g (a : act) : bool := existsb (act_eqb a) (posted_of s g).
Definition add_equation (s : state) g (e : equality) := edit_group s g (fun h => with_equations h (e :: equations h)).

Definition replace (s : state) (i : nat) (ts : list task) := with_tasks s (ts ++ without i (tasks s)).
Definition goes_on (t : task) (p : prog) :=
  Task p (stack t) (asked t) (group_of t) (advance (name t)) (works_for t) (origin_of t) (depends t).
(* Where a tell, a read or a conflict came from, kept only where it is
   read: by the explanation. A run that is not explaining keeps none, so
   which of two tellers told first is nowhere in its state. *)
Definition kept_sources (s : state) (l : list source) : list source :=
  match mode_of s with Running => [] | Explaining => l end.
Definition reading (s : state) (t : task) (p : prog) (from : list source) :=
  Task p (stack t) (asked t) (group_of t) (advance (name t)) (works_for t) (origin_of t) (kept_sources s from ++ depends t).
Definition moved (t : task) g :=
  Task (program t) (stack t) (asked t) g (name t) (works_for t) (origin_of t) (depends t).
(* What a tell of [t] carries: its run's place and what its run read. *)
Definition sources_of (s : state) (t : task) : list source := kept_sources s (FromRun (run_place t) :: depends t).

(* ------------------------------------------------------------ a group ends *)

Definition resume (s : state) g (r : result) (at_ : option (list nat)) :=
  match find (fun e => same_path (fst (fst e)) g) (awaiting s) with
  | Some (_, k, t) =>
      let p := match at_ with Some p => p | None => name t end in
      with_awaiting (with_tasks s (Task (k r) (stack t) (asked t) (group_of t) p (works_for t) (origin_of t) (depends t) :: tasks s))
                    (filter (fun e => negb (same_path (fst (fst e)) g)) (awaiting s))
  | None => s
  end.

(* ------------------------------------------------------------ the explanation read

   A conflict kept in a block's work names what its runs read
   (`ReadOf`); it rests on each conflict already met of what they read
   (`met_conflict`). Where the work's store is discarded, or at the end,
   each is read through that store: a name of a class or a fact, through
   to the places of everything told of it, each once. The entries of one
   kind on one class or fact are one conflict. Whether a conflict rests
   on another is read from what it carried when it was met: what is read
   through the store adds places alone, and the entries of one conflict
   rest on another only where each of them does. So the first conflict
   met rests on none, whatever is told after it.

   Cost: a walk of the names a conflict reaches, each class or fact once:
   at most the sources of the view. Only a block that fails pays it. *)

(* What [x] was told by in [g]'s view: a fact's sources, or every
   equation of a class's. *)
Definition subject_sources (s : state) g (x : subject) : list source :=
  match x with
  | OfFact f => match held s g f with Some t => told_by t | None => [] end
  | OfValue v => let c := class_of s g v in flat_map because (filter (fun e => existsb (value_eqb (one e)) c) (store_at s g))
  end.
Definition read_none (l : list source) : list source := filter (fun x => match x with ReadOf _ => false | _ => true end) l.
Definition places_in (l : list source) : list source := filter (fun x => match x with FromRun _ => true | _ => false end) l.
Definition rests (l : list source) : bool := existsb (fun x => match x with AfterConflict _ => true | _ => false end) l.
Definition after_none (l : list source) : list source := filter (fun x => match x with AfterConflict _ => false | _ => true end) l.
(* Every source [g]'s view holds: what a walk of names can meet. *)
Definition view_sources (s : state) g : list source :=
  flat_map because (store_at s g) ++ flat_map (fun h => flat_map (fun e => told_by (snd e)) (layer_facts s h)) (chain s g).
(* The places [todo] comes to, read through [g]'s view, each class or
   fact once. Each round takes one name, and a class or fact read through
   gives the names its sources hold, once, so the names of [todo] and of
   the view bound the rounds (`read_sources`). *)
Fixpoint read_through (n : nat) (s : state) g (seen todo : list subject) (acc : list source) : list source :=
  match n, todo with
  | 0, _ | _, [] => acc
  | S m, x :: rest =>
      if existsb (same_subject s g x) seen then read_through m s g seen rest acc else
      let more := subject_sources s g x in read_through m s g (x :: seen) (rest ++ reads_named more) (places_in more ++ acc)
  end.
Definition read_sources (s : state) g (mine : option subject) (from : list source) : list source :=
  let start := match mine with Some x => [x] | None => [] end ++ reads_named from in
  read_through (S (length start + length (reads_named (view_sources s g)))) s g [] start (read_none from).
(* One conflict of each kind for each class or fact [h] keeps. *)
Definition same_kind (w w' : met) : bool :=
  match w, w' with Clash f, Clash f' => fact_eqb f f' | Unequal, Unequal | Cycle, Cycle => true | _, _ => false end.
Definition merged_entries (s : state) h : list (conflict * option subject) :=
  let one_with e a := same_kind (what_of (fst a)) (what_of (fst e)) &&
                      match snd a, snd e with Some y, Some x => same_subject s h x y | _, _ => false end in
  fold_left (fun acc e => if existsb (one_with e) acc
                          then map (fun a => if one_with e a
                                             then let both := from_of (fst a) ++ from_of (fst e) in
                                                  (Conflict (what_of (fst a)) (if rests (from_of (fst a)) && rests (from_of (fst e)) then both else after_none both), snd a)
                                             else a) acc
                          else acc ++ [e])
            (match find_group s h with Some k => met_here k | None => [] end) [].
Definition resolved_here (s : state) h : list conflict :=
  map (fun e => Conflict (what_of (fst e)) (read_sources s h (snd e) (from_of (fst e)))) (merged_entries s h).
(* The explanation of a state: the conflicts of the work it discarded, and
   those of the work it holds, read through its store. *)
Definition explanation (s : state) : list conflict := conflicts s ++ flat_map (fun h => resolved_here s (gid h)) (groups s).
(* The explanation of the block [b]: the conflicts of its work, those it
   discarded, named by the block (`InWork`), and those its groups hold.
   Each block that is refused has an error of its own. *)
Definition in_work (b : block) (c : conflict) : bool :=
  existsb (fun x => match x with InWork b' => block_eqb b b' | _ => false end) (from_of c).
Definition explanation_of (s : state) (b : block) : list conflict :=
  filter (in_work b) (conflicts s) ++
  flat_map (fun h => if block_eqb (block_around s (gid h)) b then resolved_here s (gid h) else []) (groups s).

(* [g] and everything inside it gone, the conflicts kept in it read
   through its store and kept in the group around, so they stay on the
   chains of their block; a block's own group, under Root, gives them to
   the explanation, each named by the block. What waits for [g] goes_on. *)
Definition cleared (s : state) g :=
  let ins x := within s x g in
  let read := flat_map (fun h => if ins (gid h) then resolved_here s (gid h) else []) (groups s) in
  let u := up_of s g in
  let around := same_path u [] || same_path u g in
  State (filter (fun t => negb (ins (group_of t))) (tasks s))
        (map (fun h => if negb around && same_path (gid h) u then with_met_here h (map (fun c => (c, None)) read ++ met_here h) else h)
             (filter (fun h => negb (ins (gid h))) (groups s)))
        (filter (fun e => same_path (fst (fst e)) g || negb (ins (group_of (snd e)))) (awaiting s))
        (filter (fun e => negb (ins (fst e))) (choices s))
        (filter (fun e => negb (ins (trial_of e))) (aside s))
        (verdicts s)
        (if around
         then match kind_at s g with
              | OfBlock b => map (fun c => Conflict (what_of c) (InWork b :: from_of c)) read
              | _ => read end ++ conflicts s
         else conflicts s)
        (faulted s) (mode_of s).

(* A conflict met in [g] fails the attempt [g] is in: the top of its
   lattice, where nothing in it steps any more and it ends by its own step
   (`own_step`), its waiter answered `TakenBack`. The explanation does the
   same with every attempt and trial, which the run gives up on and goes
   on from. A conflict of a block's own work, its try or its group, is
   the block's error instead: it is kept there with what it met, the top
   of that class or fact, which a read waits on for ever and which takes
   in what is told of it after (`absorbed`); where the work's store is
   discarded, the explanation reads it through that store
   (`resolved_here`). *)
Definition explained (s : state) g : bool :=
  match mode_of s, kind_at s (attempt_of s g) with
  | Explaining, (Try _ | OfBlock _ | Root) => true
  | _, _ => false
  end.
(* An attempt failed by [c]. Explaining, a choice's trial keeps [c] as its
   cause, with the hole the choice was for: once the trial ends, its frame
   holds it (`handed_up`), and a stuck read of that hole rests on it
   (`refuse_stuck`). It refuses nothing itself. *)
Definition failed_by (m : mode) (c : conflict) (h : group) : group :=
  with_failed (match m, for_hole h with
               | Explaining, Some x => with_trials_given_up h ((x, c) :: trials_given_up h)
               | _, _ => h
               end).
Definition met_conflict (s : state) g (c : conflict) (on : option subject) : state :=
  if explained s g then
    (* what its run read that another conflict had met already: it rests
       on that one *)
    let mine x := match on with Some y => same_subject s g x y | None => false end in
    let after := flat_map (fun x => if mine x then [] else
                                    flat_map (fun e => match snd e with
                                                       | Some y => if same_subject s g x y then [AfterConflict (what_of (fst e))] else []
                                                       | None => [] end) (entries_around s g))
                          (reads_named (from_of c)) in
    edit_group s (attempt_of s g) (fun h => with_met_here h ((Conflict (what_of c) (from_of c ++ after), on) :: met_here h))
  else edit_group s (attempt_of s g) (failed_by (mode_of s) c).
(* What [g]'s block has met so far: the conflicts kept on [g]'s chain,
   which holds no other block's. A decision taken after any rests on them
   all. *)
Definition after_conflicts (s : state) g : list source := map (fun e => AfterConflict (what_of (fst e))) (entries_around s g).
(* Where a conflict met in [g] because a run returned [r] comes from:
   what the run read, and, where [r] is the engine's refusal passed on,
   what [g]'s block met before, which is what made the refusal wherever
   the block met it. *)
Definition passed_on (s : state) g (from : list source) (r : result) : list source :=
  match r with TakenBack => from ++ after_conflicts s g | _ => from end.
(* A block [g] answers [r]. The engine's refusal, explained, is a conflict
   of the block's own: whatever made the refusal (an attempt given up, a
   question asked inside itself, a rule) and whoever passed it on, the
   block leaves a conflict, from what its run read and resting on what it
   met before. *)
Definition given_up (s : state) g (from : list source) (r : result) : state :=
  match r with
  | TakenBack => if explained s g then met_conflict s g (Conflict GivenUp (passed_on s g from r)) None else s
  | _ => s
  end.

(* ------------------------------------------------------------ the tell *)

(* The language's equation of [a] and [b], the two in the order by
   structure. *)
Definition oriented (a b : value) : value * value := if value_before L b a then (b, a) else (a, b).

(* Who tells: what the tell rests on, and the hole two makers beside each
   other met at, where the tell is that meeting. *)
Record teller := Teller { told_from : list source; about : option hole }.

(* The language's equation of [a] and [b], posted in [g] and run as a
   task, where [g]'s own layer has not posted it. It comes from the
   two classes it joins, which hold every tell of them: it keeps only
   what its own run reads. Its run writes nothing until it accepts: what
   it tells, the holes it makes and the heads it reads are kept in its
   frame (`kept_write`), and its answer, accepted, writes them at once
   with [a] = [b]. So a run partway has written nothing a run that has
   not begun has not, and reads the store as `runs_to` reads it. The Rust
   keeps them the same way: in the run, until it accepts.
   Two heads: the equation refuses at once, reading nothing
   (`value_laws`), so its end is met here, as the task would meet it, with
   the same sources. But where two makers side by side meet, the task
   runs, so that its refusal is the fault `OneHoleTwoUnknowns` at the end
   of a step, not in the middle of a meeting. *)
Definition equation_task (s : state) g (by_ : teller) (a b : value) : state :=
  let '(x, y) := oriented a b in
  if value_eqb x y || posted_here s g (Equated x y) then s
  else let s1 := posting s g (Equated x y) in
       if unmatched L x y && match about by_ with Some _ => false | None => true end
       then met_conflict s1 g (Conflict Unequal (kept_sources s [FromRun None])) (Some (OfValue x))
       else with_tasks s1 (Task (equation L x y) [EquationOf x y (about by_) []] [] g (0 :: word_of_value y :: word_of_value x :: 3 :: g) (block_around s g)
                           (Equating x y (about by_)) [] :: tasks s1).

(* Two values of one key over as many parts: the pairs of their parts. *)
Definition taken_apart (a b : value) : option (list (value * value)) :=
  match shape_of L a, shape_of L b with
  | HeadOver h xs, HeadOver k ys =>
      if head_eqb (head_key L h) (head_key L k) && Nat.eqb (length xs) (length ys) then Some (combine xs ys) else None
  | _, _ => None
  end.
(* Two values of one key whose heads are two: what the key leaves out is
   the language's equation's to compare. *)
Definition heads_apart (a b : value) : bool :=
  match shape_of L a, shape_of L b with
  | HeadOver h _, HeadOver k _ => negb (head_eqb h k)
  | _, _ => false
  end.

(* The parts of [x]'s imitation at [h], made in [g] and in every group
   that made [x], so a part is outer wherever [x] is; but not outside the
   innermost trial around [g], which writes nothing of its frame while
   it is open: kept, it gives its frame what it made (`keep`). *)
Definition make_parts (s : state) g (x : hole) (h : head) (n : nat) : state :=
  let parts := map (fun i => Part x h i) (seq 0 n) in
  let scope := hd [] (filter (fun y => match kind_at s y with Trial _ => true | _ => false end) (chain s g)) in
  let makers := g :: map gid (filter (fun k => existsb (hole_eqb x) (made k) && within s (gid k) scope) (groups s)) in
  fold_left (fun s' k => fold_left (fun s'' p => made_in s'' k p) parts s') makers s.

(* A hole a maker described, which a group on [g]'s line made, where an
   equation [g] sees of it was kept from another group that made it too:
   two makers side by side, neither inside the other, each with an
   unknown of its own. *)
Definition is_opened (x : hole) : bool := match x with Described _ (Opened _) => true | _ => false end.
Definition two_makers (s : state) g (x : hole) : bool :=
  is_opened x &&
  match find (fun h => existsb (hole_eqb x) (kept_makers_of s h)) (chain s g) with
  | Some at_ => existsb (fun h => strictly s h at_ && existsb (hole_eqb x) (made_of s h)) (chain s g)
  | None => false
  end.
(* The hole a tell of [a = b] in [g] meets two makers at, if any. *)
Definition meeting (s : state) g (by_ : teller) (a b : value) : teller :=
  match about by_ with
  | Some _ => by_
  | None =>
      match find (two_makers s g) (holes_of [a; b]) with
      | Some x => Teller (told_from by_) (Some x)
      | None => by_
      end
  end.

(* Whether the group [h] inside [g] holds more of the class [c] of [v] than
   [g] does: a value [c] lacks, which equations of its own on it brought.
   A class is a set, and its list may name a value once for each equation
   that reaches it, so it is read by what it holds, never by its length. *)
(* The groups of [l], each after every group around it: by the length of
   its chain, which a well-formed state bounds by its number of groups. A
   meeting walks the groups inside a tell so, and a group inside sees what
   the groups around it took: what each layer holds of a meeting follows
   the nesting of the groups, not the order they are listed in. *)
Definition outside_in (s : state) (l : list group) : list group :=
  flat_map (fun d => filter (fun h => Nat.eqb (length (chain s (gid h))) d) l) (seq 0 (S (S (length (groups s))))).
Definition holds_more (s : state) h (c : list value) (v : value) : bool :=
  existsb (fun u => negb (existsb (value_eqb u) c)) (values_in (class_of s h v)).

(* The tell, in one step.
   [equate]: [a = b] told in [g]. Where the two are one in [g]'s view
   already, nothing; else the equation is added to [g]'s layer, and the
   two classes meet, in [g] and in each group inside [g] that holds more
   of either; where the equation was kept from a group that made a hole
   it names, and the group inside made it too, the meeting is of two
   makers side by side. A decision is added whatever the view holds.
   [meet]: two classes meet through their canonical members alone, and a
   class left with a value that waits and no head meets its least hole:
   the language's equation waits on what the value waits on and tells
   the hole the value's head.
   [meet_one]: two values. One head: taken apart here. Else the
   language's equation.
   A tell that meets two makers carries the hole down to every equation
   it posts; where such an equation refuses, the run ends at the fault
   `OneHoleTwoUnknowns`, in whichever order the makers met. *)
Fixpoint equate (n : nat) (s : state) g (by0 : teller) (kept_from : option (list nat)) (by_rule : bool) (a b : value) {struct n} : state :=
  let by_ := meeting s g by0 a b in
  let one_already := same_class s g a b in
  (* what a class that met a conflict of the equation takes in, it meets
     no more (`absorbed`) *)
  let absorbed h := marked_as s h is_unequal (OfValue a) || marked_as s h is_unequal (OfValue b) in
  (* a tell the view holds already: where [g]'s own layer joins the two
     already, nothing, but that explaining keeps it for where it comes
     from; else it is kept in [g]'s layer and meets the classes as that
     layer joins them. So which groups run an equation follows what each
     told, never which told first: a group runs what its own layer
     joins, as it runs what its own layer posts *)
  if one_already && negb by_rule then
    let own := layer_equations s g in
    if existsb (value_eqb b) (class_in own a) then
      match mode_of s with Running => s | Explaining => add_equation s g (Equality a b (told_from by_) false) end
    else
      let s1 := add_equation s g (Equality a b (told_from by_) false) in
      match n with
      (* a meeting cut short goes to the language's equation, as below *)
      | 0 => equation_task s1 g by_ a b
      | S m => if absorbed g then s1 else meet m s1 g by_ (class_in own a) (class_in own b)
      end
  else
  match n with
  | 0 => equation_task s g by_ a b
  | S m =>
      let c1 := class_of s g a in
      let c2 := class_of s g b in
      let s1 := add_equation s g (Equality a b (told_from by_) by_rule) in
      let s2 := if one_already || absorbed g then s1 else meet m s1 g by_ c1 c2 in
      fold_left (fun s' h =>
                   if strictly s1 (gid h) g && negb (same_class s (gid h) a b) && negb (absorbed (gid h))
                      && (holds_more s (gid h) c1 a || holds_more s (gid h) c2 b) then
                     let two := match kept_from with
                                | Some c => find (fun x => is_opened x && made_inside s1 c (OnHole x) && made_inside s1 (gid h) (OnHole x)
                                                           && negb (within s1 (gid h) c))
                                                 (holes_of [a; b])
                                | None => None end in
                     let d1 := class_of s (gid h) a in
                     let d2 := class_of s (gid h) b in
                     meet m s' (gid h) (match two with Some x => Teller (told_from by_) (Some x) | None => by_ end) d1 d2
                   else s') (outside_in s1 (groups s1)) s2
  end
with meet (n : nat) (s : state) g (by_ : teller) (c1 c2 : list value) {struct n} : state :=
  match n with
  | 0 => match canonical (values_in c1), canonical (values_in c2) with
         | Some x, Some y => equation_task s g by_ x y
         | _, _ => s
         end
  | S m =>
      let s1 := match canonical (values_in c1), canonical (values_in c2) with
                | Some x, Some y => meet_one m s g by_ x y
                | _, _ => s
                end in
      let vs := values_in (c1 ++ c2) in
      match heads_in vs, least_by (value_before L) (filter (fun v => match shape_of L v with Waits => true | _ => false end) vs),
            least_by (value_before L) (filter (fun v => match shape_of L v with IsHole _ => true | _ => false end) (c1 ++ c2)) with
      | [], Some w, Some x => equation_task s1 g by_ x w
      | _, _, _ => s1
      end
  end
with meet_one (n : nat) (s : state) g (by_ : teller) (a b : value) {struct n} : state :=
  match n with
  | 0 => equation_task s g by_ a b
  | S m =>
      let '(x, y) := oriented a b in
      if value_eqb x y || posted_here s g (Equated x y) then s
      else match taken_apart x y with
           | Some pairs =>
               let s1 := fold_left (fun s' e => equate m s' g by_ None false (fst e) (snd e)) pairs (posting s g (Equated x y)) in
               if heads_apart x y
               then with_tasks s1 (Task (equation L x y) [EquationOf x y (about by_) []] [] g (0 :: word_of_value y :: word_of_value x :: 3 :: g) (block_around s g)
                                        (Equating x y (about by_)) [] :: tasks s1)
               else s1
           | None => equation_task s g by_ x y
           end
  end.
(* How deep a tell's meetings go: each level meets two classes of a view
   and makes them one, so the classes of every view bound it, three
   levels a meeting. A meeting it would cut short goes to the language's
   equation, which tells the same (`equation_law`); none is dropped. *)
Definition meeting_depth (s : state) (a b : value) : nat :=
  S (3 * S (length (universe s [a; b])) * S (length (groups s))).
Definition equated (s : state) g (by0 : teller) (kept_from : option (list nat)) (by_rule : bool) (a b : value) : state :=
  equate (meeting_depth s a b) s g by0 kept_from by_rule a b.
Definition tell (s : state) g (from : list source) a b := equated s g (Teller from None) None false a b.


(* The decision of [y] a layer of its own holds. *)
Definition own_decision (s : state) h (y : hole) : option value :=
  match find (fun e => match decision_in y e with Some _ => true | None => false end) (layer_equations s h) with
  | Some e => decision_in y e
  | None => None
  end.
(* Two decisions of [x] that [g]'s view holds: a conflict of [g], as any
   other, which fails the attempt around it. No decision is taken at Root,
   which runs no task and is kept no group into: a block leaves Root its
   facts alone. *)
Definition two_decisions (s : state) g (x : decided) : state :=
  let y := OfValue (of_hole L (decided_hole x)) in
  met_conflict s g (Conflict Unequal (kept_sources s [ReadOf y])) (Some y).
(* A decision of [x] at [v] in [g], its rule's: it reaches [g]'s view and
   the view of every group inside [g]. Where a view it reaches holds
   another decision, the two meet in the innermost group whose view holds
   both: [g], where its view holds one, else each group inside [g] whose
   own layer holds one. Every other equation of its class is told as any. *)
Definition decided_in (s : state) g (by_ : teller) (kept : option (list nat)) (x : decided) (v : value) : state :=
  let y := decided_hole x in
  let other_than_v h := match own_decision s (gid h) y with Some w => negb (value_eqb w v) | None => false end in
  (* explaining, a decision is kept for where it comes from, the same or
     another: a class that met a conflict takes in what is told of it *)
  let kept_too s' := match mode_of s with
                     | Running => s'
                     | Explaining => add_equation s' g (Equality (of_hole L y) v (told_from by_) true)
                     end in
  if marked_as s g is_unequal (OfValue (of_hole L y)) then kept_too s else
  match decision_of s g y with
  | Some w => if value_eqb w v then kept_too s else kept_too (two_decisions s g x)
  | None =>
      let s1 := fold_left (fun s' h => two_decisions s' (gid h) x)
                          (filter (fun h => strictly s (gid h) g && other_than_v h) (groups s)) s in
      equated s1 g by_ kept true (of_hole L y) v
  end.
Definition decide (s : state) g from (x : decided) (v : value) : state := decided_in s g (Teller from None) None x v.

(* An equation of [g]'s layer kept into [u]: a decision as its rule's,
   any other told in [u], as kept from [g]. *)
Definition kept_equation (s : state) u g (e : equality) : state :=
  if by_rule e then
    match decided_side e with
    | Some (Described b (Decides d), v) => decided_in s u (Teller (because e) None) (Some g) (DecidedHole b d) v
    | Some (x, _) => match decision_of s u x with
                     | Some _ => s
                     | None => equated s u (Teller (because e) None) (Some g) true (one e) (other e)
                     end
    | None => s
    end
  else equated s u (Teller (because e) None) (Some g) false (one e) (other e).
(* The holes a maker described that [g] made, and those it was kept, kept
   into [u]: that a group kept into [u] made them, whichever. *)
Definition kept_marks (s : state) u g : state :=
  let marks := filter (fun x => is_opened x && negb (existsb (hole_eqb x) (kept_makers_of s u)))
                      (filter is_opened (made_of s g) ++ kept_makers_of s g) in
  edit_group s u (fun h => Group (gid h) (up h) (kind_of_group h) (opened_at h) (facts h) (equations h) (made h) (posted h)
                                 (main h) (ends h) (frozen h) (met_here h) (marks ++ kept_makers h) (trials_given_up h) (for_hole h)).

(* What a group told of the holes made outside it, against the store
   around: entailed, or waiting on the holes it names that the store
   around holds no value for. An equation the store around holds
   already, its two sides one there, is entailed: the store around only
   grows, so what the script waits on follows what is told, not which
   of the group and the store around told it first. *)
Inductive script := Entailed | Pending (xs : list hole).
Definition script_of (s : state) g : script :=
  match kind_at s g with
  | Root => Entailed
  | _ =>
      let around := up_of s g in
      match filter (fun x => negb (made_inside s g (OnHole x)) && match class_values s around x with [] => true | _ => false end)
                   (holes_of (flat_map (fun e => [one e; other e])
                                       (filter (fun e => negb (same_class s around (one e) (other e))) (layer_equations s g)))) with
      | [] => Entailed
      | xs => Pending xs
      end
  end.

(* ------------------------------------------------------------ facts told *)

Definition fact_tell_in (s : state) g (f : fact) (v : told) :=
  edit_group s g (fun h => with_facts h ((f, v) :: filter (fun e => negb (fact_eqb (fst e) f)) (facts h))).
(* The first entry of each fact in [l]. *)
Definition first_each {A} (l : list (fact * A)) : list (fact * A) :=
  fold_left (fun acc e => if existsb (fun x => fact_eqb (fst x) (fst e)) acc then acc else acc ++ [e]) l [].
(* What [g]'s view holds of [f]: the join of its layers' values, none
   where it holds none, and a clash where two refuse to join. *)
Inductive view_value := Unheld | HeldAt (w : value) | Clashed.
Definition view_join (s : state) g (f : fact) : view_value :=
  fold_right (fun h acc => match acc, assoc fact_eqb (layer_facts s h) f with
                           | Clashed, _ => Clashed
                           | Unheld, None => Unheld
                           | Unheld, Some v => HeldAt (holds v)
                           | HeldAt w, None => HeldAt w
                           | HeldAt w, Some v => match join L f w (holds v) with Some x => HeldAt x | None => Clashed end
                           end) Unheld (chain s g).
(* [v] told of [f] in [g]: None where [g]'s view refuses it; else [g]'s
   layer holds the join, and where it comes from: every tell's, whether
   or not it raised the value. A value told reaches the view of every
   group inside [g] too: where one of them now clashes, the clash is that
   group's conflict, the innermost whose view holds both, as any. The
   groups inside are walked outside-in (`outside_in`), as a meeting walks
   them: a group inside a group that failed or met the clash already
   meets it no more, whatever order the groups are listed in. *)
(* [f] clashed in [g], told [from]. Where the explanation keeps the
   conflict, [g]'s layer gives it what it held of [f], which a read waits
   on for ever: the top of the fact, the same whichever value was told
   first. *)
Definition clashed (s : state) g (f : fact) (from : list source) : state :=
  let mine := match assoc fact_eqb (layer_facts s g) f with Some o => told_by o | None => [] end in
  let s1 := met_conflict s g (Conflict (Clash f) (mine ++ from ++ kept_sources s [ReadOf (OfFact f)])) (Some (OfFact f)) in
  if explained s g then edit_group s1 g (fun h => with_facts h (filter (fun e => negb (fact_eqb (fst e) f)) (facts h))) else s1.

Definition told_in (s : state) g (f : fact) (v : told) : option state :=
  (* a fact that met a conflict takes in what is told of it *)
  if marked s g (OfFact f) then Some (if explained s g then met_conflict s g (Conflict (Clash f) (told_by v)) (Some (OfFact f)) else s) else
  let fits := match view_join s g f with
              | Unheld => true
              | HeldAt w => match join L f w (holds v) with Some _ => true | None => false end
              | Clashed => false
              end in
  if negb fits then None else
  let s1 := match assoc fact_eqb (layer_facts s g) f with
            | None => fact_tell_in s g f v
            | Some o => match join L f (holds o) (holds v) with
                        | Some x => fact_tell_in s g f (Told x (told_by o ++ told_by v))
                        | None => s
                        end
            end in
  Some (fold_left (fun s' h => if strictly s1 (gid h) g && negb (failed_at s' (gid h)) && negb (marked s' (gid h) (OfFact f))
                                  && match view_join s1 (gid h) f with Clashed => true | _ => false end
                               then clashed s' (gid h) f (told_by v)
                               else s') (outside_in s1 (groups s1)) s1).

(* Where a tell of a block's fact is taken: in the block's try, or, for a
   fact read whole, in a group inside the try. *)
Definition takes_tell (s : state) g (f : fact) : bool :=
  match kind_at s (frame_of s g) with
  | Try b => block_eqb b (owner L f)
  | _ => match whole L f with
         | Some _ => existsb (fun h => match kind_of_group h with
                                       | Try b => block_eqb b (owner L f) && within s (frame_of s g) (gid h)
                                                  && negb (failed_at s (gid h))
                                       | _ => false end) (groups s)
         | None => false
         end
  end.

(* ------------------------------------------------------------ keeping a group *)

(* [g]'s layer joined into [u]: its facts fact by fact, then each of its
   equations told in [u], a decision as its rule's. *)
Definition join_into (s : state) u g : state + (fact * told) :=
  let latest := first_each (layer_facts s g) in
  match fold_right (fun e acc => match acc with
                                 | inr x => inr x
                                 | inl s' => let '(f, v) := e in match told_in s' u f v with Some s'' => inl s'' | None => inr (f, v) end
                                 end) (inl s) (rev latest) with
  | inr x => inr x
  | inl s1 => inl (fold_left (fun s' e => kept_equation s' u g e) (layer_equations s g) (kept_marks s1 u g))
  end.

(* A group a trial set aside, given back: its layer emptied, then told
   into it again, its facts and then its equations, as a kept layer is
   told into the group around (`join_into`). What was told around the
   trial's frame while the trial was open meets it so, as it met the
   groups the trial held; where a fact clashes, the group meets the
   conflict. *)
Definition given_back (s : state) (h : group) : state :=
  let s0 := set_group s (with_equations (with_facts h []) []) in
  match fold_right (fun e acc => match acc with
                                 | inr x => inr x
                                 | inl s' => let '(f, v) := e in match told_in s' (gid h) f v with Some s'' => inl s'' | None => inr (f, v) end
                                 end) (inl s0) (rev (first_each (facts h))) with
  | inr (f, w) => clashed s0 (gid h) f (told_by w)
  | inl s1 => fold_left (fun s' e => kept_equation s' (gid h) (gid h) e) (equations h) s1
  end.

(* A group ends refused: cleared, its frame given back what a trial took,
   group by group, outside in (`given_back`), a block's verdict written,
   and the attempt waiting for it resumed. *)
Definition ended (s : state) g (r : result) :=
  let s0 := cleared s g in
  let s1 := match kind_at s g with OfBlock b => with_verdicts s0 ((b, r) :: verdicts s0) | _ => s0 end in
  let s2 := match find (fun e => same_path (trial_of e) g) (aside s) with
            | Some (Aside _ (Saved ts gs ws cs xs)) =>
                let r0 := State (ts ++ tasks s1) (gs ++ groups s1) (ws ++ awaiting s1) (cs ++ choices s1) (xs ++ aside s1)
                                (verdicts s1) (conflicts s1) (faulted s1) (mode_of s1) in
                fold_left given_back (outside_in r0 gs) r0
            | None => s1
            end in
  resume s2 g r None.

Definition drop (s : state) g := ended s g TakenBack.

(* Every group, task, waiter and choice inside [g] moved to [n]. *)
Definition rehomed (s : state) g n : state :=
  let into x := if same_path x g then n else x in
  State (map (fun t => moved t (into (group_of t))) (tasks s))
        (map (fun h => with_up h (into (up h))) (groups s))
        (map (fun e => let '(a, k, t) := e in (a, k, moved t (into (group_of t)))) (awaiting s))
        (map (fun e => (into (fst e), snd e)) (choices s))
        (aside s) (verdicts s) (conflicts s) (faulted s) (mode_of s).

(* A group kept: its layer joined into the group around, what it made and
   posted, the conflicts kept in it, and what is still inside it moved
   there. Where a join refuses, the group around meets the conflict. *)
Definition keep (s : state) g (v : value) :=
  let u := up_of s g in
  match join_into s u g with
  | inr (f, w) => clashed s u f (told_by w)
  | inl s1 =>
      let s2 := edit_group s1 u (fun h => with_trials_given_up (with_met_here (with_posted h (filter (fun a => negb (existsb (act_eqb a) (posted h))) (posted_of s g) ++ posted h))
                                                                      (match find_group s g with Some k => met_here k | None => [] end ++ met_here h))
                                                       (match find_group s g with Some k => trials_given_up k | None => [] end ++ trials_given_up h)) in
      let s3 := fold_left (fun s' x => made_in s' u x) (made_of s g) s2 in
      let s4 := rehomed s3 g u in
      let s5 := State (tasks s4) (filter (fun h => negb (same_path (gid h) g)) (groups s4)) (awaiting s4) (choices s4)
                      (filter (fun e => negb (same_path (trial_of e) g)) (aside s4)) (verdicts s4) (conflicts s4) (faulted s4) (mode_of s4) in
      resume s5 g (Ok v) (match kind_at s g with Frame | Try _ => Some (match find_group s g with Some h => ends h | None => [] end) | _ => None end)
  end.

(* A block leaves with its answer: its verdict written, and its facts
   joined into Root, where the other blocks read them once it has left
   (`seen`). What it gives, its answer and each fact's value, is read
   through its own store (`value_settled`), and given as a value alone:
   where each was told is a place of its work, which ends with it, so
   another block's explanation reads none of it. Nothing else of it is
   kept: its holes and what it told of them, and what it posted, end with
   it. So no block's view reads another block's store: blocks share facts
   alone, and a barrier inside a block reads nothing another block writes
   but the facts it waits for. Its work is discarded before Root takes its
   facts, so no view of it reads them. Where Root refuses a fact, the
   block meets the conflict and leaves no verdict. A block refused gives
   nothing: it ends as any group refused does (`ended`), and a block that
   reads its fact waits on it. *)
Definition leave (s : state) g (b : block) (r : result) : state :=
  match r with
  | Ok v =>
      let settle := value_settled s g in
      let s0 := cleared s g in
      match fold_left (fun acc e => match acc with
                                    | inl s' => match told_in s' [] (fst e) (Told (settle (holds (snd e))) []) with
                                                | Some s'' => inl s''
                                                | None => inr (fst e, told_by (snd e))
                                                end
                                    | inr x => inr x
                                    end) (first_each (layer_facts s g)) (inl s0) with
      | inl s1 => with_verdicts s1 ((b, Ok (settle v)) :: verdicts s1)
      | inr (f, from) => clashed s g f from
      end
  | _ => ended s g r
  end.

(* ------------------------------------------------------------ the step of a task *)

(* A required answer agrees where the question's join takes the two as
   one. *)
(* What a round of [q] that assumed [x] does with its body's answer [r]:
   it settles where the answer joined with what it assumed is what it
   assumed, at that answer; it goes again from the join where the join
   moved; a refusal, or answers that do not join, settle it refused. One
   rule for a round in a group (`own_step`) and in an equation's run
   (`back_to`). *)
Inductive round_end := Settles (r : result) | Again (y : value).
Definition round_end_of (q : question) (x : value) (r : result) : round_end :=
  match r with
  | Ok v => match answer_join L q x v with
            | Some y => if value_eqb y x then Settles (Ok v) else Again y
            | None => Settles TakenBack
            end
  | _ => Settles r
  end.
Definition agrees (q : question) (a : value) (r : result) : bool :=
  match r with Ok w => match answer_join L q a w with Some _ => true | None => false end | _ => false end.

Definition round_kept (h : group) : bool :=
  match kind_of_group h, main h with
  | Round q x _, Some (Answered r) => match round_end_of q x r with Settles (Ok _) => true | _ => false end
  | _, _ => false
  end.

(* What a read of [x]'s head at [h] with [n] parts writes in [g]: [x]'s
   imitation met with its class, entailed, and what joins [x]'s parts to
   the class. [x] itself is not told, so a
   decided hole is read as any. The imitation is the class's, not the
   reader's: it comes from what the class was told. *)
Definition read_head (s : state) g (from : list source) (x : hole) (h : head) (n : nat) : state :=
  let i0 := imitation x h n in
  if same_class s g (of_hole L x) i0 then s else tell (make_parts s g x h n) g from (of_hole L x) i0.
(* The frames of an equation's run with [w] kept in its frame: the
   innermost `EquationOf`, under the frames of the questions the run asks,
   so that a rule asked from the run keeps what it writes there too. None
   where the frames are of no equation's run. *)
Fixpoint keeping (st : list frame) (w : kept_write) : option (list frame) :=
  match st with
  | Back k op nm :: rest => option_map (cons (Back k op nm)) (keeping rest w)
  | KnownByOf a k op :: rest => option_map (cons (KnownByOf a k op)) (keeping rest w)
  | RoundOf q x k op nm m :: rest => option_map (cons (RoundOf q x k op nm m)) (keeping rest w)
  | EquationOf a b about kept :: rest => Some (EquationOf a b about (kept ++ [w]) :: rest)
  | _ => None
  end.
(* The two members of the equation whose run the frames are, under the
   frames of the questions the run asks. Every reader of an equation's run
   finds it so. *)
Fixpoint equation_run (st : list frame) : option (value * value) :=
  match st with
  | Back _ _ _ :: rest | RoundOf _ _ _ _ _ _ :: rest | KnownByOf _ _ _ :: rest => equation_run rest
  | EquationOf a b _ _ :: _ => Some (a, b)
  | _ => None
  end.
Definition in_equation (st : list frame) : bool :=
  match equation_run st with Some _ => true | None => false end.
(* How many writes the run has kept, and the frames with only the first
   [n] of them: what a round started again throws away. *)
Fixpoint kept_length (st : list frame) : nat :=
  match st with
  | Back _ _ _ :: rest | RoundOf _ _ _ _ _ _ :: rest | KnownByOf _ _ _ :: rest => kept_length rest
  | EquationOf _ _ _ kept :: _ => length kept
  | _ => 0
  end.
Fixpoint kept_upto (st : list frame) (n : nat) : list frame :=
  match st with
  | Back k op nm :: rest => Back k op nm :: kept_upto rest n
  | KnownByOf a k op :: rest => KnownByOf a k op :: kept_upto rest n
  | RoundOf q x k op nm m :: rest => RoundOf q x k op nm m :: kept_upto rest n
  | EquationOf a b about kept :: rest => EquationOf a b about (firstn n kept) :: rest
  | _ => st
  end.
(* [t] at [i] goes on with [p], its frames [st]. *)
Definition kept_step (s : state) (i : nat) (t : task) (st : list frame) (p : prog) : state :=
  replace s i [Task p st (asked t) (group_of t) (advance (name t)) (works_for t) (origin_of t) (depends t)].

(* A fact told in [g], by a run of block [mine] or not: taken where the
   tell is taken (`takes_tell`); another block's fact told where it is not
   taken is a conflict; the block's own fact in an attempt inside its try
   is asked, and None where the view does not hold it at least [v] yet,
   which waits. *)
Definition fact_told (s : state) g (from : list source) (mine : bool) (f : fact) (v : value) : option state :=
  let c := Conflict (Clash f) (from ++ kept_sources s [ReadOf (OfFact f)]) in
  if takes_tell s g f then
    match told_in s g f (Told v from) with
    | Some s1 => Some s1
    | None => Some (clashed s g f from)
    end
  else if negb mine then Some (met_conflict s g c (Some (OfFact f)))
  else
    match held s g f with
    | Some w => match join L f (holds w) v with
                | None => Some (met_conflict s g c (Some (OfFact f)))
                | Some u => if value_eqb u (holds w) then Some s else None
                end
    | None => None
    end.
(* An action posted in [g] by a run of [b]: run once in each group, at
   stage 0 by a task of its own, at a later stage left as a choice. *)
Definition post_in (s : state) g (a : action) (b : block) (deps : list source) : state :=
  if posted_here s g (Performed a) then s
  else let s1 := posting s g (Performed a) in
       if Nat.eqb (stage L a) 0
       then with_tasks s1 (Task (perform L a) [ActionOf a] [] g (0 :: word_of_action a :: 1 :: g) b (Performing a) deps :: tasks s1)
       else with_choices s1 ((g, a) :: choices s1).

(* [t] at [i] makes [x] and goes on with [p]: in its group, or kept in its
   frame where it is an equation's run. *)
Definition made_by (s : state) (i : nat) (t : task) (x : hole) (p : prog) : state :=
  match keeping (stack t) (KeptMade x) with
  | Some st => kept_step s i t st p
  | None => replace (made_in s (group_of t) x) i [goes_on t p]
  end.

(* A task returns [r] to its top frame. *)
Definition back_to (s : state) (i : nat) (t : task) (r : result) : state :=
  match stack t with
  | [] => replace s i []
  | Back k op nm :: rest =>
      replace s i [Task (k r) rest op (group_of t) (advance nm) (works_for t) (origin_of t) (depends t)]
  | KnownByOf _ k op :: rest =>
      replace s i [Task (k (Some r)) rest op (group_of t) (advance (name t)) (works_for t) (origin_of t) (depends t)]
  | RoundOf q x k op nm m :: rest =>
      match round_end_of q x r with
      | Settles r' => replace s i [Task (k r') rest op (group_of t) (advance nm) (works_for t) (origin_of t) (depends t)]
      | Again y => replace s i [Task (rule L q) (RoundOf q y k op nm m :: kept_upto rest m) ((q, Some y) :: op) (group_of t) (0 :: nm)
                                     (works_for t) (origin_of t) (depends t)]
      end
  | MainOf g :: _ =>
      match find_group s g with
      | Some h =>
          if is_failed h then replace s i [] else
          let h' := with_main h r (name t) in
          let s1 := set_group (replace s i []) h' in
          s1
      | None => replace s i []
      end
  | RequireOf q a :: _ =>
      if agrees q a r then replace s i []
      else met_conflict (replace s i []) (group_of t) (Conflict (Unmet q a) (passed_on s (group_of t) (sources_of s t) r)) None
  | EquationOf a b about kept :: _ =>
      let g := group_of t in
      match r, about with
      | Ok _, _ => fold_left (fun s' e => match e with
                                         | KeptTell x y => equated s' g (Teller (sources_of s t) about) None false x y
                                         | KeptMade x => made_in s' g x
                                         | KeptRead x h n => read_head s' g (sources_of s t) x h n
                                         | KeptFact f v => match fact_told s' g (sources_of s t) (block_eqb (owner L f) (works_for t)) f v with
                                                           | Some s'' => s''
                                                           | None => s'
                                                           end
                                         | KeptPost a => post_in s' g a (works_for t) (depends t)
                                         | KeptDecide x v => decide s' g (sources_of s t) x v
                                         end)
                             kept (tell (replace s i []) g (sources_of s t) a b)
      | _, Some x => with_fault (replace s i []) (OneHoleTwoUnknowns x)
      | _, None => met_conflict (replace s i []) (group_of t) (Conflict Unequal (sources_of s t)) (Some (OfValue a))
      end
  (* an action's run is the work of the group it runs in: its refusal is
     that group's conflict, as a required answer's is *)
  | ActionOf a :: _ =>
      match r with
      | Ok _ => replace s i []
      | _ => met_conflict (replace s i []) (group_of t) (Conflict (Unanswered a) (passed_on s (group_of t) (sources_of s t) r)) None
      end
  | BlockOf b :: _ => leave (given_up (replace s i []) (group_of t) (sources_of s t) r) (group_of t) b r
  (* a choice's run that answers having written nothing: taken with
     nothing to keep, or its refusal met where it was posted, as its
     trial's would be met around the trial *)
  | ChoiceOf a :: _ =>
      match r with
      | Ok _ => replace s i []
      | _ => met_conflict (replace s i []) (group_of t) (Conflict (Unanswered a) (kept_sources s [FromRun (place_of_action L a)])) None
      end
  end.

(* [t] at [i] asks [q]: answered at once where [q] is open above it, else
   its rule runs under it; a question that assumes something of itself
   runs its rule in a round. *)
Definition enter_rule (s : state) (i : nat) (t : task) (q : question) (k : result -> prog) : state :=
  match assoc question_eqb (asked t) q with
  | Some (Some a) => replace s i [goes_on t (k (Ok a))]
  | Some None => replace s i [goes_on t (k TakenBack)]
  | None =>
      let at_ := 0 :: name t in
      let back := Back k (asked t) (name t) in
      match assumption L q with
      | None =>
          replace s i [Task (rule L q) (back :: stack t) ((q, None) :: asked t) (group_of t) at_ (works_for t) (origin_of t) (depends t)]
      (* in an equation's run, a round runs in the run's task: what it
         writes is kept with the run's writes (`RoundOf`) *)
      | Some x =>
          if in_equation (stack t)
          then replace s i [Task (rule L q) (RoundOf q x k (asked t) (name t) (kept_length (stack t)) :: stack t)
                                 ((q, Some x) :: asked t) (group_of t) at_ (works_for t) (origin_of t) (depends t)]
          else
          let start := Task (rule L q) [MainOf at_] ((q, Some x) :: asked t) at_ (0 :: at_) (works_for t) (origin_of t) (depends t) in
          let s1 := replace s i [] in
          State (start :: tasks s1)
                (Group at_ (group_of t) (Round q x start) (run_place t) [] [] [] [] None [] [] [] [] [] None :: groups s1)
                ((at_, k, Task (Ret (Ok x)) (stack t) (asked t) (group_of t) (advance (name t)) (works_for t) (origin_of t) (depends t))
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
  State (Task body [MainOf n] (asked t) n (0 :: n) (works_for t) (origin_of t) (depends t) :: tasks s1)
        (Group n g (if try_ then Try (works_for t) else Frame) (run_place t) [] [] [] [] None [] [] [] [] [] None :: groups s1)
        ((n, k, Task (program t) (stack t) (asked t) g (advance n) (works_for t) (origin_of t) (depends t)) :: awaiting s1)
        (choices s1) (aside s1) (verdicts s1) (conflicts s1) (faulted s1) (mode_of s1).

(* A task of a choice's run: its attempts are trials. *)
Definition choosing (t : task) : bool :=
  match origin_of t with Performing a => Nat.ltb 0 (stage L a) | _ => false end.
(* Where a verb would open a task or a group: a check or an attempt. In
   an equation's run that would stand outside its frame, so the run waits
   there for ever, and its group is stuck. A question that assumes
   something of itself runs its round in the run's task (`RoundOf`). *)
Definition opens_outside (asked : list (question * option value)) (p : prog) : bool :=
  match p with
  | Require _ _ _ | Attempt _ _ => true
  | _ => false
  end.
Definition waits_for_ever (t : task) : bool := in_equation (stack t) && opens_outside (asked t) (program t).
(* A read by threshold, or of a head. *)
Definition is_read (p : prog) : bool :=
  match p with AtLeast _ _ _ | FinalValue _ _ | Bound _ _ | HeadOf _ _ => true | _ => false end.
(* The choice whose run [st] is, where it has written nothing yet: its
   bottom frame. *)
Fixpoint choice_run (st : list frame) : option action :=
  match st with [] => None | [ChoiceOf a] => Some a | _ :: rest => choice_run rest end.
Definition is_choice_run (t : task) : bool := match choice_run (stack t) with Some _ => true | None => false end.
(* A step that writes: anything but a read, a return, and a question
   asked as a call. A question that runs in a round opens a group. *)
Definition writes (asked : list (question * option value)) (p : prog) : bool :=
  match p with
  | Ret _ | AtLeast _ _ _ | FinalValue _ _ | Bound _ _ | HeadOf _ _ | SettledValue _ _ | WholeValue _ _ | KnownBy _ _ _ => false
  | Ask q _ => match assoc question_eqb asked q with
               | Some _ => false
               | None => match assumption L q with Some _ => true | None => false end
               end
  | _ => true
  end.
(* A choice's run whose next step writes: it waits for a barrier to open
   its trial (`barrier_step`). *)
Definition ready_choice (t : task) : bool := is_choice_run t && writes (asked t) (program t).
(* The frames of [st] still open, innermost first: what each reads until. *)
Fixpoint open_frames (st : list frame) : list action :=
  match st with
  | [] => []
  | KnownByOf a _ _ :: rest => a :: open_frames rest
  | _ :: rest => open_frames rest
  end.
Definition reads_until (t : task) : bool := match open_frames (stack t) with [] => false | _ => true end.

Definition opener (t : task) : bool :=
  match program t with Attempt _ _ => choosing t && negb (is_choice_run t) | _ => false end.

Definition answering (t : task) : bool :=
  match program t, stack t with
  | Ret _, [BlockOf _] => true
  | Ret _, MainOf g :: _ => negb (same_path (group_of t) g)
  | _, _ => false
  end.

(* The holes a value names, as told, down its parts: [S (depth L v)]
   levels reach every one. None where the walk is cut short, which only a
   value whose parts do not lie below it makes (`Unmeasured`). *)
Fixpoint holes_in (fuel : nat) (v : value) : option (list hole) :=
  match fuel with
  | 0 => None
  | S n => match shape_of L v with
           | IsHole x => Some [x]
           | HeadOver _ ps => fold_right (fun p acc => match holes_in n p, acc with
                                                      | Some a, Some b => Some (a ++ b) | _, _ => None end) (Some []) ps
           | _ => Some []
           end
  end.

(* What a read by threshold answers: the program it goes on with, and
   what it read, by name; None where it waits. A fact at least a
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
                  | Some u => if value_eqb u (holds w) then Some (k, [ReadOf (OfFact f)]) else None
                  | None => None
                  end
      | None => None
      end
  | FinalValue f k =>
      if conflicting_in s g (OnFact f) then None else
      match seen s t f with
      | Some w => if is_final L f (holds w) then Some (k (holds w), [ReadOf (OfFact f)]) else None
      | None => None
      end
  | HeadOf x k =>
      if conflicting_in s g (OnHole x) then None else
      match head_read_of s g x with
      | Some (HeadOfDecision w) => Some (k w, [ReadOf (OfValue (of_hole L x))])
      | Some (HeadOfClass h n) => Some (k (imitation x h n), [ReadOf (OfValue (of_hole L x))])
      | None => None
      end
  | Bound x k =>
      if conflicting_in s g (OnHole (decided_hole x)) then None else
      match decision_of s g (decided_hole x) with Some w => Some (k w, [ReadOf (OfValue (of_hole L (decided_hole x)))]) | None => None end
  | _ => None
  end.

(* One step of a task; None where it waits. *)
(* What the language's equation of [a] and [b] comes to against [g]'s view
   as it stands, where its run comes to an end: accepted, refused, or
   waiting at a read the view does not answer; with the equalities it told
   and the holes it made on the way, in the order told. A run that never
   ends comes to nothing. A run of it as a task reads the same, by
   threshold, and tells the same. *)
Inductive equation_end := Accepts | Rejects | Waiting.
(* What a barrier's freeze of [x] at [v] gives a read waiting on it: the
   program it goes on with. A fact read whole reads [v], a settled value
   reads [v] settled, a head of a class no head takes apart reads [v]. *)
Definition barrier_answer (p : prog) (x : target) (v : value) : option prog :=
  match p, x with
  | WholeValue f k, OnFact f' => if fact_eqb f f' then Some (k v) else None
  | SettledValue z k, OnHole z' => if hole_eqb z z' then Some (k v) else None
  | HeadOf z k, OnHole z' => if hole_eqb z z' then Some (k v) else None
  | _, _ => None
  end.
Definition barrier_target (p : prog) : option target :=
  match p with WholeValue f _ => Some (OnFact f) | SettledValue z _ | HeadOf z _ => Some (OnHole z) | _ => None end.
(* What [g]'s view froze of [x]: the innermost freeze of it on the chain. *)
Fixpoint first_frozen (s : state) (ys : list (list nat)) (x : target) : option value :=
  match ys with
  | [] => None
  | y :: rest => match match find_group s y with Some h => assoc target_eqb (frozen h) x | None => None end with
                 | Some v => Some v
                 | None => first_frozen s rest x
                 end
  end.
Definition frozen_on (s : state) g (x : target) : option value := first_frozen s (chain s g) x.
(* What the innermost group of [g]'s chain that froze [x] froze it at,
   with that group. *)
Definition frozen_at (s : state) g (x : target) : option (list nat * value) :=
  let frozen_in y := match find_group s y with Some h => assoc target_eqb (frozen h) x | None => None end in
  match find (fun y => match frozen_in y with Some _ => true | None => false end) (chain s g) with
  | Some y => option_map (fun v => (y, v)) (frozen_in y)
  | None => None
  end.
(* A read of what a group of the reader's chain froze: the innermost
   freeze, read whenever the read comes, before the freeze or after it,
   so no read depends on which came first; with what the freezing group's
   decision rests on. A head read of a hole no freeze holds reads its
   class. *)
Definition frozen_read (s : state) (t : task) : option (prog * list source) :=
  match barrier_target (program t) with
  | None => None
  | Some x =>
      match frozen_at s (group_of t) x with
      | Some (y, v) => option_map (fun p => (p, after_conflicts s y)) (barrier_answer (program t) x v)
      | None => None
      end
  end.
(* The run of an equation, as the engine steps it: each read through
   `read`, each question's rule run under it and returned from, with the
   questions open above (`asked`) and what each returns to (`above`), a
   round going again from the writes it began with (`round_end_of`);
   what it tells, makes and decides is recorded, a fact and a post go on;
   a read at a barrier reads what the view froze, as the barrier answers
   it (`barrier_answer`); it waits where a read waits and nothing is
   frozen, where a fact told of its own block is not held yet
   (`fact_told`), and where a verb would open a task or a group
   (`opens_outside`). *)
(* Where a rule asked inside an equation's run returns: to its asker, or
   to a round, with the run's writes when the round began. *)
Inductive returns_to :=
  | ReturnsTo (k : result -> prog) (asked : list (question * option value))
  | RoundTo (q : question) (x : value) (k : result -> prog) (asked : list (question * option value))
            (told : list (value * value)) (made : list hole).
Inductive runs_to (s : state) g (b : block) :
  list (question * option value) -> list returns_to ->
  prog -> list (value * value) -> list hole -> equation_end -> list (value * value) -> list hole -> Prop :=
  | run_accepts asked r told made : runs_to s g b asked [] (Ret (Ok r)) told made Accepts (rev told) (rev made)
  | run_rejects asked d told made : runs_to s g b asked [] (Ret (Refused d)) told made Rejects (rev told) (rev made)
  | run_taken_back asked told made : runs_to s g b asked [] (Ret TakenBack) told made Rejects (rev told) (rev made)
  | run_returns asked k op above r told made e t' m' :
      runs_to s g b op above (k r) told made e t' m' -> runs_to s g b asked (ReturnsTo k op :: above) (Ret r) told made e t' m'
  | run_round_settles asked q x k op t0 m0 above r r' told made e t' m' :
      round_end_of q x r = Settles r' ->
      runs_to s g b op above (k r') told made e t' m' -> runs_to s g b asked (RoundTo q x k op t0 m0 :: above) (Ret r) told made e t' m'
  | run_round_again asked q x k op t0 m0 above r y told made e t' m' :
      round_end_of q x r = Again y ->
      runs_to s g b ((q, Some y) :: op) (RoundTo q y k op t0 m0 :: above) (rule L q) t0 m0 e t' m' ->
      runs_to s g b asked (RoundTo q x k op t0 m0 :: above) (Ret r) told made e t' m'
  | run_read asked above p p' from told made e t' m' :
      is_read p = true -> read s (Task p [] asked g [] b (Own b) []) = Some (p', from) ->
      runs_to s g b asked above p' told made e t' m' -> runs_to s g b asked above p told made e t' m'
  | run_frozen asked above p x v p' told made e t' m' :
      read s (Task p [] asked g [] b (Own b) []) = None -> barrier_target p = Some x -> frozen_on s g x = Some v ->
      barrier_answer p x v = Some p' ->
      runs_to s g b asked above p' told made e t' m' -> runs_to s g b asked above p told made e t' m'
  | run_read_waits asked above p told made :
      (is_read p || match barrier_target p with Some _ => true | None => false end) = true ->
      read s (Task p [] asked g [] b (Own b) []) = None ->
      match barrier_target p with Some x => frozen_on s g x = None | None => True end ->
      runs_to s g b asked above p told made Waiting (rev told) (rev made)
  | run_tell asked above x v k told made e t' m' :
      runs_to s g b asked above k ((of_hole L x, v) :: told) made e t' m' -> runs_to s g b asked above (Tell x v k) told made e t' m'
  | run_make asked above w k told made e t' m' :
      runs_to s g b asked above (k (Described b (Opened w))) told (Described b (Opened w) :: made) e t' m' ->
      runs_to s g b asked above (MakeHole w k) told made e t' m'
  | run_make_decided asked above w k told made e t' m' :
      runs_to s g b asked above (k (DecidedHole b w)) told (decided_hole (DecidedHole b w) :: made) e t' m' ->
      runs_to s g b asked above (MakeDecided w k) told made e t' m'
  | run_decide asked above x v k told made e t' m' :
      runs_to s g b asked above k ((of_hole L (decided_hole x), v) :: told) made e t' m' ->
      runs_to s g b asked above (Decide x v k) told made e t' m'
  | run_fact asked above f v k s1 told made e t' m' :
      fact_told s g [] (block_eqb (owner L f) b) f v = Some s1 ->
      runs_to s g b asked above k told made e t' m' -> runs_to s g b asked above (TellFact f v k) told made e t' m'
  | run_fact_waits asked above f v k told made :
      fact_told s g [] (block_eqb (owner L f) b) f v = None ->
      runs_to s g b asked above (TellFact f v k) told made Waiting (rev told) (rev made)
  | run_post asked above a k told made e t' m' :
      runs_to s g b asked above k told made e t' m' -> runs_to s g b asked above (Post a k) told made e t' m'
  | run_answered asked above q k a told made e t' m' :
      assoc question_eqb asked q = Some (Some a) ->
      runs_to s g b asked above (k (Ok a)) told made e t' m' -> runs_to s g b asked above (Ask q k) told made e t' m'
  | run_open_above asked above q k told made e t' m' :
      assoc question_eqb asked q = Some None ->
      runs_to s g b asked above (k TakenBack) told made e t' m' -> runs_to s g b asked above (Ask q k) told made e t' m'
  | run_ask asked above q k told made e t' m' :
      assoc question_eqb asked q = None -> assumption L q = None ->
      runs_to s g b ((q, None) :: asked) (ReturnsTo k asked :: above) (rule L q) told made e t' m' ->
      runs_to s g b asked above (Ask q k) told made e t' m'
  | run_ask_round asked above q k x told made e t' m' :
      assoc question_eqb asked q = None -> assumption L q = Some x ->
      runs_to s g b ((q, Some x) :: asked) (RoundTo q x k asked told made :: above) (rule L q) told made e t' m' ->
      runs_to s g b asked above (Ask q k) told made e t' m'
  | run_opens asked above p told made :
      opens_outside asked p = true -> runs_to s g b asked above p told made Waiting (rev told) (rev made).
(* The equation of [a] and [b] in [g]'s view ends at [e], having told
   [told] and made [made]. *)
Definition equation_ends (s : state) g (a b : value) (e : equation_end) (told : list (value * value)) (made : list hole) : Prop :=
  runs_to s g (block_around s g) [] [] (equation L a b) [] [] e told made.
Definition ends_at (s : state) g (a b : value) (e : equation_end) : Prop := exists t m, equation_ends s g a b e t m.
Definition as_equalities (l : list (value * value)) : list equality := map (fun p => Equality (fst p) (snd p) [] false) l.

(* The law of the language's equation: an equivalence, read by the two
   classes it joins, that agrees with taking apart and only rises as the
   view grows. So an equation task is read by the two classes it joins:
   which members a meeting handed it no read sees. What reads a class
   holds of the views where no class holds two heads (`one_head_in`): a
   view that holds one is in the middle of a tell, which meets the two
   heads as unequal in the same step. *)
(* A value that is no hole. *)
Definition is_value (v : value) : bool := match shape_of L v with IsHole _ => false | _ => true end.
Definition equation_law : Prop :=
  forall s g a b,
    (* the same end for any members of the two classes that are values,
       either way round. A hole is a member only where the engine hands
       one (`meet`: a class with a value that waits and no head meets its
       least hole), and an equation with a hole member is that hole told
       the other side: it reads nothing of the hole, so whether the
       hole's class holds a value, an absence, is nowhere in it *)
    (forall a' b' e, one_head_in s g -> same_class s g a a' = true -> same_class s g b b' = true ->
       forallb is_value [a; b; a'; b'] = true ->
       ends_at s g a b e <-> ends_at s g b' a' e) /\
    (* what an accepted equation tells joins what the two classes alone
       decide: the closure it leaves is the same, but the holes it made *)
    (forall a' b' t1 m1 t2 m2, one_head_in s g -> same_class s g a a' = true -> same_class s g b b' = true ->
       equation_ends s g a b Accepts t1 m1 -> equation_ends s g a' b' Accepts t2 m2 ->
       forall v w, negb (existsb (fun x => value_eqb (of_hole L x) v || value_eqb (of_hole L x) w) (m1 ++ m2)) = true ->
         (In w (class_in (as_equalities ((a, b) :: t1) ++ store_at s g) v) <->
          In w (class_in (as_equalities ((a', b') :: t2) ++ store_at s g) v))) /\
    (* transitive *)
    (forall c, ends_at s g a b Accepts -> ends_at s g b c Accepts -> ends_at s g a c Accepts) /\
    (* agrees with taking apart *)
    (forall h ps qs, shape_of L a = HeadOver h ps -> shape_of L b = HeadOver h qs -> length ps = length qs ->
       (ends_at s g a b Accepts <-> forall p q, In (p, q) (combine ps qs) -> ends_at s g p q Accepts)) /\
    (* rises: an end once reached goes on as the view grows and keeps what
       it froze, where no class of the view grown holds two heads *)
    (forall s2 e, (forall v w, In w (class_of s g v) -> In w (class_of s2 g v)) ->
       (forall x v, frozen_on s g x = Some v -> frozen_on s2 g x = Some v) ->
       one_head_in s2 g ->
       e <> Waiting -> ends_at s g a b e -> ends_at s2 g a b e) /\
    (* an equation of two values of one class does not refuse *)
    (one_head_in s g -> same_class s g a b = true -> ~ ends_at s g a b Rejects).

Definition step_task (s : state) (i : nat) (t : task) : option state :=
  let g := group_of t in
  if waits_for_ever t then None else
  if ready_choice t then None else
  if failed_at s g then None else
  match program t with
  | Ret r =>
      match stack t with
      (* a block's question answers once nothing else of the block runs: an
         absence, read by the block's group (`own_step`) *)
      | BlockOf _ :: _ => None
      | MainOf g' :: _ => if same_path g g' then Some (back_to s i t r) else None
      | _ => Some (back_to s i t r)
      end
  | Ask q k => Some (enter_rule s i t q k)
  | KnownBy a body k =>
      Some (replace s i [Task body (KnownByOf a k (asked t) :: stack t) (asked t) g (advance (name t)) (works_for t) (origin_of t) (depends t)])
  (* the check runs under the requiring point, where its rule's answer
     comes back; the run goes on at the next point *)
  | Require q a k =>
      Some (replace s i [goes_on t k; Task (Ask q (fun r => Ret r)) [RequireOf q a] (asked t) g (0 :: name t) (works_for t) (origin_of t) (depends t)])
  | AtLeast _ _ _ | FinalValue _ _ | Bound _ _ =>
      match read s t with Some (p, from) => Some (replace s i [reading s t p from]) | None => None end
  | HeadOf x _ =>
      match frozen_read s t with Some (p, from) => Some (replace s i [reading s t p from]) | None =>
      match read s t, head_read_of s g x with
      | Some (p, from), Some (HeadOfDecision _) => Some (replace s i [reading s t p from])
      | Some (p, from), Some (HeadOfClass h n) =>
          match keeping (stack t) (KeptRead x h n) with
          | Some st => Some (replace s i [Task p st (asked t) g (advance (name t))
                                              (works_for t) (origin_of t) (kept_sources s from ++ depends t)])
          | None => Some (read_head (replace s i [reading s t p from]) g (kept_sources s from) x h n)
          end
      | _, _ => None
      end
      end
  | MakeHole w k =>
      let x := Described (works_for t) (Opened w) in Some (made_by s i t x (k x))
  | MakeDecided w k =>
      let x := DecidedHole (works_for t) w in Some (made_by s i t (decided_hole x) (k x))
  | Tell x v k =>
      (* an equation's run keeps what it writes until it accepts *)
      match keeping (stack t) (KeptTell (of_hole L x) v) with
      | Some st => Some (kept_step s i t st k)
      | None =>
      (* a tell that names a hole made nowhere around waits until it is *)
      match holes_in (S (depth L v)) v with
      | None => Some (with_fault s (Unmeasured v))
      | Some hs =>
          if forallb (made_around s g) (x :: hs)
          then let about := match origin_of t with Equating _ _ x' => x' | _ => None end in
               Some (equated (replace s i [goes_on t k]) g (Teller (sources_of s t) about) None false (of_hole L x) v)
          else None
      end
      end
  | TellFact f v k =>
      match fact_told s g (sources_of s t) (block_eqb (owner L f) (works_for t)) f v with
      | None => None
      | Some s1 => match keeping (stack t) (KeptFact f v) with
                   | Some st => Some (kept_step s i t st k)
                   | None => Some (replace s1 i [goes_on t k])
                   end
      end
  | Decide x v k =>
      match keeping (stack t) (KeptDecide x v) with
      | Some st => Some (kept_step s i t st k)
      | None => if made_around s g (decided_hole x) then Some (decide (replace s i [goes_on t k]) g (sources_of s t) x v) else None
      end
  | Post a k =>
      match keeping (stack t) (KeptPost a) with
      | Some st => Some (kept_step s i t st k)
      | None => Some (post_in (replace s i [goes_on t k]) g a (works_for t) (depends t))
      end
  (* an attempt in a choice's run is a trial, opened by its attempt's
     group once it is settled (`own_step`) *)
  | Attempt body k => if choosing t then None else Some (attempted s i t body k)
  (* read once a barrier froze what they read *)
  | SettledValue _ _ | WholeValue _ _ =>
      match frozen_read s t with Some (p, from) => Some (replace s i [reading s t p from]) | None => None end
  end.

(* ------------------------------------------------------------ stability *)

(* What a waiting task waits on. *)
Definition waits_on (s : state) (t : task) : list target :=
  let g := group_of t in
  match program t with
  | AtLeast f _ _ | FinalValue f _ | TellFact f _ _ | WholeValue f _ => [OnFact f]
  | HeadOf x _ | SettledValue x _ => map OnHole (holes_of (class_of s g (of_hole L x)))
  | Bound x _ | Decide x _ _ => [OnHole (decided_hole x)]
  | Tell x v _ => match holes_in (S (depth L v)) v with
                  | Some hs => map OnHole (filter (fun y => negb (made_around s g y)) (x :: hs))
                  | None => []
                  end
  | _ => []
  end.
(* A read of a class goes on once any hole of it is told; any other wait
   needs all it names. *)
Definition wakes_on_any (t : task) : bool :=
  match program t with HeadOf _ _ | SettledValue _ _ => true | _ => false end.
Definition can_step (s : state) (i : nat) (t : task) : bool := match step_task s i t with Some _ => true | None => false end.
Definition has_left (s : state) (x : target) : bool := match x with OnFact f => gone s (owner L f) | OnHole _ => false end.

(* Nothing inside [g] can step, and nothing outside [home] can still wake
   a task inside it: each waits on something made inside [home], or of a
   block that has left, or on what met a conflict. *)
Definition stable_in (s : state) g home : bool :=
  forallb (fun e => let '(i, t) := e in
                    negb (within s (group_of t) g) || failed_at s (group_of t) ||
                    (negb (can_step s i t) &&
                     (answering t || opener t || waits_for_ever t || ready_choice t ||
                      let unwritten x := made_inside s home x || has_left s x || conflicting_in s (group_of t) x in
                      match waits_on s t with
                      | [] => false
                      | xs => if wakes_on_any t then forallb unwritten xs else existsb unwritten xs
                      end)))
          (indexed (tasks s)) &&
  forallb (fun h => negb (within s (gid h) g) ||
                    match script_of s (gid h) with Pending xs => forallb (fun x => made_inside s home (OnHole x)) xs | Entailed => true end)
          (groups s).
Definition stable (s : state) g : bool := stable_in s g (frame_of s g).
Definition stable_alone (s : state) g : bool := stable_in s g g.

(* A round that cannot take its step yet. *)
Definition throws (h : group) : bool :=
  match kind_of_group h, main h with
  | Round q x _, Some (Answered r) => match round_end_of q x r with Settles (Ok _) => false | _ => true end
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
  State (begun :: tasks s1) (Group g (up_of s g) (Round q y begun) (run_place start) [] [] [] [] None [] [] [] [] [] None :: groups s1)
        (awaiting s1) (choices s1) (aside s1) (verdicts s1) (conflicts s1) (faulted s1) (mode_of s1).

(* ------------------------------------------------------------ trials *)

(* The hole a trial of the choice [a] given up leaves its cause for: the
   hole the choice is for, but where the choice holds to the end. Such a
   choice is a search whose candidates the language passes over where one
   does not fit or a later choice is then left with no answer (`syntax.md`,
   A proposition left out): a candidate given up is no error of the
   program, and what is said is the hole the search leaves open, by its own
   rule or as stuck. *)
Definition cause_hole (a : action) : option hole :=
  if holds_to_end L a then None else choice_hole L a.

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
        (Group n g (Trial a) (place_of_action L a) [] [] [] [] None [] [] [] [] [] (cause_hole a) :: groups s1)
        (match waiting with Some w => w :: awaiting s1 | None => awaiting s1 end)
        (choices s1) (Aside n saved :: aside s1) (verdicts s1) (conflicts s1) (faulted s1) (mode_of s1).

(* The choice [a] posted in [c] taken: its run starts there, named as an
   action's run is, and reads and waits there until it first writes. *)
Definition start_choice (s : state) (c : list nat) (a : action) : state :=
  with_tasks s (Task (perform L a) [ChoiceOf a] [] c (0 :: word_of_action a :: 1 :: c) (block_around s c) (Performing a)
                     (kept_sources s (after_conflicts s c)) :: tasks s).

(* The trial of the choice whose run, at [i], is ready to write: it takes
   what is inside the run's group, and the run goes on as its body, named
   as an attempt's body is. *)
Fixpoint main_at_bottom (st : list frame) (n : list nat) : list frame :=
  match st with [] => [] | [ChoiceOf _] => [MainOf n] | fr :: rest => fr :: main_at_bottom rest n end.
Definition open_trial (s : state) (i : nat) (t : task) (a : action) : state :=
  let n := advance (name t) in
  opened_trial (replace s i []) (group_of t) n a
               (Task (program t) (main_at_bottom (stack t) n) (asked t) n (0 :: n) (works_for t) (origin_of t) (depends t)) None.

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


(* What [t], inside [g], waits to read at a barrier, with the group that
   answers it: a fact read whole; a hole's settled value; the head of a
   class that holds a value and no head. An equation's run that may yet
   tell the class a head is not waited for: a head told after meets the
   value read by the equation (`frozen_now`). The innermost group on
   [t]'s line inside [g], but a round, where it was told or made. *)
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
      let waits_for_its_rule := is_decided x && match decision_of s (group_of t) x with Some _ => false | None => true end in
      match vs, heads_in vs with
      | _ :: _, [] => if waits_for_its_rule then None else at_ (OnHole x)
      | _, _ => None
      end
  | _ => None
  end.
(* A read no choice can move: of a hole whose class holds a value, which a
   value told after meets by the language's equation (`frozen_stays`).
   A barrier answers these before it takes a choice, and a trial before it
   is kept, so what its readers meet is met in it. *)
Definition reads_a_value (s : state) g (t : task) : bool :=
  match reads_whole s g t with Some (_, OnHole _) => true | _ => false end.
Definition reads_first (s : state) g : bool :=
  existsb (fun t => within s (group_of t) g && reads_a_value s g t) (tasks s).

(* A choice's trial that failed hands the causes it keeps to the attempt
   around it, before it ends. *)
Definition handed_up (s : state) g : state :=
  match find_group s g with
  | Some h => match for_hole h with
              | Some _ => edit_group s (attempt_of s (up_of s g))
                                     (fun k => with_trials_given_up k (trials_given_up h ++ trials_given_up k))
              | None => s
              end
  | None => s
  end.

(* ------------------------------------------------------------ a group's own steps *)

(* The steps a settled group takes that read only its own work: give its
   body's refusal; keep a trial whose body answered (one that holds to the
   end only once no choice is left in it); start a round again whose
   answer moved; keep a group whose body answered with nothing left in
   it. *)
(* Whether a group holds anything of its own: a fact, a tell, a hole made,
   an action posted. *)
Definition wrote (h : group) : bool :=
  match facts h, equations h, made h, posted h, kept_makers h with
  | [], [], [], [], [] => false
  | _, _, _, _, _ => true
  end.

Definition own_step (s : state) g : option state :=
  match find_group s g with
  | None => None
  | Some h => if deferring s h || failed_above s g then None else
      let busy := existsb (fun t => within s (group_of t) g) (tasks s)
                  || existsb (fun x => strictly s (gid x) g) (groups s) in
      let choices_left := existsb (fun e => within s (fst e) g) (choices s)
                          || existsb (fun t => within s (group_of t) g && (is_choice_run t || reads_until t)) (tasks s) in
      let waited_for := existsb (fun e => same_path (fst (fst e)) g) (awaiting s) in
      (* explaining, a group that kept a conflict ends refused once its
         work settles, as running fails it at the conflict: its waiter, and
         a block's verdict, are the run's *)
      let kept_one := match met_here h with [] => false | _ => true end in
      match least_at (fun t => same_path (attempt_of s (group_of t)) g && opener t) (fun a b => earlier (name a) (name b)) (tasks s) with
      | Some i =>
          match nth_error (tasks s) i with
          | Some t => match program t, origin_of t with
                      | Attempt body k, Performing a => Some (open_candidate s i t body k a)
                      | _, _ => None end
          | None => None
          end
      | None =>
      (* a block's question that has answered, once nothing else of the
         block runs: the block leaves (`leave`) *)
      if is_failed h then Some (ended (handed_up s g) g TakenBack) else
      match kind_of_group h, least_at (fun t => match program t, stack t with
                                                 | Ret _, [BlockOf _] => same_path (group_of t) g
                                                 | _, _ => false end) (fun _ _ => false) (tasks s) with
      | OfBlock _, Some i =>
          match nth_error (tasks s) i with
          | Some t => match program t with
                      | Ret r => if existsb (fun e => negb (Nat.eqb (fst e) i) && within s (group_of (snd e)) g) (indexed (tasks s))
                                    || existsb (fun x => strictly s (gid x) g) (groups s) || choices_left
                                    || negb (same_path (up_of s g) [])
                                 then None else Some (back_to s i t (if kept_one then TakenBack else r))
                      | _ => None end
          | None => None
          end
      | _, _ =>
      match main h, kind_of_group h with
      | Some Failed, _ => Some (ended (handed_up s g) g TakenBack)
      (* a choice's run that found no answer fails the attempt around it *)
      (* a trial that wrote nothing holds nothing to the end: no later
         failure can rest on it *)
      | Some (Answered (Ok v)), Trial a => if (holds_to_end L a && choices_left && wrote h) || reads_first s g then None else Some (keep s g v)
      | Some (Answered r), Trial a =>
          if waited_for then Some (ended s g r)
          else Some (met_conflict (ended s g r) (up_of s g) (Conflict (Unanswered a) (kept_sources s [FromRun (place_of_action L a)])) None)
      | Some (Answered r), Round q x start =>
          match round_end_of q x r with
          | Settles (Ok v) => Some (keep s g v)
          | Settles r' => Some (ended s g r')
          | Again y => Some (again s g q y start)
          end
      | Some (Answered (Ok v)), _ =>
          if negb (busy || choices_left) then Some (if kept_one then ended s g TakenBack else keep s g v) else None
      | Some (Answered r), _ => Some (ended s g r)
      | None, _ => None
      end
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

(* What [y] holds of [x] to freeze it at. A hole read at a barrier stays
   what that read saw, for every read at a barrier after it in [y]'s
   view: a value told the class after meets it by the language's
   equation, which refuses where the two are not one. So a hole frozen
   never moves, and only a fact read whole can (`FedBack`). *)
Definition frozen_now (s : state) y (x : target) : option value :=
  match x with
  | OnHole z => match frozen_on s y x with Some v => Some v | None => settled_value s y z end
  | OnFact f => held_whole s y f
  end.
(* [y] freezes [x] at what it holds: every read of [x] inside [y] reads
   that from now on (`frozen_read`). A group's freezes are a set in the
   order of targets, so a barrier that freezes several reads no order
   they come in. *)
Definition freeze (s : state) (e : list nat * target) : state :=
  let '(y, x) := e in
  match find_group s y, frozen_now s y x with
  | Some h, Some v =>
      if existsb (fun e => target_eqb (fst e) x) (frozen h) then s
      else set_group s (with_frozen h (insert_by (fun a b => target_before (fst a) (fst b)) (x, v) (frozen h)))
  | _, _ => s
  end.

(* Two runs at one place, by their actions, then by their names: two runs
   of one action, each in a group of one chain, are in one order whatever
   the order of the tasks. *)
Definition run_before (a b : task) : bool :=
  placed_lt (run_place a) (run_place b) ||
  (placed_eqb (run_place a) (run_place b) &&
   match run_action a, run_action b with
   | Some x, Some y => action_before L x y || (negb (action_before L y x) && earlier (name a) (name b))
   | Some _, None => true
   | None, Some _ => false
   | None, None => earlier (name a) (name b)
   end).
(* Two choices' runs ready to write: by their choices, then as runs. *)
Definition ready_before (t u : task) : bool :=
  match choice_run (stack t), choice_run (stack u) with
  | Some a, Some b => choice_before a b || negb (choice_before b a) && run_before t u
  | _, _ => false
  end.
(* The groups a stuck [g] refuses: those inside it with nothing open
   inside, a trial counted whole; or [g] itself. *)
Definition stuck_inside (s : state) g : list (list nat) :=
  if through s g then [g] else
  (* a choice's run that has written nothing counts as its trial would *)
  let holds_run h := existsb (fun t => is_choice_run t && within s (group_of t) h) (tasks s) in
  let inner := filter (fun h => strictly s (gid h) g) (groups s) in
  let hidden h := existsb (fun x => through s (gid x) && strictly s h (gid x)) inner in
  let leaf h := through s h || negb (existsb (fun x => strictly s (gid x) h) inner) && negb (holds_run h) in
  match filter (fun h => leaf h && negb (hidden h)) (map gid inner) with [] => if holds_run g then [] else [g] | l => l end.
Definition opened_at_of (s : state) g := match find_group s g with Some h => opened_at h | None => None end.
Definition waited (s : state) g : list target :=
  as_set target_before (flat_map (waits_on s) (filter (fun t => within s (group_of t) g) (tasks s))).
(* The causes of the trials given up around [g] for a hole a task inside
   [g] waits on, through its class: the stuck group rests on them, and they
   join the explanation, as conflicts of its block's work. *)
Definition causes_of (s : state) g : list conflict :=
  let waited_holes := flat_map (fun x => match x with OnHole y => [y] | OnFact _ => [] end) (waited s g) in
  flat_map (fun e => if existsb (fun y => same_class s g (of_hole L (fst e)) (of_hole L y)) waited_holes then [snd e] else [])
           (flat_map (fun y => match find_group s y with Some h => trials_given_up h | None => [] end) (chain s g)).
(* Every stuck group at the least place, refused at once. In the
   explanation a stuck group is listed as a conflict is (`explained`):
   where it is the block's own work, not an attempt or a trial the run
   gives up on. *)
Definition choice_place (t : task) : option place :=
  match choice_run (stack t) with Some a => place_of_action L a | None => None end.
Definition refuse_stuck (s : state) g (gs : list (list nat)) : state :=
  let waiting t := within s (group_of t) g && is_choice_run t in
  let places := map (opened_at_of s) gs ++ map choice_place (filter waiting (tasks s)) in
  match least placed_lt places with
  | None => s
  | Some p =>
      (* a choice's run that waits for ever is given up as its trial
         would be: it wrote nothing, so nothing is given back *)
      let s0 := with_tasks s (filter (fun t => negb (waiting t && placed_eqb (choice_place t) p)) (tasks s)) in
      let at_least := filter (fun c => placed_eqb (opened_at_of s c) p) gs in
      fold_left (fun s' c => let s'' := if explained s' c
                                        then let s1 := fold_left (fun s0 k => met_conflict s0 c k None) (causes_of s' c) s' in
                                             met_conflict s1 c (Conflict (Stuck (waited s1 c))
                                                                         (FromRun (opened_at_of s1 c) :: after_conflicts s1 c)) None
                                        else s' in
                             drop s'' c) at_least s0
  end.

(* The stage a run's absence waits for: the least action of the frames it
   runs inside, the innermost of two alike. *)
Definition staged (t : task) : option action := least choice_before (open_frames (stack t)).
Definition staged_before (t u : task) : bool :=
  match staged t, staged u with
  | Some a, Some b => choice_before a b || negb (choice_before b a) && run_before t u
  | _, _ => false
  end.
(* The innermost frame of [a] in [st]: what it returns to, and the frames
   under it. *)
Fixpoint cut_at (a : action) (st : list frame)
  : option ((option result -> prog) * list (question * option value) * list frame) :=
  match st with
  | [] => None
  | KnownByOf b k op :: rest => if action_eqb a b then Some (k, op, rest) else cut_at a rest
  | _ :: rest => cut_at a rest
  end.
(* "Not known by the stage of [a]": the body is dropped and the run goes
   on from the frame, resting on what the barrier read, as "not proved"
   does. *)
Definition cut (s : state) (i : nat) (a : action) : option state :=
  match nth_error (tasks s) i with
  | Some t => match cut_at a (stack t) with
              | Some (k, op, rest) =>
                  Some (replace s i [Task (k None) rest op (group_of t) (advance (name t)) (works_for t) (origin_of t)
                                          (kept_sources s (after_conflicts s (group_of t)) ++ depends t)])
              | None => None
              end
  | None => None
  end.
(* The decision of a settled barrier: the first that applies. Each reads
   an absence. First every read no choice can move, so the program's own
   values are read before a choice may add to them; then the least of a
   choice and a frame: a choice posted, whose run starts, or a choice's
   run ready to write, whose trial opens (a trial is a level of the
   search, a choice that wrote, and a run that only reads opens none), and
   a frame answered "not known" once no choice before its action is left;
   then the reads every choice could still move, a fact read whole; then
   the stuck groups. *)
Definition barrier_step (s : state) g : option state :=
  let reads := flat_map (fun t => if within s (group_of t) g then match reads_whole s g t with Some e => [e] | None => [] end else []) (tasks s) in
  match filter (fun e => match snd e with OnHole _ => true | OnFact _ => false end) reads with
  | e :: es => Some (fold_left freeze (e :: es) s)
  | [] =>
  (* the least choice: a choice posted, whose run is started, or a
     choice's run ready to write, whose trial is opened *)
  let take c a := Some (start_choice (with_choices s (filter (fun e => negb (same_path (fst e) c && action_eqb (snd e) a)) (choices s))) c a) in
  let ready := match least_at (fun t => within s (group_of t) g && ready_choice t) ready_before (tasks s) with
               | Some i => match nth_error (tasks s) i with
                           | Some t => match choice_run (stack t) with Some b => Some (i, t, b) | None => None end
                           | None => None
                           end
               | None => None
               end in
  (* the least frame, answered "not known" *)
  let open_read := match least_at (fun t => within s (group_of t) g && match staged t with Some _ => true | None => false end) staged_before (tasks s) with
                   | Some i => match nth_error (tasks s) i with
                               | Some t => match staged t with Some r => Some (i, r) | None => None end
                               | None => None
                               end
                   | None => None
                   end in
  let read_first a := match open_read with Some (_, r) => choice_before r a | None => false end in
  match least (fun a b => choice_before (snd a) (snd b)) (filter (fun e => within s (fst e) g) (choices s)), ready, open_read with
  | Some (c, a), Some (i, t, b), _ =>
      if choice_before b a
      then (if read_first b then match open_read with Some (j, r) => cut s j r | None => None end else Some (open_trial s i t b))
      else (if read_first a then match open_read with Some (j, r) => cut s j r | None => None end else take c a)
  | Some (c, a), None, _ => if read_first a then match open_read with Some (j, r) => cut s j r | None => None end else take c a
  | None, Some (i, t, b), _ => if read_first b then match open_read with Some (j, r) => cut s j r | None => None end else Some (open_trial s i t b)
  | None, None, Some (j, r) => cut s j r
  | None, None, None =>
      match reads with
      | e :: es => Some (fold_left freeze (e :: es) s)
      | [] => Some (refuse_stuck s g (stuck_inside s g))
      end
  end
  end.

Definition ready_own (s : state) g := stable s g && match own_step s g with Some _ => true | None => false end.
Definition ready_barrier (s : state) g := negb (failed_at s g) && stable s g && is_barrier s g && match own_step s g with Some _ => false | None => true end.
(* Settled: stable, and no group inside it has a step to take. *)
Definition settled (s : state) g : bool :=
  stable s g && forallb (fun h => negb (strictly s (gid h) g) || negb (ready_own s (gid h) || ready_barrier s (gid h))) (groups s).

(* ------------------------------------------------------------ faults and the end of a step *)

(* Every group whose view holds a cycle its group around does not meets
   it as a conflict, the earliest first; one failed already, or whose
   view marks the cycle's class conflicting already, is not taken
   again. *)
Definition refutation (s : state) g : option (hole * value) :=
  if same_path g [] || failed_at s g then None else
  match cycle_in s g, cycle_in s (up_of s g) with
  | Some (x, v), None => if marked_as s g is_cycle (OfValue (of_hole L x)) then None else Some (x, v)
  | _, _ => None
  end.
Fixpoint refuted (fuel : nat) (s : state) : state :=
  match fuel with
  | 0 => s
  | S n => match least earlier (filter (fun g => match refutation s g with Some _ => true | None => false end) (map gid (groups s))) with
           | Some g => match refutation s g with
                       | Some (x, _) => refuted n (met_conflict s g (Conflict Cycle (kept_sources s [ReadOf (OfValue (of_hole L x))]))
                                                                (Some (OfValue (of_hole L x))))
                       | None => s
                       end
           | None => s
           end
  end.
Definition step_ends (s : state) := refuted (S (length (groups s))) s.

(* A fault the state holds: a frozen read moved, which only a fact read
   whole can (`frozen_now`); of several, the least by structure. A fault reads nothing that met a conflict, as it reads
   nothing in a failed group: running, the conflict fails the group;
   explaining, it is kept on the class or fact it met, the top of it,
   which takes in what is told of it after (`conflicting_in`). *)
Definition fault_now (s : state) : option fault :=
  match least (fun a b => earlier (fst a) (fst b) || (same_path (fst a) (fst b) && target_before (snd a) (snd b)))
              (flat_map (fun h => flat_map (fun e => let '(x, v) := e in
                                                  if conflicting_in s (gid h) x ||
                                                     match frozen_now s (gid h) x with Some w => value_eqb w v | None => false end
                                                  then [] else [(gid h, x)]) (frozen h)) (groups s)) with
  | Some (y, x) => Some (FedBack x y)
  | None => None
  end.

(* ------------------------------------------------------------ well-formed *)

(* What every state a run reaches keeps: no two groups share a name; a group
   whose body has not ended keeps no end; the group a task's step opens, an
   attempt's or a round's, has a name no group holds; Root holds no
   cycle, which no group around it would refute: a block's equations
   reach Root only kept, after a cycle in them failed the block; and
   every other group whose view holds a cycle its group around does not
   has failed, as the end of every step leaves it; every group but Root
   is inside another group, and its chain ends at Root; every task is in a
   group; no two tasks share a name, no two waiters a group, and no choice
   is held twice; Root is a group and its own parent; no round has failed;
   a layer holds one entry of a fact; a decision names its hole, and the
   decisions of a hole a view holds agree, and so the values of a fact,
   outside a failed group; no two holders own a name in common
   (`names_owned`); a run that is not explaining keeps no conflict
   (`running_keeps_none`); and a task returns to a group's body only
   where the group has no outcome yet, or has failed: a group's body is
   one task, which ends where it returns (`bodies_unanswered`); and every
   trial set aside is a group, as a trial ends with what it set aside
   (`asides_held`). *)
Fixpoint distinct_paths (l : list (list nat)) : bool :=
  match l with [] => true | x :: rest => negb (existsb (same_path x) rest) && distinct_paths rest end.
Fixpoint distinct_choices (l : list chosen) : bool :=
  match l with
  | [] => true
  | c :: rest => negb (existsb (fun d => same_path (fst c) (fst d) && action_eqb (snd c) (snd d)) rest) && distinct_choices rest
  end.
Definition groups_apart (s : state) : bool := distinct_paths (map gid (groups s)).
Definition ends_after_main (s : state) : bool :=
  forallb (fun h => match main h, ends h with None, _ :: _ => false | _, _ => true end) (groups s).
Definition opened_fresh (s : state) : bool :=
  forallb (fun t => let opens := match program t with
                                 | Attempt _ _ => [advance (name t)]
                                 | Ask _ _ => [0 :: name t]
                                 | _ => [] end in
                    negb (existsb (fun h => existsb (same_path (gid h)) opens) (groups s)))
          (tasks s).
Definition root_without_cycle (s : state) : bool := match cycle_in s [] with None => true | Some _ => false end.
Definition refuted_failed (s : state) : bool :=
  forallb (fun h => match refutation s (gid h) with None => true | Some _ => false end) (groups s).
Definition parents_held (s : state) : bool :=
  forallb (fun h => same_path (gid h) [] ||
                    negb (same_path (up h) (gid h)) && existsb (fun k => same_path (gid k) (up h)) (groups s)) (groups s).
Definition chains_reach_root (s : state) : bool := forallb (fun h => same_path (last (chain s (gid h)) [0]) []) (groups s).
Definition tasks_in_groups (s : state) : bool :=
  forallb (fun t => existsb (fun h => same_path (gid h) (group_of t)) (groups s)) (tasks s).
Definition tasks_apart (s : state) : bool := distinct_paths (map name (tasks s)).
Definition waiters_apart (s : state) : bool := distinct_paths (map (fun e => fst (fst e)) (awaiting s)).
Definition choices_apart (s : state) : bool := distinct_choices (choices s).
Definition root_held (s : state) : bool := existsb (fun h => same_path (gid h) [] && same_path (up h) []) (groups s).
Definition rounds_standing (s : state) : bool :=
  forallb (fun h => match kind_of_group h, main h with Round _ _ _, Some Failed => false | _, _ => true end) (groups s).
Fixpoint distinct_facts (l : list fact) : bool :=
  match l with [] => true | f :: rest => negb (existsb (fact_eqb f) rest) && distinct_facts rest end.
Definition facts_apart (s : state) : bool := forallb (fun h => distinct_facts (map fst (facts h))) (groups s).
Definition decisions_name_holes (s : state) : bool :=
  forallb (fun h => forallb (fun e => negb (by_rule e) || match decided_side e with Some _ => true | None => false end)
                            (equations h)) (groups s).
Definition decisions_agree (s : state) : bool :=
  forallb (fun h => failed_at s (gid h) ||
                    let ds := flat_map (fun e => if by_rule e then match decided_side e with Some d => [d] | None => [] end else [])
                                       (store_at s (gid h)) in
                    forallb (fun d1 => forallb (fun d2 => negb (hole_eqb (fst d1) (fst d2)) || value_eqb (snd d1) (snd d2)
                                                          || conflicting_in s (gid h) (OnHole (fst d1))) ds) ds)
          (groups s).
Definition views_bounded (s : state) : bool :=
  forallb (fun h => failed_at s (gid h) ||
                    forallb (fun f => match view_join s (gid h) f with Clashed => false | _ => true end)
                            (flat_map (fun x => map fst (layer_facts s x)) (chain s (gid h))))
          (groups s).
(* Names as points. A name is read from the right: [p :: r] is the point
   [p] of the line [r], and the names that end in it lie below it. What a
   task or a waiter holds is its point and the points its frames come back
   to; each owns the later points of their lines and every name below
   them. No two own a name in common, so no step lands on a name another
   holds or will take. Odd marks are no points. *)
Fixpoint suffixes (b : list nat) : list (list nat) := match b with [] => [[]] | _ :: rest => b :: suffixes rest end.
Definition covers (a b : list nat) : bool :=
  match a with
  | [] => false
  | p :: r => existsb (fun x => match x with q :: r' => Nat.even q && Nat.leb p q && same_path r r' | [] => false end) (suffixes b)
  end.
Definition frame_points (st : list frame) : list (list nat) :=
  flat_map (fun fr => match fr with Back _ _ nm => [advance nm] | _ => [] end) st.
Definition holders (s : state) : list (list (list nat)) :=
  map (fun t => name t :: frame_points (stack t)) (tasks s) ++
  map (fun e => name (snd e) :: frame_points (stack (snd e))) (awaiting s).
Fixpoint holders_apart (l : list (list (list nat))) : bool :=
  match l with
  | [] => true
  | h :: rest => forallb (fun h2 => forallb (fun a => forallb (fun b => negb (covers a b) && negb (covers b a)) h2) h) rest
                 && holders_apart rest
  end.
Definition names_owned (s : state) : bool := holders_apart (holders s).
(* A run that is not explaining keeps no conflict in a group: only the
   explanation keeps one (`met_conflict`). Nor does what a trial set
   aside, which a failed trial gives back. *)
Definition group_keeps_none (h : group) : bool := match met_here h with [] => true | _ :: _ => false end.
Fixpoint saved_keeps_none (x : saved) : bool :=
  match x with
  | Saved _ gs _ _ xs =>
      forallb group_keeps_none gs &&
      (fix all (l : list set_aside) : bool := match l with [] => true | Aside _ w :: rest => saved_keeps_none w && all rest end) xs
  end.
Definition aside_keeps_none (e : set_aside) : bool := match e with Aside _ w => saved_keeps_none w end.
Definition running_keeps_none (s : state) : bool :=
  match mode_of s with
  | Running => forallb group_keeps_none (groups s) && forallb aside_keeps_none (aside s)
  | Explaining => true
  end.
Definition asides_held (s : state) : bool :=
  forallb (fun e => match find_group s (trial_of e) with Some _ => true | None => false end) (aside s).
Definition bodies_unanswered (s : state) : bool :=
  forallb (fun t => match stack t with
                    | MainOf g :: _ => match find_group s g with
                                       | Some h => match main h with None | Some Failed => true | Some (Answered _) => false end
                                       | None => true end
                    | _ => true end) (tasks s).
(* Its parts in two lists: those that read no task, and those that read
   the tasks. A check of one state with each of its tasks in turn works
   out the first once (search/Checks.v), so a part goes in the list of
   what it reads, and `well_formed` is the two. *)
Definition well_formed_apart_from_tasks (s : state) : bool :=
  groups_apart s && ends_after_main s && root_without_cycle s && refuted_failed s && parents_held s &&
  chains_reach_root s && waiters_apart s && choices_apart s && root_held s && rounds_standing s && facts_apart s &&
  decisions_name_holes s && decisions_agree s && views_bounded s && running_keeps_none s && asides_held s.
Definition well_formed_tasks (s : state) : bool :=
  opened_fresh s && tasks_in_groups s && tasks_apart s && names_owned s && bodies_unanswered s.
Definition well_formed (s : state) : bool := well_formed_apart_from_tasks s && well_formed_tasks s.

(* ------------------------------------------------------------ the step *)

(* The steps of propagation: a task's. Each reads by threshold and adds
   what its rule says, or marks a group failed, the top of its lattice. *)
Definition propagation_steps (s : state) : list state :=
  flat_map (fun e => match step_task s (fst e) (snd e) with Some s' => [s'] | None => [] end) (indexed (tasks s)).
(* The decisions, each a read of a settled group's stability, one a group
   (`group_decision`): its own step (keep, give its refusal or its
   failure, start a round again, open a candidate, leave), and a
   barrier's decision where it has none. *)
Definition group_decision (s : state) g : option state :=
  if same_path g [] || negb (settled s g) then None else
  match own_step s g with
  | Some s' => Some s'
  | None => if ready_barrier s g then barrier_step s g else None
  end.
Definition decision_steps (s : state) : list state :=
  flat_map (fun h => match group_decision s (gid h) with Some s' => [s'] | None => [] end) (groups s).

(* The one step the explanation takes: the task of the earliest name
   that can step, else the decision of the earliest group that has one.
   Past a conflict, which conflicts a run meets depends on whether a read
   came before one or after it, so no explanation of a run that may take
   any order is the same in every order; the explanation takes one, by
   the engine's own names, which are positions in the run. Running takes
   every order, and ends alike in each. *)
Definition explaining_step (s : state) : list state :=
  let moves := flat_map (fun e => match step_task s (fst e) (snd e) with Some r => [(name (snd e), r)] | None => [] end)
                        (indexed (tasks s)) in
  let decisions := flat_map (fun h => match group_decision s (gid h) with Some r => [(gid h, r)] | None => [] end) (groups s) in
  match least (fun a b => earlier (fst a) (fst b)) moves, least (fun a b => earlier (fst a) (fst b)) decisions with
  | Some (_, r), _ | None, Some (_, r) => [r]
  | None, None => []
  end.

(* Every state the engine may step to. *)
Definition steps (s : state) : list state :=
  match faulted s with
  | Some _ => []
  | None => match fault_now s with
            | Some f => [with_fault s f]
            | None => match mode_of s with
                      | Running => map step_ends (propagation_steps s ++ decision_steps s)
                      | Explaining => map step_ends (explaining_step s)
                      end
            end
  end.

(* The start: each block's question asked once, by a task in a group of
   the block's own. Root's layer holds what is given, a fact given twice at
   its first value. *)
Definition start (m : mode) (blocks : list block) (given : list (fact * value)) : state :=
  let bs := combine (seq 1 (length blocks)) blocks in
  State (map (fun e => Task (Ask (block_question L (snd e)) (fun r => Ret r)) [BlockOf (snd e)] [] [fst e] [0; fst e] (snd e) (Own (snd e)) []) bs)
        (map (fun e => Group [fst e] [] (OfBlock (snd e)) None [] [] [] [] None [] [] [] [] [] None) bs ++
         [Group [] [] Root None (map (fun e => (fst e, Told (snd e) [])) (first_each given)) [] [] [] None [] [] [] [] [] None])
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

(* Everything the language promises. *)
Definition laws (L : language) : Prop := value_laws L /\ equation_law L.

(* The engine as it runs: the reference an implementation follows.

   The surface is Design.v's, unchanged for a rule's author: the five
   verbs (`prog`), the nine questions, the puts and the view, what a
   question declares, each fact's join and final answers, and blocks.
   How the engine runs them is this file's: work that cannot go on is
   kept where it stands and taken up there, never run again. It is
   written as LVars' and concurrent constraint programming's semantics
   are, so that the order theorems are two steps commuting (rules/).

   Where it gives another verdict than Design.v's run relations, this
   file is the design:
   - Design.v waits for ever on a fact nothing can tell; the machine
     refuses the block as stuck and logs what it waited on.
   - Design.v runs a check inline, so its verdict may follow the order of
     the text; the machine runs it beside its maker, and follows no order.
   - A check of a later stage made in a block with no try is chosen by
     the block's group; Design.v leaves the block undecided.
   - A tell of a hole made nowhere around the task waits until it is;
     Design.v fails it. Only a program that names a hole before it is
     made reaches either.
   - Inside a round, a read does not see what the round told of a fact
     made outside it until the round is kept; Design.v's round reads its
     own tells. No program of the catalogue or the search tells them
     apart.
   - A block given as having left is not asked.
   - A `Final` read of a fact declared read whole is answered by the
     group that freezes the fact; Design.v waits for a final answer.
   - The holes are one store of equations joined by unification ("the
     holes", below), where Design.v fills each hole once with a value. A
     value that refers to a hole is that hole; `Final` of a hole reads
     its rigid head, and `AtLeast` of a hole whether the store entails
     it. A tell of a hole made outside the frame stands in the frame, and
     the frame, or the trial it was told in, is kept once the store
     around entails it.
   - What a round's run told of the holes, where it links a hole the
     round made to one made outside it, stays its obligation once the run
     is cleared, and the round fails, with the attempt around it, in the
     step where the store around refutes what it told or owes (`again`,
     `owing_refuted`). Design.v's next run starts from the store before
     the round and forgets what the last run told; it admits such a round
     whose runs tell two heads of one hole made outside it, which the
     machine refuses.

   - A task is a program running, with the frames it returns to. A task
     whose read cannot answer has no step: it is blocked, and it steps
     once the store answers it. A question's rule runs at the question's
     stage.
   - A question that assumes something of itself runs its rule in a
     round: a group of its own, seen through as a trial is. Where the
     answer joined with what was assumed moves, the round is cleared
     with everything in it, and the next one starts at the same place
     from the joined answer: nothing is run again but a question's
     rounds, which are its meaning, and each from nothing of the last.
     What a round tells stays in its layer whatever its frame holds, and
     meets the frame only where the round is kept, by the one way a
     conflict is met (Oz merges a space into its parent so): a round run
     again leaves nothing in its frame, and a tell of the frame and one of
     the round meet at the keep in every order. Its own tells meet at
     once. An equation of the holes a round told that links a hole it
     made to one made outside it, or one a run of it that was cleared so
     told, meets the store around in the step that refutes it, which
     fails the attempt around the round ("the holes").
     What the round, or a trial in it, told of a fact made outside
     the round is provisional, and no read sees it until the round is
     kept: a read joins only the layers told against the fact's maker.
     Where it does not move, the round is kept as its rule answers, what
     still runs in it going on in its frame: a round is no attempt, so
     nothing in it can tell the two apart, and a conflict in it fails the
     attempt around it either way. A round
     throws its work away (to run again, or to give a refusal) only where
     it has settled on itself: everything in it waits on a fact made in
     the round, so nothing its frame tells can still wake that work, as
     Design.v's rounds stop where a check they kept waits on a fact
     made before they began. Until then, and while its rule has not
     answered, a round takes no step of its own: its waits and its items
     are its frame's, the frame settles around it, and refuses it whole
     where it is stuck.
   - A check is a task of its own, beside the rule that made it. A check
     of a later stage is an item, chosen later by the attempt it was made
     in (a round's items by the attempt around it, a block's with no try
     by the block's group).
   - An attempt opens a group, named by the place its body starts at. A group
     has its own layer of the store: the join of what was told in it. A
     read joins the layers from Root in, but those a round keeps
     provisional; what is told in a group stays in it. Kept, its layer is
     joined into the group around fact by fact, by each fact's join, and
     where a join refuses the group around fails (Oz's merge); failed, it
     is dropped. So no read sees less after a step than before.
   - A tell of a block's fact stands on a fact made in the frame (C1):
     in a block's try, the block's facts. A name is never told. A tell of
     the block's own fact inside an attempt is an ask: it steps where the
     fact holds the value already, fails where the join refuses, and is
     blocked otherwise. Another block's fact has one teller: a tell of it
     fails. A tell of a hole is an equation, told in the teller's group
     whichever holes it names; a tell of a hole made nowhere around the
     task waits until it is.
   - A conflict is permanent the moment it is met, whether a tell, a
     check or the join of a kept group meets it (`conflict`): the attempt
     it is in fails at once, dropped with what is inside it, and gets one
     fixed refusal. A block's work runs in a group of the block's own, so
     outside every try that attempt is the block's group: the block is
     refused at once and its work goes, as a stop passes through every
     continuation in Design.v.
   - A body that answers `Refused d` has said something permanent only
     once nothing in its group can still turn it into a
     conflict: the group gives `Refused d`, with its data, where it
     settles; a conflict met before that fails it as a conflict. What a
     block's try met goes to a log no step reads: the tell or check that
     failed, the refusal it gave, and what each group refused as stuck
     waited on. Which conflict of a block the log holds first follows the
     order the machine runs in; the log is the same in every run because
     `run` fixes its order.
   - A group is stable where no task inside it can step and every blocked
     task inside it waits on a fact made inside its frame (a block's
     facts are made in its group), on a fact of a block that has left, or
     on a cell no step can tell (a name). Nothing outside can then move
     it. A group
     settles where it is stable and no group inside it is: only settled
     groups take a step of their own, so those steps are taken innermost
     first and two of them are never inside one another. A settled group,
     in this order:
     1. opens the trial a task of it waits to open, its own or one in a
        round of it, as it chooses items: the trial opens where the task
        is, and takes what is there;
     2. where its body answered `Refused d`, gives it;
     3. a trial whose body answered is kept, and a round whose answer
        moved starts again;
     4. once the frame's body has answered, chooses its least item (the
        least stage, then the earliest place in the text);
     5. is kept, where its body answered and nothing is open, blocked or
        left to choose inside it;
     6. else freezes a fact read whole, below;
     7. else refuses one stuck group, the earliest in the text among
        those inside it with nothing open inside (a trial counts whole),
        or itself where none is open. What that group's tasks waited on
        goes to the log. This reads an absence, so it comes last, after
        every item, one group at a time: the last stage, in effect.
     A block has left once its question has answered: its verdict is its
     leaving, and the verdicts only grow. Its question answers once
     nothing else of the block runs, as a rule's checks run before it
     answers in Design.v; then its group is kept into Root, so the other
     blocks read its facts from then on.
   - A fact can be declared read whole (`whole`), with the value it
     starts from: a set that many rules add to, read once it is complete.
     A `Final` read of it that waits is answered by a step of a settled
     group: the group freezes, at what it holds, one fact that tasks
     inside it wait to read whole, and gives each of them that value.
     What it holds is what was told of the fact, or the value it starts
     from where nothing was (`held_whole`): the join's identity, so that
     a tell of it moves nothing. It does so where the fact is told on the
     group's line to its frame (`made_here`), and no item of the group is
     left to choose; of several such facts, the greatest code first. A reader that comes later waits for
     the group to settle again, and gets the same value. Then nothing inside the group can move and
     no choice is left in it, and, the group being
     stable, nothing outside it can wake a task inside it or tell the
     fact: what it holds of the fact is what every order holds there
     (Kuper, Turon, Krishnaswami and Newton, "Freeze after writing", POPL
     2014, freeze at quiescence). The group keeps the fact with the value
     it froze, and the mark goes with the group. A write after the freeze
     that leaves what the group sees of the fact as it was is nothing. One
     that moves it, a tell or the join of a group kept, is a fault of the
     language's rules, not a refusal of the program: a rule read the total
     and fed it back. Where a frozen fact has moved, the only step left is
     the fault (`enabled`, `faulted`): the run ends, and the log names the
     fact, the group that froze it and the group whose layer holds what
     moved it. No attempt and no choice catches it, so no search takes it
     for a failed alternative. Whether the run faults follows the order
     where a conflict may drop the writer first; two runs that end without
     a fault end alike (rules/Closing.v).
   - A trial is an attempt made by a task of a later stage: the way an
     item searches. It opens only as a step of its attempt, settled (a
     round, which is no attempt, has its trials opened by the attempt
     around it, as its items are chosen), so
     everything in the frame is blocked when it opens. What is inside the
     frame, its items too, moves into the trial (Oz's search runs a
     clone), and is set aside as it was. A body it takes, of a round or
     of the trial around, and a block's question, answer their group only
     from the group itself: they wait until the trial is kept or, failed,
     gives them back as they were. A trial whose body waits goes on
     with the frame's next item, inside it. Kept, where its body answered
     and it is stable, what is in it goes back to the frame as it is,
     blocked tasks and items included. Failed, it is dropped and the
     frame gets back what was set aside: the frame is as it was. Nothing
     of the frame runs beside a trial, so no work is done twice but a
     failed trial's.
   - Places are Design.v's. A step that makes a name (a cell, a
     question's rule, a check, a frame) moves to the next place; a tell
     or a read does not. A frame's body runs at the frame's place; the
     attempt goes on where its body ended where the frame is kept, as the
     outside of a put does, and at the place after the frame where it is
     refused, whatever its body had done.
     So a program that runs in sequence names its cells as Design.v does.
   - A cell is named by where it was made (Design.v's `cell_name`), a
     group by where its body starts, and no step does arithmetic on a
     name: names are compared, never computed with. The order theorems
     are equalities of what the machine holds, its lists read as
     multisets.

   `run` is an evaluator with fuel. At each step it takes the step [pick]
   says among those enabled: any choice is allowed. *)
From Stdlib Require Import List Arith Bool.
Open Scope bool_scope.
From Proof Require Import Design.
Import ListNotations.

(* ------------------------------------------------------------ the parts *)

(* What a task returns to. *)
Inductive frame :=
  (* the asker of a question ([q], whose answers pass) or the outside of a
     put: its scope, contexts, questions open, place and stage *)
  | Back (k : result -> prog) (q : option nat) (sc : list binding) (fo : list (nat * option nat))
         (op : list (nat * option nat)) (pl : list nat) (st : nat)
  (* where a task ends: a group's body, a check, a block's question *)
  | MainOf (g : list nat)
  | CheckOf (q a : nat)
  | BlockOf (b : nat).

Record task := Task {
  prog_of : prog;
  stack : list frame;
  scope_of : list binding;
  forces_of : list (nat * option nat);
  open_of : list (nat * option nat);
  group_of : list nat;
  place_of : list nat;
  stage_of : nat;                       (* the stage of the question it runs *)
}.

(* A round: a question that asks itself, [x] what it assumes of itself,
   and the task its rule starts as. *)
(* A block's group holds its work, the question [q] asked of it. *)
Inductive gkind := Root | Block (q : nat) | Try (block : nat) | Frame | Trial | Round (q key x : nat) (start : task).

(* The runs of rounds a hole of an obligation was made in, innermost
   first: each run by its round's group and what it assumed. *)
Definition runs := list (list nat * nat).
(* What a run of a round told, kept once the run is cleared (`again`):
   the run, the equations it told, and the holes made in it, which the
   obligation binds as its own. *)
Inductive owed := Owed (run : runs) (eqs : list (nat * nat)) (dead : list nat).
Definition owed_run (o : owed) := match o with Owed r _ _ => r end.
Definition owed_eqs (o : owed) := match o with Owed _ e _ => e end.
Definition owed_dead (o : owed) := match o with Owed _ _ d => d end.

(* A group is named by the place its body starts at; Root by the empty
   place. *)
Record group := Group {
  gid : list nat;
  up : list nat;                        (* the group around; Root is its own *)
  kind : gkind;
  layer : list (nat * nat);             (* what was told in it, the latest first *)
  made : list nat;                      (* the holes made in it *)
  main : option result;                 (* what its body answered *)
  ends : list nat;                      (* where its body ended *)
  frozen : list (nat * nat);            (* each fact read whole it froze, with the value it held *)
  owes : list owed;                     (* what cleared runs of rounds in it told *)
}.

(* What a block's try met, in the log. *)
Inductive met :=
  | Clash (f v : nat)                   (* a tell the join or the fact refused *)
  | Unmet (q a : nat)                   (* a check whose question answered otherwise *)
  | Gave (d : nat)                      (* the refusal its body answered *)
  | Waited (f : nat)                    (* a read of a group refused as stuck *)
  | FedBack (f : nat) (frozen_in written_in : list nat).  (* a fact a group froze, moved by what a layer holds *)

Definition waiter := (list nat * (result -> prog) * task)%type.  (* a group, the attempt waiting for it *)
Definition item := (list nat * nat * task)%type.                 (* a group, a stage, an item *)

(* What a frame held inside when a trial opened in it. *)
Inductive saved := Saved (ts : list task) (gs : list group) (ws : list waiter) (its : list item)
                         (xs : list set_aside)
(* a trial open, and what it took from its frame *)
with set_aside := Aside (trial : list nat) (what : saved).
Definition trial_of (e : set_aside) := match e with Aside x _ => x end.

Record machine := Machine {
  tasks : list task;                    (* every task, able to step or blocked *)
  groups : list group;
  awaiting : list waiter;
  items : list item;
  aside : list set_aside;
  verdicts : list (nat * result);       (* each block's answer; a block with one has left *)
  said : list (nat * met);              (* the log: what a block's try met; no step reads it *)
  steps : nat;
}.

(* A value, as the holes' store reads it: a reference to a hole, or a
   rigid head over arguments. An atom is a head with none. *)
Inductive shape := Refers (hole : nat) | Rigid (head : nat) (args : list nat).

Section Machine.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable whole : nat -> option nat.       (* each fact read whole, with the value it starts from *)
Variable cells_of : nat -> list nat.
(* A value as the terms give it: a hole, or a rigid head over arguments. *)
Variable shape_of : nat -> shape.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

(* The one refusal a failed or stuck group gives. *)
Definition taken_back := conflicted.

Definition with_tasks m ts := Machine ts (groups m) (awaiting m) (items m) (aside m) (verdicts m) (said m) (steps m).
Definition with_groups m gs := Machine (tasks m) gs (awaiting m) (items m) (aside m) (verdicts m) (said m) (steps m).
Definition with_awaiting m ws := Machine (tasks m) (groups m) ws (items m) (aside m) (verdicts m) (said m) (steps m).
Definition with_items m its := Machine (tasks m) (groups m) (awaiting m) its (aside m) (verdicts m) (said m) (steps m).
Definition with_verdicts m v := Machine (tasks m) (groups m) (awaiting m) (items m) (aside m) v (said m) (steps m).
Definition with_said m s := Machine (tasks m) (groups m) (awaiting m) (items m) (aside m) (verdicts m) s (steps m).

(* ------------------------------------------------------------ groups *)

Definition find_group (m : machine) (g : list nat) : option group := List.find (fun h => same_path (gid h) g) (groups m).
Definition up_of (m : machine) g := match find_group m g with Some h => up h | None => [] end.
Definition kind_of (m : machine) g := match find_group m g with Some h => kind h | None => Root end.

(* [g] and every group around it, innermost first. *)
Fixpoint climb (fuel : nat) (m : machine) (g : list nat) : list (list nat) :=
  match fuel with
  | 0 => [g]
  | S n => if same_path (up_of m g) g then [g] else g :: climb n m (up_of m g)
  end.
Definition chain (m : machine) g := climb (length (groups m)) m g.
Definition within (m : machine) (g a : list nat) : bool := existsb (same_path a) (chain m g).
Definition strictly (m : machine) (g a : list nat) : bool := within m g a && negb (same_path g a).

(* The frame a tell is judged by: the nearest group that is neither a
   trial nor a round; and the groups from [g] out to it. *)
(* A trial and a round are seen through: their work is their frame's. *)
Definition through (m : machine) g := match kind_of m g with Trial | Round _ _ _ _ => true | _ => false end.
(* A block's group, or Root: outside every attempt of a block. *)
Definition is_block (m : machine) g := match kind_of m g with Block _ | Root => true | _ => false end.
Definition frame_of (m : machine) g := hd g (filter (fun h => negb (through m h)) (chain m g)).
Fixpoint upto_frame (m : machine) (l : list (list nat)) : list (list nat) :=
  match l with [] => [] | h :: rest => if through m h then h :: upto_frame m rest else [h] end.
Definition to_frame (m : machine) g := upto_frame m (chain m g).
(* The attempt [g] is in: the nearest group around it that is not a
   round. A conflict fails it, and it chooses the items made in it. *)
Definition attempt_of (m : machine) g := hd g (filter (fun x => match kind_of m x with Round _ _ _ _ => false | _ => true end) (chain m g)).

(* The block a task works for: its outermost question. *)
Definition block_of (t : task) : nat := match outermost (map fst (open_of t)) with Some b => b | None => 0 end.

(* ------------------------------------------------------------ the store *)

(* A fact as [g] sees it: what the layers from Root in to [g] hold of
   it, joined. No layer hides what a layer around it holds. A join that
   refuses keeps the inner value: a tell is judged against what is
   held, so no layer holds what its chain refuses. *)
Definition layer_of (m : machine) g := match find_group m g with Some h => layer h | None => [] end.
Definition held_in (m : machine) (gs : list (list nat)) (f : nat) : option nat :=
  fold_right (fun l acc =>
                match find l f, acc with
                | Some v, Some w => match improve f w v with Some x => Some x | None => Some v end
                | Some v, None => Some v
                | None, _ => acc
                end) None (map (layer_of m) gs).

(* The groups a tell in [g] is judged against: from [g] out to the
   innermost round, or to Root where there is none. A round meets its
   frame only where it is kept (Oz's merge of a space into its parent),
   so whatever its frame holds, what a round tells stays in it until
   then, and a round run again leaves nothing in its frame. *)
Fixpoint upto_round (m : machine) (l : list (list nat)) : list (list nat) :=
  match l with
  | [] => []
  | h :: rest => match kind_of m h with Round _ _ _ _ => [h] | _ => h :: upto_round m rest end
  end.

(* A block has left once its question has answered. *)
Definition gone (m : machine) (b : nat) : bool := existsb (fun e => Nat.eqb (key_of (fst e) []) b) (verdicts m).

Definition made_of (m : machine) g := match find_group m g with Some h => made h | None => [] end.
Definition owes_of (m : machine) g := match find_group m g with Some h => owes h | None => [] end.
Definition ends_of (m : machine) g := match find_group m g with Some h => ends h | None => [] end.

(* Made in the frame of [g]: a cell made there or in a trial of it, or, in
   a block's try, the block's facts. *)
Definition made_here (m : machine) g (f : nat) : bool :=
  match fact_of_code f with
  | Owned b _ => match kind_of m (frame_of m g) with Try b' => Nat.eqb b b' | _ => false end
  | Made c => existsb (fun h => existsb (Nat.eqb c) (made_of m h)) (to_frame m g)
  end.

(* Made anywhere inside [g]. A block's facts are made in its group, and
   told only in its try: a group with neither inside it cannot have them
   told. *)
Definition made_inside (m : machine) g (f : nat) : bool :=
  match fact_of_code f with
  | Owned b _ => existsb (fun h => match kind h with
                                   | Try b' => Nat.eqb b b' && within m (gid h) g
                                   | Block q => Nat.eqb b (key_of q []) && within m (gid h) g
                                   | _ => false end) (groups m)
  | Made c => existsb (fun h => within m (gid h) g && existsb (Nat.eqb c) (made h)) (groups m)
  end.

(* Made in a group around [g], up to Root: a hole made there stays
   there or moves further out, never into [g]'s frame. A block's facts
   are made with its group, around every task of the block. *)
Definition made_around (m : machine) g (f : nat) : bool :=
  match fact_of_code f with
  | Owned _ _ => true
  | Made c => existsb (fun h => existsb (Nat.eqb c) (made_of m h)) (chain m g)
  end.

(* A fact as a task in [g] sees it: what the layers from Root in to [g]
   hold of it, joined, but where a round lies between a layer and the
   group that made the fact. Inside a round, what is told of a fact made
   outside it (by the round or by a trial in it) is judged against the
   round only, and stays provisional until the round is kept: no read sees
   it before. So every layer a read sees was told against the fact's
   maker, and no read sees less after a step than before. *)
Definition is_round (m : machine) g := match kind_of m g with Round _ _ _ _ => true | _ => false end.
(* The innermost round at or around [h]. *)
Definition round_around (m : machine) h := List.find (is_round m) (chain m h).
Definition held (m : machine) g (f : nat) : option nat :=
  held_in m (filter (fun h => match round_around m h with Some r => made_inside m r f | None => true end) (chain m g)) f.

(* A block's fact is seen by its own block, and by the others once it has
   left. *)
Definition seen (m : machine) (t : task) (f : nat) : option nat :=
  match fact_of_code f with
  | Owned b _ => if Nat.eqb b (block_of t) || gone m b then held m (group_of t) f else None
  | Made _ => held m (group_of t) f
  end.

(* What [g] holds of a fact read whole: what was told of it, or, where
   nothing was, the value it starts from. *)
Definition held_whole (m : machine) g (c : nat) : option nat :=
  match held m g c with Some v => Some v | None => whole c end.

(* A fact a group froze that it no longer sees at the value it froze: a
   write moved it. The group, the fact, and the group whose layer holds
   what moved it. *)
Definition moved_frozen (m : machine) : option (list nat * nat * list nat) :=
  match List.find (fun e => let '(y, (f, v)) := e in negb (match held_whole m y f with Some w => Nat.eqb w v | None => false end))
                  (flat_map (fun h => map (fun e => (gid h, e)) (frozen h)) (groups m)) with
  | Some (y, (f, v)) =>
      let above x := match find (layer_of m x) f with Some w => negb (at_least improve f w v) | None => false end in
      Some (y, f, hd y (filter above (chain m y)))
  | None => None
  end.

(* The run ends at a fault of the rules: nothing is left to step but Root
   as it stands, and the log says what was fed back. *)
Definition faulted (m : machine) (why : met) : machine :=
  Machine [] (filter (fun h => same_path (gid h) []) (groups m)) [] [] [] (verdicts m) ((0, why) :: said m) (steps m).

(* ------------------------------------------------------------ editing the machine *)

Definition set_group (m : machine) (h : group) :=
  with_groups m (map (fun x => if same_path (gid x) (gid h) then h else x) (groups m)).
Definition goes_on (t : task) (p : prog) :=
  Task p (stack t) (scope_of t) (forces_of t) (open_of t) (group_of t) (advance (place_of t)) (stage_of t).
(* A tell or a read makes no name, and takes no place of its own. *)
Definition stays (t : task) (p : prog) :=
  Task p (stack t) (scope_of t) (forces_of t) (open_of t) (group_of t) (place_of t) (stage_of t).
Definition moved (t : task) g :=
  Task (prog_of t) (stack t) (scope_of t) (forces_of t) (open_of t) g (place_of t) (stage_of t).
(* A task is known by its position in the list of tasks; [i]'s replaced
   by [ts]. *)
Definition without {A} (i : nat) (l : list A) := firstn i l ++ skipn (S i) l.
Definition replace (m : machine) (i : nat) (ts : list task) := with_tasks m (ts ++ without i (tasks m)).
Definition indexed {A} (l : list A) := combine (seq 0 (length l)) l.

Definition tell_in (m : machine) g (f v : nat) :=
  match find_group m g with
  | Some h => set_group m (Group (gid h) (up h) (kind h) ((f, v) :: layer h) (made h) (main h) (ends h) (frozen h) (owes h))
  | None => m
  end.

(* What a layer holds: each fact's latest value, the latest first. *)
Definition view_layer (l : list (nat * nat)) : list (nat * nat) :=
  fold_left (fun acc e => if existsb (fun x => Nat.eqb (fst x) (fst e)) acc then acc else acc ++ [e]) l [].

(* ------------------------------------------------------------ the holes *)

(* The holes are one store of equations, whose join is first-order
   unification with the occurs check (Martelli and Montanari, "An
   efficient unification algorithm", TOPLAS 1982): two rigid heads apart,
   or a hole that would hold a term that holds it, is a conflict. It is
   concurrent constraint programming's Herbrand system (Saraswat, 1993),
   as Oz runs it, with a space for each group. A layer holds the
   equations told in it, every one, as told: a multiset, the same in
   every order, whose meaning is their unifier. A value is a handle: an
   equation names it, and nothing is copied. What a group sees is the
   unifier of the layers of its chain, from the innermost out, so that
   where two layers disagree (a round's and its frame's) the inner one is
   seen, as a join that refuses keeps the inner value.

   Of two holes, the one made deeper is bound to the other, as Oz binds
   the variable of the more local space: a chain of bindings leads to a
   hole made outermost of those it passes. A read that waits waits on
   that hole, so whether it waits on a hole made inside a group does not
   follow the order the equations were told in: it does exactly where no
   hole bound to the one it reads is made outside the group.

   A tell of an equation stands in the teller's group, whichever holes it
   binds: a conflict with what the group sees is a conflict there. It
   waits until every hole it names is made around the teller, so a
   layer's equations name only holes made around it. What an attempt or
   a trial says of the holes made outside it, its script, is what its own
   layer holds, against the store around it. Until the store around
   entails it, the group waits on a hole its script binds (it is not
   stable), so a trial is kept into its frame only once that is so; where
   the store around refuses it, the group fails as the step ends. A group
   inside answers for its own layer until it is kept, so the group that
   fails is the innermost whose equations the store refutes, whichever
   tell came first. This is how Oz decides a space (Schulte,
   "Programming Constraint Services", 2002): bind the local variable
   first, and see whether a global one was bound.

   A round's tells are judged against the round alone, and meet its
   frame where it is kept. Where they link a hole the round made to one
   made outside it (`linked`), a read of a hole it made sees, through
   them, what it told of holes made outside it, and its answer seeds the
   next run. So what such a round tells, and what each such run of it
   that was cleared told (its obligation, with the holes the run made
   bound as its own), must stay consistent with the store around, for as
   long as the round or the group it is kept into lives: the step that
   makes the store around refute it fails the attempt around the round
   (`owing_refuted`), as Oz fails a space whose parent's store refutes
   it. A round's runs are the same in every order, the obligations only
   grow, and a refutation is permanent, so whether a round fails does
   not follow the order. Of a round whose tells are not linked, no read
   sees what it told of the outside: that meets its frame where the
   round is kept, and a cleared run's goes, as Design.v forgets it.

   A hole is read by what no raise changes: its rigid head (`Final`),
   once it has one, and whether the store entails it equal to a value
   (`AtLeast`). Its parts are read through holes of the reader's own: a
   tell of the head over fresh holes binds them to the arguments.

   The model's fuel only refuses. A unification or a walk it cuts short
   answers nothing: a read or a tell that reads it has no step and waits
   on nothing a group can be stable on, and a script cut short is stable
   against nothing, so no group around it settles, takes a step or is
   refused as stuck. Where a decision cannot wait, it refuses: a keep
   whose join is cut short fails the group around, a check of what a
   round or a group owes that is cut short fails it, and an equation
   whose holes were not all reached makes its round linked, which only
   adds what the round answers for. The failures at the end of a step are
   bounded by the groups the machine holds, those set aside included
   (`all_groups`). *)
Definition hole_key (x : nat) : nat := fact_code (Made x).

(* A variable of the unifier: a hole, and the runs of the obligation that
   binds it as its own, or [] for a hole of the machine. A cleared run
   made its holes at the places the next run makes its own, so an
   obligation's holes are told apart by its runs, not renamed. *)
Fixpoint same_runs (a b : runs) : bool :=
  match a, b with
  | [], [] => true
  | (g, x) :: a, (h, y) :: b => same_path g h && Nat.eqb x y && same_runs a b
  | _, _ => false
  end.
Definition var := (runs * nat)%type.
Definition same_var (a b : var) := same_runs (fst a) (fst b) && Nat.eqb (snd a) (snd b).
Definition live (c : nat) : var := ([], c).

(* The unifier: each variable bound to a value, read in the runs it was
   told in, or to another variable. It is made from the equations where
   it is read, and no step keeps it. *)
Inductive bound := To_value (ctx : runs) (v : nat) | To_hole (c : var).
(* Where a variable or a value leads: an unbound variable, or a value
   with a rigid head, its arguments read in [ctx]. *)
Inductive lead := At_hole (c : var) | At_term (ctx : runs) (v head : nat) (args : list nat).
(* One side of an equation: a variable, or a value read in [ctx]. *)
Inductive side := Of_hole (c : var) | Of_value (ctx : runs) (v : nat).
Definition side_of (b : bound) : side := match b with To_hole c => Of_hole c | To_value ctx v => Of_value ctx v end.

Fixpoint find_var (s : list (var * bound)) (c : var) : option bound :=
  match s with [] => None | (x, b) :: rest => if same_var x c then Some b else find_var rest c end.

(* [binder ctx c]: the runs of the variable hole [c] is, named in a value
   read in [ctx]. *)
Fixpoint walk (binder : runs -> nat -> runs) (fuel : nat) (s : list (var * bound)) (c : var) : lead :=
  match fuel with
  | 0 => At_hole c
  | S n => match find_var s c with
           | None => At_hole c
           | Some (To_hole c') => walk binder n s c'
           | Some (To_value ctx w) => match shape_of w with
                                      | Refers c' => walk binder n s (binder ctx c', c')
                                      | Rigid h a => At_term ctx w h a
                                      end
           end
  end.
(* No chain of bindings is longer than the store: the occurs check keeps
   it free of cycles. *)
Definition resolve binder (s : list (var * bound)) (x : side) : lead :=
  match x with
  | Of_hole c => walk binder (S (length s)) s c
  | Of_value ctx v => match shape_of v with
                      | Refers c => walk binder (S (length s)) s (binder ctx c, c)
                      | Rigid h a => At_term ctx v h a
                      end
  end.

(* Whether [x] occurs in [v] under [s]; None where the fuel ran out. *)
Fixpoint occurs binder (fuel : nat) (s : list (var * bound)) (x : var) (v : side) : option bool :=
  match fuel with
  | 0 => None
  | S n =>
      match resolve binder s v with
      | At_hole c => Some (same_var c x)
      | At_term ctx _ _ args =>
          fold_right (fun a acc => match acc with
                                   | Some true => Some true
                                   | Some false => occurs binder n s x (Of_value ctx a)
                                   | None => match occurs binder n s x (Of_value ctx a) with Some true => Some true | _ => None end
                                   end) (Some false) args
      end
  end.

Inductive unified := Solved (s : list (var * bound)) | Clashes | Spent.

(* [s] with the equations [eqs] solved into it; a binding is added at the
   head, so what equations add is a prefix. Of two variables, the one made
   deeper ([depth]) is bound. *)
Fixpoint unify binder (fuel : nat) (depth : var -> nat) (s : list (var * bound)) (eqs : list (side * side)) : unified :=
  match fuel with
  | 0 => Spent
  | S n =>
      match eqs with
      | [] => Solved s
      | (a, b) :: rest =>
          let bind x to := match occurs binder n s x (side_of to) with
                           | Some false => unify binder n depth ((x, to) :: s) rest
                           | Some true => Clashes
                           | None => Spent
                           end in
          match resolve binder s a, resolve binder s b with
          | At_hole x, At_hole y => if same_var x y then unify binder n depth s rest
                                   else if Nat.leb (depth y) (depth x) then bind x (To_hole y) else bind y (To_hole x)
          | At_hole x, At_term ctx v _ _ => bind x (To_value ctx v)
          | At_term ctx v _ _, At_hole y => bind y (To_value ctx v)
          | At_term c1 _ h xs, At_term c2 _ k ys =>
              if Nat.eqb h k && Nat.eqb (length xs) (length ys)
              then unify binder n depth s (map (fun e => (Of_value c1 (fst e), Of_value c2 (snd e))) (combine xs ys) ++ rest)
              else Clashes
          end
      end
  end.
(* The fuel, from what a unification reads. A value's size as a tree,
   where its parts were made before it and so have smaller codes; the
   widest value of a store and of equations; how much a store can
   multiply a term's size as it resolves it. Martelli and Montanari's
   measure falls at every step (rules/StoreOutcomes.v,
   `unify_fuel_enough`): a binding takes one of the variables the
   equations name, which are no more than their size, and every other
   step shortens the equations, which a binding lengthens by at most what
   the store multiplies. So a unification finishes within `steps_for` of
   those. The fuel is exponential in the store, but no evaluation
   computes it: the search runs with a constant, where cutting short
   only blocks. *)
Fixpoint tree_size (fuel v : nat) : nat :=
  match fuel with
  | 0 => 1
  | S n => match shape_of v with Refers _ => 1 | Rigid _ a => S (list_sum (map (tree_size n) a)) end
  end.
Definition value_size (v : nat) : nat := tree_size (S v) v.
Definition side_size (x : side) : nat := match x with Of_hole _ => 1 | Of_value _ v => value_size v end.
Definition widest (s : list (var * bound)) (eqs : list (side * side)) : nat :=
  S (list_max (map (fun e => side_size (side_of (snd e))) s ++ flat_map (fun e => [side_size (fst e); side_size (snd e)]) eqs)).
Fixpoint growth (n : nat) (s : list (var * bound)) : nat :=
  match s with [] => 1 | _ :: r => growth n r * growth n r * n end.
(* Steps enough for [k] variables left, equations of size [w], values of
   size [n], a store that multiplies a size by [p]. *)
Fixpoint steps_for (n k w p : nat) : nat :=
  match k with
  | 0 => S w
  | S k' => S w + S (n * p) + steps_for n k' (w * (2 * (n * (p * p * n)))) (p * p * n)
  end.
Definition enough_steps (s : list (var * bound)) (eqs : list (side * side)) : nat :=
  let n := widest s eqs in
  let p := growth n s in
  let w := length eqs * (2 * (n * p)) in
  steps_for n w w p.
(* Enough for a walk of the terms of [x] resolved under [s]. *)
Definition enough_walk (s : list (var * bound)) (x : side) : nat :=
  let n := widest s [(x, x)] in S (n * growth n s).
(* The fuels the machine runs with. A run evaluated in full (the
   catalogue, the search) puts a constant in their place. *)
Definition unify_fuel (s : list (var * bound)) (eqs : list (side * side)) : nat := enough_steps s eqs.
Definition walk_fuel (s : list (var * bound)) (x : side) : nat := enough_walk s x.

(* Each of [l], or None where one is. *)
Fixpoint all_of {A} (l : list (option (list A))) : option (list A) :=
  match l with
  | [] => Some []
  | None :: _ => None
  | Some a :: rest => match all_of rest with Some b => Some (a ++ b) | None => None end
  end.
(* The holes, unbound under [s], that a side names; None where the fuel
   ran out before every one was reached. *)
Fixpoint free_holes binder (fuel : nat) (s : list (var * bound)) (x : side) : option (list var) :=
  match fuel with
  | 0 => None
  | S n => match resolve binder s x with
           | At_hole c => Some [c]
           | At_term ctx _ _ args => all_of (map (fun a => free_holes binder n s (Of_value ctx a)) args)
           end
  end.
(* A proof reads what unification gives through its theorems, never by
   running it. *)
Global Opaque unify_fuel walk_fuel unify free_holes.

(* The store of the machine names only its own holes. *)
Definition nowhere : runs -> nat -> runs := fun _ _ => [].
(* An equation told of hole [x]. *)
Definition equation (x v : nat) : side * side := (Of_hole (live x), Of_value [] v).

(* The bindings equations add to [s]. *)
Definition added (depth : var -> nat) (s : list (var * bound)) (eqs : list (nat * nat)) : unified :=
  let eqs' := map (fun e => equation (fst e) (snd e)) eqs in
  match unify nowhere (unify_fuel s eqs') depth s eqs' with
  | Solved s' => Solved (firstn (length s' - length s) s')
  | u => u
  end.
(* The holes bindings [d] added to [s] name: each hole bound, and the
   holes left unbound in what it is bound to; None where a walk was cut
   short. Which hole of a class is bound, and so named, follows the order
   of the equations; the classes of the holes named do not
   (rules/StoreOutcomes.v). *)
Definition named (s d : list (var * bound)) : option (list nat) :=
  option_map (nodup Nat.eq_dec)
    (all_of (map (fun e => option_map (fun hs => snd (fst e) :: map snd hs) (free_holes nowhere (walk_fuel (d ++ s) (side_of (snd e))) (d ++ s) (side_of (snd e)))) d)).
(* The holes a value names, read as it was told; None where cut short. *)
Definition holes_of (v : nat) : option (list nat) := option_map (map snd) (free_holes nowhere (walk_fuel [] (Of_value [] v)) [] (Of_value [] v)).

(* The equations a layer holds, the earliest first; and what it holds of
   the other facts. *)
Definition equations (l : list (nat * nat)) : list (nat * nat) :=
  flat_map (fun e => match fact_of_code (fst e) with Made x => [(x, snd e)] | Owned _ _ => [] end) (rev l).
Definition owned_part (l : list (nat * nat)) : list (nat * nat) :=
  filter (fun e => match fact_of_code (fst e) with Made _ => false | Owned _ _ => true end) l.

(* How deep the group that made hole [y] is: the length of its chain. *)
Definition depth_of (m : machine) (y : nat) : nat :=
  match List.find (fun h => existsb (Nat.eqb y) (made h)) (groups m) with Some h => length (chain m (gid h)) | None => 0 end.
(* A variable of an obligation is deeper than every hole of the machine. *)
Definition var_depth (m : machine) (c : var) : nat :=
  match fst c with [] => depth_of m (snd c) | _ => S (length (groups m)) end.

(* The unifier of the layers of [gs], innermost first; an equation the
   layers inside it refuse is passed over; None where a unification was
   cut short, which every reader takes as having no answer. As a step
   ends, the layers from a group out to the innermost round agree: a
   group whose equations the store around refutes fails then
   (`refuted`). A read of a hole made inside a round also joins the
   layers past it, which may disagree with what the round told of holes
   made outside it; then what the read gives follows the order of the
   equations (program 11 of the holes' search). *)
Definition store_of (m : machine) (gs : list (list nat)) : option (list (var * bound)) :=
  fold_left (fun acc g => fold_left (fun acc e => match acc with
                                                  | None => None
                                                  | Some s => match unify nowhere (unify_fuel s [equation (fst e) (snd e)]) (var_depth m) s [equation (fst e) (snd e)] with
                                                              | Solved s' => Some s' | Clashes => Some s | Spent => None end
                                                  end)
                                    (equations (layer_of m g)) acc) gs (Some []).
(* What a tell in [g] is judged against: out to the innermost round. *)
Definition tell_store (m : machine) g := store_of m (upto_round m (chain m g)).
(* What a read in [g] of hole [x] sees: the layers [held] sees of it. *)
Definition read_store (m : machine) g (x : nat) :=
  store_of m (filter (fun h => match round_around m h with Some r => made_inside m r (hole_key x) | None => true end) (chain m g)).

(* Where hole [x] leads under [s]: the walk is as long as the store, which
   the occurs check keeps free of cycles. *)
Definition hole_lead (s : list (var * bound)) (x : nat) : lead := walk nowhere (S (length s)) s (live x).
(* The rigid head of hole [x], once it has one. *)
Definition hole_head (m : machine) g (x : nat) : option nat :=
  if negb (is_hole x) then None else
  match read_store m g x with
  | Some s => match hole_lead s x with At_term _ _ h _ => Some h | At_hole _ => None end
  | None => None
  end.
(* What the store adds to entail [x = v]: nothing where it entails it. *)
Definition hole_needs (m : machine) g (x v : nat) : unified :=
  match read_store m g x with Some s => added (var_depth m) s [(x, v)] | None => Spent end.
(* Whether the store entails [x = v]. *)
Definition hole_entails (m : machine) g (x v : nat) : bool :=
  is_hole x && match hole_needs m g x v with Solved [] => true | _ => false end.
(* What a read of [x] waits on: every hole the bindings it lacks name.
   Any of them that only a group can bind keeps it waiting on that group.
   A read whose unification or walk was cut short waits on nothing a
   group can be stable on, so no group around it settles. *)
Definition hole_waits (m : machine) g (x v : nat) : list nat :=
  match hole_needs m g x v, read_store m g x with
  | Solved [], _ | Clashes, _ => [hole_key x]
  | Solved d, Some s => match named s d with Some ns => map hole_key ns | None => [] end
  | _, _ => []
  end.

(* The script of an attempt, a frame or a trial, against the store around
   it: entailed, refused with an equation, waiting on the holes the
   bindings it lacks name, one at least made outside it, or cut short. It
   is what its own layer holds; what a group inside it told is that
   group's script until the group is kept into it. So the innermost
   group whose equations the store around refutes is the one that fails,
   whichever came first, the tell inside or the one around, and a trial
   is not kept into its frame before the store around entails what it
   said of the holes made outside it. A round has no script: its tells
   meet its frame where it is kept. *)
Inductive script := Entailed | Refuses (x v : nat) | Pending (fs : list nat) | Cut.
Definition script_of (m : machine) g : script :=
  match kind_of m g with
  | Round _ _ _ _ | Root => Entailed
  | _ =>
      let eqs := equations (layer_of m g) in
      match tell_store m (up_of m g) with
      | None => Cut
      | Some s =>
          match added (var_depth m) s eqs with
          | Solved d => match filter (fun e => negb (made_inside m g (hole_key (snd (fst e))))) d with
                        | [] => Entailed
                        | _ => match named s d with Some ns => Pending (map hole_key ns) | None => Cut end
                        end
          | Clashes => match eqs with (x, v) :: _ => Refuses x v | [] => Entailed end
          | Spent => Cut
          end
      end
  end.
(* The holes a group waits on before it can be stable: those its script
   names. It is stable against a group only where every one is made
   inside that group, since the store around refutes it by binding any;
   a script cut short is stable against none (`stable_in`). *)
Definition script_waits (m : machine) (h : group) : option (list nat) :=
  match script_of m (gid h) with Pending fs => Some fs | _ => None end.

(* Whether what [r] told links a hole made inside it to one made outside
   it: an equation that names both. Only then can a read of a hole [r]
   made reach, through what [r] told, a hole made outside it (no layer
   around [r] names a hole made inside it), so only then can its answer
   follow what it told of the outside. A trial in [r] answers for itself
   until it is kept into [r]. An equation whose holes were not all
   reached counts as linked: that only adds what [r] answers for, so a
   limit can only refuse. *)
Definition linked (m : machine) r : bool :=
  existsb (fun e => match holes_of (snd e) with
                    | Some hs => existsb (fun y => made_inside m r (hole_key y)) (fst e :: hs) &&
                                 existsb (fun y => negb (made_inside m r (hole_key y))) (fst e :: hs)
                    | None => true
                    end)
          (equations (layer_of m r)).

(* The runs of the variable hole [c] is, named in an obligation of runs
   [p] among [os]: the innermost of [p]'s runs whose obligation made [c],
   or [] for a hole of the machine. *)
Fixpoint binder_in (os : list owed) (fuel : nat) (p : runs) (c : nat) : runs :=
  match fuel, p with
  | S n, _ :: rest =>
      if existsb (fun o => same_runs (owed_run o) p && existsb (Nat.eqb c) (owed_dead o)) os then p else binder_in os n rest c
  | _, _ => []
  end.
Definition binder_of (os : list owed) (p : runs) (c : nat) : runs := binder_in os (length p) p c.

(* Whether the layers of [gs] and the obligations [os] have a unifier:
   each obligation with the holes its run made as its own. None where the
   unification was cut short. *)
Definition agree (m : machine) (gs : list group) (os : list owed) : option bool :=
  let told := map (fun e => equation (fst e) (snd e)) (flat_map (fun h => equations (layer h)) gs) in
  let owed_by o := map (fun e => (Of_hole (binder_of os (owed_run o) (fst e), fst e), Of_value (owed_run o) (snd e))) (owed_eqs o) in
  let eqs := told ++ flat_map owed_by os in
  match unify (binder_of os) (unify_fuel [] eqs) (var_depth m) [] eqs with
  | Solved _ => Some true | Clashes => Some false | Spent => None
  end.

(* What a group answers for to the store around: what it owes, and its
   layer, but a round's only where it is linked: what a round tells that
   no read of it can see meets its frame where it is kept, as a tell of a
   fact made outside it. *)
Definition answers_layers (m : machine) (h : group) : list group :=
  match kind h with
  | Round _ _ _ _ => if linked m (gid h) then [h] else []
  | _ => [h]
  end.
(* A round, or a group that owes, that the store around refutes: the
   layers and obligations of the groups around it agree, and with what
   it answers for they do not. A unification cut short counts as a
   refutation: a limit only refuses. *)
Definition owing_refuted (m : machine) (h : group) : bool :=
  match kind h, owes h with
  | Root, _ => false
  | Round _ _ _ _, _ | _, _ :: _ =>
      let around := filter (fun x => existsb (same_path (gid x)) (chain m (up h))) (groups m) in
      let os := flat_map owes around in
      match answers_layers m h, owes h with
      | [], [] => false
      | own, mine => match agree m around os, agree m (own ++ around) (mine ++ os) with
                     | Some a, Some b => a && negb b
                     | _, _ => true
                     end
      end
  | _, [] => false
  end.

(* An equation [x = v] told in [g], against what [g] is judged against;
   Spent where that was cut short. *)
Definition tell_outcome (m : machine) g (x v : nat) : unified :=
  match tell_store m g with Some s => unify nowhere (unify_fuel s [equation x v]) (var_depth m) s [equation x v] | None => Spent end.

(* [v] told of [f] in [g]: refused where it conflicts with what the
   groups it is judged against hold of [f]; else [g]'s layer holds the
   join of what was told in it, so a layer is the same whatever order its
   tells and the groups around came in. *)
Definition told_in (m : machine) g (f v : nat) : option machine :=
  match fact_of_code f with
  | Made x => match tell_outcome m g x v with Solved _ => Some (tell_in m g f v) | _ => None end
  | Owned _ _ =>
  let fits := match held_in m (upto_round m (chain m g)) f with
              | Some w => match improve f w v with Some _ => true | None => false end
              | None => true end in
  if negb fits then None else
  match find (layer_of m g) f with
  | None => Some (tell_in m g f v)
  | Some o => match improve f o v with
              | Some x => Some (if Nat.eqb x o then m else tell_in m g f x)
              | None => None
              end
  end
  end.

(* Every group, task, waiter, item and trial set aside under [g] renamed
   from [g] to [n]: what was inside [g] is then inside [n]. *)
Definition rehomed (m : machine) (g n : list nat) : machine :=
  let into x := if same_path x g then n else x in
  Machine (map (fun t => moved t (into (group_of t))) (tasks m))
          (map (fun h => Group (gid h) (into (up h)) (kind h) (layer h) (made h) (main h) (ends h) (frozen h) (owes h)) (groups m))
          (map (fun e => let '(a, k, t) := e in (a, k, moved t (into (group_of t)))) (awaiting m))
          (map (fun e => let '(h, s, t) := e in (into h, s, moved t (into (group_of t)))) (items m))
          (aside m) (verdicts m) (said m) (steps m).

(* ------------------------------------------------------------ a group ends *)

(* The attempt that waits for [g] goes on with [r]: where it waits,
   which for a frame is the place after the frame, or at [at_], where a
   kept frame's body ended. This is the one place that says where an
   attempt goes on. *)
Definition resume (m : machine) g (r : result) (at_ : option (list nat)) :=
  match List.find (fun e => same_path (fst (fst e)) g) (awaiting m) with
  | Some (_, k, t) =>
      let p := match at_ with Some p => p | None => place_of t end in
      with_awaiting (with_tasks m (Task (k r) (stack t) (scope_of t) (forces_of t) (open_of t) (group_of t) p (stage_of t)
                                   :: tasks m))
                    (filter (fun e => negb (same_path (fst (fst e)) g)) (awaiting m))
  | None => m
  end.

(* [g] and everything inside it gone; what waits for [g] stays. *)
Definition cleared (m : machine) g :=
  let ins x := within m x g in
  Machine (filter (fun t => negb (ins (group_of t))) (tasks m))
          (filter (fun h => negb (ins (gid h))) (groups m))
          (filter (fun e => same_path (fst (fst e)) g || negb (ins (group_of (snd e)))) (awaiting m))
          (filter (fun e => negb (ins (fst (fst e)))) (items m))
          (filter (fun e => negb (ins (trial_of e))) (aside m))
          (verdicts m) (said m) (steps m).

(* A group ends refused: it is cleared, and the attempt gets [r]. A
   trial's frame gets back what the trial took from it. What a block's
   try that ends so met goes to the log. *)
Definition ended (m : machine) g (why : option met) (r : result) :=
  let m0 := cleared m g in
  let m1 := match kind_of m g, why with
            | Try b, Some w => with_said m0 ((b, w) :: said m0)
            | Block q, _ => let m' := with_verdicts m0 ((q, r) :: verdicts m0) in
                            match why with Some w => with_said m' ((key_of q [], w) :: said m') | None => m' end
            | _, _ => m0
            end in
  let m2 := match List.find (fun e => same_path (trial_of e) g) (aside m) with
            | Some (Aside _ (Saved ts gs ws its xs)) =>
                Machine (ts ++ tasks m1) (gs ++ groups m1) (ws ++ awaiting m1) (its ++ items m1) (xs ++ aside m1)
                        (verdicts m1) (said m1) (steps m1)
            | None => m1
            end in
  resume m2 g r None.

(* A group fails, or is refused as stuck: the attempt gets the fixed
   refusal. *)
Definition drop (m : machine) g (why : option met) := ended m g why (Refused taken_back).

(* A conflict, met in [g]'s layer: the one way a conflict is handled,
   whether a tell, a check or a kept group's join met it. The attempt [g]
   is in fails; outside every try that is the block's group, so the block
   is refused and its work goes, as a stop passes through every
   continuation in Design.v. *)
Definition conflict (m : machine) g (why : met) : machine := drop m (attempt_of m g) (Some why).

(* [l], a layer, joined into [u] fact by fact; or the fact and value
   whose join refuses. *)
Definition join_into (m : machine) u (l : list (nat * nat)) : machine + (nat * nat) :=
  fold_right (fun e acc =>
                match acc with
                | inr x => inr x
                | inl m' => let '(f, v) := e in match told_in m' u f v with Some m'' => inl m'' | None => inr (f, v) end
                end) (inl m) (rev (view_layer (owned_part l)) ++ map (fun e => (hole_key (fst e), snd e)) (equations l)).

(* A group kept: its layer is joined into the group around, its cells and
   what is still inside it go there, and a trial's frame forgets what was
   set aside. Where a join refuses, the group around fails. *)
Definition keep (m : machine) g (v : nat) :=
  let u := up_of m g in
  match join_into m u (layer_of m g) with
  | inr (f, w) =>
      conflict m u (Clash f w)
  | inl m1 =>
      let m2 := match find_group m1 u with
                | Some h => set_group m1 (Group (gid h) (up h) (kind h) (layer h) (made_of m g ++ made h) (main h) (ends h) (frozen h) (owes_of m g ++ owes h))
                | None => m1 end in
      let m3 := rehomed m2 g u in
      let m4 := Machine (tasks m3) (filter (fun h => negb (same_path (gid h) g)) (groups m3)) (awaiting m3) (items m3)
                        (filter (fun e => negb (same_path (trial_of e) g)) (aside m3))
                        (verdicts m3) (said m3) (steps m3) in
      resume m4 g (Ok v) (match kind_of m g with Frame | Try _ => Some (ends_of m g) | _ => None end)
  end.

(* ------------------------------------------------------------ the step of a task *)

Definition passed (q : nat) (r : result) :=
  match r with Ok w => if passes (declare q) w then Ok w else Refused not_passed | _ => r end.

(* [t], at [i], enters a question's rule, on its view, under it, at its
   stage, with the asker's frame to return to; or is answered at once,
   where the question has no view, or asks itself. A question that
   assumes something of itself runs its rule in a round: a group of its
   own, named by where the rule starts. *)
Definition enter_rule (m : machine) (i : nat) (t : task) (q : nat) (us : list nat) (k : result -> prog) : machine :=
  match view_of (scope_of t) us with
  | None => replace m i [goes_on t (k (Refused no_entry))]
  | Some v =>
      let key := key_of q v in
      match find (open_of t) key with
      | Some (Some a) => replace m i [goes_on t (k (Ok a))]
      | Some None => replace m i [goes_on t (k (Refused asks_itself))]
      | None =>
          let back := Back k (Some q) (scope_of t) (forces_of t) (open_of t) (place_of t) (stage_of t) in
          let at_ := 0 :: place_of t in
          match assumed (declare q) with
          | None =>
              replace m i [Task (rule q) (back :: stack t) v (forces_of t) ((key, None) :: open_of t) (group_of t) at_
                                (stage (declare q))]
          | Some x =>
              let start := Task (rule q) [MainOf at_] v (forces_of t) ((key, Some x) :: open_of t) at_ at_ (stage (declare q)) in
              let m1 := replace m i [] in
              Machine (start :: tasks m1) (Group at_ (group_of t) (Round q key x start) [] [] None [] [] [] :: groups m1)
                      ((at_, fun r => Ret r, Task (Ret (Ok 0)) (back :: stack t) (scope_of t) (forces_of t) (open_of t)
                                                  (group_of t) (place_of t) (stage_of t)) :: awaiting m1)
                      (items m1) (aside m1) (verdicts m1) (said m1) (steps m1)
          end
      end
  end.

(* A round whose answer moved what it assumes, to [y]: it is cleared, and
   the next round starts at the same place from [y]. Where what the
   cleared run told was linked to the outside, it stays as the round's
   obligation, the holes the run made bound in it as its own (its runs:
   the round and what the run assumed, [x]): its answer may have been
   read from what it told, and seeds the next run. An
   obligation the round answers for from a run inside it is nested in
   the run; one from an earlier run of the round stays as it is. *)
Definition again (m : machine) g (q key x y : nat) (start : task) :=
  let begun := Task (prog_of start) (stack start) (scope_of start) (forces_of start) ((key, Some y) :: tl (open_of start))
                    g (place_of start) (stage_of start) in
  let run := (g, x) in
  let ours := match find_group m g with Some h => [h] | None => [] end in
  let told := equations (layer_of m g) in
  let dead := flat_map (fun h => if within m (gid h) g then made h else []) (groups m) in
  let earlier o := match rev (owed_run o) with (r, _) :: _ => same_path r g | [] => false end in
  let kept := flat_map (fun h => map (fun o => if earlier o then o else Owed (owed_run o ++ [run]) (owed_eqs o) (owed_dead o)) (owes h)) ours
              ++ (if linked m g then [Owed [run] told dead] else []) in
  let m1 := cleared m g in
  Machine (begun :: tasks m1) (Group g (up_of m g) (Round q key y begun) [] [] None [] [] kept :: groups m1) (awaiting m1) (items m1)
          (aside m1) (verdicts m1) (said m1) (steps m1).

(* A round whose answer throws its work away: a refusal, or an answer
   that moves what it assumes; and one whose answer moves nothing. *)
Definition throws (h : group) : bool :=
  match kind h, main h with
  | Round q _ x _, Some (Ok v) => match join_of (declare q) x v with Some y => negb (Nat.eqb y x) | None => true end
  | Round _ _ _ _, Some (Refused _) => true
  | _, _ => false
  end.

Definition round_kept (h : group) : bool :=
  match kind h, main h with
  | Round q _ x _, Some (Ok v) => match join_of (declare q) x v with Some y => Nat.eqb y x | None => false end
  | _, _ => false
  end.

(* A task returns [r] to its top frame. *)
Definition back_to (m : machine) (i : nat) (t : task) (r : result) : machine :=
  match stack t with
  | [] => replace m i []
  | Back k q sc fo op pl st :: rest =>
      match q with
      | Some q => replace m i [Task (k (passed q r)) rest sc fo op (group_of t) (advance pl) st]
      | None => replace m i [Task (k r) rest sc fo op (group_of t) (place_of t) st]
      end
  | MainOf g :: _ =>
      match find_group m g with
      | Some h =>
          let h' := Group (gid h) (up h) (kind h) (layer h) (made h) (Some r) (place_of t) (frozen h) (owes h) in
          let m1 := set_group (replace m i []) h' in
          (* a round whose answer moves nothing is kept as it answers *)
          match r with
          | Ok v => if round_kept h' then keep m1 g v else m1
          | Refused _ => m1
          end
      | None => replace m i []
      end
  | CheckOf q a :: _ => if agrees declare q a r then replace m i [] else conflict m (group_of t) (Unmet q a)
  | BlockOf b :: _ =>
      (* the block leaves: its verdict, and its group kept into Root *)
      let m1 := replace m i [] in keep (with_verdicts m1 ((b, r) :: verdicts m1)) (group_of t) 0
  end.

Definition holds_no_hole (f : fact) (v : nat) : bool :=
  match f with Owned _ _ => negb (existsb is_hole (cells_of v)) | Made _ => true end.

Definition reading (t : task) (q : question) : result :=
  match q with
  | Depth => Ok (length (scope_of t))
  | TypeAt l => match nth_error (scope_of t) l with Some b => Ok (type_ b) | None => Refused no_entry end
  | ValueAt l => match nth_error (scope_of t) l with Some b => Ok (code (value b)) | None => Refused no_entry end
  | KnownAt l => match nth_error (scope_of t) l with Some b => Ok (code (known b)) | None => Refused no_entry end
  | InForce c => Ok (match find (forces_of t) c with Some o => code o | None => 0 end)
  | _ => Refused no_entry
  end.

(* A put, as Design.v enters it, on the task's scope and contexts. *)
Definition entered_put (t : task) (p : put) : option (list binding * list (nat * option nat)) :=
  match enter p (State [] (place_of t) (scope_of t) (forces_of t) (open_of t) [] []) with
  | Some s => Some (scope s, forces s)
  | None => None
  end.

(* An attempt of [t], at [i], opened as group [kd]: its body runs in it,
   a frame's at the next place, a trial's under it, and [t] waits for
   it. *)
Definition attempted (m : machine) (i : nat) (t : task) (body : prog) (k : result -> prog) (kd : gkind) :=
  let n := advance (place_of t) in
  let g := group_of t in
  let m1 := replace m i [] in
  (* a trial takes what is inside its frame, and sets it aside *)
  let m2 := match kd with
            | Trial =>
                let x := strictly m1 in
                let ins y := within m1 y g in
                let s := Saved (filter (fun u => ins (group_of u)) (tasks m1))
                               (filter (fun h => x (gid h) g) (groups m1))
                               (filter (fun e => x (fst (fst e)) g) (awaiting m1))
                               (filter (fun e => ins (fst (fst e))) (items m1))
                               (filter (fun e => x (trial_of e) g) (aside m1)) in
                let m3 := rehomed m1 g n in
                Machine (tasks m3) (groups m3) (awaiting m3) (items m3) (Aside n s :: aside m3) (verdicts m3) (said m3) (steps m3)
            | _ => m1
            end in
  let at_ := match kd with Trial => 0 :: n | _ => n end in
  Machine (Task body [MainOf n] (scope_of t) (forces_of t) (open_of t) n at_ (stage_of t) :: tasks m2)
          (Group n g kd [] [] None [] [] [] :: groups m2)
          ((n, k, Task (prog_of t) (stack t) (scope_of t) (forces_of t) (open_of t) g (advance n) (stage_of t)) :: awaiting m2)
          (items m2) (aside m2) (verdicts m2) (said m2) (steps m2).

(* A block's question that has its answer waits for the rest of its work,
   and a body a trial took waits to answer its group until it is back in
   it. *)
Definition answering (t : task) : bool :=
  match prog_of t, stack t with
  | Ret _, [BlockOf _] => true
  | Ret _, MainOf g :: _ => negb (same_path (group_of t) g)
  | _, _ => false
  end.

(* A task of a later stage at an attempt waits to open a trial. *)
Definition opener (t : task) : bool :=
  match prog_of t with Attempt _ _ => Nat.ltb 0 (stage_of t) | _ => false end.

(* One step of a task; None where it is blocked. *)
Definition step_task (m : machine) (i : nat) (t : task) : option machine :=
  let g := group_of t in
  match prog_of t with
  | Ret r =>
      (* a block's question answers once nothing else of the block runs,
         no item of it is left to choose, and it is in the block's group;
         a body answers its group from the group itself *)
      match stack t with
      | [BlockOf _] => if existsb (fun e => negb (Nat.eqb (fst e) i) && within m (group_of (snd e)) g) (indexed (tasks m))
                          || existsb (fun h => strictly m (gid h) g) (groups m)
                          || existsb (fun e => within m (fst (fst e)) g) (items m)
                          || negb (same_path (up_of m g) [])
                       then None else Some (back_to m i t r)
      | MainOf g' :: _ => if same_path g g' then Some (back_to m i t r) else None
      | _ => Some (back_to m i t r)
      end
  | Ask (AtLeast (Made x) v) k => if hole_entails m g x v then Some (replace m i [stays t (k (Ok 0))]) else None
  | Ask (Final (Made x)) k =>
      match hole_head m g x with Some h => Some (replace m i [stays t (k (Ok h))]) | None => None end
  | Ask (AtLeast f v) k =>
      match seen m t (fact_code f) with
      | Some w => if at_least improve (fact_code f) v w then Some (replace m i [stays t (k (Ok 0))]) else None
      | None => None
      end
  | Ask (Final f) k =>
      match seen m t (fact_code f) with
      | Some w => if final (fact_code f) w then Some (replace m i [stays t (k (Ok w))]) else None
      | None => None
      end
  | Ask (Ruled q us) k =>
      (* a question of a later stage is not asked, but by its own check *)
      let checking := match stack t with CheckOf q' _ :: _ => Nat.eqb q q' | _ => false end in
      Some (if Nat.ltb 0 (stage (declare q)) && negb checking then replace m i [goes_on t (k (Refused not_yet))]
            else enter_rule m i t q us k)
  | Ask (NewCell kd) k =>
      let n := cell_name kd (map fst (open_of t)) (place_of t) in
      let m1 := match kd, find_group m g with
                | Hole, Some h => set_group m (Group (gid h) (up h) (kind h) (layer h) (n :: made h) (main h) (ends h) (frozen h) (owes h))
                | _, _ => m end in
      Some (replace m1 i [goes_on t (k (Ok n))])
  | Ask q k => Some (replace m i [stays t (k (reading t q))])
  | Tell (Made x) v k =>
      (* an equation, told in the teller's group; a name is never told,
         and an equation that names a hole made nowhere around the task
         is waited for, so a layer's equations name only holes made
         around it *)
      let fails := Some (conflict m g (Clash (hole_key x) v)) in
      if negb (is_hole x) then fails
      else match holes_of v with
           | None => None
           | Some hs =>
               if negb (forallb (fun y => made_around m g (hole_key y)) (x :: hs)) then None
               else match tell_outcome m g x v with
                    | Solved _ => Some (replace (tell_in m g (hole_key x) v) i [stays t k])
                    | Clashes => fails
                    | Spent => None
                    end
           end
  | Tell f v k =>
      let c := fact_code f in
      let fails := Some (conflict m g (Clash c v)) in
      if negb (holds_no_hole f v) then fails
      else if made_here m g c then
        match told_in m g c v with
        | Some m1 => Some (replace m1 i [stays t k])
        | None => fails
        end
      else
        (* made outside the frame: another block's fact fails, and so does
           the block's own fact outside its try; the block's own fact inside
           an attempt, or a hole made around the frame, is asked; a hole
           made nowhere around the task waits until it is *)
        let own := match f with Owned b _ => Nat.eqb b (block_of t) | Made c => is_hole c end in
        let outside_try := match f with Owned _ _ => is_block m (frame_of m g) | Made _ => false end in
        if negb own || outside_try then fails
        else if negb (made_around m g c) then None
        else match held m g c with
             | Some w => match improve c w v with
                         | None => fails
                         | Some u => if Nat.eqb u w then Some (replace m i [stays t k]) else None
                         end
             | None => None
             end
  | Check q us a k =>
      (* a check is a task that asks its question, whatever its stage; one
         of a later stage is an item *)
      let item := Task (Ask (Ruled q us) (fun r => Ret r)) [CheckOf q a] (scope_of t) (forces_of t) (open_of t) g
                       (place_of t) (stage_of t) in
      if Nat.eqb (stage (declare q)) 0 then Some (replace m i [goes_on t k; item])
      else let m1 := replace m i [goes_on t k] in
           Some (with_items m1 ((g, stage (declare q), item) :: items m1))
  | Put p body k =>
      match entered_put t p with
      | None => Some (replace m i [goes_on t (k (Refused put_refused))])
      | Some (sc', fo') =>
          Some (replace m i [Task body (Back k None (scope_of t) (forces_of t) (open_of t) (place_of t) (stage_of t) :: stack t)
                                  sc' fo' (open_of t) g (place_of t) (stage_of t)])
      end
  | Attempt body k =>
      (* a trial opens as a step of its frame, settled *)
      if Nat.ltb 0 (stage_of t) then None
      else let try_ := is_block m (frame_of m g) && Nat.eqb (length (open_of t)) 1 && Nat.eqb (here (place_of t)) 0 in
           Some (attempted m i t body k (if try_ then Try (block_of t) else Frame))
  end.

(* ------------------------------------------------------------ stability *)

(* What a blocked task waits on: one fact, or the holes a read of
   entailment lacks bindings of. *)
Definition waits_on (m : machine) (t : task) : list nat :=
  match prog_of t with
  | Ask (AtLeast (Made x) v) _ => hole_waits m (group_of t) x v
  | Ask (Final (Made x)) _ =>
      if is_hole x then match read_store m (group_of t) x with
                        | Some s => match hole_lead s x with At_hole c => [hole_key (snd c)] | At_term _ _ _ _ => [hole_key x] end
                        | None => []
                        end
      else [hole_key x]
  | Ask (AtLeast f _) _ | Ask (Final f) _ => [fact_code f]
  | Tell (Made x) v _ =>
      (* the holes not yet made around it; a tell cut short waits on none *)
      match holes_of v with
      | Some hs => map hole_key (filter (fun y => negb (made_around m (group_of t) (hole_key y))) (x :: hs))
      | None => []
      end
  | Tell f _ _ => [fact_code f]
  | _ => [0]
  end.
Definition can_step (m : machine) (i : nat) (t : task) : bool := match step_task m i t with Some _ => true | None => false end.
(* A fact no step can tell: a cell that is not a hole. *)
Definition untold (f : nat) : bool := match fact_of_code f with Made c => negb (is_hole c) | Owned _ _ => false end.
Definition has_left (m : machine) (f : nat) : bool :=
  match fact_of_code f with Owned b _ => gone m b | Made _ => false end.

(* Nothing inside [g] can step, and every task blocked inside it waits on
   a fact made inside [home], on a fact of a block that has left, on a
   fact no step can tell, or to open a trial: of a read of entailment,
   one of the holes it waits on is enough, since it needs them all
   bound. A group's script must wait only on holes made inside [home].
   A read, a tell or a script cut short waits on nothing that counts, so
   no group around it settles: a limit answers
   nothing there. *)
Definition stable_in (m : machine) g home : bool :=
  forallb (fun e => let '(i, t) := e in
                    negb (within m (group_of t) g) ||
                    (negb (can_step m i t) &&
                     (opener t || answering t ||
                      existsb (fun f => untold f || made_inside m home f || has_left m f) (waits_on m t))))
          (indexed (tasks m)) &&
  (* a group inside whose script waits, on a hole made inside [home] *)
  forallb (fun h => negb (within m (gid h) g) ||
                    match script_of m (gid h) with Pending fs => forallb (made_inside m home) fs | Cut => false | _ => true end) (groups m).
(* Stable against its frame: nothing outside the frame can move it. *)
Definition stable (m : machine) g : bool := stable_in m g (frame_of m g).

(* Stable against itself: no fact of the frame around can wake it. *)
Definition stable_alone (m : machine) g : bool := stable_in m g g.

(* A round that cannot take its step yet: its rule has not answered, or
   its answer throws its work away while a fact of its frame could still
   wake that work. Its waits are its frame's. *)
Definition deferring (m : machine) (h : group) : bool :=
  match kind h, main h with
  | Round _ _ _ _, None => true
  | Round _ _ _ _, Some _ =>
      throws h && negb (stable_alone m (gid h) &&
                        forallb (fun x => negb (strictly m (gid x) (gid h)) || negb (stable m (gid x))) (groups m))
  | _, _ => false
  end.

(* Stable, with no stable group inside it but a round that defers. *)
Definition settled (m : machine) g : bool :=
  stable m g && forallb (fun h => negb (strictly m (gid h) g) || negb (stable m (gid h)) || deferring m h) (groups m).


Fixpoint earlier_place (p p' : list nat) : bool :=
  match p, p' with
  | [], _ :: _ => true
  | h :: t, h' :: t' => Nat.ltb h h' || (Nat.eqb h h' && earlier_place t t')
  | _, _ => false
  end.
Definition earlier (p p' : list nat) := earlier_place (rev p) (rev p').
Definition before_item (a b : item) :=
  let '(_, s, t) := a in let '(_, s', t') := b in
  Nat.ltb s s' || (Nat.eqb s s' && earlier (place_of t) (place_of t')).
Definition least {A} (lt : A -> A -> bool) (l : list A) : option A :=
  fold_left (fun acc x => match acc with Some y => if lt x y then Some x else acc | None => Some x end) l None.
(* The position of the least of those [ok], by [lt]. *)
Definition least_at {A} (ok : A -> bool) (lt : A -> A -> bool) (l : list A) : option nat :=
  option_map fst (least (fun a b => lt (snd a) (snd b)) (filter (fun e => ok (snd e)) (indexed l))).

(* Which opener first: the earliest place, then the earliest group. *)
Definition before_opener (a b : task) :=
  earlier (place_of a) (place_of b) || (same_path (place_of a) (place_of b) && earlier (group_of a) (group_of b)).

(* The groups a stuck [g] may refuse: those inside it with nothing open
   inside, a trial counted whole; or [g] itself, and a trial always
   itself: a search that cannot finish is a failed alternative. *)
Definition stuck_inside (m : machine) g : list (list nat) :=
  if through m g then [g] else
  let inner := filter (fun h => strictly m (gid h) g) (groups m) in
  let hidden h := existsb (fun x => through m (gid x) && strictly m h (gid x)) inner in
  let leaf h := through m h || negb (existsb (fun x => strictly m (gid x) h) inner) in
  match filter (fun h => leaf h && negb (hidden h)) (map gid inner) with [] => [g] | l => l end.

(* What the tasks of a group refused as stuck waited on. *)
Definition waited (m : machine) g : list (nat * met) :=
  flat_map (fun t => map (fun f => (block_of t, Waited f)) (waits_on m t)) (filter (fun t => within m (group_of t) g) (tasks m)) ++
  flat_map (fun h => match script_waits m h, kind_of m g with
                     | Some fs, Try b => map (fun f => (b, Waited f)) fs
                     | Some fs, Block q => map (fun f => (key_of q [], Waited f)) fs
                     | _, _ => [] end) (filter (fun h => within m (gid h) g) (groups m)).

(* The fact read whole that [t], inside [g], waits to read, where [g] can
   freeze it: it is told on [g]'s line to its frame. *)
Definition reads_whole (m : machine) g (t : task) : option nat :=
  match prog_of t with
  | Ask (Final f) _ => let c := fact_code f in
                       match whole c with
                       | Some _ => if within m (group_of t) g && made_here m g c then Some c else None
                       | None => None
                       end
  | _ => None
  end.

(* Of the facts read whole that tasks inside [g] wait to read, the one [g]
   freezes first: the greatest code, an order the facts fix. *)
Definition to_freeze (m : machine) g : option nat :=
  match flat_map (fun t => match reads_whole m g t with Some c => [c] | None => [] end) (tasks m) with
  | [] => None
  | cs => Some (list_max cs)
  end.

(* [g] freezes [c] at what it holds of it, and every task inside [g] that
   waits to read [c] reads that value. *)
Definition answered (m : machine) g (c v : nat) (t : task) : task :=
  match prog_of t with
  | Ask (Final f) k => if within m (group_of t) g && Nat.eqb (fact_code f) c then stays t (k (Ok v)) else t
  | _ => t
  end.
Definition freeze (m : machine) g (c : nat) :=
  match find_group m g, held_whole m g c with
  | Some h, Some v =>
      let m1 := set_group m (Group (gid h) (up h) (kind h) (layer h) (made h) (main h) (ends h) ((c, v) :: frozen h) (owes h)) in
      with_tasks m1 (map (answered m g c v) (tasks m1))
  | _, _ => m
  end.

(* The step of a settled group: open a trial, choose an item, be kept,
   freeze a fact read whole, or refuse one stuck group. *)
Definition group_step (m : machine) g : option machine :=
  if negb (settled m g) then None else
  match find_group m g with
  | None => None
  | Some h => if deferring m h then None else
      let mine e := same_path (attempt_of m (fst (fst e))) g in
      let blocked := existsb (fun t => within m (group_of t) g) (tasks m) in
      let open := existsb (fun x => strictly m (gid x) g) (groups m) in
      match least_at (fun t => same_path (attempt_of m (group_of t)) g && opener t) before_opener (tasks m) with
      | Some i =>
          match nth_error (tasks m) i with
          | Some t => match prog_of t with Attempt body k => Some (attempted m i t body k Trial) | _ => None end
          | None => None
          end
      | None =>
          let or_else (a b : option machine) := match a with Some _ => a | None => b end in
          (* the last step but a refusal: nothing inside can move, and no
             choice is left *)
          let freezing :=
            if existsb mine (items m) then None else option_map (freeze m g) (to_freeze m g) in
          let refuse :=
            or_else freezing
              (match least (fun a b => earlier a b) (stuck_inside m g) with
               | Some c => Some (drop (with_said m (waited m c ++ said m)) c None)
               | None => None
               end) in
          let choose :=
            match least_at mine before_item (items m) with
            | Some j => match nth_error (items m) j with
                        | Some (_, _, t) => Some (with_items (with_tasks m (t :: tasks m)) (without j (items m)))
                        | None => None
                        end
            | None => None
            end in
          match main h, kind h with
          | Some (Refused d), _ => Some (ended m g (Some (Gave d)) (Refused d))
          | Some (Ok v), Trial => Some (keep m g v)
          | Some (Ok v), Round q key x start =>
              match join_of (declare q) x v with
              | Some y => Some (again m g q key x y start)
              | None => Some (ended m g None (Refused asks_itself))
              end
          | _, Trial => or_else choose refuse
          | _, Round _ _ _ _ => None
          (* a block's group is the frame of a block without a try: it
             chooses its items, and its question answers once none is left *)
          | None, Block _ => or_else choose refuse
          | Some (Ok v), _ =>
              or_else choose (if negb (blocked || open) then
                                match script_of m g with
                                | Refuses x w => Some (conflict m g (Clash (hole_key x) w))
                                | _ => Some (keep m g v)
                                end
                              else refuse)
          | _, _ => refuse
          end
      end
  end.

(* ------------------------------------------------------------ running *)

(* Every step enabled: each task that can step, then each group that has a
   step; or, where a write has moved a fact a group froze, only the fault. *)
(* Every frame whose script the store around refuses fails, as the step
   that made the store refuse it ends: a tell outside it, or a group kept
   into a group around it, refutes what the frame said of the holes made
   outside it (Oz fails a space so, as its parent's store grows). So does
   every round, and every group that owes, that the store around refutes
   (`owing_refuted`): the attempt around it fails. *)
(* The equation a refuted round or owing group is logged with: the first
   it answers for. *)
Definition first_owed (h : group) : nat * nat :=
  match equations (layer h) ++ flat_map owed_eqs (owes h) with
  | e :: _ => e
  | [] => (0, 0)
  end.
(* How many groups the machine holds, those set aside included: each
   failure takes one away for good, so it bounds the failures of a step. *)
Fixpoint saved_size (s : saved) : nat :=
  match s with
  | Saved _ gs _ _ xs => length gs + (fix aside_size (xs : list set_aside) : nat :=
                                        match xs with [] => 0 | Aside _ s' :: rest => S (saved_size s') + aside_size rest end) xs
  end.
Definition all_groups (m : machine) : nat := saved_size (Saved [] (groups m) [] [] (aside m)).
Fixpoint refuted (fuel : nat) (m : machine) : machine :=
  match fuel with
  | 0 => m
  | S n => match List.find (fun h => match script_of m (gid h) with Refuses _ _ => true | _ => owing_refuted m h end) (groups m) with
           | Some h => match script_of m (gid h) with
                       | Refuses x w => refuted n (conflict m (gid h) (Clash (hole_key x) w))
                       | _ => let '(x, w) := first_owed h in refuted n (conflict m (gid h) (Clash (hole_key x) w))
                       end
           | None => m
           end
  end.
Definition step_ends (m : machine) := refuted (all_groups m) m.

Definition enabled (m : machine) : list machine :=
  match moved_frozen m with Some (y, f, x) => [faulted m (FedBack f y x)] | None =>
  map step_ends (
  flat_map (fun e => match step_task m (fst e) (snd e) with Some m' => [m'] | None => [] end) (indexed (tasks m)) ++
  flat_map (fun h => if same_path (gid h) [] then [] else
                     match group_step m (gid h) with Some m' => [m'] | None => [] end) (groups m))
  end.

Definition tick (m : machine) :=
  Machine (tasks m) (groups m) (awaiting m) (items m) (aside m) (verdicts m) (said m) (S (steps m)).

(* Take the step [pick] says, of those enabled. *)
Fixpoint run (fuel : nat) (pick : nat -> nat) (m : machine) : machine :=
  match fuel with
  | 0 => m
  | S n =>
      let es := enabled m in
      match es with
      | [] => m
      | m0 :: _ => run n pick (tick (match nth_error es (pick (length es)) with Some m' => m' | None => m0 end))
      end
  end.

(* The conductor: each block's question asked once, in the order given,
   by a task in a group of the block's own, named by its place. A block
   given as having left, with its verdict in [answered], is not asked.
   Root's layer holds what is given at the start. *)
Definition conductor (blocks : list nat) (given : list (nat * nat)) (answered : list (nat * result)) : machine :=
  let asked := filter (fun b => negb (existsb (fun e => Nat.eqb (fst e) b) answered)) (nodup Nat.eq_dec blocks) in
  let bs := combine (seq 0 (length asked)) asked in
  Machine (map (fun e => Task (Ask (Ruled (snd e) []) (fun r => Ret r)) [BlockOf (snd e)] [] [] [] [fst e] [fst e] 0) bs)
          (map (fun e => Group [fst e] [] (Block (snd e)) [] [] None [] [] []) bs ++ [Group [] [] Root given [] None [] [] []])
          [] [] [] answered [] 0.

End Machine.

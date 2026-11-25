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
   - Inside a round, a read does not see what the round told of a
     block's fact until the round is kept; Design.v's round reads its own
     tells. No program of the catalogue or the search tells them apart.
   - A block given as having left is not asked.
   - A `Final` read of a fact declared read whole is answered by the
     group that freezes the fact; Design.v waits for a final answer.
   - The holes are a store of bindings, one per hole in a layer ("the
     holes", below), where Design.v fills each hole once with a value. A
     value that refers to a hole is that hole; `Final` of a hole reads
     its rigid head, and `AtLeast` of a hole whether it is the same term
     as the value. Where a tell meets a hole that holds a value already,
     the engine does not unify: a task runs the language's rule
     `equate` on the two values. A tell of a hole made outside the frame
     stands in the frame, and the frame, or the trial it was told in, is
     kept once the store around entails it.
   - A round answers for what it told of the holes made outside it, as
     an attempt does: it fails, with the attempt around it, in the step
     where the store around refutes it, and it is not cleared to run
     again before the store around entails it (`deferring`). Where the
     store around never does, the round is refused as stuck. Design.v's
     next run starts from the store before the round and forgets what the
     last run told, so it answers such a round.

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
     once. What a round told of the holes is seen by every read inside
     it, and meets the store around in the step that refutes it, which
     fails the attempt around the round ("the holes").
     What the round, or a trial in it, told of a block's fact is
     provisional, and no read sees it until the round is kept: a read
     joins only the layers told against the fact's maker.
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
   - An action is a question's code the language reads as one (`role_of`):
     a check of it posts it. Posted in a group, it is listed there and
     checked as any check is; where the group or one around it lists it
     already, the check takes no step of its own. What a kept group lists
     joins what the group around lists, and a group dropped drops its
     list. The machine posts the equation of two values that meet at a
     hole the same way ("the holes"). Every order ends alike with it: the
     run once in a group around stands for the run inside, whose view
     holds the view around (`../search/`, the programs
     `actions/posted_twice_runs_once`,
     `actions/posted_in_frame_not_again_inside`,
     `actions/posted_in_failed_attempt_posted_again`,
     `actions/frame_waits_attempt_posts_again`,
     `actions/posted_inside_and_in_frame_runs_in_both` and
     `equations/through_made_hole_in_attempt_and_frame`). Posted inside
     first, it runs in both groups, and the two runs are one: what they make is named by the action, so the hole each
     makes at one place of the run is one hole, which stands in each
     group that made it (`made_in`).
   - A code the language reads as `Makes` makes the hole its description
     names: the code and the values it is asked on, in the block of the
     task that asks it (`described`). Every maker in the block that says
     the same of a hole makes that hole, wherever and in whatever order it
     runs, as Unison names a definition by its hash and a store of terms
     keeps one node for each shape: two holes are two only where their
     makers say two things of them. A hole stands in every group that made
     it, and each decides it in its own layer, as a group decides its own
     holes: a group need not wait for the store around to entail what it
     tells of a hole it made, though a group around made it too, and what
     it told meets the group around where it is kept, as every binding
     does. So it is one whether a group around made the hole before the
     group inside or after it was kept (`makers/element_made_by_two_rules`,
     `makers/trial_makes_frame_hole`, `makers/candidate_makes_hole_again`,
     `makers/attempt_makes_hole_frame_waits`,
     `makers/two_attempts_make_hole_alike`). A
     description must say all that tells two unknowns apart: two groups
     beside each other that make one hole and tell it two values that do
     not convert are the language's fault, and which of them fails follows
     the order (`makers/two_attempts_make_hole_two_values`), as a rule
     that reads a hole as it is and tells what it read makes the ending follow it (`AsItIs`).
   - A hole whose maker decides it (`decided`, of its name, which the
     language reads off its description) is bound by its rule alone, by a
     code the language reads as `Decides`: its rule's value, a hole
     among them, which a reader of its binding reads in every order. A
     tell leads no further than it (`resolve_tell`): of two holes a tell
     meets, the other is bound to it, and a tell that would bind it tells
     it otherwise than its rule, as does a binding around of a value other
     than its own: the fault of the rules (`Twice`), as for a fact read
     whole moved after its freeze. A hole its rule binds to
     another hole is that hole, whose class the tells of that hole grow:
     its binding, not where it leads, is what its rule decided
     (`decided/bound_by_its_rule`, `decided/two_decisions_refused`,
     `decided/class_of_two_heads_refused`,
     `decided/action_decides_in_attempt_and_frame`,
     `decided/two_numbers_decided_refused`, `decided/same_decision_twice`,
     `decided/bound_to_hole_settled_at_head`,
     `decided/told_what_rule_decides`).
   - A code the language reads as `AnyFilled` is a read of whether any
     of the holes it names has a head: it goes on once one has, and says
     none; it waits on each.
   - A code the language reads as `Settled` is a read of the value a hole
     is settled at. The language's equation may take two values that are
     not one term as one, as conversion takes two terms that compute to
     one value: then the hole is bound to the first told, which follows
     the order, and the other is kept only as the equation posted. So the
     values a hole is told only grow, as a fact read whole does, and are
     read as one: at a barrier with no choice left, the group whose frame
     made the hole answers the read with the least, by the language's
     order on values (`before`, what a value holds), of the values the
     equations on its line hold equal to the one the hole leads to
     (`settled_value`). It is frozen with the facts read whole: a write
     after that moves it is the same fault of the rules
     (`moved_frozen`). Read so, a hole two orders told two values is
     read alike (`settled/at_its_head`, `settled/at_its_head_in_attempt`,
     `settled/imitation_read_through`).
   - A code the language reads as `AsItIs` is a read of a hole as it is,
     which steps at once: the value the hole leads to now, or that it is
     open. It reads an absence where no barrier is, so the read is no
     threshold, and only a rule that tells what every later filling keeps
     may make it: one that tells, from what it read, only what the
     constraint it decides entails there, so that where the hole is filled
     after, what it told meets the filling as an equation. The unifier is
     that rule (solving a pattern, taking apart two rigid heads, pruning a
     rigid argument). The search runs such a rule, which ends alike in
     every order, and one that tells what it read, which does not (the
     holes' programs R1 to R4).
   - A code the language reads as `Each` is a read of every value of a
     hole's class: the values the equations on the reader's line hold
     equal to the one the hole leads to (`class_values`), past and future,
     as LVish's handlers are run for every event at or below the state
     (Kuper et al., POPL 2014, §3.1). It is posted, as an action is
     (`Handles`), named by the read's place, and the reader goes on past
     it. As every step ends, each such read a group's view holds is taken
     up at each value of the class in that view (`taken_up`): its
     continuation, given the value, runs as a run of its own (`Took`),
     posted in the outermost group whose view holds the read and the
     value, so it runs once there and in each group inside, as an action
     does. Its refusal is a conflict. Which value joins first follows the
     order, and so would a run taken up only for the first or the latest
     (Example 5 there); one taken up for each tells, for all of them
     together, the same in every order, where what it tells for each is
     entailed by the value it is given (the holes' programs V1 to V4).
     The read steps once the class holds a value, as a final read of
     the hole waits for its head: what it takes up is its group's work,
     so the group is neither stable nor kept before then. After that it
     waits on nothing: a read made in a group kept goes with its layer to
     the group around, and a value that joins there is taken up there
     (the holes' program V5). A read that tells a hole of the class it reads a
     larger value grows the class without end in some orders, as any
     rule that tells larger values does; the bound refuses it.
   - A check is a task of its own, beside the rule that made it. A check
     of a later stage is an item, chosen later by the barrier around the
     group it was made in.
   - An attempt opens a group, named by the place its body starts at. A group
     has its own layer of the store: the join of what was told in it. A
     read joins the layers from Root in, but those a round keeps
     provisional; what is told in a group stays in it. Kept, its layer is
     joined into the group around fact by fact, by each fact's join, and
     where a join refuses the group around fails (Oz's merge); failed, it
     is dropped. So no read sees less after a step than before.
   - A tell of a block's fact is taken where the frame is the block's
     try (C1), and, for a fact read whole, in a group inside the try: it
     is joined into the teller's layer, as any tell, and reaches the try
     only as the groups between are kept; a group that fails drops it
     (`takes_tell`). A name is never told. Any other tell of the block's
     own fact inside an attempt is an ask: it steps where the fact holds the value already, fails
     where the join refuses, and is blocked otherwise. Another block's
     fact has one teller: a tell of it fails. A tell of a hole is an equation, told in the teller's group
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
   - A group is stable where no task inside it can step and nothing
     outside its frame can still wake one: every blocked task inside it
     waits on a fact made inside its frame (a block's facts are made in
     its group), on a fact of a block that has left, or on a cell no step
     can tell; a read that goes on at any one of several holes waits so
     on each of them. Else it is only suspended (Oz's stable and
     suspended). Every step but a stable group's is monotone: it reads by
     a threshold, and tells what is entailed by what it read. A stable
     group reads absence, so its steps reach one stable state in every
     order (timed concurrent constraint programming's `unless c next A`,
     Dedalus's temporal stratification, LVish's freeze after
     quiescence). A group takes a step where it is stable and no group
     inside it has one to take, so those steps are taken innermost first
     and two of them are never inside one another (`settled`). Its own
     steps read only its own work (`own_step`):
     1. it opens the trial a task of it waits to open, its own or one in
        a round of it: the trial opens where the task is, and takes what
        is there;
     2. where its body answered `Refused d`, it gives it;
     3. a trial whose body answered is kept, one that holds to the end of
        its frame only once no choice is left inside it, and a round
        whose answer moved starts again;
     4. a group whose body answered, with nothing blocked, open or left
        to choose inside it, is kept.
     The rest are a barrier's (`barrier_step`): a block's try, or its
     group where it has none, and a trial, which holds its frame's work
     under what its opener chose and decides for it until it ends. Each
     reads an absence, and a barrier takes one of them, the first that
     applies:
     1. the least choice inside it (the least stage, then the earliest
        place in the text; a choice made in an action's run stands at
        its place in the run, under the place the run is given by its
        value) runs, whatever the bodies inside it wait on:
        a choice sees what every earlier one caused, so two choices that
        each wait on the other's absence never both run;
     2. else every fact read whole and every hole's settled value a task
        inside it waits to read is frozen, all at once, and the readers
        go on (below);
     3. else the read of a hole's settled value whose hole leads to no
        value, the earliest in the text inside it, answers that the hole
        is open: "not proved" to a decider. It comes after the freeze,
        since the readers a freeze lets go on propagate, and may still
        give the hole a value; it is the same read as the freeze's, which
        answers it where the hole has one;
     4. else the stuck group earliest in the text among those inside it
        with nothing open inside (a trial counts whole), or itself where
        none is open, is refused. What that group's tasks waited on goes
        to the log.
     A block has left once its question has answered: its verdict is its
     leaving, and the verdicts only grow. Its question answers once
     nothing else of the block runs, as a rule's checks run before it
     answers in Design.v; then its group is kept into Root, so the other
     blocks read its facts from then on.
   - A fact can be declared read whole (`whole`), with the value it
     starts from: a set that many rules add to, read once it is complete.
     A `Final` read of it that waits is answered at a barrier with no
     choice left: of the groups on the reader's line inside the barrier,
     the innermost on whose line to its frame the fact is told
     (`made_here`) freezes it at what it holds, and gives the reader that
     value. What it holds is what was told of the fact, or the value it
     starts from where nothing was (`held_whole`): the join's identity, so
     that a tell of it moves nothing. Every fact and settled value the
     barrier's tasks wait to read is frozen at the one barrier, so no
     order among them shows: a reader of one that tells another is the
     fault below in every order. A reader that comes later waits for the
     next barrier, and gets the same value. Then nothing inside the
     barrier can move and no choice is left in it, and, the barrier being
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
     blocked tasks and items included. A trial its opener says holds to
     the end of its frame (`to_end`, the candidates a rule tries in order)
     is kept only once no choice is left inside it: until then its barrier
     takes the choices inside it, so a later one that finds no answer
     fails it, and its opener tries the next candidate. Failed, it is dropped and the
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
     The run of an action or an equation stands at the place the
     language gives its value (`run_at`), under the name of the group it
     is posted in, whoever posted it: it is given once, as the run
     starts, and stays (`equating`, the check of an action). Two runs of
     one value run in two groups, under two names, so every task stands
     at a place of its own.
   - A cell is named by where it was made (Design.v's `cell_name`), a
     hole a code `Makes` makes by its description (`described`), a
     group by where its body starts, and no step does arithmetic on a
     name: names are compared, never computed with. A hole `NewCell` made in the
     run of an action or an equation is named by the run, by its value,
     and its place inside it (`hole_of`), not by where the run stands:
     which poster runs an action first, and which equations a group
     holds, follow the order, so a place given to the run would name its
     holes otherwise in another order, and two equations of one group
     would name theirs alike (`equations/two_equations_through_made_holes`).
     A place keeps the
     order of the text: choices, and which group is refused first, a
     run's by the language's order of its value. The order theorems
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
  (* where the task that takes the equation [a = b] apart ends *)
  | EquateOf (a b : nat)
  (* where the read [h] of every value of a hole's class, taken up at
     value [v], ends *)
  | TookOf (h v : nat)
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
  run_of : option (nat * nat);          (* the action whose run makes its holes, and how many steps of its place are outside the run; none for a block's own work *)
}.

(* A round: a question that asks itself, [x] what it assumes of itself,
   and the task its rule starts as. *)
(* A block's group holds its work, the question [q] asked of it. *)
(* A trial holds to the end of its frame ([whole]) where its opener says
   so: it is kept only once no choice is left inside it. *)
Inductive gkind := Root | Block (q : nat) | Try (block : nat) | Frame | Trial (whole : bool) | Round (q key x : nat) (start : task).

(* What is posted in a group: an action, by the key of its question on
   its view and the answer its check requires, or the equation of two values the machine posts where they
   meet at a hole; a read of every value of hole [x]'s class, named [h],
   with the task that made it, whose continuation each value takes up;
   and that read taken up at value [v]. *)
Inductive act := Acted (key a : nat) | Equated (a b : nat) | Handles (h x : nat) (reader : task) | Took (h v : nat).
Definition act_eqb (x y : act) : bool :=
  match x, y with
  | Acted k a, Acted k' a' => Nat.eqb k k' && Nat.eqb a a'
  | Equated a b, Equated a' b' => Nat.eqb a a' && Nat.eqb b b'
  | Handles h _ _, Handles h' _ _ => Nat.eqb h h'
  | Took h v, Took h' v' => Nat.eqb h h' && Nat.eqb v v'
  | _, _ => false
  end.

(* The run of an action, which names the holes it makes: an action
   posted, by its value, or the equation of two values. *)
Definition act_run (x : act) : nat :=
  match x with
  | Acted k a => Cantor.to_nat (0, Cantor.to_nat (k, a))
  | Equated a b => Cantor.to_nat (1, Cantor.to_nat (a, b))
  | Took h v => Cantor.to_nat (2, Cantor.to_nat (h, v))
  | Handles h x _ => Cantor.to_nat (3, Cantor.to_nat (h, x))
  end.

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
  posted : list act;                    (* what was posted in it: it runs once in it and in each group inside *)
}.

(* What a block's try met, in the log. *)
Inductive met :=
  | Clash (f v : nat)                   (* a tell the join or the fact refused *)
  | Unmet (q a : nat)                   (* a check whose question answered otherwise *)
  | Gave (d : nat)                      (* the refusal its body answered *)
  | Waited (f : nat)                    (* a read of a group refused as stuck *)
  | Unequal (a b : nat)                 (* an equation whose parts the rule found apart *)
  | Cycle (x v : nat)                   (* a binding whose value reaches its own hole *)
  | Untaken (h v : nat)                 (* the read [h] taken up at value [v], refused *)
  | FedBack (f : nat) (frozen_in written_in : list nat)   (* a fact a group froze, moved by what a layer holds *)
  | Twice (x : nat) (g : list nat).   (* a hole its maker decides, told in [g] by another than its rule *)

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

(* A value, as the holes' store reads it: a reference to a hole; a rigid
   head over arguments, which no computation sees through, so that every
   value of a class that holds one has that head; or a neutral head over
   arguments, a computation stuck, which a value of another head may
   equal. An atom is a rigid head with none. *)
Inductive shape := Refers (hole : nat) | Rigid (head : nat) (args : list nat) | Neutral (head : nat) (args : list nat).

(* How the machine reads the code of a question: as a question a rule
   answers; as an action, which is posted, runs once in the group it is
   posted in and in each group inside, and keeps no answer; as the read
   whether any of the holes it names is filled, which says none of them;
   as the read of the value a hole is settled at, which the group that
   made it answers at a barrier with no choice left (`freeze`); as the
   read of a hole as it is: what it leads to now, or that it is open; as
   the read of every value of a hole's class, past and future (`Each`);
   as the making of the hole the code and the values it names describe
   (`Makes`); or as the binding a hole's maker decides of the hole to a
   value, its rule's (`Decides`). *)
Inductive role := Question | Action | AnyFilled | Settled | AsItIs | Each | Makes | Decides.

(* Whether a hole told a value of a rigid head is told that head over its
   parts first (`told_value`), and whether a class that holds such an
   imitation meets another value through it alone (`equation_posted`):
   both on in the engine; the search turns each off to compare. *)
Definition imitating (_ : unit) : bool := true.
Definition through_imitation (_ : unit) : bool := true.

Section Machine.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable whole : nat -> option nat.       (* each fact read whole, with the value it starts from *)
Variable cells_of : nat -> list nat.
(* A value as the terms give it: a hole, a rigid head over arguments, or a
   neutral one; and the value of a rigid head over arguments. That is all
   the language says of its values: the engine imitates, names the parts
   and chooses the equations it posts. *)
Variable shape_of : nat -> shape.
Variable rebuild : nat -> list nat -> nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
(* The language's rule for an equation of two values that both have a
   head: it tells the equations of their parts, and refuses where two
   heads are apart (the checker's conversion, run as a rule). *)
Variable equate : nat -> nat -> prog.
Variable role_of : nat -> role.
(* The language's order on values, by what they hold: of the values a
   hole is told that its equations accept as one, the least is the one it
   is settled at. *)
Variable before : nat -> nat -> bool.
(* The place the language gives the run of an action or an equation, by
   its value (`act_run`), in the order of its text: one for each value,
   none the start of another's. A run stands there, under the name of the
   group it is posted in, whoever posted it. *)
Variable run_at : nat -> list nat.
(* Whether a trial the rule of question [q] opens holds to the end of its
   frame: the language says so of the candidates it tries in order, where
   a later choice left with no answer tries the next. *)
Variable to_end : nat -> bool.
(* Whether its maker decides the hole of this name: its rule alone tells
   it, and no other step puts a value in its class. *)
Variable decided : nat -> bool.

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
Definition through (m : machine) g := match kind_of m g with Trial _ | Round _ _ _ _ => true | _ => false end.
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

(* The groups a tell of a block's fact in [g] is judged against: from
   [g] out to the innermost round, or to Root where there is none. A
   round meets its frame only where it is kept (Oz's merge of a space
   into its parent), so whatever its frame holds, what a round tells of
   it stays in the round until then, and a round run again leaves nothing
   in its frame. *)
Fixpoint upto_round (m : machine) (l : list (list nat)) : list (list nat) :=
  match l with
  | [] => []
  | h :: rest => match kind_of m h with Round _ _ _ _ => [h] | _ => h :: upto_round m rest end
  end.

(* A block has left once its question has answered. *)
Definition gone (m : machine) (b : nat) : bool := existsb (fun e => Nat.eqb (key_of (fst e) []) b) (verdicts m).

Definition made_of (m : machine) g := match find_group m g with Some h => made h | None => [] end.
Definition posted_of (m : machine) g := match find_group m g with Some h => posted h | None => [] end.

(* Whether [a] is posted in [g] or a group around it: then it runs no
   more in [g]. *)
Definition posted_around (m : machine) g (a : act) : bool :=
  existsb (fun h => existsb (act_eqb a) (posted_of m h)) (chain m g).
Definition ends_of (m : machine) g := match find_group m g with Some h => ends h | None => [] end.

(* Made in the frame of [g]: a cell made there or in a trial of it, or, in
   a block's try, the block's facts. *)
Definition made_here (m : machine) g (f : nat) : bool :=
  match fact_of_code f with
  | Owned b _ => match kind_of m (frame_of m g) with Try b' => Nat.eqb b b' | _ => false end
  | Made c => existsb (fun h => existsb (Nat.eqb c) (made_of m h)) (to_frame m g)
  end.

(* A tell of [f] in [g] is taken into [g]'s layer: [f] made in its frame
   or, for a block's fact read whole, the frame inside the block's try.
   Such a fact is no choice of the frame, as a hole made around is: what a
   group tells of it is what its rules found, kept with the group or
   dropped with it. Every read of it waits for the try to freeze it, and
   its join never refuses (a set that many rules add to), so the order the
   groups inside end in does not show; one that tells it after the freeze
   moves it, the fault of the rules. Any other block's fact told inside an
   attempt is asked: where a read sees it early, or its join refuses, the
   tell that one order meets in the attempt another meets in the try. *)
Definition takes_tell (m : machine) g (f : nat) : bool :=
  made_here m g f ||
  match fact_of_code f, whole f with
  | Owned b _, Some _ => existsb (fun h => match kind h with
                                          | Try b' => Nat.eqb b b' && within m (frame_of m g) (gid h)
                                          | _ => false end) (groups m)
  | _, _ => false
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

(* A block's fact as a task in [g] sees it: what the layers from Root in
   to [g] hold of it, joined, but where a round lies between a layer and
   the group that made the fact. Inside a round, what is told of a fact
   made outside it (by the round or by a trial in it) is judged against
   the round only, and stays provisional until the round is kept: no read
   sees it before. So every layer a read sees was told against the fact's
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

(* The run ends at a fault of the rules: nothing is left to step but Root
   as it stands, and the log says what was fed back. *)
Definition faulted (m : machine) (why : met) : machine :=
  Machine [] (filter (fun h => same_path (gid h) []) (groups m)) [] [] [] (verdicts m) ((0, why) :: said m) (steps m).

(* ------------------------------------------------------------ editing the machine *)

Definition set_group (m : machine) (h : group) :=
  with_groups m (map (fun x => if same_path (gid x) (gid h) then h else x) (groups m)).
(* Hole [n] made in [g]: listed there, once. A hole stands in every group
   that made it: each decides it in its own layer, and what a group kept
   decided meets the group around as every binding does. *)
Definition made_in (m : machine) g (n : nat) : machine :=
  match find_group m g with
  | Some h => if existsb (Nat.eqb n) (made h) then m
              else set_group m (Group (gid h) (up h) (kind h) (layer h) (n :: made h) (main h) (ends h) (frozen h) (posted h))
  | None => m
  end.
(* [a] posted in [g]: listed there, so it runs no more in [g] nor in a
   group inside it. *)
Definition posting (m : machine) g (a : act) : machine :=
  match find_group m g with
  | Some h => set_group m (Group (gid h) (up h) (kind h) (layer h) (made h) (main h) (ends h) (frozen h) (a :: posted h))
  | None => m
  end.
(* The hole [t] makes where it stands: in a block's own work, named by
   the block and its place there (Design.v's `cell_name`); in the run of
   an action, by the run and its place inside the run, as a hole no
   question open makes, whose place is outermost the run. An action runs
   once in a group and the groups inside it, and an equation is an
   action, so no two runs on a group's line make one name but runs of one
   value, which make one hole (`made_in`); and no name follows which
   poster ran the action first. *)
Definition hole_of (t : task) : nat :=
  match run_of t with
  | None => cell_name Hole (map fst (open_of t)) (place_of t)
  | Some (r, outside) => Cantor.to_nat (1, path_code (firstn (length (place_of t) - outside) (place_of t) ++ [r]))
  end.
(* The hole the code [q] and the values [us] describe, made by [t]:
   named by its block and that description alone, so every maker in the
   block that says the same of it makes it, wherever and whenever it
   runs. Its name is a run's hole at the start of a run no action has,
   apart from every hole `hole_of` names. *)
Definition described (t : task) (q : nat) (us : list nat) : nat :=
  Cantor.to_nat (1, path_code [Cantor.to_nat (4, Cantor.to_nat (block_of t, Cantor.to_nat (q, path_code us)))]).
(* The part at [i] of the imitation of the hole [x] at the head [h]: a hole
   the engine names by those three alone, apart from every hole a maker
   names, so every tell that imitates [x] at [h] makes the one part. *)
Definition part_name (x h i : nat) : nat :=
  Cantor.to_nat (1, path_code [Cantor.to_nat (5, Cantor.to_nat (x, Cantor.to_nat (h, i)))]).
(* The hole a part was named for, where [p] names a part. *)
Definition part_hole_of (p : nat) : option nat :=
  match Cantor.of_nat p with
  | (1, S code) => match Cantor.of_nat code with
                   | (q, 0) => match Cantor.of_nat q with
                               | (5, named) => Some (fst (Cantor.of_nat named))
                               | _ => None
                               end
                   | _ => None
                   end
  | _ => None
  end.
Definition goes_on (t : task) (p : prog) :=
  Task p (stack t) (scope_of t) (forces_of t) (open_of t) (group_of t) (advance (place_of t)) (stage_of t) (run_of t).
(* A tell or a read makes no name, and takes no place of its own. *)
Definition stays (t : task) (p : prog) :=
  Task p (stack t) (scope_of t) (forces_of t) (open_of t) (group_of t) (place_of t) (stage_of t) (run_of t).
Definition moved (t : task) g :=
  Task (prog_of t) (stack t) (scope_of t) (forces_of t) (open_of t) g (place_of t) (stage_of t) (run_of t).
(* A task is known by its position in the list of tasks; [i]'s replaced
   by [ts]. *)
Definition without {A} (i : nat) (l : list A) := firstn i l ++ skipn (S i) l.
Definition replace (m : machine) (i : nat) (ts : list task) := with_tasks m (ts ++ without i (tasks m)).
Definition indexed {A} (l : list A) := combine (seq 0 (length l)) l.

Definition tell_in (m : machine) g (f v : nat) :=
  match find_group m g with
  | Some h => set_group m (Group (gid h) (up h) (kind h) ((f, v) :: layer h) (made h) (main h) (ends h) (frozen h) (posted h))
  | None => m
  end.

(* What a layer holds: each fact's latest value, the latest first. *)
Definition view_layer (l : list (nat * nat)) : list (nat * nat) :=
  fold_left (fun acc e => if existsb (fun x => Nat.eqb (fst x) (fst e)) acc then acc else acc ++ [e]) l [].

(* ------------------------------------------------------------ the holes *)

(* Each layer binds a hole at most once: to a value, as first told in the
   view of the group that told it, or to another hole. A value that
   refers to a hole is that hole. Of two holes, the one made deeper is
   bound to the other, as Oz binds the variable of the more local space,
   and of two made in one group the later name to the earlier: a chain of
   bindings leads to a hole made outermost of those it passes. A read that
   waits waits on that hole, so whether it waits on a hole made inside a
   group does not follow the order the equations were told in.

   What a group sees of the holes is its view: the bindings of the layers
   of its chain, its own first (Oz's space reads its local binding of a
   global variable). The engine never unifies: in a tell it sees a value
   through its head and the holes it names, and tells two values equal
   only where they are the same value. So a tell `x = v` in [g]:
   - binds the hole it leads to, where one side leads to a hole unbound
     in [g]'s view;
   - where both lead to values, and they are not the same one, makes a
     task in [g] that runs the language's rule [equate] on the two
     (`equating`). The rule takes them apart as the language's
     conversion does: it tells the equations of their parts, and refuses
     where two heads are apart, which fails the attempt the task is in
     as a check's refusal does.
   A tell that names a hole made nowhere around the teller waits until
   it is, so a layer's bindings name only holes made around it.

   What a group binds of the holes made outside it is its script. Where a
   layer around it comes to bind a hole the group binds too, the engine
   makes a task in the group that runs [equate] on the two values
   (`bound_in`): the group's view keeps its own binding, and the task
   tells what the binding around adds to it. So the script is answered
   for by the same rule, in the group's own view, as every other
   equation is. The script waits on each hole it binds that the store
   around leaves unbound; once none is left and no task of the group
   runs, the store around entails it. Until then the group is not
   stable, so a trial is kept into its frame, and a round cleared to run
   again, only once the store around entails what it said of the holes
   made outside it, or what it waits on is made inside its frame.

   The occurs check is the engine's: through the bindings and the holes a
   value names, a hole that reaches itself through a value with a head
   is a cycle no term satisfies. As a step ends, every group whose view
   holds a cycle that its group around does not fails, the earliest in
   the text first (`refuted`). A clash is met by the task that takes the
   equation apart, in the group whose binding met it, so the innermost
   group whose equations the store refutes is the one that fails,
   whichever tell came first. This is how Oz decides a space (Schulte,
   "Programming Constraint Services", 2002), with the parent's
   constraints told again into the space where they meet its own.

   So a round reads what it told of the holes made outside it, as
   Design.v's round reads its own tells, and nothing it read is lost when
   it runs again: what it told of them the store around entails by then,
   and the next run reads it there. What a run told of the holes it made
   goes with it, as in Design.v. A round kept as it answers joins its
   layer into its frame, whose script then holds what the round's held.

   A hole is read by what no raise changes: its rigid head (`Final`),
   once it has one, and whether its value and another are the same term
   once every hole in them is followed (`AtLeast`). That read is the one
   place the engine walks a value's arguments; where a language's
   equality is more than the same term, the reader's rule asks it
   through `Final`. Its parts are read through holes of the reader's own:
   a tell of the head over fresh holes binds them to the arguments,
   through [equate].

   The model's fuel only refuses: a walk it cuts short answers nothing,
   so a read that reads it has no step and waits on nothing a group can
   be stable on. The failures at the end of a step are bounded by the
   groups the machine holds, those set aside included (`all_groups`). *)
Definition hole_key (x : nat) : nat := fact_code (Made x).

(* Where a hole or a value leads: an unbound hole, or a value with a
   rigid head. *)
Inductive lead := At_hole (c : nat) | At_term (v head : nat) (args : list nat).
(* One side of an equation: a hole, or a value. *)
Inductive side := Of_hole (c : nat) | Of_value (v : nat).

(* What a layer holds of the facts a block owns. *)
Definition owned_part (l : list (nat * nat)) : list (nat * nat) :=
  filter (fun e => match fact_of_code (fst e) with Made _ => false | Owned _ _ => true end) l.
(* The bindings a layer holds: each hole, with its value. *)
Definition bindings (l : list (nat * nat)) : list (nat * nat) :=
  flat_map (fun e => match fact_of_code (fst e) with Made x => [(x, snd e)] | Owned _ _ => [] end) l.

Fixpoint walk (fuel : nat) (s : list (nat * nat)) (c : nat) : lead :=
  match fuel with
  | 0 => At_hole c
  | S n => match find s c with
           | None => At_hole c
           | Some w => match shape_of w with
                       | Refers c' => walk n s c'
                       | Rigid h a | Neutral h a => At_term w h a
                       end
           end
  end.
(* The fuel the machine walks with: no chain of bindings is longer than
   the store, the occurs check keeping it free of cycles. A run evaluated
   in full (the catalogue, the search) puts a constant in its place. *)
Definition walk_fuel (s : list (nat * nat)) : nat := S (length s).
Definition resolve (s : list (nat * nat)) (x : side) : lead :=
  match x with
  | Of_hole c => walk (walk_fuel s) s c
  | Of_value v => match shape_of v with
                  | Refers c => walk (walk_fuel s) s c
                  | Rigid h a | Neutral h a => At_term v h a
                  end
  end.

(* Each of [l], or None where one is. *)
Fixpoint all_of {A} (l : list (option (list A))) : option (list A) :=
  match l with
  | [] => Some []
  | None :: _ => None
  | Some a :: rest => match all_of rest with Some b => Some (a ++ b) | None => None end
  end.
(* The holes, unbound under [s], that a side names; None where the fuel
   ran out before every one was reached. *)
Fixpoint free_holes (fuel : nat) (s : list (nat * nat)) (x : side) : option (list nat) :=
  match fuel with
  | 0 => None
  | S n => match resolve s x with
           | At_hole c => Some [c]
           | At_term _ _ args => all_of (map (fun a => free_holes n s (Of_value a)) args)
           end
  end.
(* A value's size as a tree, where its parts were made before it and so
   have smaller codes. *)
Fixpoint tree_size (fuel v : nat) : nat :=
  match fuel with
  | 0 => 1
  | S n => match shape_of v with Refers _ => 1 | Rigid _ a | Neutral _ a => S (list_sum (map (tree_size n) a)) end
  end.
Definition value_size (v : nat) : nat := tree_size (S v) v.
(* Enough for a walk of [v] resolved under [s]: a store free of cycles
   nests no deeper than one of its values in each of its bindings. *)
Definition enough_for (s : list (nat * nat)) (v : nat) : nat :=
  S (length s) * S (list_max (map value_size (v :: map snd s))).
(* The holes a value names, read as it was told; None where cut short. *)
Definition holes_of (v : nat) : option (list nat) := free_holes (enough_for [] v) [] (Of_value v).

(* Whether [x] is reached from [v] through the bindings of [s], [x]'s own
   left out; None where the fuel ran out. *)
Fixpoint occurs (fuel : nat) (s : list (nat * nat)) (x : nat) (v : side) : option bool :=
  match fuel with
  | 0 => None
  | S n =>
      match resolve s v with
      | At_hole c => Some (Nat.eqb c x)
      | At_term _ _ args =>
          fold_right (fun a acc => match acc with
                                   | Some true => Some true
                                   | Some false => occurs n s x (Of_value a)
                                   | None => match occurs n s x (Of_value a) with Some true => Some true | _ => None end
                                   end) (Some false) args
      end
  end.
(* The bindings of [s] a walk reads: of each hole, its first, none of
   [seen]. *)
Fixpoint seen_bindings (seen : list nat) (s : list (nat * nat)) : list (nat * nat) :=
  match s with
  | [] => []
  | (x, v) :: rest => if existsb (Nat.eqb x) seen then seen_bindings seen rest
                      else (x, v) :: seen_bindings (x :: seen) rest
  end.
(* A binding [s] sees, to a value with a head that reaches its own hole
   through the bindings [s] sees: a cycle. A walk cut short counts as one,
   so that a limit refuses. *)
Definition cycle_in (s : list (nat * nat)) : option (nat * nat) :=
  List.find (fun e => let '(x, v) := e in
                      match shape_of v with
                      | Rigid _ _ | Neutral _ _ => match occurs (enough_for s v) (filter (fun b => negb (Nat.eqb (fst b) x)) s) x (Of_value v) with
                                     | Some false => false
                                     | _ => true
                                     end
                      | Refers _ => false
                      end) (seen_bindings [] s).

(* How deep the group on [g]'s line that made hole [y] is: the length of
   its chain. *)
Definition depth_of (m : machine) g (y : nat) : nat :=
  match List.find (fun h => existsb (Nat.eqb y) (made_of m h)) (chain m g) with Some h => length (chain m h) | None => 0 end.

(* What [g] sees of the holes: the bindings of the layers of its chain,
   its own first, rounds and trials as every other group. *)
Definition store_at (m : machine) g : list (nat * nat) := flat_map (fun h => bindings (layer_of m h)) (chain m g).

(* The rigid head of hole [x], once it has one. *)
Definition hole_head (m : machine) g (x : nat) : option nat :=
  if negb (is_hole x) then None else
  match resolve (store_at m g) (Of_hole x) with At_term _ h _ => Some h | At_hole _ => None end.

(* Two sides compared under a store: the same term once every hole is
   followed; not yet, with the unbound holes where they differ; apart,
   with two heads that differ; or cut short. *)
Inductive compared := Same | Unsettled (hs : list nat) | Apart | Short.
Fixpoint compare_sides (fuel : nat) (s : list (nat * nat)) (a b : side) : compared :=
  match fuel with
  | 0 => Short
  | S n =>
      match resolve s a, resolve s b with
      | At_hole x, At_hole y => if Nat.eqb x y then Same else Unsettled [x; y]
      | At_hole x, At_term _ _ _ | At_term _ _ _, At_hole x => Unsettled [x]
      | At_term v h xs, At_term w k ys =>
          if Nat.eqb v w then Same
          else if negb (Nat.eqb h k && Nat.eqb (length xs) (length ys)) then Apart
          else fold_right (fun e acc => match compare_sides n s (Of_value (fst e)) (Of_value (snd e)), acc with
                                        | Apart, _ | _, Apart => Apart
                                        | Short, _ | _, Short => Short
                                        | Same, c => c
                                        | Unsettled l, Same => Unsettled l
                                        | Unsettled l, Unsettled l' => Unsettled (l ++ l')
                                        end) Same (combine xs ys)
      end
  end.
Definition hole_compared (m : machine) g (x v : nat) : compared :=
  let s := store_at m g in compare_sides (enough_for s v) s (Of_hole x) (Of_value v).
(* Whether [g]'s view makes [x] the same term as [v]. *)
Definition hole_entails (m : machine) g (x v : nat) : bool :=
  is_hole x && match hole_compared m g x v with Same => true | _ => false end.
(* What a read of [x] at least [v] waits on: the unbound holes where the
   two differ; or [x], where they are apart, which no binding mends. A
   read cut short waits on nothing a group can be stable on. *)
Definition hole_waits (m : machine) g (x v : nat) : list nat :=
  match hole_compared m g x v with
  | Same | Apart => [hole_key x]
  | Unsettled hs => map hole_key hs
  | Short => []
  end.

(* The values the equations of [g]'s view hold equal to [v]: [v], and
   each value reached from it through an equation posted on [g]'s line,
   which the language's rule accepted as one where it ran. *)
Fixpoint equal_through (fuel : nat) (eqs : list (nat * nat)) (seen : list nat) : list nat :=
  match fuel with
  | 0 => seen
  | S n =>
      let next := flat_map (fun e => let '(a, b) := e in
                                     if existsb (Nat.eqb a) seen && negb (existsb (Nat.eqb b) seen) then [b]
                                     else if existsb (Nat.eqb b) seen && negb (existsb (Nat.eqb a) seen) then [a]
                                     else []) eqs in
      match next with [] => seen | _ => equal_through n eqs (nodup Nat.eq_dec (next ++ seen)) end
  end.
Definition equations_of (m : machine) g : list (nat * nat) :=
  flat_map (fun h => flat_map (fun a => match a with Equated x y => [(x, y)] | _ => [] end) (posted_of m h)) (chain m g).
(* The value [g] settles hole [x] at: of the values its view holds equal
   to the value [x] leads to, each read where it leads, the least by the
   language's order; none where [x] leads to no value. A value that
   refers to a hole is read as that hole is: the value it leads to, or
   none where it leads to no value. *)
Definition class_led (m : machine) g (x : side) : option (nat * list nat) :=
  let s := store_at m g in
  match resolve s x with
  | At_hole _ => None
  | At_term w _ _ =>
      let eqs := equations_of m g in
      Some (w, flat_map (fun v => match resolve s (Of_value v) with At_term u _ _ => [u] | At_hole _ => [] end)
                        (equal_through (S (length eqs)) eqs [w]))
  end.
(* The class of [x] in [g]'s view: the values its view holds equal to the
   value [x] leads to, each read where it leads; none where [x] leads to
   no value. *)
Definition class_values (m : machine) g (x : nat) : list nat :=
  match class_led m g (if is_hole x then Of_hole x else Of_value x) with Some (_, led) => led | None => [] end.

(* The questions open around a task of [g] that works for no question:
   the question of the block whose work [g] is, assuming nothing; none
   outside every block. A block's fact is seen by its own block
   ([seen]), so a task of [g] reads [g]'s block's facts as every task in
   [g] does. *)
Definition block_open (m : machine) g : list (nat * option nat) :=
  match List.find (fun h => match kind_of m h with Try _ | Block _ => true | _ => false end) (chain m g) with
  | Some h => match kind_of m h with Try b => [(b, None)] | Block q => [(key_of q [], None)] | _ => [] end
  | None => []
  end.

(* The task that takes the equation [a = b] apart, in [g]: it runs the
   language's rule on the two values, in either order the same task, as
   a run of its own. It stands at the place its value is given, under
   [g]'s name, whichever tell made it; its run starts one step below. It
   works for the block of [g]. *)
Definition equating (m : machine) g (a b : nat) : task :=
  let '(lo, hi) := if Nat.leb a b then (a, b) else (b, a) in
  let r := act_run (Equated lo hi) in
  let at_ := run_at r ++ g in
  Task (equate lo hi) [EquateOf lo hi] [] [] (block_open m g) g (0 :: at_) 0 (Some (r, length at_)).

(* Whether [v] is an imitation: a rigid head over the parts the engine
   names for one hole at that head, in order. *)
Fixpoint same_numbers (a b : list nat) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => Nat.eqb x y && same_numbers a' b'
  | _, _ => false
  end.
Definition imitation_of (v : nat) : bool :=
  match shape_of v with
  | Rigid h (p :: ps) =>
      match part_hole_of p with
      | Some x => same_numbers (p :: ps) (map (part_name x h) (seq 0 (S (length ps))))
      | None => false
      end
  | _ => false
  end.
(* Where a tell of [x] leads: as `resolve`, but a hole its maker decides
   is where it ends, bound or not, since what it is bound to is its
   rule's, which no tell moves. *)
Fixpoint walk_tell (fuel : nat) (s : list (nat * nat)) (c : nat) : lead :=
  match fuel with
  | 0 => At_hole c
  | S n => if decided c then At_hole c else
           match find s c with
           | None => At_hole c
           | Some w => match shape_of w with
                       | Refers c' => walk_tell n s c'
                       | Rigid h a | Neutral h a => At_term w h a
                       end
           end
  end.
Definition resolve_tell (s : list (nat * nat)) (x : side) : lead :=
  match x with
  | Of_hole c => walk_tell (walk_fuel s) s c
  | Of_value v => match shape_of v with
                  | Refers c => walk_tell (walk_fuel s) s c
                  | Rigid h a | Neutral h a => At_term v h a
                  end
  end.

(* The value [g] settles hole [x] at. A class that holds an imitation
   settles at it, each part read through to the value its own class
   settles at, and a part that leads to no value stays itself: so a
   class with a rigid head settles at one value in every order, whichever
   of its values was told first. Any other class settles at the least of
   its values by the language's order. None where [x] leads to no value.
   The depth is bounded by the store's bindings, as a walk is. *)
Fixpoint settled_fuel (fuel : nat) (m : machine) g (x : side) : option nat :=
  match class_led m g x with
  | None => None
  | Some (w, led) =>
      match List.find imitation_of led, fuel with
      | Some i, S n =>
          match shape_of i with
          | Rigid h ps => Some (rebuild h (map (fun p => match settled_fuel n m g (Of_hole p) with Some u => u | None => p end) ps))
          | _ => Some i
          end
      | Some i, 0 => Some i
      | None, _ => Some (fold_left (fun least u => if before u least then u else least) led w)
      end
  end.
Definition settled_value (m : machine) g (x : nat) : option nat :=
  settled_fuel (walk_fuel (store_at m g)) m g (Of_hole x).

(* How many calls deep a tell goes within one step. Where it stops, what
   it reached goes to the language's equation as a task, which tells the
   same: the bound changes how many steps a tell takes, never what it
   tells. *)
Definition tell_fuel : nat := 256.

(* Whether the engine takes [a = b] apart itself: two values of one rigid
   head over as many arguments, which are one exactly where their parts
   are one. Any other pair is the language's to judge: two heads apart, a
   neutral value, or an atom. *)
Definition taken_apart (a b : nat) : option (list (nat * nat)) :=
  match shape_of a, shape_of b with
  | Rigid h xs, Rigid k ys =>
      if Nat.eqb h k && Nat.eqb (length xs) (length ys) then
        match xs with [] => None | _ => Some (combine xs ys) end
      else None
  | _, _ => None
  end.

(* The language's equation of [a] and [b] posted in [g], as an action is:
   a task takes it apart, where it is posted neither in [g] nor in a
   group around. *)
Definition equation_task (m : machine) g (a b : nat) : machine :=
  let '(lo, hi) := if Nat.leb a b then (a, b) else (b, a) in
  if Nat.eqb lo hi || posted_around m g (Equated lo hi) then m
  else let m1 := posting m g (Equated lo hi) in with_tasks m1 (equating m1 g lo hi :: tasks m1).
Definition side_value (x : side) : nat := match x with Of_hole c => c | Of_value v => v end.

(* The tell, in one step. [equated] tells [a = b] in [g]: the hole one
   side leads to is bound to what the other leads to, of two holes the
   other where one is a hole its maker decides, else the one made deeper;
   a hole told a value of a rigid head is bound to its imitation first
   (`told_value`); where both sides lead to values, the two classes meet
   (`equation_posted`). A side leads no further than a hole its maker
   decides (`resolve_tell`): a tell that would bind it, to a value or to
   another such hole, tells it otherwise than its rule, which alone binds
   it (`Decides`): the fault of the rules (`Twice`).

   [equation_one] meets two values. Where they have one rigid head, the
   engine takes them apart itself, in the same step: it records the
   equation, so the class holds both, and tells each pair of parts. Only
   a pair it cannot take apart is the language's (`equation_task`).

   [equation_posted] meets two classes: where one holds an imitation,
   every value of the other meets it alone, the imitation named by its
   content, the same in every order. A class with none meets the other
   pair by pair, so a value told a hole meets every value of the hole's
   class, not the first told alone (`settled/part_of_pairs`).

   [bound_in] binds [x] to [v] in [g]'s layer. Each group inside [g] but
   those [skip] says that binds [x] too meets the two values: what [g]
   binds now stands around its own binding.

   [told_value] tells [x], which no rule decides, [w]: where [w] has a
   rigid head over parts, [x] is bound to that head over parts of its
   own, named by [x], the head and the place, and [w] meets that
   imitation, which takes it apart into the parts. So a class with a
   rigid head leads to its imitation in every order, and a read of where
   it leads reads holes for its parts, never a value told first (C.13).
   Where [w] reaches [x], [x] is bound to [w] as it is, a cycle the step
   ends on (`refuted`): imitated, each part would be told a value that
   reaches it again, with no end. *)
Fixpoint equated_f (n : nat) (m : machine) g (a b : side) {struct n} : machine :=
  match n with
  | 0 => equation_task m g (side_value a) (side_value b)
  | S n' =>
      let s := store_at m g in
      match resolve_tell s a, resolve_tell s b with
      | At_hole x, At_hole y =>
          if Nat.eqb x y then m
          else if decided x && decided y then faulted m (Twice x g)
          else if decided x then bound_in_f n' m g y x (fun _ => false)
          else if decided y then bound_in_f n' m g x y (fun _ => false)
          else if Nat.ltb (depth_of m g x) (depth_of m g y) || (Nat.eqb (depth_of m g x) (depth_of m g y) && Nat.ltb x y)
               then bound_in_f n' m g y x (fun _ => false) else bound_in_f n' m g x y (fun _ => false)
      | At_hole x, At_term w _ _ | At_term w _ _, At_hole x =>
          if decided x then faulted m (Twice x g) else told_value_f n' m g x w
      | At_term v _ _, At_term w _ _ => if Nat.eqb v w then m else equation_posted_f n' m g v w
      end
  end
with equation_one_f (n : nat) (m : machine) g (a b : nat) {struct n} : machine :=
  match n with
  | 0 => equation_task m g a b
  | S n' =>
      let '(lo, hi) := if Nat.leb a b then (a, b) else (b, a) in
      if Nat.eqb lo hi || posted_around m g (Equated lo hi) then m
      else match taken_apart lo hi with
           | Some pairs => fold_left (fun m' e => equated_f n' m' g (Of_value (fst e)) (Of_value (snd e))) pairs
                                     (posting m g (Equated lo hi))
           | None => equation_task m g lo hi
           end
  end
with equation_posted_f (n : nat) (m : machine) g (a b : nat) {struct n} : machine :=
  match n with
  | 0 => equation_task m g a b
  | S n' =>
      let eqs := equations_of m g in
      let class v := equal_through (S (length eqs)) eqs [v] in
      let imitation v := if through_imitation tt then List.find imitation_of (class v) else None in
      match imitation a, imitation b with
      | Some i, _ => fold_left (fun m' b' => equation_one_f n' m' g i b') (class b) m
      | None, Some j => fold_left (fun m' a' => equation_one_f n' m' g j a') (class a) m
      | None, None =>
          fold_left (fun m' a' => fold_left (fun m'' b' => equation_one_f n' m'' g a' b') (class b) m') (class a) m
      end
  end
with bound_in_f (n : nat) (m : machine) g (x v : nat) (skip : list nat -> bool) {struct n} : machine :=
  match n with
  | 0 => equation_task m g x v
  | S n' =>
      let m1 := tell_in m g (hole_key x) v in
      fold_left (fun m' h => if strictly m1 (gid h) g && negb (skip (gid h)) then
                               match find (bindings (layer h)) x with
                               | Some w => if decided x && negb (Nat.eqb w v) then faulted m' (Twice x (gid h))
                                           else equation_posted_f n' m' (gid h) w v
                               | None => m' end
                             else m') (groups m1) m1
  end
with told_value_f (n : nat) (m : machine) g (x w : nat) {struct n} : machine :=
  match n with
  | 0 => equation_task m g x w
  | S n' =>
      let s := store_at m g in
      match shape_of w with
      | Rigid h ((_ :: _) as a) =>
          if imitating tt && match occurs (enough_for s w) s x (Of_value w) with Some false => true | _ => false end then
            let parts := map (part_name x h) (seq 0 (length a)) in
            let m1 := fold_left (fun m' p => made_in m' g p) parts m in
            let imitation := rebuild h parts in
            equation_one_f n' (bound_in_f n' m1 g x imitation (fun _ => false)) g imitation w
          else bound_in_f n' m g x w (fun _ => false)
      | _ => bound_in_f n' m g x w (fun _ => false)
      end
  end.
Definition equated m g a b := equated_f tell_fuel m g a b.
Definition bound_in m g x v skip := bound_in_f tell_fuel m g x v skip.

(* The hole [x], which its maker decides, bound to [v] by its rule: where
   [g]'s view binds it already to another value, the fault of the rules. *)
Definition decides (m : machine) g (x v : nat) : machine :=
  match find (store_at m g) x with
  | Some w => if Nat.eqb w v then m else faulted m (Twice x g)
  | None => bound_in m g x v (fun _ => false)
  end.

(* The script of a group, against the store around it: entailed, or
   waiting on the holes made outside it that it binds and the store
   around leaves unbound. What it binds of a hole the store around binds
   too, a task of the group equates. It is what its own layer holds;
   what a group inside it told is that group's script until the group is
   kept into it. *)
Inductive script := Entailed | Pending (fs : list nat).
Definition script_of (m : machine) g : script :=
  match kind_of m g with
  | Root => Entailed
  | _ =>
      let around := store_at m (up_of m g) in
      match filter (fun x => negb (made_inside m g (hole_key x)) && match find around x with Some _ => false | None => true end)
                   (map fst (bindings (layer_of m g))) with
      | [] => Entailed
      | xs => Pending (map hole_key xs)
      end
  end.
(* The holes a group waits on before it can be stable: those its script
   names. It is stable against a group only where every one is made
   inside that group, since the store around refutes it by binding any
   (`stable_in`). *)
Definition script_waits (m : machine) (h : group) : option (list nat) :=
  match script_of m (gid h) with Pending fs => Some fs | Entailed => None end.

(* [v] told of a block's fact [f] in [g]: refused where it conflicts with
   what the groups it is judged against hold of [f]; else [g]'s layer
   holds the join of what was told in it, so a layer is the same whatever
   order its tells and the groups around came in. *)
Definition told_in (m : machine) g (f v : nat) : option machine :=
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
  end.

(* Every group, task, waiter, item and trial set aside under [g] renamed
   from [g] to [n]: what was inside [g] is then inside [n]. *)
Definition rehomed (m : machine) (g n : list nat) : machine :=
  let into x := if same_path x g then n else x in
  Machine (map (fun t => moved t (into (group_of t))) (tasks m))
          (map (fun h => Group (gid h) (into (up h)) (kind h) (layer h) (made h) (main h) (ends h) (frozen h) (posted h)) (groups m))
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
      with_awaiting (with_tasks m (Task (k r) (stack t) (scope_of t) (forces_of t) (open_of t) (group_of t) p (stage_of t) (run_of t)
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

(* [g]'s layer joined into [u]: a block's facts fact by fact, or the fact
   and value whose join refuses; then each hole [g] binds that [u]'s view
   leaves unbound. A hole [u]'s view binds already, [g] has equated with
   it by then, as it binds no other way: the binding around it came
   after, and made the task that equated the two in [g]. *)
Definition join_into (m : machine) u g : machine + (nat * nat) :=
  let l := layer_of m g in
  match fold_right (fun e acc =>
                      match acc with
                      | inr x => inr x
                      | inl m' => let '(f, v) := e in match told_in m' u f v with Some m'' => inl m'' | None => inr (f, v) end
                      end) (inl m) (rev (view_layer (owned_part l))) with
  | inr x => inr x
  | inl m1 => inl (fold_left (fun m' e => let '(x, v) := e in
                                         match find (store_at m' u) x with
                                         | Some _ => m'
                                         | None => bound_in m' u x v (fun h => within m' h g)
                                         end) (bindings l) m1)
  end.

(* A group kept: its layer is joined into the group around, its cells and
   what is still inside it go there, and a trial's frame forgets what was
   set aside. Where a join refuses, the group around fails. *)
Definition keep (m : machine) g (v : nat) :=
  let u := up_of m g in
  match join_into m u g with
  | inr (f, w) =>
      conflict m u (Clash f w)
  | inl m1 =>
      let m2 := match find_group m1 u with
                | Some h => set_group m1 (Group (gid h) (up h) (kind h) (layer h) (made h) (main h) (ends h) (frozen h)
                                                (filter (fun a => negb (existsb (act_eqb a) (posted h))) (posted_of m g) ++ posted h))
                | None => m1 end in
      let m2 := fold_left (fun m' n => made_in m' u n) (made_of m g) m2 in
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
                                (stage (declare q)) (run_of t)]
          | Some x =>
              let start := Task (rule q) [MainOf at_] v (forces_of t) ((key, Some x) :: open_of t) at_ at_ (stage (declare q)) (run_of t) in
              let m1 := replace m i [] in
              Machine (start :: tasks m1) (Group at_ (group_of t) (Round q key x start) [] [] None [] [] [] :: groups m1)
                      ((at_, fun r => Ret r, Task (Ret (Ok 0)) (back :: stack t) (scope_of t) (forces_of t) (open_of t)
                                                  (group_of t) (place_of t) (stage_of t) (run_of t)) :: awaiting m1)
                      (items m1) (aside m1) (verdicts m1) (said m1) (steps m1)
          end
      end
  end.

(* A round whose answer moved what it assumes, to [y]: it is cleared, and
   the next round starts at the same place from [y]. What it told of the
   holes made outside it, the store around entails already (`deferring`),
   so the next run reads it there. *)
Definition again (m : machine) g (q key x y : nat) (start : task) :=
  let begun := Task (prog_of start) (stack start) (scope_of start) (forces_of start) ((key, Some y) :: tl (open_of start))
                    g (place_of start) (stage_of start) (run_of start) in
  let m1 := cleared m g in
  Machine (begun :: tasks m1) (Group g (up_of m g) (Round q key y begun) [] [] None [] [] [] :: groups m1) (awaiting m1) (items m1)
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
      | Some q => replace m i [Task (k (passed q r)) rest sc fo op (group_of t) (advance pl) st (run_of t)]
      | None => replace m i [Task (k r) rest sc fo op (group_of t) (place_of t) st (run_of t)]
      end
  | MainOf g :: _ =>
      match find_group m g with
      | Some h =>
          let h' := Group (gid h) (up h) (kind h) (layer h) (made h) (Some r) (place_of t) (frozen h) (posted h) in
          let m1 := set_group (replace m i []) h' in
          (* a round whose answer moves nothing is kept as it answers *)
          match r with
          | Ok v => if round_kept h' then keep m1 g v else m1
          | Refused _ => m1
          end
      | None => replace m i []
      end
  | CheckOf q a :: _ => if agrees declare q a r then replace m i [] else conflict m (group_of t) (Unmet q a)
  | EquateOf a b :: _ => match r with Ok _ => replace m i [] | Refused _ => conflict m (group_of t) (Unequal a b) end
  | TookOf h v :: _ => match r with Ok _ => replace m i [] | Refused _ => conflict m (group_of t) (Untaken h v) end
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
            | Trial _ =>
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
  let at_ := match kd with Trial _ => 0 :: n | _ => n end in
  Machine (Task body [MainOf n] (scope_of t) (forces_of t) (open_of t) n at_ (stage_of t) (run_of t) :: tasks m2)
          (Group n g kd [] [] None [] [] [] :: groups m2)
          ((n, k, Task (prog_of t) (stack t) (scope_of t) (forces_of t) (open_of t) g (advance n) (stage_of t) (run_of t)) :: awaiting m2)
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
      match role_of q with
      | AnyFilled =>
          (* the read goes on once any hole it names has a head, and says
             none *)
          if existsb (fun x => is_hole x && match hole_head m g x with Some _ => true | None => false end) us
          then Some (replace m i [stays t (k (Ok 0))]) else None
      (* the read of a settled value is answered at a barrier (`freeze`) *)
      | Settled => None
      (* a hole as it is: the value it leads to now, or, open, a refusal;
         a value that is no hole is itself *)
      | AsItIs =>
          match us with
          | [x] => if is_hole x
                   then match resolve (store_at m g) (Of_hole x) with
                        | At_term v _ _ => Some (replace m i [stays t (k (Ok v))])
                        | At_hole _ => Some (replace m i [stays t (k (Refused 0))])
                        end
                   else Some (replace m i [stays t (k (Ok x))])
          | _ => None
          end
      (* a read of every value of a hole's class, once the class holds
         one, as a final read of the hole waits for its head: posted, as
         an action is, where it is not posted in [g] or around; the
         reader goes on past it, and its continuation is taken up at each
         value (`taken_up`) *)
      | Each =>
          match us with
          | [x] => match class_values m g x with
                   | [] => None
                   | _ => let a := Handles (hole_of t) x t in
                          let m1 := if posted_around m g a then m else posting m g a in
                          Some (replace m1 i [goes_on t (k (Refused 0))])
                   end
          | _ => None
          end
      (* the hole its description names, which [g] makes, whoever else
         made it *)
      | Makes =>
          let n := described t q us in
          Some (replace (made_in m g n) i [goes_on t (k (Ok n))])
      (* the rule of a hole its maker decides binds it to its value, and
         of any other hole tells it; a hole not made around waits, as a
         tell does *)
      | Decides =>
          match us with
          | [x; v] => if is_hole x && made_around m g (hole_key x)
                      then let m1 := replace m i [stays t (k (Ok 0))] in
                           Some (if decided x then decides m1 g x v else equated m1 g (Of_hole x) (Of_value v))
                      else None
          | _ => None
          end
      | _ =>
          (* a question of a later stage is not asked, but by its own check *)
          let checking := match stack t with CheckOf q' _ :: _ => Nat.eqb q q' | _ => false end in
          Some (if Nat.ltb 0 (stage (declare q)) && negb checking then replace m i [goes_on t (k (Refused not_yet))]
                else enter_rule m i t q us k)
      end
  | Ask (NewCell kd) k =>
      (* a hole a run of the same value made in a group on [g]'s line is
         that hole, which [g] makes too *)
      let n := match kd with Hole => hole_of t | Name => cell_name Name (map fst (open_of t)) (place_of t) end in
      let m1 := match kd with Hole => made_in m g n | Name => m end in
      Some (replace m1 i [goes_on t (k (Ok n))])
  | Ask q k => Some (replace m i [stays t (k (reading t q))])
  | Tell (Made x) v k =>
      (* an equation, told in the teller's group; a name is never told,
         and an equation that names a hole made nowhere around the task
         is waited for, so a layer's bindings name only holes made around
         it *)
      if negb (is_hole x) then Some (conflict m g (Clash (hole_key x) v))
      else match holes_of v with
           | None => None
           | Some hs =>
               if negb (forallb (fun y => made_around m g (hole_key y)) (x :: hs)) then None
               else Some (equated (replace m i [stays t k]) g (Of_hole x) (Of_value v))
           end
  | Tell f v k =>
      let c := fact_code f in
      let fails := Some (conflict m g (Clash c v)) in
      if negb (holds_no_hole f v) then fails
      else if takes_tell m g c then
        match told_in m g c v with
        | Some m1 => Some (replace m1 i [stays t k])
        | None => fails
        end
      else
        (* not taken here: another block's fact fails, and so does the
           block's own fact outside every attempt; the block's own fact in
           any other attempt, or a hole made around the frame, is asked; a
           hole made nowhere around the task waits until it is *)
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
         of a later stage is an item. An action is posted: where it is
         posted in [g] or a group around already, it takes no step of its
         own; else it is listed in [g] and checked. *)
      let key := key_of q (match view_of (scope_of t) us with Some v => v | None => [] end) in
      let action := Acted key a in
      let posts := match role_of q with Action => true | _ => false end in
      let at_ := if posts then run_at (act_run action) ++ g else place_of t in
      let item := Task (Ask (Ruled q us) (fun r => Ret r)) [CheckOf q a] (scope_of t) (forces_of t) (open_of t) g
                       at_ (stage_of t)
                       (if posts then Some (act_run action, length at_) else run_of t) in
      if posts && posted_around m g action then Some (replace m i [goes_on t k])
      else let m0 := if posts then posting m g action else m in
      if Nat.eqb (stage (declare q)) 0 then Some (replace m0 i [goes_on t k; item])
      else let m1 := replace m0 i [goes_on t k] in
           Some (with_items m1 ((g, stage (declare q), item) :: items m1))
  | Put p body k =>
      match entered_put t p with
      | None => Some (replace m i [goes_on t (k (Refused put_refused))])
      | Some (sc', fo') =>
          Some (replace m i [Task body (Back k None (scope_of t) (forces_of t) (open_of t) (place_of t) (stage_of t) :: stack t)
                                  sc' fo' (open_of t) g (place_of t) (stage_of t) (run_of t)])
      end
  | Attempt body k =>
      (* a trial opens as a step of its frame, settled *)
      if Nat.ltb 0 (stage_of t) then None
      else let try_ := is_block m (frame_of m g) && Nat.eqb (length (open_of t)) 1 && Nat.eqb (here (place_of t)) 0 in
           Some (attempted m i t body k (if try_ then Try (block_of t) else Frame))
  end.

(* ------------------------------------------------------------ stability *)

(* What a final read of [x] in [g] waits on: the hole at the end of its
   bindings. *)
Definition final_waits (m : machine) g (x : nat) : nat :=
  if is_hole x then match resolve (store_at m g) (Of_hole x) with
                    | At_hole c => hole_key c | At_term _ _ _ => hole_key x end
  else hole_key x.

(* What a blocked task waits on: one fact, or the holes a read of
   entailment lacks bindings of, or of a read whether any of several
   holes is filled. *)
Definition waits_on (m : machine) (t : task) : list nat :=
  match prog_of t with
  | Ask (AtLeast (Made x) v) _ => hole_waits m (group_of t) x v
  | Ask (Final (Made x)) _ => [final_waits m (group_of t) x]
  | Ask (Ruled q us) _ =>
      match role_of q with
      | AnyFilled | Settled | Each => map (final_waits m (group_of t)) (filter is_hole us)
      | _ => [0]
      end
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

(* Whether [t] goes on once any one of the facts it waits on is told: a
   read whether any of several holes is filled. Every other wait needs
   all of its facts, as a read of entailment needs every hole it waits on
   bound. *)
Definition wakes_on_any (t : task) : bool :=
  match prog_of t with Ask (Ruled q _) _ => match role_of q with AnyFilled => true | _ => false end | _ => false end.

(* Nothing inside [g] can step, and nothing outside [home] can still wake
   a task blocked inside it: it waits on a fact made inside [home], on a
   fact of a block that has left, on a fact no step can tell, or to open
   a trial. Of a wait that needs every fact it names, one such fact is
   enough; of a wait that goes on at any one, every one must be such, or
   a tell outside wakes it, and the group is only suspended (Oz's
   suspended, not stable). A group's script must wait only on holes made
   inside [home]. A read, a tell or a script cut short waits on nothing
   that counts, so no group around it settles: a limit answers nothing
   there. *)
Definition stable_in (m : machine) g home : bool :=
  forallb (fun e => let '(i, t) := e in
                    negb (within m (group_of t) g) ||
                    (negb (can_step m i t) &&
                     (opener t || answering t ||
                      let unwritten f := untold f || made_inside m home f || has_left m f in
                      match waits_on m t with
                      | [] => false
                      | fs => if wakes_on_any t then forallb unwritten fs else existsb unwritten fs
                      end)))
          (indexed (tasks m)) &&
  (* a group inside whose script waits, on a hole made inside [home] *)
  forallb (fun h => negb (within m (gid h) g) ||
                    match script_of m (gid h) with Pending fs => forallb (made_inside m home) fs | Entailed => true end) (groups m).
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

Fixpoint earlier_place (p p' : list nat) : bool :=
  match p, p' with
  | [], _ :: _ => true
  | h :: t, h' :: t' => Nat.ltb h h' || (Nat.eqb h h' && earlier_place t t')
  | _, _ => false
  end.
Definition earlier (p p' : list nat) := earlier_place (rev p) (rev p').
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

(* The block whose work [g] is: the block of its try or of its group. *)
Definition block_around (m : machine) g : option nat :=
  match List.find (fun x => match kind_of m x with Try _ | Block _ => true | _ => false end) (chain m g) with
  | Some x => match kind_of m x with Try b => Some b | Block q => Some (key_of q []) | _ => None end
  | None => None
  end.
(* What a group refused as stuck waited on: what its tasks wait on, each
   under the block whose work the task's group is, and the holes the
   scripts of the groups inside it, itself included, wait for the store
   around to bind. *)
Definition waited (m : machine) g : list (nat * met) :=
  flat_map (fun t => match block_around m (group_of t) with
                     | Some b => map (fun f => (b, Waited f)) (waits_on m t)
                     | None => [] end) (filter (fun t => within m (group_of t) g) (tasks m)) ++
  flat_map (fun h => match script_waits m h, block_around m (gid h) with
                     | Some fs, Some b => map (fun f => (b, Waited f)) fs
                     | _, _ => [] end) (filter (fun h => within m (gid h) g) (groups m)).

(* The fact read whole that [t], inside [g], waits to read, with the
   group that freezes it: of the groups on [t]'s line inside [g] but
   rounds, the innermost on whose line to its frame it is told; or the
   hole whose settled value [t] waits to read, with the innermost such
   group on whose line to its frame it was made, where that group's view
   leads it to a value. A round never freezes: its run may start again.
   A hole's values only grow, as a fact read whole does: the values its
   equations hold equal (`settled_value`). *)
Definition reads_whole (m : machine) g (t : task) : option (list nat * nat) :=
  let at_ c := option_map (fun y => (y, c))
                 (List.find (fun y => within m y g && negb (is_round m y) && made_here m y c) (chain m (group_of t))) in
  match prog_of t with
  | Ask (Final f) _ => let c := fact_code f in
                       match whole c with Some _ => at_ c | None => None end
  | Ask (Ruled q [x]) _ =>
      match role_of q with
      | Settled =>
          if negb (is_hole x) then None else
          match at_ (hole_key x) with
          | Some (y, c) => match settled_value m y x with Some _ => Some (y, c) | None => None end
          | None => None
          end
      | _ => None
      end
  | _ => None
  end.

(* What [y] holds now of what it froze: a fact read whole, or the value
   it settles a hole at. *)
Definition frozen_now (m : machine) y (f : nat) : option nat :=
  match fact_of_code f with
  | Made x => if is_hole x then settled_value m y x else held_whole m y f
  | Owned _ _ => held_whole m y f
  end.

(* A task that waits to read [c] whole, inside [y], reads [v]. *)
Definition answered (m : machine) y (c v : nat) (t : task) : task :=
  match prog_of t with
  | Ask (Final f) k => if within m (group_of t) y && Nat.eqb (fact_code f) c then stays t (k (Ok v)) else t
  | Ask (Ruled q [x]) k =>
      match role_of q with
      | Settled => if within m (group_of t) y && Nat.eqb (hole_key x) c then stays t (k (Ok v)) else t
      | _ => t
      end
  | _ => t
  end.
(* [y] freezes [c] at what it holds of it, and every task inside [y]
   that waits to read [c] reads that value. *)
Definition freeze (m : machine) (e : list nat * nat) :=
  let '(y, c) := e in
  match find_group m y, frozen_now m y c with
  | Some h, Some v =>
      let m1 := if existsb (fun e => Nat.eqb (fst e) c) (frozen h) then m
                else set_group m (Group (gid h) (up h) (kind h) (layer h) (made h) (main h) (ends h) ((c, v) :: frozen h) (posted h)) in
      with_tasks m1 (map (answered m y c v) (tasks m1))
  | _, _ => m
  end.

Definition before_item (a b : item) :=
  let '(_, s, t) := a in let '(_, s', t') := b in
  Nat.ltb s s' || (Nat.eqb s s' && earlier (place_of t) (place_of t')).

(* [t], inside [g], waits to read the value a hole made inside [g] is
   settled at, and the hole leads to none: once no choice and no freeze is
   left, the read answers that it is open, "not proved" to a decider. *)
Definition reads_open (m : machine) g (t : task) : bool :=
  match prog_of t with
  | Ask (Ruled q [x]) _ =>
      match role_of q with
      | Settled =>
          is_hole x &&
          existsb (fun y => within m y g && negb (is_round m y) && made_here m y (hole_key x)
                            && match settled_value m y x with Some _ => false | None => true end)
                  (chain m (group_of t))
      | _ => false
      end
  | _ => false
  end.

(* A barrier: a block's try, or its group where it has none; or a trial,
   which holds its frame's work under what its opener chose, and decides
   for it until it ends, so nothing of the frame is decided beside it. *)
Definition is_barrier (m : machine) g := match kind_of m g with Try _ | Block _ | Trial _ => true | _ => false end.

(* Whether the trial [t] opens holds to the end of its frame: the
   language says so of the question whose rule [t] runs. *)
Definition holds_to_end (t : task) : bool :=
  match open_of t with (k, _) :: _ => to_end (fst (Cantor.of_nat k)) | [] => false end.

(* The step a stable group takes of its own, which reads only its own
   work: open the trial a task of its attempt waits to open, its own or
   one in a round of it (the trial opens where the task is, and takes
   what is there); give its body's refusal; keep a trial whose body
   answered; start a round again whose answer moved; keep a group whose
   body answered, with nothing blocked, open or left to choose inside
   it. *)
Definition own_step (m : machine) g : option machine :=
  match find_group m g with
  | None => None
  | Some h => if deferring m h then None else
      let blocked := existsb (fun t => within m (group_of t) g) (tasks m) in
      let open := existsb (fun x => strictly m (gid x) g) (groups m) in
      let choices := existsb (fun e => within m (fst (fst e)) g) (items m) in
      match least_at (fun t => same_path (attempt_of m (group_of t)) g && opener t) before_opener (tasks m) with
      | Some i =>
          match nth_error (tasks m) i with
          | Some t => match prog_of t with Attempt body k => Some (attempted m i t body k (Trial (holds_to_end t))) | _ => None end
          | None => None
          end
      | None =>
          match main h, kind h with
          | Some (Refused d), _ => Some (ended m g (Some (Gave d)) (Refused d))
          (* a trial that holds to the end of its frame is kept only once no
             choice is left inside it: a later choice that finds no answer
             fails it, and its opener tries the next candidate *)
          | Some (Ok v), Trial whole => if whole && choices then None else Some (keep m g v)
          | Some (Ok v), Round q key x start =>
              match join_of (declare q) x v with
              | Some y => Some (again m g q key x y start)
              | None => Some (ended m g None (Refused asks_itself))
              end
          | Some (Ok v), _ => if negb (blocked || open || choices) then Some (keep m g v) else None
          | None, _ => None
          end
      end
  end.

(* The decision of a block's barrier, settled, the first that applies:
   the least choice inside it, by stage and then place, runs; else every
   fact read whole and every hole's settled value its tasks wait to read
   is frozen, and their readers go on; else the settled read of a hole
   that leads to no value, the earliest in the text, answers that the hole
   is open; else the stuck group earliest in the text inside it is
   refused. Each reads an absence: no choice before
   it, nothing more to tell, nothing to wake. *)
Definition barrier_step (m : machine) g : option machine :=
  let ins e := within m (fst (fst e)) g in
  match least_at ins before_item (items m) with
  | Some j => match nth_error (items m) j with
              | Some (_, _, t) => Some (with_items (with_tasks m (t :: tasks m)) (without j (items m)))
              | None => None
              end
  | None =>
      match flat_map (fun t => if within m (group_of t) g then match reads_whole m g t with Some e => [e] | None => [] end else [])
                     (tasks m) with
      | e :: es => Some (fold_left freeze (e :: es) m)
      | [] =>
          match least_at (fun t => within m (group_of t) g && reads_open m g t) before_opener (tasks m) with
          | Some i =>
              match nth_error (tasks m) i with
              | Some t => match prog_of t with
                          | Ask _ k => Some (replace m i [stays t (k (Refused 0))])
                          | _ => None
                          end
              | None => None
              end
          | None =>
              match least (fun a b => earlier a b) (stuck_inside m g) with
              | Some c => Some (drop (with_said m (waited m c ++ said m)) c None)
              | None => None
              end
          end
      end
  end.

(* The step of [g], stable: its own, or, at a barrier, the barrier's
   decision. *)
Definition stable_step (m : machine) g : option machine :=
  match own_step m g with
  | Some m' => Some m'
  | None => if is_barrier m g then barrier_step m g else None
  end.
Definition ready (m : machine) g : bool :=
  stable m g && match stable_step m g with Some _ => true | None => false end.

(* A group takes a step where it is stable and no group inside it has one
   to take: they are taken innermost first, so two are never inside one
   another, and a barrier decides once nothing inside it can move. *)
Definition settled (m : machine) g : bool :=
  stable m g && forallb (fun h => negb (strictly m (gid h) g) || negb (ready m (gid h))) (groups m).

Definition group_step (m : machine) g : option machine :=
  if negb (settled m g) then None else stable_step m g.

(* ------------------------------------------------------------ running *)

(* Every group whose view holds a cycle that the view of the group
   around it does not fails, as the step that made the cycle ends: a
   binding in it, outside it, or of a group kept into a group around it
   (Oz fails a space so, as its parent's store grows). A round's failure
   fails the attempt around it. They fail one at a time, the earliest
   group in the text first, so the order of the groups in the machine
   chooses nothing. *)
(* How many groups the machine holds, those set aside included: each
   failure takes one away for good, so it bounds the failures of a step. *)
Fixpoint saved_size (s : saved) : nat :=
  match s with
  | Saved _ gs _ _ xs => length gs + (fix aside_size (xs : list set_aside) : nat :=
                                        match xs with [] => 0 | Aside _ s' :: rest => S (saved_size s') + aside_size rest end) xs
  end.
Definition all_groups (m : machine) : nat := saved_size (Saved [] (groups m) [] [] (aside m)).
Definition refutation (m : machine) (g : list nat) : option (nat * nat) :=
  if same_path g [] then None else
  match cycle_in (store_at m g), cycle_in (store_at m (up_of m g)) with
  | Some e, None => Some e
  | _, _ => None
  end.
Fixpoint refuted (fuel : nat) (m : machine) : machine :=
  match fuel with
  | 0 => m
  | S n => match least earlier (filter (fun g => match refutation m g with Some _ => true | None => false end) (map gid (groups m))) with
           | Some g => match refutation m g with
                       | Some (x, w) => refuted n (conflict m g (Cycle x w))
                       | None => m
                       end
           | None => m
           end
  end.
(* The read [h] of a hole's class taken up at value [v] in [g]: posted
   there, as an action is, its continuation given [v] a run of its own,
   at the place the language gives its value under [g]'s name, as an
   equation's run is. *)
Definition taking (m : machine) g (h v : nat) (reader : task) : machine :=
  match prog_of reader with
  | Ask _ k =>
      let r := act_run (Took h v) in
      let at_ := run_at r ++ g in
      let m1 := posting m g (Took h v) in
      with_tasks m1 (Task (k (Ok v)) [TookOf h v] (scope_of reader) (forces_of reader) (open_of reader) g (0 :: at_)
                          (stage_of reader) (Some (r, length at_)) :: tasks m1)
  | _ => m
  end.
(* Each read of a class [g]'s view holds taken up at each value of the
   class in [g]'s view, where it is not posted in [g] or around. *)
Definition taken_in (m : machine) g : machine :=
  fold_left (fun m' a => match a with
                        | Handles h x reader =>
                            fold_left (fun m'' v => if posted_around m'' g (Took h v) then m'' else taking m'' g h v reader)
                                      (class_values m' g x) m'
                        | _ => m'
                        end)
            (flat_map (posted_of m) (chain m g)) m.
(* Every group's reads taken up, the groups outermost first, so a value
   joined around a read is taken up in the outermost group whose view
   holds both, and runs no more inside it. Only a group inside one that
   posted a read can take one up. *)
Definition reads_posted (m : machine) g : bool :=
  existsb (fun a => match a with Handles _ _ _ => true | _ => false end) (posted_of m g).
Definition taken_up (m : machine) : machine :=
  let readers := filter (reads_posted m) (map gid (groups m)) in
  match readers with
  | [] => m
  | _ =>
      let reading := filter (fun g => existsb (within m g) readers) (map gid (groups m)) in
      let depth g := length (chain m g) in
      fold_left (fun m' d => fold_left taken_in (filter (fun g => Nat.eqb (depth g) d) reading) m')
                (seq 0 (S (length (groups m)))) m
  end.
Definition step_ends (m : machine) := taken_up (refuted (all_groups m) m).

(* A fact a group froze that it no longer sees at the value it froze, or
   a hole it settled that it no longer reads at the value it settled it
   at: a write moved it. The group, the fact, and the group whose layer
   holds what moved it. *)
Definition moved_frozen (m : machine) : option (list nat * nat * list nat) :=
  match List.find (fun e => let '(y, (f, v)) := e in negb (match frozen_now m y f with Some w => Nat.eqb w v | None => false end))
                  (flat_map (fun h => map (fun e => (gid h, e)) (frozen h)) (groups m)) with
  | Some (y, (f, v)) =>
      let above x := match find (layer_of m x) f with Some w => negb (at_least improve f w v) | None => false end in
      Some (y, f, hd y (filter above (chain m y)))
  | None => None
  end.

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
  Machine (map (fun e => Task (Ask (Ruled (snd e) []) (fun r => Ret r)) [BlockOf (snd e)] [] [] [] [fst e] [fst e] 0
                             None) bs)
          (map (fun e => Group [fst e] [] (Block (snd e)) [] [] None [] [] []) bs ++ [Group [] [] Root given [] None [] [] []])
          [] [] [] answered [] 0.

End Machine.

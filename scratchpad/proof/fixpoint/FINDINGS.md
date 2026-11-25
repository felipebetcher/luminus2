# Findings

A statement goes to a track only once the search has failed to break it
(`search/README.md`): a statement of one state is checked on every state
the search reaches, one of two states on pairs from one run, one of a
step on every step taken. A track that finds a statement false all the
same, or a statement it needs missing, writes an entry: one file in
`fixpoint/findings/`, named for the statement and the track, so that
entries written in parallel never meet. What a track does then, and
when the contract changes, is in `../TRACKS.md`.

An entry gives:
- the statement, and its file;
- the counterexample: the file of `fixpoint/lemmas/` and the name of the
  theorem that proves it false, or, for a run, the program of
  `search/holes.sh` and what the search printed;
- its cause: the number of one below, or "new" with a sentence that names it;
- the fix it proposes.

A revision removes the entries it resolves.

## Causes, and what the contract does about each

1. **A state the engine never reaches.** Two groups of one name, a group
   its own parent, a group with no parent, a task in no group, two tasks
   of one name, a group with no main that keeps ends, Root missing, a
   round failed, a layer with two entries of a fact, a decision that
   names no hole or two that disagree in a view. `well_formed`
   (Engine.v) rules each out by a part of its own; `wf` (Information.v) is
   a premise of `local` and `grows`, of the information `rises`,
   `closed` and `by_step` step on, and of the start of every run
   statement. `closed`, `completeness`, `rest_is_frontier` and
   `fixed_point_alike` take the start reached.
2. **The order is not reflexive.** A state does not cover a fact it
   holds where `held` leaves out the layer that holds it; a read of it
   from inside the group then waits for ever. `held` reads every layer
   of the view, and `covered_refl` states the order reflexive.
3. **An equation task partway.** Where its run tells as it goes, a task
   partway has told what one not begun has not. Its tells wait in its
   frame until it accepts (`equation_task`, Engine.v), and a task whose
   two classes are one is held (`holds_task`): `equation_law` says an
   equation of two values of one class does not refuse. Everything an
   equation's run writes waits in its frame until it accepts: a tell, a
   hole made, a head read, a fact told, a post, a decision
   (`kept_write`), and where it rejects all of it goes. A write finds the
   frame through the frames of the questions the run asks (`keeping`),
   so a rule asked from the run keeps its writes there too, and two
   copies of one equation keep two frames. A question that assumes
   something of itself runs its round in the run's task (`RoundOf`), and
   a round that goes again drops what it wrote since it began; one rule
   says when a round settles, in a group or in a run (`round_end_of`).
   A verb that would open a task or a group (a check, an attempt) waits
   for ever there (`waits_for_ever`), and the barrier refuses its group
   as stuck. The law's `runs_to` runs what the engine runs (the search's
   `equations/requires_question_waits`, `equations/asks_tells_and_posts`,
   `equations/rejected_run_drops_writes`, `equations/asks_round_again`
   and `equations/round_drops_first_pass`).
4. **The fixed point holds items no run holds.** A step on information
   that leaves out that a group failed opens groups inside it that a run
   which fails it first never opens. A run that rests covers an item
   inside a group it failed, by the groups derivable (`covered_by_run`,
   `inside_derivably`).
5. **A law or a premise too strong, or missing.** The clauses of
   `equation_law` that read a class hold where no class holds two heads
   (`one_head_in`); `rises` takes the more
   information quiet, a clash being an upper bound missing
   (`clash_free`), and nothing on the less's chain of the task's group
   failed in the more (`chain_unfailed`); an equality its rule decided is
   covered by the same decision. A statement takes what holds of the
   states it is about: `covered_refl` a running state, which keeps no
   conflict; `meeting_reads_groups` two states of one mode;
   `one_head_parts_one` a view not failed, of a class that met no conflict
   and holds one head over one number of parts; `alike_steps_alike` both
   states reached. `well_formed` holds that a task returns to a group's
   body only where the group has no outcome yet (`bodies_unanswered`).
6. **Sources follow the order.** A copy of what a thing was told by,
   taken where it is read or met, holds what was told by then, and a
   tell that does not raise a value dropped its own: both follow the
   order (the search's `sources/fact_from_two_places`, a read beside a
   second tell of what it read).
   A source is the place of the run that told, a name of what that run
   read (`ReadOf`), or the kind of a conflict a decision came after; no
   step copies another thing's sources, and a tell that does not raise a
   value adds its own. A run that is not explaining keeps none
   (`kept_sources`, Engine.v).
7. **Lists compared as multisets.** A multiset needs its items unique to
   be read as a set, and an equation task read by the members it holds
   follows the order. `alike` reads tasks by `holds_task`, as `covered`
   does, and waiters and choices as sets, `well_formed` holding no two
   waiters of one group and no choice twice.
8. **A chain known in part.** Information that names a group's parent
   and not the parent read a shorter chain than more information did.
   `rises` takes both the less and the more well formed, so every group
   on the chain is in both under the same parent. A group's name is not
   its chain: a trial takes in what is inside its group, and `keep` moves
   a kept group's contents to the group around, so a chain moves at a
   barrier, though never in propagation.

9. **Two decisions seen in one order and not another.** A decision
   that reads only its own group's view misses one a group inside has
   made, so a run faults in one order and fails an attempt in another.
   A decision reaches its group's view and every view inside it, and two
   decisions are a conflict of the innermost group whose view holds both
   (`decided_in`, Engine.v), which goes where every conflict goes
   (`met_conflict`): the attempt around it fails. No decision is taken
   at Root, which runs no task and is kept no group into. A kept layer's decision
   is told into the group around by the same rule (`kept_equation`),
   whichever side of its equality the hole is on (`decided_side`). This
   rule, of the ones that end alike, accepts the most: a frame's
   decision that rules out an attempt's guess fails the attempt, not the
   program. The search's `decided/attempt_decides_otherwise_fails`,
   `decided/attempt_decides_otherwise_before_barrier`,
   `decided/frame_decides_after_kept_attempt` and
   `decided/frame_decides_after_barrier` end alike in every order, the
   last with the attempt kept before the frame decides or not.

10. **An answer that depends on a limit.** A walk cut short by a fuel
    of the store answered: a tell waited where the store grew, a search
    for a cycle cut short counted as one and hid another, a meeting cut
    short was dropped. Every walk ends on its own measure: the language's
    `depth`, whose law puts a value's parts below it, and the values of
    the store (`universe`); a meeting it would cut short goes to the
    language's equation, and a value the measure does not bound is the
    fault `Unmeasured`. The equation's run, which no measure bounds, is a
    relation (`runs_to`), and its law speaks of where it ends. No answer
    reads a fuel: settling a value goes into a class only where no class
    above it on the way down is that class (`settled_in`), so the walk
    ends on the classes it reads, and the fuel, counted on the state, is
    never what ends it (the search's `equations/class_reaches_itself`, a
    class with no hole that reaches itself).
11. **Names that collide or stay.** Names are points (`advance`): every
    step of a task advances its name; a task or a waiter owns its point,
    the later points of its line and every name below them, and no two
    own a name in common (`names_owned`), so `wf` is an invariant a step
    keeps; a passed task is read by its name (`covered_by_run`), and a
    name is one task in one propagation (`names_are_points`).
12. **A value told reaches the views inside.** A fact told in a group is
    joined with the whole view (`view_join`), and a group inside whose
    view then clashes meets the conflict, as two decisions do (cause 9);
    a layer holds one entry of a fact. So a view's values have a bound
    (`views_bounded`, `wf_clash_free`).
13. **A failed group compared.** Two orders differ inside a group failed
    in both; `alike` reads a failed group as the top, as `covered` does.
14. **What a step reads.** `rises` asks cover of what a step reads: no
    task but its own, and nothing inside a group the more information
    has failed (`takes_tell` skips failed groups).
15. **A block's store read by another.** A block that left kept its layer
    into Root, which every other block's view reads: a class made inside
    a barrier grew through a value with no hole after the barrier had
    frozen it (`blocks/head_not_taken_apart_beside_block`), and a block
    skipped an action another had posted
    (`blocks/action_runs_in_each_block`). A block leaves with its facts alone, each value read through
    its store; its holes and what it posted end with it (`leave`).
16. **A fault or a conflict named by what came first.** Which two heads
    a class holds, which side closes a cycle, which of two values met:
    each was read in the order told. A fault names the least by
    structure (`fault_now`), and a conflict names no value
    (`met`). A head is kept with its number of parts, a head at another
    number being another head (`heads_in`), so a class's heads are a set
    and none is read from the value of it told first (the search's
    `heads/one_head_two_numbers_of_parts`).
17. **Explaining, a read before a conflict and a wait after it.** Past a
    conflict, which conflicts a run meets depends on whether a read came
    before one or after it (`equations/head_waits_on_hole_clash`,
    `explanation/two_reads_each_meet_other`): a read answers in one order and
    waits for ever in another, and two conflicts can each rest on the
    other. No explanation of a run that may take any order is the same in
    every order. The explanation takes one order, the engine's own names
    (`explaining_step`); a conflict rests on those met before it of what
    its run read (`met_conflict`), so the first one met is a root. Running
    takes every order.
18. **The explanation reads past its block.** A decision rested on every
    conflict met so far, another block's too
    (`blocks/both_blocks_conflict_in_try`). Every read of the
    explanation goes through the reader's chain, which holds no other
    block's group: a block's conflicts stay in its own groups until it
    ends (`cleared`, `after_conflicts`), and Root holds facts alone.
19. **The engine's refusal was a value a rule can give**
    (`explanation/rule_refuses_itself`). It is a
    result of its own, `TakenBack`.
20. **A trial wrote its frame.** A read inside an open trial made the
    parts of a hole its frame made in the frame
    (`choices/default_list_taken_apart_in_trial`). A read makes parts
    no further out than the innermost trial around it (`make_parts`);
    kept, the trial gives them to its frame.
21. **The engine's refusal reached a verdict with no why**
    (`explanation/rule_gives_engine_refusal`,
    `explanation/question_asks_itself`, `explanation/answers_failed_frame`).
    It is made where an attempt fails or is stuck, a question is
    asked inside itself with nothing assumed, or a rule writes it, and a
    rule passes it on. A block that answers it meets the conflict
    `GivenUp`, from what its run read and resting on what the block met
    before (`given_up`).
22. **A conflict rested on what was told after it**
    (`explanation/fact_told_again_after_conflict`). A conflict
    takes in what is told of it later, and is read through the store at
    the end, so a tell from a run that read past the conflict made it
    rest on itself. Whether a conflict rests on another is read from
    what it carried when met: reading through the store adds places
    alone (`places_in`), and the entries of one conflict rest on another
    only where each of them does (`merged_entries`).
23. **A class counted as a list** (`trials/class_named_twice_in_frame`).
    A class is a set, and
    `class_in` lists a value once for each equation of a round that
    reaches it. A tell asked how many values a group inside held of the
    class, so a group that held a head its view lacked could count the
    same, and the tell met the class there not at all: the run ended in
    two states. A class is read by what it holds, never by its length
    (`holds_more`). The search's language had no value that no head
    takes apart and that its equation takes as one with a head; `wrap`
    stands for conversion with computation.
24. **A script counted what the store around entails**
    (`alike/frame_tells_what_action_tells`,
    `explanation/frame_tells_what_block_holds`). A
    group's script read every equation of its layer on holes made
    outside it with no value around as pending, even one the store
    around holds. Then whether a frame settles followed whether it told
    an equation before its block or after, and the explanation, which
    keeps a held tell in the layer for where it came from, refused a
    frame the run keeps. An equation whose sides are one around is
    entailed (`script_of`).
25. **A task held by what it is for, which a step read as a task.**
    `alike` holds an action's run where the action is posted around its
    group, and an equation task by the two classes it joins; a group's
    own step, stability and the stuck refusal read tasks one by one
    (`actions/frame_run_reads_hole_only_attempt_told`,
    `actions/posted_inside_and_in_frame_runs_in_both`,
    `equations/through_made_hole_in_attempt_and_frame`). A post inside a group skipped its run where a group
    around had posted the action first, but not the other way, so which
    runs exist followed the order. A group runs what its own layer posts,
    an action or an equation (`posted_here`), and `alike` compares the
    actions each layer posted. A tell whose two sides the view holds one
    but the group's own layer does not is kept in that layer and meets
    the classes the layer joins (`equate`), so whether a group runs an
    equation follows what it told, not whether a group around told it
    first (`equations/through_made_hole_in_attempt_and_frame`). An
    equation's run keeps in its frame what
    it would write, tells, holes made and heads read, until it accepts
    (`kept_write`), so a run partway writes nothing; `alike_steps_alike`
    matches its step by a run of the other state.
26. **A meeting's shares followed the list of groups**
    (`trials/frozen_fact_wakes_outer_frame`). A tell
    meets the class in each group inside it that holds more of it, and a
    group inside saw what a group around it took only where the list
    named that group first, so which layer kept a copy followed the
    order the groups were listed in. The meeting walks the groups
    inside a tell outside-in (`outside_in`). What is told around an open
    trial's frame reaches the frame as it reaches any group: the frame
    takes it in, and keeps it whether or not the trial is kept.
    `frame_untouched` reads the trial's own steps (`trials_step`).
27. **An equation task held by the classes it joins**
    (`equations/through_made_hole_in_attempt_and_frame`). `alike`
    held an equation task by its two classes being one, so a state whose
    attempt runs its own equation was alike one where only the frame
    runs it; accepting writes into the attempt's layer, where the other
    state writes only around. An equation task is held by a task of its
    group joining the same two members (`holds_task_here`, which `alike`
    reads: values by their class, a hole as itself); `covered` still
    holds a run that accepted by what it joined (`holds_task`).
28. **A copy set aside compared in its lists' order**
    (`trials/trial_given_back_after_action`). `alike`
    read the state's groups and tasks with their lists as sets, and what
    a trial set aside with every list in the order told, and a trial
    copies a group as it stands, so the order a layer was told in reached
    the comparison. `alike` reads a copy as it reads the state's own
    (`saved_alike`: `task_alike`, `kept_aside_alike`, `waiter_alike`).
29. **A copy given back missed what was told around it**
    (`trials/frozen_fact_wakes_class_tell`). What is
    told around an open trial's frame reaches the frame and the groups the
    trial holds, and a trial given back restored the copy it set aside,
    which nothing told had reached: a group of it held two values of one
    head with their parts apart. A group given back is told its own layer
    again, facts and equations, as a kept layer is told into the group
    around (`given_back`), so it meets what was told around it. No
    program before told around an open trial's frame into a class that a
    group inside the frame held more of.
30. **The law of an equation stopped where the engine went on**
    (`equations/reads_head_at_barrier`, `equations/reads_settled_waits`).
    A read at a barrier inside an equation's run (a fact read
    whole, a settled value, the head of a class no head takes apart) is
    answered by a freeze, and the run goes on; `runs_to` ended there
    `Waiting`, so no clause bound what the run did after. An equation
    that read such a head and then took two values as one by their
    numbers was lawful, and its program ended two ways. `runs_to` reads
    such a read by what the view froze (`frozen_on`), with the answer the
    engine's `answered` gives (`barrier_answer`), and the `rises` clause
    keeps what is frozen; the clause that one class does not refuse then
    rules that equation out. "Not proved", which a barrier answers with
    no record, is not given to an equation's run, which waits there
    (`reads_open`). A freeze goes into the innermost group on the run's
    line, the one a rejection fails, so it goes with a rejected run.
31. **A fault read a failed group.** A task of a failed group runs no
    more and `alike` does not compare it: two alike states, one with an
    equation left in a failed attempt, could fault in one and not the
    other. A fault reads nothing in a failed group (`fault_now`). The
    search's pair check asks of every two alike states that they hold
    the same fault.
32. **The law read a hole as any member of its class**
    (`equations/head_waits_on_hole_clash`).
    `equation_law` said an equation ends alike for any members of its two
    classes, a hole among them; a lawful language may read a value's
    head and wait on a hole, which then ends otherwise than the value the
    hole is one with. The checker's conversion is such a language: where
    it requires, it gives a hole at a head to `Unify` unread; where it
    tests, it reads the hole's head and waits. The first clause speaks of
    members that are values (`is_value`); an equation with a hole member
    is that hole told the other side. `alike` holds such a task only by
    one with the same hole (`same_member`).
33. **An equation's run read by its top frame**
    (`equations/asks_tells_and_posts`, `equations/rejected_run_drops_writes`).
    A run that
    asks a question has the question's frames above its `EquationOf`.
    `keeping` looked through them, but `alike`, the premise of
    `one_head_parts_one` and the search's key
    read the top frame alone, so a run partway through a question was a
    plain task, which the same run further on did not hold. Every reader
    finds the run by `equation_run`, through the frames of the questions
    it asks.
34. **A copy compared by its layer**
    (`trials/trial_given_back_after_action`, the barrier's step). Cause
    28 read a copy set aside group by group, its equations as a set. Two
    orders meet a class through different canonical members, so a
    group's own layer differs where every view agrees, and `alike` reads
    the state's own groups by their views. A copy is read by what it
    gives back: its classes, its layer and those set aside around it
    over the view of the trial's frame (`kept_aside_alike`,
    `asides_alike`), of a trial that has not failed. Every trial set
    aside is a group (`asides_held`, `well_formed`).
35. **A fault read past a conflict** (the reference's D2, D3, D8b, D9c,
    D9d, 9, 11, P4, 7b and 73 drawn programs). Running, a conflict fails
    its group, and a fault reads nothing in a failed group. Explaining,
    the conflict is kept on the class it met and the group goes on, so
    `fault_now` read that class, and the explanation ended at a fault
    where every run is refused. A fault reads nothing that met
    a conflict (`conflicting_in`), as it reads nothing in a failed group;
    `frozen_stays` takes the same premise. The search explains every
    program, named and drawn, and checks that an explaining end faults
    only with the fault every running end holds
    (`explanation_faults_as_the_run`); it read only the ends that did not
    fault, and explained the named programs alone.
36. **One error for the run, and a question's run with no place** (T5
    of the migration; QP1 to QP3). The explanation's roots were the
    run's: two refused blocks got one error. And a block that met a
    conflict left while explaining, where running refused it, so a block
    reading its facts answered while explaining and was refused as stuck
    while running, with no error of its own. Each block has the
    explanation of its own work (`explanation_of`, its discarded
    conflicts named by `InWork`), and an explained group that kept a
    conflict ends refused once its work settles (`own_step`). So each
    refused block has its own error, and a unit whose error must be its
    own is a block of its own. Only an action's run had a place, so a
    checker's error, met in questions, was the least by structure. A
    run's place is that of the innermost question or action it runs that
    the language places (`place_of_question`, `run_place`).
37. **The clash walk read the list of groups** (the engine A session;
    CW1). A fact told in a group meets every group inside whose view
    now clashes, and a group inside one that failed or met the clash
    already meets it no more. Walked in list order, an inner group could
    fail before the group around it met the clash, so which groups
    failed followed the list. The walk is outside-in (`outside_in`), as
    the meeting's (cause 26). The search compares every explaining state
    with its lists reversed, as it does running states. And `Twice`, two
    decisions Root's view holds, was a fault no run reaches: Root runs no
    task and no group is kept into it, so no decision is taken there. It
    is no longer a case of `fault`.
38. **An action's refusal was read by nothing** (`actions/refuses_after_block_answers`,
    `actions/refuses_after_try_answers`). An action's run that refused
    returned to its frame, which dropped it: no conflict was met, and the
    block answered. Every conflict the core's unifier returns through an
    action would be lost. An action's run is the work of the group it
    runs in, so its refusal is that group's conflict, `Unanswered`, as a
    required answer's is `Unmet` (`back_to`). A conflict met because a run
    passed on the engine's refusal rests on what its block met before,
    which made the refusal (`passed_on`): `GivenUp`, `Unmet` and
    `Unanswered` alike. The search missed it because every statement it
    checked said that all orders end alike, and none what the end is: it
    now checks what a run must answer (`necessary/Answers.v`,
    `search/checks_answers.ml`) on every step and every end.
39. **A block gave Root more than an answer's facts**
    (`blocks/refused_by_rule_gives_no_fact`,
    `explanation/root_rests_on_other_block_fact`). A block its rule
    refused left with its facts, so a block reading them answered, where
    a block refused by a conflict left none and its reader was refused as
    stuck. And a block's facts kept, in Root, where its work told them, so
    another block's error stood at the places of the first block's runs.
    A block that answers gives Root each fact as a value alone, and a
    block refused gives nothing: it ends as any group refused
    (`leave`). Root's layer holds values with no source
    (`root_holds_values_alone`).
40. **Two heads the language took as one** (`heads/`). A tell that
    joins two classes of two heads and runs the language's equation as a
    task lets a class hold two heads where the equation accepts: a read
    by head then follows the order, a fault that waits for the equation
    refuses correct programs, and taking two values apart can invent an
    equality (`lemma(?a)` against `lemma(b)` gives `?a = b`). The law
    (`value_laws`): two heads, or one head at two numbers of parts, are
    never one, their equation refusing at once and reading nothing; the
    language's `shape` gives each value its canonical form under its
    type's kind, so that this holds. The tell meets two heads as
    `Unequal` there and then (`equation_task`), with the sources the
    task's refusal would have had, but where two makers side by side
    meet, whose task's refusal is `OneHoleTwoUnknowns`. A class at rest
    holds one head (`rests_with_one_head`). The search's language takes
    no two heads as one.

//! The questions: each pattern that decides a question, names a wait,
//! forces one or reads a value as it stands, by the name of what it asks
//! and the groups it is looked for in. A list of them stays, because it
//! is keyed by the question and not by a place: a move rewrites none of
//! it. Each place a pattern is matched in is excused by a mark of its
//! rule and its question, `// tidy(decides positions_here): <why>`, on
//! the item the match stands in (`text::standing_in`). A crate outside
//! the groups of a question that holds what it asks of opts in at its
//! root, `//! tidy(scope decides <question>)`.
//!
//! - One question is answered in one place (`CLAUDE.md`, One
//!   implementation of each thing). A function that decides it again by
//!   hand is refused until it asks the one that answers it, or says what
//!   other question of the same shape it asks (`decides`).
//! - A wait is no answer (`luminus_checker_state`, `checker.rs`, `Stop`).
//!   A step that meets an unknown not solved yet gives `Stop::Waits` of
//!   it, which `?` passes up; 26 of the compiler's fixes were a wait read
//!   as "no" or "in doubt", one reader at a time. So each function that
//!   reads a wait says why by a way of `Waited` (`luminus_checker_state`,
//!   `waited.rs`), and the few that still name it are the wait itself:
//!   its readers there, its maker, and the attempt and the blame that hand
//!   it on (`waits`). No way answers now with nothing to check it later:
//!   one written again is refused (`waits answered_now`, counted 0). An
//!   enum that carries
//!   a wait of its own (`waits.rs`, `keeps_wait`) is read the same way:
//!   each reader of its wait variant says by its mark whether it keeps
//!   the wait, passes it up, or answers past it, and why
//!   (`waits carried`).
//! - A boundary is the value forcing takes (`luminus_checker_tokens`,
//!   `stages.rs`, `Boundary`): each maker says the place the text names it
//!   for, so a step at none of them cannot force what it reads, and waits
//!   (`forces_wait`). A boundary made in the crate that owns `Boundary` is
//!   private to it (`claim_read`, and the one of `decided_for_the_block`);
//!   the others are made in `luminus_checker`, which no privacy of another
//!   crate can narrow to one module. Who reads what a statement decides for
//!   the rest of its block through the one door of such a reading,
//!   `decided_for_the_block`, says the decision of the text it reads:
//!   there a wait on what only a later statement fixes is LUS2002, so a
//!   reading that may wait does not pass through it. The programs
//!   `*_fixed_later.lus` of `tests/` show each decision.
//! - A rule that reads the head of a type asks it of `Settled`
//!   (`luminus_rules_conversion`, `weak_head.rs`), which only the opening that
//!   passes the wait up makes, so a "no" there is a "no" under every
//!   solution. The form of a value is private to `luminus_values`
//!   (`Value`), so above that crate rustc refuses every read of it but
//!   `Settled` and one door, `Value::as_it_stands`, which settles nothing
//!   and says "no" of an unknown not solved yet; the one maker of
//!   `Settled` takes the form through `Value::without_a_wait`. A reader
//!   no unknown reaches reads through `Value::as_it_stands_or_fault`,
//!   which refuses one, and is not asked a reason. Every
//!   reader through either, in every crate above values, conversion among
//!   them, says why the value as it is now is the answer (`as_it_stands`),
//!   and a module whose work is a value as it stands says so at its top.
//!   A reader that names the door as a function, `.map(Value::as_it_stands)`,
//!   is read as one that calls it. A reader whose
//!   reason is not known yet is marked "unlisted before `Value` was
//!   closed", and `scratchpad/specification/failing.md` lists it, until
//!   it reads `Settled` or its reason is found.
//!
//! Time: O(the bytes of the sources) for each pattern, and O(the items of
//! a file) for each match.

use crate::marks::Ledger;
use crate::rules::{self, Place};
use crate::text;
use crate::workspace::{Group, Workspace};
use std::collections::BTreeSet;

/// A question: the rule it is of, its name, the texts that ask it and the
/// groups they are looked for in.
pub(crate) struct Question {
    pub(crate) rule: &'static str,
    pub(crate) name: &'static str,
    texts: &'static [&'static str],
    scope: &'static [Group],
}

/// Each question, by its rule.
#[rustfmt::skip]
pub(crate) const QUESTIONS: &[Question] = &[
    // What a position is has one answer, which the rules make as they
    // enter it and everyone reads (`luminus_rules_use_count`, `here.rs`, `Here`).
    // Fifteen places once read it each their own way: the class of a
    // binding, whether a statement stood in front, a flag read for
    // "erased", "nothing runs" and "counts nothing" alike; a left-out
    // binder that runs was refused where its class was known at the call
    // and accepted where unification found it. The state below `Here` is
    // private to its module, and only the count asks it.
    Question { rule: "decides", name: "positions_here", texts: &["positions.here(", "positions().here("], scope: &Group::ALL },
    // A value found where the program asks one, for a `_` or a binder
    // left out, is refused by the rules (`Obligation::Found`); the checker
    // proposes and says nothing of where it stands.
    Question { rule: "decides", name: "hole_in_runtime_position", texts: &["Code::HoleInRuntimePosition"], scope: &[Group::Checker] },
    Question { rule: "decides", name: "left_out_where_it_runs", texts: &["FaultKind::LeftOutWhereItRuns"], scope: &Group::ALL },
    // A call that is no term where nothing runs is the rules' (rule 6):
    // the checker leaves it in place there, and says only that it has no
    // statement to bind a part into, after the rules' answer.
    Question { rule: "decides", name: "call_is_no_term", texts: &["Code::CallIsNoTerm"], scope: &[Group::Checker] },
    // Whether a content is full where nothing runs is asked of the stages,
    // as the binder `full` of a read asks it where code runs
    // (`cells.rs`, `full_value`): a content written `.Uninitialized` holds
    // no value, and any other is full where `Full` of it is shown.
    Question { rule: "decides", name: "read_of_cell_not_full", texts: &["Code::ReadOfCellNotFull"], scope: &[Group::Checker] },
    // Whether two values of a `type` are one by their constructors or by
    // a relation is read in one place (`values_of.rs`): unification took
    // two classes of a quotient apart because each rule that takes
    // values apart asked it, or forgot to, by hand.
    Question { rule: "decides", name: "known_quotient", texts: &["Known::Quotient"], scope: &Group::ALL },
    // A step of a rule that compares reads the bottom of a spine through
    // the one walk (`luminus_rules`, `spine.rs`): a step that walked its
    // own saw a call under a `match` as none (units 30 and 43). A walk
    // steps down a spine by `= of` or `].of()`, and each other one here asks
    // another question of the nodes, or names no spine.
    Question { rule: "decides", name: "spine_step", texts: &["= of;", "= of,", "].of();"], scope: &Group::ALL },
    // The type a `match` or a statement that takes a value apart takes
    // what it waits on at is `Check::matched_type`, which reads an array
    // as the list of its cells: each other place asks the type of a
    // value that waits for another question, said beside it.
    Question { rule: "decides", name: "type_of_waiting", texts: &["type_of_waiting("], scope: &[Group::Rules, Group::Checker] },
    // A decider reads the hypotheses of its goal, never those of the
    // scope where the walk stands: what a part, a binder opened or a
    // branch of cases holds is in the goal alone.
    Question { rule: "decides", name: "hypotheses_in_scope", texts: &["hypotheses_in_scope("], scope: &[Group::Checker] },
    // The head of a goal is read by one reader, `Check::goal_read`: a
    // step of a value that waits is taken here only by a reader of another
    // question.
    Question { rule: "decides", name: "unfold", texts: &[".unfold("], scope: &[Group::Checker] },
    Question { rule: "decides", name: "opened_value", texts: &[".opened_value("], scope: &[Group::Rules] },
    // What the walk of a judgment asks of the facts, a part or a premise
    // of an instance, is asked by the walk and answered by one reader of
    // the facts it is given as data, the first that answers
    // (`Check::fact_answering`); a premise no fact answers the checker
    // owes, and searches as a part of the goal once the walk hands it
    // back (`FactRead::Owed`).
    Question { rule: "decides", name: "fact_asked", texts: &["FactAsked::"], scope: &[Group::Rules] },
    // Whether a type has one value is the walk of the judgment
    // `OneValue` alone (`Check::one_value_type`): the class once held a
    // second answer for tokens beside the walk of `convert.rs`, and the
    // two could part (unit 26b). Every reader asks the walk; only its
    // rules name the judgment.
    Question { rule: "decides", name: "judgment_one_value", texts: &["Judgment::OneValue"], scope: &[Group::Rules] },
    Question { rule: "decides", name: "fact_read_owed", texts: &["FactRead::Owed"], scope: &[Group::Checker] },
    // A member is paired with its block where a mention is resolved, or
    // where a declaration of the block names it: no caller holds a member
    // beside the block of another.
    Question { rule: "decides", name: "global", texts: &["Global {"], scope: &[Group::Rules] },
    Question { rule: "decides", name: "roles_get", texts: &[".roles.get("], scope: &[Group::Checker] },
    // A call of the member that plays a role is found by one finder,
    // which reads through bindings and reads a rigid call and one that
    // waits: three copies each read a part of that (unit 35). The others
    // that read the call of a neutral ask another question of it.
    Question { rule: "decides", name: "roles_called", texts: &["roles::called("], scope: &[Group::Checker] },
    // The tokens kept by the root of their address are read through the
    // class of that root, so a name bound in front to an address, as
    // `index` binds one, is read through its equation: four readers that
    // each took the root as written found no token kept under another
    // name for the same cell (unit 38).
    Question { rule: "decides", name: "unify_tokens_at", texts: &["unify::tokens_at("], scope: &[Group::Checker] },
    Question { rule: "decides", name: "addresses_root", texts: &["addresses::root("], scope: &[Group::Checker] },
    Question { rule: "decides", name: "plain", texts: &[".plain"], scope: &[Group::Rules] },
    Question { rule: "decides", name: "head_word_encoded", texts: &["<< 3 |"], scope: &[] },
    Question { rule: "decides", name: "head_count_decoded", texts: &[">> 3"], scope: &[] },
    Question { rule: "decides", name: "head_kind_decoded", texts: &["& 0b111"], scope: &[] },
    // What a mark at the head of a node is: phase 15 found a binder's
    // class read where `ghost function` stated a kind.
    Question { rule: "decides", name: "marked", texts: &[".marked()"], scope: &[Group::Checker] },
    Question { rule: "decides", name: "expression_marked", texts: &["Expression::Marked"], scope: &[Group::Checker] },
    // A part walked later is marked in one place, where a search answered
    // there finds its mark (`path_index.rs`, `later`).
    Question { rule: "decides", name: "check_later", texts: &["check.typing().later()"], scope: &[Group::Checker] },
    // A part the checker computes is walked apart: whoever walks it for
    // its value alone gives it up there (`computed_value`); any other
    // caller hands it to the statement that binds it.
    Question { rule: "decides", name: "typing_computed", texts: &["luminus_rules::Typing::computed("], scope: &[Group::Checker] },
    // A constant a part wrote is computed where the paths of the part
    // meet, the one standing that reads a branch it does not decide as
    // the path the constant was written on (LUS2034).
    Question { rule: "decides", name: "typing_met", texts: &["luminus_rules::Typing::met("], scope: &[Group::Checker] },
    Question { rule: "decides", name: "write_in_front", texts: &["write_in_front("], scope: &[Group::Checker] },
    // Whether a local is a constant of the definition in work is asked
    // of `Check::is_constant`, which follows a field a pattern took out
    // of one and a name bound to one: a rule that looked at the origin
    // alone took a `match` on such a name for one that runs.
    Question { rule: "decides", name: "origin_constant", texts: &["Origin::Constant"], scope: &[Group::Rules] },
    // A part meets the type expected of it in one place, which takes up
    // what the meeting woke before the part is read (`checked.rs`,
    // `checked`): a part left woken and not taken up is read open by the
    // next rule, as a `match` read a literal of its scrutinee.
    Question { rule: "decides", name: "checked", texts: &[".checked("], scope: &[Group::Checker] },
    Question { rule: "decides", name: "typing_resumed", texts: &["luminus_rules::Typing::resumed("], scope: &[Group::Checker] },
    // A statement is written in one place, its terms taken where its
    // sequence says it stands (`Check::statement_part`).
    Question { rule: "decides", name: "statements_push", texts: &[".statements.push("], scope: &[Group::Rules] },
    // A type found is compared with a type expected by `Check::checked`,
    // which waits where the run can wait. The checker compares by
    // hand only where it builds the waiting itself, or tries a fit it
    // gives up.
    Question { rule: "decides", name: "unify_fit", texts: &["unify::fit("], scope: &[Group::Checker] },
    // The rules call no one: a fit answers what it left blocked to its
    // asker (`Fitted`), which goes on from the pairs in one place.
    Question { rule: "decides", name: "fits", texts: &[".fits("], scope: &[Group::Checker] },
    // Which terms infer is the class of a term (`luminus_terms`,
    // `inferable.rs`): a position where the rules infer takes an
    // `Inferable`, which only the terms make, so a writer that holds a
    // term of the other class reads its class here and nowhere else, and
    // binds it with its type or refuses it. Eleven fixes had closed one
    // route at a time where a writer forgot to ask (LUS7001,
    // `FunctionUnexpected`, `TupleUnexpected`, `SequenceUnexpected`).
    Question { rule: "decides", name: "inferable", texts: &[".inferable("], scope: &Group::ALL },
    // The same question asked by the path of its method, which no place
    // asks.
    // The one way from a term that only checks to one that infers is the
    // sequence that binds it with its type, which one function writes
    // (`TermBuilder::bound_with_type`); these are who asks it to.
    Question { rule: "decides", name: "bound_with_type", texts: &[".bound_with_type("], scope: &Group::ALL },
    // That two values differ whatever is solved later is said in one
    // place, from what the reading that found it read: stuck where it
    // met an unknown not solved yet (`readings.rs`, `No`).
    Question { rule: "decides", name: "no_made", texts: &["No { made"], scope: &[Group::Rules] },
    // A goal asked quietly reads the hypotheses where the walk stands,
    // where none are given: a decider never asks one, since inside it a
    // question is a part of its goal (`Goal::part`), and the deciders of
    // contents and of judgments read the walk's scope where they asked
    // one (units 32 and 20). The two refuse where a question is in work,
    // and only these ask them.
    Question { rule: "decides", name: "quietly", texts: &["quietly("], scope: &[Group::Checker] },
    // The budgets of a search are one for the question in work, made by
    // the driver where it asks the outermost goal (`driver.rs`, `run`)
    // and spent through the goal (`budget`): three readers each answered
    // otherwise where none was made (unit 64).
    Question { rule: "decides", name: "question_budget", texts: &[".question_budget"], scope: &[Group::Checker] },
    // An attempt is a closure (`luminus_checker_state`, `checker.rs`, `attempt`): given up, only
    // what is `Leaves` leaves it, so no value it made is read after (unit
    // 28: three deciders answered a failure that held such values). The
    // checker opens one through the rules' brackets in that module alone;
    // a search that holds several open across a loop takes a stack that a
    // closure ends (`attempts`).
    Question { rule: "decides", name: "opens_attempt", texts: &["luminus_rules::attempt(", "luminus_rules::attempts("], scope: &[Group::Checker] },
    // A decider reads the hypotheses of its goal through the goal
    // (`Goal::facts_of_head`, `function_facts`, `hypotheses`), which reads
    // what a branch or a part holds before the scope: the lookups of the
    // scope take an `Own`, and only these make one (units 18, 20, 32 met
    // a decider that read the walk's scope).
    Question { rule: "decides", name: "in_own_scope", texts: &["in_own_scope("], scope: &[Group::Checker] },
    // What may leave an attempt given up is said for the state's types
    // and the rules' in one list, and beside each type of a layer above,
    // which the state cannot name: each place listed, each type one that
    // holds no value of the region.
    Question { rule: "decides", name: "leaves_for", texts: &["Leaves for "], scope: &[Group::Checker] },
    // What a path leaves is read where it meets another, and the rest of
    // the block is read under it; the names of moves reserved on the path
    // have no type until the moves are written, so each such reading
    // presses the claims on its path first (unit 26c).
    Question { rule: "decides", name: "meetings_pressed", texts: &["crate::meetings::meeting::pressed("], scope: &[Group::Checker] },
    // Whether a request left to the search is the search's is read from
    // the class of its type under its mark, never from the role it was
    // made with: the role is fixed before the type is known, and a value
    // stage handed a token builds it from nothing (unit 26c).
    Question { rule: "decides", name: "answered_by_search", texts: &["answered_by_search("], scope: &[Group::Checker] },
    // The stages that fill what a statement left open are run by one
    // driver (`stages.rs`, `stages`): the table of instances, a
    // hypothesis and the deciders each take a `ByStages`, which only it
    // makes. Each place that ran its own chain asked them in its own
    // order (units 25 and 25b).
    Question { rule: "decides", name: "by_stages", texts: &["ByStages(())"], scope: &[Group::Checker] },
    // A decided term is read in the block it is written into: the rules
    // and the instances its reading reads are those the block states. So
    // a node is built by the rule that read it, by the writer of a hole
    // the checker read in the block in work, and by quote, which reads
    // it again where it writes it (`decided_reads`). One that copied it
    // into another block read nothing there (unit 62).
    Question { rule: "decides", name: "builder_decided", texts: &["builder.decided("], scope: &Group::ALL },
    // A block that stood holds the rules' `Admitted`, which only the
    // rules make (`luminus_names`, `CheckedBlock`). That a statement
    // with no member stood, so that there is no block to admit, is what
    // the type cannot say: one place says it.
    Question { rule: "decides", name: "standing_stands_none", texts: &["Standing::Stands(None)"], scope: &Group::ALL },
    // A local function's signature is read once, where it is written, and
    // that one reading serves the function in the body and the member of
    // its own alike (`function.rs`, `Signature`), whatever its binder
    // types hold (unit 40).
    Question { rule: "decides", name: "functions_signature", texts: &["function::signature("], scope: &[Group::Checker] },
    Question { rule: "decides", name: "type_chooses_at_compile_time", texts: &["type_chooses_at_compile_time("], scope: &[Group::Checker] },
    // A search that spent its budget knows nothing of its goal: taken as
    // no answer, the run says what the program lacks where it only ran
    // out (unit 47: a cast said a fault of the compiler, a hole LUS2002).
    // Each place that takes it so says why no answer rests on it.
    Question { rule: "decides", name: "quietly_stopped", texts: &["Quietly::Stopped(_)"], scope: &[Group::Checker] },
    // A refusal taken whatever it holds is no answer, and a bound passed
    // in it is then read as one: a hole of `Valid` said its bytes were no
    // value where the check had run out of steps (unit 47). Each place
    // that takes every refusal alike takes out the bound first, or
    // hands the stop on.
    Question { rule: "decides", name: "stop_refusal", texts: &["Stop::Refusal(_)", "Ended::Refusal(_)"], scope: &[Group::Checker] },
    // A content is read where a step stands, which cannot wait for a
    // loop's head to be decided: the one reader keeps a part of the head
    // it meets (`heads.rs`, `where_it_stands`). A reader of its own read a
    // carried access's content as no constructor (unit 41), and two the
    // search added later did again (`sliced.rs`, `viewed.rs`), and a
    // `match` on an address (`tags.rs`) a third time.
    Question { rule: "decides", name: "check_content_value", texts: &["check.typing().content_value("], scope: &[Group::Checker] },
    // So is the cut of a content, by field and through `Divisible`, the
    // constructor a content holds or a shell keeps, and the constructor a
    // type leaves by its indices.
    Question { rule: "decides", name: "cut_pieces", texts: &[".cut_pieces("], scope: &[Group::Checker] },
    Question { rule: "decides", name: "divided_pieces", texts: &[".divided_pieces("], scope: &[Group::Checker] },
    Question { rule: "decides", name: "content_constructor", texts: &[".content_constructor("], scope: &[Group::Checker] },
    Question { rule: "decides", name: "kept_constructor", texts: &[".kept_constructor("], scope: &[Group::Checker] },
    // Whether a token is whole is read so too: the rules' answer
    // refuses with the unknown it waits on, and the one reader keeps a
    // part of a head it reaches. Read as it stood, a carried access's part
    // was "not whole" and every cut, mend and write of a whole cell after
    // it was LUS4019 (unit 41).
    Question { rule: "decides", name: "is_whole", texts: &[".is_whole("], scope: &[Group::Checker] },
    Question { rule: "decides", name: "check_alone", texts: &[".rules.converting().alone("], scope: &[Group::Checker] },
    // An entry `_` asks the checker for its binder as `= _` would: one
    // answer says which entries leave their binder out, for a call over
    // entries and over operands alike. The call of a loop read `_` as
    // written where every other call read it as left out, and a token
    // given `_` there waited for the end of its statement (unit 41,
    // `fill`). Each other reader of a `_` asks another question.
    Question { rule: "decides", name: "is_hole", texts: &[".is_hole()"], scope: &[Group::Checker] },
    // Who walks a `_` as the rule of its form, which names every form.
    Question { rule: "decides", name: "expression_hole", texts: &["Expression::Hole"], scope: &[Group::Checker] },
    // A comparison as it stands answers equal, apart, or what it waits on
    // (`luminus_rules`, `AsItStands`), and the checker reads it in one
    // place, the door of a loop's head, which keeps a part the answer
    // would rest on (`heads.rs`, `compared_where_it_stands`): read as a
    // yes or no it answered "no" where a part was not decided yet, and
    // four units chose a move by that "no" (34, 36, 47, 38).
    Question { rule: "decides", name: "compared_as_it_stands_asked", texts: &[".compared_as_it_stands_asked("], scope: &[Group::Checker] },
    Question { rule: "decides", name: "compared_levels_aside", texts: &[".compared_levels_aside("], scope: &[Group::Checker] },
    // The kind of a join point is the kind of the code where it stands,
    // which the rules' count says (`Here::kind`): three join
    // points chose it by the standing alone and made one that runs in a
    // tracked function, which a call there refused (LUS4021).
    // A value read by its shape (`luminus_rules`, `shape.rs`), where an
    // unknown at the head is one of the answers: a reader that sends what
    // it does not match to an `else` takes a part of a loop's head for
    // "none". So the checker reads a value by its shape through one
    // reader for each question (`shapes.rs`), told where it reads, and
    // the places below read every shape, name the unknown, or read a
    // term as written, before it is opened.
    Question { rule: "decides", name: "shape", texts: &[".shape("], scope: &[Group::Checker] },
    // Where a part not decided yet may count as differing: where a part
    // that differs opens, and where the reading of a goal keeps two
    // leaves apart, which proves less and chooses nothing.
    Question { rule: "decides", name: "converts_with_parts_open", texts: &[".converts_with_parts_open("], scope: &[Group::Checker] },
    // What a branch of a `match` binds after its fields is one answer,
    // the rule's (`luminus_rules`, `matching.rs`, `bound_equations`),
    // which the probe gives whoever writes a branch: two writers that
    // counted the hypotheses themselves wrote a proof the rule refused
    // (unit 38). A branch is written with its hypotheses by the rule, by
    // a writer that reads the probe, or by quote from what a branch
    // checked states.
    Question { rule: "decides", name: "branch_with", texts: &[".branch_with("], scope: &[Group::Rules] },
    Question { rule: "decides", name: "bound_equations", texts: &["bound_equations("], scope: &[Group::Rules] },
    // The logs a former declares are read by one reader, at a token's
    // arguments, and every meeting and the search take a log from it: a
    // second reader would read a log by the name of a former, or its
    // monoid's fields by another place.
    Question { rule: "decides", name: "stated_logs", texts: &["stated.logs"], scope: &[Group::Checker] },
    Question { rule: "waits", name: "stop_waits", texts: &["Stop::Waits"], scope: &[Group::Checker] },
    Question { rule: "waits", name: "refusal_stuck", texts: &["Refusal::Stuck"], scope: &[Group::Checker] },
    Question { rule: "waits", name: "escape_waits", texts: &["Escape::Waits"], scope: &[Group::Checker] },
    // A reader that answers past a wait where a later solution could
    // answer otherwise, and nothing checks it later: the way is gone
    // (`luminus_checker_state`, `waited.rs`), and its count is 0, so one
    // written again is refused.
    Question { rule: "waits", name: "answered_now", texts: &[".answered_now(", "Waited::answered_now("], scope: &[Group::Checker] },
    // A reader that answers by the order written (`waited.rs`): its mark
    // names the sentence of the text it answers by.
    Question { rule: "waits", name: "in_order_written", texts: &[".answered_in_order_written("], scope: &[Group::Checker] },
    // The wait variant of an enum of the checker that carries one of its
    // own (`waits.rs`, `keeps_wait`): each reader says by its mark
    // whether it keeps the wait, passes it up, or answers past it, and
    // why.
    Question {
        rule: "waits",
        name: "carried",
        texts: &[
            "Answer::Waits", "Unproved::Waits", "Outcome::Waits", "Opened::Waits",
            "Written::Waits", "Solving::Waits", "AtLast::Waits", "Down::Waits",
            "NotBelow::Waits", "Taken::Waits", "Answer::Deferred", "Found::Deferred",
        ],
        scope: &[Group::Checker],
    },
    Question { rule: "forces_wait", name: "statement_ends", texts: &["Boundary::statement_ends("], scope: &[Group::Checker] },
    Question { rule: "forces_wait", name: "definition_ends", texts: &["Boundary::definition_ends("], scope: &[Group::Checker] },
    Question { rule: "forces_wait", name: "paths_meet", texts: &["Boundary::paths_meet("], scope: &[Group::Checker] },
    Question { rule: "forces_wait", name: "decided_for_the_block", texts: &["decided_for_the_block("], scope: &[Group::Checker] },
    Question { rule: "forces_wait", name: "claim_read", texts: &["Boundary::claim_read("], scope: &[Group::Checker] },
    Question { rule: "as_it_stands", name: "", texts: &[".as_it_stands()", "Value::as_it_stands", ".without_a_wait()"], scope: &[Group::Rules, Group::Solvers, Group::Checker, Group::Run] },
];

/// Each place a question is asked that no mark excuses.
pub(crate) fn check(workspace: &Workspace, ledger: &mut Ledger) {
    for question in QUESTIONS {
        let module_marks =
            rules::rule(question.rule).is_some_and(|rule| rule.places.contains(&Place::Module));
        for (krate, file) in workspace.files() {
            if !question.scope.contains(&krate.group)
                && !ledger.opted_in(krate, file, &format!("{} {}", question.rule, question.name))
            {
                continue;
            }
            let mut asked = BTreeSet::new();
            for pattern in question.texts {
                for (at, _) in file.code.match_indices(pattern) {
                    if let Some(item) = text::standing_in(&file.items, at) {
                        asked.insert(item.line_start);
                    } else {
                        asked.insert(usize::MAX);
                    }
                }
            }
            for item in asked {
                let excused = item != usize::MAX
                    && ledger.excused(krate, file, item, question.rule, question.name);
                if excused
                    || (module_marks
                        && ledger.module_excused(krate, file, question.rule, question.name))
                {
                    continue;
                }
                let line = if item == usize::MAX {
                    0
                } else {
                    text::line_of(&file.code, item)
                };
                let head = if question.name.is_empty() {
                    question.rule.to_owned()
                } else {
                    format!("{} {}", question.rule, question.name)
                };
                ledger.refuse(
                    question.rule,
                    format!(
                        "{}:{line}: `{}` with no mark `tidy({head})` on the item",
                        file.name,
                        question.texts.join("`, `")
                    ),
                );
            }
        }
    }
}

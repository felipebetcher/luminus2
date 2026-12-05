//! What the structure of the compiler's code must keep, held by lists
//! that a scan of the sources is compared with.
//!
//! - Every walk that nests as what it reads nests goes through a guard
//!   (`Check::nested`, or `deeper` on a `GrowingStack`), so its depth is
//!   bounded by the bytes a check allows and not by the stack of a thread
//!   (`compiler/architecture.md`, Depth). `RECURSIONS` lists each function
//!   on a cycle of calls that passes no guard, with what bounds its
//!   depth. A recursion written without a guard fails here in the commit
//!   that writes it.
//! - One question is answered in one place (`CLAUDE.md`). `DECIDERS`
//!   lists the patterns that decide a question and each function that
//!   may match one, with why: the one that answers it, or another
//!   question of the same shape. A function that decides it again by
//!   hand fails here in the commit that writes it.
//! - A form of evidence holds no part its rule does not read
//!   (`luminus_rules`, `asked.rs`). The driver of a finished term of a finished
//!   term names every part of each form it reads in one pattern, so a
//!   part added to a form does not compile there until the driver hands
//!   it to a rule, and a form read only with `..` fails here in the
//!   commit that writes it.
//! - Every algorithm states its time and its space at the top of its
//!   module (`CLAUDE.md`, The cost follows what is written or read).
//!   `COSTLESS` lists each module that states none, with why it holds no
//!   algorithm. A module added with no cost fails here.
//! - No answer follows the order in which the library lists the
//!   constructors of a type the rules read by their place
//!   (`luminus_rules`, `enumerations.rs`): each table of them is checked
//!   at the role of its type, in its row of the role table
//!   (`luminus_names`, `role_table.rs`). A table added that no role
//!   checks fails here.
//! - No constructor is named by a bare number: its number is a type a
//!   literal cannot match, read and made only where `RAW_CONSTRUCTOR_NUMBERS`
//!   lists, and a list of the constructors of a type is not indexed by a
//!   literal. A rule reads one through the table of its role, by what a
//!   value says of itself, or as the one constructor of a type of one.
//! - A diagnostic names the one section of its rule (`language/errors.md`).
//!   A maker that writes a code of several sections, `Code::Name` as the
//!   first argument of `Diagnostic::new` or of `error`, names its section
//!   in the same expression (`found_by`, `error_found_by`). One that names
//!   none fails here in the commit that writes it, whether or not a
//!   program reaches it.
//! - The rules are layers (`compiler/architecture.md`, Who runs the
//!   rules), each a crate but the top: `luminus_work`,
//!   `luminus_conversion`, `luminus_count`, `luminus_typing`,
//!   `luminus_writer`, then `luminus_rules`. A crate's boundary keeps it
//!   from naming one above, and what a lower crate offers only the
//!   layers above is the trait of its layer (`<Layer>ForRules`), which
//!   `luminus_rules` does not re-export, so whoever drives the rules
//!   cannot name it. Code a driver may hand a function it can name is
//!   listed in `HANDED_CODE`.
//! - The layers of the checker and of the rules are one chain of
//!   dereference (`CHAIN`), on which a call takes the first method of its
//!   name it can see and passes over one private to another crate. A name
//!   is a method of one layer, or of one trait on several (as the parts
//!   of an attempt each layer says through `CheckerLayer` and
//!   `OwnFields`, or `CheckpointPart` and `Ends` in the rules), or of a
//!   trait each method of which is the layer's own of the same name
//!   (`MIRRORS`). A method named as another layer's fails here.
//! - A wait is no answer (`luminus_checker_state`, `checker.rs`, `Stop`).
//!   `WAITS` lists who may name a wait, `WAITING_ENUMS` the enums that
//!   keep one of their own, `BOUNDARIES` who may force one, and
//!   `DROPPED_ERRORS` who may drop the error of a result in the checker
//!   whole, each with why. A reader added that names, keeps, forces or
//!   drops a wait fails here in the commit that writes it.
//!   `AS_IT_STANDS` lists who reads the head of a value as it stands,
//!   where a rule asks it of `Settled`, which passes the wait up.
//! - The checker reads the reduced form of the source and never the
//!   syntax tree (`READ_THE_REDUCED_FORM`), and where a part was written,
//!   its origin, is read by what reports: `luminus_checker_report`, and
//!   each other reader listed with why (`ORIGIN_READERS`).
//! - A limit only refuses (`CLAUDE.md`). `CONSTANTS` lists each integer
//!   constant of the sources, with whether it is a bound and what it
//!   refuses, or why it changes no answer. A constant that would stand
//!   for a bound fails here until it is said which.
//!
//! The scan works by name within a file: a function is a `fn` and the
//! braces of its body, a method one inside an `impl`. A call is its name
//! followed by `(`: bare, of a free function; on `self` or `Self`, of a
//! method; and in the rules, on the `check` or the `state` a closure of
//! a rule is given, of a method. A call inside the parentheses of
//! `nested(` or `deeper(` is guarded. So a
//! cycle through a function of another file, or through a closure kept
//! and called later, is not seen. Comments, strings and character
//! literals are skipped.
//!
//! Time: O(the bytes of the sources).

use luminus_structures::Map;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// The crates of the rules, lowest first.
const RULES: &[&str] = &[
    "luminus_work/src/",
    "luminus_conversion/src/",
    "luminus_count/src/",
    "luminus_typing/src/",
    "luminus_writer/src/",
    "luminus_rules/src/",
];

/// Each function on a cycle of calls that passes no guard, by the crate
/// and the file, and what bounds the depth of the recursion.
const RECURSIONS: &[(&str, &str)] = &[
    (
        "luminus_typing/src/holds.rs holding_taken_at",
        "one level for each walk that waited inside a walk that waited, whose part held what the \
         part of the inner walk holds: what a part holds is taken through the holdings of the \
         unknowns it holds, each given before it, the nesting of the source",
    ),
    (
        "luminus_typing/src/holds.rs pending_resolved",
        "one level for each walk that waited inside a walk that waited, whose part held what the \
         part of the inner walk holds: what a part holds is taken through the holdings of the \
         unknowns it holds, each given before it, the nesting of the source",
    ),
    (
        "luminus_typing/src/holds.rs pending_taken",
        "one level for each walk that waited inside a walk that waited, whose part held what the \
         part of the inner walk holds: what a part holds is taken through the holdings of the \
         unknowns it holds, each given before it, the nesting of the source",
    ),
    (
        "luminus_checker_tokens/src/divided.rs mended_through",
        "one level for each field of a record held in place in a cell, mended through an \
         instance of `Divisible` from the token at each field: the nesting of the cell type \
         as written",
    ),
    (
        "luminus_checker_tokens/src/divided.rs piece_of",
        "one level for each field of a record held in place in a cell, mended through an \
         instance of `Divisible` from the token at each field: the nesting of the cell type \
         as written",
    ),
    (
        "luminus_checker_tokens/src/mend.rs mended_at",
        "one level for each field of a record held in place in a cell, mended from the \
         pieces of its cut: the nesting of the cell type as written",
    ),
    (
        "luminus_checker_tokens/src/mend.rs piece_at",
        "one level for each field of a record held in place in a cell, mended from the \
         pieces of its cut: the nesting of the cell type as written",
    ),
    (
        "luminus_cli/src/parallel.rs serve",
        "no nesting: a thread spawns the next thread of the queue, which serves on a stack \
         of its own, and no more threads are started than the budget of the process holds",
    ),
    (
        "luminus_cli/src/parallel.rs start",
        "no nesting: a thread of `in_parallel` spawns the next, which serves on a stack of \
         its own, and no more threads are started than the budget of the process holds",
    ),
    (
        "luminus_cli/src/sources.rs collect",
        "one level for each folder of a path, which the file system bounds by the \
         length of a path",
    ),
    (
        "luminus_diagnostics/src/json.rs value_json",
        "two levels: a value of a message is a list of texts at most",
    ),
    (
        "luminus_conversion/src/convert.rs compare",
        "two levels: a comparison tried as written runs the machine again, and as written no comparison is tried nor an equality read by its rows (`compare_waiting`, `compare_heads`), so a run begins inside a run once",
    ),
    (
        "luminus_conversion/src/convert.rs compare_equalities",
        "two levels: a comparison tried as written runs the machine again, and as written no comparison is tried nor an equality read by its rows (`compare_waiting`, `compare_heads`), so a run begins inside a run once",
    ),
    (
        "luminus_conversion/src/convert.rs compare_heads",
        "two levels: a comparison tried as written runs the machine again, and as written no comparison is tried nor an equality read by its rows (`compare_waiting`, `compare_heads`), so a run begins inside a run once",
    ),
    (
        "luminus_conversion/src/convert.rs compare_towards",
        "two levels: a comparison tried as written runs the machine again, and as written no comparison is tried nor an equality read by its rows (`compare_waiting`, `compare_heads`), so a run begins inside a run once",
    ),
    (
        "luminus_conversion/src/convert.rs compare_waiting",
        "two levels: a comparison tried as written runs the machine again, and as written no comparison is tried nor an equality read by its rows (`compare_waiting`, `compare_heads`), so a run begins inside a run once",
    ),
    (
        "luminus_conversion/src/convert.rs equalities_rows",
        "two levels: a comparison tried as written runs the machine again, and as written no comparison is tried nor an equality read by its rows (`compare_waiting`, `compare_heads`), so a run begins inside a run once",
    ),
    (
        "luminus_conversion/src/convert.rs machine",
        "two levels: a comparison tried as written runs the machine again, and as written no comparison is tried nor an equality read by its rows (`compare_waiting`, `compare_heads`), so a run begins inside a run once",
    ),
    (
        "luminus_conversion/src/convert.rs resume",
        "two levels: a comparison tried as written runs the machine again, and as written no comparison is tried nor an equality read by its rows (`compare_waiting`, `compare_heads`), so a run begins inside a run once",
    ),
    (
        "luminus_conversion/src/convert.rs run",
        "two levels: a comparison tried as written runs the machine again, and as written no comparison is tried nor an equality read by its rows (`compare_waiting`, `compare_heads`), so a run begins inside a run once",
    ),
    (
        "luminus_conversion/src/convert.rs turn",
        "two levels: a comparison tried as written runs the machine again, and as written no comparison is tried nor an equality read by its rows (`compare_waiting`, `compare_heads`), so a run begins inside a run once",
    ),
    (
        "luminus_conversion/src/convert.rs turn_steps",
        "two levels: a comparison tried as written runs the machine again, and as written no comparison is tried nor an equality read by its rows (`compare_waiting`, `compare_heads`), so a run begins inside a run once",
    ),
    (
        "luminus_conversion/src/convert.rs equalities_by_rows",
        "two levels: the sides of two equalities are compared first where no row is in work, and again from the rows only where one is, so the sides begin again from the rows once",
    ),
    (
        "luminus_conversion/src/convert.rs sides_begin",
        "two levels: the sides of two equalities are compared first where no row is in work, and again from the rows only where one is, so the sides begin again from the rows once",
    ),
    (
        "luminus_conversion/src/convert.rs sides_next",
        "two levels: the sides of two equalities are compared first where no row is in work, and again from the rows only where one is, so the sides begin again from the rows once",
    ),
    (
        "luminus_structures/src/persistent.rs inserted",
        "one level for each five bits of a hash of 64, and one split at each",
    ),
];

/// The patterns that decide a question, the crates they are looked for
/// in, and each function that may match one, with why: the one that
/// answers the question, or another question it asks of the same
/// shape.
type Decider = (
    &'static str,
    &'static str,
    &'static [(&'static str, &'static str)],
);

const DECIDERS: &[Decider] = &[
    // What a position is has one answer, which the rules make as they
    // enter it and everyone reads (`luminus_count`, `here.rs`, `Here`).
    // Fifteen places once read it each their own way: the class of a
    // binding, whether a statement stood in front, a flag read for
    // "erased", "nothing runs" and "counts nothing" alike; a left-out
    // binder that runs was refused where its class was known at the call
    // and accepted where unification found it. The state below `Here` is
    // private to its module, and only the count asks it.
    (
        "positions.here(",
        "luminus_",
        &[
            (
                "luminus_count/src/log.rs method position_here",
                "the one answer to what the position the walk stands at is",
            ),
            (
                "luminus_count/src/replay.rs method here",
                "the same answer where the replay stands, made from the log by the same calls",
            ),
        ],
    ),
    // A value found where the program asks one, for a `_` or a binder
    // left out, is refused by the rules (`Obligation::Found`); the checker
    // proposes and says nothing of where it stands.
    (
        "Code::HoleInRuntimePosition",
        "luminus_checker",
        &[(
            "luminus_checker_report/src/usage.rs free code",
            "the code of the rules' refusal of a `_` where a value runs",
        )],
    ),
    (
        "FaultKind::LeftOutWhereItRuns",
        "luminus_",
        &[
            (
                "luminus_count/src/log.rs method judge",
                "the rules' refusal of a binder that runs, found",
            ),
            ("luminus_checker_report/src/usage.rs free code", "its code"),
            (
                "luminus_checker_report/src/usage.rs free section",
                "its section",
            ),
            (
                "luminus_checker_report/src/usage.rs free text",
                "its message",
            ),
            (
                "luminus_checker_report/src/usage.rs free note",
                "a match that names every fault, asking what its other place says",
            ),
            (
                "luminus_checker_report/src/usage.rs free report",
                "a match that names every fault, asking which a mark does not fit and which fix writes `ghost` in place of `tracked`",
            ),
        ],
    ),
    // A call that is no term where nothing runs is the rules' (rule 6):
    // the checker leaves it in place there, and says only that it has no
    // statement to bind a part into, after the rules' answer.
    (
        "Code::CallIsNoTerm",
        "luminus_checker",
        &[
            (
                "luminus_checker_report/src/usage.rs free code",
                "the code of the rules' refusals where nothing runs",
            ),
            (
                "luminus_checker/src/front.rs free no_statement_takes",
                "a part no statement takes, where the rules say nothing runs",
            ),
            (
                "luminus_checker/src/definition.rs free block_end_said",
                "a call that leaned on a member the end of the block found an action (`BlockEnd::leaned`)",
            ),
        ],
    ),
    // Whether a content is full where nothing runs is asked of the stages,
    // as the binder `full` of a read asks it where code runs
    // (`cells.rs`, `full_value`): a content written `.Uninitialized` holds
    // no value, and any other is full where `Full` of it is shown.
    (
        "Code::ReadOfCellNotFull",
        "luminus_checker",
        &[
            (
                "luminus_checker_search/src/contents.rs free not_full",
                "the decider of `Full`, the one answer",
            ),
            (
                "luminus_checker/src/cells.rs free read",
                "a cell written `.Uninitialized`, read",
            ),
            (
                "luminus_checker/src/cells.rs free content_field",
                "a cell written `.Uninitialized`, a field read",
            ),
            (
                "luminus_checker/src/tags.rs free in_cell",
                "a cell written `.Uninitialized`, its tag read",
            ),
            (
                "luminus_checker_tokens/src/mend.rs free no_record",
                "a record mended whole where a field in the program holds no value: emptied since \
                 the cut, not given where the shell's content is `.Uninitialized`, or empty where \
                 the content asked holds a value in it",
            ),
            (
                "luminus_checker_report/src/usage.rs free code",
                "the code of the rules' refusal of a value not in hand",
            ),
        ],
    ),
    // Whether two values of a `type` are one by their constructors or by
    // a relation is read in one place (`values_of.rs`): unification took
    // two classes of a quotient apart because each rule that takes
    // values apart asked it, or forgot to, by hand.
    (
        "Known::Quotient",
        "luminus_",
        &[
            (
                "luminus_conversion/src/values_of.rs method values_of",
                "the one answer: how two values of a `type` are one",
            ),
            (
                "luminus_names/src/role_table.rs the module",
                "the row of the role a declaration states, written into its block",
            ),
            (
                "luminus_rules/src/known.rs method known_holds",
                "whether the declaration that states the role has its shape",
            ),
            (
                "luminus_terms/src/bytes.rs method known",
                "the role read back from the bytes of a block",
            ),
            (
                "luminus_conversion/src/addresses.rs method address_step",
                "a match that names every role, asking which is a step of an address",
            ),
            (
                "luminus_terms/src/form.rs method of",
                "a match that names every role, asking which judgment one is",
            ),
        ],
    ),
    // A step of a rule that compares reads the bottom of a spine through
    // the one walk (`luminus_rules`, `spine.rs`): a step that walked its
    // own saw a call under a `match` as none (units 30 and 43). A walk
    // steps down a spine by `= of` or `].of()`, and each other one here asks
    // another question of the nodes, or names no spine.
    (
        "= of;",
        "luminus_",
        &[
            (
                "luminus_conversion/src/spine.rs method spine",
                "the one walk of a spine for the steps of a rule that compares",
            ),
            (
                "luminus_typing/src/termination.rs method made_of",
                "the variable a piece is made of, the head of its spine",
            ),
            (
                "luminus_count/src/replay/compiled.rs method waits_on_constant",
                "whether the head of a value a copy computes is a constant",
            ),
            (
                "luminus_conversion/src/computation.rs method head_call",
                "the first call on the way whose head has a rule of computation",
            ),
            (
                "luminus_conversion/src/reading.rs method stated_law",
                "a binding of a fraction type, no spine",
            ),
            (
                "luminus_conversion/src/reading.rs method stated_fraction_function",
                "a binding of a fraction type, no spine",
            ),
            (
                "luminus_typing/src/cells.rs method frame_of_record",
                "a binding of a record type, no spine",
            ),
            (
                "luminus_conversion/src/addresses.rs method allocation",
                "the root of an address below its steps, each read by `address_step`, no spine",
            ),
        ],
    ),
    (
        "= of,",
        "luminus_",
        &[
            (
                "luminus_values/src/value.rs method path_of",
                "the one answer: a variable under projections alone, the value a match on an address refines",
            ),
            (
                "luminus_count/src/action.rs method field_held_ghost",
                "whether a field on the way is held ghost, at each node",
            ),
            (
                "luminus_count/src/constant.rs method fields_of_address",
                "whether every elimination on the way is the address of a field",
            ),
            (
                "luminus_count/src/constant.rs method lowest_branch",
                "the subject of the lowest `match` on the way, for what stops a constant",
            ),
            (
                "luminus_conversion/src/convert.rs method is_call",
                "whether the head is a call, for which side opens first",
            ),
            (
                "luminus_checker_asking/src/unify.rs free spine",
                "the runs of arguments an unknown is applied to, for its solution",
            ),
        ],
    ),
    (
        "].of();",
        "luminus_",
        &[(
            "luminus_conversion/src/convert.rs method type_of_waiting",
            "the type each node of a waiting value is taken at",
        )],
    ),
    // The type a `match` or a statement that takes a value apart takes
    // what it waits on at is `Check::matched_type`, which reads an array
    // as the list of its cells: each other place asks the type of a
    // value that waits for another question, said beside it.
    (
        "type_of_waiting(",
        "luminus_rules/|luminus_work/|luminus_conversion/|luminus_count/|luminus_typing/|luminus_writer/|luminus_values/",
        &[
            (
                "luminus_conversion/src/convert.rs the module",
                "its definition",
            ),
            (
                "luminus_conversion/src/convert.rs method matched_type",
                "the one answer: the type a match takes what it waits on at",
            ),
            (
                "luminus_conversion/src/convert.rs method record_of",
                "the record a projection reads its field through",
            ),
            (
                "luminus_conversion/src/convert.rs method waits_at_one_value",
                "whether the type of a value that waits has one value, which conversion and an occurrence ask alike",
            ),
            (
                "luminus_conversion/src/atom_keys.rs method waited_kind",
                "what the value a `match` waits on is to its key, by its type",
            ),
            (
                "luminus_conversion/src/class.rs method selected_class",
                "the sort of a type that waits",
            ),
            (
                "luminus_conversion/src/judgment.rs method waiting",
                "the sort of a type that waits",
            ),
            (
                "luminus_conversion/src/known.rs method instances_at_field",
                "the record a projection is of, and each other field of it, for the instance at a field",
            ),
            (
                "luminus_conversion/src/known.rs method fractional_at_field",
                "the type of a projection, for its part, and of the field that is its instance",
            ),
            (
                "luminus_rules/src/copies.rs method copy_call",
                "the type of a callee, for the telescope of its call",
            ),
            (
                "luminus_count/src/log.rs method in_hand_value",
                "the type of what a projection reads a field of",
            ),
            (
                "luminus_conversion/src/calls.rs method outer_result",
                "the type of a record whose field an address names",
            ),
            (
                "luminus_typing/src/writes.rs method type_of_value",
                "the type of a value a proposer applies or fits to a binder",
            ),
        ],
    ),
    (
        "type_of_waiting(",
        "luminus_checker",
        &[
            (
                "luminus_checker_search/src/contents.rs free filled_cells",
                "the array type of cells in hand, which `held` is at",
            ),
            (
                "luminus_checker_search/src/contents.rs free length_step",
                "the array type of a list whose length is read",
            ),
            (
                "luminus_checker_search/src/decided.rs free typed_atoms",
                "the type an atom of the arithmetic is interned at",
            ),
            (
                "luminus_checker_search/src/equality.rs free field_node",
                "the record type a projection reads",
            ),
            (
                "luminus_checker_search/src/equality.rs free of_atoms",
                "the type of an atom of the closure",
            ),
            (
                "luminus_checker_search/src/token_facts.rs free fact_of",
                "the type of a fact a look gives, a field of the call it writes",
            ),
            (
                "luminus_checker_tokens/src/frozen.rs free thawed",
                "the type of a fact found",
            ),
            (
                "luminus_checker_asking/src/token_requests.rs free read",
                "the type of a function called",
            ),
            (
                "luminus_checker_tokens/src/stages.rs free token",
                "the type of a token found",
            ),
            (
                "luminus_checker_tokens/src/stages.rs free fixed_by",
                "the type of a token found as it stands, which fixes what a request whose moves have a place leaves open",
            ),
            (
                "luminus_checker_search/src/valid.rs free digit_of_scope",
                "the type of a number of the scope a tag byte holds",
            ),
            (
                "luminus_checker_asking/src/views.rs free range_of",
                "the type a view reads a value of",
            ),
        ],
    ),
    // A decider reads the hypotheses of its goal, never those of the
    // scope where the walk stands: what a part, a binder opened or a
    // branch of cases holds is in the goal alone.
    (
        "hypotheses_in_scope(",
        "luminus_checker",
        &[
            (
                "luminus_checker_asking/src/unify.rs the module",
                "its definition",
            ),
            (
                "luminus_checker_search/src/deciders.rs method scope",
                "the one answer: the hypotheses of a goal asked where its hole stands",
            ),
        ],
    ),
    // The head of a goal is read by one reader, `Check::goal_read`: a
    // step of a value that waits is taken here only by a reader of another
    // question.
    (
        ".unfold(",
        "luminus_checker",
        &[
            (
                "luminus_checker_search/src/equality.rs free computed",
                "a value computed a call at a time, to the last call it is stuck at: no goal",
            ),
            (
                "luminus_checker_search/src/decisions.rs free field_member",
                "the value of an instance opened to its record: no goal",
            ),
            (
                "luminus_checker_search/src/decisions.rs free head_member",
                "the member a value calls: no goal",
            ),
        ],
    ),
    (
        ".opened_value(",
        "luminus_rules/src/|luminus_work/src/|luminus_conversion/src/|luminus_count/src/|luminus_typing/src/|luminus_writer/src/",
        &[
            (
                "luminus_conversion/src/goals.rs method goal_read",
                "the one reader of a goal's head, a step at a time",
            ),
            (
                "luminus_conversion/src/convert.rs method compare_waiting",
                "a side of a comparison opened: conversion's own step",
            ),
            (
                "luminus_conversion/src/convert.rs method opened_side",
                "a side of a comparison opened: conversion's own step",
            ),
            (
                "luminus_conversion/src/atom_keys.rs method opened_for_key",
                "a value opened as conversion opens it, for its key",
            ),
            (
                "luminus_conversion/src/computation.rs method match_node",
                "a value matched against the left side of a rule of computation",
            ),
            (
                "luminus_conversion/src/equation.rs method number_side",
                "a side of an equation read as a number",
            ),
            (
                "luminus_conversion/src/reading.rs method fraction_order",
                "an operand of an order of a fraction type read as a number",
            ),
            (
                "luminus_conversion/src/reading.rs method fraction_variables",
                "a value read as a variable of a fraction type",
            ),
            (
                "luminus_conversion/src/reading.rs method read_number_once",
                "a value read as a number",
            ),
        ],
    ),
    // What the walk of a judgment asks of the facts, a part or a premise
    // of an instance, is asked by the walk and answered by one reader of
    // the facts it is given as data, the first that answers
    // (`Check::fact_answering`); a premise no fact answers the checker
    // owes, and searches as a part of the goal once the walk hands it
    // back (`FactRead::Owed`).
    (
        "FactAsked::",
        "luminus_rules/|luminus_work/|luminus_conversion/|luminus_count/|luminus_typing/|luminus_writer/|luminus_values/",
        &[
            (
                "luminus_conversion/src/judgment.rs method fact_answering",
                "the one reader of facts, of whoever gives them: the first that answers",
            ),
            (
                "luminus_conversion/src/judgment.rs method leaf",
                "the walk asks a part",
            ),
            (
                "luminus_conversion/src/judgment.rs method premise",
                "the walk asks a premise of an instance",
            ),
            (
                "luminus_conversion/src/judgment.rs method bound_of_part",
                "the walk of a `depth` asks a part nothing computes",
            ),
        ],
    ),
    // Whether a type has one value is the walk of the judgment
    // `OneValue` alone (`Check::one_value_type`): the class once held a
    // second answer for tokens beside the walk of `convert.rs`, and the
    // two could part (unit 26b). Every reader asks the walk; only its
    // rules name the judgment.
    (
        "Judgment::OneValue",
        "luminus_rules/|luminus_work/|luminus_conversion/|luminus_count/|luminus_typing/|luminus_writer/|luminus_values/",
        &[
            (
                "luminus_conversion/src/judgment.rs method one_value_walk",
                "the one answer, with no fact, which conversion and the mend ask",
            ),
            (
                "luminus_conversion/src/judgment.rs method leaf",
                "the walk at a sort and a function type",
            ),
            (
                "luminus_conversion/src/judgment.rs method enters",
                "the walk enters the fields of a record and the result of a function type",
            ),
            (
                "luminus_conversion/src/judgment.rs method cycle",
                "a record met again in its own fields has no value",
            ),
            (
                "luminus_conversion/src/judgment.rs method waiting",
                "the walk at a type that waits, by its sort",
            ),
            (
                "luminus_conversion/src/judgment.rs method former",
                "the walk at a `type`, one value only where it is a record",
            ),
            (
                "luminus_conversion/src/judgment.rs method part",
                "a match that names every judgment: each walks the type of a part, but where the part is erased",
            ),
            (
                "luminus_conversion/src/judgment.rs method definition_agrees",
                "a match that names every judgment: only `Plain` and `NoSize` stand for a definition the rules compute",
            ),
            (
                "luminus_conversion/src/judgment.rs method constructors_read",
                "a match that names every judgment: which read the constructors of a `type`",
            ),
            (
                "luminus_conversion/src/known.rs method instance_premises",
                "a match that names every judgment: which an instance states premises for",
            ),
            (
                "luminus_rules/src/known.rs method is_instance",
                "a match that names every judgment: which an instance leaves a part out of",
            ),
        ],
    ),
    (
        "FactRead::Owed",
        "luminus_checker",
        &[(
            "luminus_checker_search/src/judgment.rs free judged",
            "a premise the walk owes, searched as a part of the goal (`Goal::named_part`)",
        )],
    ),
    // A member is paired with its block where a mention is resolved, or
    // where a declaration of the block names it: no caller holds a member
    // beside the block of another.
    (
        "Global {",
        "luminus_rules/|luminus_work/|luminus_conversion/|luminus_count/|luminus_typing/|luminus_writer/|luminus_values/",
        &[
            (
                "luminus_values/src/evaluate.rs method resolve_in",
                "the member a target of a block names",
            ),
            (
                "luminus_values/src/numbers.rs method companion",
                "the member a known name names in its own block",
            ),
            (
                "luminus_values/src/evaluate.rs method constructor_globals",
                "the constructors a former's declaration names",
            ),
            (
                "luminus_values/src/evaluate.rs method former_of",
                "the former a constructor's declaration names",
            ),
            (
                "luminus_values/src/value.rs method constructor_mentions",
                "the constructors a former's declaration names, at its reading",
            ),
            (
                "luminus_values/src/value.rs method constructor_mention",
                "the constructor a former's declaration names, at its reading",
            ),
            (
                "luminus_values/src/value.rs method former_mention",
                "the former a constructor's declaration names, at its reading",
            ),
            (
                "luminus_values/src/evaluate.rs the module",
                "the result type of a function, no member paired",
            ),
            (
                "luminus_values/src/value.rs the module",
                "the type itself and the result type of a function",
            ),
        ],
    ),
    (
        ".roles.get(",
        "luminus_checker|luminus_names/",
        &[(
            "luminus_names/src/outside.rs free role",
            "the one lookup of a role: the file's own, then the module of roles the run's table \
             names, which the checker asks and whoever verifies a record of it",
        )],
    ),
    // A call of the member that plays a role is found by one finder,
    // which reads through bindings and reads a rigid call and one that
    // waits: three copies each read a part of that (unit 35). The others
    // that read the call of a neutral ask another question of it.
    (
        "roles::called(",
        "luminus_checker",
        &[
            (
                "luminus_checker_state/src/roles.rs free played_call",
                "the one finder of a call of the member that plays a role",
            ),
            (
                "luminus_checker_asking/src/shapes.rs free member_called",
                "the member a value is a call of at its weak head, rigid or waiting",
            ),
            (
                "luminus_checker_asking/src/token_requests.rs free called",
                "the definition a token type that waits on a `match` is a call of as it stands, the key of its request",
            ),
            (
                "luminus_checker_asking/src/unify.rs free side_of",
                "the head a side of an equation is kept under, whatever member it is",
            ),
            (
                "luminus_checker_search/src/valid.rs free in_hand_read",
                "the arguments of a call a value reads, for the locals in hand \
                 among them: no goal",
            ),
        ],
    ),
    // The tokens kept by the root of their address are read through the
    // class of that root, so a name bound in front to an address, as
    // `index` binds one, is read through its equation: four readers that
    // each took the root as written found no token kept under another
    // name for the same cell (unit 38).
    (
        "unify::tokens_at(",
        "luminus_checker",
        &[
            (
                "luminus_checker_search/src/token_facts.rs free at_address",
                "the accesses a fact of tokens is stated of, at an address as it stands: \
                 owed to read through `tokens::at_address`",
            ),
            (
                "luminus_checker_tokens/src/request.rs free of_class",
                "the one reader of the tokens kept by root: those of every root of the class",
            ),
        ],
    ),
    (
        "addresses::root(",
        "luminus_checker",
        &[
            (
                "luminus_checker_search/src/token_facts.rs free at_address",
                "the key of the accesses a fact of tokens is stated of: owed to read through \
                 `tokens::at_address`",
            ),
            (
                "luminus_checker_tokens/src/address.rs free at_address",
                "the key of the class of the tokens at an address, each then compared by the \
                 relation of two addresses",
            ),
        ],
    ),
    (
        ".plain",
        "luminus_rules/|luminus_work/|luminus_conversion/|luminus_count/|luminus_typing/|luminus_writer/|luminus_values/",
        &[
            (
                "luminus_values/src/value.rs method neutral",
                "where the bit is made",
            ),
            (
                "luminus_values/src/value.rs method plain",
                "the bit read, by whoever asks one of the places listed",
            ),
            (
                "luminus_values/src/value.rs method piece_of",
                "the one answer: a projection or an application of a variable",
            ),
            (
                "luminus_conversion/src/convert.rs method single",
                "a call or a field of a proof is a proof",
            ),
            (
                "luminus_conversion/src/proposition.rs method case_step",
                "a neutral that holds no case has no case to take by its indices",
            ),
            (
                "luminus_values/src/evaluate.rs method waits_on_its_head",
                "a spine of calls and projections on a variable opens by no rule",
            ),
            (
                "luminus_writer/src/rule_stands.rs method pattern_at",
                "a definition waits on a match on its parameter",
            ),
        ],
    ),
    (
        "<< 3 |",
        "luminus_terms/",
        &[(
            "luminus_terms/src/store.rs free head_word",
            "the one encoder of a head word",
        )],
    ),
    (
        ">> 3",
        "luminus_terms/",
        &[(
            "luminus_terms/src/store.rs free head_count",
            "the one decoder of the count of a head word",
        )],
    ),
    (
        "& 0b111",
        "luminus_terms/",
        &[
            (
                "luminus_terms/src/store.rs free head_kind",
                "the one decoder of the kind of a head word",
            ),
            (
                "luminus_terms/src/form.rs method of",
                "the one decoder of the polarity of a binder of a declared former",
            ),
        ],
    ),
    // What a mark at the head of a node is: phase 15 found a binder's
    // class read where `ghost function` stated a kind.
    (
        ".marked()",
        "luminus_checker|luminus_names/",
        &[
            (
                "luminus_names/src/marks.rs free marking",
                "the one reader of what the prefixes at the head of a node say",
            ),
            (
                "luminus_checker_asking/src/function_drivers.rs free argument_holes",
                "walks under the prefixes to the calls there, and reads none",
            ),
        ],
    ),
    (
        "Expression::Marked",
        "luminus_checker|luminus_names/",
        &[
            (
                "luminus_checker/src/expression.rs free infer_form",
                "sends a marked node to `marking`",
            ),
            (
                "luminus_checker/src/expression.rs free infer_other",
                "sends a marked node to `marking`",
            ),
            (
                "luminus_checker/src/expression.rs free check_form",
                "sends a marked node to `marking`",
            ),
            (
                "luminus_names/src/blocks.rs free walk_with",
                "the walk of what a statement mentions, which reads no mark",
            ),
        ],
    ),
    // A part walked later is marked through the search's index, which
    // keeps the `match`es open there for a search answered there.
    (
        "check.later()",
        "luminus_checker",
        &[(
            "luminus_checker_state/src/path_index.rs free later",
            "the one mark, which the index reads the log at",
        )],
    ),
    // A part the checker computes is walked apart: whoever walks it for
    // its value alone gives it up there (`computed_value`); any other
    // caller hands it to the statement that binds it.
    (
        "luminus_rules::Typing::computed(",
        "luminus_checker",
        &[
            (
                "luminus_checker_state/src/layer.rs free computed_value",
                "the value of a part the checker computes, the part given up once read",
            ),
            (
                "luminus_checker/src/expression.rs free computed",
                "`constant e` where code runs, bound in front of its statement",
            ),
            (
                "luminus_checker/src/places.rs free element_address",
                "the address of a cell of an array where code runs, bound in front as a \
                 constant",
            ),
        ],
    ),
    // A constant a part wrote is computed where the paths of the part
    // meet, the one standing that reads a branch it does not decide as
    // the path the constant was written on (LUS2034).
    (
        "luminus_rules::Typing::met(",
        "luminus_checker",
        &[(
            "luminus_checker/src/writes.rs free writing_part",
            "a constant a part writes, bound in front of its statement where its paths meet",
        )],
    ),
    (
        "write_in_front(",
        "luminus_checker",
        &[
            (
                "luminus_checker_tokens/src/in_front.rs free opened_local",
                "a local opened in front into names for its fields: a call bound in front, the \
                 tokens it gives back into scope, and a record on the path a `match` reads, of \
                 the program or of the search, so that the path is refined as it stands; and the \
                 statement reserved for the moves of a request that waits",
            ),
            (
                "luminus_checker_tokens/src/moves.rs free moved_through",
                "a move of the search through an instance: the instance, then the call of its \
                 field, each a statement in front walked where the statement in work began",
            ),
            (
                "luminus_checker_tokens/src/cases.rs free written_in_front",
                "the `match` the search writes where an address waits on one: the tokens each \
                 case found, bound in front and opened as a call's are",
            ),
            (
                "luminus_checker_tokens/src/mend.rs free built_in_front",
                "the token of a `tracked` field the mend builds where no candidate answers, a \
                 statement in front with every entry left out, as a request is built",
            ),
            (
                "luminus_checker_tokens/src/lib.rs free refuted_in_front",
                "the contradiction that answered a request, a statement of `Empty` bound in front \
                 so that what follows reads it in one lookup",
            ),
            (
                "luminus_checker_tokens/src/in_front.rs free named_ghost",
                "an operator in tracked code, the call of its operation the value of a statement \
                 written `ghost` in front, walked where the statement in work began; and the \
                 proof a cast reads, written out, bound so before the cast's statement begins",
            ),
            (
                "luminus_checker_tokens/src/divided.rs free cut_through",
                "the cut of a token through its former's instance of `Divisible`, a move of the \
                 search written in front as any move is",
            ),
            (
                "luminus_checker_tokens/src/divided.rs free mended_through",
                "the mend of a token through its former's instance of `Divisible`, a move of the \
                 search written in front as any move is",
            ),
            (
                "luminus_checker_tokens/src/address.rs free opened",
                "a content that is no constructor opened before its access is cut by field: what \
                 the proof that it is full gives bound in front, as a binding of the source is",
            ),
            (
                "luminus_checker_tokens/src/pieces.rs free cut_of",
                "the cut of an access, or of a token through its former's instance of `Shelled`, \
                 a move of the search written in front as any move is",
            ),
            (
                "luminus_checker_tokens/src/pieces.rs free mend",
                "the mend of an access, a move of the search written in front as any move is",
            ),
            (
                "luminus_checker_tokens/src/viewed.rs free moved",
                "a move of a view, into it or back, a move of the search written in front as any \
                 move is",
            ),
            (
                "luminus_checker_tokens/src/address.rs free cast_in_front",
                "a token or a fact cast to the arguments a request fixes, a statement in front \
                 that uses the token as a move does",
            ),
            (
                "luminus_checker_tokens/src/in_front.rs free taken_apart",
                "the equation a read gives, taken apart in front so that the value read is the \
                 content",
            ),
            (
                "luminus_checker_tokens/src/in_front.rs free bind_as",
                "a part walked for the statement in work, bound in front of it from where it began",
            ),
            (
                "luminus_checker_tokens/src/in_front.rs free reserved_local",
                "a statement reserved for a part whose walk waits, which hands in the unknown that stands for the part",
            ),
            (
                "luminus_checker_tokens/src/waiting.rs free keep_moves",
                "the mark of the moves of a request that waits, taken in front of its statement, \
                 where they are written once it is answered",
            ),
            (
                "luminus_checker/src/loops.rs free join_point",
                "a loop's join point, which hands in no part",
            ),
            (
                "luminus_checker/src/rows.rs method sides",
                "the label the sides of a binding call, whose entry is walked inside, which hands in no part",
            ),
            (
                "luminus_checker/src/rows.rs method join_row",
                "the join point of a body several leaves take, which hands in no part",
            ),
            (
                "luminus_checker/src/writes.rs free opened",
                "the statement that opens a part's tuple, which hands in no part",
            ),
            (
                "luminus_checker/src/loops.rs free local_recursion",
                "a function's join point, which hands in no part",
            ),
            (
                "luminus_checker/src/labels.rs free label",
                "a label, whose entry is walked inside, which hands in no part",
            ),
        ],
    ),
    // Whether a local is a constant of the definition in work is asked
    // of `Check::is_constant`, which follows a field a pattern took out
    // of one and a name bound to one: a rule that looked at the origin
    // alone took a `match` on such a name for one that runs.
    (
        "Origin::Constant",
        "luminus_rules/|luminus_work/|luminus_conversion/|luminus_count/|luminus_typing/|luminus_writer/|luminus_values/",
        &[
            (
                "luminus_count/src/constant.rs method is_constant",
                "the one answer",
            ),
            (
                "luminus_count/src/logged.rs method logged",
                "a match that names every origin, asking which a field was bound from",
            ),
            (
                "luminus_count/src/log.rs method bound_constant",
                "the maker: a binder the checker computes",
            ),
            (
                "luminus_count/src/action.rs method variable_known",
                "how a variable is held, for the verdict of a call through it",
            ),
            (
                "luminus_conversion/src/class.rs method held_local",
                "the class a local is held at",
            ),
            (
                "luminus_count/src/replay.rs method replay",
                "a mention of a key is made again, and counts no use",
            ),
            (
                "luminus_count/src/replay/closed.rs method bound",
                "a constant is judged once, where its value is computed",
            ),
            (
                "luminus_count/src/replay/closed.rs free closed_by_origin",
                "closed by the origin alone, a wider question than a constant; a field and a name are followed by their events, and a constant not found closed is refused (`Wrong::ConstantNotClosed`)",
            ),
            (
                "luminus_count/src/replay/compiled.rs method bound",
                "a key has no cell in the frame, so no layout is asked of it",
            ),
        ],
    ),
    // A part meets the type expected of it in one place, which takes up
    // what the meeting woke before the part is read (`checked.rs`,
    // `checked`): a part left woken and not taken up is read open by the
    // next rule, as a `match` read a literal of its scrutinee.
    (
        ".checked(",
        "luminus_checker",
        &[(
            "luminus_checker_tokens/src/checked.rs free by_rule",
            "the one driver of the rule, which the meeting under `checked` reaches, and \
             its steps: a list of cells seen as the array expected, the family of a cast",
        )],
    ),
    (
        "luminus_rules::Typing::resumed(",
        "luminus_checker",
        &[
            (
                "luminus_checker/src/steps.rs free take_up_alone",
                "a step kept with the place it stood in, taken up there",
            ),
            (
                "luminus_checker_tokens/src/stages.rs free token",
                "a token the search found for a binder a call left out, used where the binder was marked",
            ),
            (
                "luminus_checker_tokens/src/stages.rs free used_at_binder",
                "a token the search found for a binder a call left out, used where the binder was marked",
            ),
        ],
    ),
    // A statement is written in one place, its terms taken where its
    // sequence says it stands (`Check::statement_part`).
    (
        ".statements.push(",
        "luminus_rules/src/|luminus_work/src/|luminus_conversion/src/|luminus_count/src/|luminus_typing/src/|luminus_writer/src/",
        &[(
            "luminus_typing/src/forms.rs method push_written",
            "the one writer of a statement of a sequence a rule writes",
        )],
    ),
    // A type found is compared with a type expected by `Check::checked`,
    // which waits where the run can wait. The checker compares by
    // hand only where it builds the waiting itself, or tries a fit it
    // gives up.
    (
        "unify::fit(",
        "luminus_checker",
        &[
            (
                "luminus_checker/src/expression.rs free unapplied",
                "a fit tried and given up: whether a name stands for the function expected",
            ),
            (
                "luminus_checker/src/root_module.rs free left",
                "the fit of the token found for what `main` may leave, which solves what the \
                 first thread owes before the rules take the token",
            ),
            (
                "luminus_checker/src/measure.rs free fitted",
                "the fuel's type solved to the type of what the entry passes: three \
                 unknowns the fit solves, some through the unknowns quote made of them",
            ),
            (
                "luminus_checker_tokens/src/checked.rs free viewed",
                "the values of a view found from the type asked before the rule states it, a \
                 fit whose refusal gives the part back to the mismatch it was; then from the \
                 values a full content of the access at the address packs, a fit whose refusal \
                 leaves the view at the values the type fixed",
            ),
            (
                "luminus_checker_tokens/src/stages.rs free used_at_binder",
                "the fit of the token found for a request that waited, which solves its open \
                 arguments before the token stands for it",
            ),
            (
                "luminus_checker_tokens/src/stages.rs free fixed_by",
                "the fit of a token that answers as it stands a request whose moves have a \
                 place, which fixes what it leaves open, the binder whose default it waits on",
            ),
            (
                "luminus_checker_tokens/src/facts.rs free fact",
                "the fit of the fact found for a `_` no call gives last, which solves its open \
                 arguments before the fact stands for it",
            ),
            (
                "luminus_checker_tokens/src/stages.rs free answer_all",
                "a fit tried and given up: whether a hypothesis answers a proposition whose \
                 type holds an unknown, the next tried where a later one is left with none",
            ),
            (
                "luminus_checker_asking/src/instances.rs free from_table",
                "a fit tried and given up: whether a premise asks the goal of an instance \
                 above it on the chain of the table",
            ),
        ],
    ),
    (".convert_fit(", "luminus_checker", &[]),
    // The rules call no one: a fit answers what it left blocked to its
    // asker (`Fitted`), which goes on from the pairs in one place.
    (
        ".fits(",
        "luminus_checker",
        &[(
            "luminus_checker_asking/src/unify.rs free fitted",
            "the one asker of the rules' fit, whose answer the askers here go on from, \
             the rules owing what it leaves blocked",
        )],
    ),
    // Which terms infer is the class of a term (`luminus_terms`,
    // `inferable.rs`): a position where the rules infer takes an
    // `Inferable`, which only the terms make, so a writer that holds a
    // term of the other class reads its class here and nowhere else, and
    // binds it with its type or refuses it. Eleven fixes had closed one
    // route at a time where a writer forgot to ask (LUS7001,
    // `FunctionUnexpected`, `TupleUnexpected`, `SequenceUnexpected`).
    (
        ".inferable(",
        "luminus_",
        &[
            (
                "luminus_typing/src/typed.rs method inferred",
                "the one reader of the class of a part, for the rule that binds it with its \
                 type where it only checks (`Check::with_its_type`)",
            ),
            (
                "luminus_typing/src/forms.rs method inferring_term",
                "the class of a term a writer wrote where the rules infer, refused as `infer` \
                 refuses it where no type is at hand to bind it with",
            ),
            (
                "luminus_typing/src/entries.rs method operand_read",
                "how a term written back as an operand is read, inferred or checked, which \
                 writes nothing",
            ),
            (
                "luminus_typing/src/quote.rs method by_value",
                "a local written as its value, bound with the type of the local where the \
                 value only checks",
            ),
            (
                "luminus_typing/src/quote.rs method family",
                "the family of an `ap`, bound with its function type where it is a function",
            ),
            (
                "luminus_typing/src/quote.rs method settled_field",
                "a field of a message, bound with the type of the field where it only checks",
            ),
            (
                "luminus_writer/src/writes.rs method solution_of",
                "the solution of an unknown, bound with the type of the unknown where it only \
                 checks",
            ),
            (
                "luminus_checker_report/src/printer.rs method annotated",
                "the printer writes the binding of a term that only checks as the term, and \
                 decides nothing of it",
            ),
        ],
    ),
    // The same question asked by the path of its method, which no place
    // asks.
    ("Read::inferable(", "luminus_", &[]),
    // The one way from a term that only checks to one that infers is the
    // sequence that binds it with its type, which one function writes
    // (`TermBuilder::bound_with_type`); these are who asks it to.
    (
        ".bound_with_type(",
        "luminus_",
        &[
            (
                "luminus_typing/src/quote.rs method by_value",
                "a local written as its value that only checks, at the type of the local",
            ),
            (
                "luminus_typing/src/quote.rs method family",
                "the family of an `ap` that is a function, at its function type",
            ),
            (
                "luminus_typing/src/quote.rs method settled_field",
                "a field of a message that only checks, at the type of the field",
            ),
            (
                "luminus_writer/src/writes.rs method solution_of",
                "a solution that only checks, at the type of its unknown",
            ),
            (
                "luminus_writer/src/writes.rs method with_its_type_bound",
                "a part that only checks where the rules infer, typed by the rules of a \
                 sequence over the term written",
            ),
        ],
    ),
    // That two values differ whatever is solved later is said in one
    // place, from what the reading that found it read: stuck where it
    // met an unknown not solved yet (`convert.rs`, `No`).
    (
        "No { made",
        "luminus_rules/|luminus_work/|luminus_conversion/|luminus_count/|luminus_typing/|luminus_writer/|luminus_values/",
        &[(
            "luminus_conversion/src/convert.rs method different_after",
            "the one maker of a difference, from the reading that found it",
        )],
    ),
    // A goal asked quietly reads the hypotheses where the walk stands,
    // where none are given: a decider never asks one, since inside it a
    // question is a part of its goal (`Goal::part`), and the deciders of
    // contents and of judgments read the walk's scope where they asked
    // one (units 32 and 20). The two refuse where a question is in work,
    // and only these ask them.
    (
        "quietly(",
        "luminus_checker",
        &[
            (
                "luminus_checker_search/src/deciders.rs the module",
                "the two declared",
            ),
            (
                "luminus_checker_search/src/decided.rs free from_given",
                "the closure of decided equality asks the arithmetic with its hypotheses \
                 given, and reads no scope",
            ),
            (
                "luminus_checker_tokens/src/proof_casts.rs free decided_goal",
                "the proof of a pair of a cast, and of the lists of a piece a mend casts, where the walk stands",
            ),
            (
                "luminus_checker_tokens/src/request.rs free prove",
                "what the search for tokens asks where it stands",
            ),
            (
                "luminus_checker/src/measure.rs free below",
                "the measure going down at a call, where the call stands",
            ),
            (
                "luminus_checker/src/measure.rs free step_at",
                "what the measure does at a call, where the call stands",
            ),
            (
                "luminus_checker/src/measure.rs free nested_fuel",
                "that the measure of an order is objective",
            ),
            (
                "luminus_checker/src/waits.rs free named",
                "that the signal of an observation is one a loop names, where the call stands",
            ),
            (
                "luminus_checker/src/servers.rs free decided",
                "that a turn of a loop made progress, where the call stands",
            ),
            (
                "luminus_checker/src/rows.rs free respected",
                "the proof a match on a class of a quotient owes",
            ),
        ],
    ),
    // The budgets of a search are one for the question in work, made by
    // the driver where it asks the outermost goal (`deciders.rs`, `run`)
    // and spent through the goal (`budget`): three readers each answered
    // otherwise where none was made (unit 64).
    (
        ".question_budget",
        "luminus_checker",
        &[
            (
                "luminus_checker_search/src/layer.rs method back_own",
                "the budget as it stood where an attempt began, which an attempt given up comes back to",
            ),
            (
                "luminus_checker_search/src/layer.rs the module",
                "the setting of the budget, which only searching puts (BudgetOfTheQuestion)",
            ),
            (
                "luminus_checker_search/src/deciders.rs free searching",
                "the one maker of the budget of the question in work",
            ),
            (
                "luminus_checker_search/src/deciders.rs free budget",
                "the budget, through the goal asked",
            ),
            (
                "luminus_checker_search/src/deciders.rs free hole_quietly",
                "refuses where a question is in work",
            ),
            (
                "luminus_checker_search/src/deciders.rs free quietly",
                "refuses where a question is in work and no hypotheses are given",
            ),
        ],
    ),
    // An attempt is a closure (`luminus_checker_state`, `checker.rs`, `attempt`): given up, only
    // what is `Leaves` leaves it, so no value it made is read after (unit
    // 28: three deciders answered a failure that held such values). The
    // raw attempt is private to its module; a search that holds several
    // open across a loop takes a stack that a closure ends (`attempts`).
    (
        "begin_attempt(",
        "luminus_checker",
        &[
            (
                "luminus_checker_state/src/checker.rs free attempt",
                "the one attempt, a closure",
            ),
            (
                "luminus_checker_state/src/checker.rs method begin",
                "an attempt on the stack `attempts` lends its body, which ends every one it holds",
            ),
            (
                "luminus_checker_state/src/checker.rs free failing",
                "a part that may fail, a closure: given up but what it said where it failed",
            ),
        ],
    ),
    // A decider reads the hypotheses of its goal through the goal
    // (`Goal::facts_of_head`, `function_facts`, `hypotheses`), which reads
    // what a branch or a part holds before the scope: the lookups of the
    // scope take an `Own`, and only these make one (units 18, 20, 32 met
    // a decider that read the walk's scope).
    (
        "in_own_scope(",
        "luminus_checker",
        &[
            (
                "luminus_checker_search/src/deciders.rs free contradicted",
                "a hole only a contradiction decides, asked where it was made",
            ),
            (
                "luminus_checker_search/src/deciders.rs free hole_quietly",
                "a goal asked quietly, outside every decider (it refuses inside one)",
            ),
            (
                "luminus_checker_search/src/deciders.rs free quietly",
                "the same",
            ),
            (
                "luminus_checker_tokens/src/stages.rs free answer_all",
                "the stage that answers the propositions with unknowns together",
            ),
            (
                "luminus_checker_tokens/src/stages.rs free default",
                "the stage of a default, which reads the binder where it was made",
            ),
            (
                "luminus_checker_tokens/src/stages.rs free from_table",
                "the stage of the table of instances",
            ),
            (
                "luminus_checker_tokens/src/stages.rs free propositions_with_unknowns",
                "the same stage, choosing which propositions it answers",
            ),
            (
                "luminus_checker_tokens/src/stages.rs free staged",
                "the stages of the driver: a hypothesis and the deciders",
            ),
            (
                "luminus_checker_tokens/src/stages.rs free token",
                "the stage of the search for a token",
            ),
        ],
    ),
    // What may leave an attempt given up is said for the state's types
    // and the rules' in one list, and beside each type of a layer above,
    // which the state cannot name: each place listed, each type one that
    // holds no value of the region.
    (
        "Leaves for ",
        "luminus_checker",
        &[
            (
                "luminus_checker_state/src/checker.rs the module",
                "what leaves an attempt given up of the state and of the rules",
            ),
            (
                "luminus_checker_asking/src/unify.rs the module",
                "`AtLast`, what a comparison asked at last answered: no value",
            ),
            (
                "luminus_checker_search/src/deciders.rs the module",
                "`GivenUp` and `Unproved`, which hold no value, and `Unanswered`, whose refutation leaves as what of it may",
            ),
            (
                "luminus_checker/src/measure.rs the module",
                "`Down` and `Step`, a measure's verdicts: no value",
            ),
            (
                "luminus_checker/src/waits.rs the module",
                "`Named`, whether a signal is among those named: no value",
            ),
            (
                "luminus_checker/src/servers.rs the module",
                "`Decided`, whether a goal of a turn's progress holds: no value",
            ),
        ],
    ),
    // What a path leaves is read where it meets another, and the rest of
    // the block is read under it; the names of moves reserved on the path
    // have no type until the moves are written, so each such reading
    // presses the claims on its path first (unit 26c).
    (
        "crate::meetings::pressed(",
        "luminus_checker",
        &[
            (
                "luminus_checker/src/meetings.rs free met",
                "an end of a `match` or a block, before what crosses is read",
            ),
            (
                "luminus_checker/src/loop_heads.rs free path",
                "a call of a loop, before the tokens that answer its parts are read",
            ),
        ],
    ),
    // Whether a request left to the search is the search's is read from
    // the class of its type under its mark, never from the role it was
    // made with: the role is fixed before the type is known, and a value
    // stage handed a token builds it from nothing (unit 26c).
    (
        "answered_by_search(",
        "luminus_checker",
        &[
            (
                "luminus_checker_asking/src/unify.rs free solved_with",
                "no comparison solves a request the search answers",
            ),
            (
                "luminus_checker_tokens/src/stages.rs method of",
                "a value stage is handed only what the search does not answer",
            ),
            (
                "luminus_checker_tokens/src/stages.rs free staged",
                "the stage of the search takes only what it answers",
            ),
            (
                "luminus_checker_asking/src/unify.rs the module",
                "the one reader, declared",
            ),
        ],
    ),
    // The stages that fill what a statement left open are run by one
    // driver (`stages.rs`, `stages`): the table of instances, a
    // hypothesis and the deciders each take a `ByStages`, which only it
    // makes. Each place that ran its own chain asked them in its own
    // order (units 25 and 25b).
    (
        "ByStages(())",
        "luminus_checker",
        &[(
            "luminus_checker_tokens/src/stages.rs free staged",
            "the one maker: a stage asked by the driver of stages",
        )],
    ), // A decided term is read in the block it is written into: the rules
    // and the instances its reading reads are those the block states. So
    // a node is built by the rule that read it, by the writer of a hole
    // the checker read in the block in work, and by quote, which reads
    // it again where it writes it (`decided_reads`). One that copied it
    // into another block read nothing there (unit 62).
    (
        "builder.decided(",
        "luminus_",
        &[
            (
                "luminus_typing/src/decided.rs method taken",
                "the rule, which read it",
            ),
            (
                "luminus_writer/src/writes.rs method closed_decided",
                "the hole the checker read in the block in work",
            ),
            (
                "luminus_typing/src/quote.rs method of_neutral",
                "a decided value written back, read again by `decided_reads`",
            ),
        ],
    ),
    // A block that stood holds the rules' `Admitted`, which only the
    // rules make (`luminus_names`, `CheckedBlock`). That a statement
    // with no member stood, so that there is no block to admit, is what
    // the type cannot say: one place says it.
    (
        "Standing::Stands(None)",
        "luminus_",
        &[(
            "luminus_checker/src/definition.rs free check_block",
            "the block of no member, whose every statement stood",
        )],
    ),
    // A local function's signature is read once, where it is written, and
    // that one reading serves the function in the body and the member of
    // its own alike (`functions.rs`, `Signature`), whatever its binder
    // types hold (unit 40).
    (
        "functions::signature(",
        "luminus_checker",
        &[(
            "luminus_checker/src/local.rs free read",
            "the signature of a function a block binds, read where it is written",
        )],
    ),
    (
        "type_chooses_at_compile_time(",
        "luminus_checker",
        &[(
            "luminus_checker/src/local.rs free read",
            "whether that function is a member of its own, asked of the one reading",
        )],
    ),
    // A search that spent its budget knows nothing of its goal: taken as
    // no answer, the run says what the program lacks where it only ran
    // out (unit 47: a cast said a fault of the compiler, a hole LUS2002).
    // Each place that takes it so says why no answer rests on it.
    (
        "Quietly::Stopped(_)",
        "luminus_checker",
        &[
            (
                "luminus_checker/src/measure.rs free nested_fuel",
                "a fuel whose rest is not shown objective is not taken: the definition is measured otherwise, or refused for that",
            ),
            (
                "luminus_checker/src/measure.rs free step_at",
                "a measure not shown smaller in one order is asked in another; a measure found is proved",
            ),
        ],
    ),
    ("Proved::Stopped(_)", "luminus_checker", &[]),
    // A refusal taken whatever it holds is no answer, and a bound passed
    // in it is then read as one: a hole of `Valid` said its bytes were no
    // value where the check had run out of steps (unit 47). Each place
    // that takes every refusal alike takes out the bound first, or
    // hands the stop on.
    (
        "Stop::Refusal(_)",
        "luminus_checker",
        &[
            (
                "luminus_checker/src/expected_types.rs free compared",
                "a text of a role's expected type: the bound is handed on first, and any other refusal leaves it unread",
            ),
            (
                "luminus_checker/src/expected_types.rs free part_fits",
                "the probe of a role's expected type: the bound is handed on first, and any other refusal is no fit",
            ),
            (
                "luminus_checker/src/measure.rs free operand",
                "an operand of a test as a candidate of a measure: the bound is handed on first, and any other refusal is no candidate",
            ),
            (
                "luminus_checker_search/src/deciders.rs free quietly",
                "a goal asked quietly: the bound is handed on first, and any other refusal is no answer",
            ),
            (
                "luminus_checker_state/src/checker.rs free stopped",
                "an attempt a refusal ended is given up, and the stop handed on",
            ),
        ],
    ),
    // A content is read where a step stands, which cannot wait for a
    // loop's head to be decided: the one reader keeps a part of the head
    // it meets (`heads.rs`, `where_it_stands`). A reader of its own read a
    // carried access's content as no constructor (unit 41), and two the
    // search added later did again (`sliced.rs`, `viewed.rs`), and a
    // `match` on an address (`tags.rs`) a third time.
    (
        "check.content_value(",
        "luminus_checker",
        &[(
            "luminus_checker_asking/src/heads.rs free content_value",
            "the one reader of a content where a step stands",
        )],
    ),
    // So is the cut of a content, by field and through `Divisible`, the
    // constructor a content holds or a shell keeps, and the constructor a
    // type leaves by its indices.
    (
        ".cut_pieces(",
        "luminus_checker",
        &[(
            "luminus_checker_asking/src/heads.rs free cut_pieces",
            "the one reader of a cut where a step stands",
        )],
    ),
    (
        ".divided_pieces(",
        "luminus_checker",
        &[(
            "luminus_checker_asking/src/heads.rs free divided_pieces",
            "the one reader of a cut by `Divisible` where a step stands",
        )],
    ),
    (
        ".content_constructor(",
        "luminus_checker",
        &[(
            "luminus_checker_asking/src/heads.rs free content_constructor",
            "the one reader of the constructor a content holds where a step stands",
        )],
    ),
    (
        ".kept_constructor(",
        "luminus_checker",
        &[(
            "luminus_checker_asking/src/heads.rs free kept_constructor",
            "the one reader of the constructor a shell keeps where a step stands",
        )],
    ),
    // Whether a token is whole is read so too: the rules' answer
    // refuses with the unknown it waits on, and the one reader keeps a
    // part of a head it reaches. Read as it stood, a carried access's part
    // was "not whole" and every cut, mend and write of a whole cell after
    // it was LUS4019 (unit 41).
    (
        ".is_whole(",
        "luminus_checker",
        &[(
            "luminus_checker_asking/src/heads.rs free is_whole",
            "the one reader of whether a part is the whole where a step stands",
        )],
    ),
    (
        "check.alone(",
        "luminus_checker",
        &[(
            "luminus_checker_tokens/src/in_front.rs free alone",
            "the one reader of the constructor a type leaves where a step stands",
        )],
    ),
    // An entry `_` asks the checker for its binder as `= _` would: one
    // answer says which entries leave their binder out, for a call over
    // entries and over operands alike. The call of a loop read `_` as
    // written where every other call read it as left out, and a token
    // given `_` there waited for the end of its statement (unit 41,
    // `fill`). Each other reader of a `_` asks another question.
    (
        ".is_hole()",
        "luminus_checker|luminus_names/",
        &[
            (
                "luminus_checker_tokens/src/called.rs free entry_left_out",
                "the one answer: an entry that leaves its binder out",
            ),
            (
                "luminus_checker/src/expression.rs free written_type",
                "a `_` where a type is written is a type to find",
            ),
            (
                "luminus_checker_asking/src/function_drivers.rs free argument_holes",
                "a `_` entry of a call in a signature is a binder of it",
            ),
            (
                "luminus_checker/src/signatures.rs method default",
                "a default `= _` is found",
            ),
        ],
    ),
    // Who walks a `_` as the rule of its form, which names every form.
    (
        "Expression::Hole",
        "luminus_checker|luminus_names/",
        &[
            (
                "luminus_checker/src/expression.rs free infer_other",
                "a `_` walked where no type is asked",
            ),
            (
                "luminus_checker/src/expression.rs free check_form",
                "a `_` walked against a type: a hole or a request",
            ),
            (
                "luminus_names/src/blocks.rs free walk_with",
                "a form that names nothing",
            ),
            (
                "luminus_checker/src/expression.rs free infer_form",
                "a match that names every form: a `_` goes to `infer_other`, which walks it",
            ),
        ],
    ),
    // A comparison as it stands answers equal, apart, or what it waits on
    // (`luminus_rules`, `AsItStands`), and the checker reads it in one
    // place, the door of a loop's head, which keeps a part the answer
    // would rest on (`heads.rs`, `compared_where_it_stands`): read as a
    // yes or no it answered "no" where a part was not decided yet, and
    // four units chose a move by that "no" (34, 36, 47, 38).
    (
        ".compared_as_it_stands_asked(",
        "luminus_checker",
        &[
            (
                "luminus_checker_asking/src/heads.rs method converts_where_it_stands",
                "the door: a comparison where a step stands",
            ),
            (
                "luminus_checker_asking/src/heads.rs method converts_with_parts_open",
                "the comparison where a part that differs opens",
            ),
        ],
    ),
    (
        ".compared_levels_aside(",
        "luminus_checker",
        &[(
            "luminus_checker_asking/src/heads.rs method converts_levels_aside_where_it_stands",
            "the door, with levels aside",
        )],
    ),
    // The kind of a join point is the kind of the code where it stands,
    // which the rules' count says (`Here::kind`): three join
    // points chose it by the standing alone and made one that runs in a
    // tracked function, which a call there refused (LUS4021).
    ("=> luminus_terms::Kind::Runs", "luminus_checker", &[]),
    ("=> Kind::Runs", "luminus_checker", &[]),
    // A value read by its shape (`luminus_rules`, `shape.rs`), where an
    // unknown at the head is one of the answers: a reader that sends what
    // it does not match to an `else` takes a part of a loop's head for
    // "none". So the checker reads a value by its shape through one
    // reader for each question (`shapes.rs`), told where it reads, and
    // the places below read every shape, name the unknown, or read a
    // term as written, before it is opened.
    (
        ".shape(",
        "luminus_checker|luminus_names/",
        &[
            (
                "luminus_checker_asking/src/shapes.rs free constructor_head",
                "a list written as a literal read as its constructors, as the rules read it",
            ),
            (
                "luminus_checker_search/src/cases.rs free waited",
                "the walk for what a value waits on by a `match`, through every head",
            ),
            (
                "luminus_checker_tokens/src/called.rs free constructing",
                "an unknown type expected of a constructor is its own error, LUS2014",
            ),
            (
                "luminus_checker_search/src/decisions.rs free at_head",
                "the stop of `goal_head`, which waited on an unknown before",
            ),
            (
                "luminus_checker_search/src/decisions.rs free decided_at",
                "the stop of `goal_head`, which waited on an unknown before",
            ),
            (
                "luminus_checker_asking/src/unify.rs free role_at",
                "the stop of `goal_head`, which waited on an unknown before",
            ),
            (
                "luminus_checker_search/src/equality.rs free call_node",
                "decided equality: a term as written, before it is opened, interned by its head",
            ),
            (
                "luminus_checker_search/src/equality.rs free closed",
                "decided equality: a node of the closure that is a literal, as written",
            ),
            (
                "luminus_checker_search/src/equality.rs free computed",
                "decided equality: a value computed as far as it goes, a literal or a variable",
            ),
            (
                "luminus_checker_search/src/equality.rs free holds_equal",
                "decided equality: a call as written, rigid or waiting",
            ),
            (
                "luminus_checker_search/src/equality.rs free intern_once",
                "decided equality: a term as written, by every head the closure interns",
            ),
            (
                "luminus_checker_search/src/equality.rs free written_with_constructor",
                "decided equality: whether a value is written as a tuple or a constructor, as it stands",
            ),
            (
                "luminus_checker_search/src/equality.rs free without_body",
                "decided equality: the member at the head of a call that waits",
            ),
            (
                "luminus_checker_search/src/equality.rs free written_calls",
                "decided equality: the calls a goal writes, rigid or waiting",
            ),
            (
                "luminus_checker/src/expression.rs free may_be_sort",
                "a type that is a sort or may become one: an unknown or a call that waits",
            ),
            (
                "luminus_checker_report/src/printer.rs free signs_of",
                "waits on an unknown head where the fields of a type are asked",
            ),
            (
                "luminus_checker/src/local.rs free held",
                "`Names::shape`, the block of a shape, no value",
            ),
            (
                "luminus_checker_asking/src/heads.rs free arguments",
                "where paths meet a type is read before any definition in it unfolds",
            ),
            (
                "luminus_checker_asking/src/heads.rs free same_head",
                "where paths meet a type is read before any definition in it unfolds",
            ),
            (
                "luminus_checker_search/src/decisions.rs free head_member",
                "the member a value is read to through the unfoldings of its own block",
            ),
            (
                "luminus_names/src/outside.rs free shape",
                "`Names::shape`, the block of a shape, no value",
            ),
            (
                "luminus_checker_state/src/roles.rs free played_call",
                "a call of a role's member read through its bindings, before a definition unfolds",
            ),
            (
                "luminus_checker/src/rows.rs method kind",
                "waits on an unknown head where the constructors of a type are asked",
            ),
            (
                "luminus_checker_report/src/printer.rs free called_as_it_stands",
                "the one reader of the member at a value's head",
            ),
            (
                "luminus_checker_asking/src/shapes.rs free kind",
                "the one reader of the kind of a type",
            ),
            (
                "luminus_checker_asking/src/shapes.rs free literal",
                "the one reader of whether a value is a literal",
            ),
            (
                "luminus_checker_asking/src/shapes.rs free member_called",
                "the one reader of the member a value is a call of, rigid or waiting",
            ),
            (
                "luminus_checker_asking/src/shapes.rs free stuck",
                "the one reader of the neutral a value is",
            ),
            (
                "luminus_checker_tokens/src/checked.rs free view_at",
                "waits on an unknown value a view is asked at",
            ),
            (
                "luminus_checker/src/statements.rs free block_value",
                "a body with no value at a tuple, a record or an unknown type",
            ),
            (
                "luminus_checker_tokens/src/called.rs free built",
                "the value of a tuple type or of a `type` of one constructor with every entry left out",
            ),
            (
                "luminus_checker_tokens/src/lib.rs free refuted_arguments",
                "an argument of a request that is an unknown, refuted by the contradiction",
            ),
            (
                "luminus_checker_asking/src/token_requests.rs free headed",
                "the search reads the type a request asks by every head",
            ),
            (
                "luminus_checker_asking/src/token_requests.rs free matched",
                "the search compares a candidate with a request by every head",
            ),
            (
                "luminus_checker/src/tuples.rs free tuple",
                "a tuple at an unknown type makes its own",
            ),
            (
                "luminus_checker_asking/src/unify.rs free side_of",
                "unification: the head a side of an equation is kept under, as it stands",
            ),
            (
                "luminus_checker_asking/src/unify.rs free solved_with",
                "unification: the unknown and the environment it is read in",
            ),
            (
                "luminus_checker_asking/src/unify.rs free spine",
                "unification: an unknown applied to variables, Miller's pattern",
            ),
            (
                "luminus_checker_asking/src/unify.rs free under_number",
                "unification: a member with no body at an unknown, as a number",
            ),
            (
                "luminus_checker_search/src/valid.rs free closed_number",
                "a closed number, a literal or the constructors of the `Natural`",
            ),
        ],
    ),
    // Where a part not decided yet may count as differing: where a part
    // that differs opens, and where the reading of a goal keeps two
    // leaves apart, which proves less and chooses nothing.
    (
        ".converts_with_parts_open(",
        "luminus_checker",
        &[
            (
                "luminus_checker_asking/src/heads.rs free differ",
                "the parts that differ where paths meet open",
            ),
            (
                "luminus_checker/src/meetings.rs free decide",
                "the opened parts of a meeting that are one field",
            ),
            (
                "luminus_checker/src/meetings.rs free read_back",
                "a part read back over a variable where every end agrees",
            ),
            (
                "luminus_checker_asking/src/log_entries.rs free converts",
                "the taking off of a log's start where a meeting or a head decides its parts by it",
            ),
            (
                "luminus_checker/src/servers.rs free sides_convert",
                "that a turn's trace is what it did in front of the trace at the head, once cast along the laws the head's taking off used",
            ),
            (
                "luminus_checker_asking/src/heads.rs free grown",
                "whether what the turns before and the turn added are one grouping, where a head decides its parts by it",
            ),
            (
                "luminus_checker/src/meetings.rs free logged",
                "the starts of a log that keep as much, one where their indices are one",
            ),
            (
                "luminus_checker/src/loop_heads.rs free holds",
                "a head's decision: whether a part's place at a call is of its candidate's type",
            ),
            (
                "luminus_checker/src/loops.rs free followed",
                "the written variables a part of a head may follow, its candidates",
            ),
            (
                "luminus_checker_tokens/src/request.rs free compared_same",
                "a head's decision (`same_part`); the search asks it inside the door (`same_argument`)",
            ),
            (
                "luminus_checker_tokens/src/request.rs free converts_argument",
                "the search asks it inside the door of every candidate first, and decides an argument only where none converts (`answering`)",
            ),
            (
                "luminus_checker_search/src/equality.rs free search",
                "decided equality reads a goal: two sides that convert",
            ),
            (
                "luminus_checker_search/src/equality.rs free intern_level",
                "decided equality reads a goal: a node met again",
            ),
            (
                "luminus_checker_search/src/equality.rs free intern_once",
                "decided equality reads a goal: a value met again",
            ),
            (
                "luminus_checker_search/src/equality.rs free other_leaf",
                "decided equality reads a goal: one leaf for values that convert",
            ),
            (
                "luminus_checker_search/src/equality.rs free seen_node",
                "decided equality reads a goal: one head for each array type",
            ),
            (
                "luminus_checker_search/src/equality.rs free tuple_head",
                "decided equality reads a goal: one head for each tuple type",
            ),
            (
                "luminus_checker_search/src/equality.rs free field_head",
                "decided equality reads a goal: one head for each field",
            ),
        ],
    ),
    // What a branch of a `match` binds after its fields is one answer,
    // the rule's (`luminus_rules`, `matching.rs`, `bound_equations`),
    // which the probe gives whoever writes a branch: two writers that
    // counted the hypotheses themselves wrote a proof the rule refused
    // (unit 38). A branch is written with its hypotheses by the rule, by
    // a writer that reads the probe, or by quote from what a branch
    // checked states.
    (
        ".branch_with(",
        "luminus_rules/|luminus_work/|luminus_conversion/|luminus_count/|luminus_typing/|luminus_writer/|luminus_values/",
        &[
            (
                "luminus_work/src/builder.rs method write_branch",
                "the node of a branch a rule writes, the hypotheses it asked",
            ),
            (
                "luminus_writer/src/proof.rs method part_level",
                "a proof by cases on a variable, its hypotheses those of the probe (`case_binders`)",
            ),
            (
                "luminus_writer/src/proof.rs method cases_over",
                "a proof by cases on a value, its hypotheses those of the probe of the value",
            ),
            (
                "luminus_typing/src/quote.rs method branches_written",
                "a branch of a case written back, what it states, as many as the probe of a variable gives where its scrutinee is the variable of a motive",
            ),
            (
                "luminus_typing/src/quote.rs method default_written",
                "the default branch of a case written back, what it states",
            ),
        ],
    ),
    (
        "bound_equations(",
        "luminus_rules/|luminus_work/|luminus_conversion/|luminus_count/|luminus_typing/|luminus_writer/|luminus_values/",
        &[
            (
                "luminus_typing/src/matching.rs the module",
                "the answer, where it is defined",
            ),
            (
                "luminus_typing/src/matching.rs method hypotheses",
                "the rule, at a branch of a `match`",
            ),
            (
                "luminus_typing/src/matching.rs method bind",
                "the rule, at a statement that takes a value apart",
            ),
            (
                "luminus_typing/src/search.rs method probe",
                "the probe, for whoever writes a branch",
            ),
        ],
    ),
    // The logs a former declares are read by one reader, at a token's
    // arguments, and every meeting and the search take a log from it: a
    // second reader would read a log by the name of a former, or its
    // monoid's fields by another place.
    (
        "stated.logs",
        "luminus_checker",
        &[(
            "luminus_checker_asking/src/log_entries.rs free stated",
            "the logs of a token's former, which `logs_of` makes the monoids of at its arguments and `log_positions` reads the positions of",
        )],
    ),
];

/// The integer constants of the sources, by file, each group with
/// whether it bounds a check: what it refuses at, or why no answer
/// depends on it.
const CONSTANTS: &[(&str, &[&str], &str)] = &[
    (
        "luminus_terms/src/bytes.rs",
        &["FORMAT", "OBSERVATION"],
        "a mark: the format of a block as bytes, and the word of an observation in it",
    ),
    (
        "luminus_cli/src/arguments.rs",
        &["ROUNDS"],
        "a bound of the run, which only stops: the rounds of `--fix` where the command \
         sets none, `--budget rounds=N`. At it the run says it stopped, and the files hold \
         the last round that held",
    ),
    (
        "luminus_cli/src/command.rs",
        &["PASSED", "FAILED", "WRONG_USE"],
        "the exit statuses of the program",
    ),
    (
        "luminus_cache/src/store.rs",
        &["FORMAT", "APPLICATION"],
        "a mark: the format of the store and the id of its file",
    ),
    (
        "luminus_cache/src/store.rs",
        &["WAIT_MILLISECONDS", "VALUES_PER_KEY"],
        "a limit of the store, which only drops: how long a write waits for the lock, and \
         the values a key keeps. A write dropped or a value let go is a miss later, and the \
         asker does the work; no answer depends on either",
    ),
    (
        "luminus_cache/src/worth.rs",
        &["FRACTION"],
        "tuning: the fixed point of the worth of a value, which orders only what the store \
         lets go first",
    ),
    (
        "luminus_cache/src/tests.rs",
        &["MEGABYTE", "WRITERS", "ROUNDS"],
        "the sizes of a test of the store",
    ),
    (
        "luminus_checker/src/call.rs",
        &["SCANNED"],
        "tuning: how many binders a name is looked for among before a map is made; \
         either way finds the same binder",
    ),
    (
        "luminus_checker_state/src/unknowns.rs",
        &["LAYERS"],
        "a mark: how many layers take up a step woken",
    ),
    (
        "luminus_checker_state/src/context.rs",
        &["KIND", "KINDS"],
        "a mark: the kind of a frame, and how many kinds there are",
    ),
    (
        "luminus_conversion/src/addresses.rs",
        &[
            "AT_OFFSET_BINDERS",
            "AT_OFFSET_ELEMENT",
            "AT_OFFSET_ADDRESS",
            "AT_OFFSET_FROM",
            "AT_OFFSET_COUNT",
            "RETYPE_BINDERS",
            "RETYPE_TO",
            "RETYPE_ADDRESS",
            "WITH_ADDRESS_BINDERS",
            "WITH_ADDRESS_ADDRESS",
            "WITH_ADDRESS_TO",
        ],
        "the binders of `at_offset`, `retype` and `with_address`, which `known.rs` \
         checks, the place of each the step of an address or the allocation reads, and \
         the field of the address `with_address` gives",
    ),
    (
        "luminus_count/src/log.rs",
        &["NONE"],
        "a mark: no event, at the end or the start of a record of the log",
    ),
    (
        "luminus_conversion/src/layout.rs",
        &["WORD"],
        "the bytes of a word of the target, which an address and a code address are \
         (language/compilation.md, Layout)",
    ),
    (
        "luminus_conversion/src/layout.rs",
        &["VECTOR_ALIGN"],
        "the greatest alignment of a vector, which `malloc` gives on every target \
         (language/compilation.md, Layout)",
    ),
    (
        "luminus_values/src/reads.rs",
        &["WHOLE"],
        "a mark: a variable read whole, not a field of it",
    ),
    (
        "luminus_values/src/evaluate.rs",
        &["EVERY"],
        "tuning: how often the bound of space is asked, which refuses the same at \
         any spacing since it is asked again after each collection",
    ),
    (
        "luminus_structures/src/graph.rs",
        &["NEW"],
        "a mark: a node not visited yet",
    ),
    (
        "luminus_structures/src/natural.rs",
        &["CHUNK", "CHUNK_DIGITS"],
        "the base of a numeral written in decimal, nine digits at a time",
    ),
    (
        "luminus_structures/src/hash.rs",
        &["SEED", "MULTIPLIER"],
        "the constants of the hash of the tables of a run",
    ),
    (
        "luminus_structures/src/stack.rs",
        &["RED_ZONE", "LARGEST", "SPINS"],
        "tuning: what a stack keeps free, the size a stack grows to, and how long a side \
         spins before it parks; the bound is Limits::stack, the bytes all stacks sum to",
    ),
    (
        "luminus_structures/src/stack.rs",
        &["IDLE", "POSTED", "DONE", "CLOSED"],
        "the states of a stack handed over",
    ),
    (
        "luminus_structures/src/persistent.rs",
        &["BITS", "MASK"],
        "the bits of a hash each level of the map reads",
    ),
    (
        "luminus_structures/src/lines.rs",
        &["LOW", "HIGH"],
        "the masks of a search eight bytes at a time",
    ),
    (
        "luminus_syntax/src/tree.rs",
        &[
            "PUBLIC",
            "NAMED",
            "TYPED",
            "DEFAULT",
            "PARAMETERS",
            "ATTRIBUTES",
            "RESULT",
            "CONSTANT",
            "SYMBOL",
            "EXITS",
            "BODY",
            "UNBOUNDED",
            "VALUE",
            "MARK",
            "LOWEST",
        ],
        "the flags of a node of the tree",
    ),
    (
        "luminus_reduced/src/nodes.rs",
        &[
            "PUBLIC",
            "NAMED",
            "TYPED",
            "PARAMETERS",
            "ATTRIBUTES",
            "RESULT",
            "CONSTANT",
            "SYMBOL",
            "EXITS",
            "UNBOUNDED",
            "VALUE",
            "MARK",
            "LOWEST",
            "LITERAL",
        ],
        "the bits of the form of a reduced node",
    ),
    (
        "luminus_syntax/src/parser.rs",
        &["PRODUCT", "SUM", "COMPARISON", "NONE"],
        "the levels of the operators, and a mark of no node",
    ),
    (
        "luminus_terms/src/store.rs",
        &["BIND", "OPEN", "CASE", "JOIN", "WAITS"],
        "the kinds of a statement, and the kind that waits in the word of a binding",
    ),
    (
        "luminus_terms/src/store.rs",
        &["ORDERED", "UNBOUNDED", "LABEL"],
        "how a join point ends, in its fourth word",
    ),
    (
        "luminus_terms/src/store.rs",
        &["PRIMITIVE_BITS"],
        "the bits of the word of a primitive that say which it is, a layout",
    ),
    (
        "luminus_terms/src/store.rs",
        &["FIELD_LIMIT"],
        "a bound: a block past it is refused at freeze (FreezeError::TooLarge), \
         reported as a budget passed",
    ),
    (
        "luminus_terms/src/arithmetic.rs",
        &[
            "ADD", "DIVIDE", "SPLIT", "USE", "DIFFER", "END", "MULTIPLY", "PRODUCT",
        ],
        "the tags of a step of a certificate, in its first word",
    ),
    (
        "luminus_conversion/src/reading.rs",
        &[
            "TRUNCATED",
            "HALF",
            "QUOTIENT",
            "REMAINDER",
            "EXACT_QUOTIENT",
            "CASES",
        ],
        "which call a reading made an unknown of, in the key of the calls read",
    ),
    (
        "luminus_decide/src/products.rs",
        &["DIVIDED"],
        "a bound: the factors of a product whose proper divisors are taken, two to that many \
         facts; past it a product brings none, and a goal it decided is LUS3008",
    ),
    (
        "luminus_terms/src/form.rs",
        &["ABSOLUTE"],
        "a mark: a start of the sites that is absolute, not relative",
    ),
    (
        "luminus_checker/src/measure.rs",
        &["MOST_COLUMNS"],
        "a bound: the columns of candidates a part's measure is searched among, one choice a \
         definition; past it the search stops and says so (LUS9002)",
    ),
    (
        "luminus_terms/src/form.rs",
        &["BINDERS"],
        "a bound: the binders of a declared former a polarity can be stated of, three bits \
         each in one word; naming one past it is LUS1015",
    ),
];

#[test]
fn every_recursion_passes_a_guard_or_is_listed() {
    let mut found = BTreeSet::new();
    for file in sources() {
        let text = std::fs::read_to_string(&file).expect("a source is read");
        let rules = name_of(&file).starts_with("luminus_rules/");
        for function in unguarded_cycles(&strip(&text), rules) {
            found.insert(format!("{} {function}", name_of(&file)));
        }
    }
    let listed: BTreeSet<String> = RECURSIONS
        .iter()
        .map(|(name, _)| (*name).to_owned())
        .collect();
    let new: Vec<_> = found.difference(&listed).collect();
    let gone: Vec<_> = listed.difference(&found).collect();
    assert!(
        new.is_empty() && gone.is_empty(),
        "recursions that pass no guard and are not listed: {new:?}\n\
         listed and not found: {gone:?}"
    );
}

#[test]
fn every_constant_is_said_a_bound_or_not() {
    let mut found = BTreeSet::new();
    for file in sources() {
        let text = std::fs::read_to_string(&file).expect("a source is read");
        for constant in integer_constants(&strip(&text)) {
            found.insert(format!("{} {constant}", name_of(&file)));
        }
    }
    let listed: BTreeSet<String> = CONSTANTS
        .iter()
        .flat_map(|(file, names, _)| names.iter().map(move |name| format!("{file} {name}")))
        .collect();
    let new: Vec<_> = found.difference(&listed).collect();
    let gone: Vec<_> = listed.difference(&found).collect();
    assert!(
        new.is_empty() && gone.is_empty(),
        "integer constants not listed: {new:?}\nlisted and not found: {gone:?}"
    );
}

#[test]
fn each_table_read_by_place_is_checked_at_a_role() {
    let crates = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let read = |path: &str| std::fs::read_to_string(crates.join(path)).expect("a source is read");
    let mut tables = Vec::new();
    // The enums of `enumeration!`, a name alone on its line before `{`.
    let enumerations = strip(&read("luminus_values/src/enumerations.rs"));
    let mut rest = enumerations.as_str();
    while let Some(at) = rest.find("enumeration! {") {
        rest = &rest[at + "enumeration! {".len()..];
        let name: String = rest
            .trim_start()
            .chars()
            .take_while(|c| c.is_alphanumeric())
            .collect();
        tables.push(name);
    }
    // The tables of `constructors!`, `Name of Field:`.
    let nodes = strip(&read("luminus_conversion/src/layout_node.rs"));
    for line in nodes.lines() {
        if let Some((name, field)) = line.trim().split_once(" of ")
            && field.ends_with(':')
            && name.chars().all(char::is_alphanumeric)
        {
            tables.push(name.to_owned());
        }
    }
    assert!(tables.len() >= 8, "the tables are found: {tables:?}");
    let roles = strip(&read("luminus_names/src/role_table.rs"));
    let checked = body_of(&roles, "\nroles! ").expect("the role table names the tables");
    let unchecked: Vec<_> = tables
        .iter()
        .filter(|name| {
            !checked.contains(&format!("{name}::NAMES"))
                && !checked.contains(&format!("{name}::<Value>::NAMES"))
        })
        .collect();
    assert!(
        unchecked.is_empty(),
        "tables of constructors read by place that no role checks: {unchecked:?}"
    );
}

/// Each place where a pattern that decides a question is matched, by its
/// file and the innermost function around it, that is no place the
/// table lists. And each listed place where it is not. `within` is the
/// prefixes of the files read, split by `|`.
fn decided(pattern: &str, within: &str, places: &[(&str, &str)]) -> (Vec<String>, Vec<String>) {
    let mut found = BTreeSet::new();
    for file in sources() {
        let name = name_of(&file);
        if !within.split('|').any(|prefix| name.starts_with(prefix)) {
            continue;
        }
        let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
        let functions = functions(&text);
        let mut from = 0;
        while let Some(at) = text[from..].find(pattern) {
            let at = from + at;
            from = at + pattern.len();
            let around = functions
                .iter()
                .filter(|(_, open, close)| *open < at && at < *close)
                .min_by_key(|(_, open, close)| close - open)
                .map_or("the module", |(function, _, _)| function.as_str());
            found.insert(format!("{name} {around}"));
        }
    }
    let listed: BTreeSet<String> = places
        .iter()
        .map(|(place, _)| (*place).to_owned())
        .collect();
    (
        found.difference(&listed).cloned().collect(),
        listed.difference(&found).cloned().collect(),
    )
}

/// One question is answered in one place (`CLAUDE.md`, One
/// implementation of each thing): each pattern below decides one, and
/// is matched only in the places listed, each with why it may. A new
/// function that decides the question by hand fails here until it asks
/// the one that answers it, or says what other question it asks.
#[test]
fn each_question_is_decided_where_it_is_listed() {
    let mut unlisted = Vec::new();
    let mut gone = Vec::new();
    for (pattern, within, places) in DECIDERS {
        let (new, old) = decided(pattern, within, places);
        unlisted.extend(new.into_iter().map(|place| format!("{pattern}: {place}")));
        gone.extend(old.into_iter().map(|place| format!("{pattern}: {place}")));
    }
    assert!(
        unlisted.is_empty() && gone.is_empty(),
        "a question decided where it is not listed: {unlisted:#?}\nlisted and not found: {gone:#?}"
    );
}

/// Who may name a wait of the checker instead of passing it up, and who
/// may force one (`compiler/architecture.md`, Unknowns). A step that meets
/// an unknown not solved yet gives `Stop::Waits` of it, which `?` passes
/// up (`luminus_checker_state`, `checker.rs`, `Stop`); 26 of the
/// compiler's fixes were a wait read as "no" or "in doubt", one reader at
/// a time. So each function that matches a wait is listed here with why it
/// may: it keeps the work where it stopped, it is a boundary the text
/// names, or the text has the answer taken there. The rules' own wait,
/// `Refusal::Stuck`, is read in the checker only where its refusal is the
/// checker's answer to a question the rules answer, each listed too; every
/// other reader goes through `?` or a way of `Reading`, which make it
/// `Stop::Waits`. A new reader fails here until it is listed with its
/// reason.
const WAITS: &[(&str, &[(&str, &str)])] = &[
    (
        "Stop::Waits",
        &[
            (
                "luminus_checker_state/src/checker.rs free failing",
                "a wait out of a part that may fail is no failure: it passes up as it came, with what the walk did kept, since what waits is kept where it stopped and taken up from there (`language/errors.md`, What a run reports)",
            ),
            (
                "luminus_checker/src/meetings.rs free decided_if_read",
                "the type expected is read for the scrutinee as written where the `match` is read (`language/syntax.md`, Refinement: its occurrences in the expected type, as written, are read as the constructor): what is not known yet holds no occurrence of it",
            ),
            (
                "luminus_checker/src/meetings.rs free decided_unless_carried",
                "a join point whose class waits is read as one that carries nothing used once, as before it was read: what a call of it gives is read where it stands",
            ),
            (
                "luminus_checker_tokens/src/motives.rs free motive_read_off",
                "a type expected that holds what is not known yet is read as it stands: the motive is constant, and the rules fit each branch to it",
            ),
            (
                "luminus_checker/src/decide.rs free decided_of",
                "the keeper of `decide(P)` whose head waits: every head down a chain of `Not` is read before anything is written, and the step is kept with `P` walked (`Step::Decide`)",
            ),
            (
                "luminus_checker/src/expression.rs free number_expected",
                "a type expected not known yet expects no number: the form's own type fits it, and fixes it (`checked`)",
            ),
            (
                "luminus_checker/src/places.rs free holds_address",
                "a value whose type is not known yet holds no address here: its step is a projection, which waits on the type where it reads its field",
            ),
            (
                "luminus_checker_tokens/src/lib.rs free asked_empty",
                "a type not known yet asks no cell empty here, as before it is read: the search reads the type where it runs",
            ),
            (
                "luminus_checker/src/expression.rs free check_inferred",
                "a type expected not known yet is no some-type: the form's own type fits it, and fixes it (`checked`)",
            ),
            (
                "luminus_checker/src/expected_types.rs free compared",
                "a text of a role's expected type that does not check is not read (`Fit::TextUnread`), and one that waits waits",
            ),
            (
                "luminus_checker/src/expected_types.rs free part_fits",
                "the probe of a role's expected type answers whether the two fit: a wait passes up once the statement it set aside is back",
            ),
            (
                "luminus_checker/src/functions.rs free warn_defaults",
                "LUS2053 is said where no stage can answer a binder (`language/syntax.md`, What is left out): where whether one can waits, nothing is said",
            ),
            (
                "luminus_checker/src/measure.rs free operand",
                "an operand of a test that reads what the head does not hold is no candidate (`language/values.md`, How it ends), and one that waits waits",
            ),
            (
                "luminus_checker/src/statements.rs free unit_where_known",
                "a type not known yet is neither the unit nor another: the value of the block is checked against the type expected, which solves it or refuses (`language/syntax.md`, Blocks)",
            ),
            (
                "luminus_checker_asking/src/actions.rs free settle",
                "a statement reserved in front whose part was never walked stands in a statement that failed and said why: what it waits on says nothing more",
            ),
            (
                "luminus_checker/src/call.rs free hole",
                "a `_` whose class waits asks a value: it is a hole, which waits as any other where its statement ends",
            ),
            (
                "luminus_checker/src/definition.rs free block_end_said",
                "where the block ends, what a field of a `type` waits on was said where the field was written",
            ),
            (
                "luminus_checker/src/definition.rs free state_instance",
                "the slot of an instance is read where its declaration stands, at the top level, as written: a type whose head waits names no trait and no former",
            ),
            (
                "luminus_checker/src/expression.rs free builds",
                "a constructor whose class waits counts its entries, as an erased one does too, and the rules judge the class once it is known",
            ),
            (
                "luminus_checker/src/loops.rs free invariant_erased",
                "an invariant whose class waits is judged by the rules once it is known, as every binder of the loop's function",
            ),
            (
                "luminus_checker/src/measure.rs free below",
                "a column of the measure whose decision waits is not ruled out: kept as one, and `decide` presses it where the text has the measure decided (`Boundary`)",
            ),
            (
                "luminus_checker/src/measure.rs free step_at",
                "an order of the measure whose step waits is not chosen: another order may go down, and `decide` presses what waits where the text has the measure decided",
            ),
            (
                "luminus_checker/src/waits.rs free named",
                "a quiet probe whether an observation's signal is one a loop names, taken back whole: one that waits shows no wait, and the call's measure must go down",
            ),
            (
                "luminus_checker_asking/src/unify.rs free stuck_on",
                "a binder of the scope whose reading waits is stuck on what it waits on, and entered again once that is solved (`entered_scope`)",
            ),
            (
                "luminus_checker/src/servers.rs free decided",
                "a quiet probe whether a turn made progress, taken back whole: one that waits shows no progress, and the call's measure must go down",
            ),
            (
                "luminus_checker_asking/src/heads.rs free where_it_stands",
                "the door of a loop's head: a reading that waits on a part of a head that waits keeps that part and reads again, and passes the wait up otherwise",
            ),
            (
                "luminus_checker_asking/src/instances.rs free from_table",
                "the table answers a slot as it stands: one whose slot waits gives way to the stages after it, a hypothesis that unifies among them (`language/syntax.md`, A proposition left out)",
            ),
            (
                "luminus_checker_asking/src/unify.rs free answered_by_search",
                "a binder whose class waits is the search's, which waits for it (`language/tokens.md`, Where the search runs)",
            ),
            (
                "luminus_checker_asking/src/unify.rs free inverted_any",
                "a pair whose inversion waits is not inverted: it stays owed, and is asked again once what it waits on is solved",
            ),
            (
                "luminus_checker_asking/src/unify.rs free owed_at_last",
                "a comparison asked at last that still waits stays owed, the rules' row its keeper",
            ),
            (
                "luminus_checker_asking/src/unify.rs free solved_with",
                "a pair whose solution waits stays owed, the rules' row its keeper",
            ),
            (
                "luminus_checker_report/src/blame.rs free blame",
                "a wait is no refusal, and passes up; where the definition ends nothing more is solved, and it is LUS2002 at the place blamed",
            ),
            (
                "luminus_checker_report/src/blame.rs free blame_ended",
                "the one place a wait no place kept is said: a fault of the compiler where a statement ends",
            ),
            (
                "luminus_checker_search/src/deciders.rs free quietly",
                "an attempt of a goal asked quietly: a wait on an unknown it made waits on nothing that outlives it, and any other passes up once it is given up",
            ),
            (
                "luminus_checker_search/src/deciders.rs free written",
                "a proof the rules refuse for what it waits on is not written where the hole stands: the driver asks the decider of the head",
            ),
            (
                "luminus_checker_search/src/judgment.rs free refused",
                "the walk of a judgment that waits answers the driver of deciders, which weighs it among the deciders (`deciders.rs`, `Answer`)",
            ),
            (
                "luminus_checker_state/src/checker.rs free escaped",
                "an escape of a solution that waits is a wait",
            ),
            (
                "luminus_checker_state/src/checker.rs free stopped",
                "an attempt a wait ended is given up, and the wait handed on",
            ),
            (
                "luminus_checker_state/src/checker.rs free waits",
                "the one maker of a wait of the checker",
            ),
            (
                "luminus_checker_tokens/src/address.rs free compare",
                "a token whose address waits answers nothing where another is the same, as one in doubt; where none answers the request waits on it (`by_address`)",
            ),
            (
                "luminus_checker_tokens/src/called.rs free left_out",
                "a binder whose class waits is asked of the search, or left out as a binder the search answers once its type is a token's (`language/tokens.md`, Where the search runs)",
            ),
            (
                "luminus_checker_tokens/src/called.rs free one_token",
                "a binder whose class waits is no token given last: it is asked of the search where its statement ends",
            ),
            (
                "luminus_checker_tokens/src/cases.rs free under_each_case",
                "the wait of the scrutinee passed around the door of a loop's head, and up",
            ),
            (
                "luminus_checker_tokens/src/in_front.rs free taken_apart",
                "the probe that keeps the parts of a head a statement reads: what it still waits on, the rule reads again where the statement is written, and waits there",
            ),
            (
                "luminus_checker_tokens/src/lib.rs free answered",
                "the keeper of a request of a call: its moves kept in a place, or the request where its binder is asked again",
            ),
            (
                "luminus_checker_tokens/src/facts.rs free facts_answering",
                "inside a loop whose head waits the search reads where it stands, and a step woken there is taken up only where the loop's statement ends (`request.rs`, `not_known_inside_a_loop`)",
            ),
            (
                "luminus_checker_tokens/src/lib.rs free contradicts",
                "inside a loop whose head waits the search reads where it stands, and a step woken there is taken up only where the loop's statement ends (`request.rs`, `not_known_inside_a_loop`)",
            ),
            (
                "luminus_checker_tokens/src/lib.rs free contradicts_where_paths_meet",
                "where paths meet a path is reached by no value only where its hypotheses are proved to contradict (`language/tokens.md`, Where the hypotheses contradict)",
            ),
            (
                "luminus_checker_tokens/src/lib.rs free find_among",
                "a later request presses the claim it reads, and waits for it only where that fixes nothing (`language/tokens.md`, A request that waits)",
            ),
            (
                "luminus_checker_tokens/src/lib.rs free found",
                "the keeper of a request of a statement: its moves kept in a place in front of the statement",
            ),
            (
                "luminus_checker_tokens/src/lib.rs free now_or_waits",
                "a request blocked by a claim waits on what the claim's request waits on, the unknown pressing can fix",
            ),
            (
                "luminus_checker_tokens/src/lib.rs free requests",
                "a binder whose class waits is a request that waits for it",
            ),
            (
                "luminus_checker_tokens/src/lib.rs free search_call",
                "a request whose count of candidates waits is not known to be answered by one: it is answered in turn with the rest, where its own search waits (`answered`)",
            ),
            (
                "luminus_checker_tokens/src/lib.rs free shared",
                "a request whose source waits is kept, its moves in a place, and answered once that is solved",
            ),
            (
                "luminus_checker_tokens/src/moves.rs free part_compared",
                "not proved the same where that waits, the part may still be proved below: the comparison waits only where it is not",
            ),
            (
                "luminus_checker_tokens/src/moves.rs free part_taken",
                "a comparison that waits keeps the token chosen with the wait, which the request is deferred with (`Found::Deferred`)",
            ),
            (
                "luminus_checker_tokens/src/proof_casts.rs free decided_goal",
                "the keeper of a cast's proof that waits: a hole the stages decide once what it read is solved",
            ),
            (
                "luminus_checker_tokens/src/relation.rs method proved",
                "a decision of two addresses that waits is kept while the others are asked, one of which may decide the two; where none does, the relation waits (`not_proved`)",
            ),
            (
                "luminus_checker_tokens/src/request.rs free decided",
                "asked whether two are apart, one not proved the same is asked that next: proved apart, the wait does not matter",
            ),
            (
                "luminus_checker_tokens/src/request.rs free same_part",
                "where paths meet a part is kept only where it is proved the same on every path, and opens otherwise (`language/syntax.md`, Where paths meet, Parts that differ)",
            ),
            (
                "luminus_checker_tokens/src/sliced.rs free forgotten_at",
                "forgetting a cell that turns out empty loses nothing: a decision that waits answers as one that did not prove it",
            ),
            (
                "luminus_checker_tokens/src/sliced.rs free edge_of_token",
                "the token was chosen where a decision that waits keeps the request waiting; where its moves are written an edge not decided yet is not proved the token's, and is cut, as before the arithmetic was asked",
            ),
            (
                "luminus_checker_tokens/src/sliced.rs free gathered_whole",
                "a comparison that waits keeps the token chosen with the wait, as a part's does (`moves.rs`, `part_taken`)",
            ),
            (
                "luminus_checker_tokens/src/stages.rs free answer_all",
                "a choice of a hypothesis that waits where the statement ends answers nothing: the next is tried, and what stays open is said where the definition ends (`language/syntax.md`, A proposition left out)",
            ),
            (
                "luminus_checker_tokens/src/stages.rs free propositions_with_unknowns",
                "a proposition whose type waits where the statement ends stays open, and is said where the definition ends (`language/syntax.md`, A proposition left out)",
            ),
            (
                "luminus_checker_tokens/src/stages.rs method of",
                "a type whose class waits is no token's to the stages of a value, which read it as it stands and each give way where it waits (`one_value`, `from_table`), as it was read before",
            ),
            (
                "luminus_checker_tokens/src/stages.rs free one_value",
                "a type that waits has no one value as it stands: the stage gives way to those after it, as one of a type of several values does",
            ),
            (
                "luminus_checker_tokens/src/stages.rs free pressed",
                "the one driver that forces what a step waits on, at a boundary the text names (`Boundary`)",
            ),
            (
                "luminus_checker_tokens/src/stages.rs free staged",
                "the wait of a stage passed past its blame, to the driver of stages that keeps it",
            ),
            (
                "luminus_checker_tokens/src/stages.rs free stages",
                "the one keeper of a stage that waits: kept on the unknown it waits on, and run again once it is solved",
            ),
            (
                "luminus_checker_tokens/src/stages.rs free token",
                "the wait of the stage of the search passed past its blame, to the driver of stages that keeps it, and a request taken up that still waits kept again",
            ),
            (
                "luminus_checker_tokens/src/waiting.rs free blocking",
                "a claim blocks at an address not proved apart (`language/tokens.md`, A request that waits): one whose decision waits is not",
            ),
        ],
    ),
    (
        "Refusal::Stuck",
        &[
            (
                "luminus_checker/src/rows.rs free fits_wait",
                "the unknown a probe of a constructor meets is the answer of the question the walk asks before the rule of a `match`, which then waits on it",
            ),
            (
                "luminus_checker_report/src/blame.rs free blame",
                "the refusal of a `Refused`, which is never a wait",
            ),
            (
                "luminus_checker_state/src/checker.rs method from",
                "the one place the checker reads the rules' wait, as `Stop::Waits`",
            ),
            (
                "luminus_checker_state/src/checker.rs method wrong",
                "a `Refused` is never a wait",
            ),
            (
                "luminus_checker_asking/src/unify.rs free solved_with",
                "the refusal of a `Refused`, which is never a wait: what is not `Wrong` is malformed there",
            ),
        ],
    ),
    (
        "Escape::Waits",
        &[
            (
                "luminus_checker/src/meetings.rs free decide",
                "where the solution of a part cannot be written, the two are compared, which waits where it must",
            ),
            (
                "luminus_checker_asking/src/heads.rs free solve",
                "the decision of a head is made where its paths meet (`language/values.md`, The carried type): a candidate whose solution cannot be written there is none, and the part follows the next",
            ),
            (
                "luminus_checker_asking/src/unify.rs free deeper_solved",
                "the first of two ways to solve a pair: where the deeper unknown cannot be solved, the pair is solved the other way, which waits where it must",
            ),
            (
                "luminus_checker_asking/src/unify.rs free solved_with",
                "a pair whose solution waits stays owed, the rules' row its keeper",
            ),
            (
                "luminus_checker_search/src/deciders.rs free written",
                "a proof whose solution waits on another unknown is written once that is solved; one that waits on its own hole is refused",
            ),
            (
                "luminus_checker_search/src/decided.rs free closed_goal",
                "the goal of a decided term is written before it is searched: where writing it waits on another unknown, the hole waits on it, as a proof that waits does in `written`",
            ),
            (
                "luminus_checker_state/src/checker.rs free escaped",
                "an escape of a solution that waits is a wait",
            ),
        ],
    ),
];

/// Who may make a boundary, the value forcing takes
/// (`luminus_checker_tokens`, `stages.rs`, `Boundary`): each maker by the
/// places the text names it for, so a step at none of them cannot force
/// what it reads, and waits. A new maker fails here until it is listed
/// with the place of the text it stands at. A boundary made in the crate
/// that owns `Boundary` is private to it (`claim_read`, and the one of
/// `decided_for_the_block`); the others are made in `luminus_checker`,
/// which no privacy of another crate can narrow to one module, so this
/// list keeps them. Who reads what a statement decides for the rest of
/// its block through the one door of such a reading,
/// `decided_for_the_block`, is listed too, each with the decision of the
/// text it reads: there a wait on what only a later statement fixes is
/// LUS2002, so a reading that may wait does not pass through it. The
/// programs `*_fixed_later.lus` of `tests/` show each decision.
const BOUNDARIES: &[(&str, &[(&str, &str)])] = &[
    (
        "Boundary::statement_ends(",
        &[
            (
                "luminus_checker/src/places.rs free known_read",
                "a read is bound in front, a statement of its own (`language/syntax.md`, Blocks)",
            ),
            (
                "luminus_checker/src/ends.rs method boundary",
                "the end of a statement, read off what it settled (`Settled`): the rows of a `match` or of a binding by a pattern take the scrutinee apart there, and what follows reads what they take apart",
            ),
        ],
    ),
    (
        "Boundary::definition_ends(",
        &[(
            "luminus_checker/src/measure.rs free walk_part",
            "the measure of a definition that calls itself, decided where its cycle is walked",
        )],
    ),
    (
        "Boundary::paths_meet(",
        &[
            (
                "luminus_checker/src/loops.rs free owed_at_entry",
                "the entry of a loop is a path of its meeting (`language/values.md`, The carried type)",
            ),
            (
                "luminus_checker/src/measure.rs free ends",
                "the measure of a loop, decided over its calls, the paths of its meeting (`language/values.md`, The carried type)",
            ),
            (
                "luminus_checker/src/meetings.rs free pressed",
                "what a path leaves is read where paths meet (`language/tokens.md`, A request that waits)",
            ),
            (
                "luminus_checker/src/meetings.rs free request",
                "what crosses an end of a meeting is asked where paths meet",
            ),
            (
                "luminus_checker/src/root_module.rs free left",
                "an exit of the body of `main` is a path of the end of its body",
            ),
            (
                "luminus_checker/src/loops.rs free call_loop_at_entry",
                "the call of a loop at its entry, once every exit is walked, reads the class of the result they fixed",
            ),
        ],
    ),
    (
        "decided_for_the_block(",
        &[
            (
                "luminus_checker/src/places.rs free has_cell",
                "whether a local has a cell, read where the statement that binds it ends (`language/syntax.md`, Unification; `memory.md`, A local with an address)",
            ),
            (
                "luminus_checker/src/places.rs free fields_held",
                "where a write through a path of a local reaches, read where the write's statement ends (`language/syntax.md`, Unification; Blocks, Writes)",
            ),
            (
                "luminus_checker/src/places.rs free taken",
                "whether a value indexed in no place has a cell, an array's, read where its statement ends (`language/syntax.md`, Unification; `memory.md`, Paths)",
            ),
            (
                "luminus_checker/src/loops.rs free used_once",
                "what a loop carries of the locals around it, read where the loop begins (`language/syntax.md`, Unification; `values.md`, `loop`, Tokens)",
            ),
            (
                "luminus_checker/src/statements.rs free statement",
                "how a binding by a pattern takes its value apart, read where the statement of its value ends (`language/syntax.md`, Unification; `match`, The scrutinee)",
            ),
        ],
    ),
    (
        "Boundary::claim_read(",
        &[(
            "luminus_checker_tokens/src/lib.rs free find_among",
            "a later request reads what an earlier one that waits takes (`language/tokens.md`, A request that waits)",
        )],
    ),
];

/// Each wait of the checker is `Stop::Waits`, and passes up by `?`. An
/// enum of the checker with a variant of its own that waits, named
/// `Waits`, `Waiting`, `Blocked`, `Deferred` or `Stuck`, is listed here,
/// by its file and its name, with why the wait is no `Stop::Waits` there.
/// A new one fails here until it is listed.
const WAITING_ENUMS: &[(&str, &str)] = &[
    (
        "luminus_checker/src/measure.rs Down",
        "a column of the measure that waits is not ruled out: every column is weighed before the measure waits, as every candidate is tried (`language/values.md`, How it ends); `decide` presses it at its boundary",
    ),
    (
        "luminus_checker/src/measure.rs NotBelow",
        "as `Down`: what one call does under a column",
    ),
    (
        "luminus_checker_asking/src/unify.rs AtLast",
        "a comparison asked at last that still waits stays owed: the rules' row is its keeper",
    ),
    (
        "luminus_checker_asking/src/unify.rs Solving",
        "a pair whose solution waits stays owed: the rules' row is its keeper",
    ),
    (
        "luminus_checker_search/src/deciders.rs Answer",
        "a decider's answer, one of several the one driver weighs: a decider that waits does not stop another from proving the goal",
    ),
    (
        "luminus_checker_search/src/deciders.rs Opened",
        "a step of the one driver, whose wait becomes the hole's outcome",
    ),
    (
        "luminus_checker_search/src/deciders.rs Outcome",
        "the one driver's outcome for a hole, which each of its three readers turns into `Stop::Waits`, keeps as a hole left to the stages, or reads as open where the definition ends",
    ),
    (
        "luminus_checker_search/src/deciders.rs Unproved",
        "an `Answer` out of an attempt given up, weighed as that one is",
    ),
    (
        "luminus_checker_search/src/deciders.rs Written",
        "a step of the one driver, whose wait becomes the hole's outcome",
    ),
    (
        "luminus_checker_state/src/checker.rs Stop",
        "the one representation of a wait of the checker",
    ),
    (
        "luminus_checker_tokens/src/lib.rs Answer",
        "a request deferred with the token it chose, which the call keeps where its binder is asked again (`waiting.rs`, `deferred_here`)",
    ),
    (
        "luminus_checker_tokens/src/lib.rs Found",
        "a wait that carries the token chosen, as Agda's `Blocked` carries its value: its keepers claim the token, every other reader passes it up",
    ),
    (
        "luminus_checker_tokens/src/moves.rs Taken",
        "a wait that carries the token chosen, which the request is deferred with (`Found::Deferred`)",
    ),
];

#[test]
fn a_wait_is_named_where_it_is_listed() {
    let mut unlisted = Vec::new();
    let mut gone = Vec::new();
    for (pattern, places) in WAITS.iter().chain(BOUNDARIES) {
        let (new, old) = decided(pattern, "luminus_checker", places);
        unlisted.extend(new.into_iter().map(|place| format!("{pattern}: {place}")));
        gone.extend(old.into_iter().map(|place| format!("{pattern}: {place}")));
    }
    assert!(
        unlisted.is_empty() && gone.is_empty(),
        "a wait named or a boundary made where it is not listed: {unlisted:#?}\nlisted and not found: {gone:#?}"
    );
}

/// Who reads a value as it stands where a question of its head is asked
/// (`luminus_values`, `AsItStands`). A rule that reads the head of a type
/// asks it of `Settled` (`luminus_conversion`, `weak_head.rs`), which only
/// the opening that passes the wait up makes, so a "no" there is a "no"
/// under every solution. Reading the value as it stands says "no" of an
/// unknown not solved yet: each reader that does is listed with why the
/// value as it is now is the answer.
const AS_IT_STANDS: &[(&str, &str)] = &[
    (
        "luminus_checker/src/tuples.rs free tuple_of_its_fields",
        "the local a bare name in a field holds, forced: a value that is no local, an unknown among them, holds none",
    ),
    (
        "luminus_checker/src/environment.rs free binder",
        "the sort the callee declares the type of a lambda's environment at (`Kept: tracked Type = _`), as written: a sort not known is no such declaration, and the binder is walked as any other",
    ),
    (
        "luminus_checker/src/ends.rs free finished",
        "the words of an error where a statement ends: a type expected that is an unknown at its head gives none",
    ),
    (
        "luminus_checker_search/src/contents.rs free by_fields",
        "the record `rep` gives, at its weak head: a value that is no tuple is not this decider's (a finding: where it is an unknown the decider could wait)",
    ),
    (
        "luminus_checker_tokens/src/moves.rs free value_operand",
        "a function or a tuple is an operand as it is; any other value, an unknown among them, is walked as a part",
    ),
    (
        "luminus_checker_tokens/src/mend.rs free named_tokens",
        "the tokens a shell names, each the local written there: a piece that is no local, an unknown among them, names no token held",
    ),
    (
        "luminus_checker_tokens/src/waiting.rs free place_written",
        "whether the term a step gave is a name already, as written: any other term, an unknown among them, is bound by a name",
    ),
    (
        "luminus_typing/src/typed.rs method value",
        "whether the value kept of a part is still the suspension of its term: a question of the value as kept, not of its head",
    ),
    (
        "luminus_checker/src/expression.rs free expected_kind",
        "the type a function is walked against, where it is a function type: an unknown expected is none, and the function's own type solves it, as the rule of a function does not wait (`luminus_rules`, a function type holds its kind)",
    ),
    (
        "luminus_checker/src/functions.rs free open_binder",
        "the type a function is walked against, where it is a function type: an unknown expected is none, and the function's own type solves it, as the rule of a function does not wait (`luminus_rules`, a function type holds its kind)",
    ),
    (
        "luminus_checker/src/expression.rs free taken_out",
        "the words of a message: whether the type of a field is a type parameter, as it stands",
    ),
    (
        "luminus_checker/src/rows.rs free written",
        "the value of a scrutinee as it was walked: whether it is a variable with no value is a question of its form, and a part the ends leave different is read back over one (`meetings.rs`, `read_back`)",
    ),
    (
        "luminus_checker/src/rows.rs method alias_bound_first",
        "the value of a place of the rows, as made: the scrutinee, the local a binder bound or a field of one; whether it is a local of the scope is a question of its form",
    ),
    (
        "luminus_checker/src/rows.rs method mention",
        "the value of a place of the rows, as made: the scrutinee, the local a binder bound or a field of one; whether it is a local of the scope is a question of its form",
    ),
    (
        "luminus_checker/src/rows.rs method stood_for",
        "the value of a place of the rows, as made: the scrutinee, the local a binder bound or a field of one; whether it is a local of the scope is a question of its form",
    ),
    (
        "luminus_checker/src/rows.rs method bind_place",
        "the value of a place of the rows, as made: the scrutinee, the local a binder bound or a field of one; whether it is a local of the scope is a question of its form",
    ),
    (
        "luminus_checker_tokens/src/address.rs free at_address",
        "the root an address is kept by, as it stands, as the hypotheses of the scope keep it (`luminus_checker_asking`, `addresses.rs`, `key`)",
    ),
    (
        "luminus_checker_tokens/src/fuel.rs free at_call",
        "the callee as written: a join point a fuel was found for is called by its name",
    ),
    (
        "luminus_checker_tokens/src/in_front.rs free through",
        "whether the value of a part is a name of the scope, as made: a value that waits names none",
    ),
    (
        "luminus_checker_tokens/src/relation.rs free linked_roots",
        "the root an address is kept by, as it stands, as the links in scope keep it (`luminus_checker_asking`, `addresses.rs`, `key`)",
    ),
    (
        "luminus_checker_search/src/decided.rs free read_locals",
        "the proof of each hypothesis of a branch, as made: a variable, or a path of one, which reads none",
    ),
    (
        "luminus_checker_search/src/equality.rs free same_stuck",
        "whether a step gave back the value it was given, made again: two values compared by their form",
    ),
    (
        "luminus_checker_search/src/token_facts.rs free at_address",
        "the root an address is kept by, as it stands, as the hypotheses of the scope keep it (`luminus_checker_asking`, `addresses.rs`, `key`)",
    ),
    (
        "luminus_checker_asking/src/addresses.rs free key",
        "the root a token is kept by, as it stands: keeping it reads nothing of a part of a loop's head, and an unknown there is read below (`waits_on`)",
    ),
    (
        "luminus_checker_asking/src/token_requests.rs free headed",
        "the head of a token type: an unknown has none, which the request waits on",
    ),
    (
        "luminus_checker_asking/src/token_requests.rs free read",
        "the roles of the binders of the head of a token type, each as it stands: a binder of a type not known yet plays no role in the request (a finding: the request could wait on it)",
    ),
    (
        "luminus_checker_asking/src/unify.rs free address_link",
        "an equation of two addresses, read as it stands as the call it reads is (`shapes::Stands::AsItStands`)",
    ),
    (
        "luminus_checker_asking/src/unify.rs free entered_scope",
        "whether a token of the scope is the mark of a cell in the frame: a type not known yet is no mark, as a token is read by its head where it is asked (`token_head`)",
    ),
    (
        "luminus_checker_asking/src/unify.rs free inverse",
        "the arguments of a pattern are variables as they stand: an unknown there is no pattern, and the pair stays blocked",
    ),
    (
        "luminus_checker_asking/src/unify.rs free spine",
        "the arguments of a pattern are variables as they stand: an unknown there is no pattern, and the pair stays blocked",
    ),
    (
        "luminus_checker_asking/src/unify.rs free named_field",
        "the variable a statement that opens a record defines a field to hold, as it wrote it: a field that is no local, an unknown among them, names none",
    ),
    (
        "luminus_rules/src/copies.rs method copy_call",
        "the head of a call a copy walks, as it stands: an unknown there is read by its type (`type_of_waiting`), as every head that is no function",
    ),
    (
        "luminus_rules/src/positive.rs method strictly",
        "positivity reads a type as written: an unknown is an arm of the `match` beneath the question, which waits on it",
    ),
    (
        "luminus_writer/src/applied.rs method tuple_fitted",
        "a type not known yet is checked as the rules check it (`written_fitted`), which waits on it",
    ),
    (
        "luminus_writer/src/proof.rs method head_type",
        "the value of a proof the search found, as written",
    ),
    (
        "luminus_count/src/action.rs method known",
        "the verdict of a value, an argument or a part, as it stands: an unknown there is read `NoTerm`, the verdict that claims the least; the callee of a call comes settled (`Callee`)",
    ),
    (
        "luminus_count/src/constant.rs method static_cell",
        "a value as written, the call of the static cell or not",
    ),
    (
        "luminus_count/src/constant.rs method stuck_in_checker",
        "what the checker computes read to a value form: a value that waits on an unknown is stuck there (`StuckAt`)",
    ),
    (
        "luminus_count/src/log.rs method in_hand_value",
        "a value the program has in hand, read by its form: one not written with a constructor is no value in hand",
    ),
    (
        "luminus_typing/src/quote.rs method judged_at_its_site",
        "a value quote has forced, read by its form: one that is no call of a member at its arguments is no call judged at its site, and an unknown there is none",
    ),
    (
        "luminus_count/src/replay.rs method refined_fields",
        "each field a branch bound, the variable it made for it",
    ),
    (
        "luminus_count/src/replay.rs method through_refined",
        "the field a branch bound, the variable it made for it",
    ),
    (
        "luminus_count/src/replay/compiled.rs method definition_named",
        "the callee as written, read where the replay reads a finished statement",
    ),
    (
        "luminus_count/src/replay/compiled.rs method demanded",
        "a declared type, read where the replay reads a finished statement",
    ),
    (
        "luminus_conversion/src/calls.rs method outer_result",
        "the callee as written: an unknown there is a function the table of instances gives once the arguments are typed, which the call cannot wait for (a finding: the driver would have to ask it again)",
    ),
    (
        "luminus_conversion/src/checked.rs method chosen_at_compile_time",
        "whether a binder's type is a sort or a family of types, read where a binder is entered or the replay reads a finished statement: a type not known yet is not chosen (a finding: the rule of a binder could wait)",
    ),
    (
        "luminus_conversion/src/checked.rs method value_form_here",
        "a value the checker's run computed, read as written",
    ),
    (
        "luminus_conversion/src/class.rs method class_under_tracked",
        "a type handed to the walk, whose shape of a type that waits (`Shape::Unknown`) each property answers",
    ),
    (
        "luminus_conversion/src/class.rs method counted_class",
        "a type handed to the walk, whose shape of a type that waits (`Shape::Unknown`) each property answers",
    ),
    (
        "luminus_conversion/src/class.rs method kind_found",
        "a result not known yet is read by the class, which the walk answers",
    ),
    (
        "luminus_conversion/src/class.rs method held_local",
        "the value a local was taken from, written by the rule that took it, read as the local it is where it is one",
    ),
    (
        "luminus_conversion/src/goals.rs method read_through",
        "a variable with a value is read through it; any other value is what it is",
    ),
    (
        "luminus_conversion/src/judgment.rs method facts_among",
        "a variable in scope, the local its binder made",
    ),
    (
        "luminus_conversion/src/judgment.rs method depth_bound",
        "the call of `<=` a fact's result reads to a step at a time, and its lower side at its weak head: one that waits on an unknown bounds no `depth`, and the reading, which states nothing of what waits, asks it of no part",
    ),
    (
        "luminus_conversion/src/known.rs method stated_mention",
        "a stated mention evaluated, of a block that stood: a member or a definition at its head",
    ),
    (
        "luminus_conversion/src/mentions.rs method mentions",
        "whether a value mentions a variable or a member, as written",
    ),
    (
        "luminus_conversion/src/numbers.rs method numeric",
        "a sign or a width not known yet is read as open (`Numeric::Fixed` with none), whose wait `numeric_waits` names",
    ),
    (
        "luminus_conversion/src/telescope.rs method record_read",
        "the type the row of an equality stands for, read as the equality was",
    ),
    (
        "luminus_conversion/src/unify.rs method unify_step",
        "two values whose heads the `match` read, each a member applied: one not written with a constructor waits (`Step::Waits`)",
    ),
    (
        "luminus_conversion/src/walk.rs method branch_answer",
        "a branch read by the walk: a case again is the same `match`, any other value is read as a part",
    ),
    (
        "luminus_conversion/src/walk.rs method occurs_within",
        "whether a part occurs in a value, as written",
    ),
    (
        "luminus_conversion/src/walk.rs method walk_branches",
        "a scrutinee of no `type` known is read as a value that waits, which the walk answers",
    ),
    (
        "luminus_typing/src/call.rs method given_last",
        "whether the type of a written binder is a binder the call leaves out, read over the callee's telescope, whose binders are variables: an unknown at the head is none, and the entry is then read in its turn, where it waits as any part",
    ),
    (
        "luminus_typing/src/call.rs method mark_binder",
        "the declared type of `end_cell`, read where the callee is: the callee as written: an unknown there is a function the table of instances gives once the arguments are typed, which the call cannot wait for (a finding: the driver would have to ask it again)",
    ),
    (
        "luminus_typing/src/termination.rs method passed",
        "read where the open entries of the statement are filled (`take_mentions`), where the reading cannot wait",
    ),
    (
        "luminus_typing/src/termination.rs method progressed_cast",
        "read where the open entries of the statement are filled (`take_mentions`), where the reading cannot wait",
    ),
    (
        "luminus_typing/src/termination.rs method progressed_of",
        "read where the open entries of the statement are filled (`take_mentions`), where the reading cannot wait",
    ),
    (
        "luminus_typing/src/declarations.rs method class_declared",
        "the class a declared type writes: one that leaves its sort to find writes none, and the former fills it with its own type where it stands at it (`stands_at_declared`), which refuses a sort of another class",
    ),
    (
        "luminus_typing/src/declarations.rs method stands_at_declared",
        "a former at its declared type: two function types are compared binder for binder; any other pair, an unknown among them, is compared whole, which waits on it (`has_type_or_waits`)",
    ),
    (
        "luminus_typing/src/cells.rs method mentioned_before",
        "a binder of a frame holds the variable the frame made for it, or a value its caller gave or a field of the value it is read at, which names a field before it only where it is a variable",
    ),
    (
        "luminus_typing/src/entries.rs method scope_local",
        "a variable in scope, the local its binder made",
    ),
    (
        "luminus_typing/src/forms.rs method has_type_or_waits",
        "a sort found at a sort expected is read by its levels; any other pair, an unknown among them, goes to the comparison, which waits on it (`fit_or_waits`)",
    ),
    (
        "luminus_typing/src/forms.rs method infer_variable",
        "a variable in scope, the local its binder made",
    ),
    (
        "luminus_typing/src/forms.rs method named_in",
        "the value at the level of a name of the sequence, which its statement gave: the local whose level the writer sets where it is one",
    ),
    (
        "luminus_typing/src/holds.rs method fields_never_called",
        "a field the constructor declares a function type, whose call never stands where code has to end; the reading cannot wait, and drops its errors whole (a finding of the pilot)",
    ),
    (
        "luminus_typing/src/termination.rs method handed",
        "read where the open entries of the statement are filled (`take_mentions`), so no unknown is left to wait on",
    ),
    (
        "luminus_typing/src/termination.rs method waited_of",
        "the declared type of the member `known_member` found, read where the open entries of the statement are filled (`take_mentions`) and the reading cannot wait: a member that plays a role is declared before it is mentioned",
    ),
    (
        "luminus_typing/src/typed.rs method as_type",
        "a function type, a tuple type or a row is a type by its form; any other value, an unknown among them, is read by the rule of a type, which waits on it",
    ),
    (
        "luminus_typing/src/writes.rs method type_of_value",
        "a value read by its form once a value that waits was read above (`type_of_waiting`)",
    ),
];

/// The modules whose work is a value as it stands, any function of which
/// reads one so, each with why.
const AS_IT_STANDS_MODULES: &[(&str, &str)] = &[
    (
        "luminus_writer/src/rule_stands.rs",
        "whether a lemma states a rule, asked where its block is admitted, over types with no unknown left",
    ),
    (
        "luminus_typing/src/shape.rs",
        "the shape of a value as it stands, one level deep: the reading whoever writes a value back reads it through (`quote.rs`), which writes an unknown as itself",
    ),
    (
        "luminus_conversion/src/convert.rs",
        "the machine of conversion: a step of a comparison or of a decider's reading: an unknown it meets is noted (`Region::met`), and the one maker of \"apart\" or of a refutation answers blocked where its reading met one (`different_after`, `Failure::refuted`)",
    ),
    (
        "luminus_conversion/src/cast.rs",
        "a step of a comparison or of a decider's reading: an unknown it meets is noted (`Region::met`), and the one maker of \"apart\" or of a refutation answers blocked where its reading met one (`different_after`, `Failure::refuted`)",
    ),
    (
        "luminus_conversion/src/equality.rs",
        "a step of a comparison or of a decider's reading: an unknown it meets is noted (`Region::met`), and the one maker of \"apart\" or of a refutation answers blocked where its reading met one (`different_after`, `Failure::refuted`)",
    ),
    (
        "luminus_conversion/src/equation.rs",
        "a step of a comparison or of a decider's reading: an unknown it meets is noted (`Region::met`), and the one maker of \"apart\" or of a refutation answers blocked where its reading met one (`different_after`, `Failure::refuted`)",
    ),
    (
        "luminus_conversion/src/computation.rs",
        "a step of a comparison or of a decider's reading: an unknown it meets is noted (`Region::met`), and the one maker of \"apart\" or of a refutation answers blocked where its reading met one (`different_after`, `Failure::refuted`)",
    ),
    (
        "luminus_conversion/src/proposition.rs",
        "a step of a comparison or of a decider's reading: an unknown it meets is noted (`Region::met`), and the one maker of \"apart\" or of a refutation answers blocked where its reading met one (`different_after`, `Failure::refuted`)",
    ),
    (
        "luminus_conversion/src/rep.rs",
        "a step of a comparison or of a decider's reading: an unknown it meets is noted (`Region::met`), and the one maker of \"apart\" or of a refutation answers blocked where its reading met one (`different_after`, `Failure::refuted`)",
    ),
    (
        "luminus_conversion/src/floats.rs",
        "a step of a comparison or of a decider's reading: an unknown it meets is noted (`Region::met`), and the one maker of \"apart\" or of a refutation answers blocked where its reading met one (`different_after`, `Failure::refuted`)",
    ),
    (
        "luminus_conversion/src/reading.rs",
        "the one reader of numbers: a step of a comparison or of a decider's reading: an unknown it meets is noted (`Region::met`), and the one maker of \"apart\" or of a refutation answers blocked where its reading met one (`different_after`, `Failure::refuted`)",
    ),
    (
        "luminus_conversion/src/arithmetic.rs",
        "the layers of a number, read by the reader of numbers: a step of a comparison or of a decider's reading: an unknown it meets is noted (`Region::met`), and the one maker of \"apart\" or of a refutation answers blocked where its reading met one (`different_after`, `Failure::refuted`)",
    ),
    (
        "luminus_conversion/src/atom_keys.rs",
        "the key of an atom of the reader of numbers: a step of a comparison or of a decider's reading: an unknown it meets is noted (`Region::met`), and the one maker of \"apart\" or of a refutation answers blocked where its reading met one (`different_after`, `Failure::refuted`)",
    ),
    (
        "luminus_conversion/src/layout.rs",
        "the layout of a type, which is stuck where a part is not known yet and is read where a comparison opens it: a step of a comparison or of a decider's reading: an unknown it meets is noted (`Region::met`), and the one maker of \"apart\" or of a refutation answers blocked where its reading met one (`different_after`, `Failure::refuted`)",
    ),
    (
        "luminus_conversion/src/addresses.rs",
        "an address as written: one not known yet has no step, no allocation and no static cell, which the search reads as in doubt, never apart",
    ),
    (
        "luminus_conversion/src/weak_head.rs",
        "the questions of a settled value, asked of its value once the wait was passed up",
    ),
];

#[test]
fn a_value_is_read_as_it_stands_where_it_is_listed() {
    let (unlisted, gone) = decided(
        ".as_it_stands()",
        "luminus_typing|luminus_conversion|luminus_count|luminus_writer|luminus_rules|luminus_checker_state|luminus_checker_report|luminus_checker_asking|luminus_checker_search|luminus_checker_tokens|luminus_checker",
        AS_IT_STANDS,
    );
    let unlisted: Vec<String> = unlisted
        .into_iter()
        .filter(|place| {
            !AS_IT_STANDS_MODULES
                .iter()
                .any(|(module, _)| place.starts_with(&format!("{module} ")))
        })
        .collect();
    assert!(
        unlisted.is_empty() && gone.is_empty(),
        "a value read as it stands where it is not listed: {unlisted:#?}\nlisted and not found: {gone:#?}"
    );
}

#[test]
fn a_wait_is_carried_by_the_listed_enums_alone() {
    const NAMES: [&str; 5] = ["Waits", "Waiting", "Blocked", "Deferred", "Stuck"];
    let mut found = BTreeSet::new();
    for file in sources() {
        let name = name_of(&file);
        if !name.starts_with("luminus_checker") {
            continue;
        }
        let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
        let bytes = text.as_bytes();
        let mut from = 0;
        while let Some(at) = text[from..].find("enum ") {
            let start = from + at;
            from = start + 5;
            if start > 0 && is_word(bytes[start - 1]) {
                continue;
            }
            let enum_name: String = text[start + 5..]
                .chars()
                .take_while(|character| character.is_alphanumeric() || *character == '_')
                .collect();
            let Some(open) = text[start..].find('{').map(|at| start + at) else {
                continue;
            };
            let close = closing(bytes, open);
            // The variants: each name at the depth of the enum's braces.
            let mut depth = 0_usize;
            let mut at = open;
            while at < close {
                match bytes[at] {
                    b'{' | b'(' | b'<' | b'[' => depth += 1,
                    b'}' | b')' | b'>' | b']' => depth = depth.saturating_sub(1),
                    _ => {}
                }
                if depth == 1 && (at == open || !is_word(bytes[at - 1])) && is_word(bytes[at]) {
                    let word: String = text[at..]
                        .chars()
                        .take_while(|character| character.is_alphanumeric() || *character == '_')
                        .collect();
                    if NAMES.contains(&word.as_str()) {
                        found.insert(format!("{name} {enum_name}"));
                    }
                    at += word.len();
                    continue;
                }
                at += 1;
            }
        }
    }
    let listed: BTreeSet<String> = WAITING_ENUMS
        .iter()
        .map(|(place, _)| (*place).to_owned())
        .collect();
    let unlisted: Vec<_> = found.difference(&listed).collect();
    let gone: Vec<_> = listed.difference(&found).collect();
    assert!(
        unlisted.is_empty() && gone.is_empty(),
        "an enum of the checker that carries a wait of its own, not listed: {unlisted:#?}\nlisted and carrying none: {gone:#?}"
    );
}

/// Who may drop the error of a result in the checker without reading it,
/// each with why. An error of the checker may be a wait (`Stop::Waits`,
/// the rules' `Refusal::Stuck`, an `Escape::Waits`), and a reader that
/// drops it whole turns a wait into an answer without naming it, the
/// mistake `WAITS` is against, or a refusal into a wait. A method of
/// `Result` that drops its error, and `let _ =` of a result, do not pass
/// `clippy` in the crates of the checker (`clippy.toml`); a pattern that
/// drops it is found here: `Err(_)` or `Err(..)`, a `let Ok(` that drops
/// what is not `Ok`, a `matches!` with `Ok(`, a `match` with an arm `Ok(`
/// or `Err(` and one `_`, `map_err(|_|`, and `let _name`. An `Err(_)` or a
/// `_` in a `match` an arm of which before it names the wait (`Waits(`,
/// `Stuck(`) holds none: that arm is `WAITS`'s. A reader goes on past an
/// error by one of the named ways, each of which passes a wait up
/// (`luminus_checker_state`, `checker.rs`, `Reading`), or is listed here
/// with its reason, and so is a lint `clippy` is told to let pass.
const DROPPED_ERRORS: &[(&str, &str)] = &[
    (
        "luminus_checker_tokens/src/stages.rs free token",
        "a token as it stands only fixes the binder a request whose moves have a place waits on: where none answers, several do, or the answer waits, it fixes nothing, and the request is answered with its moves once the binder is fixed",
    ),
    (
        "luminus_checker/src/definition.rs free decide_by_type",
        "what a member is is decided by its type as soon as that is known, and where that waits or is not read, where the block ends (`actions.rs`, `settle`)",
    ),
    (
        "luminus_checker/src/functions.rs free compared_ahead",
        "a comparison ahead of the rule of the function, taken back where it does not fit: the rule compares the two again once the body is read, and refuses or waits there",
    ),
    (
        "luminus_checker/src/loops.rs free recursive_join",
        "the stop of the order passes up once the join point is ended, which it is on every path",
    ),
    (
        "luminus_checker/src/measure.rs free fueled_type",
        "a binder given its value where the driver enters it, which has no way to stop: the rule reads it again, and refuses or waits where it does not fit",
    ),
    (
        "luminus_checker/src/operators.rs free read_number_operations",
        "an operation of a number not read yet is read again by the next block, which may stand on the instance",
    ),
    (
        "luminus_checker/src/rows.rs free own_row",
        "the place of a constructor in a sorted list, which no step gives",
    ),
    (
        "luminus_checker/src/some.rs free left_out",
        "a binder given its value where the driver enters it, which has no way to stop: the rule reads it again, and refuses or waits where it does not fit",
    ),
    (
        "luminus_checker_asking/src/instances.rs free instance_written",
        "the words of the fix of a message: an instance whose head waits is not named",
    ),
    (
        "luminus_checker_asking/src/unify.rs free under_number",
        "a pair of a number against an unknown word is read here or not at all: one not read waits with the other pairs, and is asked again once what it waits on is solved (`undecided`)",
    ),
    (
        "luminus_checker_report/src/printer.rs method worded",
        "the one reading of a result for the words of a message, which decide nothing of the program (`Worded`)",
    ),
    (
        "luminus_checker_search/src/cases.rs free split_variable",
        "the case a refuted branch fails in, read for the words of its message: the answer itself is handed on whole",
    ),
    (
        "luminus_checker_search/src/conditional.rs free decided",
        "a condition not proved, failing or waiting, is asked by its negation, and is undecided where neither is proved: the rule is split on it (`Applied::Undecided`), and each case asked again",
    ),
    (
        "luminus_checker_search/src/deciders.rs free does_not_fit",
        "the words of LUS2015: a type whose numbers wait is not named with its range",
    ),
    (
        "luminus_checker_search/src/valid.rs free alone_proved",
        "one way of the decider of `Kept` among two: a part not proved here, failing or waiting, gives way to `.Exact`",
    ),
    (
        "luminus_checker_search/src/valid.rs free digit_of_scope",
        "one way of reading a digit among several: an equation not proved, failing or waiting, gives way to the split on the tag",
    ),
    (
        "luminus_checker_search/src/valid.rs free stretch_scalar",
        "a stretch whose parts are not proved is not read (`Unread`): the decider of `Valid` says what it could not read",
    ),
    (
        "luminus_checker_search/src/valid.rs free word_read",
        "a word whose equation is not proved is not read (`Unread`): the decider of `Valid` says what it could not read",
    ),
    (
        "luminus_checker_state/src/checker.rs method answer",
        "the one reading of an error that is no stop of a step (`Answered`)",
    ),
    (
        "luminus_checker_tokens/src/address.rs free went",
        "the words of a message: where a missing token went, none named where that waits",
    ),
    (
        "luminus_checker_tokens/src/errors.rs free ghost_held",
        "the words of a message: a local held `ghost`, none named where its class waits",
    ),
    (
        "luminus_checker_tokens/src/motives.rs free excluded",
        "a field given its value where the driver enters it, which has no way to stop: the rule reads it again, and refuses or waits where it does not fit",
    ),
    (
        "luminus_checker_tokens/src/motives.rs free indexed_sides",
        "a binder given its value where the driver enters it, which has no way to stop: the rule reads it again, and refuses or waits where it does not fit",
    ),
    (
        "luminus_checker_tokens/src/moves.rs free part_short",
        "the words of a message: a part not worded where it waits is `_`",
    ),
    (
        "luminus_checker_tokens/src/stages.rs free one_value",
        "the error of the one value is read by `decided` once the scope of the unknown is left: the solution is asked only of a value",
    ),
];

/// Each place in a text where a pattern drops the error of a result,
/// with the form it takes.
fn dropped_errors(text: &str) -> Vec<(usize, &'static str)> {
    let bytes = text.as_bytes();
    let starts = |pattern: &str| -> Vec<usize> {
        let mut found = Vec::new();
        let mut from = 0;
        while let Some(at) = text[from..].find(pattern) {
            let at = from + at;
            from = at + pattern.len();
            if at == 0 || !is_word(bytes[at - 1]) {
                found.push(at);
            }
        }
        found
    };
    // The patterns of the arms from the first that names a wait on, in
    // each `match`: those hold no wait.
    let mut after_a_wait = Vec::new();
    let mut found = Vec::new();
    for at in starts("match ") {
        let arms = match_arms(bytes, at + "match ".len());
        let names_a_wait = |arm: &str| arm.contains("Waits(") || arm.contains("Stuck(");
        let first_wait = arms.iter().position(|(_, _, arm)| names_a_wait(arm));
        if let Some(first) = first_wait {
            after_a_wait.extend(arms[first..].iter().map(|(start, end, _)| (*start, *end)));
        }
        let of_result = arms.iter().any(|(_, _, arm)| {
            let arm = arm.trim_start();
            arm.starts_with("Ok(") || arm.starts_with("Err(")
        });
        let catch_all = arms.iter().enumerate().any(|(place, (_, _, arm))| {
            let arm = arm.trim();
            (arm == "_" || arm.starts_with("_ if ")) && first_wait.is_none_or(|first| place < first)
        });
        if of_result && catch_all {
            found.push((at, "a `match` of a result with an arm `_`"));
        }
    }
    for at in starts("Err(") {
        if after_a_wait
            .iter()
            .any(|(start, end)| *start <= at && at < *end)
        {
            continue;
        }
        let inside = &text[at + 4..];
        let wildcard = inside.starts_with('_')
            && inside[1..]
                .bytes()
                .next()
                .is_some_and(|byte| byte == b')' || is_word(byte));
        if wildcard || inside.starts_with("..)") {
            found.push((at, "Err(_)"));
        }
    }
    found.extend(starts("let Ok(").into_iter().map(|at| (at, "let Ok(")));
    // `let _ =` of a result `clippy` refuses (`let_underscore_must_use`);
    // a name that starts with `_` it does not.
    found.extend(
        starts("let _")
            .into_iter()
            .filter(|at| bytes.get(at + 5).is_some_and(|byte| is_word(*byte)))
            .map(|at| (at, "let _name =")),
    );
    found.extend(
        starts("map_err(|_")
            .into_iter()
            .map(|at| (at, "map_err(|_|")),
    );
    found.extend(
        starts("clippy::disallowed_methods")
            .into_iter()
            .filter(|at| !text[..*at].ends_with("#![warn("))
            .map(|at| (at, "a method of `Result` let pass")),
    );
    found.extend(
        starts("clippy::let_underscore_must_use")
            .into_iter()
            .filter(|at| !text[..*at].ends_with("warn(clippy::disallowed_methods, "))
            .map(|at| (at, "`let _ =` of a result let pass")),
    );
    for at in starts("matches!(") {
        let open = at + "matches!".len();
        let close = closing(bytes, open);
        let arguments = &text[open + 1..close - 1];
        // The pattern is past the first comma outside brackets.
        let mut depth = 0_usize;
        let comma = arguments.bytes().position(|byte| {
            match byte {
                b'(' | b'[' | b'{' => depth += 1,
                b')' | b']' | b'}' => depth = depth.saturating_sub(1),
                _ => {}
            }
            byte == b',' && depth == 0
        });
        if let Some(comma) = comma {
            let pattern = &arguments[comma..];
            if pattern
                .match_indices("Ok(")
                .any(|(at, _)| !is_word(pattern.as_bytes()[at - 1]))
            {
                found.push((at, "matches!(_, Ok(_))"));
            }
        }
    }
    found
}

/// The patterns of the arms of a `match` whose scrutinee starts at
/// `from`, each with where it starts and ends: the arms open at the first
/// brace outside brackets, each a pattern before `=>` and a body that
/// ends at a `,` or a block.
fn match_arms(bytes: &[u8], from: usize) -> Vec<(usize, usize, String)> {
    let mut depth = 0_usize;
    let Some(open) = bytes[from..].iter().position(|&byte| {
        match byte {
            b'(' | b'[' => depth += 1,
            b')' | b']' => depth = depth.saturating_sub(1),
            _ => {}
        }
        (byte == b'{' && depth == 0) || byte == b';'
    }) else {
        return Vec::new();
    };
    let open = from + open;
    if bytes[open] != b'{' {
        return Vec::new();
    }
    let close = closing(bytes, open) - 1;
    let mut arms = Vec::new();
    let mut at = open + 1;
    while at < close {
        // The pattern, up to `=>` outside brackets.
        let start = at;
        let mut depth = 0_usize;
        while at < close && !(depth == 0 && bytes[at] == b'=' && bytes.get(at + 1) == Some(&b'>')) {
            match bytes[at] {
                b'(' | b'[' | b'{' => depth += 1,
                b')' | b']' | b'}' => depth = depth.saturating_sub(1),
                _ => {}
            }
            at += 1;
        }
        if at >= close {
            break;
        }
        arms.push((
            start,
            at,
            String::from_utf8_lossy(&bytes[start..at]).into_owned(),
        ));
        at += 2;
        while at < close && bytes[at].is_ascii_whitespace() {
            at += 1;
        }
        // The body: a block, or an expression up to a `,` outside brackets.
        if bytes[at] == b'{' {
            at = closing(bytes, at);
            while at < close && bytes[at].is_ascii_whitespace() {
                at += 1;
            }
            if at < close && bytes[at] == b',' {
                at += 1;
            }
        } else {
            let mut depth = 0_usize;
            while at < close && !(depth == 0 && bytes[at] == b',') {
                match bytes[at] {
                    b'(' | b'[' | b'{' => depth += 1,
                    b')' | b']' | b'}' => depth = depth.saturating_sub(1),
                    _ => {}
                }
                at += 1;
            }
            at += 1;
        }
    }
    arms
}

#[test]
fn an_error_is_dropped_only_where_listed() {
    let mut found = BTreeMap::new();
    let mut unrefused = Vec::new();
    for file in sources() {
        let name = name_of(&file);
        if !name.starts_with("luminus_checker") {
            continue;
        }
        let source = std::fs::read_to_string(&file).expect("a source is read");
        if name.ends_with("/src/lib.rs")
            && !source
                .contains("#![warn(clippy::disallowed_methods, clippy::let_underscore_must_use)]")
        {
            unrefused.push(name.clone());
        }
        let text = strip(&source);
        let functions = functions(&text);
        for (at, form) in dropped_errors(&text) {
            // An attribute before a function is of that function.
            let around = functions
                .iter()
                .filter(|(_, open, close)| *open < at && at < *close)
                .min_by_key(|(_, open, close)| close - open)
                .or_else(|| {
                    functions
                        .iter()
                        .filter(|(_, open, _)| at < *open)
                        .min_by_key(|(_, open, _)| *open)
                })
                .map_or("the module", |(function, _, _)| function.as_str());
            let line = text[..at].matches('\n').count() + 1;
            found
                .entry(format!("{name} {around}"))
                .or_insert_with(Vec::new)
                .push(format!("{line}: {form}"));
        }
    }
    let listed: BTreeSet<&str> = DROPPED_ERRORS.iter().map(|(place, _)| *place).collect();
    let unlisted: Vec<_> = found
        .iter()
        .filter(|(place, _)| !listed.contains(place.as_str()))
        .collect();
    let gone: Vec<_> = listed
        .iter()
        .filter(|place| !found.contains_key(**place))
        .collect();
    assert!(
        unrefused.is_empty(),
        "a crate of the checker whose root does not turn on the lints that refuse a method that drops an error: {unrefused:#?}"
    );
    assert!(
        unlisted.is_empty() && gone.is_empty(),
        "an error dropped where it is not listed: {unlisted:#?}\nlisted and dropping none: {gone:#?}"
    );
}

/// A constructor's number is a type with no public field and no
/// literal pattern (`luminus_terms`, `ConstructorNumber`), so no rule
/// matches one against a literal or makes one from it: a rule reads it
/// from what a declaration, a `match` or a value says, through the table
/// of the role of its type (`luminus_values`, `enumerations.rs`), or as
/// the one constructor of a type of one (`ConstructorNumber::ONLY`). The
/// number itself is read (`raw`) and made (`of_raw`) only where a term
/// is defined and in the tables that number the constructors of a type
/// of the library.
const RAW_CONSTRUCTOR_NUMBERS: &[(&str, &str)] = &[
    (
        "luminus_terms/src/form.rs",
        "the definition of a term, which numbers the constructors of a `type`",
    ),
    (
        "luminus_values/src/enumerations.rs",
        "the table of the types of the library read by the place of their constructors",
    ),
    (
        "luminus_conversion/src/layout_node.rs",
        "the table of the constructors of `Layout` and of the kind of a scalar",
    ),
    (
        "luminus_names/src/role_table.rs",
        "the role table, which states the type of a constructor at its number",
    ),
];

#[test]
fn no_constructor_is_named_by_a_bare_number() {
    let mut found = BTreeSet::new();
    for file in sources() {
        let name = name_of(&file);
        let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
        if !RAW_CONSTRUCTOR_NUMBERS
            .iter()
            .any(|(listed, _)| *listed == name)
        {
            for pattern in ["of_raw(", ".raw()"] {
                if text.contains(pattern) {
                    found.insert(format!("{name}: {pattern}"));
                }
            }
        }
        // A list of the constructors of a type indexed by a literal, the
        // number past the type: `.get(1)`, `[0]`, `.first()`.
        let bytes = text.as_bytes();
        for (at, _) in text.match_indices(['.', '[']) {
            let rest = &text[at..];
            let literal = |inside: &str, close: char| {
                inside.find(close).is_some_and(|end| {
                    let argument = inside[..end].trim();
                    !argument.is_empty() && argument.bytes().all(|byte| byte.is_ascii_digit())
                })
            };
            let indexed = rest.starts_with(".first()")
                || rest.starts_with(".last()")
                || rest
                    .strip_prefix(".get(")
                    .is_some_and(|inside| literal(inside, ')'))
                || rest
                    .strip_prefix(".nth(")
                    .is_some_and(|inside| literal(inside, ')'))
                || (rest.starts_with('[')
                    && at > 0
                    && (is_word(bytes[at - 1]) || matches!(bytes[at - 1], b')' | b'?'))
                    && literal(&rest[1..], ']'));
            if !indexed {
                continue;
            }
            // The receiver: the expression back to where its statement
            // begins, with no field read inside it.
            let begins = text[..at]
                .rfind([';', '{', '}', '|', ','])
                .map_or(0, |found| found + 1);
            let receiver = &text[begins..at];
            if receiver.contains("constructor") && !receiver.contains("field") {
                let line = text[..at].matches('\n').count() + 1;
                found.insert(format!("{name}:{line}: {}", receiver.trim()));
            }
        }
    }
    assert!(
        found.is_empty(),
        "a constructor named by a bare number, past the table of its type: {found:#?}"
    );
}

/// The checker reads the reduced form of the source (`luminus_reduced`),
/// never the syntax tree: one reader of the tree, so the nodes the
/// checker's crates hand each other have one numbering. A crate of the
/// checker, or `luminus_names`, that names `luminus_syntax` in its
/// manifest fails here.
const READ_THE_REDUCED_FORM: &[&str] = &[
    "luminus_names",
    "luminus_checker_state",
    "luminus_checker_report",
    "luminus_checker_asking",
    "luminus_checker_search",
    "luminus_checker_tokens",
    "luminus_checker",
];

#[test]
fn the_checker_reads_no_syntax_tree() {
    let crates = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let found: Vec<&str> = READ_THE_REDUCED_FORM
        .iter()
        .copied()
        .filter(|name| {
            let manifest = std::fs::read_to_string(crates.join(name).join("Cargo.toml"))
                .expect("a manifest is read");
            manifest.contains("luminus_syntax")
        })
        .collect();
    assert!(
        found.is_empty(),
        "a crate of the checker that depends on the syntax tree: {found:?}"
    );
}

/// Where a part of the source was written is its origin (`luminus_reduced`,
/// `origin.rs`), which a rule never reads: what reports reads it, to say
/// where, to write a fix or to quote the source, and that is
/// `luminus_checker_report`. Each other file of a crate that reads the
/// reduced form and reads an origin is listed with why. A reader added
/// fails here in the commit that writes it.
const ORIGIN_READERS: &[(&str, &str)] = &[
    (
        "luminus_cli/src/check.rs",
        "the command, which turns the place of each diagnostic into its bytes in the file",
    ),
    (
        "luminus_checker/src/writes.rs",
        "which names a part's way out reads is told by the names written after it in the \
         order of the source (`places_of`, `end`): the walk does not yet read it from the forms",
    ),
    (
        "luminus_checker/src/measure.rs",
        "the tests a measure is read from are tried in the order the source writes them",
    ),
];

#[test]
fn an_origin_is_read_where_listed() {
    let crates = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut found = BTreeSet::new();
    for file in sources() {
        let name = name_of(&file);
        let Some((owner, _)) = name.split_once('/') else {
            continue;
        };
        let manifest = std::fs::read_to_string(crates.join(owner).join("Cargo.toml"))
            .expect("a manifest is read");
        if owner == "luminus_reduced"
            || owner == "luminus_checker_report"
            || !manifest.contains("luminus_reduced")
        {
            continue;
        }
        let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
        if text.contains(".origin()") {
            found.insert(name);
        }
    }
    let listed: BTreeSet<String> = ORIGIN_READERS
        .iter()
        .map(|(name, _)| (*name).to_owned())
        .collect();
    let new: Vec<_> = found.difference(&listed).collect();
    let gone: Vec<_> = listed.difference(&found).collect();
    assert!(
        new.is_empty() && gone.is_empty(),
        "a reader of an origin that is not listed: {new:?}\nlisted and reading none: {gone:?}"
    );
}

/// The checker tells no rule a type that no rule answered: it names no
/// sort it makes up as the type of a part. That it writes no term is
/// held by its dependencies: it reads terms through `luminus_rules`
/// (`terms`), which gives no builder, and has the rules' writer only by
/// a shared reference. A value is data a driver makes as the rules do,
/// so no type tells a sort made up from one a rule found.
#[test]
fn the_checker_makes_up_no_sort() {
    let mut found = Vec::new();
    for file in sources() {
        let name = name_of(&file);
        if !name.starts_with("luminus_checker") {
            continue;
        }
        let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
        if text.contains("Value::sort(") {
            found.push(name);
        }
    }
    assert!(found.is_empty(), "the checker makes up a sort: {found:?}");
}

/// The roles the search for tokens names (`luminus_checker`,
/// `luminus_checker_tokens`), each with why. A move is a call through an instance of a
/// trait (`language/tokens.md`, The moves), so the search names no token
/// former but those of the cut built into the rules, and a former the
/// search would handle by its name is refused here until it is a line.
const TOKEN_ROLES: &[(&str, &str)] = &[
    (
        "EveryNaturalIsAccessible",
        "the fuel a call of a join point passes from outside its body (`fuel.rs`, `at_call`)",
    ),
    (
        "Contents",
        "a list of cells seen as the array expected where a part meets its type (`checked.rs`, `cells_where_array`)",
    ),
    (
        "ArrayLength",
        "the length of the array a list of cells is seen as where a part meets its type (`checked.rs`, `sized`)",
    ),
    (
        "EqualContentsGiveEqualArrays",
        "the equation of two arrays a piece of a mend is cast along, from that of their lists (`sliced.rs`, `cast_to_cells`)",
    ),
    (
        "Pointer",
        "the address of a field and of a view, which the cut and the mend read (`pieces.rs`)",
    ),
    (
        "NamedPiece",
        "the family of the pieces of an access, whose fields the cut names (`pieces.rs`)",
    ),
    (
        "List",
        "the pieces a shell names as taken, in the family of an access (`pieces.rs`)",
    ),
    (
        "Option",
        "the piece a shell keeps, in the family of an access (`pieces.rs`)",
    ),
    ("PartProduct", "the arithmetic of parts"),
    (
        "Equal",
        "the equation a default branch excludes, written in the motive of a `match` (`motives.rs`)",
    ),
    (
        "Access",
        "the access, whose cut by field and mend are the rules'",
    ),
    (
        "Shell",
        "what the rules' cut of an access, or of a token through `Shelled`, leaves",
    ),
    (
        "Content",
        "what a cell holds, which a request asks of an access",
    ),
    (
        "FullContentIsInitialized",
        "a content shown full opened to `.Initialized` of its value before its access is cut \
         by field (`address.rs`, `opened`)",
    ),
    ("PartBottom", "the arithmetic of parts"),
    ("PartFraction", "the arithmetic of parts"),
    ("PartHalf", "the arithmetic of parts"),
    ("PartLess", "the arithmetic of parts"),
    ("PartRest", "the arithmetic of parts"),
    ("PartTop", "the arithmetic of parts"),
    ("Natural", "a closed number of the arithmetic of parts"),
    ("Fractional", "the trait a token splits and joins through"),
    (
        "Divisible",
        "the trait a token is cut by field and mended through, with no shell",
    ),
    (
        "Shelled",
        "the trait a token is cut by field through as an access is, with a shell",
    ),
    ("Forgettable", "the trait a token is forgotten through"),
    (
        "Sliceable",
        "the trait a token of an array is cut by range and by cell through",
    ),
    (
        "AtOffset",
        "the address of a range, which the mend of an array writes",
    ),
    (
        "Take",
        "the content of a piece of an array (memory.md, At an index)",
    ),
    (
        "Drop",
        "the content of a piece of an array (memory.md, At an index)",
    ),
    (
        "ContentAt",
        "the content of a cell of an array (memory.md, At an index)",
    ),
    (
        "Update",
        "the content of an array mended with a cell changed (memory.md, At an index)",
    ),
    (
        "Append",
        "the content of an array mended with a range changed (memory.md, At an index)",
    ),
    (
        "Replicate",
        "the cells of an array that is .Uninitialized, each .Uninitialized",
    ),
    (
        "TruncatedDifference",
        "the count of what is left of an array past a piece",
    ),
    (
        "Reinterpretable",
        "the trait a token of a cell is seen as its bytes and back through",
    ),
    (
        "BytesOf",
        "the address of the bytes of a cell, which a narrower cell's way back mends",
    ),
    (
        "Byte",
        "the cells of the bytes of a cell, at whose range a narrower cell's bytes are cast",
    ),
    (
        "Retype",
        "the address of the first bytes of a cell, where a narrower cell is cut",
    ),
    (
        "NaturalLessOrEqual",
        "that a narrower cell is no larger than the bytes it is seen over",
    ),
    (
        "NaturalLess",
        "that a range or a cell stands below another, the goal two addresses are told apart by \
         (`relation.rs`)",
    ),
    (
        "Freezable",
        "the trait a token is frozen and thawed through",
    ),
    (
        "TextAddress",
        "an address in read-only static data, which has its fact",
    ),
    ("TextFrozen", "the fact of a string literal"),
    (
        "ConstantAddress",
        "an address in read-only static data, which has its fact",
    ),
    ("ConstantFrozen", "the fact of a constant"),
    (
        "Empty",
        "the contradiction that answers where no token does",
    ),
    ("Not", "the negation of a hypothesis the search reads"),
];

/// The places that mention a member by its role as a part
/// (`roles.rs`, `role_mention`), each with the rule that takes the
/// part. A part no rule takes is read where the walk stood, so a mention
/// of an erased member, as `Equal`, made for its value alone is one used
/// where code runs: the value alone is `role_value`, which gives the part
/// up once its value is read (`computed_value`).
const ROLE_MENTIONS: &[(&str, &str)] = &[
    (
        "luminus_checker_asking/src/library.rs",
        "`role_value` gives it up once its value is read (`computed_value`); `library`, a part \
         its callers give a rule: a callee, a type",
    ),
    (
        "luminus_checker/src/expected_types.rs",
        "a role read where another's expected type is read, a part the rule of the type takes",
    ),
    (
        "luminus_checker/src/statements.rs",
        "`Unit` and `Empty` as types, each taken by `as_expected` or the rule of a type",
    ),
    (
        "luminus_checker_tokens/src/motives.rs",
        "`Empty` as the type of a branch, taken by the rule of the branch",
    ),
    (
        "luminus_checker_tokens/src/called.rs",
        "`Empty` as the type of the hole a body the contradiction refutes matches on \
         (`refuted_body`), taken by `as_expected`",
    ),
    (
        "luminus_checker_tokens/src/lib.rs",
        "`Empty` as the type of the statement that leaves the contradiction in scope, taken by \
         `as_expected`",
    ),
];

#[test]
fn a_role_is_mentioned_as_a_part_only_where_listed() {
    let mut found = Vec::new();
    for file in sources() {
        let name = name_of(&file);
        let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
        let calls =
            text.matches("role_mention(").count() - text.matches("fn role_mention(").count();
        if calls > 0 && !found.contains(&name) {
            found.push(name);
        }
    }
    let unlisted: Vec<_> = found
        .iter()
        .filter(|name| !ROLE_MENTIONS.iter().any(|(listed, _)| listed == name))
        .collect();
    let unused: Vec<_> = ROLE_MENTIONS
        .iter()
        .filter(|(listed, _)| !found.iter().any(|name| name == listed))
        .map(|(listed, _)| listed)
        .collect();
    assert!(
        unlisted.is_empty() && unused.is_empty(),
        "role_mention is called where not listed: {unlisted:?}; listed and not called: {unused:?}"
    );
}

/// The roles the files whose name starts with `prefix` name.
fn roles_named(prefix: &str) -> Vec<String> {
    let mut named = Vec::new();
    for file in sources() {
        let name = name_of(&file);
        if !name.starts_with(prefix) {
            continue;
        }
        let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
        let mut rest = text.as_str();
        while let Some(at) = rest.find("Role::") {
            rest = &rest[at + "Role::".len()..];
            let end = rest
                .bytes()
                .position(|byte| !is_word(byte))
                .unwrap_or(rest.len());
            let role = &rest[..end];
            if !named.contains(&role.to_owned()) {
                named.push(role.to_owned());
            }
        }
    }
    named
}

/// The roles named and not listed, and those listed and not named.
fn roles_against<'a>(
    named: &'a [String],
    listed: &'a [(&'a str, &'a str)],
) -> (Vec<&'a String>, Vec<&'a str>) {
    let unlisted = named
        .iter()
        .filter(|role| !listed.iter().any(|(listed, _)| listed == role))
        .collect();
    let unused = listed
        .iter()
        .filter(|(listed, _)| !named.iter().any(|role| role == listed))
        .map(|(listed, _)| *listed)
        .collect();
    (unlisted, unused)
}

#[test]
fn the_search_names_no_token_former_but_the_cut() {
    let named = roles_named("luminus_checker_tokens/");
    let (unlisted, unused) = roles_against(&named, TOKEN_ROLES);
    assert!(
        unlisted.is_empty() && unused.is_empty(),
        "the search names roles not listed: {unlisted:?}; listed and not named: {unused:?}"
    );
}

/// The roles the deciders of `Valid`, `Kept` and `Bounded` name
/// (`luminus_checker_search`, `valid.rs`), each with why: the formers and
/// the definitions a value is made of, which the walk reads by shape or
/// builds, and the lemmas it still reads by role. A lemma is no shape: a
/// fact the hole needs is a rule of the library the decided procedures
/// read, so a lemma named here anew is refused until it is a line.
const VALID_ROLES: &[(&str, &str)] = &[
    (
        "Valid",
        "the goal, and the constructor the proof is made with",
    ),
    ("Kept", "the goal, and its two constructors"),
    ("Bounded", "the goal of the bound of a value"),
    (
        "HeldBounded",
        "the bound of a value in hand, which the rules check of one alone",
    ),
    (
        "ToBytes",
        "the bytes of a value, read where they are its own",
    ),
    ("LayoutOf", "the layout the walk reads the value by"),
    ("SizeOf", "the size of a layout, the length the bytes owe"),
    (
        "Natural",
        "the numbers of places and counts the walk writes",
    ),
    (
        "List",
        "the list of the bytes read, built of its constructors",
    ),
    ("Content", "a cell of an array, `.Initialized` of its value"),
    (
        "Contents",
        "the stretch `contents(numbers(values))`, read by shape",
    ),
    ("Numbers", "the stretch, read by shape"),
    ("Number", "a byte that is a number, read by shape"),
    (
        "Piece",
        "a byte that is a piece of an address, read by shape",
    ),
    (
        "AddressAs",
        "an address read from its pieces at another type",
    ),
    ("FromNumbers", "an integer made of the numbers of its bytes"),
    (
        "FixedIntegerBytes",
        "the word of an integer, the equation of its bytes stated",
    ),
    ("Take", "a window of the bytes or of the stretch"),
    ("Drop", "a window of the bytes or of the stretch"),
    ("NumberAt", "a `Byte` of the stretch at its index"),
    (
        "CellsAsArray",
        "an array read cell by cell, seen as the array",
    ),
    (
        "NumbersAtReadAsInteger",
        "a lemma: an integer read from the stretch at an index",
    ),
    (
        "NumberAtReadsAsByte",
        "a lemma: a `Byte` read from the stretch at an index",
    ),
];

#[test]
fn the_decider_of_valid_names_its_roles() {
    let named = roles_named("luminus_checker_search/src/valid.rs");
    let (unlisted, unused) = roles_against(&named, VALID_ROLES);
    assert!(
        unlisted.is_empty() && unused.is_empty(),
        "valid.rs names roles not listed: {unlisted:?}; listed and not named: {unused:?}"
    );
}

/// The functions of the rules and of the levels they keep a driver may
/// hand code of its own, beside the brackets, each with why it may.
/// Everywhere else the rules answer and call nothing of whoever drives
/// them, which runs its own code inside a bracket (`log.rs`,
/// `Driver`), advances a step, or gives data, as
/// the facts of a judgment are given (`judgment.rs`). What is listed is
/// whoever finds the ranks, the one call of the rules, a search of the
/// proposer's own in `writer/`, which the rules never run, and the one
/// writer of terms, which no driver holds but by a shared reference.
/// What a crate of the rules offers only the layers above it, a driver
/// cannot name (`<Layer>ForRules`), and is not scanned.
const HANDED_CODE: &[(&str, &str)] = &[
    ("luminus_rules/src/check.rs new", RANKS),
    ("luminus_rules/src/check.rs over", RANKS),
    (
        "luminus_work/src/builder.rs write",
        "the rules writing a node of their own: a driver has the writer only by a shared \
         reference (`Check::writer`), since only the rules make one (`Work::new`), so it cannot \
         call this",
    ),
    ("luminus_levels/src/facts.rs new", RANKS),
    (
        "luminus_conversion/src/reading.rs aside",
        "a reading kept open is a structure its driver holds, not the check: the code is given          that reading alone, and what it read there is taken back on every path, a `?`          included, as an incremental solver pops what it pushed",
    ),
];

/// Why the rules ask whoever finds the ranks (`luminus_levels`, `Ranks`).
const RANKS: &str = "whoever finds the ranks, asked as each fact about levels comes: its \
    answer steers the walk where a rule asks whether two mentions are one, so it cannot be data \
    given before the walk; it is handed the facts by a shared reference, holds nothing of whoever \
    runs the rules, and is trusted for nothing, every fact checked against the ranks it states \
    at the end";

/// No public function of the rules a driver can name takes code of
/// whoever drives it but those of `HANDED_CODE`, a closure, a function,
/// or a name of one, and
/// the brackets: a function generic over the driver (`Driver`), whose
/// code is given the driver alone (`FnOnce(&mut D`), so it is closed on
/// every path and the code reaches nothing of the rules but what the
/// driver lends (`log.rs`, `Driver`).
#[test]
fn the_rules_run_code_of_whoever_drives_them_only_in_a_bracket() {
    let driven = given_to_drivers();
    let markers = [
        "impl Fn", "dyn Fn", "FnMut", "FnOnce", "Opens<", "Stops<", "Ranks",
    ];
    let mut found = Vec::new();
    for file in sources() {
        let name = name_of(&file);
        if !RULES.iter().any(|rules| name.starts_with(rules))
            && !name.starts_with("luminus_levels/src/")
        {
            continue;
        }
        let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
        let types = impl_types(&text);
        // A crate of the rules beneath the top, which whoever drives the
        // rules depends on not at all; the levels it depends on.
        let lower = RULES.iter().any(|rules| name.starts_with(rules))
            && !name.starts_with("luminus_rules/src/");
        let mut rest = text.as_str();
        while let Some(at) = rest.find("pub fn ") {
            let offset = text.len() - rest.len() + at;
            let named = types
                .iter()
                .find(|(open, close, _)| *open < offset && offset < *close)
                .map(|(_, _, type_)| type_.as_str());
            let signature = &rest[at..];
            let end = signature.find(['{', ';']).unwrap_or(signature.len());
            let signature = &signature[..end];
            let function: String = signature["pub fn ".len()..]
                .chars()
                .take_while(|c| c.is_alphanumeric() || *c == '_')
                .collect();
            let compact: String = signature.chars().filter(|c| !c.is_whitespace()).collect();
            let bracket = compact.contains("D:Driver<'s>")
                && compact.matches("FnOnce(").count() == 1
                && compact.matches("FnOnce(&mutD").count() == 1
                && !["implFn(", "dynFn", "FnMut", "Opens<", "Stops<", "Ranks"]
                    .iter()
                    .any(|marker| compact.contains(marker));
            let reached = !lower
                || match named {
                    Some(type_) => LAYERS.contains(&type_) || driven.contains(type_),
                    None => driven.contains(function.as_str()),
                };
            if markers.iter().any(|marker| signature.contains(marker)) && !bracket && reached {
                found.push(format!("{name} {function}"));
            }
            rest = &rest[at + "pub fn ".len()..];
        }
    }
    let listed: Vec<String> = HANDED_CODE.iter().map(|(at, _)| (*at).to_owned()).collect();
    let unlisted: Vec<&String> = found.iter().filter(|at| !listed.contains(at)).collect();
    let stale: Vec<&String> = listed.iter().filter(|at| !found.contains(at)).collect();
    assert!(
        unlisted.is_empty() && stale.is_empty(),
        "handed code where it is not listed: {unlisted:?}; listed and not found: {stale:?}"
    );
}

/// The driver of a finished term of a finished term names every part of each form
/// it reads, in one pattern at least: the one its rule is handed the
/// parts by. So a part added to a form does not compile there until the
/// driver hands it to a rule, and a rule that never asks for it is
/// refused by `asked.rs` where a term holds one. A pattern of `..` alone
/// hands a term to the rule of its form and reads no part; one that names
/// some parts reads those alone, beside the rule that reads them all.
#[test]
fn the_driver_names_every_part_of_a_form() {
    let file = sources()
        .into_iter()
        .find(|file| name_of(file) == "luminus_typing/src/forms.rs")
        .expect("the driver is read");
    let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
    let bytes = text.as_bytes();
    // Each form read with braces, and whether a pattern names every part.
    let mut whole: BTreeMap<String, bool> = BTreeMap::new();
    let mut from = 0;
    while let Some(at) = text[from..].find("Form::") {
        from += at + 6;
        let name: String = text[from..]
            .chars()
            .take_while(|character| character.is_alphanumeric() || *character == '_')
            .collect();
        let after = from + name.len();
        if !text[after..].trim_start().starts_with('{') {
            continue;
        }
        let open = after + text[after..].find('{').expect("a brace follows");
        let close = closing(bytes, open);
        *whole.entry(name).or_default() |= !text[open..close].contains("..");
    }
    let found: Vec<&String> = whole
        .iter()
        .filter(|(_, whole)| !**whole)
        .map(|(name, _)| name)
        .collect();
    assert!(
        found.is_empty(),
        "no pattern of the driver names every part of these forms: {found:?}"
    );
}

/// The `.rs` files under the `src` of every crate, in order.
/// Each module that states no cost at its top, with why it holds no
/// algorithm. Every other module states its time and its space there,
/// in the measure natural to it (`CLAUDE.md`, The cost follows what is
/// written or read).
const COSTLESS: &[(&str, &str)] = &[
    (
        "luminus_backend/src/lib.rs",
        "no code yet: what the backend decides for the target",
    ),
    ("luminus_cache/src/lib.rs", "the modules of the crate"),
    ("luminus_cache/src/tests.rs", "the tests of the store"),
    ("luminus_cli/src/lib.rs", "the modules of the crate"),
    ("luminus_cli/src/main.rs", "the program, which calls `run`"),
    ("luminus_decide/src/lib.rs", "the modules of the crate"),
    ("luminus_diagnostics/src/lib.rs", "the modules of the crate"),
    (
        "luminus_diagnostics/src/source.rs",
        "a trait: what a writer reads of the files",
    ),
    (
        "luminus_checker/src/lib.rs",
        "the modules of the crate and what it exports",
    ),
    (
        "luminus_names/src/lib.rs",
        "the modules of the crate and what it exports",
    ),
    (
        "luminus_checker_state/src/lib.rs",
        "the modules of a layer of the checker",
    ),
    (
        "luminus_checker_report/src/lib.rs",
        "the modules of a layer of the checker",
    ),
    (
        "luminus_checker_asking/src/lib.rs",
        "the modules of a layer of the checker",
    ),
    (
        "luminus_checker_search/src/lib.rs",
        "the modules of a layer of the checker",
    ),
    (
        "luminus_rules/src/lib.rs",
        "the modules of the crate and what it exports",
    ),
    (
        "luminus_work/src/lib.rs",
        "the modules of a layer of the rules",
    ),
    ("luminus_conversion/src/lib.rs", "the modules of the crate"),
    ("luminus_count/src/lib.rs", "the modules of the crate"),
    ("luminus_typing/src/lib.rs", "the modules of the crate"),
    (
        "luminus_values/src/lib.rs",
        "the modules of the crate and what it exports",
    ),
    (
        "luminus_values/src/limits.rs",
        "types: the limits of a check and what evaluation refuses",
    ),
    (
        "luminus_work/src/run.rs",
        "types: what a rule answers and the limits of a check",
    ),
    ("luminus_writer/src/lib.rs", "the modules of the crate"),
    ("luminus_structures/src/lib.rs", "the modules of the crate"),
    ("luminus_syntax/src/lib.rs", "the modules of the crate"),
    ("luminus_reduced/src/lib.rs", "the modules of the crate"),
    (
        "luminus_reduced/src/tests.rs",
        "the tests of what the forms cost, in counts",
    ),
    (
        "luminus_terms/src/form.rs",
        "types: the forms of a term as a reader sees them, each read states its cost",
    ),
    ("luminus_terms/src/lib.rs", "the modules of the crate"),
];

/// Every algorithm states its time and its space at the top of its
/// module: a module whose inner documentation says no cost fails here
/// until it does, or is listed in `COSTLESS` with why it holds none.
#[test]
fn every_module_states_its_cost() {
    let mut found = Vec::new();
    for file in sources() {
        let text = std::fs::read_to_string(&file).expect("a source is read");
        let states = text
            .lines()
            .filter(|line| line.starts_with("//!"))
            .any(|line| {
                line.contains("O(") || line.contains("Time") || line.starts_with("//! Cost")
            });
        if !states {
            found.push(name_of(&file));
        }
    }
    let listed: Vec<String> = COSTLESS
        .iter()
        .map(|(module, _)| (*module).to_owned())
        .collect();
    let unlisted: Vec<&String> = found
        .iter()
        .filter(|module| !listed.contains(module))
        .collect();
    let gone: Vec<&String> = listed
        .iter()
        .filter(|module| !found.contains(module))
        .collect();
    assert!(
        unlisted.is_empty() && gone.is_empty(),
        "a module that states no cost: {unlisted:#?}\nlisted and stating one: {gone:#?}"
    );
}

fn sources() -> Vec<PathBuf> {
    let crates = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut files = Vec::new();
    let mut entries: Vec<_> = std::fs::read_dir(&crates)
        .expect("the crates are read")
        .flatten()
        .map(|entry| entry.path().join("src"))
        .filter(|path| path.is_dir())
        .collect();
    entries.sort();
    for source in entries {
        collect(&source, &mut files);
    }
    files.sort();
    files
}

fn collect(directory: &Path, files: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(directory)
        .expect("a folder is read")
        .flatten()
    {
        let path = entry.path();
        if path.is_dir() {
            collect(&path, files);
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            files.push(path);
        }
    }
}

/// A file by its crate and its path in the crate: `luminus_rules/src/log.rs`.
fn name_of(file: &Path) -> String {
    let parts: Vec<_> = file
        .components()
        .map(|part| part.as_os_str().to_string_lossy())
        .collect();
    let at = parts
        .iter()
        .rposition(|part| part == "src")
        .expect("a source is under src");
    parts[at - 1..].join("/")
}

/// The text with every comment, string and character literal written as
/// spaces, so that braces and names are read where they are code.
fn strip(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = bytes.to_vec();
    let mut at = 0;
    let blank = |out: &mut Vec<u8>, from: usize, to: usize| {
        for byte in &mut out[from..to] {
            if *byte != b'\n' {
                *byte = b' ';
            }
        }
    };
    while at < bytes.len() {
        match bytes[at] {
            b'/' if bytes.get(at + 1) == Some(&b'/') => {
                let end = text[at..].find('\n').map_or(bytes.len(), |end| at + end);
                blank(&mut out, at, end);
                at = end;
            }
            b'/' if bytes.get(at + 1) == Some(&b'*') => {
                let end = text[at + 2..]
                    .find("*/")
                    .map_or(bytes.len(), |end| at + 2 + end + 2);
                blank(&mut out, at, end);
                at = end;
            }
            b'r' if matches!(bytes.get(at + 1), Some(b'#' | b'"'))
                && (at == 0 || !is_word(bytes[at - 1])) =>
            {
                let hashes = bytes[at + 1..]
                    .iter()
                    .take_while(|byte| **byte == b'#')
                    .count();
                if bytes.get(at + 1 + hashes) != Some(&b'"') {
                    at += 1;
                    continue;
                }
                let close = format!("\"{}", "#".repeat(hashes));
                let start = at + 2 + hashes;
                let end = text[start..]
                    .find(&close)
                    .map_or(bytes.len(), |end| start + end + close.len());
                blank(&mut out, at, end);
                at = end;
            }
            b'"' => {
                let mut end = at + 1;
                while end < bytes.len() && bytes[end] != b'"' {
                    end += if bytes[end] == b'\\' { 2 } else { 1 };
                }
                blank(&mut out, at, (end + 1).min(bytes.len()));
                at = end + 1;
            }
            b'\'' => {
                // A character literal, and not a lifetime.
                let end = if bytes.get(at + 1) == Some(&b'\\') {
                    text[at + 2..].find('\'').map(|end| at + 2 + end + 1)
                } else if bytes.get(at + 2) == Some(&b'\'') {
                    Some(at + 3)
                } else {
                    None
                };
                match end {
                    Some(end) => {
                        blank(&mut out, at, end);
                        at = end;
                    }
                    None => at += 1,
                }
            }
            _ => at += 1,
        }
    }
    String::from_utf8(out).expect("blanking keeps the text whole")
}

fn is_word(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_'
}

/// The byte after the bracket that closes the one at `open`.
fn closing(bytes: &[u8], open: usize) -> usize {
    let (left, right) = (bytes[open], if bytes[open] == b'{' { b'}' } else { b')' });
    let mut depth = 0;
    for (at, byte) in bytes.iter().enumerate().skip(open) {
        if *byte == left {
            depth += 1;
        } else if *byte == right {
            depth -= 1;
            if depth == 0 {
                return at + 1;
            }
        }
    }
    bytes.len()
}

/// The layers of the check, whose public methods a driver reaches
/// through `Check`.
const LAYERS: &[&str] = &[
    "Work",
    "Converting",
    "Counting",
    "Typing",
    "Writing",
    "Check",
];

/// The names `luminus_rules` gives whoever drives the rules from the
/// crates beneath it: each name its `pub use` lines end in.
fn given_to_drivers() -> BTreeSet<String> {
    let file = sources()
        .into_iter()
        .find(|file| name_of(file) == "luminus_rules/src/lib.rs")
        .expect("the rules are read");
    let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
    let mut names = BTreeSet::new();
    let mut rest = text.as_str();
    while let Some(at) = rest.find("pub use ") {
        let end = rest[at..].find(';').map_or(rest.len(), |end| at + end);
        let statement = &rest[at + "pub use ".len()..end];
        for word in statement.split(|c: char| !(c.is_alphanumeric() || c == '_')) {
            if !word.is_empty() {
                names.insert(word.to_owned());
            }
        }
        rest = &rest[end..];
    }
    names
}

/// The ranges of the bodies of the `impl`s of a text, each with the name
/// of the type it is for.
fn impl_types(text: &str) -> Vec<(usize, usize, String)> {
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    let mut from = 0;
    while let Some(at) = text[from..].find("impl") {
        let start = from + at;
        from = start + 4;
        let before = start > 0 && is_word(bytes[start - 1]);
        let after = bytes.get(start + 4).is_some_and(|byte| is_word(*byte));
        if before || after {
            continue;
        }
        let Some(brace) = text[start..].find('{') else {
            break;
        };
        let open = start + brace;
        let header = &text[start + 4..open];
        let header = header.split(" where").next().unwrap_or(header);
        let target = header.rsplit(" for ").next().unwrap_or(header);
        let target = target.trim_start();
        // Past the generics of the `impl`, the last segment of the path.
        let target = if header.trim_start().starts_with('<') && !header.contains(" for ") {
            let mut depth = 0_usize;
            let mut cut = 0;
            for (index, character) in target.char_indices() {
                match character {
                    '<' => depth += 1,
                    '>' => {
                        depth -= 1;
                        if depth == 0 {
                            cut = index + 1;
                            break;
                        }
                    }
                    _ => {}
                }
            }
            &target[cut..]
        } else {
            target
        };
        let path = target.trim().split('<').next().unwrap_or("");
        let type_ = path.rsplit("::").next().unwrap_or("").trim().to_owned();
        found.push((open, closing(bytes, open), type_));
    }
    found
}

/// The ranges of the bodies of the `impl`s of a text.
fn impls(text: &str) -> Vec<(usize, usize)> {
    let bytes = text.as_bytes();
    let mut ranges = Vec::new();
    let mut from = 0;
    while let Some(at) = text[from..].find("impl") {
        let start = from + at;
        from = start + 4;
        let before = start > 0 && is_word(bytes[start - 1]);
        let after = bytes.get(start + 4).is_some_and(|byte| is_word(*byte));
        if before || after {
            continue;
        }
        let Some(brace) = text[start..].find('{') else {
            break;
        };
        let open = start + brace;
        ranges.push((open, closing(bytes, open)));
    }
    ranges
}

/// Each function of a text with the range of its body, its name written
/// `free name` or `method name` by whether it stands in an `impl`.
fn functions(text: &str) -> Vec<(String, usize, usize)> {
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    let mut from = 0;
    while let Some(at) = text[from..].find("fn ") {
        let start = from + at;
        from = start + 3;
        if start > 0 && is_word(bytes[start - 1]) {
            continue;
        }
        let name: String = text[start + 3..]
            .chars()
            .take_while(|character| character.is_alphanumeric() || *character == '_')
            .collect();
        if name.is_empty() {
            continue;
        }
        // The body is the first brace after the signature, unless a `;`
        // comes first: a declaration with no body. A `;` inside brackets
        // is the length of an array type.
        let mut brackets = 0_usize;
        let ends = bytes[start..].iter().position(|&byte| match byte {
            b'[' => {
                brackets += 1;
                false
            }
            b']' => {
                brackets = brackets.saturating_sub(1);
                false
            }
            b'{' | b';' => brackets == 0,
            _ => false,
        });
        let Some(end) = ends else {
            continue;
        };
        if bytes[start + end] == b';' {
            continue;
        }
        let open = start + end;
        found.push((name, open, closing(bytes, open)));
    }
    let impls = impls(text);
    found
        .into_iter()
        .map(|(name, open, close)| {
            let method = impls
                .iter()
                .any(|(left, right)| *left < open && open < *right);
            let kind = if method { "method" } else { "free" };
            (format!("{kind} {name}"), open, close)
        })
        .collect()
}

/// The ranges of the arguments of each call of a guard.
fn guarded(text: &str) -> Vec<(usize, usize)> {
    let bytes = text.as_bytes();
    let mut ranges = Vec::new();
    for guard in ["nested(", "deeper("] {
        let mut from = 0;
        while let Some(at) = text[from..].find(guard) {
            let start = from + at;
            from = start + guard.len();
            if start > 0 && is_word(bytes[start - 1]) {
                continue;
            }
            let open = start + guard.len() - 1;
            ranges.push((open, closing(bytes, open)));
        }
    }
    ranges
}

/// The functions of a text on a cycle of calls that passes no guard. In
/// the rules, a closure's `check` and `state` are the rule's own.
fn unguarded_cycles(text: &str, rules: bool) -> Vec<String> {
    let bytes = text.as_bytes();
    let functions = functions(text);
    let names: BTreeSet<&str> = functions.iter().map(|(name, ..)| name.as_str()).collect();
    let guards = guarded(text);
    let mut edges: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    let receivers: &[&str] = if rules {
        &["self.", "Self::", "check.", "state."]
    } else {
        &["self.", "Self::"]
    };
    for (name, open, close) in &functions {
        for callee in &names {
            let (kind, bare_name) = callee.split_once(' ').expect("a kind and a name");
            let pattern = format!("{bare_name}(");
            let mut from = *open;
            while let Some(at) = text[from..*close].find(&pattern) {
                let start = from + at;
                from = start + pattern.len();
                if start > 0 && is_word(bytes[start - 1]) {
                    continue;
                }
                // A bare call is of a free function, a call on a receiver
                // of the rule's own of a method. A method of that name on
                // another value is no call of it.
                let before = &text[..start];
                // The receiver itself is a name, not a field of another
                // value: `self.state.evaluate(` is no call on `state`.
                let own = receivers.iter().any(|receiver| {
                    before.ends_with(receiver)
                        && before[..before.len() - receiver.len()]
                            .bytes()
                            .next_back()
                            .is_none_or(|byte| !is_word(byte) && byte != b'.')
                });
                let bare =
                    !before.ends_with('.') && !before.ends_with(':') && !before.ends_with("fn ");
                let calls = match kind {
                    "method" => own,
                    _ => bare,
                };
                if !calls {
                    continue;
                }
                if guards
                    .iter()
                    .any(|(left, right)| *left < start && start < *right)
                {
                    continue;
                }
                edges.entry(name.as_str()).or_default().insert(callee);
            }
        }
    }
    // A function is on a cycle where it reaches itself.
    let mut on_cycle = Vec::new();
    for name in &names {
        let mut seen = BTreeSet::new();
        let mut work: Vec<&str> = edges.get(name).into_iter().flatten().copied().collect();
        while let Some(next) = work.pop() {
            if seen.insert(next) {
                work.extend(edges.get(next).into_iter().flatten().copied());
            }
        }
        if seen.contains(name) {
            let (_, bare_name) = name.split_once(' ').expect("a kind and a name");
            on_cycle.push(bare_name.to_owned());
        }
    }
    on_cycle
}

/// The names of the integer constants of a text.
fn integer_constants(text: &str) -> Vec<String> {
    let integers = ["u8", "u16", "u32", "u64", "u128", "usize", "i32", "i64"];
    let mut found = Vec::new();
    let mut seen: Map<String, usize> = Map::default();
    for line in text.lines() {
        let line = line.trim_start();
        let line = line
            .strip_prefix("pub(crate) ")
            .or_else(|| line.strip_prefix("pub "))
            .unwrap_or(line);
        let Some(rest) = line.strip_prefix("const ") else {
            continue;
        };
        let Some((name, rest)) = rest.split_once(':') else {
            continue;
        };
        let type_ = rest.split('=').next().unwrap_or("").trim();
        if integers.contains(&type_) {
            let name = name.trim().to_owned();
            *seen.entry(name.clone()).or_default() += 1;
            found.push(name);
        }
    }
    found
}

/// Every table the checker keeps across steps of the walk, the
/// fields of each layer (`CheckerState`, `Asking`, `Searching`,
/// `Tokens`, `Walking`), of what the state reads and the walk holds of
/// the statement in work (`StatementFacts`, `StatementWalk`) and `Logs`, and of the two indices that are a `Map`, a `Set` or a
/// `Keyed`, each with what it is: an answer read
/// again, with what keeps it where it holds (a `Stamp` of what its reading
/// read, `luminus_checker_state`, `kept.rs`), or no answer and what it is. A
/// table added fails here until it says which.
const TABLES: &[(&str, &str)] = &[
    (
        "luminus_checker_state/src/checker.rs Surrounding aliases",
        "no answer: the names a block binds to a module, in a version of what the walk stands under, one for each change",
    ),
    (
        "luminus_checker_state/src/checker.rs CheckerState held",
        "an answer read again, off with `Shortcuts::kept`: the member a field of an instance holds, read off the table of instances, which no refinement gives",
    ),
    (
        "luminus_checker_state/src/checker.rs CheckerState own",
        "no answer: the members the block binds by name",
    ),
    (
        "luminus_checker_state/src/checker.rs CheckerState own_types",
        "no answer: the constructors of each `type` of the block",
    ),
    (
        "luminus_checker/src/layer.rs Walking fields",
        "no answer: where each constructor of the block was written",
    ),
    (
        "luminus_checker_state/src/checker.rs CheckerState innermost",
        "no answer: the innermost entry of the scope of each name",
    ),
    (
        "luminus_checker_state/src/checker.rs CheckerState innermost_of",
        "no answer: the innermost entry of the scope of each origin",
    ),
    (
        "luminus_checker_state/src/checker.rs CheckerState locals",
        "no answer: the place of each local in scope",
    ),
    (
        "luminus_checker_tokens/src/layer.rs Tokens reservations_open",
        "no answer: the statements reserved in front whose part is not walked yet, by their unknown, each with the serial of its sequence",
    ),
    (
        "luminus_checker_asking/src/layer.rs Asking premises",
        "no answer: the chain of goals the table of instances gave, by the unknown of each premise, which a goal that repeats an ancestor reads (`instances.rs`, `from_table`); an attempt given up takes back what it entered",
    ),
    (
        "luminus_checker/src/layer.rs StatementWalk ends_at",
        "no answer: the part in work each block, `match` or loop ends, by its node",
    ),
    (
        "luminus_checker_state/src/logs.rs Logs as_written",
        "no answer: the text a local bound with no name was written as",
    ),
    (
        "luminus_checker_search/src/layer.rs Logs kept_decisions",
        "no answer: the hypotheses of the scope a hole that waits is decided again from, kept when it waited",
    ),
    (
        "luminus_checker_search/src/layer.rs Logs hole_fails",
        "no answer: what a hole a part left to the stages says where it fails",
    ),
    (
        "luminus_checker/src/layer.rs Logs cells",
        "no answer: the cell of each local with an address in scope",
    ),
    (
        "luminus_checker_tokens/src/layer.rs Logs thawed",
        "no answer: each access a `Frozen` thawed and not frozen again yet, by the local the thaw bound it to",
    ),
    (
        "luminus_checker_state/src/logs.rs Logs started",
        "no answer: the erased fields a start gave a value, by the shell of the start",
    ),
    (
        "luminus_checker_asking/src/unify.rs Hypotheses by_head",
        "an answer read again: each hypothesis under the binder it was entered for, read where that binder's `Stamp` holds (`Indexed`)",
    ),
    (
        "luminus_checker_asking/src/unify.rs Hypotheses by_side",
        "an answer read again, as `by_head`",
    ),
    (
        "luminus_checker_asking/src/unify.rs Hypotheses by_result_head",
        "an answer read again, as `by_head`",
    ),
    (
        "luminus_checker_asking/src/unify.rs Hypotheses by_token_head",
        "an answer read again, as `by_head`",
    ),
    (
        "luminus_checker_asking/src/unify.rs Hypotheses by_root",
        "an answer read again, as `by_head`",
    ),
    (
        "luminus_checker_asking/src/unify.rs Hypotheses by_term",
        "an answer read again, as `by_head`",
    ),
    (
        "luminus_checker_asking/src/unify.rs Hypotheses defined_by",
        "an answer read again, as `by_head`",
    ),
    (
        "luminus_checker_asking/src/unify.rs Hypotheses defined_under",
        "an answer read again, as `by_head`",
    ),
    (
        "luminus_checker_state/src/dependents.rs ByLocalNamed of",
        "an answer read again: the locals whose types, or values, name a local, read off the mentions as written, which no refinement gives; read while its binder stands (`indexed`), and a local whose type or value holds an unknown not solved yet kept apart (`open`)",
    ),
];

/// The fields of a struct, or of the list of the `logs!` macro, whose
/// type is a table (`Map`, `Set`, `Keyed`): each as `file struct field`. Field types are read at depth zero of their
/// brackets, so one written over several lines is one.
fn tables_of(name: &str, owner: &str, body: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut depth = 0_i32;
    let mut field = String::new();
    let mut flush = |field: &mut String| {
        let declared = field.trim();
        // Past its visibility, `pub`, `pub(crate)` or `pub(in path)`, whose
        // path holds colons of its own.
        let declared = match declared.strip_prefix("pub") {
            Some(rest) if rest.starts_with('(') => {
                rest.split_once(')').map_or(rest, |(_, declared)| declared)
            }
            Some(rest) => rest,
            None => declared,
        };
        if let Some((field_name, type_)) = declared.split_once(':') {
            let field_name = field_name.trim();
            if ["Map<", "Set<", "Keyed<"]
                .iter()
                .any(|table| type_.contains(table))
            {
                found.push(format!("{name} {owner} {field_name}"));
            }
        }
        field.clear();
    };
    for character in body.chars() {
        match character {
            '<' | '(' | '[' | '{' => depth += 1,
            '>' | ')' | ']' | '}' => depth -= 1,
            _ => {}
        }
        if character == ',' && depth == 0 {
            flush(&mut field);
        } else {
            field.push(character);
        }
    }
    flush(&mut field);
    found
}

/// The body of `struct NAME` in `text`, or of the `logs!` list: what
/// stands between its braces.
fn body_of<'t>(text: &'t str, opening: &str) -> Option<&'t str> {
    let start = text.find(opening)? + opening.len();
    let open = start + text[start..].find('{')?;
    let close = closing(text.as_bytes(), open);
    Some(&text[open + 1..close])
}

#[test]
fn every_table_of_the_checker_is_listed() {
    let mut found = Vec::new();
    for file in sources() {
        let name = name_of(&file);
        if !name.starts_with("luminus_checker") {
            continue;
        }
        let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
        for (owner, opening) in [
            ("CheckerState", "struct CheckerState<'s>"),
            ("StatementFacts", "struct StatementFacts<'s>"),
            ("StatementWalk", "struct StatementWalk<'s>"),
            ("Asking", "struct Asking<'s>"),
            ("Searching", "struct Searching<'s>"),
            ("Tokens", "struct Tokens<'s>"),
            ("Walking", "struct Walking<'s>"),
            ("Logs", "logs! "),
            ("Hypotheses", "struct Hypotheses"),
            ("ByLocalNamed", "struct ByLocalNamed"),
            ("Surrounding", "struct Surrounding<'s>"),
        ] {
            if let Some(body) = body_of(&text, opening) {
                // The list of `logs!` follows the names of its structs.
                let body = match owner {
                    "Logs" => body.split_once(';').map_or(body, |(_, list)| list),
                    _ => body,
                };
                found.extend(tables_of(&name, owner, body));
            }
        }
    }
    let listed: Vec<String> = TABLES
        .iter()
        .map(|(place, _)| (*place).to_owned())
        .collect();
    let unlisted: Vec<&String> = found
        .iter()
        .filter(|place| !listed.contains(place))
        .collect();
    let gone: Vec<&String> = listed
        .iter()
        .filter(|place| !found.contains(place))
        .collect();
    assert!(
        unlisted.is_empty() && gone.is_empty(),
        "a table of values not listed: {unlisted:#?}\nlisted and not found: {gone:#?}"
    );
}

/// Each maker of a diagnostic whose code, written where it is made, has
/// several sections names the one its error was found by: `Diagnostic::new`
/// followed by `.found_by(`, and never `error(`, the maker of a code of
/// one section. The top of the module says what is scanned.
#[test]
fn a_maker_of_a_code_of_several_sections_names_one() {
    let several: Vec<String> = luminus_diagnostics::Code::all()
        .filter(|code| code.rules().len() > 1)
        .map(|code| format!("{code:?}"))
        .collect();
    let mut found = Vec::new();
    for file in sources() {
        let name = name_of(&file);
        let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
        let bytes = text.as_bytes();
        for maker in ["Diagnostic::new(", ".error("] {
            let mut from = 0;
            while let Some(at) = text[from..].find(maker) {
                let open = from + at + maker.len() - 1;
                from = open + 1;
                let close = closing(bytes, open);
                let first = text[open + 1..close - 1].split(',').next().unwrap_or("");
                let Some(code) = first.trim().strip_prefix("Code::") else {
                    continue;
                };
                if !several.iter().any(|name| name == code) {
                    continue;
                }
                let named = maker == "Diagnostic::new("
                    && text[close..].trim_start().starts_with(".found_by(");
                if !named {
                    found.push(format!("{name}: {maker}Code::{code}"));
                }
            }
        }
    }
    assert!(
        found.is_empty(),
        "a code of several sections made with none named: {found:?}"
    );
}

/// The layers of the checker and of the rules, from the top, each by the
/// crate that defines it: one chain, each reaching the next by
/// dereference. A method call on a layer takes the first method of its
/// name it can see down the chain, and a method it cannot see, private to
/// another crate, is passed over for one further down: so a name is one
/// method along the chain, or a call of it can be taken for another.
const CHAIN: &[(&str, &str)] = &[
    ("luminus_checker", "Walking"),
    ("luminus_checker_tokens", "Tokens"),
    ("luminus_checker_search", "Searching"),
    ("luminus_checker_asking", "Asking"),
    ("luminus_checker_state", "Checker"),
    ("luminus_rules", "Check"),
    ("luminus_writer", "Writing"),
    ("luminus_typing", "Typing"),
    ("luminus_count", "Counting"),
    ("luminus_conversion", "Converting"),
    ("luminus_work", "Work"),
];

/// The traits on a layer each method of which is the method of the same
/// name of a layer below, called by its path: a call taken for one is
/// taken for the other, which it is.
const MIRRORS: &[(&str, &str)] = &[(
    "Reads",
    "what a check in work and one that ended (`Judged`) are read by, to say what the rules refused",
)];

/// The methods with a receiver at the top level of the block `open..close`
/// of a text, in order.
fn receiver_methods(text: &str, open: usize, close: usize) -> Vec<String> {
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    let mut depth = 0_usize;
    let mut at = open;
    while at < close {
        match bytes[at] {
            b'{' => depth += 1,
            b'}' => depth = depth.saturating_sub(1),
            b'f' if depth == 1
                && text[at..].starts_with("fn ")
                && (at == 0 || !is_word(bytes[at - 1])) =>
            {
                let name: String = text[at + 3..]
                    .chars()
                    .take_while(|character| is_word(*character as u8))
                    .collect();
                let after = &text[at + 3 + name.len()..];
                let parameters = after.find('(').map_or("", |paren| &after[paren + 1..]);
                let mut receiver = parameters.trim_start().trim_start_matches('&').trim_start();
                if receiver.starts_with('\'') {
                    receiver = receiver
                        .trim_start_matches(|c: char| c == '\'' || is_word(c as u8))
                        .trim_start();
                }
                let receiver = receiver
                    .strip_prefix("mut ")
                    .unwrap_or(receiver)
                    .trim_start();
                let is_self = receiver.starts_with("self")
                    && !receiver[4..].starts_with(|c: char| is_word(c as u8));
                if is_self && !name.is_empty() {
                    found.push(name);
                }
                at += 3;
                continue;
            }
            _ => {}
        }
        at += 1;
    }
    found
}

/// The last segment of a path, past its generics: `crate::layer::Layer<'s>`
/// is `Layer`.
fn last_segment(path: &str) -> &str {
    let path = path.trim().trim_start_matches('&').trim_start();
    let path = path.strip_prefix("mut ").unwrap_or(path);
    let path = path.split('<').next().unwrap_or("");
    path.rsplit("::").next().unwrap_or("").trim()
}

/// Each `impl` of a text: its generics, the trait it is of if any, the
/// type it is for, and the range of its body.
fn impl_headers(text: &str) -> Vec<(String, Option<String>, String, usize, usize)> {
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    let mut from = 0;
    while let Some(at) = text[from..].find("impl") {
        let start = from + at;
        from = start + 4;
        if (start > 0 && is_word(bytes[start - 1]))
            || bytes.get(start + 4).is_some_and(|byte| is_word(*byte))
        {
            continue;
        }
        let Some(brace) = text[start..].find('{') else {
            break;
        };
        if text[start..start + brace].contains(';') {
            continue;
        }
        let open = start + brace;
        let header = text[start + 4..open].trim();
        let header = header.split(" where").next().unwrap_or(header).trim();
        let (generics, rest) = if header.starts_with('<') {
            let mut depth = 0_usize;
            let mut cut = header.len();
            for (index, character) in header.char_indices() {
                match character {
                    '<' => depth += 1,
                    '>' => {
                        depth -= 1;
                        if depth == 0 {
                            cut = index + 1;
                            break;
                        }
                    }
                    _ => {}
                }
            }
            (header[..cut].to_owned(), header[cut..].trim())
        } else {
            (String::new(), header)
        };
        let (trait_, type_) = match rest.split_once(" for ") {
            Some((trait_, type_)) => (Some(last_segment(trait_).to_owned()), type_),
            None => (None, rest),
        };
        found.push((
            generics,
            trait_,
            last_segment(type_).to_owned(),
            open,
            closing(bytes, open),
        ));
    }
    found
}

#[test]
fn a_name_is_one_method_along_the_chain_of_layers() {
    struct Source {
        krate: String,
        name: String,
        text: String,
    }
    let sources: Vec<Source> = sources()
        .into_iter()
        .map(|file| {
            let name = name_of(&file);
            Source {
                krate: name.split('/').next().unwrap_or("").to_owned(),
                text: strip(&std::fs::read_to_string(&file).expect("a source is read")),
                name,
            }
        })
        .collect();
    let word_after = |text: &str, at: usize| -> String {
        text[at..]
            .chars()
            .take_while(|character| is_word(*character as u8))
            .collect()
    };
    // The types each crate defines, and the methods of each trait.
    let mut defined: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    let mut traits: BTreeMap<String, Vec<Vec<String>>> = BTreeMap::new();
    for source in &sources {
        for keyword in ["struct ", "enum "] {
            for (at, _) in source.text.match_indices(keyword) {
                if at > 0 && is_word(source.text.as_bytes()[at - 1]) {
                    continue;
                }
                let name = word_after(&source.text, at + keyword.len());
                defined.entry(&source.krate).or_default().insert(name);
            }
        }
        for (at, _) in source.text.match_indices("trait ") {
            if at > 0 && is_word(source.text.as_bytes()[at - 1]) {
                continue;
            }
            let name = word_after(&source.text, at + "trait ".len());
            let rest = &source.text[at..];
            let Some(open) = rest.find(['{', ';']) else {
                continue;
            };
            if rest.as_bytes()[open] == b';' || name.is_empty() {
                continue;
            }
            let open = at + open;
            let close = closing(source.text.as_bytes(), open);
            traits
                .entry(name)
                .or_default()
                .push(receiver_methods(&source.text, open, close));
        }
    }
    // A trait implemented on a layer is named once in the workspace, so
    // its name says which it is.
    let methods_of = |trait_: &str, own: Vec<String>| -> Vec<String> {
        let mut all = own;
        if let Some([defaults]) = traits.get(trait_).map(Vec::as_slice) {
            all.extend(defaults.iter().cloned());
        }
        all
    };
    let layer = |krate: &str, type_: &str, trait_: bool| -> Option<&'static str> {
        let (home, name) = CHAIN.iter().find(|(_, name)| *name == type_)?;
        let ours = krate == *home;
        let another = defined
            .get(krate)
            .is_some_and(|types| types.contains(type_));
        (ours || (trait_ && !another)).then_some(*name)
    };
    // Each method on each layer, by whose it is: `inherent` or the trait.
    let mut on: BTreeMap<String, BTreeSet<(&str, String)>> = BTreeMap::new();
    let mut implements: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    let mut blankets = Vec::new();
    let mut in_macro = Vec::new();
    let mut invoked = Vec::new();
    for source in &sources {
        let text = &source.text;
        let macro_body = text.find("macro_rules! layer ").map(|at| {
            let open = at + text[at..].find('{').unwrap_or(0);
            (open, closing(text.as_bytes(), open))
        });
        for (generics, trait_, type_, open, close) in impl_headers(text) {
            let methods = receiver_methods(text, open, close);
            if macro_body.is_some_and(|(start, end)| start < open && open < end) {
                if type_ == "$upper" {
                    in_macro.push((trait_, methods));
                }
                continue;
            }
            let generic = generics.contains(&format!("{type_}:"));
            if generic {
                blankets.push((generics, trait_, type_, methods));
                continue;
            }
            let Some(layer) = layer(&source.krate, &type_, trait_.is_some()) else {
                continue;
            };
            match trait_ {
                Some(trait_) => {
                    for method in methods_of(&trait_, methods) {
                        on.entry(method)
                            .or_default()
                            .insert((layer, format!("trait {trait_}")));
                    }
                    implements.entry(layer).or_default().insert(trait_);
                }
                None => {
                    for method in methods {
                        on.entry(method)
                            .or_default()
                            .insert((layer, format!("inherent, {}", source.name)));
                    }
                }
            }
        }
        for (at, _) in text.match_indices("layer!(") {
            invoked.push(word_after(text, at + "layer!(".len()));
        }
    }
    for type_ in &invoked {
        let Some((_, layer)) = CHAIN.iter().find(|(_, name)| name == type_) else {
            continue;
        };
        for (trait_, methods) in &in_macro {
            let Some(trait_) = trait_ else { continue };
            for method in methods_of(trait_, methods.clone()) {
                on.entry(method)
                    .or_default()
                    .insert((layer, format!("trait {trait_}")));
            }
            implements.entry(layer).or_default().insert(trait_.clone());
        }
    }
    // A blanket impl over a bound is on each layer that has the bound.
    loop {
        let mut grew = false;
        for (generics, trait_, type_, methods) in &blankets {
            let Some(trait_) = trait_ else { continue };
            let bound_at = generics.find(&format!("{type_}:")).unwrap_or(0) + type_.len() + 1;
            let bound = word_after(
                generics,
                bound_at + generics[bound_at..].len() - generics[bound_at..].trim_start().len(),
            );
            for (_, layer) in CHAIN {
                let has = implements
                    .get(layer)
                    .is_some_and(|all| all.contains(&bound));
                if has && implements.entry(layer).or_default().insert(trait_.clone()) {
                    grew = true;
                    for method in methods_of(trait_, methods.clone()) {
                        on.entry(method)
                            .or_default()
                            .insert((layer, format!("trait {trait_}")));
                    }
                }
            }
        }
        if !grew {
            break;
        }
    }
    let mirrors: Vec<String> = MIRRORS
        .iter()
        .map(|(trait_, _)| format!("trait {trait_}"))
        .collect();
    let mut clashes = Vec::new();
    for (method, owners) in &on {
        let owners: BTreeSet<&(&str, String)> = owners
            .iter()
            .filter(|(_, whose)| !mirrors.contains(whose))
            .collect();
        let layers: BTreeSet<&str> = owners.iter().map(|(layer, _)| *layer).collect();
        let whose: BTreeSet<&str> = owners
            .iter()
            .map(|(_, whose)| whose.split(',').next().unwrap_or(""))
            .collect();
        // One layer's own method with its mirror for the layers above it
        // (`<Layer>ForRules`), or one trait's on every layer.
        let one_trait = whose.len() == 1 && whose.iter().all(|whose| whose.starts_with("trait "));
        if layers.len() > 1 && !one_trait {
            let listed: Vec<String> = owners
                .iter()
                .map(|(layer, whose)| format!("{layer} ({whose})"))
                .collect();
            clashes.push(format!("{method}: {}", listed.join(", ")));
        }
    }
    let defined_twice: Vec<&String> = implements
        .values()
        .flatten()
        .filter(|trait_| traits.get(*trait_).is_some_and(|all| all.len() > 1))
        .collect();
    assert!(
        clashes.is_empty() && defined_twice.is_empty(),
        "a name that is a method of two layers of the chain, other than one trait's: {clashes:#?}; \
         a trait of a layer named twice in the workspace: {defined_twice:?}"
    );
}

/// A question asked of a value, a shape, a form or a declaration is
/// written once, beside its enum, by a `match` that names every variant,
/// and every reader asks it (`compiler/CLAUDE.md`, A defect that recurs).
/// A test for one variant by `matches!`, `if let`, `while let` or
/// `let ... else` says "no" in silence for a variant added later, and for
/// a value not known yet. A test for a variant listed here fails outside
/// the modules of its enum, with the question that answers it. The enums
/// every variant of which is asked so are read from their declarations
/// (`WHOLE_ENUMS`); listed here are every variant of the enums of the
/// reduced form, and of the `Head` of values, `Shape`, `HeadShape` and
/// `LiteralShape` only some, and a test for another of their variants
/// passes here. The third column names those modules, and the crates
/// where the name means another enum. The question of a type whose head
/// may be an unknown has three answers (`luminus_conversion`,
/// `weak_head.rs`, `Settled`); the view of a value as it stands has two
/// (`AsItStands`).
const QUESTIONS: &[(&str, &str, &[&str])] = &[
    (
        "Head::Local(",
        "Head::local",
        &["luminus_values/src/value.rs"],
    ),
    (
        "Head::Unknown(",
        "Head::unknown",
        &["luminus_values/src/value.rs"],
    ),
    (
        "Head::Definition(",
        "Head::definition",
        &["luminus_values/src/value.rs"],
    ),
    (
        "Head::Cast(",
        "Head::cast",
        &["luminus_values/src/value.rs"],
    ),
    (
        "Head::Member(",
        "Head::member",
        &["luminus_values/src/value.rs"],
    ),
    (
        "Head::Unopened(",
        "Head::unopened",
        &["luminus_values/src/value.rs"],
    ),
    (
        "Head::Join(",
        "Head::join",
        &["luminus_values/src/value.rs"],
    ),
    (
        "Shape::Local(",
        "Shape::local",
        &[
            "luminus_typing/src/shape.rs",
            "luminus_conversion/",
            "luminus_values/src/shape.rs",
        ],
    ),
    (
        "Shape::Neutral(",
        "Shape::neutral",
        &[
            "luminus_typing/src/shape.rs",
            "luminus_conversion/",
            "luminus_values/src/shape.rs",
        ],
    ),
    (
        "Shape::Literal(",
        "Shape::literal",
        &[
            "luminus_typing/src/shape.rs",
            "luminus_conversion/",
            "luminus_values/src/shape.rs",
        ],
    ),
    (
        "Shape::Tuple(",
        "Shape::tuple",
        &[
            "luminus_typing/src/shape.rs",
            "luminus_conversion/",
            "luminus_values/src/shape.rs",
        ],
    ),
    (
        "Shape::Unknown {",
        "Shape::unknown",
        &[
            "luminus_typing/src/shape.rs",
            "luminus_conversion/",
            "luminus_values/src/shape.rs",
        ],
    ),
    (
        "Shape::Rigid(",
        "Shape::member_applied, or a match that names Constructed",
        &[
            "luminus_typing/src/shape.rs",
            "luminus_conversion/",
            "luminus_values/src/shape.rs",
        ],
    ),
    (
        "Shape::Constructed(",
        "Shape::member_applied, or a match that names Rigid",
        &[
            "luminus_typing/src/shape.rs",
            "luminus_conversion/",
            "luminus_values/src/shape.rs",
        ],
    ),
    (
        "HeadShape::Local(",
        "HeadShape::local",
        &["luminus_typing/src/shape.rs"],
    ),
    (
        "HeadShape::Definition(",
        "HeadShape::definition",
        &["luminus_typing/src/shape.rs"],
    ),
    (
        "HeadShape::Member(",
        "HeadShape::member",
        &["luminus_typing/src/shape.rs"],
    ),
    (
        "HeadShape::Unknown {",
        "HeadShape::unknown",
        &["luminus_typing/src/shape.rs"],
    ),
    (
        "LiteralShape::List {",
        "LiteralShape::list",
        &["luminus_typing/src/shape.rs"],
    ),
    (
        "Expression::",
        "Expression::name, named, constructor, operand, literal, tuple, tuple_type, is_hole, is_sort, marked, function, inductive_type, part_with_ends or operation, or Statement::type_source, called_once or path",
        &["luminus_reduced/", "luminus_syntax/"],
    ),
    (
        "Postfix::",
        "Postfix::field, call, step or of_place",
        &["luminus_reduced/", "luminus_syntax/"],
    ),
    (
        "Pattern::",
        "Pattern::apart, binder_name, bare, discards, on_module or alias, or Statement::pattern_parts",
        &["luminus_reduced/", "luminus_syntax/"],
    ),
    (
        "StatementForm::",
        "StatementForm::declaring, binding or expression, or Statement::attributes",
        &["luminus_reduced/", "luminus_syntax/"],
    ),
    (
        "BinderForm::",
        "BinderForm::bound, name, default or is_variadic",
        &["luminus_reduced/", "luminus_syntax/"],
    ),
    (
        "LiteralKind::",
        "Expression::literal and LiteralKind::takes_the_type_expected, or a match that names every kind",
        &["luminus_reduced/"],
    ),
    (
        "Head::Constructor(",
        "Head::constructor of Pattern::apart",
        &["luminus_reduced/"],
    ),
    (
        "Head::Tuple",
        "Head::is_tuple of Pattern::apart, or Pattern::on_module",
        &["luminus_reduced/", "luminus_conversion/"],
    ),
    (
        "Step::Field(",
        "Step::field, or Postfix::field",
        &[
            "luminus_reduced/",
            "luminus_checker_asking/",
            "luminus_checker_tokens/",
            "luminus_conversion/",
            "luminus_typing/",
        ],
    ),
    (
        "Step::Index(",
        "Postfix::step, by a match that names every step",
        &["luminus_reduced/"],
    ),
    (
        "Step::Dereference",
        "Postfix::step, by a match that names every step",
        &["luminus_reduced/"],
    ),
    (
        "Naming::",
        "Expression::name, or a match that names every group of Expression::named",
        &["luminus_reduced/"],
    ),
    (
        "OfPlace::",
        "Postfix::step or field, or a match that names every group of Postfix::of_place",
        &["luminus_reduced/"],
    ),
    (
        "TypeSource::",
        "a match that names every group of Statement::type_source",
        &["luminus_reduced/"],
    ),
    (
        "OperationForm::",
        "a match that names every group of Expression::operation",
        &["luminus_reduced/"],
    ),
    (
        "FunctionWritten::",
        "FunctionWritten::body, label or signature, or a match that names every group of Expression::function",
        &["luminus_reduced/"],
    ),
    (
        "PartWithEnds::",
        "a match that names every group of Expression::part_with_ends",
        &["luminus_reduced/"],
    ),
    (
        "Declaring::",
        "Declaring::name, or a match that names every group of StatementForm::declaring",
        &["luminus_reduced/"],
    ),
];

/// The patterns of the tests for one variant in a text: what `matches!`
/// tests, after its first entry, and what a `let` binds, up to its `=`.
fn tested_patterns(text: &str) -> Vec<(usize, &str)> {
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    for (at, _) in text.match_indices("matches!(") {
        let open = at + "matches!".len();
        let close = closing(bytes, open) - 1;
        let mut depth = 0;
        let comma = (open + 1..close).find(|&index| {
            match bytes[index] {
                b'(' | b'[' | b'{' => depth += 1,
                b')' | b']' | b'}' => depth -= 1,
                _ => {}
            }
            depth == 0 && bytes[index] == b','
        });
        if let Some(comma) = comma {
            found.push((at, &text[comma..close]));
        }
    }
    for (at, _) in text.match_indices("let ") {
        if at > 0 && is_word(bytes[at - 1]) {
            continue;
        }
        let mut depth = 0;
        let mut end = None;
        for index in at + 4..bytes.len() {
            match bytes[index] {
                b'(' | b'[' | b'{' => depth += 1,
                b')' | b']' | b'}' => depth -= 1,
                b';' if depth <= 0 => break,
                b'=' if depth == 0
                    && !matches!(bytes[index + 1], b'=' | b'>')
                    && !matches!(bytes[index - 1], b'=' | b'!' | b'<' | b'>') =>
                {
                    end = Some(index);
                    break;
                }
                _ => {}
            }
        }
        if let Some(end) = end {
            found.push((at, &text[at..end]));
        }
    }
    found
}

/// An enum read whole: the file that declares it, its name, the
/// question to ask, and the other places that read its variants, each
/// with why.
type WholeEnum = (
    &'static str,
    &'static str,
    &'static str,
    &'static [(&'static str, &'static str)],
);

/// The enums every variant of which is asked by a question written once
/// beside the enum: the file that declares it, the enum, the question to
/// ask, and each other place that reads its variants by their patterns,
/// with why. A test for one of their variants fails anywhere else. The
/// variants are read from the declaration (`variants_of`), so a variant
/// added is tested for as the others are.
const WHOLE_ENUMS: &[WholeEnum] = &[
    (
        "luminus_values/src/value.rs",
        "Value",
        "a question of `Settled`, or of `AsItStands`",
        &[
            (
                "luminus_values/",
                "the crate of values, whose machine reads each kind of value it computes",
            ),
            (
                "luminus_conversion/src/weak_head.rs",
                "the one maker of a `Settled`, which reads the head of a value to say whether it waits",
            ),
        ],
    ),
    (
        "luminus_values/src/value.rs",
        "Elimination",
        "a question of `Elimination`",
        &[],
    ),
    (
        "luminus_values/src/value.rs",
        "LiteralNode",
        "a question of `LiteralNode`",
        &[],
    ),
    (
        "luminus_values/src/value.rs",
        "RowNode",
        "a question of `RowNode`",
        &[],
    ),
    (
        "luminus_typing/src/shape.rs",
        "EliminationShape",
        "a question of `EliminationShape`",
        &[],
    ),
    (
        "luminus_terms/src/form.rs",
        "Form",
        "a question of `Form`",
        &[(
            "luminus_typing/src/forms.rs",
            "the driver of a finished term, which reads a form by a pattern that names every part (`the_driver_names_every_part_of_a_form`)",
        )],
    ),
    (
        "luminus_terms/src/form.rs",
        "SequenceStatement",
        "a question of `SequenceStatement`",
        &[],
    ),
    (
        "luminus_terms/src/form.rs",
        "Declaration",
        "a question of `Declaration`",
        &[],
    ),
];

/// The variants of the enum `name` declared in `file`, each as its path,
/// `Enum::Variant`, read from the declaration.
fn variants_of(file: &str, name: &str) -> Vec<String> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join(file);
    let text = strip(&std::fs::read_to_string(&path).expect("the file of an enum is read"));
    let bytes = text.as_bytes();
    let declared = format!("pub enum {name}");
    let at = text
        .match_indices(&declared)
        .map(|(at, _)| at + declared.len())
        .find(|&end| !is_word(bytes[end]))
        .unwrap_or_else(|| panic!("`{name}` is declared in {file}"));
    let start = at + text[at..].find('{').expect("the body of an enum") + 1;
    let mut depth = 1;
    let mut variants = Vec::new();
    let mut word = String::new();
    for character in text[start..].chars() {
        match character {
            '{' | '(' | '[' | '<' => depth += 1,
            '>' if depth > 1 => depth -= 1,
            '}' | ')' | ']' => {
                depth -= 1;
                if depth == 0 {
                    break;
                }
            }
            _ => {}
        }
        if depth == 1 && (character.is_alphanumeric() || character == '_') {
            word.push(character);
        } else if depth >= 1 && !word.is_empty() {
            if word.starts_with(char::is_uppercase) {
                variants.push(format!("{name}::{word}"));
            }
            word.clear();
        }
    }
    variants
}

/// Whether a pattern names the path `variant` whole: a variant whose
/// name begins another's, as `Form::Function` begins
/// `Form::FunctionType`, is not named by the other.
fn names(pattern: &str, variant: &str) -> bool {
    let bytes = pattern.as_bytes();
    pattern.match_indices(variant).any(|(at, _)| {
        let end = at + variant.len();
        (at == 0 || !is_word(bytes[at - 1])) && bytes.get(end).is_none_or(|&byte| !is_word(byte))
    })
}

#[test]
fn a_value_is_asked_by_its_questions() {
    let whole: Vec<(String, &str, Vec<&str>)> = WHOLE_ENUMS
        .iter()
        .flat_map(|&(file, name, question, besides)| {
            let variants = variants_of(file, name);
            assert!(
                variants.len() > 1,
                "the variants of `{name}` are read: {variants:?}"
            );
            let allowed: Vec<&str> = std::iter::once(file)
                .chain(besides.iter().map(|&(place, _)| place))
                .collect();
            variants
                .into_iter()
                .map(move |variant| (variant, question, allowed.clone()))
        })
        .collect();
    let mut found = BTreeSet::new();
    for file in sources() {
        let name = name_of(&file);
        let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
        for (at, pattern) in tested_patterns(&text) {
            // A line of `QUESTIONS` is a part of a pattern, as `Expression::`
            // for every variant; an enum read whole names each variant.
            let questions = QUESTIONS
                .iter()
                .map(|&(variant, question, allowed)| {
                    (pattern.contains(variant), variant, question, allowed)
                })
                .chain(whole.iter().map(|(variant, question, allowed)| {
                    (
                        names(pattern, variant),
                        variant.as_str(),
                        *question,
                        allowed.as_slice(),
                    )
                }));
            for (named, variant, question, allowed) in questions {
                if named && !allowed.iter().any(|prefix| name.starts_with(prefix)) {
                    let line = text[..at].matches('\n').count() + 1;
                    found.insert(format!("{name}:{line}: {variant} asked of {question}"));
                }
            }
        }
    }
    assert!(
        found.is_empty(),
        "a variant tested for where its question answers: {found:#?}"
    );
}

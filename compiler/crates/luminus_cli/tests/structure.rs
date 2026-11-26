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
//!   (`luminus_kernel`, `asked.rs`). The kernel's driver of a finished
//!   term names every part of each form it reads in one pattern, so a
//!   part added to a form does not compile there until the driver hands
//!   it to a rule, and a form read only with `..` fails here in the
//!   commit that writes it.
//! - A rule is handed the door and not the engine (`luminus_kernel`,
//!   `door.rs`). `ON_THE_ENGINE` lists the files that write a function
//!   on the engine, and `TAKES_THE_ENGINE` how often each file takes the
//!   engine from the door: a file in neither cannot reach the engine,
//!   which the compiler holds, and one that starts to fails here.
//! - A limit only refuses (`CLAUDE.md`). `CONSTANTS` lists each integer
//!   constant of the sources, with whether it is a bound and what it
//!   refuses, or why it changes no answer. A constant that would stand
//!   for a bound fails here until it is said which.
//! - A feature of the checker talks to another by its questions
//!   (`luminus_checker`, `features/mod.rs`), and a feature of the elaborator
//!   to another by asking (`luminus_elaboration`, `features/mod.rs`): each
//!   names no function of another, but of the modules made to be shared
//!   (`Apart`).
//! - What rules share reaches no answer in the order of their steps
//!   (`luminus_structures`, `shareable.rs`). `ARENAS_TAKEN_APART` lists
//!   each place that takes an arena apart, whose values are in the order
//!   they were pushed. `UNSAFE_CODE` lists the files that may write
//!   `unsafe`, so the types that change behind a shared reference are the
//!   stores and memos of the shareable module, and nothing else can be
//!   held in what rules share.
//! - A rule's answer follows from its question and its replies alone
//!   (`luminus_rules`, `driving.rs`), so the
//!   rules hold no state of the process or of a thread: `GLOBAL_STATE`
//!   lists each file of the checker and the crates rules are written with
//!   that writes a `static`, a `thread_local!`, an atomic or a lock, with
//!   what it stands on.
//! - The checker is written again, not built on the kernel of today:
//!   `CHECKER_DEPENDS_ON` lists the crates it reads.
//! - Only the engine names its crossing, `luminus_rules::engine`, which
//!   makes holes, the engine's refusal and a datum from its word.
//!
//! The scan works by name within a file: a function is a `fn` and the
//! braces of its body, a method one inside an `impl`. A call is its name
//! followed by `(`: bare, of a free function; on `self` or `Self`, of a
//! method; and in the kernel, on the `check` or the `state` a closure of
//! a rule is given, of a method. A call inside the parentheses of
//! `nested(` or `deeper(` is guarded, and so is a call awaited, whose
//! frame is on the frame stack of its run, the native stack bounded by
//! the executor (`luminus_rules`, `runs.rs`, `begin`). So a
//! cycle through a function of another file, or through a closure kept
//! and called later, is not seen. Comments, strings and character
//! literals are skipped.
//!
//! Time: O(the bytes of the sources).

use luminus_structures::Map;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// Each function on a cycle of calls that passes no guard, by the crate
/// and the file, and what bounds the depth of the recursion.
const RECURSIONS: &[(&str, &str)] = &[
    (
        "luminus_checker/src/describe.rs written",
        "four levels: the words of a value in a fault are written four parts deep, past which \
         a part is `…`",
    ),
    (
        "luminus_checker/src/describe.rs written_head",
        "four levels: the words of a value in a fault are written four parts deep, past which \
         a part is `…`",
    ),
    (
        "luminus_elaboration/src/readable.rs binders",
        "`NODES` nodes: a term the trace writes is written that many nodes deep at most, past \
         which a part is `…`",
    ),
    (
        "luminus_elaboration/src/readable.rs call",
        "`NODES` nodes: a term the trace writes is written that many nodes deep at most, past \
         which a part is `…`",
    ),
    (
        "luminus_elaboration/src/readable.rs list",
        "`NODES` nodes: a term the trace writes is written that many nodes deep at most, past \
         which a part is `…`",
    ),
    (
        "luminus_elaboration/src/readable.rs term",
        "`NODES` nodes: a term the trace writes is written that many nodes deep at most, past \
         which a part is `…`",
    ),
    (
        "luminus_elaborator/src/tokens/mend.rs mended_at",
        "one level for each field of a record held in place in a cell, mended from the \
         pieces of its cut: the nesting of the cell type as written",
    ),
    (
        "luminus_elaborator/src/tokens/mend.rs piece_at",
        "one level for each field of a record held in place in a cell, mended from the \
         pieces of its cut: the nesting of the cell type as written",
    ),
    (
        "luminus_rule/src/identity.rs identical",
        "one level for each tuple, `Option` or list a part's type is written in: the \
         nesting of the type as written",
    ),
    (
        "luminus_rule/src/identity.rs hashed",
        "one level for each tuple, `Option` or list a part's type is written in: the \
         nesting of the type as written",
    ),
    (
        "luminus_cli/src/parallel.rs serve",
        "no nesting: a thread spawns the next thread of the queue, which serves on a stack \
         of its own, and no more threads are started than the machine runs",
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
        "luminus_kernel/src/rules/count.rs judge",
        "one level: a field defaulted is judged as one binder defaulted",
    ),
    (
        "luminus_rules/src/listing.rs holds",
        "one level for each digit and each level of a tree of the keys a listing's type \
         carries, a binary counter: twice the logarithm of the number of its keys, read \
         when the language is compiled",
    ),
    (
        "luminus_structures/src/persistent.rs inserted",
        "one level for each five bits of a hash of 64, and one split at each",
    ),
    (
        "luminus_structures/src/persistent_maps.rs insert_at",
        "one level for each five bits of a hash of 64, and one split at each",
    ),
    (
        "luminus_structures/src/shareable/kept.rs built",
        "one level for each five bits of a hash of 64, and one past them",
    ),
    (
        "luminus_structures/src/shareable/trie.rs inserted",
        "one level for each five bits of a hash of 64, and one past them",
    ),
    (
        "luminus_structures/src/shareable/kept.rs removed",
        "one level for each five bits of a hash of 64, and one past them",
    ),
    (
        "luminus_structures/src/persistent_maps.rs replace_in_list",
        "one level for each key of the map whose 64 bits of hash are equal to another's",
    ),
    (
        "luminus_structures/src/order.rs merge",
        "one level for each level of a treap: its height, O(log n) expected, as its priorities are hashes of its labels",
    ),
    (
        "luminus_structures/src/order.rs split",
        "one level for each level of a treap: its height, O(log n) expected, as its priorities are hashes of its labels",
    ),
    (
        "luminus_structures/src/order.rs split_first",
        "one level for each level of a treap: its height, O(log n) expected, as its priorities are hashes of its labels",
    ),
    (
        "luminus_structures/src/sets.rs union",
        "one level for each level of the two treaps: their height, O(log n) expected, as \
         their priorities are hashes of their items",
    ),
    (
        "luminus_structures/src/sets.rs split",
        "one level for each level of a treap: its height, O(log n) expected, as its \
         priorities are hashes of its items",
    ),
    (
        "luminus_rule/src/call.rs names_self",
        "one level for each group of tokens nested in the function, as written",
    ),
    (
        "luminus_rule/src/awaits.rs tokens_await",
        "one level for each group of tokens nested in the function, as written",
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
    // A feature of the elaborator fills its own node's hole only at the end
    // of its form, and a hole of its own action's: every other hole is a
    // part, which its own form fills (`features.md`, R2).
    (
        "decide(",
        "luminus_elaboration/src/features/",
        &[
            (
                "luminus_elaboration/src/features/mod.rs free written",
                "the end of every form, which fills the node's own hole",
            ),
            (
                "luminus_elaboration/src/features/functions.rs free find_kind",
                "the kind of a function type, which its own action alone decides",
            ),
            (
                "luminus_elaboration/src/features/proofs/decided.rs free searched",
                "the search of `luminus_decide`, which decides no hole",
            ),
        ],
    ),
    // A step of a rule that compares reads the bottom of a spine through
    // the one walk (`luminus_kernel`, `spine.rs`): a step that walked its
    // own saw a call under a `match` as none (units 30 and 43). A walk
    // steps down a spine by `= of` or `].of`, and each other one here asks
    // another question of the nodes, or names no spine.
    (
        "= of;",
        "luminus_",
        &[
            (
                "luminus_kernel/src/rules/spine.rs method spine",
                "the one walk of a spine for the steps of a rule that compares",
            ),
            (
                "luminus_kernel/src/rules/termination.rs method made_of",
                "the variable a piece is made of, the head of its spine",
            ),
            (
                "luminus_kernel/src/rules/copies.rs method waits_on_constant",
                "whether the head of a value a copy computes is a constant",
            ),
            (
                "luminus_kernel/src/rules/computation.rs method head_call",
                "the first call on the way whose head has a rule of computation",
            ),
            (
                "luminus_kernel/src/rules/reading.rs method stated_law",
                "a binding of a fraction type, no spine",
            ),
            (
                "luminus_kernel/src/rules/reading.rs method stated_fraction_function",
                "a binding of a fraction type, no spine",
            ),
            (
                "luminus_kernel/src/rules/memory/cells.rs method frame_of_record",
                "a binding of a record type, no spine",
            ),
        ],
    ),
    (
        "= of,",
        "luminus_",
        &[
            (
                "luminus_kernel/src/rules/action.rs method field_held_ghost",
                "whether a field on the way is held ghost, at each node",
            ),
            (
                "luminus_kernel/src/rules/constant.rs method fields_of_address",
                "whether every elimination on the way is the address of a field",
            ),
            (
                "luminus_kernel/src/rules/constant.rs method lowest_branch",
                "the subject of the lowest `match` on the way, for what stops a constant",
            ),
            (
                "luminus_kernel/src/rules/convert.rs method is_call",
                "whether the head is a call, for which side opens first",
            ),
            (
                "luminus_elaborator/src/unify.rs free spine",
                "the runs of arguments an unknown is applied to, for its solution",
            ),
        ],
    ),
    (
        "].of;",
        "luminus_",
        &[(
            "luminus_kernel/src/rules/convert.rs method type_of_waiting",
            "the type each node of a waiting value is taken at",
        )],
    ),
    // The type a `match` or a statement that takes a value apart takes
    // what it waits on at is `Check::matched_type`, which reads an array
    // as the list of its cells: each other place asks the type of a
    // value that waits for another question, said beside it.
    (
        "type_of_waiting(",
        "luminus_kernel/",
        &[
            (
                "luminus_kernel/src/rules/convert.rs the module",
                "its definition",
            ),
            (
                "luminus_kernel/src/rules/convert.rs method matched_type",
                "the one answer: the type a match takes what it waits on at",
            ),
            (
                "luminus_kernel/src/rules/convert.rs method record_of",
                "the record a projection reads its field through",
            ),
            (
                "luminus_kernel/src/rules/convert.rs method unless_one_value",
                "whether the type of a value that waits has one value",
            ),
            (
                "luminus_kernel/src/rules/convert.rs method held_of_number_system",
                "whether a held call is of a number system's type, which no comparison opens",
            ),
            (
                "luminus_kernel/src/rules/class.rs method selected_class",
                "the sort of a type that waits",
            ),
            (
                "luminus_kernel/src/rules/judgment.rs method waiting",
                "the sort of a type that waits",
            ),
            (
                "luminus_kernel/src/rules/copies.rs method copy_call",
                "the type of a callee, for the telescope of its call",
            ),
            (
                "luminus_kernel/src/rules/count.rs method in_hand_value",
                "the type of what a projection reads a field of",
            ),
            (
                "luminus_kernel/src/rules/memory.rs method outer_result",
                "the type of a record whose field an address names",
            ),
            (
                "luminus_kernel/src/writer/applied.rs method type_of_value",
                "the type of a value a proposer applies or fits to a binder",
            ),
        ],
    ),
    (
        "type_of_waiting(",
        "luminus_elaborator/",
        &[
            (
                "luminus_elaborator/src/contents.rs free filled_cells",
                "the array type of cells in hand, which `held` is at",
            ),
            (
                "luminus_elaborator/src/contents.rs free length_step",
                "the array type of a list whose length is read",
            ),
            (
                "luminus_elaborator/src/equality.rs free field_node",
                "the record type a projection reads",
            ),
            (
                "luminus_elaborator/src/equality.rs free of_atoms",
                "the type of an atom of the closure",
            ),
            (
                "luminus_elaborator/src/tokens/frozen.rs free thawed",
                "the type of a fact found",
            ),
            (
                "luminus_elaborator/src/tokens/request.rs free read",
                "the type of a function called",
            ),
            (
                "luminus_elaborator/src/unify.rs free token",
                "the type of a token found",
            ),
            (
                "luminus_elaborator/src/valid.rs free numbered_integer",
                "the type of the numbers bytes are read from",
            ),
            (
                "luminus_elaborator/src/views.rs free range_of",
                "the type a view reads a value of",
            ),
        ],
    ),
    // A decider reads the hypotheses of its goal, never those of the
    // scope where the walk stands: what a part, a binder opened or a
    // branch of cases holds is in the goal alone.
    (
        "hypotheses_in_scope(",
        "luminus_elaborator/",
        &[
            (
                "luminus_elaborator/src/unify.rs the module",
                "its definition",
            ),
            (
                "luminus_elaborator/src/deciders.rs method scope",
                "the one answer: the hypotheses of a goal asked where its hole stands",
            ),
        ],
    ),
    // The head of a goal is read by one reader, `Check::goal_head`: a
    // step of a value that waits is taken here only by a reader of another
    // question.
    (
        ".unfold(",
        "luminus_elaborator/",
        &[
            (
                "luminus_elaborator/src/equality.rs free computed",
                "a value computed a call at a time, to the last call it is stuck at: no goal",
            ),
            (
                "luminus_elaborator/src/operators.rs free field_member",
                "the value of an instance opened to its record: no goal",
            ),
            (
                "luminus_elaborator/src/operators.rs free head_member",
                "the member a value calls: no goal",
            ),
        ],
    ),
    (
        ".opened_value(",
        "luminus_kernel/src/rules/",
        &[
            (
                "luminus_kernel/src/rules/shape.rs method goal_head",
                "the one reader of a goal's head",
            ),
            (
                "luminus_kernel/src/rules/convert.rs method compare_waiting",
                "a side of a comparison opened: conversion's own step",
            ),
            (
                "luminus_kernel/src/rules/convert.rs method opened_side",
                "a side of a comparison opened: conversion's own step",
            ),
            (
                "luminus_kernel/src/rules/computation.rs method match_node",
                "a value matched against the left side of a rule of computation",
            ),
            (
                "luminus_kernel/src/rules/equation.rs method number_side",
                "a side of an equation read as a number",
            ),
            (
                "luminus_kernel/src/rules/reading.rs method fraction_order",
                "an operand of an order of a fraction type read as a number",
            ),
            (
                "luminus_kernel/src/rules/reading.rs method fraction_variables",
                "a value read as a variable of a fraction type",
            ),
            (
                "luminus_kernel/src/rules/reading.rs method read_number_once",
                "a value read as a number",
            ),
        ],
    ),
    // What the walk of a judgment asks of the facts, a part or a premise
    // of an instance, is asked by the walk and answered by one reader of
    // a list of fact types, the first that answers (`Check::first_answering`); the elaborator's
    // facts are the scope's, and a premise is a part of the goal.
    (
        "FactAsked::",
        "luminus_kernel/",
        &[
            (
                "luminus_kernel/src/rules/judgment.rs method first_answering",
                "the one reader of facts, of whoever holds them as types: the first that answers",
            ),
            (
                "luminus_kernel/src/rules/judgment.rs method leaf",
                "the walk asks a part",
            ),
            (
                "luminus_kernel/src/rules/judgment.rs method declared",
                "the walk asks a premise of an instance",
            ),
        ],
    ),
    (
        "FactAsked::",
        "luminus_elaborator/",
        &[(
            "luminus_elaborator/src/judgment.rs free judged",
            "the elaborator's facts: those of the scope at a part, a premise a part of the goal (`Goal::named_part`)",
        )],
    ),
    // A member is paired with its block where a mention is resolved, or
    // where a declaration of the block names it: no caller holds a member
    // beside the block of another.
    (
        "Global {",
        "luminus_kernel/",
        &[
            (
                "luminus_kernel/src/rules/evaluate.rs method resolve_in",
                "the member a target of a block names",
            ),
            (
                "luminus_kernel/src/rules/numbers.rs method companion",
                "the member a known name names in its own block",
            ),
            (
                "luminus_kernel/src/rules/evaluate.rs method constructor_globals",
                "the constructors a former's declaration names",
            ),
            (
                "luminus_kernel/src/rules/evaluate.rs method former_of",
                "the former a constructor's declaration names",
            ),
            (
                "luminus_kernel/src/rules/value.rs method constructor_mentions",
                "the constructors a former's declaration names, at its reading",
            ),
            (
                "luminus_kernel/src/rules/value.rs method constructor_mention",
                "the constructor a former's declaration names, at its reading",
            ),
            (
                "luminus_kernel/src/rules/value.rs method former_mention",
                "the former a constructor's declaration names, at its reading",
            ),
            (
                "luminus_kernel/src/rules/evaluate.rs the module",
                "the result type of a function, no member paired",
            ),
            (
                "luminus_kernel/src/rules/value.rs the module",
                "the type itself and the result type of a function",
            ),
        ],
    ),
    (
        ".roles.get(",
        "luminus_names/",
        &[(
            "luminus_names/src/lib.rs method role_looked_up",
            "the one lookup of a role: the file's own, then the module of roles the run's table names",
        )],
    ),
    (
        "Declaration::Constructor",
        "luminus_kernel/",
        &[
            (
                "luminus_kernel/src/rules/evaluate.rs method taken",
                "the one answer: which constructor a value a match, a statement or a reader of one takes apart is of",
            ),
            (
                "luminus_kernel/src/rules/evaluate.rs method constructor_of",
                "the one answer: whether a value is written with a constructor, for a cast and a row of Equal",
            ),
            (
                "luminus_kernel/src/rules/evaluate.rs method former_of",
                "the one answer: the former of a constructor, a member of its block",
            ),
            (
                "luminus_kernel/src/rules/unify.rs method unify_step",
                "injectivity and conflict: the former of two constructors, whose parameters the equations skip",
            ),
            (
                "luminus_kernel/src/rules/arithmetic.rs method integer_constructor",
                "a value of the Integer the rules know, by its former",
            ),
            (
                "luminus_kernel/src/rules/numbers.rs method natural_constructor",
                "a value of the Natural the rules know, by its former",
            ),
            (
                "luminus_kernel/src/rules/value.rs method former_mention",
                "the former of a constructor as a mention, read where the constructor is",
            ),
            (
                "luminus_kernel/src/rules/numbers.rs method numeric",
                "the Sign and the Width of a fixed type, by the number of their constructors",
            ),
            (
                "luminus_kernel/src/rules/typing.rs method builds_a_value",
                "what a name before a dot builds: a declaration, not a value",
            ),
            (
                "luminus_kernel/src/rules/constant.rs method stuck_in_checker",
                "a normal form is a value form: a constructor at its head",
            ),
            (
                "luminus_kernel/src/oracle/admit.rs method declare_typed",
                "the declaration of a constructor of the block in work",
            ),
            (
                "luminus_kernel/src/rules/level.rs free places",
                "the site walk: a constructor's type stands where its former's fields do",
            ),
            (
                "luminus_kernel/src/rules/mentions.rs method mentions",
                "what a member mentions, through its declaration",
            ),
            (
                "luminus_kernel/src/rules/positive.rs method occurs",
                "positivity reads the constructors of a former",
            ),
            (
                "luminus_kernel/src/rules/holds.rs method fields_never_called",
                "a field of a record read as its constructor declares it, not as a value",
            ),
        ],
    ),
    (
        ".plain",
        "luminus_kernel/",
        &[
            (
                "luminus_kernel/src/rules/value.rs method neutral",
                "where the bit is made",
            ),
            (
                "luminus_kernel/src/rules/value.rs method piece_of",
                "the one answer: a projection or an application of a variable",
            ),
            (
                "luminus_kernel/src/rules/convert.rs method single",
                "a call or a field of a proof is a proof",
            ),
            (
                "luminus_kernel/src/rules/proposition.rs method match_step",
                "a neutral that holds no match has no match to take by its indices",
            ),
            (
                "luminus_kernel/src/writer/rule_stands.rs method pattern_at",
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
        "Expression::Marked",
        "luminus_elaborator/",
        &[
            (
                "luminus_elaborator/src/marks.rs free marking",
                "the one reader of what the prefixes at the head of a node say",
            ),
            (
                "luminus_elaborator/src/signatures.rs free argument_holes",
                "a walk of the syntax that looks through every prefix and reads none",
            ),
            (
                "luminus_elaborator/src/blocks.rs free walk_with",
                "the walk of what a statement mentions, which reads no mark",
            ),
        ],
    ),
    // A part is not `Send` and a closure a rule calls is, so a part walked
    // before the rule entered its position cannot be moved in
    // (`luminus_kernel`, `typed.rs`). Beside a part walked apart, whose
    // events stand where it is taken, these are the doors a part made
    // earlier passes through, each still taken where it was made.
    (
        ".kept()",
        "luminus_elaborator/",
        &[
            (
                "luminus_elaborator/src/rows.rs method branch",
                "the scrutinee the default branch is given back, for the rows there",
            ),
            (
                "luminus_elaborator/src/casts.rs free cast_where_equal",
                "the value a cast stands where it does: a cast compiles to its value",
            ),
            (
                "luminus_elaborator/src/arrays.rs free cells_where_array",
                "the list a `Sized` sees as an array, which stands where the `Sized` does",
            ),
            (
                "luminus_elaborator/src/arrays.rs free contents_of",
                "the list `contents` is applied to, which stands as its argument where the call does",
            ),
            (
                "luminus_elaborator/src/some.rs free formed",
                "the former of a some-type, applied by its last field where nothing is counted",
            ),
        ],
    ),
    (
        ".in_front(",
        "luminus_elaborator/",
        &[
            (
                "luminus_elaborator/src/expression.rs free refined_path",
                "a record on the path a `match` reads, opened in front so that the path is \
                 refined as it stands",
            ),
            (
                "luminus_elaborator/src/front.rs free opened",
                "a call bound in front and opened, the tokens it gives back into scope: a read, \
                 and a move of the search for tokens",
            ),
            (
                "luminus_elaborator/src/tokens/moves.rs free moved",
                "a move of the search, a statement in front walked where the statement in work \
                 began",
            ),
            (
                "luminus_elaborator/src/pieces.rs free cut",
                "the cut of an access, a move of the search written in front as any move is",
            ),
            (
                "luminus_elaborator/src/pieces.rs free mend",
                "the mend of an access, a move of the search written in front as any move is",
            ),
            (
                "luminus_elaborator/src/tokens/address.rs free cast_in_front",
                "a token or a fact cast to the arguments a request fixes, a statement in front \
                 that uses the token as a move does",
            ),
            (
                "luminus_elaborator/src/front.rs free taken_apart",
                "the equation a read gives, taken apart in front so that the value read is the \
                 content",
            ),
            (
                "luminus_elaborator/src/front.rs free bind",
                "a part walked for the statement in work, bound in front of it from where it began",
            ),
            (
                "luminus_elaborator/src/front.rs free reserved",
                "a statement reserved for a part whose walk waits, which hands in the unknown that stands for the part",
            ),
            (
                "luminus_elaborator/src/loops.rs free join_point",
                "a loop's join point, which hands in no part",
            ),
            (
                "luminus_elaborator/src/rows.rs method sides_with_exits",
                "the label the sides of a binding with else call, whose entry is walked inside, which hands in no part",
            ),
            (
                "luminus_elaborator/src/rows.rs method join_row",
                "the join point of a body several leaves take, which hands in no part",
            ),
            (
                "luminus_elaborator/src/loops.rs free opened",
                "the statement that opens a part's tuple, which hands in no part",
            ),
            (
                "luminus_elaborator/src/loops.rs free local_recursion",
                "a function's join point, which hands in no part",
            ),
            (
                "luminus_elaborator/src/loops.rs free label",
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
        "luminus_kernel/",
        &[
            (
                "luminus_kernel/src/rules/constant.rs method is_constant",
                "the one answer",
            ),
            (
                "luminus_kernel/src/rules/count.rs method bound_constant",
                "the maker: a binder the checker computes",
            ),
            (
                "luminus_kernel/src/rules/action.rs method variable_known",
                "how a variable is held, for the verdict of a call through it",
            ),
            (
                "luminus_kernel/src/rules/class.rs method held_local",
                "the class a local is held at",
            ),
            (
                "luminus_kernel/src/rules/replay.rs free closed_by_origin",
                "closed by the origin alone; a field and a name are followed by their events (`closed.rs`)",
            ),
            (
                "luminus_kernel/src/rules/replay.rs method replay",
                "a mention of a key is made again, and counts no use",
            ),
            (
                "luminus_kernel/src/rules/replay/closed.rs method bound",
                "a constant is judged once, where its value is computed",
            ),
            (
                "luminus_kernel/src/rules/replay/compiled.rs method bound",
                "a key has no cell in the frame, so no layout is asked of it",
            ),
        ],
    ),
    // A part meets the type expected of it in one place, which takes up
    // what the meeting woke before the part is read (`expression.rs`,
    // `checked`): a part left woken and not taken up is read open by the
    // next rule, as a `match` read a literal of its scrutinee.
    (
        ".checked(",
        "luminus_elaborator/",
        &[
            (
                "luminus_elaborator/src/expression.rs free met",
                "the one meeting, under `checked`, which takes up what it woke",
            ),
            (
                "luminus_elaborator/src/arrays.rs free cells_where_array",
                "a step of the meeting: a list of cells seen as the array expected",
            ),
            (
                "luminus_elaborator/src/casts.rs free family_of",
                "a step of the meeting: the family of a cast, written at the type it states",
            ),
        ],
    ),
    (
        ".resume(",
        "luminus_elaborator/",
        &[(
            "luminus_elaborator/src/walk.rs free take_up",
            "a step kept with the place it stood in, taken up there",
        )],
    ),
    // A statement is written in one place, its terms taken where its
    // sequence says it stands (`Check::statement_part`).
    (
        ".statements.push(",
        "luminus_kernel/src/rules/",
        &[(
            "luminus_kernel/src/rules/typing.rs method push_written",
            "the one writer of a statement of a sequence a rule writes",
        )],
    ),
    // A type found is compared with a type expected by `Check::checked`,
    // which waits where the run can wait. The elaborator compares by
    // hand only where it builds the waiting itself, or tries a fit it
    // gives up.
    (
        ".fits(",
        "luminus_elaborator/",
        &[
            (
                "luminus_elaborator/src/unify.rs free fits_or_waits",
                "a comparison that waits: the one place it is kept",
            ),
            (
                "luminus_elaborator/src/unify.rs free compare",
                "a comparison that waited, asked again",
            ),
            (
                "luminus_elaborator/src/unify.rs free comparison_stuck",
                "a comparison that met an unknown, asked again once an inversion solved it",
            ),
            (
                "luminus_elaborator/src/expression.rs free unapplied",
                "a fit tried and given up: whether a name stands for the function expected",
            ),
            (
                "luminus_elaborator/src/judgment.rs free instance",
                "a fit tried and given up: whether a fact of function type holds at a part, \
                 its binders the unknowns the fit solves",
            ),
            (
                "luminus_elaborator/src/measure.rs free fitted",
                "the fuel's type solved to the type of what the entry passes: three \
                 unknowns the fit solves, some through the unknowns quote made of them",
            ),
            (
                "luminus_elaborator/src/unify.rs free token",
                "the fit of the token found for a request that waited, which solves its open \
                 arguments before the token stands for it",
            ),
            (
                "luminus_elaborator/src/tokens/facts.rs free fact",
                "the fit of the fact found for a `_` no call gives last, which solves its open \
                 arguments before the fact stands for it",
            ),
            (
                "luminus_elaborator/src/unify.rs free answer_all",
                "a fit tried and given up: whether a hypothesis answers a proposition whose \
                 type holds an unknown, the next tried where a later one is left with none",
            ),
            (
                "luminus_elaborator/src/operators.rs free from_table",
                "a fit tried and given up: whether a premise asks the goal of an instance \
                 above it on the chain of the table",
            ),
            (
                "luminus_elaborator/src/judgment.rs free bound_at",
                "a fit tried and given up: whether a fact of function type bounds the depth \
                 of a part, its binders the unknowns the fit solves",
            ),
        ],
    ),
    (".has_type(", "luminus_elaborator/", &[]),
    (".convert_fit(", "luminus_elaborator/", &[]),
    // Which parts the kernel only checks is `Check::inferable`.
    (
        "Form::Function",
        "luminus_elaborator/",
        &[
            (
                "luminus_elaborator/src/printer.rs free binders_of",
                "the printer writes each form as text and decides nothing of it",
            ),
            (
                "luminus_elaborator/src/printer.rs method fields",
                "the printer writes each form as text and decides nothing of it",
            ),
            (
                "luminus_elaborator/src/printer.rs method fields_of_former",
                "the printer writes each form as text and decides nothing of it",
            ),
            (
                "luminus_elaborator/src/printer.rs method term",
                "the printer writes each form as text and decides nothing of it",
            ),
        ],
    ),
    (
        "Form::Tuple",
        "luminus_elaborator/",
        &[
            (
                "luminus_elaborator/src/printer.rs method fields_of_type",
                "the printer writes each form as text and decides nothing of it",
            ),
            (
                "luminus_elaborator/src/printer.rs method term",
                "the printer writes each form as text and decides nothing of it",
            ),
        ],
    ),
    // That two values differ whatever is solved later is said in one
    // place, from what the reading that found it read: stuck where it
    // met an unknown not solved yet (`convert.rs`, `No`).
    (
        "No { made",
        "luminus_kernel/",
        &[(
            "luminus_kernel/src/rules/convert.rs method different_after",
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
        "luminus_elaborator/",
        &[
            (
                "luminus_elaborator/src/deciders.rs the module",
                "the two declared",
            ),
            (
                "luminus_elaborator/src/decided.rs free from_given",
                "the closure of decided equality asks the arithmetic with its hypotheses \
                 given, and reads no scope",
            ),
            (
                "luminus_elaborator/src/casts.rs free decided_equation",
                "the proof of a pair of a cast, where the walk stands",
            ),
            (
                "luminus_elaborator/src/tokens/request.rs free prove",
                "what the search for tokens asks where it stands",
            ),
            (
                "luminus_elaborator/src/measure.rs free below",
                "the measure going down at a call, where the call stands",
            ),
            (
                "luminus_elaborator/src/measure.rs free step_at",
                "what the measure does at a call, where the call stands",
            ),
            (
                "luminus_elaborator/src/measure.rs free nested_fuel",
                "that the measure of an order is objective",
            ),
            (
                "luminus_elaborator/src/rows.rs free respected",
                "the proof a match on a class of a quotient owes",
            ),
        ],
    ),
    // The budgets of a search are one for the question in work, made by
    // the driver where it asks the outermost goal (`deciders.rs`, `run`)
    // and spent through the goal (`budget`): three readers each answered
    // otherwise where none was made (unit 64).
    (
        ".searching",
        "luminus_elaborator/",
        &[
            (
                "luminus_elaborator/src/deciders.rs free searching",
                "the one maker of the budget of the question in work",
            ),
            (
                "luminus_elaborator/src/scoped.rs the module",
                "the slot of the budget, which `during` alone sets",
            ),
            (
                "luminus_elaborator/src/scoped.rs method searching",
                "the budget read",
            ),
            (
                "luminus_elaborator/src/scoped.rs method searching_mut",
                "the budget spent, through `budget`",
            ),
            (
                "luminus_elaborator/src/deciders.rs free budget",
                "the budget, through the goal asked",
            ),
            (
                "luminus_elaborator/src/deciders.rs free hole_quietly",
                "refuses where a question is in work",
            ),
            (
                "luminus_elaborator/src/deciders.rs free quietly",
                "refuses where a question is in work and no hypotheses are given",
            ),
        ],
    ),
    // An attempt is a closure (`elaboration.rs`, `attempt`): given up, only
    // what is `Leaves` leaves it, so no value it made is read after (unit
    // 28: three deciders answered a failure that held such values). A
    // raw attempt is held open only where a closure cannot hold it.
    (
        "begin_attempt(",
        "luminus_elaborator/",
        &[
            (
                "luminus_elaborator/src/elaboration.rs free attempt",
                "the one attempt, a closure",
            ),
            (
                "luminus_elaborator/src/elaboration.rs method attempt",
                "the kernel's trials of conversion, which keep or give up what they read",
            ),
            (
                "luminus_elaborator/src/unify.rs free answer_all",
                "a stack of choices, each an attempt open across the loop that takes the next; \
                 what leaves one given up is the loop's place in it",
            ),
        ],
    ),
    // A decider reads the hypotheses of its goal through the goal
    // (`Goal::facts_of_head`, `function_facts`, `hypotheses`), which reads
    // what a branch or a part holds before the scope: the lookups of the
    // scope take an `Own`, and only these make one (units 18, 20, 32 met
    // a decider that read the walk's scope; `judgment::depth_bounds`
    // did until unit 62).
    (
        "in_own_scope(",
        "luminus_elaborator/",
        &[
            (
                "luminus_elaborator/src/deciders.rs free contradicted",
                "a hole only a contradiction decides, asked where it was made",
            ),
            (
                "luminus_elaborator/src/deciders.rs free hole_quietly",
                "a goal asked quietly, outside every decider (it refuses inside one)",
            ),
            (
                "luminus_elaborator/src/deciders.rs free quietly",
                "the same",
            ),
            (
                "luminus_elaborator/src/unify.rs free answer_all",
                "the stage that answers the propositions with unknowns together",
            ),
            (
                "luminus_elaborator/src/unify.rs free default",
                "the stage of a default, which reads the binder where it was made",
            ),
            (
                "luminus_elaborator/src/unify.rs free from_table",
                "the stage of the table of instances",
            ),
            (
                "luminus_elaborator/src/unify.rs free propositions_with_unknowns",
                "the same stage, choosing which propositions it answers",
            ),
            (
                "luminus_elaborator/src/unify.rs free staged",
                "the stages of the driver: a hypothesis and the deciders",
            ),
            (
                "luminus_elaborator/src/unify.rs free token",
                "the stage of the search for a token",
            ),
        ],
    ),
    // What may leave an attempt given up is said in one list, each type
    // one that holds no value of the region.
    (
        "Leaves for ",
        "luminus_elaborator/",
        &[(
            "luminus_elaborator/src/elaboration.rs the module",
            "the one list of what leaves an attempt given up",
        )],
    ),
    // The stages that fill what a statement left open are run by one
    // driver (`unify.rs`, `stages`): the table of instances, a
    // hypothesis and the deciders each take a `ByStages`, which only it
    // makes. Each place that ran its own chain asked them in its own
    // order (units 25 and 25b).
    (
        "ByStages(())",
        "luminus_elaborator/",
        &[
            (
                "luminus_elaborator/src/unify.rs free staged",
                "the one maker: a stage asked by the driver of stages",
            ),
            (
                "luminus_elaborator/src/unify.rs the module",
                "the type declared",
            ),
        ],
    ), // A decided term is read in the block it is written into: the rules
    // and the instances its reading reads are those the block states. So
    // a node is built by the rule that read it, by the writer of a hole
    // the elaborator read in the block in work, and by quote, which reads
    // it again where it writes it (`decided_reads`). One that copied it
    // into another block read nothing there (unit 62).
    (
        "builder.decided(",
        "luminus_",
        &[
            (
                "luminus_kernel/src/rules/decided.rs method decided",
                "the rule, which read it",
            ),
            (
                "luminus_kernel/src/writer/writes.rs method closed_decided",
                "the hole the elaborator read in the block in work",
            ),
            (
                "luminus_kernel/src/writer/quote.rs method of_neutral",
                "a decided value written back, read again by `decided_reads`",
            ),
            (
                "luminus_terms/src/growing.rs method level",
                "a decided term of the store that grows written again into the block it was \
                 written for, whose rules and instances its reading read",
            ),
        ],
    ),
];

/// The integer constants of the sources, by file, each group with
/// whether it bounds a check: what it refuses at, or why no answer
/// depends on it.
const CONSTANTS: &[(&str, &[&str], &str)] = &[
    (
        "luminus_cache/src/lib.rs",
        &["HASH"],
        "the bytes of a BLAKE3 hash, kept after a value to tell damage apart: no bound",
    ),
    (
        "luminus_terms/src/growing.rs",
        &["HEAD"],
        "the words of a node before its parts, a place in a layout: it bounds nothing",
    ),
    (
        "luminus_structures/src/numbering.rs",
        &["NUMBERS"],
        "how many values a store numbers where the tests run, a bound past which it \
         panics, so that a number and the tag of a cell fit a word of 32 bits",
    ),
    (
        "luminus_checker/src/declared.rs",
        &["NAMED"],
        "the level of a variable no context holds, which an equation of a result type \
         is read at: no bound",
    ),
    (
        "luminus_elaboration/src/measure.rs",
        &["STEPS"],
        "a bound: the steps of one run of the elaborator's core in the measure, past \
         which the run is said bounded and answers nothing",
    ),
    (
        "luminus_rules/src/datum.rs",
        &["BITS"],
        "the width in bits of a part of a datum, as its type gives it, which the parts of a \
         datum pack into one word by: no bound",
    ),
    (
        "luminus_rules/src/listing.rs",
        &["PRECISION"],
        "the precision of a pattern, which orders the rules of a question: no bound",
    ),
    (
        "luminus_structures/src/order.rs",
        &["LOWEST", "HIGHEST"],
        "the range of the tags of an order list: it holds about four billion elements, \
         and past them it stops the run, as a stack too deep does",
    ),
    (
        "luminus_structures/src/shareable.rs",
        &["BLOCK"],
        "how many values a block of an arena holds: where a new block starts, not what \
         the arena holds",
    ),
    (
        "luminus_structures/src/shareable/trie.rs",
        &["BITS"],
        "the bits of a hash read at each level of a trie: its shape, not what it holds",
    ),
    (
        "luminus_structures/src/persistent_maps.rs",
        &["BITS"],
        "the bits of a hash read at each level of a trie: its shape, not what it holds",
    ),
    (
        "luminus_elaborator/src/extension.rs",
        &["WRITERS"],
        "how many extensions may write one form of the source: one more refuses the build",
    ),
    (
        "luminus_names/src/roles.rs",
        &["COUNT"],
        "how many roles there are: the size of a table by role",
    ),
    (
        "luminus_syntax/src/tree.rs",
        &["COUNT"],
        "how many kinds of a node there are: the size of a table by kind",
    ),
    (
        "luminus_kernel/src/rules/extension.rs",
        &["LISTENERS"],
        "how many analyses may listen to one moment of a call: one more refuses the build",
    ),
    (
        "luminus_kernel/src/rules/told.rs",
        &["COUNT"],
        "how many moments of a call there are: the size of a table by moment",
    ),
    (
        "luminus_kernel/src/rules/convert.rs",
        &["COUNT"],
        "how many heads a comparison tells apart there are: the size of a table by pair",
    ),
    (
        "luminus_kernel/src/rules/value.rs",
        &["COUNT"],
        "how many shapes of a value, and how many eliminations, there are: the \
         size of a table by each",
    ),
    (
        "luminus_terms/src/form.rs",
        &["COUNT"],
        "how many kinds of a known name there are: the size of a table by kind",
    ),
    (
        "luminus_terms/src/store.rs",
        &["COUNT"],
        "how many tags there are: the size of a table by tag",
    ),
    (
        "luminus_cli/src/command.rs",
        &["PASSED", "FAILED", "WRONG_USE"],
        "the exit statuses of the program",
    ),
    (
        "luminus_elaborator/src/call.rs",
        &["SCANNED"],
        "tuning: how many binders a name is looked for among before a map is made; \
         either way finds the same binder",
    ),
    (
        "luminus_elaborator/src/context.rs",
        &["KIND", "KINDS"],
        "a mark: the kind of a frame, and how many kinds there are",
    ),
    (
        "luminus_kernel/src/rules/memory/layout.rs",
        &["WORD"],
        "the bytes of a word of the target, which an address and a code address are \
         (language/compilation.md, Layout)",
    ),
    (
        "luminus_kernel/src/rules/numbers.rs",
        &["NEGATIVE"],
        "a mark: the constructor of the Integer below zero, which known.rs checks",
    ),
    (
        "luminus_kernel/src/rules/reads.rs",
        &["WHOLE"],
        "a mark: a variable read whole, not a field of it",
    ),
    (
        "luminus_kernel/src/rules/evaluate.rs",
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
        &["RED_ZONE", "LARGEST", "KEPT", "SPINS"],
        "tuning: what a stack keeps free, the size a stack grows to, the largest kept for \
         the next walk, and how long a side spins before it parks; the bound is \
         Limits::stack, the bytes all stacks sum to",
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
        "luminus_syntax/src/parser.rs",
        &["PRODUCT", "SUM", "COMPARISON", "NONE"],
        "the levels of the operators, and a mark of no node",
    ),
    (
        "luminus_terms/src/store.rs",
        &["BIND", "OPEN", "TAKE", "JOIN", "WAITS"],
        "the kinds of a statement, and the kind that waits in the word of a binding",
    ),
    (
        "luminus_terms/src/store.rs",
        &["ORDERED", "UNBOUNDED", "LABEL"],
        "how a join point ends, in its fourth word",
    ),
    (
        "luminus_terms/src/store.rs",
        &["BINDER"],
        "the layout: the words of a binder of a function, a function type or a tuple type",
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
        "luminus_checker/src/reading.rs",
        &[
            "TRUNCATED",
            "HALF",
            "QUOTIENT",
            "REMAINDER",
            "EXACT_QUOTIENT",
            "CASES",
        ],
        "the tags of the calls a reading of a decided hole reads as unknowns, which key \
         them: no bound",
    ),
    (
        "luminus_kernel/src/rules/reading.rs",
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
        "luminus_elaboration/src/features/proofs/closure.rs",
        &["MERGES"],
        "a bound: the merges the closure of one goal makes; past it the goal is refused as \
         stopped",
    ),
    (
        "luminus_elaboration/src/features/proofs/decided.rs",
        &["OPERATIONS"],
        "a bound: the operations on the words of its numbers the search of one goal makes, \
         today's default; past it the goal is refused as stopped",
    ),
    (
        "luminus_terms/src/form.rs",
        &["ABSOLUTE"],
        "a mark: a start of the sites that is absolute, not relative",
    ),
    (
        "luminus_elaborator/src/measure.rs",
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
    (
        "luminus_checker/src/features/properties/mod.rs",
        &["NOT_COUNTED"],
        "a mark: the answer of a part that is a `match` met again in its own branches, above \
         every answer a property writes",
    ),
    (
        "luminus_checker/src/layout.rs",
        &["WORD"],
        "no bound: the bytes of an address and of code on the target, a row of the \
         backend's table (`language/memory.md`, Layout)",
    ),
    (
        "luminus_checker/src/table.rs",
        &["STEPS"],
        "a bound: the steps the relaxation of the ranks of the block's levels takes; past it \
         the block is refused",
    ),
    (
        "luminus_rules/src/runs/region.rs",
        &["FIRST_CHUNK"],
        "the bytes of the first chunk of a run's region: where frozen items are placed, never \
         what they are",
    ),
    (
        "luminus_rules/src/runs/region.rs",
        &["HELD_BUCKETS"],
        "the buckets of the measure of what a part of a run held: what is counted, never what \
         a run gives",
    ),
    (
        "luminus_rules/src/runs/region.rs",
        &["ALIGNMENT"],
        "the alignment of a chunk of a run's region, the most an item frozen may want: where \
         items are placed, never what they are",
    ),
    (
        "luminus_rules/src/runs.rs",
        &["DEPTH"],
        "how many frames run nested in place on the native stack before a call waits for the \
         driver: where frames run, never what they give",
    ),
    (
        "luminus_rules/src/runs.rs",
        &["STATE_BYTES"],
        "the bytes a run's state may take: where it is kept, never what it is",
    ),
    (
        "luminus_rules/src/runs.rs",
        &["SPARE_STACKS"],
        "the frame stacks of runs that ended a thread keeps for the runs that begin: where \
         frames are kept, never what they hold",
    ),
    (
        "luminus_rules/src/driving.rs",
        &["FUEL"],
        "a bound: the fuel of the run of one rule, by default; past it the rule refuses",
    ),
    (
        "luminus_checker/src/waiting.rs",
        &["FUEL"],
        "a bound: the steps of evaluation the run of one of the checker's rules does; past it \
         the rule refuses",
    ),
    (
        "luminus_elaboration/src/features/roles.rs",
        &["WIDEST"],
        "no bound: the number of the constructor of `Width` of 64 bits, as `Width` declares them",
    ),
    (
        "luminus_elaboration/src/lib.rs",
        &["FUEL"],
        "the checker's bound, which the runs of the core's rules take",
    ),
    (
        "luminus_rules/src/driving.rs",
        &["TRIED"],
        "of the pauses taken up on a thread, the one in this many a test build takes up twice          more to compare: what is checked, never what a run gives",
    ),
    (
        "luminus_machine/src/checks.rs",
        &["ENTRIES_PER_STEP"],
        "the entries the checks of a test build read for each step, which sets when the \
         next check runs: what is checked, never what a run gives",
    ),
    (
        "luminus_elaboration/src/readable.rs",
        &["NODES", "SNIPPET"],
        "the nodes of a term and the characters of a node's text the trace writes, past which \
         it writes `…`: what a person reads, never what a run gives",
    ),
    (
        "luminus_machine/src/trace.rs",
        &["FLUSHED"],
        "the bytes of lines a traced run keeps before it appends them to the file: when the \
         trace is written, never what a run gives",
    ),
    (
        "luminus_machine/src/checks.rs",
        &["EQUATION_STEPS"],
        "the steps a test build gives the language's equation of a pair the store refused \
         at once, past which the check says nothing: what is checked, never what a run gives",
    ),
];

#[test]
fn every_recursion_passes_a_guard_or_is_listed() {
    let mut found = BTreeSet::new();
    for file in sources() {
        let text = std::fs::read_to_string(&file).expect("a source is read");
        let kernel = name_of(&file).starts_with("luminus_kernel/");
        for function in unguarded_cycles(&strip(&text), kernel) {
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

/// Each place where a pattern that decides a question is matched, by its
/// file and the innermost function around it, that is no place the
/// table lists. And each listed place where it is not. A pattern is
/// matched as a prefix, so `.searching` finds `.searching_mut(` too, but
/// one that ends in a number is no prefix of a longer number: `>> 3` is
/// no `>> 32`.
fn decided(pattern: &str, within: &str, places: &[(&str, &str)]) -> (Vec<String>, Vec<String>) {
    let mut found = BTreeSet::new();
    for file in sources() {
        let name = name_of(&file);
        if !name.starts_with(within) {
            continue;
        }
        let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
        let functions = functions(&text);
        let mut from = 0;
        while let Some(at) = text[from..].find(pattern) {
            let at = from + at;
            from = at + pattern.len();
            let goes_on = pattern
                .bytes()
                .next_back()
                .is_some_and(|byte| byte.is_ascii_digit())
                && text.as_bytes().get(from).is_some_and(u8::is_ascii_digit);
            if goes_on {
                continue;
            }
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

/// The elaborator writes no term but through a rule of the kernel, and
/// tells no rule a type that no rule answered: it names no builder of
/// terms, and no sort it makes up as the type of a part.
#[test]
fn the_elaborator_writes_through_the_rules_alone() {
    let mut found = Vec::new();
    for file in sources() {
        let name = name_of(&file);
        if !name.starts_with("luminus_elaborator/") {
            continue;
        }
        let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
        for named in ["TermBuilder", "Value::sort("] {
            if text.contains(named) {
                found.push(format!("{name} {named}"));
            }
        }
    }
    assert!(found.is_empty(), "the elaborator names: {found:?}");
}

/// The kernel's oracle and the rules every run runs name nothing of the
/// writer: what only a run that writes a block reaches is no code that
/// `Kernel::admit` can reach.
#[test]
fn the_oracle_and_the_rules_name_nothing_of_the_writer() {
    let mut found = Vec::new();
    for file in sources() {
        let name = name_of(&file);
        if !(name.starts_with("luminus_kernel/src/rules/")
            || name.starts_with("luminus_kernel/src/oracle/"))
        {
            continue;
        }
        let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
        if text.contains("crate::writer") {
            found.push(name);
        }
    }
    assert!(found.is_empty(), "these name the writer: {found:?}");
}

/// The files of the kernel's driver of a finished term: that of each
/// extension, which reads the forms it has the rule of (`luminus_kernel`,
/// `extension.rs`).
const DRIVERS: &[&str] = &[
    "luminus_kernel/src/rules/atoms.rs",
    "luminus_kernel/src/rules/decided.rs",
    "luminus_kernel/src/rules/equality.rs",
    "luminus_kernel/src/rules/function.rs",
    "luminus_kernel/src/rules/matching.rs",
    "luminus_kernel/src/rules/memory.rs",
    "luminus_kernel/src/rules/numbers.rs",
    "luminus_kernel/src/rules/sequence.rs",
    "luminus_kernel/src/rules/tuple.rs",
];

/// The files of each extension of the core (`luminus_kernel`,
/// `extension.rs`), and the files outside it that call its rules by
/// name, with why: a subject that stands on it. Every other file of the
/// rules reaches it by the table alone.
const EXTENSIONS: &[(&str, &[(&str, &str)])] = &[(
    "luminus_kernel/src/rules/memory",
    &[
        (
            "luminus_kernel/src/rules/copies.rs",
            "what is compiled reads the layout of each binder that runs, and how a \
             declared function crosses to C",
        ),
        (
            "luminus_kernel/src/rules/law.rs",
            "the law joins the table of every extension",
        ),
        (
            "luminus_kernel/src/rules/known.rs",
            "the member stated `layout` is checked against the constructors of a layout",
        ),
    ],
)];

/// The rules outside an extension call none of its functions and name
/// none of its modules, but for the files listed above it: the core asks
/// an extension through the table, so a subject is added or changed with
/// no line of the core.
#[test]
fn the_rules_reach_an_extension_by_the_table() {
    let sources = sources();
    let mut found = Vec::new();
    for (extension, above) in EXTENSIONS {
        let inside = |name: &str| {
            name == format!("{extension}.rs") || name.starts_with(&format!("{extension}/"))
        };
        let module = extension
            .rsplit('/')
            .next()
            .expect("an extension has a name");
        let mut names = BTreeSet::new();
        for file in &sources {
            if inside(&name_of(file)) {
                let text = strip(&std::fs::read_to_string(file).expect("a source is read"));
                for (function, _, _) in functions(&text) {
                    let name = function.rsplit(' ').next().expect("a function has a name");
                    names.insert(name.to_string());
                }
            }
        }
        // A name the rules outside define too says nothing of who is
        // called: only the names that are the extension's alone are read.
        let mut texts = Vec::new();
        for file in &sources {
            let name = name_of(file);
            if !name.starts_with("luminus_kernel/src/rules/") || inside(&name) {
                continue;
            }
            let text = strip(&std::fs::read_to_string(file).expect("a source is read"));
            for (function, _, _) in functions(&text) {
                names.remove(function.rsplit(' ').next().unwrap_or(""));
            }
            texts.push((name, text));
        }
        let mut reached = BTreeSet::new();
        for (name, text) in texts {
            let names_module = text.contains(&format!("rules::{module}::"));
            let calls = names.iter().any(|function| {
                ["self.", "check.", "Self::"]
                    .iter()
                    .any(|on| text.contains(&format!("{on}{function}(")))
            });
            if names_module || calls {
                reached.insert(name);
            }
        }
        let listed: BTreeSet<String> = above.iter().map(|(file, _)| (*file).to_string()).collect();
        for file in reached.difference(&listed) {
            found.push(format!("{file} reaches {extension} past the table"));
        }
        for file in listed.difference(&reached) {
            found.push(format!(
                "{file} is listed above {extension} and reaches it no more"
            ));
        }
    }
    assert!(found.is_empty(), "{found:#?}");
}

/// The walks of the engine that ask the table of the rules (`luminus_kernel`,
/// `extension.rs`), and what each may not name: the forms of a term, or
/// the eliminations of a value.
const WALKS: &[(&str, &str, &[&str])] = &[
    (
        "luminus_kernel/src/rules/evaluate.rs",
        "method enter",
        &["Form::", "Tag::"],
    ),
    (
        "luminus_kernel/src/rules/evaluate.rs",
        "method resume",
        &["Form::", "Tag::", "Elimination::"],
    ),
    (
        "luminus_kernel/src/rules/typing.rs",
        "method infer_form",
        &["Form::", "Tag::"],
    ),
    (
        "luminus_kernel/src/rules/typing.rs",
        "method check",
        &["Form::", "Tag::"],
    ),
    (
        "luminus_kernel/src/rules/typing.rs",
        "method inferable_term",
        &["Form::", "Tag::"],
    ),
    (
        "luminus_kernel/src/rules/convert.rs",
        "method compare_heads",
        &["Value::", "Head::", "LiteralNode::", "Elimination::"],
    ),
];

/// A walk of the engine names no construct: it finds the rule of what
/// it reads in the table, so a rule about one construct cannot be
/// written into the walk, and is one of the rules `luminus rules` lists.
#[test]
fn the_walks_of_the_engine_name_no_construct() {
    let mut found = Vec::new();
    for (file, walk, unnamed) in WALKS {
        let source = sources()
            .into_iter()
            .find(|source| name_of(source) == *file)
            .expect("the file of a walk is a source");
        let text = strip(&std::fs::read_to_string(&source).expect("a source is read"));
        let bodies: Vec<&str> = functions(&text)
            .into_iter()
            .filter(|(name, _, _)| name == walk)
            .map(|(_, open, close)| &text[open..close])
            .collect();
        if bodies.is_empty() {
            found.push(format!("{file} has no {walk}"));
        }
        for body in bodies {
            for name in *unnamed {
                if body.contains(name) {
                    found.push(format!("{file} {walk} names `{name}`"));
                }
            }
        }
    }
    assert!(found.is_empty(), "{found:#?}");
}

/// The files of the kernel that write a function on the engine itself
/// (`luminus_kernel`, `check.rs`): a function there reads and writes
/// whatever the check holds. A file not listed writes none, so what it
/// does to the engine is an operation of the door (`door.rs`).
const ON_THE_ENGINE: &[&str] = &[
    "luminus_kernel/src/oracle/admit.rs",
    "luminus_kernel/src/rules/action.rs",
    "luminus_kernel/src/rules/arithmetic.rs",
    "luminus_kernel/src/rules/atoms.rs",
    "luminus_kernel/src/rules/built.rs",
    "luminus_kernel/src/rules/cast.rs",
    "luminus_kernel/src/rules/check.rs",
    "luminus_kernel/src/rules/class.rs",
    "luminus_kernel/src/rules/computation.rs",
    "luminus_kernel/src/rules/constant.rs",
    "luminus_kernel/src/rules/convert.rs",
    "luminus_kernel/src/rules/copies.rs",
    "luminus_kernel/src/rules/count.rs",
    "luminus_kernel/src/rules/decided.rs",
    "luminus_kernel/src/rules/door.rs",
    "luminus_kernel/src/rules/equality.rs",
    "luminus_kernel/src/rules/equation.rs",
    "luminus_kernel/src/rules/evaluate.rs",
    "luminus_kernel/src/rules/extension.rs",
    "luminus_kernel/src/rules/floats.rs",
    "luminus_kernel/src/rules/holds.rs",
    "luminus_kernel/src/rules/join.rs",
    "luminus_kernel/src/rules/judgment.rs",
    "luminus_kernel/src/rules/known.rs",
    "luminus_kernel/src/rules/level.rs",
    "luminus_kernel/src/rules/matching.rs",
    "luminus_kernel/src/rules/memory/cells.rs",
    "luminus_kernel/src/rules/memory/crossing.rs",
    "luminus_kernel/src/rules/memory/layout.rs",
    "luminus_kernel/src/rules/memory/layout_node.rs",
    "luminus_kernel/src/rules/memory/rep.rs",
    "luminus_kernel/src/rules/memory.rs",
    "luminus_kernel/src/rules/mentions.rs",
    "luminus_kernel/src/rules/numbers.rs",
    "luminus_kernel/src/rules/positive.rs",
    "luminus_kernel/src/rules/proposition.rs",
    "luminus_kernel/src/rules/reading.rs",
    "luminus_kernel/src/rules/replay/captured.rs",
    "luminus_kernel/src/rules/replay/closed.rs",
    "luminus_kernel/src/rules/replay/region.rs",
    "luminus_kernel/src/rules/replay/uses.rs",
    "luminus_kernel/src/rules/replay.rs",
    "luminus_kernel/src/rules/sequence.rs",
    "luminus_kernel/src/rules/shape.rs",
    "luminus_kernel/src/rules/spine.rs",
    "luminus_kernel/src/rules/termination.rs",
    "luminus_kernel/src/rules/typed.rs",
    "luminus_kernel/src/rules/typing.rs",
    "luminus_kernel/src/rules/unify.rs",
    "luminus_kernel/src/rules/value.rs",
    "luminus_kernel/src/rules/walk.rs",
    "luminus_kernel/src/writer/applied.rs",
    "luminus_kernel/src/writer/proof.rs",
    "luminus_kernel/src/writer/rule_stands.rs",
    "luminus_kernel/src/writer/search.rs",
    "luminus_kernel/src/writer/writes.rs",
];

/// How many times each file of the kernel takes the engine from the
/// door a rule of the table is handed. A file not listed never takes
/// it.
const TAKES_THE_ENGINE: &[(&str, usize)] = &[
    ("luminus_kernel/src/rules/action.rs", 3),
    ("luminus_kernel/src/rules/atoms.rs", 9),
    ("luminus_kernel/src/rules/constant.rs", 1),
    ("luminus_kernel/src/rules/count.rs", 1),
    ("luminus_kernel/src/rules/decided.rs", 1),
    ("luminus_kernel/src/rules/equality.rs", 6),
    ("luminus_kernel/src/rules/extension.rs", 1),
    ("luminus_kernel/src/rules/matching.rs", 6),
    ("luminus_kernel/src/rules/memory.rs", 11),
    ("luminus_kernel/src/rules/numbers.rs", 10),
    ("luminus_kernel/src/rules/sequence.rs", 3),
    ("luminus_kernel/src/rules/termination.rs", 1),
];

/// A rule is handed the door, and the engine is behind it. The one way
/// from the door to the engine is `Door::engine`, and the functions
/// written on the engine are in the files listed: so what may put the
/// engine in a state its owner did not write is counted here, and a
/// file that leaves both lists cannot reach the engine at all.
#[test]
fn the_engine_is_reached_where_it_is_listed() {
    let mut on_the_engine = BTreeSet::new();
    let mut takes = BTreeSet::new();
    for source in sources() {
        let file = name_of(&source);
        if !file.starts_with("luminus_kernel/") {
            continue;
        }
        let text = strip(&std::fs::read_to_string(&source).expect("a source is read"));
        if text.lines().any(|line| {
            line.starts_with("impl") && line.contains("Check<'s, R>") && !line.contains(" for ")
        }) {
            on_the_engine.insert(file.clone());
        }
        let count = text.matches(".engine()").count();
        if count > 0 {
            takes.insert((file, count));
        }
    }
    let listed: BTreeSet<String> = ON_THE_ENGINE
        .iter()
        .map(|file| (*file).to_owned())
        .collect();
    assert_eq!(on_the_engine, listed, "the files that write on the engine");
    let listed: BTreeSet<(String, usize)> = TAKES_THE_ENGINE
        .iter()
        .map(|(file, count)| ((*file).to_owned(), *count))
        .collect();
    assert_eq!(
        takes, listed,
        "the files that take the engine from the door"
    );
}

/// The files that read a value of the checker as it stands, a hole at
/// its head unread: the store, the reader, the walks that write a value
/// again, conversion that requires, and the unifier. Every other read of
/// a value is at its head (`Store::node`), where no hole stands, so a
/// branch on "a hole here" is written only in these. A file added here
/// is a change of that design.
const AS_IT_STANDS: &[&str] = &[
    "luminus_checker/src/convert.rs",
    "luminus_checker/src/describe.rs",
    "luminus_checker/src/evaluate.rs",
    "luminus_checker/src/features/properties/canonical.rs",
    "luminus_checker/src/holes.rs",
    "luminus_checker/src/number_values.rs",
    "luminus_checker/src/values.rs",
    "luminus_elaboration/src/rename.rs",
];

/// A value is read as it stands only where `AS_IT_STANDS` lists: a file
/// that calls `node_as_it_stands` or names a hole a value waits on
/// (`Waiting::Hole`, `Waiting::KindHole`) is listed, and a listed file
/// does one or the other.
#[test]
fn a_value_is_read_as_it_stands_where_it_is_listed() {
    let mut reading = BTreeSet::new();
    for source in sources() {
        let file = name_of(&source);
        let text = strip(&std::fs::read_to_string(&source).expect("a source is read"));
        if ["node_as_it_stands", "Waiting::Hole", "Waiting::KindHole"]
            .iter()
            .any(|name| text.contains(name))
        {
            reading.insert(file);
        }
    }
    let listed: BTreeSet<String> = AS_IT_STANDS.iter().map(|file| (*file).to_owned()).collect();
    assert_eq!(reading, listed, "the files that read a value as it stands");
}

/// The order among the elaborator's stages is one list
/// (`luminus_elaboration`, `ways.rs`): a stage is a way's place in it, so
/// no other file of the crate writes a stage, and two kinds of choice or
/// fallback cannot take one, which the listing would refuse only when a
/// machine starts.
#[test]
fn a_stage_of_the_elaborator_is_written_in_the_list_of_ways() {
    let mut writing = BTreeSet::new();
    for source in sources() {
        let file = name_of(&source);
        if !file.starts_with("luminus_elaboration/src/") {
            continue;
        }
        let text = strip(&std::fs::read_to_string(&source).expect("a source is read"));
        if ["Stage(", "Stage::LAST"]
            .iter()
            .any(|written| text.contains(written))
        {
            writing.insert(file);
        }
    }
    let listed = BTreeSet::from([String::from("luminus_elaboration/src/ways.rs")]);
    assert_eq!(
        writing, listed,
        "the files that write a stage of the elaborator"
    );
}

/// The kernel's driver of a finished term names every part of each form
/// it reads, in one pattern at least: the one its rule is handed the
/// parts by. So a part added to a form does not compile there until the
/// driver hands it to a rule, and a rule that never asks for it is
/// refused by `asked.rs` where a term holds one. A pattern of `..` alone
/// hands a term to the rule of its form and reads no part; one that names
/// some parts reads those alone, beside the rule that reads them all.
#[test]
fn the_driver_names_every_part_of_a_form() {
    let text: String = sources()
        .into_iter()
        .filter(|file| DRIVERS.contains(&name_of(file).as_str()))
        .map(|file| strip(&std::fs::read_to_string(&file).expect("a source is read")))
        .collect();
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

/// Modules of rules kept apart from one another: each talks to another
/// only by asking its questions. From another it names its types, the
/// questions and the words they are written in, and the methods that make
/// one of its questions; never one of its functions, which would run its
/// rule inside the asker, unshared and unseen by the engine. The shared
/// modules are named freely, and the functions of an analysis by the
/// joints alone.
struct Apart {
    /// The folder of the modules, from the crates: `luminus_checker/src/features/`.
    root: &'static str,
    /// The path the crate names the folder by, after `crate::`.
    path: &'static str,
    /// The modules every other may name, each with why: a module made to
    /// be shared.
    shared: &'static [(&'static str, &'static str)],
    /// The analyses: each takes its share of every part and event. Its
    /// share is a word of the answer, so its types are read by any module;
    /// its functions run in the joints alone.
    analyses: &'static [&'static str],
    /// The joints of the analyses.
    joints: &'static [&'static str],
    /// Each name a module takes of another past what it may, written
    /// `module names other::name`, with what it is.
    crossings: &'static [(&'static str, &'static str)],
}

/// The checker's features (`luminus_checker`, `features/mod.rs`).
const FEATURES: Apart = Apart {
    root: "luminus_checker/src/features/",
    path: "features",
    shared: &[
        (
            "mod",
            "what a rule reads of its question, and the head of a value read where every \
             answer it reads was asked",
        ),
        (
            "answers",
            "what an answer carries and the joint of the analyses: a rule places each part \
             where it stands and tells its events there",
        ),
        (
            "conversion",
            "how a rule compares two values: what the comparison needs is told to the block",
        ),
        (
            "taking_apart",
            "taking a value apart into the branches of its constructors, and a record into \
             its fields, which a `match`, a statement of a sequence, a projection and the \
             count of uses all do",
        ),
    ],
    // `features/answers.rs` hands each analysis its share of every part,
    // and `block.rs` checks each member against what the analyses carried
    // up from its body.
    analyses: &["actions", "constants", "termination", "uses"],
    joints: &["answers", "block"],
    crossings: &[
        (
            "functions names typing::check_by_type",
            "the check by type, the last step of the rule of `Check` of an application",
        ),
        (
            "matches names typing::check_by_type",
            "the check by type, the last step of the rule of `Check` of a `match`",
        ),
        (
            "functions names typing::kind_of",
            "the kind a function type's value stands for, a read of a value",
        ),
        (
            "uses names typing::kind_of",
            "the kind a function type's value stands for, a read of a value",
        ),
        (
            "block names copies::own_copy",
            "the copy of a member of the block in work, which the block asks",
        ),
        (
            "uses names properties::needs_tag",
            "whether two constructors of a `type` may meet, read by the walk of its class",
        ),
    ],
};

/// The elaborator's features (`luminus_elaboration`, `features/mod.rs`).
const ELABORATION: Apart = Apart {
    root: "luminus_elaboration/src/features/",
    path: "features",
    shared: &[
        (
            "mod",
            "what a form reads of its hole and writes into it: where its node stands, the \
             type expected, a hole for each part, the binders of a telescope",
        ),
        (
            "entries",
            "the one loop that places the entries of a call on the binders of its callee, \
             which a call, a constructor, a tuple, an operator, a role's member and a block \
             with no value all write",
        ),
        (
            "names",
            "what a name written at a node stands for, and the mention there of the member a \
             name, a role or a constructor's place finds, which every form that names a member \
             reads",
        ),
        (
            "joins",
            "the join point, which a function inside a body that calls itself, a body two \
             rows of a `match` take and a `loop` are each written over",
        ),
        (
            "patterns",
            "the decision tree, which a `match`, a binding by a pattern and a lambda's \
             parameter that is a pattern are each written by",
        ),
    ],
    analyses: &[],
    joints: &[],
    crossings: &[
        (
            "operators names table::instance_at",
            "the instance of an operator's trait at a former, run inside the operator's \
             rule: the table's question once operators ask it (task 6 of `concepts.md`)",
        ),
        (
            "operators names table::holds",
            "what a field of an instance holds, read inside the operator's rule (task 6)",
        ),
        (
            "operators names table::held_written",
            "the member a field of an instance holds, written inside the operator's rule \
             (task 6)",
        ),
        (
            "roles names table::mention_written",
            "the member of an instance a number's conversion writes (task 6)",
        ),
    ],
};

#[test]
fn a_feature_asks_another_and_runs_none_of_its_functions() {
    let found = reached_apart(&FEATURES);
    assert!(found.is_empty(), "{found:#?}");
}

#[test]
fn a_feature_of_the_elaborator_asks_another_and_runs_none_of_its_functions() {
    let found = reached_apart(&ELABORATION);
    assert!(found.is_empty(), "{found:#?}");
}

/// The roles of the library each named by the one feature of the
/// elaborator that owns the section of the language the role is of
/// (`language/library.md`, Roles: no rule names a definition of the
/// library, it names a role). A role of the core of the language (`Equal`,
/// `Unit`, `Not`…) is named by whoever writes the core, and is not listed.
const ROLE_OWNERS: &[(&str, &str)] = &[
    ("Content", "memory"),
    ("Natural", "roles"),
    ("Integer", "roles"),
    ("NaturalOf", "roles"),
    ("IntegerOf", "roles"),
    ("FixedInteger", "roles"),
    ("Convert", "roles"),
    ("Width", "roles"),
    ("Sign", "roles"),
    ("FromBits", "roles"),
    ("FloatLiteral", "roles"),
    ("PartFraction", "roles"),
    ("RationalFraction", "roles"),
    ("Replicate", "roles"),
    ("Addition", "operators"),
    ("Subtraction", "operators"),
    ("Multiplication", "operators"),
    ("Division", "operators"),
    ("Remainder", "operators"),
    ("Order", "operators"),
    ("DecidableOrder", "operators"),
    ("DecidableEquality", "operators"),
    ("View", "proofs"),
    ("ViewDiffer", "proofs"),
    ("ViewEqual", "proofs"),
    ("ViewInRange", "proofs"),
    ("ViewNotDiffer", "proofs"),
    ("Symmetry", "proofs"),
    ("Transitivity", "proofs"),
    ("Congruence", "proofs"),
];

/// A role of `ROLE_OWNERS` named by a module of the elaborator's features
/// that does not own it, written `ROLE in MODULE`, with the task of
/// `scratchpad/kernel-on-machine/concepts.md` that removes it.
const ROLES_NAMED_ELSEWHERE: &[(&str, &str)] = &[
    (
        "Content in entries",
        "a value at a binder written `Content(T)`, at a call alone: task 1 makes it \
         memory's rule wherever a value meets its type",
    ),
    (
        "NaturalOf in mod",
        "a word read by its view where a value meets its type: task 1 makes it the \
         numbers' rule",
    ),
    (
        "IntegerOf in mod",
        "a word read by its view where a value meets its type: task 1 makes it the \
         numbers' rule",
    ),
    (
        "Natural in operators",
        "the type an operation with no type of its own is at: task 6 asks the numbers",
    ),
    (
        "Integer in operators",
        "the type an operation with no type of its own is at: task 6 asks the numbers",
    ),
    (
        "NaturalOf in operators",
        "two number systems meeting by a view in a comparison: task 6",
    ),
    (
        "IntegerOf in operators",
        "two number systems meeting by a view in a comparison: task 6",
    ),
];

/// A role of the library is named by the feature that owns it
/// (`ROLE_OWNERS`), and by no other module of the elaborator's features
/// but where `ROLES_NAMED_ELSEWHERE` lists it, which shrinks as each task
/// moves its part.
#[test]
fn a_role_is_named_by_the_feature_that_owns_it() {
    let (files, _) = apart_modules(ELABORATION.root);
    let mut found = BTreeSet::new();
    for (_, module, text) in &files {
        for (role, owner) in ROLE_OWNERS {
            let written = format!("Role::{role}");
            let named = text.match_indices(&written).any(|(at, _)| {
                !text[at + written.len()..]
                    .bytes()
                    .next()
                    .is_some_and(is_word)
            });
            if named && module != owner {
                found.insert(format!("{role} in {module}"));
            }
        }
    }
    let listed: BTreeSet<String> = ROLES_NAMED_ELSEWHERE
        .iter()
        .map(|(named, _)| (*named).to_owned())
        .collect();
    assert_eq!(
        found, listed,
        "the roles named by a feature that does not own them"
    );
}

/// Each question, action and choice of a feature of the elaborator, and
/// each kind of its forms, names the feature of its own module as its
/// owner, but where this lists it, written `MODULE owns by FEATURE`.
const OWNED_ELSEWHERE: &[(&str, &str)] = &[(
    "entries owns by Forms",
    "`Defaulted`, a binder's default, in the shared module of the entries: task 5 \
     moves it to the feature of what is left out",
)];

/// What a module of the elaborator's features owns is owned by the
/// feature it declares (`impl Feature for`): the engine finds a rule by
/// the owner of what it is for, so an owner named from another file is a
/// feature whose rules live elsewhere.
#[test]
fn an_action_of_a_feature_is_owned_by_the_feature_of_its_module() {
    let (files, _) = apart_modules(ELABORATION.root);
    let words_after = |text: &str, keyword: &str| -> Vec<String> {
        text.match_indices(keyword)
            .map(|(at, _)| {
                text[at + keyword.len()..]
                    .chars()
                    .take_while(|character| {
                        character.is_alphanumeric() || *character == '_' || *character == ':'
                    })
                    .collect::<String>()
            })
            .map(|path| {
                path.trim_end_matches(':')
                    .rsplit("::")
                    .next()
                    .unwrap_or_default()
                    .to_owned()
            })
            .filter(|name| !name.is_empty())
            .collect()
    };
    let mut features: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (_, module, text) in &files {
        let declared = features.entry(module.clone()).or_default();
        for keyword in ["impl Feature for ", "impl luminus_rules::Feature for "] {
            declared.extend(words_after(text, keyword));
        }
    }
    let mut found = BTreeSet::new();
    for (_, module, text) in &files {
        let owners = words_after(text, "type Owner = ")
            .into_iter()
            .chain(words_after(text, "node_kinds!("));
        for owner in owners {
            if !features[module].contains(&owner) {
                found.insert(format!("{module} owns by {owner}"));
            }
        }
    }
    let listed: BTreeSet<String> = OWNED_ELSEWHERE
        .iter()
        .map(|(owned, _)| (*owned).to_owned())
        .collect();
    assert_eq!(
        found, listed,
        "what a feature's module owns by another feature"
    );
}

/// What a shared module of the elaborator's features defines that is a
/// rule's, written `MODULE defines NAME`, with the task that removes it.
const SHARED_RULES: &[(&str, &str)] = &[
    (
        "mod defines Meeting",
        "the stage at which a node whose types are not known is written as it stands: \
         task 1 moves it to the meeting",
    ),
    (
        "entries defines Defaulted",
        "a binder's default: task 5 moves it to the feature of what is left out",
    ),
];

/// A shared module is plumbing: it declares no feature, and defines no
/// question, action, choice or fallback, which a feature would own.
#[test]
fn a_shared_module_of_the_elaborator_holds_no_rule() {
    let (files, _) = apart_modules(ELABORATION.root);
    let mut found = BTreeSet::new();
    for (_, module, text) in &files {
        if !ELABORATION
            .shared
            .iter()
            .any(|(shared, _)| shared == module)
        {
            continue;
        }
        for keyword in [
            "impl Feature for ",
            "impl luminus_rules::Feature for ",
            "impl Question for ",
            "impl Action for ",
            "impl Fallback for ",
        ] {
            for (at, _) in text.match_indices(keyword) {
                let name: String = text[at + keyword.len()..]
                    .chars()
                    .take_while(|character| character.is_alphanumeric() || *character == '_')
                    .collect();
                found.insert(format!("{module} defines {name}"));
            }
        }
    }
    let listed: BTreeSet<String> = SHARED_RULES
        .iter()
        .map(|(defined, _)| (*defined).to_owned())
        .collect();
    assert_eq!(
        found, listed,
        "what a shared module defines that a feature would own"
    );
}

/// The files of the elaborator that read an absence: a hole's value read
/// settled, or a body read by a stage (`known_by`). Each is the language's
/// own default or its "nothing gave one", read by a stage so that it
/// reads the same in every order; each with what it reads.
const READS_OF_AN_ABSENCE: &[(&str, &str)] = &[
    (
        "luminus_elaboration/src/block.rs",
        "a hole no rule decided once every choice is taken: LUS2002 where it holds no value",
    ),
    (
        "luminus_elaboration/src/unify.rs",
        "what a branch taught, where no choice before its stage decided the hole; and a \
         hole of a stuck pair, read through once every choice is taken",
    ),
    (
        "luminus_elaboration/src/features/mod.rs",
        "a node whose types are not known but through itself, written as it stands by the \
         meeting's stage: task 1 moves it to the meeting",
    ),
    (
        "luminus_elaboration/src/features/entries.rs",
        "a value at a binder written `Content(T)` whose type only that place fixes: task 1 \
         moves it to memory",
    ),
    (
        "luminus_elaboration/src/features/table.rs",
        "an instance the table rests on, where nothing decided the binder by the table's stage",
    ),
    (
        "luminus_elaboration/src/features/proofs/decided.rs",
        "a goal no decider proved, where nothing decided its hole by the last stage",
    ),
];

/// An absence is read only by a stage, and only where `READS_OF_AN_ABSENCE`
/// lists: a file that names `settled`, `settled_value` or `known_by` as
/// a call is listed, and a listed file names one.
#[test]
fn an_absence_is_read_where_it_is_listed() {
    let mut reading = BTreeSet::new();
    for source in sources() {
        let file = name_of(&source);
        if !file.starts_with("luminus_elaboration/src/") || file.ends_with("/tests.rs") {
            continue;
        }
        let text = strip(&std::fs::read_to_string(&source).expect("a source is read"));
        let reads = ["settled", "settled_value", "known_by"].iter().any(|verb| {
            text.match_indices(verb).any(|(at, _)| {
                let before = at.checked_sub(1).map(|at| text.as_bytes()[at]);
                let after = &text[at + verb.len()..];
                !before.is_some_and(|byte| is_word(byte) || byte == b'.')
                    && (after.starts_with('(') || after.starts_with("::<"))
            })
        });
        if reads {
            reading.insert(file);
        }
    }
    let listed: BTreeSet<String> = READS_OF_AN_ABSENCE
        .iter()
        .map(|(file, _)| (*file).to_owned())
        .collect();
    assert_eq!(reading, listed, "the files that read an absence");
}

/// What a module kept apart defines.
#[derive(Default)]
struct ApartModule {
    /// The modules inside it, by name.
    modules: BTreeSet<String>,
    types: BTreeSet<String>,
    /// Its questions and its actions: what the engine runs as a run of
    /// its own.
    questions: BTreeSet<String>,
    functions: BTreeSet<String>,
    /// The methods it writes on a type of another module (`World`,
    /// `Reader`), each with the type it returns.
    foreign_methods: BTreeMap<String, String>,
}

/// The files of the modules kept apart, each by its name, its module and
/// its text stripped, and what each module defines.
type ApartModules = (Vec<(String, String, String)>, BTreeMap<String, ApartModule>);

/// The files under `root`, each with its module, and what each module
/// defines.
fn apart_modules(root: &str) -> ApartModules {
    let mut files = Vec::new();
    let mut modules: BTreeMap<String, ApartModule> = BTreeMap::new();
    for source in sources() {
        let name = name_of(&source);
        let Some(inside) = name.strip_prefix(root) else {
            continue;
        };
        let path: Vec<&str> = inside.trim_end_matches(".rs").split('/').collect();
        let module = path[0].to_owned();
        let text = strip(&std::fs::read_to_string(&source).expect("a source is read"));
        let defined = modules.entry(module.clone()).or_default();
        defined
            .modules
            .extend(path[1..].iter().map(|part| (*part).to_owned()));
        let words = |keyword: &str| -> Vec<String> {
            let mut names = Vec::new();
            let mut from = 0;
            while let Some(at) = text[from..].find(keyword) {
                let start = from + at;
                from = start + keyword.len();
                if start > 0 && is_word(text.as_bytes()[start - 1]) {
                    continue;
                }
                let name: String = text[from..]
                    .chars()
                    .take_while(|character| character.is_alphanumeric() || *character == '_')
                    .collect();
                if !name.is_empty() {
                    names.push(name);
                }
            }
            names
        };
        for keyword in ["struct ", "enum ", "type ", "trait "] {
            defined.types.extend(words(keyword));
        }
        for keyword in ["impl Question for ", "impl Action for "] {
            defined.questions.extend(words(keyword));
        }
        let headers: Vec<(usize, usize, String)> = impls(&text)
            .into_iter()
            .map(|(open, close)| {
                let start = text[..open].rfind("impl").expect("an impl is written so");
                (open, close, impl_type(&text[start + 4..open]))
            })
            .collect();
        for (function, open, _) in functions(&text) {
            let (kind, name) = function.split_once(' ').expect("a kind and a name");
            if kind == "free" {
                defined.functions.insert(name.to_owned());
                continue;
            }
            // The innermost `impl` around the method.
            let Some((_, _, type_)) = headers
                .iter()
                .rfind(|(left, right, _)| *left < open && open < *right)
            else {
                continue;
            };
            if defined.types.contains(type_) {
                continue;
            }
            let signature = &text[..open];
            let signature = &signature[signature.rfind("fn ").expect("a function")..];
            let returns = signature
                .rsplit_once("->")
                .map_or("", |(_, returns)| returns.trim());
            defined
                .foreign_methods
                .insert(name.to_owned(), returns.to_owned());
        }
        files.push((name, module, text));
    }
    (files, modules)
}

/// The type an `impl` header writes methods on: the one after `for`, or
/// the one named, with no path and no generics.
fn impl_type(header: &str) -> String {
    let header = header.trim();
    let header = header.strip_prefix('<').map_or(header, |rest| {
        let mut depth = 1;
        let end = rest
            .char_indices()
            .find(|(_, character)| {
                match character {
                    '<' => depth += 1,
                    '>' => depth -= 1,
                    _ => {}
                }
                depth == 0
            })
            .map_or(rest.len(), |(at, _)| at + 1);
        &rest[end..]
    });
    let named = header
        .rsplit_once(" for ")
        .map_or(header, |(_, type_)| type_);
    let named = named.split('<').next().unwrap_or(named).trim();
    named.rsplit("::").next().unwrap_or(named).to_owned()
}

/// Each path a `use` declaration names, its trees written out.
fn use_paths(tree: &str) -> Vec<Vec<String>> {
    // A name taken `as` another is read by the name it takes.
    let tree = tree.replace(" as ", "@");
    let tree: String = tree.chars().filter(|c| !c.is_whitespace()).collect();
    let mut paths = Vec::new();
    expand_use(&mut Vec::new(), &tree, &mut paths);
    paths
}

fn expand_use(prefix: &mut Vec<String>, tree: &str, paths: &mut Vec<Vec<String>>) {
    if let Some(open) = tree.find('{') {
        let head = &tree[..open];
        let inner = &tree[open + 1..tree.len() - 1];
        let pushed: Vec<String> = head
            .split("::")
            .filter(|part| !part.is_empty())
            .map(str::to_owned)
            .collect();
        let count = pushed.len();
        prefix.extend(pushed);
        let mut depth = 0;
        let mut start = 0;
        for (at, character) in inner.char_indices() {
            match character {
                '{' => depth += 1,
                '}' => depth -= 1,
                ',' if depth == 0 => {
                    if at > start {
                        expand_use(prefix, &inner[start..at], paths);
                    }
                    start = at + 1;
                }
                _ => {}
            }
        }
        if inner.len() > start {
            expand_use(prefix, &inner[start..], paths);
        }
        prefix.truncate(prefix.len() - count);
    } else {
        let tree = tree.split('@').next().unwrap_or(tree);
        let mut path = prefix.clone();
        path.extend(
            tree.split("::")
                .filter(|part| !part.is_empty())
                .map(str::to_owned),
        );
        paths.push(path);
    }
}

/// Each name a file of one module kept apart takes of another past what
/// it may: written `file names module::name`. A name is taken by a `use`,
/// through a module so taken, by a path written in place from `crate::`
/// or `super::`, or by a call of a method another module writes on a
/// shared type.
fn reached_apart(apart: &Apart) -> Vec<String> {
    let (files, modules) = apart_modules(apart.root);
    let mut found = BTreeSet::new();
    let listed = apart
        .analyses
        .iter()
        .chain(apart.joints)
        .chain(apart.shared.iter().map(|(listed, _)| listed));
    for listed in listed {
        if !modules.contains_key(*listed) {
            found.insert(format!(
                "{listed} is listed and is no module of {}",
                apart.root
            ));
        }
    }
    let source = &apart.root[..apart.root.find("/src/").expect("a root is under src") + 5];
    let mut crossed = BTreeSet::new();
    // A method another module writes on a shared type is read by its
    // name, where no other file of the crate defines one so named.
    let mut defined_by: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (module, defined) in &modules {
        for name in defined
            .functions
            .iter()
            .chain(defined.foreign_methods.keys())
        {
            defined_by
                .entry(name.clone())
                .or_default()
                .insert(module.clone());
        }
    }
    for file in sources() {
        let name = name_of(&file);
        if name.starts_with(source) && !name.starts_with(apart.root) {
            let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
            for (function, _, _) in functions(&text) {
                let function = function.split_once(' ').expect("a kind and a name").1;
                defined_by
                    .entry(function.to_owned())
                    .or_default()
                    .insert(String::from("outside"));
            }
        }
    }
    for (file, module, text) in &files {
        // How many `super` reach the root from the file: one for each
        // module it is inside, below the root.
        let depth = {
            let inside = file[apart.root.len()..].trim_end_matches(".rs");
            let parts: Vec<&str> = inside.split('/').collect();
            parts.len() - usize::from(parts.last() == Some(&"mod"))
        };
        // A path from the crate or from `super`, as the rest of it below
        // the root; none where it does not reach the root, or reaches it
        // and stays in the file's own module.
        let below_root = |path: &[String]| -> Option<Vec<String>> {
            match path.first().map(String::as_str) {
                Some("crate") if path.get(1).is_some_and(|part| part == apart.path) => {
                    Some(path[2..].to_vec())
                }
                Some("super") => {
                    let supers = path.iter().take_while(|part| *part == "super").count();
                    (supers == depth).then(|| path[supers..].to_vec())
                }
                _ => None,
            }
        };
        // The module a path below the root names, and the path within it.
        let target_of = |rest: &[String]| -> Option<(String, Vec<String>)> {
            let first = rest.first()?;
            Some(if modules.contains_key(first) {
                (first.clone(), rest[1..].to_vec())
            } else {
                (String::from("mod"), rest.to_vec())
            })
        };
        let mut reached: Vec<(String, String)> = Vec::new();
        // The modules kept apart the file names by a short name.
        let mut aliases: BTreeMap<String, (String, Vec<String>)> = BTreeMap::new();
        let mut uses: Vec<(usize, usize)> = Vec::new();
        let mut from = 0;
        while let Some(at) = text[from..].find("use ") {
            let start = from + at;
            from = start + 4;
            if start > 0 && is_word(text.as_bytes()[start - 1]) {
                continue;
            }
            let end = start + text[start..].find(';').expect("a use ends");
            uses.push((start, end));
            for path in use_paths(&text[start + 4..end]) {
                let Some((target, inner)) = below_root(&path).as_deref().and_then(target_of) else {
                    continue;
                };
                let last = inner.last().cloned();
                match last.as_deref() {
                    None | Some("self") => {
                        if target == "mod" {
                            continue;
                        }
                        let within = inner
                            .iter()
                            .filter(|part| *part != "self")
                            .cloned()
                            .collect();
                        aliases.insert(target.clone(), (target, within));
                    }
                    Some(item) if modules[&target].modules.contains(item) => {
                        aliases.insert(item.to_owned(), (target, inner.clone()));
                    }
                    Some(item) => reached.push((target, item.to_owned())),
                }
            }
        }
        // The item of a path written in place is the first part past the
        // module that is no module inside it.
        let item_of = |target: &str, inner: &[String]| -> Option<String> {
            inner
                .iter()
                .find(|part| !modules[target].modules.contains(*part))
                .cloned()
        };
        for start in ["crate::", "super::"] {
            let mut from = 0;
            while let Some(at) = text[from..].find(start) {
                let begin = from + at;
                from = begin + start.len();
                let bytes = text.as_bytes();
                if begin > 0 && (is_word(bytes[begin - 1]) || bytes[begin - 1] == b':') {
                    continue;
                }
                if uses
                    .iter()
                    .any(|(left, right)| *left < begin && begin < *right)
                {
                    continue;
                }
                let mut path = Vec::new();
                let mut after = begin;
                loop {
                    let part: String = text[after..]
                        .chars()
                        .take_while(|character| character.is_alphanumeric() || *character == '_')
                        .collect();
                    if part.is_empty() {
                        break;
                    }
                    after += part.len();
                    path.push(part);
                    if !text[after..].starts_with("::") {
                        break;
                    }
                    after += 2;
                }
                let Some((target, inner)) = below_root(&path).as_deref().and_then(target_of) else {
                    continue;
                };
                if let Some(item) = item_of(&target, &inner) {
                    reached.push((target, item));
                }
            }
        }
        for (alias, (target, _)) in &aliases {
            let mut from = 0;
            let pattern = format!("{alias}::");
            while let Some(at) = text[from..].find(&pattern) {
                let start = from + at;
                from = start + pattern.len();
                if start > 0
                    && (is_word(text.as_bytes()[start - 1]) || text.as_bytes()[start - 1] == b':')
                {
                    continue;
                }
                // The item is the first part of the path that is no module.
                let mut after = from;
                loop {
                    let item: String = text[after..]
                        .chars()
                        .take_while(|character| character.is_alphanumeric() || *character == '_')
                        .collect();
                    if modules[target].modules.contains(&item)
                        && text[after + item.len()..].starts_with("::")
                    {
                        after += item.len() + 2;
                        continue;
                    }
                    if !item.is_empty() {
                        reached.push((target.clone(), item));
                    }
                    break;
                }
            }
        }
        let mut from = 0;
        while let Some(at) = text[from..].find('.') {
            from += at + 1;
            let name: String = text[from..]
                .chars()
                .take_while(|character| character.is_alphanumeric() || *character == '_')
                .collect();
            if !text[from + name.len()..].starts_with('(') {
                continue;
            }
            let Some(owners) = defined_by.get(&name) else {
                continue;
            };
            if owners.len() != 1 || owners.contains(module) {
                continue;
            }
            let owner = owners.iter().next().expect("one owner");
            if modules
                .get(owner)
                .is_some_and(|defined| defined.foreign_methods.contains_key(&name))
            {
                reached.push((owner.clone(), name));
            }
        }
        for (target, item) in reached {
            if target == *module || apart.shared.iter().any(|(shared, _)| *shared == target) {
                continue;
            }
            let defined = &modules[&target];
            let analysis = apart.analyses.contains(&target.as_str());
            if defined.types.contains(&item) || analysis && apart.joints.contains(&module.as_str())
            {
                continue;
            }
            let wrong = if let Some(returns) = defined.foreign_methods.get(&item) {
                // The question may be wrapped, as one that is made only
                // where it is asked: `Option<Q>`, `Result<Option<Q>, _>`.
                let question = defined.questions.iter().any(|question| {
                    returns
                        .split(|character: char| !character.is_alphanumeric() && character != '_')
                        .any(|word| word == question)
                });
                if question && !analysis {
                    continue;
                }
                "a method that makes none of its questions"
            } else if defined.functions.contains(&item) {
                "a function"
            } else {
                continue;
            };
            let crossing = format!("{module} names {target}::{item}");
            if apart
                .crossings
                .iter()
                .any(|(listed, _)| *listed == crossing)
            {
                crossed.insert(crossing);
                continue;
            }
            found.insert(format!("{file} names {target}::{item}, {wrong}"));
        }
    }
    for (listed, _) in apart.crossings {
        if !crossed.contains(*listed) {
            found.insert(format!("{listed} is listed and is no crossing"));
        }
    }
    found.into_iter().collect()
}

/// The crates the checker depends on, each with why. The kernel of today
/// is not among them, nor anything that reaches it: the checker is
/// written again from the language, and the old kernel is only its
/// measure (`scratchpad/kernel-on-machine/README.md`).
const CHECKER_DEPENDS_ON: &[(&str, &str)] = &[
    ("luminus_terms", "the terms it checks"),
    ("luminus_structures", "the shared structures of the engine"),
    ("luminus_rules", "the rules it is written as"),
    ("luminus_machine", "the engine that runs them"),
];

#[test]
fn the_checker_depends_on_the_crates_listed() {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).join("../luminus_checker/Cargo.toml");
    let text = std::fs::read_to_string(manifest).expect("the checker's manifest is read");
    let mut depends = BTreeSet::new();
    let mut inside = false;
    for line in text.lines() {
        let line = line.trim();
        if line.starts_with('[') {
            inside = line.ends_with("dependencies]");
            continue;
        }
        if inside && let Some((name, _)) = line.split_once('=') {
            depends.insert(name.trim().to_owned());
        }
    }
    let listed: BTreeSet<String> = CHECKER_DEPENDS_ON
        .iter()
        .map(|(name, _)| (*name).to_owned())
        .collect();
    assert_eq!(depends, listed, "the crates the checker depends on");
}

/// Only the engine names its crossing (`luminus_rules::engine`): what
/// makes a hole, the engine's refusal and a datum from its word, and the
/// listing's erased reads. A rule that named it could forge a hole or
/// read a word's order (`scratchpad/kernel-on-machine/boundary.md`). A
/// name is read where a `use` of `luminus_rules` takes it, and where a
/// path names it.
#[test]
fn only_the_engine_names_its_crossing() {
    let mut found = Vec::new();
    for file in every_source() {
        let name = name_in_crates(&file);
        if ["luminus_rules/", "luminus_machine/"]
            .iter()
            .any(|allowed| name.starts_with(allowed))
        {
            continue;
        }
        let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
        let flat: String = text.chars().filter(|c| !c.is_whitespace()).collect();
        if flat.contains("luminus_rules::engine") {
            found.push(format!("{name} names luminus_rules::engine"));
        }
        let mut from = 0;
        while let Some(at) = text[from..].find("luminus_rules") {
            let at = from + at;
            from = at + 1;
            let before = text[..at].trim_end();
            if !(before.ends_with(" use") || before.ends_with("\nuse") || before == "use") {
                continue;
            }
            let end = text[at..].find(';').map_or(text.len(), |end| at + end);
            for path in use_paths(&text[at..end]) {
                if path.get(1).is_some_and(|second| second == "engine") {
                    found.push(format!("{name} uses {}", path.join("::")));
                }
            }
        }
    }
    assert!(
        found.is_empty(),
        "the engine's crossing named outside it: {found:#?}"
    );
}

/// `Acting::raw` and `Hole::raw` stand behind `luminus_rules`' feature
/// `raw`, which a build of every test turns on for every crate, so where
/// each may be named is read here. `Acting::raw` lets code act where no
/// action may: only `luminus_machine`'s tests name it, whose raw rules act
/// as `Engine.v` lets any task. `Hole::raw` makes a hole from a number,
/// for a test that reads values with holes and runs no rule: test code
/// may name it, a file under a crate's `tests` or an item under
/// `#[cfg(test)]`, and no other code. `luminus_rules`, which defines
/// both, is not read. A `use` that gives `Acting`, `Hole` or
/// `DecidedHole` another name (`Hole as H`) would hide the name, and is
/// read where the type's own name would be.
#[test]
fn only_tests_name_the_raw_verbs() {
    let mut found = Vec::new();
    for file in every_source() {
        let name = name_in_crates(&file);
        if name.starts_with("luminus_rules/") {
            continue;
        }
        let machine_tests = name.starts_with("luminus_machine/tests/");
        let test_file = name.split('/').nth(1) == Some("tests");
        let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
        let tests = test_items(&text);
        let in_test =
            |at: usize| test_file || tests.iter().any(|(open, close)| *open < at && at < *close);
        for (door, kinds, allowed) in [
            (
                "Acting",
                &["Acting"][..],
                &(|_: usize| machine_tests) as &dyn Fn(usize) -> bool,
            ),
            ("Hole", &["Hole", "DecidedHole"][..], &in_test),
        ] {
            for (at, _) in text.match_indices(&format!("{door}::raw")) {
                if !allowed(at) && !text[..at].ends_with(|c: char| is_word(c as u8)) {
                    found.push(format!("{name} names {door}::raw"));
                }
            }
            for kind in kinds {
                for (at, _) in text.match_indices(kind) {
                    let before = text[..at].trim_end();
                    let after = text[at + kind.len()..].trim_start();
                    let renamed =
                        (before.ends_with("::") || before.ends_with('{') || before.ends_with(','))
                            && after.starts_with("as")
                            && after[2..].starts_with(|c: char| c.is_whitespace());
                    if renamed && !text[..at].ends_with(|c: char| is_word(c as u8)) && !allowed(at)
                    {
                        found.push(format!("{name} names {kind} otherwise"));
                    }
                }
            }
        }
    }
    assert!(
        found.is_empty(),
        "a raw verb named where it may not be: {found:#?}"
    );
}

/// The ranges of the items a text keeps for its tests: each item under
/// `#[cfg(test)]`, to the bracket that closes it.
fn test_items(text: &str) -> Vec<(usize, usize)> {
    let flat_attribute = |at: usize| {
        let rest: String = text[at..]
            .chars()
            .take(32)
            .filter(|c| !c.is_whitespace())
            .collect();
        rest.starts_with("#[cfg(test)]")
    };
    let bytes = text.as_bytes();
    let mut ranges = Vec::new();
    for (at, _) in text.match_indices('#') {
        if !flat_attribute(at) {
            continue;
        }
        let Some(open) = text[at..].find('{').map(|open| at + open) else {
            break;
        };
        ranges.push((at, closing(bytes, open)));
    }
    ranges
}

/// The order by structure is derived (`#[derive(ContentOrder)]`), never
/// written by hand: a hand order can leave a field out, or read a number
/// of creation. `luminus_structures` writes it for numbers, handles, sets
/// and ids in the text, and `luminus_rules` for places and holes. A kind
/// whose content is a walk of a store of its own writes it by hand, listed
/// here by its file with what it walks.
const HAND_ORDERS: &[(&str, &str)] = &[
    (
        "luminus_machine/tests/reference/language.rs",
        "the search's language orders a value by the text the search writes it with \
         (`holes.ml`, `before`), a hole by what its maker said (`Contents::holes`), and an \
         action by its code, then the text of its arguments (`action_before`)",
    ),
    (
        "luminus_terms/src/form.rs",
        "a term and a site compare in the store the field before them names (`#[store]`): \
         a term form by form from its root, a hole by what its maker said \
         (`Contents::holes`), and a site by where it was made (`compared.rs`)",
    ),
    (
        "luminus_checker/src/values.rs",
        "an imported block compares by what it is written of (`Block::content_order`), since \
         no derive reaches into an `Arc<Block>`",
    ),
];

#[test]
fn every_order_by_structure_is_derived() {
    let mut found = Vec::new();
    for file in every_source() {
        let name = name_in_crates(&file);
        if ["luminus_structures/", "luminus_rules/", "luminus_rule/"]
            .iter()
            .any(|allowed| name.starts_with(allowed))
            || HAND_ORDERS.iter().any(|(listed, _)| name == *listed)
        {
            continue;
        }
        let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
        let flat: String = text.chars().filter(|c| !c.is_whitespace()).collect();
        for (at, _) in flat.match_indices("ContentOrderfor") {
            if flat[..at].ends_with("impl")
                || flat[..at].ends_with("::")
                || flat[..at].ends_with(">")
            {
                found.push(name.clone());
            }
        }
    }
    assert!(
        found.is_empty(),
        "an order by structure written by hand: {found:#?}"
    );
}

/// The `.rs` files under the `src` of every crate, in order.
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

/// A file by its crate and its path in the crate: `luminus_kernel/src/count.rs`.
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
/// the kernel, a closure's `check` and `state` are the rule's own.
fn unguarded_cycles(text: &str, kernel: bool) -> Vec<String> {
    let bytes = text.as_bytes();
    let functions = functions(text);
    let names: BTreeSet<&str> = functions.iter().map(|(name, ..)| name.as_str()).collect();
    let guards = guarded(text);
    let mut edges: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    let receivers: &[&str] = if kernel {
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
                let after = closing(bytes, start + pattern.len() - 1);
                if text[after..].trim_start().starts_with(".await") {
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

/// Every table the elaborator keeps across steps of the walk, the
/// fields of `Elaboration`, `OfStatement`, `Logs` and its two indices that
/// are a `Map`, a `Set` or a `Keyed`, each with what it is: an answer read
/// again, with what keeps it where it holds (a `Stamp` of what its reading
/// read, `luminus_elaborator`, `kept.rs`), or no answer and what it is. A
/// table added fails here until it says which.
const TABLES: &[(&str, &str)] = &[
    (
        "luminus_elaborator/src/scoped.rs Scoped alias_versions",
        "no answer: the names a block binds to a module, a version for each state of the walk",
    ),
    (
        "luminus_elaborator/src/elaboration.rs Elaboration names_seen",
        "no answer: the names of other modules looked up, each once, which a module never changes",
    ),
    (
        "luminus_elaborator/src/elaboration.rs Elaboration held",
        "an answer read again, off with `Shortcuts::kept`: the member a field of an instance holds, read off the table of instances, which no refinement gives",
    ),
    (
        "luminus_elaborator/src/elaboration.rs Elaboration own",
        "no answer: the members the block binds by name",
    ),
    (
        "luminus_elaborator/src/elaboration.rs Elaboration own_types",
        "no answer: the constructors of each `type` of the block",
    ),
    (
        "luminus_elaborator/src/elaboration.rs Elaboration fields",
        "no answer: where each constructor of the block was written",
    ),
    (
        "luminus_elaborator/src/elaboration.rs Elaboration innermost",
        "no answer: the innermost entry of the scope of each name",
    ),
    (
        "luminus_elaborator/src/elaboration.rs Elaboration innermost_of",
        "no answer: the innermost entry of the scope of each origin",
    ),
    (
        "luminus_elaborator/src/elaboration.rs Elaboration locals",
        "no answer: the place of each local in scope",
    ),
    (
        "luminus_elaborator/src/elaboration.rs Elaboration premises",
        "no answer: the chain of goals the table of instances gave, by the unknown of each premise, which a goal that repeats an ancestor reads (`operators.rs`, `from_table`); an unknown is made once in a block, and one an attempt gave up is dead and never asked again",
    ),
    (
        "luminus_elaborator/src/elaboration.rs Elaboration rule_mentions",
        "no answer: the mention of the lemma of each rule of computation a comparison read, written once into the block",
    ),
    (
        "luminus_elaborator/src/elaboration.rs Elaboration decided",
        "no answer: the members decided while the block is written, which the block states",
    ),
    (
        "luminus_elaborator/src/scoped.rs OfStatement ends_at",
        "no answer: the part in work each block, `match` or loop ends, by its node",
    ),
    (
        "luminus_elaborator/src/logs.rs Logs as_written",
        "no answer: the text a local bound with no name was written as",
    ),
    (
        "luminus_elaborator/src/logs.rs Logs kept_decisions",
        "no answer: the hypotheses of the scope a hole that waits is decided again from, kept when it waited",
    ),
    (
        "luminus_elaborator/src/logs.rs Logs hole_fails",
        "no answer: what a hole a part left to the stages says where it fails",
    ),
    (
        "luminus_elaborator/src/logs.rs Logs reserved",
        "no answer: what the part of a statement reserved in front gave once walked",
    ),
    (
        "luminus_elaborator/src/logs.rs Logs cells",
        "no answer: the cell of each local with an address in scope",
    ),
    (
        "luminus_elaborator/src/unify.rs Hypotheses by_head",
        "an answer read again: each hypothesis under the binder it was entered for, read where that binder's `Stamp` holds (`Indexed`)",
    ),
    (
        "luminus_elaborator/src/unify.rs Hypotheses by_side",
        "an answer read again, as `by_head`",
    ),
    (
        "luminus_elaborator/src/unify.rs Hypotheses by_result_head",
        "an answer read again, as `by_head`",
    ),
    (
        "luminus_elaborator/src/unify.rs Hypotheses by_token_head",
        "an answer read again, as `by_head`",
    ),
    (
        "luminus_elaborator/src/unify.rs Hypotheses by_root",
        "an answer read again, as `by_head`",
    ),
    (
        "luminus_elaborator/src/unify.rs Hypotheses defined_by",
        "an answer read again, as `by_head`",
    ),
    (
        "luminus_elaborator/src/unify.rs Hypotheses defined_under",
        "an answer read again, as `by_head`",
    ),
    (
        "luminus_elaborator/src/loops.rs Dependents of",
        "an answer read again: the locals whose types name a local, read off the mentions as written, which no refinement gives; read while its binder stands (`indexed`)",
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
        if let Some((field_name, type_)) = declared.split_once(':') {
            let field_name = field_name
                .trim()
                .trim_start_matches("pub(crate)")
                .trim_start_matches("pub")
                .trim();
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
fn every_table_of_the_elaborator_is_listed() {
    let mut found = Vec::new();
    for file in sources() {
        let name = name_of(&file);
        if !name.starts_with("luminus_elaborator/src/") {
            continue;
        }
        let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
        for (owner, opening) in [
            ("Elaboration", "pub(crate) struct Elaboration<'s>"),
            ("OfStatement", "pub(crate) struct OfStatement<'s>"),
            ("Scoped", "pub(crate) struct Scoped<'s>"),
            ("Logs", "logs! "),
            ("Hypotheses", "pub(crate) struct Hypotheses"),
            ("Dependents", "pub(crate) struct Dependents"),
        ] {
            if let Some(body) = body_of(&text, opening) {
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

/// Each place that takes an `Arena` apart once it is no longer shared,
/// by the crate, the file and the name the arena is held by, and why it
/// may: what an arena holds was pushed in an order of the steps, and
/// with what trials that failed pushed, so no answer may read it whole.
const ARENAS_TAKEN_APART: &[(&str, &str)] = &[
    (
        "luminus_machine/tests/reference/language.rs errors",
        "the test of the reference reads every root the world was told once the run is over, \
         each matched with the model's whatever its order",
    ),
    (
        "luminus_kernel/src/oracle/conductor.rs walks",
        "the old kernel, run as one rule, gives back the one walk it pushed; it goes \
         with the old kernel",
    ),
    (
        "luminus_cli/tests/oracle/mod.rs lowered",
        "the mutants of the old kernel note whether its search lowered a rank, through \
         the one thing a search that is shared may change; it goes with the old kernel",
    ),
];

#[test]
fn an_arena_is_taken_apart_where_it_is_listed() {
    let mut found = Vec::new();
    for file in every_source() {
        let name = name_in_crates(&file);
        let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
        let mut from = 0;
        while let Some(at) = text[from..].find(".into_values(") {
            let at = from + at;
            from = at + 1;
            let held = text[..at]
                .bytes()
                .rev()
                .take_while(|byte| is_word(*byte))
                .count();
            let held = &text[at - held..at];
            if !held.is_empty() && names_an_arena(&text, held) {
                found.push(format!("{name} {held}"));
            }
        }
    }
    let listed: Vec<String> = ARENAS_TAKEN_APART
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
        "an arena taken apart where it is not listed: {unlisted:#?}\nlisted and not found: \
         {gone:#?}"
    );
}

/// Whether `text` holds `name` as an arena: a field, a binding or a
/// parameter of a type that names `Arena`, or a binding made by
/// `Arena::new`.
fn names_an_arena(text: &str, name: &str) -> bool {
    let bytes = text.as_bytes();
    let mut from = 0;
    while let Some(at) = text[from..].find(name) {
        let at = from + at;
        from = at + 1;
        let end = at + name.len();
        if (at > 0 && is_word(bytes[at - 1])) || bytes.get(end).is_some_and(|byte| is_word(*byte)) {
            continue;
        }
        let rest = text[end..].trim_start();
        let declared = if let Some(type_) = rest.strip_prefix(':') {
            type_.split([',', ')', ';', '=', '{']).next()
        } else if let Some(value) = rest.strip_prefix('=') {
            value.split(';').next()
        } else {
            None
        };
        if declared.is_some_and(|declared| {
            declared
                .split(|character: char| !is_word(character as u8))
                .any(|word| word == "Arena")
        }) {
            return true;
        }
    }
    false
}

/// The crates whose code runs as rules: the checker, and the crates rules
/// are written with.
const RULE_CRATES: &[&str] = &["luminus_checker", "luminus_rules", "luminus_rule"];

/// Each file of `RULE_CRATES` that holds state of the process or of a
/// thread, by the crate and the file, and what it stands on. A rule
/// that read or wrote such state could answer by the order of the steps
/// or the thread it ran on, which no test of one order sees.
const GLOBAL_STATE: &[(&str, &str)] = &[
    (
        "luminus_checker/src/waiting.rs",
        "the answers the runs of computations of a thread read, each run's from where its \
         state says: a run owns their top while it works and leaves them as it found them, and \
         keeps its own in its state where it waits",
    ),
    (
        "luminus_rules/src/driving.rs",
        "the counts of the runs of a thread, what they did, read for the measure's line of a \
         block once it is checked: no rule reads it",
    ),
    (
        "luminus_rules/src/runs.rs",
        "the stacks and the state of the runs of a thread: a run owns their top while it works \
         and leaves them as it found them, so nothing on them outlives a step of a rule; and \
         the bytes their regions hold, read for the measure: no rule reads it",
    ),
    (
        "luminus_checker/src/measure.rs",
        "the crossings to grown stacks over the process, read for the measure's line of a \
         block once it is checked: no rule reads it",
    ),
    (
        "luminus_rules/src/datum.rs",
        "whether the engine of a thread writes its trace, set only around the trace's writing, \
         where a hole is written with its number: no rule runs there, so none reads it",
    ),
];

/// What in `text` holds state of the process or of a thread: a `static`
/// item, a `thread_local!`, an atomic or a lock, each by its name.
fn global_state(text: &str) -> Vec<&'static str> {
    const LOCKS: &[&str] = &[
        "Mutex",
        "RwLock",
        "ReentrantLock",
        "Condvar",
        "Barrier",
        "OnceLock",
        "LazyLock",
    ];
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        if !is_word(bytes[at]) || (at > 0 && is_word(bytes[at - 1])) {
            at += 1;
            continue;
        }
        let end = at
            + bytes[at..]
                .iter()
                .take_while(|byte| is_word(**byte))
                .count();
        let word = &text[at..end];
        let what = if word == "static" && (at == 0 || bytes[at - 1] != b'\'') {
            Some("a static")
        } else if word == "thread_local" {
            Some("a thread_local!")
        } else if (word.len() > "Atomic".len()
            && word.starts_with("Atomic")
            && !bytes[at + "Atomic".len()].is_ascii_lowercase())
            || (word == "atomic" && text[..at].ends_with("::"))
        {
            Some("an atomic")
        } else if LOCKS.contains(&word) || (word == "Once" && text[..at].ends_with("sync::")) {
            Some("a lock")
        } else {
            None
        };
        if let Some(what) = what
            && !found.contains(&what)
        {
            found.push(what);
        }
        at = end;
    }
    found
}

#[test]
fn the_rules_hold_no_global_state_but_where_it_is_listed() {
    let mut found = Vec::new();
    for file in sources() {
        let name = name_of(&file);
        if !RULE_CRATES
            .iter()
            .any(|crate_| name.starts_with(&format!("{crate_}/")))
        {
            continue;
        }
        let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
        let what = global_state(&text);
        if !what.is_empty() {
            found.push((name, what));
        }
    }
    let listed: Vec<&str> = GLOBAL_STATE.iter().map(|(file, _)| *file).collect();
    let unlisted: Vec<&(String, Vec<&str>)> = found
        .iter()
        .filter(|(file, _)| !listed.contains(&file.as_str()))
        .collect();
    let gone: Vec<&&str> = listed
        .iter()
        .filter(|file| !found.iter().any(|(found, _)| found == **file))
        .collect();
    assert!(
        unlisted.is_empty() && gone.is_empty(),
        "global state in the rules where it is not listed: {unlisted:#?}\nlisted and not \
         found: {gone:#?}"
    );
}

/// What in `text` keeps a value alive past its owner without the
/// region of a run: a leak (`Box::leak`, `Vec::leak`, `String::leak`), a
/// value forgotten, or a drop withheld. A `&'static` made so is `Copy`
/// and crosses an `.await` beside the region; the rules write none.
fn kept_past_its_owner(text: &str) -> Vec<&'static str> {
    let mut found = Vec::new();
    for (word, what) in [
        ("leak", "a leak"),
        ("forget", "a value forgotten"),
        ("ManuallyDrop", "a drop withheld"),
    ] {
        let bytes = text.as_bytes();
        let mut from = 0;
        while let Some(at) = text[from..].find(word).map(|at| at + from) {
            let end = at + word.len();
            let alone = (at == 0 || !is_word(bytes[at - 1]))
                && (end == bytes.len() || !is_word(bytes[end]));
            if alone && !found.contains(&what) {
                found.push(what);
            }
            from = end;
        }
    }
    found
}

#[test]
fn the_rules_keep_nothing_past_its_owner() {
    let mut found = Vec::new();
    for file in sources() {
        let name = name_of(&file);
        if !RULE_CRATES
            .iter()
            .any(|crate_| name.starts_with(&format!("{crate_}/")))
        {
            continue;
        }
        let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
        let what = kept_past_its_owner(&text);
        if !what.is_empty() {
            found.push((name, what));
        }
    }
    assert!(
        found.is_empty(),
        "values kept past their owner in the rules: {found:#?}"
    );
    assert_eq!(
        kept_past_its_owner("let all: &'static [u32] = Box::leak(items.into_boxed_slice());"),
        vec!["a leak"]
    );
    assert_eq!(
        kept_past_its_owner("std::mem::forget(items);"),
        vec!["a value forgotten"]
    );
    assert!(kept_past_its_owner("let leaky = leakage;").is_empty());
}

#[test]
fn global_state_is_told_by_its_name() {
    for (text, what) in [
        ("static MADE: Vec<u32> = Vec::new();", vec!["a static"]),
        ("fn f() -> &'static str { \"\" }", vec![]),
        ("static mut COUNT: u64 = 0;", vec!["a static"]),
        (
            "thread_local! { static DRAW: u64 = 0; }",
            vec!["a thread_local!", "a static"],
        ),
        ("let count = AtomicU64::new(0);", vec!["an atomic"]),
        ("use std::sync::atomic::Ordering;", vec!["an atomic"]),
        ("Instruction::Atomic => 1, Atomically", vec![]),
        ("let made = Mutex::new(0); OnceLock::new()", vec!["a lock"]),
        ("Once<A>; std::sync::Once::new()", vec!["a lock"]),
    ] {
        assert_eq!(global_state(&strip(text)), what, "{text}");
    }
}

/// Each file that may write `unsafe`, by the crate and the file, and
/// what it stands on. Every crate denies `unsafe_code`; a file allows
/// it. So the types that change behind a shared reference are those the
/// shareable module makes, and a rule's world, which the machine asks to
/// be `Shareable`, holds only what does not change, the stores that only
/// grow (`Arena`, `Interned`, `Kept`) and the memos of pure functions
/// (`Filled`).
const UNSAFE_CODE: &[(&str, &str)] = &[
    (
        "luminus_cli/tests/measure/counting.rs",
        "the allocator of the test binary, the system's with a count of the bytes it holds",
    ),
    (
        "luminus_structures/src/shareable.rs",
        "the stores and memos rules share, and the auto trait that keeps out the rest",
    ),
    (
        "luminus_structures/src/shareable/kept.rs",
        "what a rule keeps of its own, in chunks that are written once",
    ),
    (
        "luminus_structures/src/stack.rs",
        "a recursion that goes on to a stack of its own",
    ),
    (
        "luminus_rules/src/runs.rs",
        "the stacks of the runs, with `runs/region.rs` and `runs/frozen.rs`: coroutines kept as \
         bytes, each read as the type its header was written for, and what they freeze in \
         chunks that never move, given back where a call whose result holds no borrow ends",
    ),
];

#[test]
fn unsafe_code_is_allowed_where_it_is_listed() {
    let crates = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let workspace =
        std::fs::read_to_string(crates.join("../Cargo.toml")).expect("the workspace is read");
    assert!(
        workspace.contains("unsafe_code = \"deny\""),
        "the workspace denies unsafe code"
    );
    let mut found = Vec::new();
    for entry in std::fs::read_dir(&crates)
        .expect("the crates are read")
        .flatten()
    {
        let Ok(manifest) = std::fs::read_to_string(entry.path().join("Cargo.toml")) else {
            continue;
        };
        let lints = manifest
            .split_once("[lints]")
            .map(|(_, lints)| lints.split('[').next().unwrap_or_default());
        if !lints.is_some_and(|lints| lints.contains("workspace = true")) {
            found.push(format!(
                "{} reads no lints of the workspace",
                entry.path().display()
            ));
        }
    }
    for file in every_source() {
        let text = strip(&std::fs::read_to_string(&file).expect("a source is read"));
        let allows = ["allow", "expect", "warn"].iter().any(|level| {
            text.split(&format!("{level}(")).skip(1).any(|after| {
                after
                    .split(')')
                    .next()
                    .is_some_and(|lints| lints.split(',').any(|lint| lint.trim() == "unsafe_code"))
            })
        });
        if allows {
            found.push(name_in_crates(&file));
        }
    }
    let listed: Vec<String> = UNSAFE_CODE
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
        "unsafe code allowed where it is not listed: {unlisted:#?}\nlisted and not found: \
         {gone:#?}"
    );
}

/// The `.rs` files of every crate, its sources, tests, examples and
/// benchmarks, in order.
fn every_source() -> Vec<PathBuf> {
    let crates = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut files = Vec::new();
    let mut crate_folders: Vec<PathBuf> = std::fs::read_dir(&crates)
        .expect("the crates are read")
        .flatten()
        .map(|entry| entry.path())
        .filter(|path| path.is_dir())
        .collect();
    crate_folders.sort();
    for folder in crate_folders {
        for part in ["src", "tests", "examples", "benches"] {
            if folder.join(part).is_dir() {
                collect(&folder.join(part), &mut files);
            }
        }
    }
    files.sort();
    files
}

/// A file by its crate and its path in the crate:
/// `luminus_cli/tests/oracle/mod.rs`.
fn name_in_crates(file: &Path) -> String {
    let crates = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    file.strip_prefix(&crates)
        .expect("a source is under the crates")
        .to_string_lossy()
        .into_owned()
}

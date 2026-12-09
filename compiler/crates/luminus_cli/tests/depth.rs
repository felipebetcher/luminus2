//! Programs whose depth is their point, written by a loop and checked
//! through the library: what a program computes or writes at any depth
//! is accepted, since evaluation keeps its stack in the heap and every
//! other walk grows the stack it nests on (`luminus_rules`, `Limits`).
//!
//! - a chain of definitions that each compute on the one before;
//! - a function that calls itself and reads each answer, in a proof by
//!   computation of more than a hundred thousand calls;
//! - a list written as nested constructors and compared with another;
//! - a call nested in its own argument;
//! - a value nested through its first field, compared with another;
//! - a level read under a chain of mentions as long as a chain of
//!   definitions;
//! - two values that each wait through a spine of `match`es, compared,
//!   over a variable and over a call a rule of computation is on;
//! - a rule of computation whose left side nests as deep, read for the
//!   order that shows it ends;
//! - a chain of `retype`s, each pair one by a rule with a condition,
//!   proved by decided equality in as many instances as the chain has
//!   links, at a length and at twice it;
//! - a chain of calls with a rule at every pair, proved with as many
//!   instances as the pairs and one equation told the arithmetic;
//! - a fact of two tokens among many, and a fact of one, each stated
//!   of the tokens whose terms the hole reads, at a number of tokens and
//!   at twice it, under one budget;
//! - the pairs of numbers the closure asks the arithmetic of, each asked
//!   of the one problem of the question, at a number of calls and at
//!   twice it, within steps that grow as the pairs do;
//! - a chain of facts over as many atoms, each found among the atoms of
//!   its key and compared with none, at a number of atoms and at twice
//!   it, within steps that grow as the atoms do;
//! - as many guarded facts the goal does not read, each split on once,
//!   at a number of them and at twice it, within operations that grow
//!   as they do;
//! - a block of the heap allocated and freed at a count written as a
//!   number, at four cells and at 2^32, within the same steps;
//! - the sizes of two arrays of a type of a count computed to a number,
//!   compared, at four cells and at 2^16, within the same steps;
//! - the lengths of the halves of a repeat of a count computed to a
//!   number, at four copies and at 2^16, within the same steps;
//! - the halves of a block of a count computed to a number, each given
//!   where its cells are written as a repeat, at four cells and at 2^16,
//!   within the same steps;
//! - two definitions of one cycle, one under a larger budget that grows
//!   the stack and one refused for the stack, the same in either order;
//! - operations on the bits of a `match` that only a rule computes, each
//!   on the one before, read by a `match` and by a proof, within steps
//!   that grow as the operations do.
//!
//! The sizes are what a build that is not optimized checks in seconds;
//! none fits the stack of the thread it starts on. Each is checked again
//! on the smallest stacks, on a thread of the room they are said to have,
//! so a walk that nests with no guard overflows it.

use std::fmt::Write;

mod runner;

use luminus_cli::Sources;
use luminus_rules::{Limits, Stacks, Tuning};
use luminus_structures::Map;

const TYPES: &str = "
Bool = type { No, Yes };
Natural = type { Zero, Successor(predecessor: Self) };
List = type { Nil, Prepend(head: Bool, tail: Self) };
Tsil = type { Lin, Snoc(front: Self, last: Bool) };

not = function (b: Bool) -> Bool {
    match b {
        .No { .Yes }
        .Yes { .No }
    }
};
";

/// Checks a program of one file over the library, as the programs of
/// `tests/` are (`runner::base`), and says how many diagnostics it has.
fn diagnostics(name: &str, text: &str) -> usize {
    diagnostics_within(name, text, Limits::default())
}

/// The same, within the budgets of `limits`.
fn diagnostics_within(name: &str, text: &str, limits: Limits) -> usize {
    let folder = std::env::temp_dir().join(format!("luminus-depth-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).expect("a folder for the test");
    let main = folder.join("main.lus");
    std::fs::write(&main, text).expect("a file is written");
    let roots = vec![(runner::LIBRARY.to_owned(), runner::library())];
    let sources = Sources::load(&roots, &[main], &Map::default(), runner::TARGET, 4)
        .expect("the files are read");
    let report = runner::base(limits).check(&sources);
    // Again on the smallest stacks, on a thread of the room they are said
    // to have: a walk that nests with no guard overflows it.
    let limits = Limits {
        tuning: Tuning {
            stacks: Stacks::SMALLEST,
            ..limits.tuning
        },
        ..limits
    };
    let small = std::thread::scope(|scope| {
        std::thread::Builder::new()
            .name(name.to_owned())
            .stack_size(Stacks::SMALLEST.room)
            .spawn_scoped(scope, || runner::base(limits).check(&sources))
            .expect("a thread starts")
            .join()
            .expect("the check does not panic")
    });
    let _ = std::fs::remove_dir_all(&folder);
    assert_eq!(
        small.diagnostics().len(),
        report.diagnostics().len(),
        "the smallest stacks change the report"
    );
    report.diagnostics().len() + report.not_checked().len()
}

#[test]
fn a_chain_of_definitions_that_each_compute_is_compared() {
    const LENGTH: usize = 50_000;
    let mut text = String::from(TYPES);
    text.push_str("link_0: Bool = .No;\n");
    for link in 1..=LENGTH {
        writeln!(text, "link_{link}: Bool = not(link_{});", link - 1).unwrap();
    }
    writeln!(text, "end: Equal(link_{LENGTH}, .No) = .Reflexivity;").unwrap();
    assert_eq!(diagnostics("chain", &text), 0);
}

#[test]
fn a_function_that_calls_itself_is_run_in_a_proof() {
    let mut text = String::from(TYPES);
    text.push_str(
        "
double = function (n: Natural) -> Natural {
    match n {
        .Zero { .Zero }
        .Successor(p) { .Successor(.Successor(self(p))) }
    }
};

is_even = function (n: Natural) -> Bool {
    match n {
        .Zero { .Yes }
        .Successor(p) { not(self(p)) }
    }
};
",
    );
    // Two to the seventeenth, by seventeen doublings.
    text.push_str("large: Natural = ");
    text.push_str(&"double(".repeat(17));
    text.push_str(".Successor(.Zero)");
    text.push_str(&")".repeat(17));
    text.push_str(";\nproved: Equal(is_even(large), .Yes) = .Reflexivity;\n");
    assert_eq!(diagnostics("recursion", &text), 0);
}

#[test]
fn a_list_written_as_nested_constructors_is_compared_with_another() {
    const LENGTH: usize = 50_000;
    let mut text = String::from(TYPES);
    for name in ["left", "right"] {
        write!(text, "{name}: List = ").unwrap();
        text.push_str(&".Prepend(.Yes, ".repeat(LENGTH));
        text.push_str(".Nil");
        text.push_str(&")".repeat(LENGTH));
        text.push_str(";\n");
    }
    text.push_str("same: Equal(left, right) = .Reflexivity;\n");
    assert_eq!(diagnostics("list", &text), 0);
}

#[test]
fn a_call_nested_in_its_own_argument_is_computed() {
    const DEPTH: usize = 50_000;
    let mut text = String::from(TYPES);
    text.push_str("deep: Bool = ");
    text.push_str(&"not(".repeat(DEPTH));
    text.push_str(".No");
    text.push_str(&")".repeat(DEPTH));
    text.push_str(";\nproved: Equal(deep, .No) = .Reflexivity;\n");
    assert_eq!(diagnostics("argument", &text), 0);
}

#[test]
fn a_value_nested_through_its_first_field_is_compared_with_another() {
    const DEPTH: usize = 100_000;
    let mut text = String::from(TYPES);
    for name in ["left", "right"] {
        write!(text, "{name}: Tsil = ").unwrap();
        text.push_str(&".Snoc(".repeat(DEPTH));
        text.push_str(".Lin");
        text.push_str(&", .Yes)".repeat(DEPTH));
        text.push_str(";\n");
    }
    text.push_str("same: Equal(left, right) = .Reflexivity;\n");
    assert_eq!(diagnostics("first-field", &text), 0);
}

#[test]
fn a_level_is_read_under_as_many_mentions_as_a_chain_has() {
    // Each definition mentions the one before, so a sort of the first is
    // read, from the last, at a path of as many sites as the chain.
    const LENGTH: usize = 200;
    let mut text = String::from("Carrier = type { (carrier: Type) };\nC0 = Carrier;\n");
    for link in 1..LENGTH {
        writeln!(text, "C{link} = C{};", link - 1).unwrap();
    }
    let last = LENGTH - 1;
    writeln!(text, "small: C{last} = .(carrier = Carrier);").unwrap();
    text.push_str("F0 = function (T: Type) -> Type { T };\n");
    for link in 1..LENGTH {
        writeln!(
            text,
            "F{link} = function (T: Type) -> Type {{ F{}(T) }};",
            link - 1
        )
        .unwrap();
    }
    writeln!(text, "through: F{last}(F{last}(Type)) = Carrier;").unwrap();
    assert_eq!(diagnostics("levels", &text), 0);
}

#[test]
fn two_values_that_wait_through_deep_spines_are_compared() {
    // `not` of `not` of ... of a call that opens, on a variable: each
    // side comes to a `match` on a `match`, as deep as it is written,
    // over the variable. The two are compared level by level, and each
    // level is opened and found to wait once.
    const DEPTH: usize = 20_000;
    let mut text = String::from(TYPES);
    text.push_str("identity = function (b: Bool) -> Bool { b };\n");
    text.push_str("same = function (x: Bool) -> Equal(");
    for inner in ["identity(x)", "identity(identity(x))"] {
        text.push_str(&"not(".repeat(DEPTH));
        text.push_str(inner);
        text.push_str(&")".repeat(DEPTH));
        text.push_str(if inner == "identity(x)" { ", " } else { "" });
    }
    text.push_str(") { .Reflexivity };\n");
    assert_eq!(diagnostics("spines", &text), 0);
}

#[test]
fn two_values_that_wait_through_deep_spines_on_a_call_a_rule_is_on_are_compared() {
    // As above, over a call of a member that a rule of computation is on
    // and does not read: each level is found to wait once, and the rule
    // is asked of each spine once, not of each level.
    const DEPTH: usize = 20_000;
    let mut text = String::from(TYPES);
    text.push_str(
        "identity = function (b: Bool) -> Bool { b };
external opaque: function (b: Bool) -> Bool;
external opaque_yes: Equal(opaque(.Yes), .No);
opaque_rule = function () -> Computes(opaque(.Yes), .No) { opaque_yes };
",
    );
    text.push_str("same = function (x: Bool) -> Equal(");
    for inner in ["opaque(x)", "opaque(identity(x))"] {
        text.push_str(&"not(".repeat(DEPTH));
        text.push_str(inner);
        text.push_str(&")".repeat(DEPTH));
        text.push_str(if inner == "opaque(x)" { ", " } else { "" });
    }
    text.push_str(") { .Reflexivity };\n");
    assert_eq!(diagnostics("ruled-spines", &text), 0);
}

#[test]
fn a_rule_whose_left_side_nests_deep_is_read_for_its_order() {
    // The left side is `strip` of a value nested ten thousand deep, the
    // right side `strip` of what it nests: below it in the order, and
    // what the definition computes it to.
    const DEPTH: usize = 10_000;
    let mut nested = ".Node(".repeat(DEPTH);
    nested.push('w');
    nested.push_str(&")".repeat(DEPTH));
    let text = format!(
        "
Wrap = type {{ Leaf, Node(inner: Self) }};
strip = function (w: Wrap) -> Wrap {{
    match w {{
        .Leaf {{ .Leaf }}
        .Node(inner) {{ self(inner) }}
    }}
}};
external proved: function (w: Wrap) -> Equal(strip({nested}), strip(w));
rule = function (w: Wrap) -> Computes(strip({nested}), strip(w)) {{ proved(w) }};
"
    );
    assert_eq!(diagnostics("rule", &text), 0);
}

#[test]
fn a_chain_of_retypes_takes_an_instance_a_link() {
    // `bytes_of` and `value_at` are each a `retype`, and `retype_retype`
    // makes two in a row one where the last is no larger. Matched modulo
    // the classes of the closure, each instance is tried once for its
    // rule and the classes it binds: `length - 1` instances. Each counts
    // as a merge, so a budget of merges twice the length refuses any
    // matching that grows with the ways the chain can be rewritten, as
    // a matching of values written in place did (281 instances at a
    // length of 4, 15385 at 6).
    for length in [16, 32] {
        let mut chain = String::from("where");
        for link in 0..length {
            chain = match link % 2 {
                0 => format!("bytes_of(at = {chain})"),
                _ => format!("value_at(T = u64, raw = {chain})"),
            };
        }
        let text = format!(
            "(Pointer) = std.memory;\n(value_at, bytes_of) = std.bytes;\n\
             chain = function (where: Pointer(u64)) -> Equal({chain}, where) {{ _ }};\n"
        );
        // No split is asked: an instance charged as a split of cases,
        // as before the closure read them, is refused at any length.
        let limits = Limits {
            merges: 2 * length,
            splits: 0,
            ..Limits::default()
        };
        assert_eq!(diagnostics_within("retypes", &text, limits), 0, "{length}");
    }
}

#[test]
fn a_chain_with_a_rule_at_every_pair_shares_one_equation_with_the_arithmetic() {
    // `f(j, f(k, x))` is `f(j, x)` for `j <= k`, a rule with a condition,
    // so every pair of the chain is one. The closure the arithmetic's
    // rules are matched in saturates at a call `f(j, ...)` for each pair:
    // `n (n - 1) / 2` instances, each one merge, its condition one
    // question with no operation. The C(n, 3) matches whose right side
    // the closure holds already ask nothing, and the arithmetic is told
    // only that its two atoms are one: no operation grows with the
    // chain. So a budget of merges that grows as the pairs do, and one
    // of operations that does not grow, refuse an instance made for
    // each match, one made twice in a round, and the instances handed to
    // the arithmetic as hypotheses (36847 operations at a length of 16).
    for length in [16_u64, 32] {
        let mut chain = String::from("x");
        for link in (1..=length).rev() {
            chain = format!("f({link}, {chain})");
        }
        let text = format!(
            "external f: function (j: Natural, x: Natural) -> Natural;\n\
             external f_f_proved: function (j: Natural, k: Natural, x: Natural, le: j <= k) \
             -> Equal(f(j, f(k, x)), f(j, x));\n\
             f_f = function (j: Natural, k: Natural, x: Natural, le: j <= k) \
             -> Computes(f(j, f(k, x)), f(j, x)) {{ f_f_proved(j, k, x, le) }};\n\
             chain = function (x: Natural) -> Equal({chain}, f(1, x)) {{ _ }};\n"
        );
        let limits = Limits {
            merges: length * length,
            operations: 256,
            splits: 0,
            ..Limits::default()
        };
        assert_eq!(diagnostics_within("pairs", &text, limits), 0, "{length}");
    }
}

#[test]
fn a_stack_one_definition_grew_is_not_spent_by_the_next() {
    // `deep` and `shallow` are one cycle, so one check spends its budgets
    // on each in turn. Each nests as deep; `deep` may grow the stack 256
    // times as far. Stacks are kept from one definition to the next, but
    // the bound counts only those in use, so `shallow` is refused in
    // either order and `deep` never is.
    const DEPTH: usize = 3_000;
    let nested = format!("{}.Zero{}", ".Successor(".repeat(DEPTH), ")".repeat(DEPTH));
    let deep = format!(
        "#[budget(256)]\ndeep = function (n: Count) -> Count \
         {{ match n {{ .Zero {{ {nested} }} .Successor(m) {{ shallow(m) }} }} }};\n"
    );
    let shallow = format!(
        "shallow = function (n: Count) -> Count \
         {{ match n {{ .Zero {{ {nested} }} .Successor(m) {{ deep(m) }} }} }};\n"
    );
    let count = "Count = type { Zero, Successor(predecessor: Self) };\n";
    let limits = Limits {
        stack: 1 << 20,
        ..Limits::default()
    };
    for (name, text) in [
        (
            "deep-first",
            format!("{count}shallow: function (n: Count) -> Count;\n{deep}{shallow}"),
        ),
        (
            "shallow-first",
            format!("{count}deep: function (n: Count) -> Count;\n{shallow}{deep}"),
        ),
    ] {
        let folder =
            std::env::temp_dir().join(format!("luminus-depth-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(&folder).expect("a folder for the test");
        let main = folder.join("main.lus");
        std::fs::write(&main, &text).expect("a file is written");
        let roots = vec![(runner::LIBRARY.to_owned(), runner::library())];
        let sources = Sources::load(&roots, &[main], &Map::default(), runner::TARGET, 4)
            .expect("the files are read");
        let report = runner::base(limits).check(&sources);
        let _ = std::fs::remove_dir_all(&folder);
        let shallow_at = text.find("shallow =").expect("`shallow` is defined") as u32;
        let deep_at = text.find("deep =").expect("`deep` is defined") as u32;
        let refused: Vec<(u16, &str)> = report
            .diagnostics()
            .iter()
            .map(|diagnostic| {
                let start = diagnostic.place.start;
                let definition = [("deep", deep_at), ("shallow", shallow_at)]
                    .into_iter()
                    .filter(|(_, at)| *at <= start)
                    .max_by_key(|(_, at)| *at)
                    .map_or("neither", |(name, _)| name);
                (diagnostic.code.number(), definition)
            })
            .collect();
        assert_eq!(refused, [(9002, "shallow")], "{name}");
    }
}

/// A function over `count` accesses, each at its own address, whole or
/// at a part of its own, that gives them back with `fact`, a hole.
fn accesses_and(count: usize, whole: bool, fact: &str) -> String {
    let mut binders = String::new();
    let mut back = String::new();
    let mut given = String::new();
    for at in 0..count {
        let part = if whole {
            String::new()
        } else {
            write!(binders, "p{at}: Part, ").expect("a string is written");
            format!(", part = p{at}")
        };
        write!(
            binders,
            "a{at}: Pointer(u64), h{at}: Access(a{at}, 0{part}), "
        )
        .expect("a string is written");
        write!(back, "h{at}: Access(a{at}, 0{part}), ").expect("a string is written");
        write!(given, "h{at} = h{at}, ").expect("a string is written");
    }
    format!(
        "(Pointer, Access, Part) = std.memory;\n\
         facts = function ({binders}) -> ({back}fact: {fact}) {{ ({given}fact = _) }};\n"
    )
}

#[test]
fn a_fact_of_tokens_costs_the_tokens_its_hole_reads() {
    // The facts are found by the terms a hole reads, one lookup each in
    // the index of the scope (`luminus_checker_theories`, `token_facts.rs`):
    // `apart` of the two whole accesses whose addresses the closure holds
    // equal, `bounded` of the one whose part the arithmetic reads. Each
    // fact tried counts as a merge of the closure, so a budget of merges
    // that does not grow with the tokens refuses a fact tried for every
    // pair in scope, and a budget of operations that does not grow
    // refuses a fact stated for every access.
    for count in [16, 32] {
        let limits = Limits {
            merges: 64,
            operations: 1024,
            splits: 0,
            ..Limits::default()
        };
        let apart = accesses_and(count, true, "Not(Equal(a0, a1))");
        assert_eq!(diagnostics_within("apart", &apart, limits), 0, "{count}");
        let bounded = accesses_and(count, false, "p0 <= 1");
        assert_eq!(
            diagnostics_within("bounded", &bounded, limits),
            0,
            "{count}"
        );
    }
}

#[test]
fn the_pairs_the_closure_asks_are_asked_of_one_problem() {
    // `g(a_i)` and `g(a_j)` would be one where `a_i` and `a_j` are, so
    // the closure asks the arithmetic of each pair of the `a`s, and of
    // each again where they are not one (`luminus_checker_theories`,
    // `equality/exchange.rs`, `exchanged`). Each is asked of the one problem the
    // question holds, read once (`held.rs`): a solution of it tells the
    // pairs apart, and a pair it does not is searched over that problem.
    // So the steps grow as the pairs do, `n^2`: 14,000 at 8 calls and
    // 47,000 at 16. A pair asked as a question of its own reads every
    // hypothesis again, `n^3`, past a million steps at 16. The goal does
    // not follow, and that is said.
    for count in [8_u64, 16] {
        let binders: Vec<String> = (0..count)
            .map(|at| format!("a{at}: Natural"))
            .chain((0..count).map(|at| format!("b{at}: Natural")))
            .chain((0..count).map(|at| format!("e{at}: Equal(g(a{at}), b{at})")))
            .chain((1..count).map(|at| format!("l{at}: a{} < a{at}", at - 1)))
            .collect();
        let text = format!(
            "external g: function (x: Natural) -> Natural;\n\
             pairs = function ({}) -> Equal(b0, b{}) {{ _ }};\n",
            binders.join(", "),
            count - 1
        );
        let limits = Limits {
            steps: 400 * count * count,
            ..Limits::default()
        };
        assert_eq!(diagnostics_within("pairs", &text, limits), 1, "{count}");
    }
}

#[test]
fn the_atoms_of_a_problem_are_found_by_their_keys() {
    // `g(a_i)` and `g(a_j)` are two atoms whose keys differ, the call at
    // two variables (`luminus_rules_conversion`, `atom_keys.rs`), so each new
    // atom is compared by conversion with none: the steps grow as the
    // atoms do, under 80,000 at 64 and 120,000 at 128. Compared with every
    // atom of its sort before it, in each reading of the hypotheses, the
    // atoms cost `n^2`, past 168,000 steps at 128.
    for count in [64_u64, 128] {
        let binders: Vec<String> = (0..count)
            .map(|at| format!("a{at}: Natural"))
            .chain((1..count).map(|at| format!("l{at}: g(a{}) < g(a{at})", at - 1)))
            .collect();
        let text = format!(
            "external g: function (x: Natural) -> Natural;\n\
             atoms = function ({}) -> g(a0) < g(a{}) {{ _ }};\n",
            binders.join(", "),
            count - 1
        );
        let limits = Limits {
            steps: 1_000 * count + 40_000,
            ..Limits::default()
        };
        assert_eq!(diagnostics_within("atoms", &text, limits), 0, "{count}");
    }
}

#[test]
fn a_block_of_a_count_written_as_a_number_costs_what_four_cells_do() {
    // The access `allocate_array` gives holds `[.Uninitialized; count]`,
    // and `deallocate_array` asks it so: the two repeats are compared as
    // written, and their counts are two literals of one number, which
    // are one by their words (`luminus_rules_conversion`,
    // `literals.rs`, `literals_alike`). Compared by node, the two calls
    // of `replicate` were opened and their cells compared one at a time,
    // between 60 and 240 steps a cell: past the steps here at 2^32 cells.
    for count in [4_u64, 1 << 32] {
        let text = format!(
            "memory = std.memory;\n\
             (Effects, Exited, exit, open_heap, close_heap) = std.effects;\n\
             main = function (effects: Effects(.Nil)) -> Exited {{\n\
                 open_heap();\n\
                 .Some(value = (at = block)) = memory.allocate_array(T = u64, count = {count}).made else {{\n\
                     .None {{ exit(status = 1) }}\n\
                 }};\n\
                 memory.deallocate_array(at = block);\n\
                 close_heap();\n\
                 exit(status = 0)\n\
             }};\n"
        );
        let limits = Limits {
            steps: 100_000,
            ..Limits::default()
        };
        assert_eq!(diagnostics_within("block", &text, limits), 0, "{count}");
    }
}

#[test]
fn a_product_by_a_count_computed_to_a_number_costs_what_four_do() {
    // The size of `Array(Link(count), count)` is `count` times the size of
    // a `Link(count)`, whose layout only a rule computes, so evaluation
    // leaves it waiting (`luminus_values`, `numbers.rs`,
    // `waits_past_a_unit`). The call waits whole on it, and is computed in
    // one step where a rule opens it. Opened by its definition, it was a
    // sum of the size and of the product one fewer time, which each
    // reading that opened the size took again, a unit of `count` at a
    // time: past the steps here at 2^16.
    for count in [4_u64, 1 << 16] {
        let text = format!(
            "memory = std.memory;\n\
             (Effects, Exited, exit) = std.effects;\n\
             Link = function (n: u64) -> Type {{ (to: u64, to_ok: to < n) }};\n\
             main = function (effects: Effects(.Nil)) -> Exited {{\n\
                 inputs: Array(u64, 2) = [{count}, 3];\n\
                 count = inputs[0];\n\
                 same: memory.size(Array(Link(count), 2 * count)) == memory.size(Array(Link(count), count)) + memory.size(Array(Link(count), count)) = .Reflexivity;\n\
                 fits: memory.size(Array(Link(count), count)) <= memory.size(Array(Link(count), 2 * count)) = _;\n\
                 exit(status = 0)\n\
             }};\n"
        );
        let limits = Limits {
            steps: 100_000,
            ..Limits::default()
        };
        assert_eq!(diagnostics_within("sizes", &text, limits), 0, "{count}");
    }
}

#[test]
fn cuts_of_a_repeat_cost_what_cuts_of_four_do() {
    // The halves of a repeat of `2 * count` copies, and the length of
    // each, at a count computed to a number. A `take`, a `drop` and a
    // `length` of a repeat at closed counts are each read by the count in
    // one step, the count opened first and a cut of a cut stepped first
    // (`luminus_values`, `lists.rs`). Opened by their definitions, they
    // took a copy at a time: past the steps here at 2^16.
    for count in [4_u64, 1 << 16] {
        let text = format!(
            "(Effects, Exited, exit) = std.effects;\n\
             main = function (effects: Effects(.Nil)) -> Exited {{\n\
                 inputs: Array(u64, 2) = [{count}, 3];\n\
                 read = inputs[0];\n\
                 count = natural(read);\n\
                 whole = replicate(T = u64, 2 * count, 0);\n\
                 low: length(take(count, whole)) == count = .Reflexivity;\n\
                 high: length(drop(count, whole)) == count = .Reflexivity;\n\
                 inner: length(take(count, drop(count, whole))) == count = .Reflexivity;\n\
                 exit(status = 0)\n\
             }};\n"
        );
        let limits = Limits {
            steps: 100_000,
            ..Limits::default()
        };
        assert_eq!(diagnostics_within("cuts", &text, limits), 0, "{count}");
    }
}

#[test]
fn halves_of_a_block_cost_what_halves_of_four_do() {
    // A block of `2 * count` cells cut in two by `slice`, each half given
    // to a function whose access writes `[.Uninitialized; count]`, at a
    // count computed to a number. The cells of a half are a cut of the
    // repeat the block was allocated with, and `replicate` at a closed
    // count is the repeat literal, so the two sides are two repeats,
    // compared by their counts and their one item (`luminus_values`,
    // `lists.rs`). As two calls, they were taken to their weak heads a copy
    // at a time: past the steps here at 2^16.
    for count in [4_u64, 1 << 16] {
        let text = format!(
            "memory = std.memory;\n\
             (Pointer, Access) = std.memory;\n\
             (Effects, Exited, exit, open_heap, close_heap) = std.effects;\n\
             fresh = function (count: u64, values: Pointer(Array(u64, count)), access: Access(values, [.Uninitialized; count]) = _)\n\
                 -> (access: Access(values, [.Uninitialized; count])) {{\n\
                 (access)\n\
             }};\n\
             main = function (effects: Effects(.Nil)) -> Exited {{\n\
                 open_heap();\n\
                 inputs: Array(u64, 2) = [{count}, 3];\n\
                 count = inputs[0];\n\
                 size = 2 * count;\n\
                 .Some(value = (at = block)) = memory.allocate_array(T = u64, count = size).made else {{\n\
                     .None {{ exit(status = 1) }}\n\
                 }};\n\
                 (piece = low) = memory.slice(at = block, from = 0, count);\n\
                 (piece = high) = memory.slice(at = block, from = count, count);\n\
                 fresh(count, values = low);\n\
                 fresh(count, values = high);\n\
                 memory.deallocate_array(at = block);\n\
                 close_heap();\n\
                 exit(status = 0)\n\
             }};\n"
        );
        let limits = Limits {
            steps: 100_000,
            ..Limits::default()
        };
        assert_eq!(diagnostics_within("halves", &text, limits), 0, "{count}");
    }
}

#[test]
fn a_split_no_conflict_reads_is_taken_once() {
    // Each `e_i` holds for `c_i < d_i` and for `c_i >= d_i`, so the search
    // splits on the guard of each and finds both sides possible; only `r`
    // and the goal refute. No conflict reads a split on an `e_i`, so its
    // second branch is never taken (`luminus_decision_procedures`, `search.rs`, Back to
    // the split the conflict read): the operations grow as the guards
    // do, under 64 at 16 and 128 at 32. Taken, the branches are `2^n`.
    for count in [16_u64, 32] {
        let mut binders = vec!["x: Natural".to_owned(), "y: Natural".to_owned()];
        for at in 0..count {
            binders.push(format!("c{at}: Natural"));
            binders.push(format!("d{at}: Natural"));
            binders.push(format!(
                "e{at}: truncated_difference(c{at}, d{at}) + truncated_difference(d{at}, c{at}) == 1"
            ));
        }
        binders.push("r: truncated_difference(x, y) == 0".to_owned());
        let text = format!(
            "guards = function ({}) -> x <= y {{ _ }};\n",
            binders.join(", ")
        );
        let limits = Limits {
            operations: 4 * count,
            splits: 0,
            ..Limits::default()
        };
        assert_eq!(diagnostics_within("guards", &text, limits), 0, "{count}");
    }
}

#[test]
fn operations_on_bits_over_a_match_cost_what_each_operation_does() {
    // `x == 4` is a declared function whose type names its value, so the
    // `match` on it waits in evaluation and a rule computes it, at the
    // bottom of the `match`es of `bitwise` that `or` names its value by.
    // Reading it goes past a call whose argument waits, which a
    // refinement may change, and the value the rule computed is kept
    // until one does (`luminus_values`, `Values::keep_computed`). Kept
    // nowhere, `rest`, read twice at each bit, was computed again twice
    // as often at each bit below: past 2^26 steps with two operations.
    // Each operation here costs under 25,000 steps.
    let operand = "match x == 4 { .Yes { 0 } .No { 1 } }";
    let bodies = [
        (
            "or",
            format!("or(a = or(a = {operand}, b = 2).result, b = 4).result"),
        ),
        (
            "or",
            format!("or(a = or(a = or(a = {operand}, b = 2).result, b = 4).result, b = 8).result"),
        ),
        (
            "or",
            format!("or(a = 4, b = or(a = 2, b = {operand}).result).result"),
        ),
        (
            "and",
            format!("and(a = and(a = {operand}, b = 6).result, b = 12).result"),
        ),
        (
            "xor",
            format!("xor(a = xor(a = {operand}, b = 2).result, b = 4).result"),
        ),
    ];
    let limits = Limits {
        steps: 100_000,
        ..Limits::default()
    };
    for (operation, body) in &bodies {
        let wrong = format!("wrong = function (x: u32) -> u64 {{\n    {body}\n}};\n");
        let text = format!(
            "(Effects, puts) = std.effects;\n\
             ({operation}) = std.fixed_integers;\n\
             {wrong}\
             main = function (effects: Effects(.Nil)) -> (effects: Effects(_) = _) {{\n\
                 match wrong(x = 3) == 0 {{ .Yes {{ puts(text = \"none\"); }} .No {{ puts(text = \"some\"); }} }}\n\
             }};\n"
        );
        assert_eq!(diagnostics_within("bits", &text, limits), 0, "{body}");
    }
    // The same body read by a proof, which compares, and not by a `match`.
    let text = format!(
        "(or) = std.fixed_integers;\n\
         wrong = function (x: u32) -> u64 {{\n    {}\n}};\n\
         seven: wrong(x = 3) == 7 = .Reflexivity;\n",
        bodies[0].1
    );
    assert_eq!(diagnostics_within("bits_proof", &text, limits), 0);
}

//! The elaborator through its public interface: the grouping of a file,
//! what a block read of the blocks before it, and the site a value keeps
//! when it is written back.

use std::fmt::Write;

use luminus_elaborator::{
    Below, BlockSource, Elaborated, Header, Names, Program, Roles, blocks, elaborate,
    roles_declared,
};
use luminus_kernel::{Collection, Kernel, Limits, Part, Region, Tuning};
use luminus_structures::Set;
use luminus_syntax::parse;
use luminus_terms::{Declaration, Form, Kind, Kinded, Read, SequenceStatement};

const NATURALS: &str = "
#[role(Natural)] Natural = type { Zero, Successor(predecessor: Self) };
add = function (a: Natural, b: Natural) -> Natural {
    match a { .Zero { b } .Successor(p) { .Successor(self(p, b)) } }
};
two: Natural = .Successor(.Successor(.Zero));
Sized = type (size: Natural) { Make };
four: Sized(.Successor(.Successor(two))) = .Make;
";

/// Elaborates a text, and has the kernel admit every block, on a stack
/// that may not grow: what stands here nests no deeper than the stack
/// of the thread holds.
fn elaborated(text: &str) -> Vec<Elaborated> {
    let limits = Limits {
        stack: 0,
        ..Limits::default()
    };
    elaborated_within(text, limits)
}

/// The blocks of a text. A text that is not long is elaborated twice
/// more, with a collection at every turn of the machine of evaluation
/// and with one at every turn it may run at, and writes the same
/// blocks: no rule holds a value that a collection moves.
fn elaborated_within(text: &str, limits: Limits) -> Vec<Elaborated> {
    let all = elaborated_under(text, limits).0;
    if text.len() < 20_000 {
        let written = |all: &[Elaborated]| -> Vec<_> {
            all.iter()
                .map(|found| {
                    let block = found.block();
                    block.map(|block| (block.structures(), block.sites(), block.members().count()))
                })
                .collect()
        };
        for during in [0, 1] {
            let often = Limits {
                tuning: Tuning {
                    collection: Collection { during, after: 0 },
                    ..Tuning::default()
                },
                ..limits
            };
            assert_eq!(written(&elaborated_under(text, often).0), written(&all));
        }
    }
    all
}

/// The blocks of a text, each admitted by the kernel that comes with
/// them.
fn elaborated_under(text: &str, limits: Limits) -> (Vec<Elaborated>, Kernel) {
    let (all, kernel, _) = elaborated_with_region(text, limits);
    (all, kernel)
}

/// The blocks of a text, the kernel that admitted them, and the region
/// as the check of the last block left it.
fn elaborated_with_region(text: &str, limits: Limits) -> (Vec<Elaborated>, Kernel, Region) {
    let checked = checked(text, limits);
    for found in &checked.0 {
        assert!(
            found.diagnostics.is_empty() && found.stands(),
            "{:?}",
            found.diagnostics
        );
    }
    checked
}

/// The same, whatever is reported of each block.
fn checked(text: &str, limits: Limits) -> (Vec<Elaborated>, Kernel, Region) {
    let tree = parse(text.to_owned()).unwrap();
    assert!(tree.errors().is_empty());
    let statements: Vec<_> = tree.statements().collect();
    // A file that is its own prelude: it declares the roles.
    let mut names = Names::new(Header {
        name: "test".to_owned(),
        height: 0,
        library: true,
        role_module: Some(0),
        bare: Vec::new(),
        below: Below::default(),
        root_module: false,
    });
    let program = Program::of_paths(
        [],
        [],
        Roles::new([(0, "test".to_owned(), roles_declared(&statements))]),
    );
    let mut region = Region::new();
    let mut kernel = Kernel::new(limits);
    let mut all = Vec::new();
    for block in blocks(&statements) {
        let (found, used) = elaborate(
            &statements,
            &block,
            &names,
            &program,
            region,
            limits,
            &mut kernel,
            luminus_elaborator::Reads::Kept,
        );
        region = used;
        names.add(&found);
        all.push(found);
    }
    (all, kernel, region)
}

#[test]
fn a_cycle_is_one_block_and_what_does_not_mention_it_stands_before() {
    let text = "
Flag = type { Yes, No };
even: function (flag: Flag) -> Flag;
apart = function (flag: Flag) -> Flag { flag };
odd = function (flag: Flag) -> Flag { even(flag) };
even = function (flag) { odd(flag) };
after = even;
";
    let tree = parse(text.to_owned()).unwrap();
    let statements: Vec<_> = tree.statements().collect();
    let block = |statements: &[u32]| BlockSource {
        statements: statements.to_vec(),
    };
    assert_eq!(
        blocks(&statements),
        [block(&[0]), block(&[2]), block(&[1, 3, 4]), block(&[5])]
    );
}

#[test]
fn two_declarations_whose_definitions_call_one_another_are_one_cycle() {
    // The type of `second` mentions no member of the cycle of `first`:
    // it joins when the body of `first` mentions it.
    let text = "
Flag = type { Yes, No };
first: function (flag: Flag) -> Flag;
second: function (flag: Flag) -> Flag;
apart = function (flag: Flag) -> Flag { flag };
first = function (flag) { second(flag) };
second = function (flag) { first(flag) };
";
    let tree = parse(text.to_owned()).unwrap();
    let statements: Vec<_> = tree.statements().collect();
    let block = |statements: &[u32]| BlockSource {
        statements: statements.to_vec(),
    };
    assert_eq!(
        blocks(&statements),
        [block(&[0]), block(&[3]), block(&[1, 2, 4, 5])]
    );
}

#[test]
fn a_block_stands_after_those_it_mentions_whatever_the_file_interleaves() {
    // `first` mentions `plain`, which mentions `second`: three blocks,
    // and that of `first` ends where `second` is written.
    let text = "
Flag = type { Yes, No };
first: function (flag: Flag) -> Flag;
second: function (flag: Flag) -> Flag;
plain = function (flag: Flag) -> Flag { second(flag) };
first = function (flag) { plain(flag) };
between = function (flag: Flag) -> Flag { flag };
second = function (flag) { flag };
";
    let tree = parse(text.to_owned()).unwrap();
    let statements: Vec<_> = tree.statements().collect();
    let block = |statements: &[u32]| BlockSource {
        statements: statements.to_vec(),
    };
    assert_eq!(
        blocks(&statements),
        [
            block(&[0]),
            block(&[5]),
            block(&[2, 6]),
            block(&[3]),
            block(&[1, 4]),
        ]
    );
}

#[test]
fn a_block_states_the_list_each_definition_ends_by() {
    use luminus_terms::Measure::{Parameter, Rank};

    // `ackermann` goes down on its first parameter, then on its second.
    // `start` passes its parameter as it is to `finish`, which calls it
    // on a piece: both go down on it, and a rank tells the two apart.
    let all = elaborated(
        "
#[role(Natural)] Natural = type { Zero, Successor(predecessor: Self) };
ackermann = function (m: Natural, n: Natural) -> Natural {
    match m {
        .Zero { .Successor(n) }
        .Successor(p) {
            match n {
                .Zero { self(p, .Successor(.Zero)) }
                .Successor(q) { self(p, self(m, q)) }
            }
        }
    }
};
finish: function (n: Natural) -> Natural;
start = function (n: Natural) -> Natural { finish(n) };
finish = function (n) { match n { .Zero { .Zero } .Successor(p) { start(p) } } };
",
    );
    let orders = |found: &Elaborated| -> Vec<Vec<luminus_terms::Measure>> {
        let block = found.block().unwrap();
        block
            .members()
            .map(|member| block.termination(member).unwrap().order.to_vec())
            .collect()
    };
    assert_eq!(orders(&all[1]), [[Parameter(0), Rank(0), Parameter(1)]]);
    // `finish` is declared first: it is the lower of the two.
    assert_eq!(
        orders(&all[2]),
        [vec![Parameter(0), Rank(0)], vec![Parameter(0), Rank(1)]]
    );
    // The two are closed together, after both bodies.
    let cycle = all[2].block().unwrap();
    let closed: Vec<u32> = cycle
        .members()
        .map(|member| cycle.termination(member).unwrap().closed)
        .collect();
    assert_eq!(closed[0], closed[1]);
    assert!(
        cycle
            .members()
            .all(|member| { cycle.written(member).unwrap().defined < closed[0] })
    );
}

#[test]
fn what_a_block_read_of_another_is_told_by_its_part() {
    // The first compares two types by unfolding `add` and `two`; the
    // second only reads the type of `add`.
    let unfolds = format!("{NATURALS}sum: Sized(add(two, two)) = four;");
    let mentions = format!("{NATURALS}alias: function (a: Natural, b: Natural) -> Natural = add;");
    let body_read = |text: &str| {
        let all = elaborated(text);
        let add = all[1].block().cloned().unwrap();
        let last = all.last().unwrap();
        let read = |part| {
            last.reads
                .iter()
                .flatten()
                .any(|read| std::sync::Arc::ptr_eq(&read.block, &add) && read.part == part)
        };
        assert!(read(Part::Type));
        read(Part::Body)
    };
    assert!(body_read(&unfolds));
    assert!(!body_read(&mentions));
}

#[test]
fn a_type_written_back_keeps_the_site_it_was_read_at() {
    // The type of `same` is the `Word` that the type of `word` mentions:
    // a site of the block of `word`, read under the mention of `word`. A
    // type with no level, as `Natural`, is written back with no site.
    let text = format!(
        "{NATURALS}external Word: ghost Type;
external word: Word;
identity = function (T: Type, value: T) -> T {{ value }};
same = identity(T = _, value = word);"
    );
    let all = elaborated(&text);
    let block = all.last().unwrap().block().cloned().unwrap();
    let member = block.members().next().unwrap();
    let Some(Declaration::Definition { type_, .. }) = block.declaration(member) else {
        panic!("`same` is a definition");
    };
    let Form::Mention(_, Some(site)) = block.form(type_) else {
        panic!("its type is a mention at a site");
    };
    assert!(block.of_site(site).path.is_some());
}

#[test]
fn a_local_that_hides_a_member_of_a_cycle_does_not_join_the_cycle() {
    let text = "
Flag = type { Yes, No };
even: function (flag: Flag) -> Flag;
hides = function (even: Flag) -> Flag { even };
binds = function (flag: Flag) -> Flag { even = flag; even };
field = function (pair: (even: Flag, odd: Flag)) -> Flag { pair.even };
after = function (flag: Flag) -> Flag { kept = { even = flag; even }; even(kept) };
even = function (flag) { flag };
";
    let tree = parse(text.to_owned()).unwrap();
    assert!(tree.errors().is_empty());
    let statements: Vec<_> = tree.statements().collect();
    let block = |statements: &[u32]| BlockSource {
        statements: statements.to_vec(),
    };
    // `after` mentions `even` once the block that hid it has ended, and
    // `even` does not mention it back: it is a block of its own, after.
    assert_eq!(
        blocks(&statements),
        [
            block(&[0]),
            block(&[2]),
            block(&[3]),
            block(&[4]),
            block(&[1, 6]),
            block(&[5]),
        ]
    );
}

/// A body of many statements is typed, written back, frozen and admitted
/// in loops: on a stack that may not grow, which a nesting of one level
/// for each statement would pass.
#[test]
fn a_body_of_thousands_of_statements_nests_no_deeper_than_one() {
    use std::fmt::Write;
    let mut text = String::from(
        "#[role(Natural)] Natural = type { Zero, Successor(predecessor: Self) };
Sized = type (size: Natural) { Make };
long = function (start: Natural) -> (count: Natural, made: Sized(count)) {
    x0 = start;
",
    );
    let statements = 20_000;
    for index in 1..=statements {
        match index % 4 {
            0 => writeln!(text, "    x{index}: Natural = x{};", index - 1),
            1 => writeln!(text, "    x{index} = Natural.Successor(x{});", index - 1),
            2 => writeln!(
                text,
                "    (count = x{index}, made = _) = (count = x{}, made = Sized(x{}).Make);",
                index - 1,
                index - 1
            ),
            _ => writeln!(text, "    x{index} = x{}; x{index};", index - 1),
        }
        .unwrap();
    }
    writeln!(
        text,
        "    (count = x{statements}, made = Sized(x{statements}).Make)\n}};"
    )
    .unwrap();
    let all = elaborated(&text);
    let block = all[2].block().unwrap();
    let member = all[2].exports[0].member().unwrap();
    let Some(Declaration::Definition { body, .. }) = block.declaration(member) else {
        panic!("`long` is a definition");
    };
    let Form::Function { body, .. } = block.form(body) else {
        panic!("its body is a function");
    };
    let Form::Sequence { statements, .. } = block.form(body) else {
        panic!("the body of the function is one sequence");
    };
    assert!(statements.len() > 20_000);
}

/// A function whose body is a sequence is written back as a function
/// whose body is that sequence: the name it binds is written once.
#[test]
fn a_sequence_written_back_is_a_sequence() {
    let text = "
#[role(Natural)] Natural = type { Zero, Successor(predecessor: Self) };
Holds = type (f: function (n: Natural) -> Natural) { Held };
Pair = type { (low: Natural, high: Natural) };
pair = function (n: Natural) -> Pair { .(low = n, high = n) };
held = Holds(function (n) { m = Natural.Successor(n); .(low, high) = pair(m); high }).Held;
";
    let all = elaborated(text);
    let block = all[4].block().unwrap();
    let member = all[4].exports[0].member().unwrap();
    let Some(Declaration::Definition { type_, .. }) = block.declaration(member) else {
        panic!("`held` is a definition");
    };
    let Form::Application { arguments, .. } = block.form(type_) else {
        panic!("its type is `Holds` at a function");
    };
    let Form::Function { body, .. } = block.form(arguments.get(0)) else {
        panic!("the argument is a function");
    };
    let Form::Sequence { statements, result } = block.form(body) else {
        panic!("the body written back is a sequence");
    };
    let kinds: Vec<bool> = statements
        .iter()
        .map(|statement| matches!(statement, SequenceStatement::Bind { .. }))
        .collect();
    assert_eq!(kinds, [true, false]);
    assert!(matches!(block.form(result), Form::Variable(0)));
}

/// The count of uses costs what is written: a token carried through
/// thousands of statements, each binding a local used once, then a
/// `match` of hundreds of branches that each use the last one, is counted
/// by the elaborator and again by the kernel, with a slot for each local
/// and no table for each branch.
#[test]
fn a_long_body_and_a_wide_match_are_counted_in_what_is_written() {
    use std::fmt::Write;
    let (statements, branches) = (20_000, 500);
    let mut text = String::from(
        "external Token: tracked Type;\nexternal step: function (token: Token) -> Token;\n",
    );
    text.push_str("Choice = free type {");
    for branch in 0..branches {
        write!(text, " C{branch},").unwrap();
    }
    text.push_str(" };\n");
    text.push_str("long = function (t0: Token, choice: Choice) -> Token {\n");
    for index in 1..=statements {
        writeln!(text, "    t{index} = step(token = t{});", index - 1).unwrap();
    }
    text.push_str("    match choice {\n");
    for branch in 0..branches {
        writeln!(text, "        .C{branch} {{ step(token = t{statements}) }}").unwrap();
    }
    text.push_str("    }\n};\n");
    let all = elaborated(&text);
    assert_eq!(all.len(), 4);
}

/// A `match` of a few rows over a type of thousands of constructors is
/// written with a branch for each constructor a row names and a default
/// branch for the rest: it costs its rows, whatever the type has.
#[test]
fn a_match_over_thousands_of_constructors_costs_its_rows() {
    use std::fmt::Write;
    let (constructors, functions) = (5_000, 300);
    let mut text = String::from("Wide = free type {");
    for constructor in 0..constructors {
        write!(text, " C{constructor},").unwrap();
    }
    text.push_str(" };\n");
    for function in 0..functions {
        writeln!(
            text,
            "f{function} = function (wide: Wide) -> Wide {{
    match wide {{ .C{function} {{ .C0 }} .C{} {{ .C1 }} other {{ other }} }}
}};",
            function + 1
        )
        .unwrap();
    }
    let all = elaborated(&text);
    let last = all.last().unwrap();
    let block = last.block().unwrap();
    let member = last.exports[0].member().unwrap();
    let Some(Declaration::Definition { body, .. }) = block.declaration(member) else {
        panic!("a definition");
    };
    let Form::Function { body, .. } = block.form(body) else {
        panic!("a function");
    };
    let Form::Match {
        branches, default, ..
    } = block.form(body)
    else {
        panic!("its body is the `match`");
    };
    assert_eq!(branches.len(), 2);
    assert!(default.is_some());
}

/// A block of thousands of bindings by a pattern with `else` is one
/// sequence: each takes its value apart as a statement, on a stack that
/// may not grow, and a nesting of one level for each would pass it.
#[test]
fn thousands_of_bindings_with_else_are_one_sequence() {
    use std::fmt::Write;
    let statements = 2_000;
    let mut text = String::from(
        "Color = free type { Red, Green };
Option = free type (T: free Type) { None, Some(value: T) };
long = function (option: Option(Color)) -> Color {
    .Some(value = x0) = option else { .None { .Red } };
",
    );
    for index in 1..=statements {
        writeln!(
            text,
            "    .Some(value = x{index}) = Option.Some(value = x{}) else {{ _ {{ x{} }} }};",
            index - 1,
            index - 1
        )
        .unwrap();
    }
    writeln!(text, "    x{statements}\n}};").unwrap();
    let all = elaborated(&text);
    let block = all[2].block().unwrap();
    let member = all[2].exports[0].member().unwrap();
    let Some(Declaration::Definition { body, .. }) = block.declaration(member) else {
        panic!("`long` is a definition");
    };
    let Form::Function { body, .. } = block.form(body) else {
        panic!("its body is a function");
    };
    let Form::Sequence {
        statements: written,
        ..
    } = block.form(body)
    else {
        panic!("the body of the function is one sequence");
    };
    let taken = written
        .iter()
        .filter(|statement| matches!(statement, SequenceStatement::Take { .. }))
        .count();
    assert_eq!(taken, statements + 1);
}

/// Patterns nested many deep are a `match` for each level, each on the
/// field the level before bound.
#[test]
fn a_pattern_nested_many_deep_is_a_match_for_each_level() {
    let depth = 60;
    let mut type_ = String::from("Color");
    let (mut pattern, mut value) = (String::from("found"), String::from("Color.Red"));
    for _ in 0..depth {
        type_ = format!("Option({type_})");
        pattern = format!(".Some(value = {pattern})");
        value = format!(".Some(value = {value})");
    }
    let text = format!(
        "Color = free type {{ Red, Green }};
Option = free type (T: free Type) {{ None, Some(value: T) }};
deep = function (option: {type_}) -> Color {{
    match option {{ {pattern} {{ found }} _ {{ .Green }} }}
}};
built: {type_} = {value};
"
    );
    // The walk nests as the pattern does, on a stack that grows.
    assert_eq!(elaborated_within(&text, Limits::default()).len(), 4);
}

/// Thousands of calls, each of which leaves a binder out and holds a part
/// that waits on it, under a scope that grows by a name for each: a call
/// costs its binders and what it wakes, and a walk taken up costs the
/// binders between its scope and the one it is taken up from, whatever
/// the names in scope around both.
#[test]
fn thousands_of_calls_that_leave_binders_out_cost_their_binders() {
    use std::fmt::Write;
    let mut text = String::from(
        "#[role(Natural)] Natural = type { Zero, Successor(predecessor: Self) };
apply = function (T: Type = _, f: function (x: T) -> T, x: T) -> T { f(x) };
long = function (start: Natural) -> Natural {
    x0 = start;
",
    );
    let statements = 20_000;
    for index in 1..=statements {
        writeln!(
            text,
            "    x{index} = apply(f = function (n) {{ .Successor(n) }}, x = x{});",
            index - 1
        )
        .unwrap();
    }
    writeln!(text, "    x{statements}\n}};").unwrap();
    let all = elaborated(&text);
    assert_eq!(all.len(), 3);
}

/// A cycle of thousands of members, the first of which runs an action:
/// every member is an action, found in one walk of what each mentions,
/// and each is stated at one rank above the member it calls, which is
/// what the kernel checks.
#[test]
fn a_cycle_of_thousands_of_actions_is_ranked_along_its_calls() {
    use luminus_terms::Acts;
    use std::fmt::Write;

    const MEMBERS: usize = 3000;
    let mut text = String::from(
        "
external Word: free Type;
external Resource: linear Type;
external make: function (word: Word) -> Resource;
external eat: function (resource: Resource) -> Word;
Count = free type { Zero, Successor(predecessor: Self) };
step0: function (word: Word, count: Count) -> Word;
",
    );
    for member in 1..MEMBERS {
        let before = member - 1;
        writeln!(
            text,
            "step{member} = function (word: Word, count: Count) -> Word {{ step{before}(word, count) }};"
        )
        .unwrap();
    }
    let last = MEMBERS - 1;
    writeln!(
        text,
        "step0 = function (word, count) {{ match count {{
            .Zero {{ eat(resource = make(word)) }}
            .Successor(predecessor = rest) {{ step{last}(word = eat(resource = make(word)), count = rest) }}
        }} }};"
    )
    .unwrap();
    let all = elaborated(&text);
    let cycle = all.last().unwrap().block().cloned().unwrap();
    let ranks: Vec<u32> = cycle
        .members()
        .map(|member| match cycle.acts(member).unwrap_or_default() {
            Acts::Yes { rank } => rank.get(),
            Acts::No => 0,
        })
        .collect();
    let expected: Vec<u32> = (1..=MEMBERS as u32).collect();
    assert_eq!(ranks, expected);
}

/// Categories, functors and containers of types, for programs shaped like
/// mathematics: structures that hold types and functions between them,
/// used at several levels at once.
const STRUCTURES: &str = "
#[role(Natural)] Natural = type { Zero, Successor(predecessor: Self) };
#[role(List)] List = type (T: Type) { Nil, Prepend(head: T, tail: Self(T)) };
Pack = ghost type { Pack(T: Type, value: T) };
Category = ghost type {
    Category(
        Object: Type,
        Arrow: ghost function (from: Object, to: Object) -> Type,
        identity: ghost function (at: Object) -> Arrow(at, at),
    ),
};
Functor = ghost type (C: Category, D: Category) {
    Functor(
        object: ghost function (at: C.Object) -> D.Object,
        map: ghost function (from: C.Object, to: C.Object, arrow: C.Arrow(from, to))
            -> D.Arrow(object(from), object(to)),
    ),
};
identity_functor = function (C: Category) -> Functor(C, C) {
    .Functor(function (at) { at }, function (from, to, arrow) { arrow })
};
types: Category = .Category(
    Type,
    function (from, to) { function (value: from) -> to },
    function (at) { function (value) { value } },
);
categories: Category = .Category(
    Category,
    function (C, D) { Functor(C, D) },
    function (C) { identity_functor(C) },
);
S0 = ghost type (T: Type) { S0(operation: ghost function (a: T, b: T) -> T) };
i0: S0(Natural) = .S0(function (a, b) { a });
#[role(Unit)] Unit = proposition type { () };
#[role(Empty)] Empty = proposition type { };
#[role(Equal)] Equal = proposition type (T: Type = _, left: T, right: T) { Reflexivity: Self(left, left) };
#[role(Computes)] Computes = function (T: Type = _, from: T, to: T) -> proposition Type { Equal(from, to) };
add = function (a: Natural, b: Natural) -> Natural {
    match a { .Zero { b } .Successor(p) { .Successor(self(p, b)) } }
};
external add_zero_proved: function (n: Natural) -> Equal(add(n, .Zero), n);
add_zero = function (n: Natural) -> Computes(add(n, .Zero), n) { add_zero_proved(n) };
Sized = type (size: Natural) { Make };
";

/// Two values that wait through a spine of `match`es, each over a call
/// that opens, are compared in their depth: a side is opened to its weak
/// head once, and a level found to wait is not walked to its head again.
/// The bound of steps is far below the square of the depth.
#[test]
fn two_spines_that_wait_are_compared_in_their_depth() {
    const DEPTH: usize = 2_000;
    let mut text = String::from(
        "#[role(Unit)] Unit = proposition type { () };
#[role(Empty)] Empty = proposition type { };
#[role(Equal)] Equal = proposition type (T: Type = _, left: T, right: T) { Reflexivity: Self(left, left) };
Bool = type { No, Yes };
not = function (b: Bool) -> Bool { match b { .No { .Yes } .Yes { .No } } };
identity = function (b: Bool) -> Bool { b };
same = function (x: Bool) -> Equal(",
    );
    for inner in ["identity(x)", "identity(identity(x))"] {
        text.push_str(&"not(".repeat(DEPTH));
        text.push_str(inner);
        text.push_str(&")".repeat(DEPTH));
        text.push_str(if inner == "identity(x)" { ", " } else { "" });
    }
    text.push_str(") { .Reflexivity };\n");
    let limits = Limits {
        steps: 200 * DEPTH as u64,
        ..Limits::default()
    };
    assert_eq!(elaborated_within(&text, limits).len(), 7);
}

/// A function type nested in the result of another, thousands deep,
/// costs its levels: the kind of each asks whether its result is in the
/// program and used once, which a function type answers by its kind, and
/// never whether it is a proposition, which is read off the last result
/// of the nest. The bound of steps is far below the square of the depth.
#[test]
fn a_nest_of_function_types_costs_its_levels() {
    use std::fmt::Write;
    const DEPTH: usize = 4_000;
    for binder in ["Bool", "T"] {
        let mut text = String::from("Bool = type { No, Yes };\n");
        text.push_str("Deep: Type = function (T: Type) -> ");
        for level in 0..DEPTH {
            write!(text, "function (x{level}: {binder}) -> ").unwrap();
        }
        text.push_str("T;\n");
        let limits = Limits {
            steps: 100 * DEPTH as u64,
            ..Limits::default()
        };
        assert_eq!(elaborated_within(&text, limits).len(), 2);
    }
}

/// Families of programs shaped like mathematics, without what later
/// phases read (equality, modules): each is a program of a size `n`.
fn family(name: &str, n: usize) -> String {
    let mut text = String::from(STRUCTURES);
    let mut line = |written: String| {
        text.push_str(&written);
        text.push('\n');
    };
    let category = "Category.Category(Category, function (C, D) { Functor(C, D) }, \
                    function (C) { identity_functor(C) })";
    match name {
        // One definition whose body climbs `n` universes: each step is a
        // category of categories built in place, with the step below as
        // an object of it.
        "climb in one body" => {
            line("tower = function () -> Category {".into());
            line("    c0: Category = types;".into());
            for k in 1..=n {
                line(format!("    c{k} = {category};"));
                line(format!("    in{k}: c{k}.Object = c{};", k - 1));
            }
            line(format!("    c{n}\n}};"));
        }
        // The same climb, one definition for each step: each is a block,
        // polymorphic in its levels.
        "climb across definitions" => {
            line("c0: Category = types;".into());
            for k in 1..=n {
                line(format!("c{k}: Category = categories;"));
                line(format!("in{k}: c{k}.Object = c{};", k - 1));
            }
        }
        // A tower of `n` structures on one carrier, each holding the one
        // below, with an instance at each height and a use through the
        // fields.
        "tower of structures" => {
            for k in 1..=n {
                line(format!(
                    "S{k} = ghost type (T: Type) {{ S{k}(base: S{}(T), \
                     operation: ghost function (a: T, b: T) -> T) }};",
                    k - 1
                ));
                line(format!(
                    "i{k}: S{k}(Natural) = .S{k}(i{}, function (a, b) {{ a }});",
                    k - 1
                ));
                line(format!("use{k} = i{k}.base.operation(.Zero, .Zero);"));
            }
        }
        // Containers of types `n` deep in one body: each pack holds the
        // pack below one level up, beside a list of types.
        "packs in one body" => {
            line("climb = function () -> Pack {".into());
            line("    p0: Pack = .Pack(Natural, .Zero);".into());
            for k in 1..=n {
                line(format!("    p{k} = Pack.Pack(Pack, p{});", k - 1));
                line(format!(
                    "    l{k}: List(Type) = .Prepend(head = List(Type), tail = .Prepend(head = Pack, tail = .Nil));"
                ));
            }
            line(format!("    p{n}\n}};"));
        }
        // `n` independent uses of the structures, each at instances of
        // its own.
        "independent uses" => {
            for k in 0..n {
                line(format!("a{k}: Category = categories;"));
                line(format!("b{k}: a{k}.Object = types;"));
                line(format!(
                    "f{k}: Functor(a{k}, a{k}) = identity_functor(a{k});"
                ));
                line(format!("p{k}: Pack = .Pack(Category, a{k});"));
                line(format!(
                    "l{k}: List(Type) = .Prepend(head = Pack, tail = .Prepend(head = Category, tail = .Nil));"
                ));
            }
        }
        // One block of `n` members that call one another around a cycle,
        // each with a level of its own in its body, and `n` uses that each
        // show two calls of one member to be one.
        "a block of many members" => {
            for k in 0..n {
                line(format!("m{k}: function (a: Natural) -> Natural;"));
            }
            for k in 0..n {
                line(format!(
                    "m{k} = function (a) {{ T: Type = List(Natural); \
                     match a {{ .Zero {{ .Zero }} .Successor(p) {{ m{}(p) }} }} }};",
                    (k + 1) % n
                ));
            }
            for k in 0..n {
                line(format!(
                    "e{k} = function (a: Natural) -> Equal(m{k}(a), m{k}(a)) {{ .Reflexivity }};"
                ));
            }
        }
        // A definition whose check reads a rule of computation and whose
        // terms write no level, called twice by each of `n` uses.
        "uses of a block whose only site is a read" => {
            line("g = function (a: Natural, s: Sized(add(a, .Zero))) -> Sized(a) { s };".into());
            for k in 0..n {
                line(format!(
                    "u{k} = function (a: Natural, s: Sized(a)) -> Sized(a) {{ g(a, g(a, s)) }};"
                ));
            }
        }
        _ => panic!("no such family"),
    }
    text
}

/// What the blocks of a program state of their levels, summed.
#[derive(Debug, Default, Clone, Copy)]
struct Stated {
    sites: usize,
    edges: usize,
    ranks: usize,
    ones: usize,
    mentions: usize,
    targets: usize,
    structures: usize,
}

/// The mention nodes of a block, and how many there would be if a site
/// were no part of a mention.
fn mentions(block: &luminus_terms::Block) -> (usize, usize) {
    let mut seen = Set::default();
    let mut found = Set::default();
    let mut work = Vec::new();
    for member in block.members() {
        match block.declaration(member).unwrap() {
            Declaration::Definition { type_, body } => work.extend([type_, body]),
            other => work.push(other.type_()),
        }
    }
    while let Some(term) = work.pop() {
        if !seen.insert(term) {
            continue;
        }
        let binders = |binders: luminus_terms::Binders<'_>, work: &mut Vec<_>| {
            for position in 0..binders.len() {
                let binder = binders.get(position);
                work.push(binder.type_);
                if let luminus_terms::Default::Given(default) = binder.default {
                    work.push(default);
                }
            }
        };
        match block.form(term) {
            Form::Mention(target, site) => {
                found.insert((format!("{target:?}"), site));
            }
            Form::Variable(_) | Form::Sort(..) | Form::Unknown { .. } => {}
            Form::Application {
                function,
                arguments,
            } => {
                work.push(function);
                work.extend(arguments.iter());
            }
            Form::FunctionType {
                binders: written,
                result: under,
                ..
            }
            | Form::Function {
                binders: written,
                body: under,
                ..
            } => {
                binders(written, &mut work);
                work.push(under);
            }
            Form::TupleType { binders: written } => binders(written, &mut work),
            Form::Tuple { fields } => work.extend(fields.iter()),
            Form::Projection { value, .. } => work.push(value),
            Form::Primitive { type_, parts, .. } => {
                work.push(type_);
                work.extend(parts.iter());
            }
            Form::Number { type_, .. } => work.push(type_),
            Form::Offset { type_, rest, .. } => work.extend([type_, rest]),
            Form::List { type_, items } => {
                work.push(type_);
                work.extend(items.iter());
            }
            Form::Cast {
                from,
                to,
                proof,
                value,
            } => work.extend([from, to, proof, value]),
            Form::Decided { goal, .. } => work.push(goal),
            Form::Ap {
                family,
                left,
                right,
                proof,
            } => work.extend([family, left, right, proof]),
            Form::Match {
                scrutinee,
                motive,
                branches,
                default,
                respects,
            } => {
                work.push(scrutinee);
                let arms = std::iter::once(motive)
                    .chain(branches.iter().map(|(_, branch)| branch))
                    .chain(default)
                    .chain(respects);
                for branch in arms {
                    work.extend(block.branch_form(branch).parts().map(|(term, _)| term));
                }
            }
            Form::Sequence { statements, result } => {
                for statement in statements.iter() {
                    match statement {
                        SequenceStatement::Bind { type_, value, .. }
                        | SequenceStatement::Join { type_, value, .. } => {
                            work.extend([type_, value]);
                        }
                        SequenceStatement::Open { value, .. } => work.push(value),
                        SequenceStatement::Take {
                            value,
                            others,
                            default,
                            ..
                        } => {
                            work.push(value);
                            work.extend(statement.stated().map(|(term, _)| term));
                            for branch in others.iter().map(|(_, branch)| branch).chain(default) {
                                work.extend(
                                    block.branch_form(branch).parts().map(|(term, _)| term),
                                );
                            }
                        }
                    }
                }
                work.push(result);
            }
        }
    }
    let targets: Set<_> = found.iter().map(|(target, _)| target).collect();
    (found.len(), targets.len())
}

fn stated(text: &str) -> (Stated, std::time::Duration) {
    let start = std::time::Instant::now();
    let all = elaborated(text);
    let spent = start.elapsed();
    let mut stated = Stated::default();
    for elaborated in &all {
        let block = elaborated.block().unwrap();
        let levels = block.levels();
        let (nodes, targets) = mentions(block);
        stated.sites += block.sites() as usize;
        stated.edges += levels.edges().len();
        stated.ranks += levels.ranks().len();
        stated.ones += levels.links().len();
        stated.mentions += nodes;
        stated.targets += targets;
        stated.structures += block.structures();
    }
    (stated, spent)
}

#[test]
fn what_a_program_states_of_its_levels_grows_with_what_it_reads() {
    // Each family at a size and at twice it: what the size adds is what
    // the block states for it, and doubling the size adds it twice. The
    // kernel admits every block. Run with `--nocapture` for the table.
    let families = [
        "climb in one body",
        "climb across definitions",
        "tower of structures",
        "packs in one body",
        "independent uses",
        "a block of many members",
        "uses of a block whose only site is a read",
    ];
    let base = stated(STRUCTURES).0;
    println!(
        "family | n | sites | edges | ranks | pairs | mentions | apart by site only | structures | ms"
    );
    for name in families {
        let mut grown = Vec::new();
        for n in [8, 16, 32] {
            let (all, spent) = stated(&family(name, n));
            let own = Stated {
                sites: all.sites - base.sites,
                edges: all.edges - base.edges,
                ranks: all.ranks - base.ranks,
                ones: all.ones - base.ones,
                mentions: all.mentions - base.mentions,
                targets: all.targets - base.targets,
                structures: all.structures - base.structures,
            };
            println!(
                "{name} | {n} | {} | {} | {} | {} | {} | {:.1}% | {} | {}",
                own.sites,
                own.edges,
                own.ranks,
                own.ones,
                own.mentions,
                100.0 * (own.mentions - own.targets) as f64 / own.mentions.max(1) as f64,
                own.structures,
                spent.as_millis(),
            );
            // A body that writes one mention many times holds its
            // structure once: what a step adds is a few nodes, where it
            // adds a node for each site with the sites in the nodes.
            // A site only the check of a block writes is no level of its
            // mentions: two calls of `g` are one term.
            if name.ends_with("only site is a read") {
                assert_eq!(own.mentions, own.targets, "{name}: mentions apart by site");
            }
            if name.ends_with("in one body") {
                assert!(
                    own.structures <= 4 * n + 16,
                    "{name}: {} structures at {n}",
                    own.structures
                );
            }
            grown.push(own);
        }
        // What doubling adds, once and again: no more the second time than
        // twice the first, with a step of slack for what does not repeat.
        for stated in [
            |stated: &Stated| stated.sites,
            |stated: &Stated| stated.edges,
            |stated: &Stated| stated.ranks,
            |stated: &Stated| stated.ones,
        ] {
            let (first, second) = (
                stated(&grown[1]) - stated(&grown[0]),
                stated(&grown[2]) - stated(&grown[1]),
            );
            assert!(
                second <= 2 * first + 8,
                "{name}: doubling adds {first}, then {second}"
            );
        }
    }
}

/// A `cast` and an `ap` are terms only the checker writes. Written by
/// hand over blocks the elaborator made, the kernel admits one that is
/// right and refuses each that is wrong: a proof of another equality, a
/// value of another type, a family of two binders, and a side that is no
/// value of the type the family takes.
#[test]
fn the_kernel_checks_a_cast_and_an_ap_written_by_hand() {
    use luminus_kernel::{LeastRanks, Wrong};
    use luminus_terms::{Binder, Default, Kind, Member, Target, Term, TermBuilder};
    use std::sync::Arc;

    let (prelude, kernel) = elaborated_under(
        "#[role(Unit)] Unit = proposition type { () };
#[role(Empty)] Empty = proposition type { };
#[role(Equal)] Equal = proposition type (T: Type = _, left: T, right: T) { Reflexivity: Self(left, left) };
#[role(Natural)] Natural = type { Zero, Successor(predecessor: Self) };
external Family: function (n: Natural) -> free Type;
external Grid: function (n: Natural, m: Natural) -> free Type;
",
        Limits::default(),
    );
    #[derive(Clone, Copy, PartialEq)]
    enum Written {
        Right,
        ProofOfAnother,
        ValueOfAnother,
        FamilyOfTwo,
        SideOfAnother,
    }
    // The block written so, its builder holding the blocks of `prelude`.
    fn block<'p>(prelude: &'p [Elaborated], written: Written) -> luminus_terms::Block {
        let named = |name: &str| -> (&'p Arc<luminus_terms::Block>, Member) {
            prelude
                .iter()
                .find_map(|found| {
                    let export = found.exports.iter().find(|export| export.name == name)?;
                    Some((found.block()?, export.member()?))
                })
                .unwrap()
        };
        let mut builder = TermBuilder::new();
        let mention = |builder: &mut TermBuilder<'p>, name: &str| -> Term {
            let (block, member) = named(name);
            let target: Target = builder.import(block, member);
            let site = block.has_levels().then(|| builder.site());
            builder.mention(target, site)
        };
        // `(a: Natural, b: Natural, e: Equal(Natural, a, b), v: Family(a))`,
        // and what stands under them.
        let binders =
            |builder: &mut TermBuilder<'p>,
             under: &dyn Fn(&mut TermBuilder<'p>, [Term; 4]) -> Term| {
                let plain = |type_| Binder {
                    type_,
                    name: None,
                    mark: None,
                    constant: false,
                    default: Default::Written,
                };
                let natural = mention(builder, "Natural");
                let a = builder.bind();
                let b = builder.bind();
                let (at_a, at_b) = (builder.variable(a), builder.variable(b));
                let equal = mention(builder, "Equal");
                let right = if written == Written::ProofOfAnother {
                    at_a
                } else {
                    at_b
                };
                let proved = builder.application(equal, &[natural, at_a, right]);
                let e = builder.bind();
                let family = mention(builder, "Family");
                // A variable is written where it stands: under one more
                // binder it is another term.
                let held = if written == Written::ValueOfAnother {
                    b
                } else {
                    a
                };
                let held = builder.variable(held);
                let held = builder.application(family, &[held]);
                let v = builder.bind();
                let variables = [a, b, e, v].map(|variable| builder.variable(variable));
                let inside = under(builder, variables);
                let bound = [
                    (a, plain(natural)),
                    (b, plain(natural)),
                    (e, plain(proved)),
                    (v, plain(held)),
                ];
                (bound, inside)
            };
        let (bound, result) = binders(&mut builder, &|builder, [_, b, _, _]| {
            let family = mention(builder, "Family");
            builder.application(family, &[b])
        });
        let type_ = builder.function_type(Kind::Runs, &bound, result);
        let (bound, body) = binders(&mut builder, &|builder, [a, b, e, v]| {
            let family = mention(builder, "Family");
            let (from, to) = (
                builder.application(family, &[a]),
                builder.application(family, &[b]),
            );
            let over = match written {
                Written::FamilyOfTwo => mention(builder, "Grid"),
                _ => family,
            };
            let left = match written {
                Written::SideOfAnother => mention(builder, "Natural"),
                _ => a,
            };
            let proof = builder.ap(over, left, b, e);
            builder.cast(from, to, proof, v)
        });
        let function = builder.function(Kind::Runs, &bound, body);
        let member = builder.reserve();
        builder.define(member, type_, function);
        builder.freeze().unwrap()
    }
    let admitted = |written: Written| -> Result<(), Wrong> {
        let block = block(&prelude, written);
        let shown = kernel.beside().admit(
            block,
            luminus_kernel::RowsInForce::default(),
            LeastRanks::new(Limits::default()),
        );
        shown.admitted.map(|_| ()).map_err(|refused| refused.reason)
    };
    assert_eq!(admitted(Written::Right), Ok(()));
    assert_eq!(admitted(Written::ProofOfAnother), Err(Wrong::Mismatch));
    assert_eq!(admitted(Written::ValueOfAnother), Err(Wrong::Mismatch));
    assert_eq!(admitted(Written::FamilyOfTwo), Err(Wrong::ArgumentCount));
    assert_eq!(admitted(Written::SideOfAnother), Err(Wrong::Mismatch));
}

/// The kernel checks each branch of a `match` at the motive the term
/// states, at the constructor of the branch, whether a value reaches the
/// branch or not (`language/syntax.md`, Rules and Refinement). Written by
/// hand, `match flag` at `F(flag)`, with `flag` of value `.A`: over the
/// motive `F(x)` each branch gives a value of its own type and the
/// kernel admits it; over the motive `F(flag)` the branch `.B`, which no
/// value reaches, gives an `Other` where a `Flag` is asked, and the
/// kernel refuses it.
#[test]
fn the_kernel_checks_each_branch_at_the_motive_at_its_constructor() {
    use luminus_kernel::{LeastRanks, Wrong};
    use luminus_terms::{Kind, Member, Target, Term, TermBuilder};
    use std::sync::Arc;

    let (prelude, kernel) = elaborated_under(
        "#[role(Unit)] Unit = proposition type { () };
#[role(Empty)] Empty = proposition type { };
#[role(Equal)] Equal = proposition type (T: Type = _, left: T, right: T) { Reflexivity: Self(left, left) };
Flag = free type { A, B };
Other = free type { C };
flag: Flag = .A;
b: Flag = .B;
other: Other = .C;
F = function (f: Flag) -> Type { match f { .A { Flag } .B { Other } } };
",
        Limits::default(),
    );
    // The block of `v`, its motive over its variable where `family`.
    fn block<'p>(prelude: &'p [Elaborated], family: bool) -> luminus_terms::Block {
        let named = |name: &str| -> (&'p Arc<luminus_terms::Block>, Member) {
            prelude
                .iter()
                .find_map(|found| {
                    let export = found.exports.iter().find(|export| export.name == name)?;
                    Some((found.block()?, export.member()?))
                })
                .unwrap()
        };
        let mut builder = TermBuilder::new();
        let mention = |builder: &mut TermBuilder<'p>, name: &str| -> Term {
            let (block, member) = named(name);
            let target: Target = builder.import(block, member);
            let site = block.has_levels().then(|| builder.site());
            builder.mention(target, site)
        };
        let (f, flag) = (mention(&mut builder, "F"), mention(&mut builder, "flag"));
        let result = builder.application(f, &[flag]);
        let type_ = builder.function_type(Kind::Runs, &[], result);
        let x = builder.bind();
        let f = mention(&mut builder, "F");
        let argument = if family {
            builder.variable(x)
        } else {
            mention(&mut builder, "flag")
        };
        let motive = builder.application(f, &[argument]);
        let motive = builder.branch(&[(x, None)], motive);
        let given_a = mention(&mut builder, "flag");
        let branch_a = builder.branch(&[], given_a);
        // The branch `.B` binds the equation it began with.
        let equal = mention(&mut builder, "Equal");
        let flag_type = mention(&mut builder, "Flag");
        let (flag, b) = (mention(&mut builder, "flag"), mention(&mut builder, "b"));
        let equation = builder.application(equal, &[flag_type, flag, b]);
        let hypothesis = builder.bind();
        let given_b = mention(&mut builder, "other");
        let branch_b = builder.branch_with(&[(hypothesis, None)], &[equation], given_b);
        let scrutinee = mention(&mut builder, "flag");
        let body = builder.match_(scrutinee, motive, &[(0, branch_a), (1, branch_b)], None);
        let function = builder.function(Kind::Runs, &[], body);
        let member = builder.reserve();
        builder.define(member, type_, function);
        builder.freeze().unwrap()
    }
    let admitted = |family: bool| -> Result<(), Wrong> {
        let shown = kernel.beside().admit(
            block(&prelude, family),
            luminus_kernel::RowsInForce::default(),
            LeastRanks::new(Limits::default()),
        );
        shown.admitted.map(|_| ()).map_err(|refused| refused.reason)
    };
    assert_eq!(admitted(true), Ok(()));
    assert_eq!(admitted(false), Err(Wrong::Mismatch));
}

const COMPUTING: &str = "#[role(Unit)] Unit = proposition type { () };
#[role(Empty)] Empty = proposition type { };
#[role(Equal)] Equal = proposition type (T: Type = _, left: T, right: T) { Reflexivity: Self(left, left) };
Bool = type { No, Yes };
#[role(Natural)] Natural = type { Zero, Successor(predecessor: Self) };
not = function (b: Bool) -> Bool { match b { .No { .Yes } .Yes { .No } } };
add = function (a: Natural, b: Natural) -> Natural {
    match a { .Zero { b } .Successor(p) { .Successor(self(p, b)) } }
};
double = function (n: Natural) -> Natural {
    match n { .Zero { .Zero } .Successor(p) { .Successor(.Successor(self(p))) } }
};
";

/// A text that defines `size` as two to the power given.
fn with_size(power: usize) -> String {
    let mut text = String::from(COMPUTING);
    text.push_str("size: Natural = ");
    text.push_str(&"double(".repeat(power));
    text.push_str(".Successor(.Zero)");
    text.push_str(&")".repeat(power));
    text.push_str(";\n");
    text
}

/// Two calls that meet at one costly call are one as written there,
/// also once one of them was computed to its end and its cell holds its
/// weak head: the step is made again, and the costly call is computed
/// once whatever the number of comparisons. The bound of steps is what
/// one computation takes.
#[test]
fn two_calls_that_meet_at_one_call_are_compared_as_written() {
    let mut text = String::from(COMPUTING);
    text.push_str(
        "slow = function (n: Natural) -> Natural {
    match n { .Zero { .Zero } .Successor(p) { add(self(p), self(p)) } }
};
f = function (n: Natural) -> Natural { slow(n) };
g = function (n: Natural) -> Natural { slow(n) };
size: Natural = ",
    );
    text.push_str(&".Successor(".repeat(10));
    text.push_str(".Zero");
    text.push_str(&")".repeat(10));
    text.push_str(";\nmeet = function () -> Natural {\n    x = f(size);\n");
    text.push_str("    first: Equal(x, .Zero) = .Reflexivity;\n");
    for line in 0..8 {
        writeln!(text, "    again{line}: Equal(x, g(size)) = .Reflexivity;").unwrap();
    }
    text.push_str("    .Zero\n};\n");
    let limits = Limits {
        steps: 40_000,
        ..Limits::default()
    };
    elaborated_within(&text, limits);
}

/// An unknown that unification meets against a call is solved with
/// the call as found, not with what the call opens to: the binders
/// `both_no` leaves out are `has(inner)` and `has(rest)`, and the body of
/// `left_out` holds no `match` but its own.
#[test]
fn a_solution_is_the_call_unification_met() {
    let mut text = String::from(COMPUTING);
    text.push_str(
        "Layout = type { Scalar, Field(layout: Self, rest: Self) };
either = function (a: Bool, b: Bool) -> Bool { match a { .Yes { .Yes } .No { b } } };
both_no = function (a: Bool = _, b: Bool = _, none: Equal(either(a, b), .No))
    -> (left: Equal(a, .No), right: Equal(b, .No)) {
    match a { .Yes { match none { } } .No { (.Reflexivity, none) } }
};
has = function (layout: Layout) -> Bool {
    match layout { .Scalar { .No } .Field(layout, rest) { either(self(layout), self(rest)) } }
};
left_out = function (layout: Layout, none: Equal(has(layout), .No)) -> Natural {
    match layout { .Scalar { .Zero } .Field(inner, rest) { self(inner, both_no(none).left) } }
};
",
    );
    let all = elaborated(&text);
    let last = all.last().unwrap();
    let block = last.block().unwrap();
    let member = last.exports[0].member().unwrap();
    let Some(Declaration::Definition { body, .. }) = block.declaration(member) else {
        panic!("`left_out` is a definition");
    };
    let (mut matches, mut work) = (0, vec![body]);
    while let Some(term) = work.pop() {
        let form = block.form(term);
        if let Form::Match { .. } = form {
            matches += 1;
        }
        form.parts(|branch| block.branch_form(branch), &mut |part, _| {
            work.push(part)
        });
    }
    assert_eq!(matches, 1);
}

/// What a check holds when it ends does not follow the steps it took:
/// a chain of definitions that each compute on the one before leaves
/// one neutral for each definition read, with its value for a cell, and
/// the steps between are collected.
#[test]
fn a_chain_leaves_a_neutral_for_each_definition() {
    for length in [1_000, 2_000] {
        let mut text = String::from(COMPUTING);
        text.push_str("link_0: Bool = .No;\n");
        for link in 1..=length {
            writeln!(text, "link_{link}: Bool = not(link_{});", link - 1).unwrap();
        }
        writeln!(text, "end: Equal(link_{length}, .No) = .Reflexivity;").unwrap();
        let (_, _, region) = elaborated_with_region(&text, Limits::default());
        assert!(region.bytes() < 256 * length);
    }
}

/// A function that calls itself and reads each answer, run in a proof:
/// what the check holds at its end is the number it ran on, and at
/// twice the calls twice that.
#[test]
fn a_recursion_leaves_the_bytes_of_its_argument() {
    for power in [10, 11] {
        let mut text = with_size(power);
        text.push_str(
            "is_even = function (n: Natural) -> Bool {
    match n { .Zero { .Yes } .Successor(p) { not(self(p)) } }
};
proved: Equal(is_even(size), .Yes) = .Reflexivity;
",
        );
        let (_, _, region) = elaborated_with_region(&text, Limits::default());
        assert!(region.bytes() < 256 << power);
    }
}

/// A function that calls itself last holds nothing of the calls it
/// made: eight runs of it over one number, in one check, stay within
/// the bytes the number takes to write and to type, at any length.
#[test]
fn a_tail_call_holds_the_bytes_of_its_argument() {
    for length in [2_000, 4_000] {
        let mut text = String::from(COMPUTING);
        text.push_str("size: Natural = ");
        text.push_str(&".Successor(".repeat(length));
        text.push_str(".Zero");
        text.push_str(&")".repeat(length));
        text.push_str(";\n");
        text.push_str(
            "ends = function (n: Natural) -> Bool {
    match n { .Zero { .Yes } .Successor(p) { self(p) } }
};
both = function (a: Bool, b: Bool) -> Bool { match a { .No { .No } .Yes { b } } };
proved: Equal(",
        );
        text.push_str(&"both(ends(size), ".repeat(7));
        text.push_str("ends(size)");
        text.push_str(&")".repeat(7));
        text.push_str(", .Yes) = .Reflexivity;\n");
        let limits = Limits {
            space: 160 * length,
            ..Limits::default()
        };
        elaborated_under(&text, limits);
    }
}

/// A recursion checked the same whenever a collection runs: at every
/// turn, at every turn it may run at, and at thresholds between.
#[test]
fn a_recursion_is_checked_the_same_whenever_a_collection_runs() {
    let mut text = with_size(7);
    text.push_str(
        "is_even = function (n: Natural) -> Bool {
    match n { .Zero { .Yes } .Successor(p) { not(self(p)) } }
};
proved: Equal(is_even(size), .Yes) = .Reflexivity;
",
    );
    for (during, after) in [(0, 0), (1, 0), (7, 3), (100, 0), (1_000, 256), (50, 1_000)] {
        let limits = Limits {
            tuning: Tuning {
                collection: Collection { during, after },
                ..Tuning::default()
            },
            ..Limits::default()
        };
        elaborated_under(&text, limits);
    }
}

const KINDS: &str = "external Resource: linear Type;
external Word: free Type;
";

/// The kind of a function type that reads the `type` it is written in is
/// found in place when the type has its last constructor: it rose from
/// erased to one that runs when the later constructor made the type
/// used once.
#[test]
fn a_kind_that_rises_is_found_in_place() {
    let mut text = String::from(KINDS);
    text.push_str(
        "Holder = type {
    First(run: function (word: Word) -> Self),
    Second(resource: Resource),
};
",
    );
    let all = elaborated(&text);
    let holder = all.last().unwrap();
    let block = holder.block().unwrap();
    let kinds: Vec<Kind> = block
        .members()
        .filter_map(|member| match block.declaration(member) {
            Some(Declaration::Constructor { type_, .. }) => Some(type_),
            _ => None,
        })
        .filter_map(|type_| match block.form(type_) {
            Form::FunctionType { binders, .. } if binders.len() == 1 => {
                match block.form(binders.get(0).type_) {
                    Form::FunctionType { kind, .. } => Some(kind),
                    _ => None,
                }
            }
            _ => None,
        })
        .map(|kind| match kind {
            Kinded::Is(kind) => kind,
            Kinded::Waits(never) => match never {},
        })
        .collect();
    assert_eq!(kinds, [Kind::Runs]);
}

/// What the bound of space refuses does not depend on when a collection
/// runs during a run of the machine: the bound is asked at fixed turns
/// and after a collection, so a check is refused or accepted the same
/// with one at every turn, at every turn it may run at, at the usual
/// threshold and with none before the bound asks.
#[test]
fn the_bound_of_space_refuses_the_same_whenever_a_collection_runs() {
    const LENGTH: usize = 300;
    let mut text = String::from(COMPUTING);
    text.push_str("size: Natural = ");
    text.push_str(&".Successor(".repeat(LENGTH));
    text.push_str(".Zero");
    text.push_str(&")".repeat(LENGTH));
    text.push_str(
        ";
is_even = function (n: Natural) -> Bool {
    match n { .Zero { .Yes } .Successor(p) { not(self(p)) } }
};
proved: Equal(is_even(size), .Yes) = .Reflexivity;
",
    );
    let usual = Collection::default();
    let settings = [0, 1, usual.during, usize::MAX].map(|during| (during, usual.after));
    let mut verdicts = Vec::new();
    for space in [60, 120, 240, 480, 960] {
        let stands: Vec<bool> = settings
            .iter()
            .map(|&(during, after)| {
                let limits = Limits {
                    space: space * LENGTH,
                    tuning: Tuning {
                        collection: Collection { during, after },
                        ..Tuning::default()
                    },
                    ..Limits::default()
                };
                let text = text.clone();
                std::panic::catch_unwind(move || elaborated_under(&text, limits).0.len()).is_ok()
            })
            .collect();
        assert!(
            stands.iter().all(|stand| *stand == stands[0]),
            "{space}: {stands:?}"
        );
        verdicts.push(stands[0]);
    }
    // The least bound refuses and the greatest accepts.
    assert_eq!((verdicts[0], verdicts[4]), (false, true));
}

const NUMBERS: &str = "#[role(Unit)] Unit = proposition type { () };
#[role(Empty)] Empty = proposition type { };
#[role(Equal)] Equal = proposition type (T: Type = _, left: T, right: T) { Reflexivity: Self(left, left) };
#[role(Natural)] Natural = type { Zero, Successor(predecessor: Self) };
#[role(natural_sum)] natural_sum = function (a: Natural, b: Natural) -> Natural {
    match a { .Zero { b } .Successor(p) { .Successor(self(p, b)) } }
};
#[role(natural_product)] natural_product = function (a: Natural, b: Natural) -> Natural {
    match a { .Zero { .Zero } .Successor(p) { natural_sum(b, self(p, b)) } }
};
#[role(half)] half = function (n: Natural) -> Natural {
    match n {
        .Zero { .Zero }
        .Successor(m) { match m { .Zero { .Zero } .Successor(k) { .Successor(self(k)) } } }
    }
};
#[role(power_of_two)] power_of_two = function (w: Natural) -> Natural {
    match w { .Zero { .Successor(.Zero) } .Successor(v) { natural_sum(self(v), self(v)) } }
};
#[role(List)] List = type (T: Type) { Nil, Prepend(head: T, tail: Self(T)) };
";

/// One followed by that many zeros.
fn power_of_ten(digits: usize) -> String {
    let mut text = String::from("1");
    text.push_str(&"0".repeat(digits));
    text
}

/// A number costs its bits and never its value: a sum and a product of
/// two numbers of thousands of digits are each one step of the machine,
/// within one bound of steps at a size and at twice it, and what the
/// check holds is the words of the numbers.
#[test]
fn a_number_costs_its_bits() {
    let mut held = Vec::new();
    for digits in [5_000, 10_000] {
        let mut text = String::from(NUMBERS);
        let (one, two) = (power_of_ten(digits), power_of_ten(2 * digits));
        writeln!(text, "big: Natural = {one};").unwrap();
        writeln!(
            text,
            "sum: Equal(natural_sum(big, big), 2{}) = .Reflexivity;",
            &one[1..]
        )
        .unwrap();
        writeln!(
            text,
            "product: Equal(natural_product(big, big), {two}) = .Reflexivity;"
        )
        .unwrap();
        let limits = Limits {
            steps: 400,
            ..Limits::default()
        };
        let (_, _, region) = elaborated_with_region(&text, limits);
        held.push(region.bytes());
    }
    // 10^10000 is 33,220 bits, 4 KB: the check of the product holds the
    // numbers it read and made, and twice the digits is twice the bytes.
    assert!(held[1] < 128 * 1024, "{held:?}");
    assert!(held[1] < 5 * held[0] / 2, "{held:?}");
}

/// A number one step makes that the bytes of the check cannot hold is
/// refused where it is made (`Budget::Space`): a product of two numbers
/// the bound holds is made in one turn of the machine, before the bound
/// asked at the turns sees it, and a number grows past any table in a
/// few such steps.
#[test]
fn a_number_past_the_bound_of_space_is_refused_where_it_is_made() {
    let mut text = String::from(NUMBERS);
    // 10^200000 is 83 KB, its square 166 KB.
    writeln!(text, "big: Natural = {};", power_of_ten(200_000)).unwrap();
    text.push_str("square: Equal(half(natural_product(big, big)), 0) = .Reflexivity;\n");
    let limits = Limits {
        steps: 400,
        space: 128 * 1024,
        ..Limits::default()
    };
    let (all, _, _) = checked(&text, limits);
    let said = |found: &Elaborated| -> Vec<_> {
        found
            .diagnostics
            .iter()
            .map(|diagnostic| diagnostic.code.to_string())
            .collect()
    };
    let (big, square) = (&all[all.len() - 2], &all[all.len() - 1]);
    assert!(said(big).is_empty(), "{:?}", said(big));
    assert_eq!(said(square), vec!["LUS9002".to_owned()]);
}

/// A proof by computation over numbers costs the steps of its function,
/// each on the bits of its numbers: halving a power of two down to one
/// takes a step a bit, within one bound a bit at a size and at twice
/// it. Counted a unit at a time the power alone would be 2^2000 steps.
#[test]
fn a_computation_over_numbers_costs_its_steps_in_bits() {
    for bits in [2_000_u64, 4_000] {
        let mut text = String::from(NUMBERS);
        text.push_str(
            "halved = function (times: Natural, n: Natural) -> Natural {
    match times { .Zero { n } .Successor(fewer) { self(fewer, half(n)) } }
};
",
        );
        writeln!(
            text,
            "proved: Equal(halved({bits}, power_of_two({bits})), 1) = .Reflexivity;"
        )
        .unwrap();
        let limits = Limits {
            steps: 40 * bits,
            ..Limits::default()
        };
        elaborated_under(&text, limits);
    }
}

/// A list written as one literal is one node of the term and one run of
/// values, walked by a loop: a million items are checked on a stack that
/// may not grow, in steps and bytes that follow the items, where the
/// same list written with its constructors nests a level an item and is
/// refused on that stack at a few thousand.
#[test]
fn a_list_of_a_million_items_is_one_literal() {
    let fixed = |length: usize| Limits {
        stack: 0,
        steps: 4 * length as u64,
        space: 64 * length,
        ..Limits::default()
    };
    for length in [500_000, 1_000_000] {
        let mut text = String::from(NUMBERS);
        text.push_str("table: List(Natural) = [");
        for item in 0..length {
            write!(text, "{item}, ").unwrap();
        }
        text.push_str("];\n");
        let (all, _) = elaborated_under(&text, fixed(length));
        let block = all.last().unwrap().block().unwrap();
        // One structure an item, and the few of the type and the node.
        assert!(block.structures() < length + 16);
    }
    let length = 5_000;
    let mut text = String::from(NUMBERS);
    text.push_str("table: List(Natural) = ");
    for item in 0..length {
        write!(text, ".Prepend({item}, ").unwrap();
    }
    text.push_str(".Nil");
    text.push_str(&")".repeat(length));
    text.push_str(";\n");
    let (all, _, _) = checked(&text, fixed(length));
    assert!(!all.last().unwrap().diagnostics.is_empty());
}

/// A string is its bytes as the program wrote them (`language/values.md`,
/// Strings): where nothing runs it is `text_of` of those bytes, with no
/// zero added. No program of `tests/` can name `text_of`, which
/// `memory.lus` keeps private, so the bytes are read here.
#[test]
fn a_string_where_nothing_runs_is_its_bytes_with_no_zero() {
    let declarations = "#[role(Unit)] Unit = proposition type { () };
#[role(Empty)] Empty = proposition type { };
#[role(Equal)] Equal = proposition type (T: Type = _, left: T, right: T) { Reflexivity: Self(left, left) };
#[role(Natural)] Natural = type { Zero, Successor(predecessor: Self) };
#[role(List)] List = type (T: Type) { Nil, Prepend(head: T, tail: Self(T)) };
#[role(Pointer)] external Pointer: function (T: Type) -> free Type;
#[role(Sign)] Sign = ghost type { Unsigned, Signed };
#[role(Width)] Width = ghost type { Bits8, Bits16, Bits32, Bits64 };
#[role(FixedInteger)] external FixedInteger: function (sign: Sign, width: Width) -> free Type;
#[role(Text)] external Text: free Type;
#[role(text_of)] external text_of: ghost function (bytes: List(FixedInteger(.Unsigned, .Bits8))) -> Text;
#[role(text_address)] external text_address: function (bytes: constant List(FixedInteger(.Unsigned, .Bits8))) -> Pointer(Text);
";
    let written = |bytes: &str| {
        format!("{declarations}same: Equal(T = Text, \"ab\", text_of([{bytes}])) = .Reflexivity;\n")
    };
    elaborated(&written("97, 98"));
    let (refused, _, _) = checked(&written("97, 98, 0"), Limits::default());
    assert!(refused.iter().any(|found| !found.diagnostics.is_empty()));
}

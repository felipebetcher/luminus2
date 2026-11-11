//! The elaborator through its public interface: the grouping of a file,
//! what a block read of the blocks before it, and the site a value keeps
//! when it is written back.

use luminus_elaborator::{BlockSource, Elaborated, Names, blocks, elaborate};
use luminus_kernel::{Kernel, Limits, Part, Region};
use luminus_syntax::parse;
use luminus_terms::{Declaration, Form, Read, SequenceStatement};

const NATURALS: &str = "
Natural = type { Zero, Successor(predecessor: Self) };
add = function (a: Natural, b: Natural) -> Natural {
    match a { .Zero { b } .Successor(p) { .Successor(self(p, b)) } }
};
two: Natural = .Successor(.Successor(.Zero));
Sized = type (size: Natural) { Make };
four: Sized(.Successor(.Successor(two))) = .Make;
";

/// Elaborates a text, and has the kernel admit every block.
fn elaborated(text: &str) -> Vec<Elaborated> {
    let tree = parse(text.to_owned()).unwrap();
    assert!(tree.errors().is_empty());
    let statements: Vec<_> = tree.statements().collect();
    let mut names = Names::new();
    let mut region = Region::new();
    let mut kernel = Kernel::default();
    let mut all = Vec::new();
    for block in blocks(&statements) {
        let (found, used) = elaborate(&statements, &block, &names, region, Limits::default());
        region = used;
        assert!(found.diagnostics.is_empty() && found.whole);
        kernel.admit(found.block.clone().unwrap()).unwrap();
        names.add(&found);
        all.push(found);
    }
    all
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
fn what_a_block_read_of_another_is_told_by_its_part() {
    // The first compares two types by unfolding `add` and `two`; the
    // second only reads the type of `add`.
    let unfolds = format!("{NATURALS}sum: Sized(add(two, two)) = four;");
    let mentions = format!("{NATURALS}alias: function (a: Natural, b: Natural) -> Natural = add;");
    let body_read = |text: &str| {
        let all = elaborated(text);
        let add = all[1].block.clone().unwrap();
        let last = all.last().unwrap();
        let read = |part| {
            last.reads
                .iter()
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
    // The type of `same` is the `Natural` that the type of `two` mentions:
    // a site of the block of `two`, read under the mention of `two`.
    let text = format!(
        "{NATURALS}identity = function (T: Type, value: T) -> T {{ value }};
same = identity(_, two);"
    );
    let all = elaborated(&text);
    let block = all.last().unwrap().block.clone().unwrap();
    let member = block.members().next().unwrap();
    let Some(Declaration::Definition { type_, .. }) = block.declaration(member) else {
        panic!("`same` is a definition");
    };
    let Form::Mention(_, Some(site)) = block.form(type_) else {
        panic!("its type is a mention at a site");
    };
    assert!(block.path(site).is_some());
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
    // `after` mentions `even` once the block that hid it has ended.
    assert_eq!(
        blocks(&statements),
        [
            block(&[0]),
            block(&[2]),
            block(&[3]),
            block(&[4]),
            block(&[1, 5, 6]),
        ]
    );
}

/// A body of many statements is typed, written back, frozen and admitted
/// in loops: under the default bound of depth, which a nesting of one
/// level for each statement would pass.
#[test]
fn a_body_of_thousands_of_statements_nests_no_deeper_than_one() {
    use std::fmt::Write;
    let mut text = String::from(
        "Natural = type { Zero, Successor(predecessor: Self) };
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
    let block = all[2].block.as_ref().unwrap();
    let member = all[2].exports[0].member.unwrap();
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
Natural = type { Zero, Successor(predecessor: Self) };
Holds = type (f: function (n: Natural) -> Natural) { Held };
Pair = type { (low: Natural, high: Natural) };
pair = function (n: Natural) -> Pair { .(low = n, high = n) };
held = Holds(function (n) { m = Natural.Successor(n); .(low, high) = pair(m); high }).Held;
";
    let all = elaborated(text);
    let block = all[4].block.as_ref().unwrap();
    let member = all[4].exports[0].member.unwrap();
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
        writeln!(text, "    t{index} = step(t{});", index - 1).unwrap();
    }
    text.push_str("    match choice {\n");
    for branch in 0..branches {
        writeln!(text, "        .C{branch} {{ step(t{statements}) }}").unwrap();
    }
    text.push_str("    }\n};\n");
    let all = elaborated(&text);
    assert_eq!(all.len(), 4);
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
        "Natural = type { Zero, Successor(predecessor: Self) };
apply = function (T: Type = _, f: function (x: T) -> T, x: T) -> T { f(x) };
long = function (start: Natural) -> Natural {
    x0 = start;
",
    );
    let statements = 20_000;
    for index in 1..=statements {
        writeln!(
            text,
            "    x{index} = apply(function (n) {{ .Successor(n) }}, x{});",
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
step0: function (word: Word) -> Word;
",
    );
    for member in 1..MEMBERS {
        let before = member - 1;
        writeln!(
            text,
            "step{member} = function (word: Word) -> Word {{ step{before}(word) }};"
        )
        .unwrap();
    }
    let last = MEMBERS - 1;
    writeln!(
        text,
        "step0 = function (word) {{ step{last}(eat(make(word))) }};"
    )
    .unwrap();
    let all = elaborated(&text);
    let cycle = all.last().unwrap().block.clone().unwrap();
    let ranks: Vec<u32> = cycle
        .members()
        .map(|member| match cycle.acts(member) {
            Acts::Yes { rank } => rank.get(),
            Acts::No => 0,
        })
        .collect();
    let expected: Vec<u32> = (1..=MEMBERS as u32).collect();
    assert_eq!(ranks, expected);
}

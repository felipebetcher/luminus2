//! The elaborator through its public interface: the grouping of a file,
//! what a block read of the blocks before it, and the site a value keeps
//! when it is written back.

use luminus_elaborator::{BlockSource, Elaborated, Names, blocks, elaborate};
use luminus_kernel::{Kernel, Limits, Part, Region};
use luminus_syntax::parse;
use luminus_terms::{Declaration, Form, Read};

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

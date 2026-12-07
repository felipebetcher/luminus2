//! The rules through its public interface: the rules run by someone who
//! has unknowns.

use luminus_rules::ConversionReads;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::{
    Admissions, Blocked, Check, Conversion, End, Environment, Fault, Fresh, Levels, Limits,
    Refusal, Region, Value, Wrong, attempt,
};
use luminus_rules_block_in_work::layer::ReadsWork;
use luminus_rules_block_in_work::run::Given;
use luminus_rules_typing::rules_only::CheckedEntriesForRules;
use luminus_structures::Map;
use luminus_terms::{
    Binder, Block, Declaration, Default, Inferable, Kind, Measure, Member, Read, Target, Term,
    TermBuilder, Variable,
};
use luminus_universe_levels::LeastRanks;
use std::sync::Arc;

fn frozen(builder: TermBuilder) -> Block {
    builder.freeze().unwrap()
}

/// The block of a builder, frozen and shared.
fn shared(builder: TermBuilder) -> Arc<Block> {
    Arc::new(frozen(builder))
}

fn binder(type_: Term) -> Binder {
    Binder {
        type_,
        name: None,
        mark: None,
        constant: false,
        default: Default::Written,
    }
}

/// `function (binders) -> result`, for types that mention no binder.
fn arrow(builder: &mut TermBuilder, types: &[Term], result: Term) -> Term {
    let binders: Vec<(Variable, Binder)> = types
        .iter()
        .map(|type_| (builder.bind(), binder(*type_)))
        .collect();
    builder.function_type(Kind::Erased, &binders, result).term()
}

fn plain_type(builder: &mut TermBuilder) -> Term {
    let site = builder.site();
    builder.sort(None, Some(site)).term()
}

/// `Natural = type { Zero, Successor(predecessor: Self) }`.
struct Naturals {
    block: Arc<Block>,
    natural: Member,
    zero: Member,
    successor: Member,
}

fn naturals() -> Naturals {
    let mut builder = TermBuilder::new();
    let (natural, zero, successor) = (builder.reserve(), builder.reserve(), builder.reserve());
    let type_ = plain_type(&mut builder);
    builder.former(natural, type_, 0, None);
    let itself = builder.mention(Target::Own(natural), None);
    builder.constructor(zero, natural, itself, Some("Zero"));
    let successor_type = arrow(&mut builder, &[itself.term()], itself.term());
    builder.constructor(successor, natural, successor_type, Some("Successor"));
    let block = shared(builder);
    Naturals {
        block,
        natural,
        zero,
        successor,
    }
}

impl Naturals {
    fn type_<'s>(&'s self, builder: &mut TermBuilder<'s>) -> Inferable {
        let target = builder.import(&self.block, self.natural);
        builder.mention(target, None)
    }

    fn number<'s>(&'s self, builder: &mut TermBuilder<'s>, number: u32) -> Inferable {
        let zero = builder.import(&self.block, self.zero);
        let successor = builder.import(&self.block, self.successor);
        let successor = builder.mention(successor, None);
        let mut term = builder.mention(zero, None);
        for _ in 0..number {
            term = builder.application(successor, &[term.term()]);
        }
        term
    }
}

/// `add = function (a: Natural, b: Natural) -> Natural { match a { .Zero {
/// b } .Successor(p) { .Successor(add(p, b)) } } }`.
fn addition(naturals: &Naturals) -> (Arc<Block>, Member) {
    let (block, add) = addition_by(naturals, &[Measure::Parameter(0)]);
    (Arc::new(block), add)
}

/// The same, stated to end by a list.
fn addition_by(naturals: &Naturals, order: &[Measure]) -> (Block, Member) {
    let mut builder = TermBuilder::new();
    let add = builder.reserve();
    let natural = naturals.type_(&mut builder);
    let type_ = arrow(
        &mut builder,
        &[natural.term(), natural.term()],
        natural.term(),
    );

    let (a, b) = (builder.bind(), builder.bind());
    let scrutinee = builder.variable(a);
    let scrutinized = builder.bind();
    let motive = builder.branch(&[(scrutinized, None)], natural);
    let b_term = builder.variable(b);
    let zero = builder.branch(&[], b_term);
    let p = builder.bind();
    let itself = builder.mention(Target::Own(add), None);
    let (p_term, b_term) = (builder.variable(p), builder.variable(b));
    let rest = builder.application(itself, &[p_term.term(), b_term.term()]);
    let successor = builder.import(&naturals.block, naturals.successor);
    let successor = builder.mention(successor, None);
    let next = builder.application(successor, &[rest.term()]);
    let successor = builder.branch(&[(p, None)], next);
    let chosen = builder.case(luminus_terms::CaseBound {
        scrutinee,
        motive,
        arms: luminus_terms::ArmsBound::Constructors {
            branches: std::collections::BTreeMap::from([
                (
                    luminus_rules::enumerations::NaturalForm::Zero.number(),
                    zero,
                ),
                (
                    luminus_rules::enumerations::NaturalForm::Successor.number(),
                    successor,
                ),
            ]),
            default: None,
        },
    });
    let body = builder.function(
        Kind::Erased,
        &[(a, binder(natural.term())), (b, binder(natural.term()))],
        chosen,
    );
    builder.define(add, type_, body);
    builder.close_cycle(&[(add, order, Box::default())]);
    (frozen(builder), add)
}

/// The term of each value the test may solve an unknown to: the test
/// drives the rules with unknowns, and holds this beside its check.
type Terms = Map<Value, Inferable>;

/// What conversion left blocked, gone on from as the test solves: a pair
/// whose unknown stands alone against a value the test gave a term for
/// is solved to it, and the rest is left.
fn solved(check: &mut Check<'_>, terms: &Terms, blocked: Blocked) -> Conversion {
    let mut left = Vec::new();
    for pair in check.converting().blocked_pairs(blocked) {
        let solution = pair
            .headed()
            .and_then(|(_, _, other)| terms.get(&other).copied());
        match (pair.headed(), solution) {
            (Some((unknown, value, _)), Some(solution))
                if value.as_it_stands().unknown().is_some() =>
            {
                check.typing().give_checked(unknown, solution).unwrap();
            }
            _ => left.push(pair),
        }
    }
    check.converting().of_pairs(left)
}

/// Whether two values convert, what conversion left blocked gone on
/// from by the test (`solved`).
fn converted(
    check: &mut Check<'_>,
    terms: &Terms,
    left: Value,
    right: Value,
) -> Result<Conversion, Wrong> {
    Ok(match check.converting().conversion_asked(left, right)? {
        Conversion::Blocked(blocked) => solved(check, terms, blocked),
        answer @ (Conversion::Equal | Conversion::Apart(_)) => answer,
    })
}

#[test]
fn a_comparison_waits_on_an_unknown_and_one_given_up_leaves_nothing() {
    let naturals = naturals();
    let (add_block, add) = addition(&naturals);

    let mut builder = TermBuilder::new();
    let (unknown, unknown_term) = builder.unknown();
    let zero = naturals.number(&mut builder, 0);
    let one = naturals.number(&mut builder, 1);
    let natural = naturals.type_(&mut builder);
    let add = builder.import(&add_block, add);
    let add = builder.mention(add, None);
    let sum = builder.application(add, &[unknown_term.term(), zero.term()]);

    let mut check = checked(builder);
    let natural = value_of(&mut check, natural.term());
    check.declare_entry(unknown, natural).unwrap();
    let mut terms = Terms::default();
    let mut value = |term: Inferable| {
        let value = check.evaluate(term.term(), Environment::EMPTY).unwrap();
        terms.insert(value, term);
        value
    };
    let (unknown_value, zero, one, sum) =
        (value(unknown_term), value(zero), value(one), value(sum));

    // `add(?, 0)` against `0` waits on the unknown the `match` looks at.
    let Ok(Conversion::Blocked(blocked)) = converted(&mut check, &terms, sum, zero) else {
        panic!("the sum does not wait");
    };
    assert_eq!(check.first_waits_on(blocked), Some(unknown));

    // Conversion alone solves nothing: the unknown against `0` is a pair
    // it gives back.
    let Ok(Conversion::Blocked(blocked)) = check.converting().conversion_asked(unknown_value, zero)
    else {
        panic!("the unknown against a number does not wait");
    };
    let pairs = check.converting().blocked_pairs(blocked);
    assert_eq!(pairs.len(), 1);
    assert_eq!(pairs[0].sides(), (unknown_value, zero));
    assert!(check.writer().solution(unknown).is_none());

    // With the unknown given `0`, the sum is `0`.
    given_up(&mut check, |check| {
        assert_eq!(
            converted(check, &terms, unknown_value, zero),
            Ok(Conversion::Equal)
        );
        assert_eq!(converted(check, &terms, sum, zero), Ok(Conversion::Equal));
    });

    // Given up, which takes the value back, and given `1` instead: the
    // sum is `1`, and nothing the first attempt computed or found equal
    // is left.
    assert!(check.writer().solution(unknown).is_none());
    assert_eq!(
        converted(&mut check, &terms, unknown_value, one),
        Ok(Conversion::Equal)
    );
    assert!(matches!(
        converted(&mut check, &terms, sum, zero),
        Ok(Conversion::Apart(_))
    ));
    assert_eq!(
        converted(&mut check, &terms, sum, one),
        Ok(Conversion::Equal)
    );
}

/// Runs `inside` as an attempt given up (`luminus_rules::attempt`).
fn given_up<'s, T>(check: &mut Check<'s>, inside: impl FnOnce(&mut Check<'s>) -> T) -> T {
    attempt(check, luminus_rules::Kind::Trial, |check| {
        (End::GiveUp(Levels::Back), inside(check))
    })
}

/// The value of a closed term.
fn value_of<'s>(check: &mut Check<'s>, term: Term) -> Value {
    check.evaluate(term, Environment::EMPTY).unwrap()
}

/// The check of a block with a member `T`, a `type` with no
/// constructor, and an unknown, by the test's run.
fn with_a_type(builder: TermBuilder<'_>) -> Check<'_> {
    checked(builder)
}

/// That a value waits is told again only while the unknowns it read
/// have no solution (`Answers::get`): `match same(?) { .Zero { 1 }
/// .Successor(p) { 0 } }`, where `same` unfolds only on a closed
/// argument, waits on the unknown; once it is solved to `0` its weak
/// head is `1`, which a rule that branches on the head reads.
#[test]
fn a_value_found_to_wait_opens_once_what_it_read_is_solved() {
    let naturals = naturals();
    let mut builder = TermBuilder::new();
    let same = builder.reserve();
    let natural = naturals.type_(&mut builder);
    let type_ = arrow(&mut builder, &[natural.term()], natural.term());
    let n = builder.bind();
    let n_term = builder.variable(n);
    let body = builder.function(Kind::Erased, &[(n, binder(natural.term()))], n_term);
    builder.define(same, type_, body);
    builder.state_only_when_closed(same);
    builder.close_cycle(&[(same, &[], Box::default())]);
    let same_block = shared(builder);

    let mut builder = TermBuilder::new();
    let (unknown, unknown_term) = builder.unknown();
    let zero = naturals.number(&mut builder, 0);
    let one = naturals.number(&mut builder, 1);
    let natural = naturals.type_(&mut builder);
    let same = builder.import(&same_block, same);
    let same = builder.mention(same, None);
    let called = builder.application(same, &[unknown_term.term()]);
    let scrutinized = builder.bind();
    let motive = builder.branch(&[(scrutinized, None)], natural);
    let at_zero = builder.branch(&[], one);
    let p = builder.bind();
    let at_successor = builder.branch(&[(p, None)], zero);
    let chosen = builder.case(luminus_terms::CaseBound {
        scrutinee: called,
        motive,
        arms: luminus_terms::ArmsBound::Constructors {
            branches: std::collections::BTreeMap::from([
                (
                    luminus_rules::enumerations::NaturalForm::Zero.number(),
                    at_zero,
                ),
                (
                    luminus_rules::enumerations::NaturalForm::Successor.number(),
                    at_successor,
                ),
            ]),
            default: None,
        },
    });
    let mut check = checked(builder);
    let natural = value_of(&mut check, natural.term());
    check.declare_entry(unknown, natural).unwrap();
    let one = value_of(&mut check, one.term());
    let chosen = value_of(&mut check, chosen.term());
    assert!(
        check
            .converting()
            .weak_head(chosen)
            .unwrap()
            .as_it_stands()
            .neutral()
            .is_some()
    );
    check.typing().give_checked(unknown, zero).unwrap();
    let opened = check.converting().weak_head(chosen).unwrap();
    assert!(
        check
            .converting()
            .settled_head(opened)
            .unwrap()
            .neutral()
            .is_none()
    );
    assert_eq!(
        check.converting().conversion_asked(opened, one),
        Ok(Conversion::Equal)
    );
}

/// What an attempt given up forced is not read after it, whether the
/// term was first asked inside it (the memo of `Nodes::suspended` is
/// cut back) or before it (the trail empties the cell): an unknown
/// solved one way inside the attempt and another way after it gives the
/// second.
#[test]
fn a_value_forced_in_an_attempt_given_up_is_forced_again() {
    let naturals = naturals();
    let (add_block, add) = addition(&naturals);
    let mut builder = TermBuilder::new();
    let (unknown, unknown_term) = builder.unknown();
    let zero = naturals.number(&mut builder, 0);
    let one = naturals.number(&mut builder, 1);
    let add = builder.import(&add_block, add);
    let add = builder.mention(add, None);
    let sum = builder.application(add, &[unknown_term.term(), zero.term()]);
    let held = builder.tuple(&[sum.term()]);
    let held_zero = builder.tuple(&[zero.term()]);
    let held_one = builder.tuple(&[one.term()]);
    let natural = naturals.type_(&mut builder);
    let mut check = checked(builder);
    let natural = value_of(&mut check, natural.term());
    check.declare_entry(unknown, natural).unwrap();
    let (zero_value, one_value) = (
        value_of(&mut check, zero.term()),
        value_of(&mut check, one.term()),
    );
    let (held_zero, held_one) = (
        value_of(&mut check, held_zero),
        value_of(&mut check, held_one),
    );
    // `(add(?, 0),)` before the attempt: its field is suspended.
    let held = value_of(&mut check, held);

    given_up(&mut check, |check| {
        check.typing().give_checked(unknown, one).unwrap();
        let inside = value_of(check, unknown_term.term());
        assert_eq!(
            check.converting().conversion_asked(inside, one_value),
            Ok(Conversion::Equal)
        );
        assert_eq!(
            check.converting().conversion_asked(held, held_one),
            Ok(Conversion::Equal)
        );
    });

    check.typing().give_checked(unknown, zero).unwrap();
    let after = value_of(&mut check, unknown_term.term());
    assert_eq!(
        check.converting().conversion_asked(after, zero_value),
        Ok(Conversion::Equal)
    );
    assert_eq!(
        check.converting().conversion_asked(held, held_zero),
        Ok(Conversion::Equal)
    );
}

/// An open entry is given its value once, by the rules, which read the
/// value in the entry's scope: they refuse an unknown that is no open
/// entry, a second value, a value of another type and one that reads a
/// binder opened after the entry was made, gives nothing where the check
/// of the value waits on another entry, takes back what a checkpoint
/// given up gave or made, and gives up an entry no term holds.
#[test]
fn an_open_entry_is_given_one_value_of_its_type_in_its_scope() {
    let naturals = naturals();
    let mut builder = TermBuilder::new();
    let (entry, _) = builder.unknown();
    let (other, _) = builder.unknown();
    let (no_row, _) = builder.unknown();
    let (made_given_up, _) = builder.unknown();
    let (of_a_type, of_a_type_term) = builder.unknown();
    let (waiting, _) = builder.unknown();
    let sort = builder.sort(None, None);
    let zero = naturals.number(&mut builder, 0);
    let one = naturals.number(&mut builder, 1);
    let natural = naturals.type_(&mut builder);
    let bound = builder.bind();
    let deeper = builder.variable(bound);
    let mut check = with_a_type(builder);
    let natural_value = value_of(&mut check, natural.term());
    check.declare_entry(entry, natural_value).unwrap();
    check.declare_entry(other, natural_value).unwrap();
    assert_eq!(check.entries().open, 2);

    // An unknown with no row is no open entry; a row is made once.
    let not_open = Err(Wrong::Given(Given::NotOpen).into());
    assert_eq!(check.typing().give_checked(no_row, zero), not_open);
    assert!(matches!(
        check.declare_entry(entry, natural_value),
        Err(Wrong::Malformed(_))
    ));

    // A value of another type, and one that reads a binder opened after
    // the entry, are refused, and the entry stays open.
    assert_eq!(
        check.typing().give_checked(entry, natural),
        Err(Wrong::Given(Given::Type).into())
    );
    assert_eq!(
        check.typing().give_checked(entry, deeper),
        Err(Wrong::Given(Given::OutOfScope).into())
    );
    assert_eq!(check.entries().open, 2);

    // Given once, and refused a second value.
    assert_eq!(check.typing().give_checked(entry, zero), Ok(()));
    assert_eq!(check.writer().solution(entry), Some(zero.term()));
    assert_eq!(
        check.typing().give_checked(entry, one),
        Err(Wrong::Given(Given::Twice).into())
    );
    assert_eq!(check.entries().open, 1);

    // An attempt given up takes back what it gave, and gives up the
    // entries it made, which nothing may give a value then.
    given_up(&mut check, |check| {
        assert_eq!(check.typing().give_checked(other, one), Ok(()));
        check.declare_entry(made_given_up, natural_value).unwrap();
        assert_eq!(check.entries().open, 1);
    });
    assert_eq!(check.writer().solution(other), None);
    assert_eq!(check.entries().open, 1);
    assert_eq!(check.typing().give_checked(made_given_up, zero), not_open);

    // An entry given up outside an attempt is open no more, and may be
    // given nothing; one with a value is not given up.
    assert_eq!(
        check.typing().give_up_entry(entry),
        Err(Wrong::Given(Given::Twice))
    );
    assert_eq!(check.typing().give_up_entry(other), Ok(()));
    assert_eq!(check.entries().open, 0);
    assert_eq!(check.typing().give_checked(other, zero), not_open);

    // A value whose type is not known while another entry is open is
    // given nothing: the answer is what its check waits on.
    let sort_value = value_of(&mut check, sort.term());
    check.declare_entry(of_a_type, sort_value).unwrap();
    let open_type = value_of(&mut check, of_a_type_term.term());
    check.declare_entry(waiting, open_type).unwrap();
    assert_eq!(check.entries().open, 2);
    assert_eq!(
        check.typing().give_checked(waiting, zero),
        Err(Refusal::Stuck(of_a_type))
    );
    assert_eq!(check.writer().solution(waiting), None);
    assert_eq!(check.entries().open, 2);
    assert_eq!(check.typing().give_checked(of_a_type, natural), Ok(()));
    assert_eq!(check.typing().give_checked(waiting, zero), Ok(()));
    assert_eq!(check.entries().open, 0);
}

/// The writer leaves a check only frozen, and a block with an entry
/// open is not admitted: it gives up what it left open first, and then
/// freezes.
#[test]
fn a_block_with_an_entry_open_does_not_freeze() {
    let naturals = naturals();
    // A member `zero: Natural = 0` beside an entry of `Natural` no term
    // holds, given its row.
    let with_an_entry = || {
        let mut builder = TermBuilder::new();
        let (entry, _) = builder.unknown();
        let natural = naturals.type_(&mut builder);
        let zero = naturals.number(&mut builder, 0);
        let member = builder.reserve();
        builder.define(member, natural, zero);
        let mut check = with_a_type(builder);
        let natural = value_of(&mut check, natural.term());
        check.declare_entry(entry, natural).unwrap();
        check
    };
    // Admitted, it is not: it freezes only once what it left open is
    // given up, and stands nowhere.
    let (frozen, _) = admitted(with_an_entry());
    assert!(frozen.is_ok_and(|frozen| frozen.shown.admitted.is_err()));
    // Where an error was said of it, it freezes, and is not admitted.
    let mut check = with_an_entry();
    let mut said = check.errors_said().unwrap();
    said.note();
    let (frozen, _) = check
        .block_ends()
        .admit(&mut Admissions::default(), &[], said, &no_lemmas());
    assert!(frozen.is_ok_and(|frozen| frozen.shown.admitted.is_err()));
}

/// The rules a block's lemmas are asked against where none is in force.
fn no_lemmas() -> luminus_rules::Lemmas<'static> {
    static FILE: std::sync::LazyLock<luminus_rules::Rules> =
        std::sync::LazyLock::new(luminus_rules::Rules::default);
    static BEYOND: std::sync::LazyLock<luminus_rules::RulesByBlock> =
        std::sync::LazyLock::new(luminus_rules::RulesByBlock::default);
    static BLOCKS: std::sync::LazyLock<luminus_structures::Map<usize, u32>> =
        std::sync::LazyLock::new(luminus_structures::Map::default);
    luminus_rules::Lemmas {
        file: &FILE,
        beyond: &BEYOND,
        module: (0, std::sync::Arc::from("")),
        file_blocks: &BLOCKS,
        elsewhere: luminus_structures::Map::default(),
    }
}

/// A check ended and admitted, where no error was said of it.
fn admitted(
    mut check: Check<'_>,
) -> (
    Result<luminus_rules::Frozen, luminus_rules::NotFrozen>,
    Region,
) {
    let said = check.errors_said().unwrap();
    check
        .block_ends()
        .admit(&mut Admissions::default(), &[], said, &no_lemmas())
}

/// A check of a block written by hand, which keeps the facts about
/// levels it is asked.
fn checked(builder: TermBuilder<'_>) -> Check<'_> {
    Check::over(
        builder,
        Region::new(),
        Limits::default(),
        LeastRanks::new(Limits::default().steps),
        luminus_rules::InForceForBlock::default(),
    )
}

/// What the replay of the statement in work refuses, where it ends with
/// no body.
fn settled(check: &mut Check<'_>) -> Result<Vec<Fault>, Wrong> {
    check.statement_ends(&[]).and_then(|ended| ended.faults)
}

#[test]
fn a_part_stands_twice_only_where_nothing_is_counted() {
    let mut check = checked(TermBuilder::new());

    // Walked where its uses count, a part stands once.
    let counted = check.typing().sort(Fresh::NEW, None, false).unwrap();
    assert!(matches!(
        check.typing().again(&counted),
        Err(Wrong::Misplaced)
    ));

    // Walked as a part, its events stand where it is taken, once.
    let apart = luminus_rules::Typing::part(&mut check, |check| {
        check.typing().sort(Fresh::NEW, None, false)
    })
    .unwrap();
    assert!(matches!(
        check.typing().again(&apart),
        Err(Wrong::Misplaced)
    ));

    // Walked where nothing is counted, it has no events, and stands again.
    let declaring = check.typing().declared_type();
    let erased = check.typing().sort(Fresh::NEW, None, false).unwrap();
    let erased = declaring.answer(&mut check.typing(), erased).unwrap();
    assert!(check.typing().again(&erased).is_ok());
}

/// Dropped with neither, a walked part would leave its events counted
/// nowhere while its term may stand in the block: a fault of the driver,
/// which the replay refuses in every build.
#[test]
fn a_part_walked_and_dropped_is_a_fault_of_the_driver() {
    let mut check = checked(TermBuilder::new());
    let dropped = luminus_rules::Typing::part(&mut check, |check| {
        // An event logged: a subject no rule takes stands as nothing.
        let _subject = check.counting().subject();
        check.typing().sort(Fresh::NEW, None, false)
    })
    .unwrap();
    drop(dropped);
    assert!(matches!(settled(&mut check), Err(Wrong::PartDropped)));
}

#[test]
fn a_part_walked_is_taken_or_given_up() {
    let mut check = checked(TermBuilder::new());
    // Given up, they stand nowhere, said so.
    let given_up = luminus_rules::Typing::part(&mut check, |check| {
        // An event logged: a subject no rule takes stands as nothing.
        let _subject = check.counting().subject();
        check.typing().sort(Fresh::NEW, None, false)
    })
    .unwrap();
    check.typing().given_up(given_up);
    assert!(settled(&mut check).is_ok());

    // Walked aside, they stand nowhere at once, and the answer is the
    // walk's alone.
    let sort = luminus_rules::Typing::aside(&mut check, |check| {
        // An event logged: a subject no rule takes stands as nothing.
        let _subject = check.counting().subject();
        check
            .typing()
            .sort(Fresh::NEW, None, false)
            .map(|typed| typed.type_())
    })
    .unwrap();
    assert!(
        check
            .converting()
            .settled_head(sort)
            .unwrap()
            .sort_parts()
            .is_some()
    );
    assert!(settled(&mut check).is_ok());
}

/// A bracket is one function of the rules, which closes it whatever the
/// driver's code answered. A member settled inside the driver's code,
/// where the bracket is still open, is a fault of the driver, which the
/// replay refuses in every build.
#[test]
fn a_member_settled_inside_a_bracket_is_a_fault_of_the_driver() {
    let new = || checked(TermBuilder::new());
    let mut check = new();
    let inside = luminus_rules::Typing::aside(&mut check, |check| settled(check));
    assert!(matches!(inside, Err(Wrong::LeftOpen)));

    // Closed in turn, whatever the code inside answered.
    let mut check = new();
    let failed = luminus_rules::Typing::aside(&mut check, |check| {
        luminus_rules::Typing::at_last(check, |_| Err::<(), _>(Wrong::malformed()))
    });
    assert!(failed.is_err());
    assert!(settled(&mut check).is_ok());
}

#[test]
fn a_frozen_block_reads_as_it_was_written() {
    let naturals = naturals();
    let Some((_, former, number, _)) = naturals
        .block
        .declaration(naturals.successor)
        .and_then(Declaration::constructor)
    else {
        panic!("the successor is a constructor");
    };
    assert_eq!(
        (former, number),
        (
            naturals.natural,
            luminus_rules::enumerations::NaturalForm::Successor.number()
        )
    );
    assert_eq!(
        naturals.block.constructors(naturals.natural),
        [naturals.zero, naturals.successor]
    );
}

/// What a rule hands out inside an attempt names what the attempt made:
/// where the attempt is given up, a rule refuses it, and where it is
/// kept, a rule takes it.
#[test]
fn a_part_made_in_an_attempt_given_up_is_refused() {
    let naturals = naturals();
    let mut builder = TermBuilder::new();
    let natural = naturals.type_(&mut builder);
    let mut check = with_a_type(builder);
    let natural = value_of(&mut check, natural.term());
    let inside = given_up(&mut check, |check| {
        check.writing().written_typed(natural).unwrap()
    });
    let member = check.reserve_member();
    assert_eq!(check.declare(member, &inside), Err(Wrong::Misplaced.into()));
    let outside = attempt(&mut check, luminus_rules::Kind::Trial, |check| {
        (End::Keep, check.writing().written_typed(natural).unwrap())
    });
    assert_eq!(check.declare(member, &outside), Ok(()));
}

/// A `Began` is taken once, and only while it is the innermost open: one
/// made before another that is open still is refused, so what was walked
/// since it is the part it was made for.
#[test]
fn an_older_began_is_refused_while_a_newer_one_is_open() {
    let mut check = with_a_type(TermBuilder::new());
    let older = check.counting().began();
    let newer = check.counting().began();
    assert_eq!(check.counting().began_unused(older), Err(Wrong::Misplaced));
    assert_eq!(check.counting().began_unused(newer), Ok(()));
}

/// A comparison a question left blocked that its asker goes on past is
/// owed by the check: it is discharged only where conversion finds it
/// equal, owed again where an attempt that discharged it is given up,
/// and asked once more where the block ends, which refuses the block
/// where it is not equal (`owed.rs`).
#[test]
fn a_comparison_gone_on_past_is_owed_until_conversion_finds_it_equal() {
    let naturals = naturals();
    // A member `zero: Natural = 0`, and an entry of `Natural` no term
    // holds, compared with `0`.
    let with_an_entry = |given: u32| {
        let mut builder = TermBuilder::new();
        let (entry, entry_term) = builder.unknown();
        let natural = naturals.type_(&mut builder);
        let zero = naturals.number(&mut builder, 0);
        let given = naturals.number(&mut builder, given);
        let member = builder.reserve();
        builder.define(member, natural, zero);
        let mut check = with_a_type(builder);
        let natural = value_of(&mut check, natural.term());
        check.declare_entry(entry, natural).unwrap();
        let (entry_value, zero_value) = (
            value_of(&mut check, entry_term.term()),
            value_of(&mut check, zero.term()),
        );
        // Gone on past while it is blocked: owed.
        let fitted = check.typing().fits(entry_value, zero_value).unwrap();
        assert_eq!(fitted.waiting().len(), 1);
        let ((), owed) = fitted.answered(&mut check.typing()).unwrap();
        let Some(Some(owed)) = owed.first().copied() else {
            panic!("a comparison still blocked is not owed");
        };
        assert!(check.typing().still_owed(&owed));
        // An attempt that solves the entry to `0` discharges it, and
        // given up, owes it again.
        given_up(&mut check, |check| {
            check.typing().give_checked(entry, zero).unwrap();
            let asked = check.typing().owed_asked(owed).unwrap();
            assert!(asked.waiting().is_empty());
            assert!(!check.typing().still_owed(&owed));
        });
        assert!(check.typing().still_owed(&owed));
        // Given a value and never asked again: the end of the block asks.
        check.typing().give_checked(entry, given).unwrap();
        let said = check.errors_said().unwrap();
        (check.block_ends(), said)
    };
    let (judged, said) = with_an_entry(1);
    assert!(
        judged
            .end()
            .comparisons
            .is_err_and(|unmet| unmet.reason == Wrong::Mismatch)
    );
    assert!(
        judged
            .end()
            .refused()
            .is_some_and(|refused| refused.reason == Wrong::Mismatch)
    );
    let (frozen, _) = judged.admit(&mut Admissions::default(), &[], said, &no_lemmas());
    assert!(frozen.is_ok_and(|frozen| frozen.shown.admitted.is_err()));
    // Given the value it is equal to, the end of the block finds it so.
    assert!(with_an_entry(0).0.end().comparisons.is_ok());
}

/// The type a rule asks a part at holds the attempt it was made in: one
/// made in an attempt given up is refused where a rule takes it.
#[test]
fn a_type_asked_in_an_attempt_given_up_is_refused() {
    let naturals = naturals();
    let mut builder = TermBuilder::new();
    let natural = naturals.type_(&mut builder);
    let mut check = with_a_type(builder);
    let natural = value_of(&mut check, natural.term());
    let expected = given_up(&mut check, |check| check.typing().as_type(natural).unwrap());
    assert!(matches!(
        check.typing().hole(expected),
        Err(Refusal::Wrong(Wrong::Misplaced))
    ));
    let expected = check.typing().as_type(natural).unwrap();
    assert!(check.typing().hole(expected).is_ok());
}

/// A step a rule hands its driver holds the attempt it was made in
/// (`luminus_rules_typing`, `in_attempt.rs`): a binding whose type is not
/// written, a step asked of no type, made in an attempt given up, is
/// refused before it leaves a position the count no longer holds; and
/// so is a sequence opened there.
#[test]
fn a_step_of_an_attempt_given_up_is_refused() {
    let mut check = checked(TermBuilder::new());
    let (declaring, sequence) = given_up(&mut check, |check| {
        (
            check.typing().bind_type(Fresh::NEW, None, false),
            check.typing().sequence(Fresh::NEW, None, 1),
        )
    });
    assert!(matches!(
        declaring.answer(&mut check.typing(), None),
        Err(Refusal::Wrong(Wrong::Misplaced))
    ));
    let result = check.typing().sort(Fresh::NEW, None, false).unwrap();
    assert!(matches!(
        check.typing().sequence_ends(Fresh::NEW, sequence, result),
        Err(Refusal::Wrong(Wrong::Misplaced))
    ));
}

/// An attempt is a bracket (`luminus_rules_typing`, `layer.rs`): a statement
/// cannot end inside one (`LeftOpen`), and where it ends no attempt is
/// open, so the statement ends after it.
#[test]
fn a_statement_does_not_end_inside_an_attempt() {
    let mut check = checked(TermBuilder::new());
    let inside = given_up(&mut check, |check| {
        assert_eq!(check.work_kept().attempts(), 1);
        settled(check)
    });
    assert!(matches!(inside, Err(Wrong::LeftOpen)));
    assert_eq!(check.work_kept().attempts(), 0);
    assert!(settled(&mut check).is_ok());
}

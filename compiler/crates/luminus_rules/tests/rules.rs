//! The rules through its public interface: the rules run by someone who
//! has unknowns.
use luminus_levels::LeastRanks;
use luminus_rules::{
    Admissions, Blocked, Check, Conversion, Environment, Fault, Fresh, Given, Limits, Refusal,
    Region, Showing, Value, Writer, Wrong,
};
use luminus_structures::Map;
use luminus_terms::{
    Binder, Block, Declaration, Default, Kind, Measure, Member, Read, Target, Term, TermBuilder,
    Variable,
};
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
    builder.function_type(Kind::Erased, &binders, result)
}

fn plain_type(builder: &mut TermBuilder) -> Term {
    let site = builder.site();
    builder.sort(None, Some(site))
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
    builder.constructor(zero, natural, itself);
    let successor_type = arrow(&mut builder, &[itself], itself);
    builder.constructor(successor, natural, successor_type);
    let block = shared(builder);
    Naturals {
        block,
        natural,
        zero,
        successor,
    }
}

impl Naturals {
    fn type_<'s>(&'s self, builder: &mut TermBuilder<'s>) -> Term {
        let target = builder.import(&self.block, self.natural);
        builder.mention(target, None)
    }

    fn number<'s>(&'s self, builder: &mut TermBuilder<'s>, number: u32) -> Term {
        let zero = builder.import(&self.block, self.zero);
        let successor = builder.import(&self.block, self.successor);
        let successor = builder.mention(successor, None);
        let mut term = builder.mention(zero, None);
        for _ in 0..number {
            term = builder.application(successor, &[term]);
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
    let type_ = arrow(&mut builder, &[natural, natural], natural);

    let (a, b) = (builder.bind(), builder.bind());
    let scrutinee = builder.variable(a);
    let scrutinized = builder.bind();
    let motive = builder.branch(&[(scrutinized, None)], natural);
    let b_term = builder.variable(b);
    let zero = builder.branch(&[], b_term);
    let p = builder.bind();
    let itself = builder.mention(Target::Own(add), None);
    let (p_term, b_term) = (builder.variable(p), builder.variable(b));
    let rest = builder.application(itself, &[p_term, b_term]);
    let successor = builder.import(&naturals.block, naturals.successor);
    let successor = builder.mention(successor, None);
    let next = builder.application(successor, &[rest]);
    let successor = builder.branch(&[(p, None)], next);
    let chosen = builder.match_(scrutinee, motive, &[(0, zero), (1, successor)], None);
    let body = builder.function(
        Kind::Erased,
        &[(a, binder(natural)), (b, binder(natural))],
        chosen,
    );
    builder.define(add, type_, body);
    builder.close_cycle(&[(add, order, Box::default())]);
    (frozen(builder), add)
}

/// The term of each value the test may solve an unknown to: the test
/// drives the rules with unknowns, and holds this beside its check.
type Terms = Map<Value, Term>;

/// What conversion left blocked, gone on from as the test solves: a pair
/// whose unknown stands alone against a value the test gave a term for
/// is solved to it, and the rest is left.
fn solved(check: &mut Check<'_>, terms: &Terms, blocked: Blocked) -> Conversion {
    let mut left = Vec::new();
    for pair in check.blocked_pairs(blocked) {
        let solution = pair
            .headed()
            .and_then(|(_, _, other)| terms.get(&other).copied());
        match (pair.headed(), solution) {
            (Some((unknown, Value::Unknown(_), _)), Some(solution)) => {
                check
                    .give_entry(unknown, solution, Showing::nothing())
                    .unwrap();
            }
            _ => left.push(pair),
        }
    }
    check.of_pairs(left)
}

/// Whether two values convert, what conversion left blocked gone on
/// from by the test (`solved`).
fn converted(
    check: &mut Check<'_>,
    terms: &Terms,
    left: Value,
    right: Value,
) -> Result<Conversion, Wrong> {
    Ok(match check.conversion_asked(left, right)? {
        Conversion::Blocked(blocked) => solved(check, terms, blocked),
        answer => answer,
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
    let sum = builder.application(add, &[unknown_term, zero]);

    let mut check = checked(Writer::over(builder));
    let natural = value_of(&mut check, natural);
    check.declare_entry(unknown, natural).unwrap();
    let mut terms = Terms::default();
    let mut value = |term| {
        let value = check.evaluate(term, Environment::EMPTY).unwrap();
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
    let Ok(Conversion::Blocked(blocked)) = check.conversion_asked(unknown_value, zero) else {
        panic!("the unknown against a number does not wait");
    };
    let pairs = check.blocked_pairs(blocked);
    assert_eq!(pairs.len(), 1);
    assert_eq!(pairs[0].sides(), (unknown_value, zero));
    assert!(check.writer().solution(unknown).is_none());

    // With the unknown given `0`, the sum is `0`.
    let checkpoint = check.checkpoint();
    assert_eq!(
        converted(&mut check, &terms, unknown_value, zero),
        Ok(Conversion::Equal)
    );
    assert_eq!(
        converted(&mut check, &terms, sum, zero),
        Ok(Conversion::Equal)
    );

    // Given up, which takes the value back, and given `1` instead: the
    // sum is `1`, and nothing the first attempt computed or found equal
    // is left.
    check.rollback(checkpoint);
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

/// What a definition of the block opened to where it unfolds is not read
/// where the rules stand at a position it does not unfold at: the cell of
/// its mention, which a definition mentioned again shares, read the
/// position (`Check::stand_at`).
#[test]
fn a_definition_opened_where_it_unfolds_is_shut_where_it_does_not() {
    let naturals = naturals();
    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let natural = naturals.type_(&mut builder);
    let zero = naturals.number(&mut builder, 0);
    builder.define(member, natural, zero);
    builder.close_cycle(&[(member, &[], Box::default())]);
    let closed = builder.clock();
    let mention = builder.mention(Target::Own(member), None);
    let mut check = checked(Writer::over(builder));
    let zero = check.evaluate(zero, Environment::EMPTY).unwrap();
    let opened = check.evaluate(mention, Environment::EMPTY).unwrap();
    let weak = check.weak_head(opened).unwrap();
    assert_eq!(check.conversion_asked(weak, zero), Ok(Conversion::Equal));
    check.stand_at(closed, u32::MAX);
    let shut = check.evaluate(mention, Environment::EMPTY).unwrap();
    assert!(matches!(check.weak_head(shut), Ok(Value::Neutral(_))));
}

/// The value of a closed term.
fn value_of<'s>(check: &mut Check<'s>, term: Term) -> Value {
    check.evaluate(term, Environment::EMPTY).unwrap()
}

/// The check of a block with a member `T`, a `type` with no
/// constructor, and an unknown, by the test's run.
fn with_a_type(builder: TermBuilder<'_>) -> Check<'_> {
    checked(Writer::over(builder))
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
    let type_ = arrow(&mut builder, &[natural], natural);
    let n = builder.bind();
    let n_term = builder.variable(n);
    let body = builder.function(Kind::Erased, &[(n, binder(natural))], n_term);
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
    let called = builder.application(same, &[unknown_term]);
    let scrutinized = builder.bind();
    let motive = builder.branch(&[(scrutinized, None)], natural);
    let at_zero = builder.branch(&[], one);
    let p = builder.bind();
    let at_successor = builder.branch(&[(p, None)], zero);
    let chosen = builder.match_(called, motive, &[(0, at_zero), (1, at_successor)], None);
    let mut check = checked(Writer::over(builder));
    let natural = value_of(&mut check, natural);
    check.declare_entry(unknown, natural).unwrap();
    let one = value_of(&mut check, one);
    let chosen = value_of(&mut check, chosen);
    assert!(matches!(check.weak_head(chosen), Ok(Value::Neutral(_))));
    check.give_entry(unknown, zero, Showing::nothing()).unwrap();
    let opened = check.weak_head(chosen).unwrap();
    assert!(!matches!(opened, Value::Neutral(_)));
    assert_eq!(check.conversion_asked(opened, one), Ok(Conversion::Equal));
}

/// What the walk of a type found where it read a member of the block in
/// work is not read once the position moves (`Check::stand_at`):
/// the class of `(x: T)` where `T` is its type alone, before its
/// statement, is not its class where `T` is a `type` with no
/// constructor.
#[test]
fn a_class_found_where_a_type_was_declared_ahead_is_not_read_where_it_is_written() {
    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let sort = plain_type(&mut builder);
    builder.declare_ahead(member, sort);
    let ahead_at = builder.clock();
    builder.former(member, sort, 0, None);
    let mention = builder.mention(Target::Own(member), None);
    let field = builder.bind();
    let tuple_type = builder.tuple_type(&[(field, binder(mention))]);
    let mut check = with_a_type(builder);
    check.stand_at(ahead_at, u32::MAX);
    let tuple_type = check.evaluate(tuple_type, Environment::EMPTY).unwrap();
    let ahead = check.class_of(tuple_type).unwrap();
    check.stand_at(u32::MAX, u32::MAX);
    let written = check.class_of(tuple_type).unwrap();
    assert_ne!(ahead, written);
}

/// A term forced where it read a member of the block in work is its
/// value there alone (`Region::keep_forced`): `(T,)` holds `T` as a
/// definition not written yet where `T` is declared ahead, and as the
/// `type` once it is written.
#[test]
fn a_value_forced_where_a_type_was_declared_ahead_is_forced_again_where_it_is_written() {
    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let sort = plain_type(&mut builder);
    builder.declare_ahead(member, sort);
    let ahead_at = builder.clock();
    builder.former(member, sort, 0, None);
    let mention = builder.mention(Target::Own(member), None);
    let pair = builder.tuple(&[mention]);
    let site = builder.site();
    let mention_again = builder.mention(Target::Own(member), Some(site));
    let pair_again = builder.tuple(&[mention_again]);
    let mut check = with_a_type(builder);
    check.stand_at(ahead_at, u32::MAX);
    let ahead = check.evaluate(pair, Environment::EMPTY).unwrap();
    assert!(matches!(check.weak_head(ahead), Ok(Value::Tuple(_))));
    check.stand_at(u32::MAX, u32::MAX);
    let written = check.evaluate(pair, Environment::EMPTY).unwrap();
    let again = check.evaluate(pair_again, Environment::EMPTY).unwrap();
    assert_eq!(
        check.conversion_asked(written, again),
        Ok(Conversion::Equal)
    );
}

/// What an attempt given up forced is not read after it, whether the
/// term was first asked inside it (the memo of `Region::suspended` is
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
    let sum = builder.application(add, &[unknown_term, zero]);
    let held = builder.tuple(&[sum]);
    let held_zero = builder.tuple(&[zero]);
    let held_one = builder.tuple(&[one]);
    let natural = naturals.type_(&mut builder);
    let mut check = checked(Writer::over(builder));
    let natural = value_of(&mut check, natural);
    check.declare_entry(unknown, natural).unwrap();
    let (zero_value, one_value) = (value_of(&mut check, zero), value_of(&mut check, one));
    let (held_zero, held_one) = (
        value_of(&mut check, held_zero),
        value_of(&mut check, held_one),
    );
    // `(add(?, 0),)` before the attempt: its field is suspended.
    let held = value_of(&mut check, held);

    let checkpoint = check.checkpoint();
    check.give_entry(unknown, one, Showing::nothing()).unwrap();
    let inside = value_of(&mut check, unknown_term);
    assert_eq!(
        check.conversion_asked(inside, one_value),
        Ok(Conversion::Equal)
    );
    assert_eq!(
        check.conversion_asked(held, held_one),
        Ok(Conversion::Equal)
    );
    check.rollback(checkpoint);

    check.give_entry(unknown, zero, Showing::nothing()).unwrap();
    let after = value_of(&mut check, unknown_term);
    assert_eq!(
        check.conversion_asked(after, zero_value),
        Ok(Conversion::Equal)
    );
    assert_eq!(
        check.conversion_asked(held, held_zero),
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
    let natural_value = value_of(&mut check, natural);
    check.declare_entry(entry, natural_value).unwrap();
    check.declare_entry(other, natural_value).unwrap();
    assert_eq!(check.entries_open(), 2);

    // An unknown with no row is no open entry; a row is made once.
    let not_open = Err(Wrong::Given(Given::NotOpen).into());
    assert_eq!(check.give_entry(no_row, zero, Showing::nothing()), not_open);
    assert_eq!(
        check.declare_entry(entry, natural_value),
        Err(Wrong::Malformed)
    );

    // A value of another type, and one that reads a binder opened after
    // the entry, are refused, and the entry stays open.
    assert_eq!(
        check.give_entry(entry, natural, Showing::nothing()),
        Err(Wrong::Given(Given::Type).into())
    );
    assert_eq!(
        check.give_entry(entry, deeper, Showing::nothing()),
        Err(Wrong::Given(Given::OutOfScope).into())
    );
    assert_eq!(check.entries_open(), 2);

    // Given once, and refused a second value.
    assert_eq!(check.give_entry(entry, zero, Showing::nothing()), Ok(()));
    assert_eq!(check.writer().solution(entry), Some(zero));
    assert_eq!(
        check.give_entry(entry, one, Showing::nothing()),
        Err(Wrong::Given(Given::Twice).into())
    );
    assert_eq!(check.entries_open(), 1);

    // A checkpoint given up takes back what it gave, and gives up the
    // entries it made, which nothing may give a value then.
    let checkpoint = check.checkpoint();
    assert_eq!(check.give_entry(other, one, Showing::nothing()), Ok(()));
    check.declare_entry(made_given_up, natural_value).unwrap();
    assert_eq!(check.entries_open(), 1);
    check.rollback(checkpoint);
    assert_eq!(check.writer().solution(other), None);
    assert_eq!(check.entries_open(), 1);
    assert_eq!(
        check.give_entry(made_given_up, zero, Showing::nothing()),
        not_open
    );

    // An entry given up outside an attempt is open no more, and may be
    // given nothing; one with a value is not given up.
    assert_eq!(check.give_up_entry(entry), Err(Wrong::Given(Given::Twice)));
    assert_eq!(check.give_up_entry(other), Ok(()));
    assert_eq!(check.entries_open(), 0);
    assert_eq!(check.give_entry(other, zero, Showing::nothing()), not_open);

    // A value whose type is not known while another entry is open is
    // given nothing: the answer is what its check waits on.
    let sort_value = value_of(&mut check, sort);
    check.declare_entry(of_a_type, sort_value).unwrap();
    let open_type = value_of(&mut check, of_a_type_term);
    check.declare_entry(waiting, open_type).unwrap();
    assert_eq!(check.entries_open(), 2);
    assert_eq!(
        check.give_entry(waiting, zero, Showing::nothing()),
        Err(Refusal::Stuck(of_a_type))
    );
    assert_eq!(check.writer().solution(waiting), None);
    assert_eq!(check.entries_open(), 2);
    assert_eq!(
        check.give_entry(of_a_type, natural, Showing::nothing()),
        Ok(())
    );
    assert_eq!(check.give_entry(waiting, zero, Showing::nothing()), Ok(()));
    assert_eq!(check.entries_open(), 0);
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
        let natural = value_of(&mut check, natural);
        check.declare_entry(entry, natural).unwrap();
        check
    };
    // Admitted, it is not: it freezes only once what it left open is
    // given up, and stands nowhere.
    let mut admitted = with_an_entry();
    let end = admitted.block_ends();
    let (frozen, _) = admitted.admit(end, &mut Admissions::default(), &[]);
    assert!(frozen.is_ok_and(|frozen| frozen.shown.admitted.is_err()));
    // Given up, it freezes, and is not admitted.
    let (frozen, _) = with_an_entry().end_given_up(&[]);
    assert!(frozen.is_ok_and(|frozen| frozen.shown.admitted.is_err()));
}

/// A check of a block written by hand, which keeps the facts about
/// levels it is asked.
fn checked(writer: Writer<'_>) -> Check<'_> {
    Check::new(
        writer,
        Region::new(),
        Limits::default(),
        LeastRanks::new(Limits::default().steps),
    )
}

/// What the replay of the statement in work refuses, where it ends with
/// no body.
fn settled(check: &mut Check<'_>) -> Result<Vec<Fault>, Wrong> {
    check.statement_ends(&[]).and_then(|ended| ended.faults)
}

#[test]
fn a_part_stands_twice_only_where_nothing_is_counted() {
    let mut check = checked(Writer::default());

    // Walked where its uses count, a part stands once.
    let counted = check.sort(Fresh::NEW, None, false).unwrap();
    assert!(matches!(check.again(&counted), Err(Wrong::Misplaced)));

    // Walked as a part, its events stand where it is taken, once.
    let part = check.part_begins();
    let walked = check.sort(Fresh::NEW, None, false);
    let apart = check.part_ends(part, walked).unwrap();
    assert!(matches!(check.again(&apart), Err(Wrong::Misplaced)));

    // Walked where nothing is counted, it has no events, and stands again.
    let declaring = check.declared_type();
    let erased = check.sort(Fresh::NEW, None, false).unwrap();
    let erased = declaring.answer(&mut check, erased).unwrap();
    assert!(check.again(&erased).is_ok());
}

/// Dropped with neither, a walked part would leave its events counted
/// nowhere while its term may stand in the block: a fault of the driver,
/// which the replay refuses in every build.
#[test]
fn a_part_walked_and_dropped_is_a_fault_of_the_driver() {
    let mut check = checked(Writer::default());
    let part = check.part_begins();
    // An event logged: a subject no rule takes stands as nothing.
    let _subject = check.subject();
    let walked = check.sort(Fresh::NEW, None, false);
    let dropped = check.part_ends(part, walked).unwrap();
    drop(dropped);
    assert!(matches!(settled(&mut check), Err(Wrong::PartDropped)));
}

#[test]
fn a_part_walked_is_taken_or_given_up() {
    let mut check = checked(Writer::default());
    // Given up, they stand nowhere, said so.
    let part = check.part_begins();
    // An event logged: a subject no rule takes stands as nothing.
    let _subject = check.subject();
    let walked = check.sort(Fresh::NEW, None, false);
    let given_up = check.part_ends(part, walked).unwrap();
    check.given_up(given_up);
    assert!(settled(&mut check).is_ok());

    // Walked aside, they stand nowhere at once, and the answer is the
    // walk's alone.
    let aside = check.aside_begins();
    // An event logged: a subject no rule takes stands as nothing.
    let _subject = check.subject();
    let walked = check
        .sort(Fresh::NEW, None, false)
        .map(|typed| typed.type_());
    let sort = check.aside_ends(aside, walked).unwrap();
    assert!(matches!(sort, Value::Sort(..)));
    assert!(settled(&mut check).is_ok());
}

/// The rules run no code of its driver: a driver opens a bracket around
/// its own code and closes it with what the code answered. One it leaves
/// open, as a `?` between the two ends would, or closes out of turn, is a
/// fault of the driver, which the replay refuses in every build.
#[test]
fn a_bracket_left_open_is_a_fault_of_the_driver() {
    let new = || checked(Writer::default());
    // Left open: the walk failed, and the driver went on.
    let mut check = new();
    let _part = check.part_begins();
    assert!(matches!(settled(&mut check), Err(Wrong::LeftOpen)));

    // Closed out of turn: the outer closes nothing, so the inner stays
    // open once it is closed in turn.
    let mut check = new();
    let outer = check.aside_begins();
    let inner = check.definition_walk_begins();
    check.aside_ends(outer, ());
    check.definition_walk_ends(inner, ());
    assert!(matches!(settled(&mut check), Err(Wrong::LeftOpen)));

    // Closed in turn, whatever the code between answered.
    let mut check = new();
    let outer = check.aside_begins();
    let inner = check.at_last_begins();
    let failed: Result<(), Wrong> = Err(Wrong::Malformed);
    let failed = check.at_last_ends(inner, failed);
    let _ = check.aside_ends(outer, failed);
    assert!(settled(&mut check).is_ok());
}

#[test]
fn a_frozen_block_reads_as_it_was_written() {
    let naturals = naturals();
    let Some(Declaration::Constructor { former, number, .. }) =
        naturals.block.declaration(naturals.successor)
    else {
        panic!("the successor is a constructor");
    };
    assert_eq!((former, number), (naturals.natural, 1));
    assert_eq!(
        naturals.block.constructors(naturals.natural),
        [naturals.zero, naturals.successor]
    );
}

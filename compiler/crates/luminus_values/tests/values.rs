//! Values and their evaluation through the public interface, with no
//! rule of typing: a block in work, a state of the machine and its
//! region.

use luminus_structures::Stacks;
use luminus_terms::{
    Binder, Bound, Class, ConstructorNumber, Default, Kind, Member, Target, Term, TermBuilder,
};
use luminus_values::evaluate::State;
use luminus_values::limits::{Bounds, Wrong};
use luminus_values::shape::Shapes;
use luminus_values::value::ValueForm;
use luminus_values::value::{Arguments, Environment, Follows, Mention, Region, RigidNode, Value};

/// Whoever reads values and keeps nothing beside the region.
struct KeepsNothing;

impl Follows for KeepsNothing {
    fn entered(&mut self) {}
    fn lifted(&mut self) {}
    fn position_moved(&mut self) {}
}

fn state<'s>() -> State<'s> {
    let bounds = Bounds::new(
        (1 << 24, 1 << 28, 1 << 30),
        Stacks::default(),
        (1 << 16, 1 << 8),
    );
    State::new(Region::new(), bounds)
}

/// The class of the sort a value comes to, where it is one.
fn sort_class<'s>(
    state: &mut State<'s>,
    work: &TermBuilder<'s>,
    value: Value,
) -> Option<Option<Class>> {
    state
        .force(work, value)
        .unwrap()
        .as_it_stands()
        .sort_parts()
        .map(|(class, _)| class)
}

/// An unknown read before it is solved is that unknown, and is read
/// through its solution once it has one.
#[test]
fn an_unknown_is_read_through_its_solution_once_it_has_one() {
    let mut builder = TermBuilder::new();
    let (unknown, mention) = builder.unknown();
    let sort = builder.sort(Some(Class::Ghost), None);
    let mut state = state();
    let root = state.root();
    let value = state
        .evaluate(&builder, root, mention.term(), Environment::EMPTY)
        .unwrap();
    assert!(matches!(
        state.force(&builder, value).unwrap().as_it_stands(),
        ValueForm::Unknown(_)
    ));
    builder.solve(unknown, sort);
    assert_eq!(
        sort_class(&mut state, &builder, value),
        Some(Some(Class::Ghost))
    );
}

/// What an attempt given up read of a solution is not read after it:
/// the cell the attempt wrote is emptied, and the unknown solved
/// another way is read the other way.
#[test]
fn a_value_forced_in_an_attempt_given_up_is_forced_again() {
    let mut builder = TermBuilder::new();
    let (unknown, mention) = builder.unknown();
    let ghost = builder.sort(Some(Class::Ghost), None);
    let linear = builder.sort(Some(Class::Linear), None);
    let mut state = state();
    let root = state.root();
    let value = state
        .evaluate(&builder, root, mention.term(), Environment::EMPTY)
        .unwrap();
    let mark = state.values().checkpoint();
    builder.solve(unknown, ghost);
    assert_eq!(
        sort_class(&mut state, &builder, value),
        Some(Some(Class::Ghost))
    );
    state.values().rollback(mark, &mut KeepsNothing);
    builder.unsolve(unknown);
    builder.solve(unknown, linear);
    assert_eq!(
        sort_class(&mut state, &builder, value),
        Some(Some(Class::Linear))
    );
}

/// A sequence is evaluated in a loop, each statement into its slot of
/// one frame: a chain of bindings each read by the next costs no level
/// of the thread's stack for each.
#[test]
fn a_chain_of_bindings_is_evaluated_in_a_loop() {
    const LENGTH: usize = 20_000;
    let mut builder = TermBuilder::new();
    let type_ = builder.sort(Some(Class::Ghost), None);
    let first = builder.sort(Some(Class::Proposition), None);
    let mut statements = Vec::with_capacity(LENGTH);
    let mut value = first;
    for _ in 0..LENGTH {
        let name = builder.bind();
        statements.push(Bound::Bind {
            name: (name, None),
            type_: type_.term(),
            mark: None,
            constant: false,
            value: value.term(),
        });
        value = builder.variable(name);
    }
    let sequence = builder.sequence(&statements, value);
    let mut state = state();
    let root = state.root();
    let result = state
        .evaluate(&builder, root, sequence, Environment::EMPTY)
        .unwrap();
    assert_eq!(
        sort_class(&mut state, &builder, result),
        Some(Some(Class::Proposition))
    );
}

/// A block of constructors: `Box = type (T: Type) { Empty(T), Full(T,
/// value: T) }`, `Unit = type { Only }`, `Alias = Unit` and a constructor
/// `Aliased` of `Unit` whose type is written through `Alias`.
struct Constructors {
    builder: TermBuilder<'static>,
    boxed: Member,
    full: Member,
    unit: Member,
    only: Member,
    aliased: Member,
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

fn constructors() -> Constructors {
    let mut builder = TermBuilder::new();
    let [boxed, empty, full, unit, only, alias, aliased] = [(); 7].map(|()| builder.reserve());
    let parameter = builder.bind();
    let type_ = builder.sort(None, None).term();
    let box_type = builder.function_type(Kind::Erased, &[(parameter, binder(type_))], type_);
    builder.former(boxed, box_type, 1, None);
    // `Empty(T: Type): Box(T)`.
    let parameter = builder.bind();
    let at = builder.variable(parameter).term();
    let mention = builder.mention(Target::Own(boxed), None);
    let result = builder.application(mention, &[at]).term();
    let empty_type = builder.function_type(Kind::Erased, &[(parameter, binder(type_))], result);
    builder.constructor(empty, boxed, empty_type, Some("Empty"));
    // `Full(T: Type, value: T): Box(T)`.
    let parameter = builder.bind();
    let at = builder.variable(parameter).term();
    let value = builder.bind();
    let mention = builder.mention(Target::Own(boxed), None);
    let result = builder.application(mention, &[at]).term();
    let full_type = builder.function_type(
        Kind::Erased,
        &[(parameter, binder(type_)), (value, binder(at))],
        result,
    );
    builder.constructor(full, boxed, full_type, Some("Full"));
    builder.former(unit, type_, 0, None);
    let itself = builder.mention(Target::Own(unit), None);
    builder.constructor(only, unit, itself, Some("Only"));
    builder.define(alias, type_, itself);
    let through = builder.mention(Target::Own(alias), None);
    builder.constructor(aliased, unit, through, Some("Aliased"));
    Constructors {
        builder,
        boxed,
        full,
        unit,
        only,
        aliased,
    }
}

fn mention(state: &mut State<'static>, builder: &TermBuilder<'static>, member: Member) -> Mention {
    let root = state.root();
    state
        .mention_of(builder, root, Target::Own(member), None)
        .unwrap()
}

/// A run of `count` values, each a sort.
fn run(state: &mut State<'static>, builder: &mut TermBuilder<'static>, count: u32) -> Arguments {
    let sort = builder.sort(None, None).term();
    let root = state.root();
    let value = state
        .evaluate(builder, root, sort, Environment::EMPTY)
        .unwrap();
    let run = state.values().reserve(count as usize);
    for position in 0..count {
        state.values().give(run, position, value);
    }
    run
}

/// A constructor at its parameters and its fields is that constructor
/// applied, its parameters apart from its fields.
#[test]
fn a_constructor_at_its_parameters_and_fields_is_constructed() {
    let Constructors {
        mut builder, full, ..
    } = constructors();
    let mut state = state();
    let full = mention(&mut state, &builder, full);
    let arguments = run(&mut state, &mut builder, 2);
    let value = state
        .member_at(&builder, RigidNode::new(full, Some(arguments)))
        .unwrap();
    let node = value
        .as_it_stands()
        .constructor_applied(state.region())
        .unwrap();
    assert_eq!(node.parameters().count(), 1);
    assert_eq!(node.fields().count(), 1);
}

/// A constructor at a run that is not its parameters and its fields is
/// refused: one short of its fields, one past them, and one short of its
/// parameters.
#[test]
fn a_constructor_at_another_count_is_refused() {
    let Constructors {
        mut builder, full, ..
    } = constructors();
    let mut state = state();
    let full = mention(&mut state, &builder, full);
    for count in [0, 1, 3] {
        let arguments = run(&mut state, &mut builder, count);
        assert!(matches!(
            state.member_at(&builder, RigidNode::new(full, Some(arguments))),
            Err(Wrong::Malformed(_))
        ));
    }
}

/// A constructor that takes binders is, alone, a function: a member
/// applied, as a declared function is.
#[test]
fn a_constructor_that_takes_binders_is_alone_a_member() {
    let Constructors { builder, full, .. } = constructors();
    let mut state = state();
    let full = mention(&mut state, &builder, full);
    let value = state
        .member_at(&builder, RigidNode::new(full, None))
        .unwrap();
    assert!(matches!(value.as_it_stands(), ValueForm::Rigid(_)));
}

/// A constructor of no binder is, alone, that constructor applied to
/// nothing, and at a run of any value it is refused.
#[test]
fn a_constructor_of_no_binder_is_constructed_alone() {
    let Constructors {
        mut builder, only, ..
    } = constructors();
    let mut state = state();
    let only = mention(&mut state, &builder, only);
    let value = state
        .member_at(&builder, RigidNode::new(only, None))
        .unwrap();
    let node = value
        .as_it_stands()
        .constructor_applied(state.region())
        .unwrap();
    assert_eq!(node.arguments().count(), 0);
    let arguments = run(&mut state, &mut builder, 1);
    assert!(matches!(
        state.member_at(&builder, RigidNode::new(only, Some(arguments))),
        Err(Wrong::Malformed(_))
    ));
}

/// A constructor whose type is written through a definition is refused
/// where its value is made, not read as one of no binder: the machine
/// opens nothing there to read what the type is.
#[test]
fn a_constructor_typed_through_a_definition_is_refused() {
    let Constructors {
        builder, aliased, ..
    } = constructors();
    let mut state = state();
    let aliased = mention(&mut state, &builder, aliased);
    assert!(matches!(
        state.member_at(&builder, RigidNode::new(aliased, None)),
        Err(Wrong::Malformed(_))
    ));
}

/// A member that is no constructor is a member applied, alone or at a
/// run: a former among them.
#[test]
fn a_member_that_is_no_constructor_is_a_member_applied() {
    let Constructors {
        mut builder, boxed, ..
    } = constructors();
    let mut state = state();
    let boxed = mention(&mut state, &builder, boxed);
    let arguments = run(&mut state, &mut builder, 1);
    for arguments in [None, Some(arguments)] {
        let value = state
            .member_at(&builder, RigidNode::new(boxed, arguments))
            .unwrap();
        assert!(matches!(value.as_it_stands(), ValueForm::Rigid(_)));
    }
}

/// The constructor of a number of a `type` applied is made the same way,
/// and refused at a run that is not its parameters and its fields.
#[test]
fn a_constructor_by_its_number_is_refused_at_another_count() {
    let Constructors {
        mut builder, unit, ..
    } = constructors();
    let mut state = state();
    let unit = RigidNode::new(mention(&mut state, &builder, unit), None);
    let value = state
        .constructed(&builder, unit, ConstructorNumber::ONLY, Arguments::NONE)
        .unwrap();
    assert!(
        value
            .as_it_stands()
            .constructor_applied(state.region())
            .is_some()
    );
    let arguments = run(&mut state, &mut builder, 1);
    assert!(matches!(
        state.constructed(&builder, unit, ConstructorNumber::ONLY, arguments),
        Err(Wrong::Malformed(_))
    ));
}

/// The shape of a member applied reads each value of its run: a run not
/// filled is refused, never read as a shorter one.
#[test]
fn a_shape_over_a_run_not_filled_is_refused() {
    let Constructors {
        mut builder, boxed, ..
    } = constructors();
    let mut state = state();
    let boxed = mention(&mut state, &builder, boxed);
    let filled = run(&mut state, &mut builder, 1);
    let open = state.values().reserve(1);
    let mut shapes = Shapes::exact();
    for (arguments, filled) in [(filled, true), (open, false)] {
        let value = state
            .member_at(&builder, RigidNode::new(boxed, Some(arguments)))
            .unwrap();
        let shape = state.shape_number(&builder, &mut shapes, value);
        assert_eq!(shape.is_ok(), filled);
    }
}

/// The class of the sort a value opens to, its variables read through
/// the refinements in force, where it is one.
fn opened_class<'s>(
    state: &mut State<'s>,
    work: &TermBuilder<'s>,
    value: Value,
) -> Option<Option<Class>> {
    state
        .weak_head(work, value)
        .unwrap()
        .as_it_stands()
        .sort_parts()
        .map(|(class, _)| class)
}

/// A refinement ended and put in force again while an attempt is open,
/// then the attempt given up: what is read through its variable after
/// is forgotten where the refinement ends, as where it was in force
/// once (`readings.rs`, `trail_taken_back`). `second` is the field
/// `x.1` of a variable `x` the refinement makes a pair; outside it `x`
/// has no value and `x.1` stands.
#[test]
fn a_refinement_put_in_force_again_forgets_what_read_it_where_it_ends() {
    use luminus_values::value::{Elimination, Head};
    let mut builder = TermBuilder::new();
    let ghost = builder.sort(Some(Class::Ghost), None);
    let linear = builder.sort(Some(Class::Linear), None);
    let mut state = state();
    let root = state.root();
    let ghost = state
        .evaluate(&builder, root, ghost.term(), Environment::EMPTY)
        .unwrap();
    let linear = state
        .evaluate(&builder, root, linear.term(), Environment::EMPTY)
        .unwrap();
    let mut values = state.values();
    let x = values.local(ghost);
    let fields = values.reserve(2);
    values.give(fields, 0, ghost);
    values.give(fields, 1, linear);
    let pair = values.tuple(fields);
    let second = values.neutral(Head::Local(x), None, Some(Elimination::Project(1)));
    let refinement = values.refine(x, pair, &mut KeepsNothing);
    let mark = values.checkpoint();
    assert_eq!(
        opened_class(&mut state, &builder, second),
        Some(Some(Class::Linear))
    );
    state.values().restore(None, &mut KeepsNothing);
    state.values().restore(Some(refinement), &mut KeepsNothing);
    state.values().rollback(mark, &mut KeepsNothing);
    assert_eq!(
        opened_class(&mut state, &builder, second),
        Some(Some(Class::Linear))
    );
    state.values().restore(None, &mut KeepsNothing);
    assert_eq!(opened_class(&mut state, &builder, second), None);
}

/// A refinement read inside a reading, read again inside a reading that
/// began later, is read by both: a note moves it to a later time, which
/// is after both starts (`readings.rs`, Each read held once). `x` is
/// defined by the inner refinement and `y` by the outer, each a pair; a
/// projection of either reads its refinement, and a fresh one is opened
/// each time, so no cell answers in its place.
#[test]
fn a_refinement_read_again_stays_read_by_every_reading_open() {
    use luminus_values::value::{Elimination, Head, ReadUnder};
    let mut builder = TermBuilder::new();
    let ghost = builder.sort(Some(Class::Ghost), None);
    let linear = builder.sort(Some(Class::Linear), None);
    let mut state = state();
    let root = state.root();
    let ghost = state
        .evaluate(&builder, root, ghost.term(), Environment::EMPTY)
        .unwrap();
    let linear = state
        .evaluate(&builder, root, linear.term(), Environment::EMPTY)
        .unwrap();
    let mut values = state.values();
    let fields = values.reserve(2);
    values.give(fields, 0, ghost);
    values.give(fields, 1, linear);
    let pair = values.tuple(fields);
    let x = values.local(ghost);
    let y = values.local(ghost);
    let outer = values.refine(y, pair, &mut KeepsNothing);
    let inner = values.refine(x, pair, &mut KeepsNothing);
    let second = |state: &mut State<'static>, local| {
        let projection =
            state
                .values()
                .neutral(Head::Local(local), None, Some(Elimination::Project(1)));
        assert_eq!(
            opened_class(state, &builder, projection),
            Some(Some(Class::Linear))
        );
    };
    let first = state.values().reading_starts();
    second(&mut state, x);
    let later = state.values().reading_starts();
    second(&mut state, y);
    second(&mut state, x);
    assert_eq!(
        state.region().read_under(first),
        ReadUnder::Refinement(inner)
    );
    assert_eq!(
        state.region().read_under(later),
        ReadUnder::Refinement(inner)
    );
    state.values().restore(Some(outer), &mut KeepsNothing);
    assert_eq!(state.region().read_under(first), ReadUnder::Ended);
    assert_eq!(state.region().read_under(later), ReadUnder::Ended);
}

/// A read of what is not final, noted before a mark and again after it,
/// is noted for each: the trial from the later mark answers for the one
/// after it, and the one before is left for the trial around
/// (`readings.rs`, `take_not_final`).
#[test]
fn a_read_not_final_on_both_sides_of_a_mark_is_answered_by_each_trial() {
    let mut state = state();
    let around = state.region().finality_mark();
    state.values().assume();
    let inside = state.region().finality_mark();
    state.values().assume();
    assert!(state.values().take_not_final(inside));
    assert!(state.values().take_not_final(around));
    let after = state.region().finality_mark();
    assert!(!state.values().take_not_final(after));
}

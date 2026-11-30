//! Values and their evaluation through the public interface, with no
//! rule of typing: a block in work, a state of the machine and its
//! region.

use luminus_structures::Stacks;
use luminus_terms::{Bound, Class, TermBuilder};
use luminus_values::evaluate::State;
use luminus_values::limits::Bounds;
use luminus_values::value::{Environment, Follows, Region, Value};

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
    match state.force(work, value).unwrap() {
        Value::Sort(class, _) => Some(class),
        _ => None,
    }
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
        state.force(&builder, value).unwrap(),
        Value::Unknown(_)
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
    let mut names = Vec::with_capacity(LENGTH);
    let mut value = first;
    for _ in 0..LENGTH {
        statements.push(Bound::Bind {
            type_: type_.term(),
            mark: None,
            constant: false,
            value: value.term(),
        });
        let name = builder.bind();
        names.push((name, None));
        value = builder.variable(name);
    }
    let sequence = builder.sequence(&statements, &names, value);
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

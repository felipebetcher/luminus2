//! Blocks of known members of the library, built for the tests: a
//! proposition stated `Unit` or `Empty`, and `Equal`.

use std::sync::Arc;

use luminus_terms::{
    Binder, Block, Class, Default, Kind, Known, Member, Target, Term, TermBuilder,
};

fn binder(type_: Term) -> Binder {
    Binder {
        type_,
        name: None,
        mark: None,
        constant: false,
        default: Default::Written,
    }
}

/// A proposition of `constructors` constructors of no field, stated
/// `known`.
pub(crate) fn proposition(constructors: usize, known: Known) -> (Arc<Block>, Member) {
    let mut builder = TermBuilder::new();
    let former = builder.reserve();
    let sort = builder.sort(Some(Class::Proposition), None);
    builder.former(former, sort, 0, None);
    for _ in 0..constructors {
        let constructor = builder.reserve();
        let itself = builder.mention(Target::Own(former), None);
        builder.constructor(constructor, former, itself);
    }
    builder.state_known(former, Some(known));
    (Arc::new(builder.freeze().unwrap()), former)
}

/// `Equal(T: Type, left: T, right: T): proposition Type` with one
/// constructor at `(T, left, left)`, naming `unit` and `empty`, and
/// the former.
pub(crate) fn equal(unit: &(Arc<Block>, Member), empty: &(Arc<Block>, Member)) -> (Block, Member) {
    let mut builder = TermBuilder::new();
    let (equal, reflexivity) = (builder.reserve(), builder.reserve());
    let site = builder.site();
    let types = builder.sort(None, Some(site));
    let of = builder.bind();
    let left_type = builder.variable(of);
    let left = builder.bind();
    let right_type = builder.variable(of);
    let right = builder.bind();
    let proposition = builder.sort(Some(Class::Proposition), None);
    let type_ = builder.function_type(
        Kind::Erased,
        &[
            (of, binder(types)),
            (left, binder(left_type)),
            (right, binder(right_type)),
        ],
        proposition,
    );
    builder.former(equal, type_, 2, None);
    // One level for the two: the parameter is the former's.
    let types = builder.sort(None, Some(site));
    let of = builder.bind();
    let value_type = builder.variable(of);
    let value = builder.bind();
    let itself = builder.mention(Target::Own(equal), None);
    let (at_of, at_value) = (builder.variable(of), builder.variable(value));
    let result = builder.application(itself, &[at_of, at_value, at_value]);
    let type_ = builder.function_type(
        Kind::Erased,
        &[(of, binder(types)), (value, binder(value_type))],
        result,
    );
    builder.constructor(reflexivity, equal, type_);
    let unit = builder.import(&unit.0, unit.1);
    let empty = builder.import(&empty.0, empty.1);
    builder.state_known(equal, Some(Known::Equal { unit, empty }));
    (builder.freeze().unwrap(), equal)
}

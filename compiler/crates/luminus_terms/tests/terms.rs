//! The builder and the frozen block through their public interface.

use luminus_terms::{
    Binder, Declaration, Default, Form, FreezeError, Kind, Read, Target, TermBuilder,
};

fn binder(type_: luminus_terms::Term) -> Binder {
    Binder {
        type_,
        name: None,
        mark: None,
        default: Default::Written,
    }
}

/// `function (T: Type, value: T) -> T`, with the site of its `Type`.
fn identity_type(builder: &mut TermBuilder) -> luminus_terms::Term {
    let site = builder.site();
    let type_ = builder.sort(None, site);
    let t = builder.bind();
    let t_term = builder.variable(t);
    let value = builder.bind();
    let result = builder.variable(t);
    builder.function_type(
        Kind::Runs,
        &[(t, binder(type_)), (value, binder(t_term))],
        result,
    )
}

#[test]
fn one_structure_is_one_term() {
    let mut builder = TermBuilder::new();
    let site = builder.site();
    let type_ = builder.sort(None, site);
    let build = |builder: &mut TermBuilder| {
        let t = builder.bind();
        let t_term = builder.variable(t);
        let value = builder.bind();
        let result = builder.variable(t);
        builder.function_type(
            Kind::Runs,
            &[(t, binder(type_)), (value, binder(t_term))],
            result,
        )
    };
    let (first, second) = (build(&mut builder), build(&mut builder));
    assert_eq!(first, second);
    assert_eq!(builder.free_range(first), 0);

    // Another site is another term.
    let other_site = builder.site();
    assert_ne!(builder.sort(None, other_site), type_);
}

#[test]
fn a_variable_is_counted_from_the_innermost_binder() {
    let mut builder = TermBuilder::new();
    let (outer, inner) = (builder.bind(), builder.bind());
    let outer_term = builder.variable(outer);
    let inner_term = builder.variable(inner);
    assert!(matches!(builder.form(outer_term), Form::Variable(1)));
    assert!(matches!(builder.form(inner_term), Form::Variable(0)));
    assert_eq!(builder.free_range(outer_term), 2);
}

#[test]
fn two_builders_that_write_one_block_freeze_to_the_same_reading() {
    let freeze = |unused: bool| {
        let mut builder = TermBuilder::new();
        if unused {
            // What no declaration reaches is not in the block.
            builder.site();
            builder.name("unused");
            let site = builder.site();
            builder.sort(None, site);
        }
        let member = builder.reserve();
        let type_ = identity_type(&mut builder);
        builder.external(member, type_);
        (builder.freeze().unwrap(), member)
    };
    let (plain, member) = freeze(false);
    let (padded, _) = freeze(true);
    assert_eq!(plain.sites(), 1);
    assert_eq!(padded.sites(), 1);
    let (Some(plain_declaration), Some(padded_declaration)) =
        (plain.declaration(member), padded.declaration(member))
    else {
        panic!("the member is declared");
    };
    assert_eq!(plain_declaration, padded_declaration);
    let Declaration::External { type_ } = plain_declaration else {
        panic!("the member is declared with no body");
    };
    let Form::FunctionType {
        binders, result, ..
    } = plain.form(type_)
    else {
        panic!("the type is a function type");
    };
    assert_eq!(binders.len(), 2);
    assert!(matches!(plain.form(result), Form::Variable(1)));
    assert!(matches!(
        plain.form(binders.get(1).type_),
        Form::Variable(0)
    ));
}

#[test]
fn what_is_not_finished_does_not_freeze() {
    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    assert_eq!(
        builder.freeze().unwrap_err(),
        FreezeError::Undeclared(member)
    );

    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let (unknown, term) = builder.unknown();
    builder.external(member, term);
    assert_eq!(
        builder.freeze().unwrap_err(),
        FreezeError::Unsolved(unknown)
    );

    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let variable = builder.bind();
    let term = builder.variable(variable);
    builder.external(member, term);
    assert_eq!(builder.freeze().unwrap_err(), FreezeError::Open(member));
}

#[test]
fn a_definition_is_one_higher_than_what_its_body_mentions() {
    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let site = builder.site();
    let type_ = builder.sort(None, site);
    builder.define(member, type_, type_);
    let lower = std::sync::Arc::new(builder.freeze().unwrap());
    assert_eq!(lower.height(member), 1);

    let mut builder = TermBuilder::new();
    let higher = builder.reserve();
    let site = builder.site();
    let type_ = builder.sort(None, site);
    let target = builder.import(&lower, member);
    assert!(matches!(target, Target::Imported(_)));
    let mention = builder.mention(target, None);
    builder.define(higher, type_, mention);
    assert_eq!(builder.freeze().unwrap().height(higher), 2);
}

#[test]
fn an_unknown_freezes_as_its_solution_raised_by_the_binders_between() {
    // function (T: Type) -> function (value: ?) -> T, with `?` made under
    // `T` and solved to `T`.
    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let site = builder.site();
    let type_ = builder.sort(None, site);
    let t = builder.bind();
    let (unknown, unknown_here) = builder.unknown();
    let value = builder.bind();
    let result = builder.variable(t);
    let inner = builder.function_type(Kind::Runs, &[(value, binder(unknown_here))], result);
    let outer = builder.function_type(Kind::Runs, &[(t, binder(type_))], inner);
    builder.external(member, outer);

    // The solution is written under the binders of the unknown, after
    // they closed.
    let detached = builder.detach(builder.unknown_depth(unknown));
    let solution = builder.at(0);
    builder.attach(detached);
    builder.solve(unknown, solution);

    let block = builder.freeze().unwrap();
    let Some(Declaration::External { type_ }) = block.declaration(member) else {
        panic!("the member is declared with no body");
    };
    let Form::FunctionType { result, .. } = block.form(type_) else {
        panic!("the type is a function type");
    };
    let Form::FunctionType {
        binders, result, ..
    } = block.form(result)
    else {
        panic!("its result is a function type");
    };
    // `T` is the innermost binder where `value` is declared, and one
    // further out under `value`.
    assert!(matches!(
        block.form(binders.get(0).type_),
        Form::Variable(0)
    ));
    assert!(matches!(block.form(result), Form::Variable(1)));
    assert_eq!(block.free_range(type_), 0);
}

#[test]
fn a_mention_of_an_unknown_under_more_binders_is_raised_by_them() {
    // ? = Type at the top, mentioned under one binder; and a solution
    // that is open is raised where it is mentioned deeper.
    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let site = builder.site();
    let type_ = builder.sort(None, site);
    let t = builder.bind();
    let (unknown, _) = builder.unknown();
    let value = builder.bind();
    let deeper = builder.unknown_mention(unknown);
    let inner = builder.function_type(Kind::Runs, &[(value, binder(type_))], deeper);
    let outer = builder.function_type(Kind::Runs, &[(t, binder(type_))], inner);
    builder.external(member, outer);
    let detached = builder.detach(1);
    let solution = builder.at(0);
    builder.attach(detached);
    builder.solve(unknown, solution);

    let block = builder.freeze().unwrap();
    let Some(Declaration::External { type_ }) = block.declaration(member) else {
        panic!("the member is declared with no body");
    };
    let Form::FunctionType { result, .. } = block.form(type_) else {
        panic!("the type is a function type");
    };
    let Form::FunctionType { result, .. } = block.form(result) else {
        panic!("its result is a function type");
    };
    assert!(matches!(block.form(result), Form::Variable(1)));
}

/// `{ pair: (a: Type, b: a) = (Type, T); (first, second) = pair; second }`
/// under a binder `T`, as the body of `function (T: Type) -> ...`.
#[test]
fn a_sequence_is_one_term_and_freezes_with_its_statements() {
    use luminus_terms::{Bound, SequenceStatement};
    let mut builder = TermBuilder::new();
    let site = builder.site();
    let sort = builder.sort(None, site);
    let outer = builder.bind();
    let outer_term = builder.variable(outer);

    let a = builder.bind();
    let a_term = builder.variable(a);
    let b = builder.bind();
    let tuple_type = builder.tuple_type(&[(a, binder(sort)), (b, binder(a_term))]);
    let tuple = builder.tuple(&[sort, outer_term]);

    let pair = builder.bind();
    let pair_term = builder.variable(pair);
    let pair_name = builder.name("pair");
    let (first, second) = (builder.bind(), builder.bind());
    let result = builder.variable(second);
    let projected = builder.projection(pair_term, 1);
    assert!(matches!(
        builder.form(projected),
        Form::Projection { field: 1, .. }
    ));
    let sequence = builder.sequence(
        &[
            Bound::Bind {
                type_: tuple_type,
                mark: None,
                value: tuple,
            },
            Bound::Open {
                value: pair_term,
                count: 2,
            },
        ],
        &[(pair, Some(pair_name)), (first, None), (second, None)],
        result,
    );
    // The sequence sees the binder outside it and none of its own names.
    assert_eq!(builder.free_range(sequence), 1);
    let function = builder.function(Kind::Runs, &[(outer, binder(sort))], sequence);
    let member = builder.reserve();
    builder.define(member, sort, function);
    let block = builder.freeze().expect("the block is closed");

    let Some(Declaration::Definition { body, .. }) = block.declaration(member) else {
        panic!("the member is a definition");
    };
    let Form::Function { body, .. } = block.form(body) else {
        panic!("the body is a function");
    };
    let Form::Sequence { statements, result } = block.form(body) else {
        panic!("the body of the function is a sequence");
    };
    assert_eq!((statements.len(), statements.slots()), (2, 3));
    assert!(matches!(block.form(result), Form::Variable(0)));
    let read: Vec<_> = statements.iter().collect();
    let SequenceStatement::Bind {
        type_, name, value, ..
    } = read[0]
    else {
        panic!("the first statement binds");
    };
    assert_eq!(name.map(|name| block.name(name)), Some("pair"));
    assert!(matches!(block.form(type_), Form::TupleType { binders } if binders.len() == 2));
    let Form::Tuple { fields } = block.form(value) else {
        panic!("the value is a tuple");
    };
    assert!(matches!(block.form(fields.get(1)), Form::Variable(0)));
    let SequenceStatement::Open { value, names } = read[1] else {
        panic!("the second statement opens");
    };
    assert_eq!(names.len(), 2);
    assert!(matches!(block.form(value), Form::Variable(0)));
}

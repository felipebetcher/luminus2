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

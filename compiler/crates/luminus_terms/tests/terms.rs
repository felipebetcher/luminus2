//! The builder and the frozen block through their public interface.

use luminus_structures::Set;
use luminus_terms::{
    Atom, Binder, Declaration, Default, Edge, Form, FreezeError, GrowingTerms, Kind, Kinded,
    Levels, One, OneKind, Place, Read, Target, TermBuilder, Unwritten, Variance, WrittenSites,
};

fn binder(type_: luminus_terms::Term) -> Binder {
    Binder {
        type_,
        name: None,
        mark: None,
        constant: false,
        default: Default::Written,
    }
}

/// `function (T: Type, value: T) -> T`, with the site of its `Type`.
fn identity_type(builder: &mut TermBuilder) -> luminus_terms::Term {
    let site = builder.site();
    let type_ = builder.sort(None, Some(site));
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
    let type_ = builder.sort(None, Some(site));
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
    assert_ne!(builder.sort(None, Some(other_site)), type_);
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
            builder.sort(None, Some(site));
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
    let Declaration::External { type_, .. } = plain_declaration else {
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
    let type_ = builder.sort(None, Some(site));
    builder.define(member, type_, type_);
    let lower = std::sync::Arc::new(builder.freeze().unwrap());
    assert_eq!(lower.height(member), 1);

    let mut builder = TermBuilder::new();
    let higher = builder.reserve();
    let site = builder.site();
    let type_ = builder.sort(None, Some(site));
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
    let type_ = builder.sort(None, Some(site));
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
    let Some(Declaration::External { type_, .. }) = block.declaration(member) else {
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
    let type_ = builder.sort(None, Some(site));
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
    let Some(Declaration::External { type_, .. }) = block.declaration(member) else {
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

/// A term written under binders that is mentioned deeper, as a rule
/// takes a part after a name was bound in front of it, holds an unknown
/// made under a binder of its own, solved to that binder: the binder is
/// inside what is raised, and is not raised.
#[test]
fn a_solution_inside_a_raised_term_keeps_its_own_binders() {
    // function (T: Type) -> function (y: Type) -> S, with S =
    // `function (x: Type) -> ?v` written under T alone, `?v` made under
    // x and solved to x, and S mentioned under y through `?u`.
    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let site = builder.site();
    let type_ = builder.sort(None, Some(site));
    let t = builder.bind();
    let x = builder.bind();
    let (v, v_here) = builder.unknown();
    let raised = builder.function_type(Kind::Runs, &[(x, binder(type_))], v_here);
    let detached = builder.detach(builder.unknown_depth(v));
    let solution = builder.at(1);
    builder.attach(detached);
    builder.solve(v, solution);
    let y = builder.bind();
    let detached = builder.detach(1);
    let (u, _) = builder.unknown();
    builder.attach(detached);
    builder.solve(u, raised);
    let deeper = builder.unknown_mention(u);
    let inner = builder.function_type(Kind::Runs, &[(y, binder(type_))], deeper);
    let outer = builder.function_type(Kind::Runs, &[(t, binder(type_))], inner);
    builder.external(member, outer);

    let block = builder.freeze().unwrap();
    let Some(Declaration::External { type_, .. }) = block.declaration(member) else {
        panic!("the member is declared with no body");
    };
    let Form::FunctionType { result, .. } = block.form(type_) else {
        panic!("the type is a function type");
    };
    let Form::FunctionType { result, .. } = block.form(result) else {
        panic!("its result is a function type");
    };
    let Form::FunctionType { result, .. } = block.form(result) else {
        panic!("what is raised is a function type");
    };
    assert!(matches!(block.form(result), Form::Variable(0)));
}

/// `{ pair: (a: Type, b: a) = (Type, T); (first, second) = pair; second }`
/// under a binder `T`, as the body of `function (T: Type) -> ...`.
#[test]
fn a_sequence_is_one_term_and_freezes_with_its_statements() {
    use luminus_terms::{Bound, SequenceStatement};
    let mut builder = TermBuilder::new();
    let site = builder.site();
    let sort = builder.sort(None, Some(site));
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
                constant: false,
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

#[test]
fn a_block_states_its_levels_by_its_sites() {
    // `kind: Type = Type`, and a block that mentions it at a site.
    let mut builder = TermBuilder::new();
    let kind = builder.reserve();
    let (above, below) = (builder.site(), builder.site());
    let (type_, body) = (
        builder.sort(None, Some(above)),
        builder.sort(None, Some(below)),
    );
    builder.define(kind, type_, body);
    let (mut block, sites) = builder.freeze_with_sites().expect("the block is closed");
    let (above, below) = (sites[0].unwrap(), sites[1].unwrap());
    let edge = Edge {
        lower: Some(below),
        upper: Some(above),
        steps: 1,
    };
    let lowest = Edge {
        lower: None,
        upper: Some(below),
        steps: 0,
    };
    let invariant = Place {
        variance: Variance::Invariant,
        called: true,
    };
    let constant = || {
        vec![(
            below,
            vec![Atom {
                level: None,
                steps: 0,
            }],
        )]
    };
    // A mention reads a level only where a term writes a site that is no
    // constant: with `below` the lowest level, `above` is the only level,
    // and where no term writes it the block has none.
    let read = |written: &[luminus_terms::Site]| {
        let mut places = vec![None; 2];
        for site in written {
            places[site.index()] = Some(invariant);
        }
        // `below` defined as the `max` of nothing.
        let constant = vec![(below, Vec::new())];
        Levels::new(Vec::new(), Vec::new(), &[], constant, places)
    };
    assert!(!read(&[below]).has_levels());
    assert!(read(&[above, below]).has_levels());
    block.set_levels(Levels::new(
        vec![edge, lowest, Edge { steps: 0, ..edge }],
        vec![(above, 1)],
        &[],
        constant(),
        vec![Some(invariant), Some(invariant)],
    ));
    assert!(block.has_levels());
    // Of two edges between one pair of levels, the one that asks more.
    let levels = block.levels();
    let from_below = levels.edges_from(Some(below));
    assert_eq!(from_below.len(), 1);
    assert_eq!((from_below[0].upper, from_below[0].steps), (Some(above), 1));
    assert!(levels.edges_from(Some(above)).is_empty());
    assert_eq!(levels.edges_from(None), [lowest]);
    assert_eq!((levels.rank(above), levels.rank(below)), (Some(1), None));
    assert_eq!(levels.defined(below).map(<[Atom]>::len), Some(1));
    assert_eq!(levels.place(above), invariant);
    let kinds = std::sync::Arc::new(block);

    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let target = builder.import(&kinds, kind);
    let site = builder.site();
    let mention = builder.mention(target, Some(site));
    let sort = builder.site();
    let sort = builder.sort(None, Some(sort));
    builder.define(member, sort, mention);
    let (mut block, sites) = builder.freeze_with_sites().expect("the block is closed");
    // The declared type is copied first, so its site is the first.
    let site = sites[0].unwrap();
    let import = block
        .of_site(site)
        .mentioned
        .expect("the site is of a mention");
    assert!(std::sync::Arc::ptr_eq(block.imported(import).0, &kinds));
    // A path under the mention is a site of the block, made once.
    assert_eq!(block.path_site(site, above), None);
    let path = block.name_path(site, above);
    assert_eq!(block.name_path(site, above), path);
    assert_eq!(block.of_site(path).path, Some((site, above)));
    assert_eq!(block.sites(), 3);
    // Two mentions that are one are linked from each.
    let other = block.name_path(site, below);
    let pair = One {
        left: path,
        right: other,
        kind: OneKind::Fits,
        member: kind,
    };
    block.set_levels(Levels::new(
        Vec::new(),
        Vec::new(),
        &[pair],
        Vec::new(),
        Vec::new(),
    ));
    let levels = block.levels();
    assert_eq!(levels.ones_of(path).len(), 1);
    assert!(levels.ones_of(path)[0].forward);
    assert_eq!(levels.ones_of(other).len(), 1);
    assert!(!levels.ones_of(other)[0].forward);
}

/// The sites of the sorts a term of a block reaches, in the order of its
/// fields.
fn sort_sites(block: &luminus_terms::Block, term: luminus_terms::Term, sites: &mut Vec<usize>) {
    match block.form(term) {
        Form::Sort(_, site) => sites.extend(site.map(luminus_terms::Site::index)),
        Form::Tuple { fields } => {
            for field in fields.iter() {
                sort_sites(block, field, sites);
            }
        }
        _ => panic!("the test writes tuples of sorts"),
    }
}

#[test]
fn a_block_holds_a_structure_once_and_its_sites_beside_it() {
    // A tuple of `pairs` pairs of sorts, each sort at a site of its own,
    // and one pair the builder holds once, written at both ends.
    let frozen = |pairs: usize| {
        let mut builder = TermBuilder::new();
        let pair = |builder: &mut TermBuilder| {
            let (left, right) = (builder.site(), builder.site());
            let fields = [
                builder.sort(None, Some(left)),
                builder.sort(None, Some(right)),
            ];
            builder.tuple(&fields)
        };
        let held_once = pair(&mut builder);
        let mut fields = vec![held_once];
        fields.extend((0..pairs).map(|_| pair(&mut builder)));
        fields.push(held_once);
        let body = builder.tuple(&fields);
        let site = builder.site();
        let type_ = builder.sort(None, Some(site));
        let member = builder.reserve();
        builder.define(member, type_, body);
        let block = builder.freeze().unwrap();
        let Some(Declaration::Definition { body, .. }) = block.declaration(member) else {
            panic!("the member is a definition");
        };
        let mut sites = Vec::new();
        sort_sites(&block, body, &mut sites);
        (block.structures(), block.sites() as usize, sites)
    };
    let (structures, sites, read) = frozen(100);
    // A sort, a pair of sorts and the tuple of them all: the structures
    // do not grow with the pairs, and the sites do.
    assert_eq!(structures, frozen(200).0);
    assert!(structures <= 4);
    assert_eq!(sites, 2 * 101 + 1);
    // Each sort reads the site it was written with: the pair held once
    // has the same two at both ends, and every other pair two of its own.
    assert_eq!(read.len(), 2 * 102);
    assert_eq!(read[..2], read[read.len() - 2..]);
    let distinct: Set<_> = read.iter().collect();
    assert_eq!(distinct.len(), 2 * 101);
}

#[test]
fn a_term_under_more_binders_than_a_block_holds_is_refused_at_freeze() {
    // A variable under 2^24 binders has an index past what a node holds:
    // the builder writes on, and freezing refuses the block.
    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let site = builder.site();
    let sort = builder.sort(None, Some(site));
    let outer = builder.bind();
    for _ in 0..1 << 24 {
        builder.bind();
    }
    let deep = builder.variable(outer);
    builder.abandon(0);
    let _ = deep;
    builder.external(member, sort);
    assert!(matches!(builder.freeze(), Err(FreezeError::TooLarge)));
}

/// `function (A: Type, x: A) -> R`, in a builder, with `R` given the
/// two binders.
fn under_a_and_x(
    builder: &mut TermBuilder,
    result: impl FnOnce(&mut TermBuilder, luminus_terms::Variable) -> luminus_terms::Term,
) -> luminus_terms::Term {
    let type_ = builder.sort(None, None);
    let a = builder.bind();
    let a_term = builder.variable(a);
    let x = builder.bind();
    let result = result(builder, a);
    builder.function_type(
        Kind::Runs,
        &[(a, binder(type_)), (x, binder(a_term))],
        result,
    )
}

/// A term of the store that grows is kept once by its shape, read by
/// its form, and written into a builder with each hole read through by
/// the term it stands for: the block frozen is the one written with no
/// hole.
#[test]
fn a_term_that_grows_is_written_again_with_its_holes_read_through() {
    let growing: GrowingTerms<u32> = GrowingTerms::new();
    let type_ = growing.sort_at(None, None);
    let a = growing.variable(1, 0).unwrap();
    // The hole `7`, of the scope of `A`, read under `x`.
    let hole = growing.unknown(2, 7, &[1]).unwrap();
    let written = growing.function_type(Kind::Runs, &[binder(type_), binder(a)], hole);
    let again = growing.function_type(Kind::Runs, &[binder(type_), binder(a)], hole);
    assert_eq!(written, again);
    assert_eq!(growing.free_range(written), 0);
    assert_eq!(growing.free_range(hole), 2);
    let Form::FunctionType {
        binders, result, ..
    } = growing.form(written)
    else {
        panic!("a function type is read as one");
    };
    assert_eq!(binders.len(), 2);
    let Form::Unknown { unknown, renaming } = growing.form(result) else {
        panic!("a mention of a hole is read as one");
    };
    assert_eq!((unknown, renaming.under()), (7, Some(1)));

    let freeze = |type_: luminus_terms::Term, mut builder: TermBuilder| {
        let member = builder.reserve();
        builder.external(member, type_);
        builder.freeze().unwrap().shape()
    };
    let mut builder = TermBuilder::new();
    let solution = growing.variable(1, 0).unwrap();
    let read_through = growing
        .write_into(
            (&mut builder, &mut WrittenSites::default()),
            written,
            &mut |hole| (hole == 7).then_some(solution),
            &mut |_| None,
        )
        .unwrap();
    let mut direct = TermBuilder::new();
    let expected = under_a_and_x(&mut direct, |builder, a| builder.variable(a));
    assert!(freeze(read_through, builder) == freeze(expected, direct));

    // A hole with no term is said.
    let mut builder = TermBuilder::new();
    assert_eq!(
        growing.write_into(
            (&mut builder, &mut WrittenSites::default()),
            written,
            &mut |_| None,
            &mut |_| None
        ),
        Err(luminus_terms::WriteError::Untold(7))
    );
}

/// A mention of a hole gives each variable of its scope a variable
/// where it stands, in any order, and the term the hole stands for is
/// written in its place with those: `function (A: Type, B: Type) ->
/// ?8[B, A]`, `?8` told its innermost variable, is `function (A: Type,
/// B: Type) -> A`.
#[test]
fn a_hole_is_read_through_by_its_renaming() {
    let growing: GrowingTerms<u32> = GrowingTerms::new();
    let type_ = growing.sort_at(None, None);
    let hole = growing.unknown(2, 8, &[0, 1]).unwrap();
    let Form::Unknown { renaming, .. } = growing.form(hole) else {
        panic!("a mention of a hole is read as one");
    };
    assert_eq!(renaming.iter().collect::<Vec<_>>(), [0, 1]);
    assert_eq!(renaming.under(), None);
    let written = growing.function_type(Kind::Runs, &[binder(type_), binder(type_)], hole);
    let innermost = growing.variable(2, 0).unwrap();
    let mut builder = TermBuilder::new();
    let read_through = growing
        .write_into(
            (&mut builder, &mut WrittenSites::default()),
            written,
            &mut |hole| (hole == 8).then_some(innermost),
            &mut |_| None,
        )
        .unwrap();
    let mut direct = TermBuilder::new();
    let sort = direct.sort(None, None);
    let a = direct.bind();
    let b = direct.bind();
    let result = direct.variable(a);
    let expected =
        direct.function_type(Kind::Runs, &[(a, binder(sort)), (b, binder(sort))], result);
    let freeze = |type_: luminus_terms::Term, mut builder: TermBuilder| {
        let member = builder.reserve();
        builder.external(member, type_);
        builder.freeze().unwrap().shape()
    };
    assert!(freeze(read_through, builder) == freeze(expected, direct));
}

/// A write that names a variable refuses one past the binders it stands
/// under, and a depth past what a node holds, and panics at neither.
#[test]
fn a_write_of_the_store_that_grows_refuses_past_its_binders() {
    let growing: GrowingTerms<u32> = GrowingTerms::new();
    assert_eq!(growing.variable(1, 1), Err(Unwritten::OutsideBinders));
    assert_eq!(
        growing.unknown(2, 7, &[0, 2]),
        Err(Unwritten::OutsideBinders)
    );
    assert_eq!(growing.variable(1 << 24, 0), Err(Unwritten::TooDeep));
    assert_eq!(growing.unknown(1 << 24, 7, &[0]), Err(Unwritten::TooDeep));
    assert!(growing.variable(1, 0).is_ok());
}

/// Whether a term of the store that grows mentions a hole is kept with
/// it when it is written: a mention of one, or a term with a part that
/// mentions one, at any depth.
#[test]
fn a_term_that_grows_says_whether_it_mentions_a_hole() {
    let growing: GrowingTerms<u32> = GrowingTerms::new();
    let type_ = growing.sort_at(None, None);
    let hole = growing.unknown(1, 7, &[0]).unwrap();
    let a = growing.variable(1, 0).unwrap();
    assert!(growing.mentions_unknown(hole));
    assert!(!growing.mentions_unknown(a));
    let open = growing.function_type(Kind::Runs, &[binder(type_)], hole);
    let closed = growing.function_type(Kind::Runs, &[binder(type_)], a);
    assert!(growing.mentions_unknown(open));
    assert!(!growing.mentions_unknown(closed));
    let tuple = growing.tuple(&[type_, open]);
    assert!(growing.mentions_unknown(tuple));
    assert!(!growing.mentions_unknown(growing.tuple(&[type_, closed])));
}

/// A function type of the store that grows may hold an unknown for its
/// kind: it is read as one, it mentions an unknown, and it is written
/// into a builder with the kind the unknown stands for.
#[test]
fn a_kind_that_grows_waits_on_its_unknown() {
    let growing: GrowingTerms<u32> = GrowingTerms::new();
    let type_ = growing.sort_at(None, None);
    let a = growing.variable(1, 0).unwrap();
    let waits = growing.function_type(Kinded::Waits(9), &[binder(type_)], a);
    let Form::FunctionType { kind, .. } = growing.form(waits) else {
        panic!("a function type is read as one");
    };
    assert_eq!(kind, Kinded::Waits(9));
    assert!(growing.mentions_unknown(waits));
    let mut builder = TermBuilder::new();
    let written = growing
        .write_into(
            (&mut builder, &mut WrittenSites::default()),
            waits,
            &mut |_| None,
            &mut |kind| (kind == 9).then_some(Kinded::Is(Kind::Erased)),
        )
        .unwrap();
    let Form::FunctionType { kind, .. } = builder.form(written) else {
        panic!("a function type is written as one");
    };
    assert_eq!(kind, Kinded::Is(Kind::Erased));
    let mut builder = TermBuilder::new();
    assert_eq!(
        growing.write_into(
            (&mut builder, &mut WrittenSites::default()),
            waits,
            &mut |_| None,
            &mut |_| None
        ),
        Err(luminus_terms::WriteError::Untold(9))
    );
}

/// A node of the store that grows written again over its own parts, in
/// the order `Form::parts_as` lists them, is itself; over other parts, it
/// is the node of the same form over those; a `match` is none.
#[test]
fn a_node_that_grows_is_written_again_over_its_parts() {
    let growing: GrowingTerms<u32> = GrowingTerms::new();
    let sort = growing.sort_at(None, None);
    let a = growing.variable(1, 0).unwrap();
    let written = growing.function_type(Kind::Runs, &[binder(sort)], a);
    let mut parts = Vec::new();
    growing
        .form(written)
        .parts(|branch| growing.branch_form(branch), &mut |part, _| {
            parts.push(part)
        });
    assert_eq!(parts, [sort, a]);
    assert_eq!(growing.with_parts(written, &parts), Some(written));
    let hole = growing.unknown(1, 3, &[0]).unwrap();
    assert_eq!(
        growing.with_parts(written, &[sort, hole]),
        Some(growing.function_type(Kind::Runs, &[binder(sort)], hole))
    );
    assert_eq!(growing.with_parts(written, &[sort]), None);
}

/// A term goes one deeper than its deepest part, and a number as many
/// more as its magnitude, so a number's predecessor lies below it.
#[test]
fn a_number_goes_as_deep_as_its_magnitude() {
    let growing: GrowingTerms<u32> = GrowingTerms::new();
    let sort = growing.sort_at(None, None);
    assert_eq!(growing.depth(sort), 1);
    let five = growing.number(sort, false, &[5]);
    let four = growing.number(sort, false, &[4]);
    assert_eq!(growing.depth(five), 7);
    assert!(growing.depth(four) < growing.depth(five));
    let tuple = growing.tuple(&[five, sort]);
    assert_eq!(growing.depth(tuple), 8);
    let offset = growing.offset(sort, &[2], four);
    assert_eq!(growing.depth(offset), 9);
}

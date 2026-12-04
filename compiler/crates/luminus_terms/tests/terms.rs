//! The builder and the frozen block through their public interface.

use luminus_structures::Set;
use luminus_terms::{
    Among, Atom, Binder, BinderLevel, Block, Declaration, Default, Depth, Edge, Form, FreezeError,
    Kind, Levels, One, OneKind, Place, Primitive, Read, Target, TermBuilder, Unreadable, Variance,
    WrittenPrimitive,
};

/// Whether a form is the variable that names the binder `count` binders
/// out from the innermost.
fn is_variable<U>(form: Form<'_, U>, count: u32) -> bool {
    matches!(form.variable(), Some(index) if index.among(count + 1) == Among::Binder(0))
}

/// The depth under `count` binders.
fn depth(count: u32) -> Depth {
    Depth::OUTERMOST.deeper(count)
}

/// The binder opened under `count` others.
fn level(count: u32) -> BinderLevel {
    depth(count + 1).innermost().unwrap()
}

fn binder(type_: luminus_terms::Term) -> Binder {
    Binder {
        type_,
        name: None,
        mark: None,
        constant: false,
        in_hand: false,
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
    builder
        .function_type(
            Kind::Runs,
            &[(t, binder(type_.term())), (value, binder(t_term.term()))],
            result,
        )
        .term()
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
            &[(t, binder(type_.term())), (value, binder(t_term.term()))],
            result,
        )
    };
    let (first, second) = (build(&mut builder), build(&mut builder));
    assert_eq!(first, second);
    assert_eq!(builder.free_range(first.term()), depth(0));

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
    assert!(is_variable(builder.form(outer_term.term()), 1));
    assert!(is_variable(builder.form(inner_term.term()), 0));
    assert_eq!(builder.free_range(outer_term.term()), depth(2));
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
    let Some((type_, _, _, _, _, _)) = plain_declaration.external() else {
        panic!("the member is declared with no body");
    };
    let Some((_, binders, result)) = plain.form(type_).function_type() else {
        panic!("the type is a function type");
    };
    assert_eq!(binders.len(), 2);
    assert!(is_variable(plain.form(result), 1));
    assert!(is_variable(plain.form(binders.get(1).type_), 0));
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
    let inner = builder.function_type(Kind::Runs, &[(value, binder(unknown_here.term()))], result);
    let outer = builder.function_type(Kind::Runs, &[(t, binder(type_.term()))], inner);
    builder.external(member, outer);

    // The solution is written under the binders of the unknown, after
    // they closed.
    let detached = builder.detach(builder.unknown_depth(unknown));
    let solution = builder.at(level(0));
    builder.attach(detached);
    builder.solve(unknown, solution);

    let block = builder.freeze().unwrap();
    let Some((type_, _, _, _, _, _)) = block.declaration(member).and_then(Declaration::external)
    else {
        panic!("the member is declared with no body");
    };
    let Some((_, _, result)) = block.form(type_).function_type() else {
        panic!("the type is a function type");
    };
    let Some((_, binders, result)) = block.form(result).function_type() else {
        panic!("its result is a function type");
    };
    // `T` is the innermost binder where `value` is declared, and one
    // further out under `value`.
    assert!(is_variable(block.form(binders.get(0).type_), 0));
    assert!(is_variable(block.form(result), 1));
    assert_eq!(block.free_range(type_), depth(0));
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
    let inner = builder.function_type(Kind::Runs, &[(value, binder(type_.term()))], deeper);
    let outer = builder.function_type(Kind::Runs, &[(t, binder(type_.term()))], inner);
    builder.external(member, outer);
    let detached = builder.detach(depth(1));
    let solution = builder.at(level(0));
    builder.attach(detached);
    builder.solve(unknown, solution);

    let block = builder.freeze().unwrap();
    let Some((type_, _, _, _, _, _)) = block.declaration(member).and_then(Declaration::external)
    else {
        panic!("the member is declared with no body");
    };
    let Some((_, _, result)) = block.form(type_).function_type() else {
        panic!("the type is a function type");
    };
    let Some((_, _, result)) = block.form(result).function_type() else {
        panic!("its result is a function type");
    };
    assert!(is_variable(block.form(result), 1));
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
    let raised = builder.function_type(Kind::Runs, &[(x, binder(type_.term()))], v_here);
    let detached = builder.detach(builder.unknown_depth(v));
    let solution = builder.at(level(1));
    builder.attach(detached);
    builder.solve(v, solution);
    let y = builder.bind();
    let detached = builder.detach(depth(1));
    let (u, _) = builder.unknown();
    builder.attach(detached);
    builder.solve(u, raised);
    let deeper = builder.unknown_mention(u);
    let inner = builder.function_type(Kind::Runs, &[(y, binder(type_.term()))], deeper);
    let outer = builder.function_type(Kind::Runs, &[(t, binder(type_.term()))], inner);
    builder.external(member, outer);

    let block = builder.freeze().unwrap();
    let Some((type_, _, _, _, _, _)) = block.declaration(member).and_then(Declaration::external)
    else {
        panic!("the member is declared with no body");
    };
    let Some((_, _, result)) = block.form(type_).function_type() else {
        panic!("the type is a function type");
    };
    let Some((_, _, result)) = block.form(result).function_type() else {
        panic!("its result is a function type");
    };
    let Some((_, _, result)) = block.form(result).function_type() else {
        panic!("what is raised is a function type");
    };
    assert!(is_variable(block.form(result), 0));
}

/// The result of `function (T: Type, a: Type, b: Type) -> ?(b, a)`, with
/// `?` made under `T` and solved to a function of `kind` of two binders
/// `(x, y)` whose body `body` writes, given the level of `T`, `x` and `y`,
/// bound with a function type of its binders, as every solution that only
/// checks is (`TermBuilder::bound_with_type`).
fn frozen_applied(
    kind: Kind,
    body: impl FnOnce(&mut TermBuilder, [BinderLevel; 3]) -> luminus_terms::Term,
) -> (luminus_terms::Block, luminus_terms::Term) {
    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let site = builder.site();
    let type_ = builder.sort(None, Some(site));
    let t = builder.bind();
    let (unknown, _) = builder.unknown();
    let a = builder.bind();
    let b = builder.bind();
    let (b_term, a_term) = (builder.variable(b), builder.variable(a));
    let mention = builder.unknown_mention(unknown);
    let applied = builder.application(mention, &[b_term.term(), a_term.term()]);
    let result = builder.function_type(
        Kind::Runs,
        &[
            (t, binder(type_.term())),
            (a, binder(type_.term())),
            (b, binder(type_.term())),
        ],
        applied,
    );
    builder.external(member, result);
    let detached = builder.detach(builder.unknown_depth(unknown));
    let x = builder.bind();
    let y = builder.bind();
    let written = body(&mut builder, [level(0), level(1), level(2)]);
    let solution = builder.function(
        kind,
        &[(x, binder(type_.term())), (y, binder(type_.term()))],
        written,
    );
    let (x, y) = (builder.bind(), builder.bind());
    let of = builder.function_type(
        kind,
        &[(x, binder(type_.term())), (y, binder(type_.term()))],
        type_,
    );
    let solution = builder.bound_with_type(solution, of);
    builder.attach(detached);
    builder.solve(unknown, solution);
    let block = builder.freeze().unwrap();
    let Some((type_, _, _, _, _, _)) = block.declaration(member).and_then(Declaration::external)
    else {
        panic!("the member is declared with no body");
    };
    let Some((_, _, result)) = block.form(type_).function_type() else {
        panic!("the type is a function type");
    };
    (block, result)
}

/// An unknown solved to a function that runs nowhere and applied is
/// frozen as the body under the arguments: no frozen term holds a
/// function a solution was written as.
#[test]
fn an_unknown_solved_to_a_function_and_applied_freezes_computed() {
    // `?(b, a)` with `? = function (x, y) { y }` is `a`.
    let (block, result) = frozen_applied(Kind::Erased, |builder, [_, _, y]| builder.at(y).term());
    assert!(is_variable(block.form(result), 1));
    // With `? = function (x, y) { (T, x) }`, `(T, b)`: `T` is raised by
    // the binders between and `x` is the argument.
    let (block, result) = frozen_applied(Kind::Erased, |builder, [t, x, _]| {
        let (t, x) = (builder.at(t), builder.at(x));
        builder.tuple(&[t.term(), x.term()])
    });
    let Some(fields) = block.form(result).tuple() else {
        panic!("the body is a tuple");
    };
    assert!(is_variable(block.form(fields.get(0)), 2));
    assert!(is_variable(block.form(fields.get(1)), 0));
    // With `? = function (x, y) { function (z: Type) { x } }`, the
    // argument `b` is raised by the binder `z` it stands under.
    let (block, result) = frozen_applied(Kind::Erased, |builder, [_, x, _]| {
        let site = builder.site();
        let type_ = builder.sort(None, Some(site));
        let z = builder.bind();
        let x = builder.at(x);
        builder.function(Kind::Erased, &[(z, binder(type_.term()))], x)
    });
    let Some((_, _, body)) = block.form(result).function() else {
        panic!("the body is a function");
    };
    assert!(is_variable(block.form(body), 1));
    // A function that runs is written as it was, applied.
    let (block, result) = frozen_applied(Kind::Runs, |builder, [_, _, y]| builder.at(y).term());
    assert!(block.form(result).application().is_some());
}

/// `{ pair: (a: Type, b: a) = (Type, T); (first, second) = pair; second }`
/// under a binder `T`, as the body of `function (T: Type) -> ...`.
#[test]
fn a_sequence_is_one_term_and_freezes_with_its_statements() {
    use luminus_terms::Bound;
    let mut builder = TermBuilder::new();
    let site = builder.site();
    let sort = builder.sort(None, Some(site));
    let outer = builder.bind();
    let outer_term = builder.variable(outer);

    let a = builder.bind();
    let a_term = builder.variable(a);
    let b = builder.bind();
    let tuple_type = builder.tuple_type(&[(a, binder(sort.term())), (b, binder(a_term.term()))]);
    let tuple = builder.tuple(&[sort.term(), outer_term.term()]);

    let pair = builder.bind();
    let pair_term = builder.variable(pair);
    let pair_name = builder.name("pair");
    let (first, second) = (builder.bind(), builder.bind());
    let result = builder.variable(second);
    let projected = builder.projection(pair_term, 1);
    assert!(matches!(
        builder.form(projected.term()).projection(),
        Some((_, 1))
    ));
    let sequence = builder.sequence(
        &[
            Bound::Bind {
                name: (pair, Some(pair_name)),
                type_: tuple_type.term(),
                mark: None,
                constant: false,
                value: tuple,
            },
            Bound::Open {
                value: pair_term,
                names: vec![(first, None), (second, None)],
            },
        ],
        result,
    );
    // The sequence sees the binder outside it and none of its own names.
    assert_eq!(builder.free_range(sequence), depth(1));
    let function = builder.function(Kind::Runs, &[(outer, binder(sort.term()))], sequence);
    let member = builder.reserve();
    builder.define(member, sort, function);
    let block = builder.freeze().expect("the block is closed");

    let Some((_, body)) = block.declaration(member).and_then(Declaration::definition) else {
        panic!("the member is a definition");
    };
    let Some((_, _, body)) = block.form(body).function() else {
        panic!("the body is a function");
    };
    let Some((statements, result)) = block.form(body).sequence() else {
        panic!("the body of the function is a sequence with a result");
    };
    assert_eq!((statements.len(), statements.slots()), (2, 3));
    assert!(is_variable(block.form(result), 0));
    let read: Vec<_> = statements.iter().collect();
    let Some((type_, name, _, _, value)) = read[0].bind() else {
        panic!("the first statement binds");
    };
    assert_eq!(name.map(|name| block.name(name)), Some("pair"));
    assert!(matches!(block.form(type_).tuple_type(), Some(binders) if binders.len() == 2));
    let Some(fields) = block.form(value).tuple() else {
        panic!("the value is a tuple");
    };
    assert!(is_variable(block.form(fields.get(1)), 0));
    let Some((value, names)) = read[1].open() else {
        panic!("the second statement opens");
    };
    assert_eq!(names.len(), 2);
    assert!(is_variable(block.form(value.term()), 0));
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
    // The paths named for the levels go with them, and no word of the
    // block holds them.
    let words = block.to_bytes(|_, _| 0);
    block.forget_levels();
    assert_eq!((block.path_site(site, above), block.sites()), (None, 2));
    assert!(!block.has_levels());
    assert_eq!(block.to_bytes(|_, _| 0), words);
}

/// The sites of the sorts a term of a block reaches, in the order of its
/// fields.
#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "the test writes tuples of sorts, and fails at any other form"
)]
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
                builder.sort(None, Some(left)).term(),
                builder.sort(None, Some(right)).term(),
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
        let Some((_, body)) = block.declaration(member).and_then(Declaration::definition) else {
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
    builder.abandon(depth(0));
    let _ = deep;
    builder.external(member, sort);
    assert!(matches!(builder.freeze(), Err(FreezeError::TooLarge)));
}

/// The binder at a level is the one of the scope the writer stands in,
/// set aside or open: a walk taken up into the scope of an unknown reads
/// each level as that scope had it, and a binder opened at that level
/// elsewhere since is another (`TermBuilder::binder_serial`).
#[test]
fn the_binders_of_an_unknown_are_read_set_aside() {
    let mut builder = TermBuilder::new();
    // The builder numbers binders from 1, in the order opened.
    let (outer, other, inner) = (Some(1), Some(2), Some(3));
    builder.bind();
    let (unknown, _) = builder.unknown();
    builder.abandon(depth(0));
    builder.bind();
    assert_eq!(builder.binder_serial(level(0)), other);
    let detached = builder.detach_into(unknown);
    assert_eq!(builder.binder_serial(level(0)), outer);
    builder.bind();
    assert_eq!(builder.binder_serial(level(1)), inner);
    assert_eq!(builder.binder_serial(level(0)), outer);
    assert_eq!(builder.binder_serial(level(2)), None);
    builder.attach(detached);
    assert_eq!(builder.binder_serial(level(0)), other);
    assert_eq!(builder.binder_serial(level(1)), None);
}

/// The address of a field of a constructor past what the word of a
/// primitive holds: the builder writes on, and freezing refuses the block.
#[test]
fn a_constructor_past_what_a_primitive_holds_is_refused_at_freeze() {
    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let site = builder.site();
    let sort = builder.sort(None, Some(site));
    let constructor = luminus_terms::ConstructorNumber::each((1 << 28) + 1)
        .next_back()
        .expect("a constructor of that number");
    let address = builder.primitive(
        sort,
        WrittenPrimitive::FieldAddress {
            constructor,
            field: 0,
            address: sort,
        },
    );
    builder.external(member, address);
    assert!(matches!(builder.freeze(), Err(FreezeError::TooLarge)));
}

/// A primitive is read back by name, and bytes whose record of a
/// primitive says another count of parts than it takes are no block.
#[test]
fn a_primitive_reads_back_by_name_and_a_wrong_count_is_unreadable() {
    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let site = builder.site();
    let sort = builder.sort(None, Some(site));
    let cut = builder.primitive(
        sort,
        WrittenPrimitive::CutThrough {
            instance: sort,
            token: sort,
        },
    );
    builder.external(member, cut);
    let block = builder.freeze().unwrap();
    let Some((type_, _, _, _, _, _)) = block.declaration(member).and_then(Declaration::external)
    else {
        panic!("the member is declared with no body");
    };
    assert!(matches!(
        block.form(type_).primitive(),
        Some((_, Primitive::CutThrough { .. }))
    ));
    let mut words: Vec<u32> = block
        .to_bytes(|_, _| 0)
        .as_chunks::<4>()
        .0
        .iter()
        .map(|word| u32::from_le_bytes(*word))
        .collect();
    let bytes =
        |words: &[u32]| -> Vec<u8> { words.iter().flat_map(|word| word.to_le_bytes()).collect() };
    assert!(Block::from_bytes(&bytes(&words), |_| None).is_ok());
    // Its record: a cut through an instance, a second number of zero and
    // two parts. As a cut of an access, it has one part too many.
    let through = words
        .windows(3)
        .position(|record| record == [1 << 4 | 1, 0, 2])
        .expect("the bytes hold the record of the cut");
    words[through] = 1;
    assert_eq!(
        Block::from_bytes(&bytes(&words), |_| None).unwrap_err(),
        Unreadable
    );
}

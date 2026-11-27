//! The kernel through its public interface: blocks it admits, blocks it
//! refuses, and the rules run by someone who has unknowns.

use std::sync::Arc;

use luminus_kernel::{
    Blocked, Check, Conversion, Environment, Facts, Fresh, Given, Kernel, LeastRanks, Limits,
    NotFrozen, Ranks, Refusal, Refused, Region, Run, Showing, Shown, Value, Writer, Wrong,
};
use luminus_structures::Map;
use luminus_terms::{
    Binder, Block, Bound, Declaration, Default, Kind, Known, Measure, Member, Read, Site, Target,
    Term, TermBuilder, Unknown, Variable,
};

fn frozen(builder: TermBuilder) -> Block {
    builder.freeze().unwrap()
}

/// What the kernel answers of a block, shown with the ranks a proposer
/// finds.
fn shown(kernel: &mut Kernel, block: Block) -> Shown {
    kernel.admit(
        block,
        luminus_kernel::RowsInForce::default(),
        LeastRanks::new(Limits::default()),
    )
}

/// The block of a builder, admitted.
fn admitted(kernel: &mut Kernel, builder: TermBuilder) -> Arc<Block> {
    let shown = shown(kernel, frozen(builder));
    shown.admitted.unwrap();
    shown.block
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

/// A closure that writes into a builder whose imports are held for
/// `'s`, given that type: the closure's own annotation of its argument
/// would make it hold for every lifetime.
fn writing<'s, T, F: Fn(&mut TermBuilder<'s>) -> T>(write: F) -> F {
    write
}

/// `writing`, for a closure given one more argument.
fn writing_with<'s, A, T, F: Fn(&mut TermBuilder<'s>, A) -> T>(write: F) -> F {
    write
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

fn naturals(kernel: &mut Kernel) -> Naturals {
    let mut builder = TermBuilder::new();
    let (natural, zero, successor) = (builder.reserve(), builder.reserve(), builder.reserve());
    let type_ = plain_type(&mut builder);
    builder.former(natural, type_, 0, None);
    let itself = builder.mention(Target::Own(natural), None);
    builder.constructor(zero, natural, itself);
    let successor_type = arrow(&mut builder, &[itself], itself);
    builder.constructor(successor, natural, successor_type);
    let block = admitted(kernel, builder);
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
fn addition(kernel: &mut Kernel, naturals: &Naturals) -> (Arc<Block>, Member) {
    let (block, add) = addition_by(naturals, &[Measure::Parameter(0)]);
    let shown = shown(kernel, block);
    shown.admitted.unwrap();
    (shown.block, add)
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

/// `Sized = type (size: Natural) { Make }`: a type that depends on a
/// number, so that typing a `Make` compares two numbers.
struct Sized {
    block: Arc<Block>,
    sized: Member,
    make: Member,
}

fn sized(kernel: &mut Kernel, naturals: &Naturals) -> Sized {
    let mut builder = TermBuilder::new();
    let (sized, make) = (builder.reserve(), builder.reserve());
    let natural = naturals.type_(&mut builder);
    let type_ = plain_type(&mut builder);
    let former_type = arrow(&mut builder, &[natural], type_);
    builder.former(sized, former_type, 1, None);
    let size = builder.bind();
    let itself = builder.mention(Target::Own(sized), None);
    let size_term = builder.variable(size);
    let result = builder.application(itself, &[size_term]);
    let make_type = builder.function_type(Kind::Erased, &[(size, binder(natural))], result);
    builder.constructor(make, sized, make_type);
    let block = admitted(kernel, builder);
    Sized { block, sized, make }
}

impl Sized {
    /// A definition `Sized(expected) = .Make(given)`.
    fn definition<'s>(
        &'s self,
        builder: &mut TermBuilder<'s>,
        expected: Term,
        given: Term,
    ) -> Member {
        let member = builder.reserve();
        let sized = builder.import(&self.block, self.sized);
        let sized = builder.mention(sized, None);
        let type_ = builder.application(sized, &[expected]);
        let make = builder.import(&self.block, self.make);
        let make = builder.mention(make, None);
        let body = builder.application(make, &[given]);
        builder.define(member, type_, body);
        member
    }
}

fn admit(kernel: &mut Kernel, builder: TermBuilder) -> Result<(), Refused> {
    shown(kernel, frozen(builder)).admitted.map(|_| ())
}

fn refused(member: Member, reason: Wrong) -> Result<(), Refused> {
    Err(Refused {
        member: Some(member),
        reason,
    })
}

#[test]
fn a_type_that_computes_is_admitted_and_a_wrong_one_refused() {
    let mut kernel = Kernel::default();
    let naturals = naturals(&mut kernel);
    let (add_block, add) = addition(&mut kernel, &naturals);
    let sized = sized(&mut kernel, &naturals);

    let sum = writing(|builder| {
        let add = builder.import(&add_block, add);
        let add = builder.mention(add, None);
        let two = naturals.number(builder, 2);
        builder.application(add, &[two, two])
    });

    let mut builder = TermBuilder::new();
    let four = naturals.number(&mut builder, 4);
    let given = sum(&mut builder);
    sized.definition(&mut builder, four, given);
    assert_eq!(admit(&mut kernel, builder), Ok(()));

    let mut builder = TermBuilder::new();
    let three = naturals.number(&mut builder, 3);
    let given = sum(&mut builder);
    let member = sized.definition(&mut builder, three, given);
    assert_eq!(
        admit(&mut kernel, builder),
        refused(member, Wrong::Mismatch)
    );
}

#[test]
fn a_function_over_any_type_is_admitted_and_called() {
    let mut kernel = Kernel::default();
    let naturals = naturals(&mut kernel);

    // identity = function (T: Type, value: T) -> T { value }
    let mut builder = TermBuilder::new();
    let (identity, used) = (builder.reserve(), builder.reserve());
    let type_ = plain_type(&mut builder);
    let signature = |builder: &mut TermBuilder| {
        let t = builder.bind();
        let t_term = builder.variable(t);
        let value = builder.bind();
        let t_inside = builder.variable(t);
        (
            [(t, binder(type_)), (value, binder(t_term))],
            t_inside,
            value,
        )
    };
    let (binders, result, _) = signature(&mut builder);
    let identity_type = builder.function_type(Kind::Erased, &binders, result);
    let (binders, _, value) = signature(&mut builder);
    let value = builder.variable(value);
    let body = builder.function(Kind::Erased, &binders, value);
    builder.define(identity, identity_type, body);

    // used: Natural = identity(Natural, 1)
    let natural = naturals.type_(&mut builder);
    let one = naturals.number(&mut builder, 1);
    let itself = builder.mention(Target::Own(identity), None);
    let call = builder.application(itself, &[natural, one]);
    builder.define(used, natural, call);
    assert_eq!(admit(&mut kernel, builder), Ok(()));
}

#[test]
fn a_match_on_a_type_with_a_parameter_is_admitted() {
    let mut kernel = Kernel::default();
    let naturals = naturals(&mut kernel);
    let sized = sized(&mut kernel, &naturals);

    // Option = type (T: Type) { None, Some(value: T) }
    let mut builder = TermBuilder::new();
    let (option, none, some) = (builder.reserve(), builder.reserve(), builder.reserve());
    let type_ = plain_type(&mut builder);
    let former_type = arrow(&mut builder, &[type_], type_);
    builder.former(option, former_type, 1, None);
    let itself = builder.mention(Target::Own(option), None);
    let t = builder.bind();
    let t_term = builder.variable(t);
    let result = builder.application(itself, &[t_term]);
    let none_type = builder.function_type(Kind::Erased, &[(t, binder(type_))], result);
    builder.constructor(none, option, none_type);
    let t = builder.bind();
    let t_term = builder.variable(t);
    let value = builder.bind();
    let t_inside = builder.variable(t);
    let result = builder.application(itself, &[t_inside]);
    let some_type = builder.function_type(
        Kind::Erased,
        &[(t, binder(type_)), (value, binder(t_term))],
        result,
    );
    builder.constructor(some, option, some_type);
    let options = admitted(&mut kernel, builder);

    // or = function (T: Type, option: Option(T), otherwise: T) -> T {
    //     match option { .None { otherwise } .Some(value) { value } } }
    let mut builder = TermBuilder::new();
    let or = builder.reserve();
    let type_ = plain_type(&mut builder);
    let option_target = builder.import(&options, option);
    let option_term = builder.mention(option_target, None);
    let signature = |builder: &mut TermBuilder| {
        let t = builder.bind();
        let t_term = builder.variable(t);
        let option_type = builder.application(option_term, &[t_term]);
        let option = builder.bind();
        let t_term = builder.variable(t);
        let otherwise = builder.bind();
        let binders = [
            (t, binder(type_)),
            (option, binder(option_type)),
            (otherwise, binder(t_term)),
        ];
        (binders, t, option, otherwise)
    };
    let (binders, t, _, _) = signature(&mut builder);
    let result = builder.variable(t);
    let or_type = builder.function_type(Kind::Erased, &binders, result);
    let (binders, t, option_variable, otherwise) = signature(&mut builder);
    let scrutinee = builder.variable(option_variable);
    let scrutinized = builder.bind();
    let t_term = builder.variable(t);
    let motive = builder.branch(&[(scrutinized, None)], t_term);
    let otherwise = builder.variable(otherwise);
    let none_branch = builder.branch(&[], otherwise);
    let value = builder.bind();
    let value_term = builder.variable(value);
    let some_branch = builder.branch(&[(value, None)], value_term);
    let chosen = builder.match_(
        scrutinee,
        motive,
        &[(0, none_branch), (1, some_branch)],
        None,
    );
    let body = builder.function(Kind::Erased, &binders, chosen);
    builder.define(or, or_type, body);
    builder.close_cycle(&[(or, &[], Box::default())]);

    // Sized(2) = .Make(or(Natural, .Some(Natural, 2), 0))
    let natural = naturals.type_(&mut builder);
    let (zero, two) = (
        naturals.number(&mut builder, 0),
        naturals.number(&mut builder, 2),
    );
    let some_target = builder.import(&options, some);
    let some_term = builder.mention(some_target, None);
    let some_two = builder.application(some_term, &[natural, two]);
    let itself = builder.mention(Target::Own(or), None);
    let call = builder.application(itself, &[natural, some_two, zero]);
    sized.definition(&mut builder, two, call);
    assert_eq!(admit(&mut kernel, builder), Ok(()));
}

/// `replicate`, stated to be the list of `count` copies of an item, with
/// the body at `.Successor(p)` that `copies` writes: an array that
/// repeats an item a count that is no closed number is that list
/// (`convert.rs`, `repeated_step`), so a block that states it of a member
/// whose body is not the copies is refused.
fn replicate_admitted(copies: bool) -> Result<(), Refused> {
    let mut kernel = Kernel::default();
    // `Natural` and `List`, each stated the name the rules know.
    let mut builder = TermBuilder::new();
    let (natural, zero, successor) = (builder.reserve(), builder.reserve(), builder.reserve());
    let type_ = plain_type(&mut builder);
    builder.former(natural, type_, 0, None);
    let itself = builder.mention(Target::Own(natural), None);
    builder.constructor(zero, natural, itself);
    let successor_type = arrow(&mut builder, &[itself], itself);
    builder.constructor(successor, natural, successor_type);
    builder.state_known(natural, Some(Known::Natural));
    let naturals = admitted(&mut kernel, builder);

    let mut builder = TermBuilder::new();
    let (list, empty, prepend) = (builder.reserve(), builder.reserve(), builder.reserve());
    let type_ = plain_type(&mut builder);
    let former_type = arrow(&mut builder, &[type_], type_);
    builder.former(list, former_type, 1, None);
    let itself = builder.mention(Target::Own(list), None);
    let t = builder.bind();
    let t_term = builder.variable(t);
    let result = builder.application(itself, &[t_term]);
    let empty_type = builder.function_type(Kind::Erased, &[(t, binder(type_))], result);
    builder.constructor(empty, list, empty_type);
    let t = builder.bind();
    let head_type = builder.variable(t);
    let head = builder.bind();
    let t_term = builder.variable(t);
    let tail_type = builder.application(itself, &[t_term]);
    let tail = builder.bind();
    let t_term = builder.variable(t);
    let result = builder.application(itself, &[t_term]);
    let prepend_type = builder.function_type(
        Kind::Erased,
        &[
            (t, binder(type_)),
            (head, binder(head_type)),
            (tail, binder(tail_type)),
        ],
        result,
    );
    builder.constructor(prepend, list, prepend_type);
    builder.state_known(list, Some(Known::List));
    let lists = admitted(&mut kernel, builder);

    // replicate = function (T: Type, count: Natural, item: T) -> List(T) {
    //     match count { .Zero { .Nil } .Successor(p) { copies } } }
    let mut builder = TermBuilder::new();
    let replicate = builder.reserve();
    let type_ = plain_type(&mut builder);
    let natural = builder.import(&naturals, natural);
    let natural = builder.mention(natural, None);
    let list = builder.import(&lists, list);
    let list = builder.mention(list, None);
    let empty = builder.import(&lists, empty);
    let empty = builder.mention(empty, None);
    let prepend = builder.import(&lists, prepend);
    let prepend = builder.mention(prepend, None);
    let signature = |builder: &mut TermBuilder| {
        let t = builder.bind();
        let count = builder.bind();
        let item_type = builder.variable(t);
        let item = builder.bind();
        let binders = [
            (t, binder(type_)),
            (count, binder(natural)),
            (item, binder(item_type)),
        ];
        (binders, t, count, item)
    };
    let (binders, t, _, _) = signature(&mut builder);
    let t_term = builder.variable(t);
    let result = builder.application(list, &[t_term]);
    let replicate_type = builder.function_type(Kind::Erased, &binders, result);
    let (binders, t, count, item) = signature(&mut builder);
    let scrutinee = builder.variable(count);
    let scrutinized = builder.bind();
    let t_term = builder.variable(t);
    let list_of = builder.application(list, &[t_term]);
    let motive = builder.branch(&[(scrutinized, None)], list_of);
    let t_term = builder.variable(t);
    let none = builder.application(empty, &[t_term]);
    let at_zero = builder.branch(&[], none);
    let p = builder.bind();
    let t_term = builder.variable(t);
    let below = if copies {
        let (p_term, item_term) = (builder.variable(p), builder.variable(item));
        let itself = builder.mention(Target::Own(replicate), None);
        let rest = builder.application(itself, &[t_term, p_term, item_term]);
        builder.application(prepend, &[t_term, item_term, rest])
    } else {
        builder.application(empty, &[t_term])
    };
    let at_successor = builder.branch(&[(p, None)], below);
    let chosen = builder.match_(scrutinee, motive, &[(0, at_zero), (1, at_successor)], None);
    let body = builder.function(Kind::Erased, &binders, chosen);
    builder.define(replicate, replicate_type, body);
    builder.close_cycle(&[(replicate, &[Measure::Parameter(1)], Box::default())]);
    builder.state_known(replicate, Some(Known::Replicate));
    admit(&mut kernel, builder)
}

#[test]
fn replicate_is_stated_only_of_the_copies() {
    assert_eq!(replicate_admitted(true), Ok(()));
    assert!(replicate_admitted(false).is_err());
}

#[test]
fn what_does_not_stand_is_refused_with_its_reason() {
    let mut kernel = Kernel::default();
    let naturals = naturals(&mut kernel);

    // A body that is not of the declared type.
    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let natural = naturals.type_(&mut builder);
    let type_ = arrow(&mut builder, &[natural], natural);
    let zero = naturals.number(&mut builder, 0);
    builder.define(member, type_, zero);
    assert_eq!(
        admit(&mut kernel, builder),
        refused(member, Wrong::Mismatch)
    );

    // A call with too many arguments.
    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let natural = naturals.type_(&mut builder);
    let zero = naturals.number(&mut builder, 0);
    let successor = builder.import(&naturals.block, naturals.successor);
    let successor = builder.mention(successor, None);
    let call = builder.application(successor, &[zero, zero]);
    builder.define(member, natural, call);
    assert_eq!(
        admit(&mut kernel, builder),
        refused(member, Wrong::ArgumentCount)
    );

    // A `match` on a variable with a branch for one constructor of two:
    // the other fits, and has none.
    let one_branch = writing_with(|builder, default: bool| {
        let member = builder.reserve();
        let natural = naturals.type_(builder);
        let type_ = arrow(builder, &[natural], natural);
        let zero = naturals.number(builder, 0);
        let n = builder.bind();
        let scrutinee = builder.variable(n);
        let scrutinized = builder.bind();
        let motive = builder.branch(&[(scrutinized, None)], natural);
        let only = builder.branch(&[], zero);
        let other = default.then(|| builder.branch(&[], zero));
        let chosen = builder.match_(scrutinee, motive, &[(0, only)], other);
        let body = builder.function(Kind::Erased, &[(n, binder(natural))], chosen);
        builder.define(member, type_, body);
        member
    });
    let mut builder = TermBuilder::new();
    let member = one_branch(&mut builder, false);
    assert_eq!(
        admit(&mut kernel, builder),
        refused(member, Wrong::MissingBranch(1))
    );
    // With a default branch every constructor has one.
    let mut builder = TermBuilder::new();
    one_branch(&mut builder, true);
    assert_eq!(admit(&mut kernel, builder), Ok(()));

    // A `match` on a value written with its constructor: no other
    // constructor fits, so that one branch is all of them.
    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let natural = naturals.type_(&mut builder);
    let zero = naturals.number(&mut builder, 0);
    let scrutinized = builder.bind();
    let motive = builder.branch(&[(scrutinized, None)], natural);
    let only = builder.branch(&[], zero);
    let chosen = builder.match_(zero, motive, &[(0, only)], None);
    builder.define(member, natural, chosen);
    assert_eq!(admit(&mut kernel, builder), Ok(()));

    // A constructor whose type ends in another type.
    let mut builder = TermBuilder::new();
    let (former, constructor) = (builder.reserve(), builder.reserve());
    let type_ = plain_type(&mut builder);
    builder.former(former, type_, 0, None);
    let natural = naturals.type_(&mut builder);
    builder.constructor(constructor, former, natural);
    assert_eq!(
        admit(&mut kernel, builder),
        refused(constructor, Wrong::ConstructorResult)
    );

    // A declared type that mentions a member declared after it.
    let mut builder = TermBuilder::new();
    let (first, second) = (builder.reserve(), builder.reserve());
    let later = builder.mention(Target::Own(second), None);
    builder.external(first, later);
    let type_ = plain_type(&mut builder);
    builder.external(second, type_);
    assert_eq!(
        admit(&mut kernel, builder),
        refused(first, Wrong::Undeclared)
    );
}

#[test]
fn a_block_that_mentions_a_block_not_admitted_is_refused() {
    let mut kernel = Kernel::default();
    let naturals = naturals(&mut Kernel::default());
    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let natural = naturals.type_(&mut builder);
    let zero = naturals.number(&mut builder, 0);
    builder.define(member, natural, zero);
    assert_eq!(
        admit(&mut kernel, builder),
        Err(Refused {
            member: None,
            reason: Wrong::NotAdmitted
        })
    );
}

/// A numeral of a hundred thousand successors nests that deep, and is
/// admitted on a stack that grows; with a stack that may grow by eight
/// megabytes it is refused, and nothing else changes.
#[test]
fn a_term_nests_as_deep_as_the_stack_may_grow() {
    for (stack, answer) in [
        (2 << 30, None),
        (8 << 20, Some(Wrong::Bound(luminus_kernel::Budget::Stack))),
    ] {
        let mut kernel = Kernel::new(Limits {
            stack,
            ..Limits::default()
        });
        let naturals = naturals(&mut kernel);
        let mut builder = TermBuilder::new();
        let member = builder.reserve();
        let natural = naturals.type_(&mut builder);
        let deep = naturals.number(&mut builder, 100_000);
        builder.define(member, natural, deep);
        let expected = answer.map_or(Ok(()), |wrong| refused(member, wrong));
        assert_eq!(admit(&mut kernel, builder), expected);
    }
}

/// Someone who runs the rules with unknowns: it solves an unknown that
/// stands alone to a term the test gives for the other side, and waits
/// otherwise.
struct Trial {
    /// The term of each value the test may solve an unknown to.
    terms: Map<Value<Unknown>, Term>,
}

impl Run<'_> for Trial {
    type Unknown = Unknown;
}

/// What conversion left blocked, gone on from as the test's run solves:
/// a pair whose unknown stands alone against a value the test gave a term
/// for is solved to it, and the rest is left.
fn solved<'s>(check: &mut Check<'s, Trial>, blocked: Blocked<Unknown>) -> Conversion<Unknown> {
    let mut left = Vec::new();
    for pair in check.blocked_pairs(blocked) {
        let solution = pair
            .headed()
            .and_then(|(_, _, other)| check.run().terms.get(&other).copied());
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
/// from by the test's run (`solved`).
fn converted<'s>(
    check: &mut Check<'s, Trial>,
    left: Value<Unknown>,
    right: Value<Unknown>,
) -> Result<Conversion<Unknown>, Wrong> {
    Ok(match check.conversion(left, right)? {
        Conversion::Blocked(blocked) => solved(check, blocked),
        answer => answer,
    })
}

#[test]
fn a_comparison_waits_on_an_unknown_and_one_given_up_leaves_nothing() {
    let mut kernel = Kernel::default();
    let naturals = naturals(&mut kernel);
    let (add_block, add) = addition(&mut kernel, &naturals);

    let mut builder = TermBuilder::new();
    let (unknown, unknown_term) = builder.unknown();
    let zero = naturals.number(&mut builder, 0);
    let one = naturals.number(&mut builder, 1);
    let natural = naturals.type_(&mut builder);
    let add = builder.import(&add_block, add);
    let add = builder.mention(add, None);
    let sum = builder.application(add, &[unknown_term, zero]);

    let mut check = Check::new(
        Trial {
            terms: Map::default(),
        },
        Writer::over(builder),
        Region::new(),
        Limits::default(),
    );
    let natural = value_of(&mut check, natural);
    check.declare_entry(unknown, natural).unwrap();
    let mut value = |term| {
        let value = check.evaluate(term, Environment::EMPTY).unwrap();
        check.run_mut().terms.insert(value, term);
        value
    };
    let (unknown_value, zero, one, sum) =
        (value(unknown_term), value(zero), value(one), value(sum));

    // `add(?, 0)` against `0` waits on the unknown the `match` looks at.
    let Ok(Conversion::Blocked(blocked)) = converted(&mut check, sum, zero) else {
        panic!("the sum does not wait");
    };
    assert_eq!(check.first_waits_on(blocked), Some(unknown));

    // Conversion alone solves nothing: the unknown against `0` is a pair
    // it gives back.
    let Ok(Conversion::Blocked(blocked)) = check.conversion(unknown_value, zero) else {
        panic!("the unknown against a number does not wait");
    };
    let pairs = check.blocked_pairs(blocked);
    assert_eq!(pairs.len(), 1);
    assert_eq!(pairs[0].sides(), (unknown_value, zero));
    assert!(check.writer().solution(unknown).is_none());

    // With the unknown given `0`, the sum is `0`.
    let checkpoint = check.checkpoint();
    assert_eq!(
        converted(&mut check, unknown_value, zero),
        Ok(Conversion::Equal)
    );
    assert_eq!(converted(&mut check, sum, zero), Ok(Conversion::Equal));

    // Given up, which takes the value back, and given `1` instead: the
    // sum is `1`, and nothing the first attempt computed or found equal
    // is left.
    check.rollback(checkpoint);
    assert!(check.writer().solution(unknown).is_none());
    assert_eq!(
        converted(&mut check, unknown_value, one),
        Ok(Conversion::Equal)
    );
    assert!(matches!(
        converted(&mut check, sum, zero),
        Ok(Conversion::Apart(_))
    ));
    assert_eq!(converted(&mut check, sum, one), Ok(Conversion::Equal));
}

/// What a definition of the block opened to where it unfolds is not read
/// where the rules stand at a position it does not unfold at: the cell of
/// its mention, which a definition mentioned again shares, read the
/// position (`Check::stand_at`).
#[test]
fn a_definition_opened_where_it_unfolds_is_shut_where_it_does_not() {
    let mut kernel = Kernel::default();
    let naturals = naturals(&mut kernel);
    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let natural = naturals.type_(&mut builder);
    let zero = naturals.number(&mut builder, 0);
    builder.define(member, natural, zero);
    builder.close_cycle(&[(member, &[], Box::default())]);
    let closed = builder.clock();
    let mention = builder.mention(Target::Own(member), None);
    let mut check = Check::new(
        Trial {
            terms: Map::default(),
        },
        Writer::over(builder),
        Region::new(),
        Limits::default(),
    );
    let zero = check.evaluate(zero, Environment::EMPTY).unwrap();
    let opened = check.evaluate(mention, Environment::EMPTY).unwrap();
    let weak = check.weak_head(opened).unwrap();
    assert_eq!(check.conversion(weak, zero), Ok(Conversion::Equal));
    check.stand_at(closed, u32::MAX);
    let shut = check.evaluate(mention, Environment::EMPTY).unwrap();
    assert!(matches!(check.weak_head(shut), Ok(Value::Neutral(_))));
}

/// The value of a closed term.
fn value_of<'s>(check: &mut Check<'s, Trial>, term: Term) -> Value<Unknown> {
    check.evaluate(term, Environment::EMPTY).unwrap()
}

/// The check of a block with a member `T`, a `type` with no
/// constructor, and an unknown, by the test's run.
fn with_a_type(builder: TermBuilder<'_>) -> Check<'_, Trial> {
    Check::new(
        Trial {
            terms: Map::default(),
        },
        Writer::over(builder),
        Region::new(),
        Limits::default(),
    )
}

/// That a value waits is told again only while the unknowns it read
/// have no solution (`Answers::get`): `match same(?) { .Zero { 1 }
/// .Successor(p) { 0 } }`, where `same` unfolds only on a closed
/// argument, waits on the unknown; once it is solved to `0` its weak
/// head is `1`, which a rule that branches on the head reads.
#[test]
fn a_value_found_to_wait_opens_once_what_it_read_is_solved() {
    let mut kernel = Kernel::default();
    let naturals = naturals(&mut kernel);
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
    let same_block = admitted(&mut kernel, builder);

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
    let mut check = Check::new(
        Trial {
            terms: Map::default(),
        },
        Writer::over(builder),
        Region::new(),
        Limits::default(),
    );
    let natural = value_of(&mut check, natural);
    check.declare_entry(unknown, natural).unwrap();
    let one = value_of(&mut check, one);
    let chosen = value_of(&mut check, chosen);
    assert!(matches!(check.weak_head(chosen), Ok(Value::Neutral(_))));
    check.give_entry(unknown, zero, Showing::nothing()).unwrap();
    let opened = check.weak_head(chosen).unwrap();
    assert!(!matches!(opened, Value::Neutral(_)));
    assert_eq!(check.conversion(opened, one), Ok(Conversion::Equal));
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
    assert_eq!(check.conversion(written, again), Ok(Conversion::Equal));
}

/// What an attempt given up forced is not read after it, whether the
/// term was first asked inside it (the memo of `Region::suspended` is
/// cut back) or before it (the trail empties the cell): an unknown
/// solved one way inside the attempt and another way after it gives the
/// second.
#[test]
fn a_value_forced_in_an_attempt_given_up_is_forced_again() {
    let mut kernel = Kernel::default();
    let naturals = naturals(&mut kernel);
    let (add_block, add) = addition(&mut kernel, &naturals);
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
    let mut check = Check::new(
        Trial {
            terms: Map::default(),
        },
        Writer::over(builder),
        Region::new(),
        Limits::default(),
    );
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
    assert_eq!(check.conversion(inside, one_value), Ok(Conversion::Equal));
    assert_eq!(check.conversion(held, held_one), Ok(Conversion::Equal));
    check.rollback(checkpoint);

    check.give_entry(unknown, zero, Showing::nothing()).unwrap();
    let after = value_of(&mut check, unknown_term);
    assert_eq!(check.conversion(after, zero_value), Ok(Conversion::Equal));
    assert_eq!(check.conversion(held, held_zero), Ok(Conversion::Equal));
}

/// An open entry is given its value once, by the kernel, which reads the
/// value in the entry's scope: it refuses an unknown that is no open
/// entry, a second value, a value of another type and one that reads a
/// binder opened after the entry was made, gives nothing where the check
/// of the value waits on another entry, takes back what a checkpoint
/// given up gave or made, and gives up an entry no term holds.
#[test]
fn an_open_entry_is_given_one_value_of_its_type_in_its_scope() {
    let mut kernel = Kernel::default();
    let naturals = naturals(&mut kernel);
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
/// open does not freeze: one that failed gives up what it left open
/// first, and then freezes.
#[test]
fn a_block_with_an_entry_open_does_not_freeze() {
    let mut kernel = Kernel::default();
    let naturals = naturals(&mut kernel);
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
    let freezes = |check: Check<'_, Trial>| {
        let (frozen, _, _) = check.freeze(&[], |_, _, _| unreachable!("no group is set apart"));
        frozen.map(|_| ())
    };
    assert_eq!(freezes(with_an_entry()), Err(NotFrozen::Open));
    let mut failed = with_an_entry();
    failed.give_up_open();
    assert_eq!(failed.entries_open(), 0);
    assert_eq!(freezes(failed), Ok(()));
}

#[test]
fn a_part_stands_twice_only_where_nothing_is_counted() {
    let mut check = Check::new(
        Trial {
            terms: Map::default(),
        },
        Writer::default(),
        Region::new(),
        Limits::default(),
    );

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
    let mut check = Check::new(
        Trial {
            terms: Map::default(),
        },
        Writer::default(),
        Region::new(),
        Limits::default(),
    );
    let part = check.part_begins();
    // An event logged: a subject no rule takes stands as nothing.
    let _subject = check.subject();
    let walked = check.sort(Fresh::NEW, None, false);
    let dropped = check.part_ends(part, walked).unwrap();
    drop(dropped);
    assert!(matches!(check.settle(), Err(Wrong::PartDropped)));
}

#[test]
fn a_part_walked_is_taken_or_given_up() {
    let mut check = Check::new(
        Trial {
            terms: Map::default(),
        },
        Writer::default(),
        Region::new(),
        Limits::default(),
    );
    // Given up, they stand nowhere, said so.
    let part = check.part_begins();
    // An event logged: a subject no rule takes stands as nothing.
    let _subject = check.subject();
    let walked = check.sort(Fresh::NEW, None, false);
    let given_up = check.part_ends(part, walked).unwrap();
    check.given_up(given_up);
    assert!(check.settle().is_ok());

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
    assert!(check.settle().is_ok());
}

/// The kernel runs no code of its driver: a driver opens a bracket around
/// its own code and closes it with what the code answered. One it leaves
/// open, as a `?` between the two ends would, or closes out of turn, is a
/// fault of the driver, which the replay refuses in every build.
#[test]
fn a_bracket_left_open_is_a_fault_of_the_driver() {
    let new = || {
        Check::new(
            Trial {
                terms: Map::default(),
            },
            Writer::default(),
            Region::new(),
            Limits::default(),
        )
    };
    // Left open: the walk failed, and the driver went on.
    let mut check = new();
    let _part = check.part_begins();
    assert!(matches!(check.settle(), Err(Wrong::LeftOpen)));

    // Closed out of turn: the outer closes nothing, so the inner stays
    // open once it is closed in turn.
    let mut check = new();
    let outer = check.aside_begins();
    let inner = check.definition_walk_begins();
    check.aside_ends(outer, ());
    check.definition_walk_ends(inner, ());
    assert!(matches!(check.settle(), Err(Wrong::LeftOpen)));

    // Closed in turn, whatever the code between answered.
    let mut check = new();
    let outer = check.aside_begins();
    let inner = check.at_last_begins();
    let failed: Result<(), Wrong> = Err(Wrong::Malformed);
    let failed = check.at_last_ends(inner, failed);
    let _ = check.aside_ends(outer, failed);
    assert!(check.settle().is_ok());
}

#[test]
fn a_frozen_block_reads_as_it_was_written() {
    let mut kernel = Kernel::default();
    let naturals = naturals(&mut kernel);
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

/// `{ x0: Natural = 0; x1: Natural = .Successor(x0); ...; x_count }`.
fn counting<'s>(naturals: &'s Naturals, builder: &mut TermBuilder<'s>, count: u32) -> Term {
    let natural = naturals.type_(builder);
    let successor = builder.import(&naturals.block, naturals.successor);
    let successor = builder.mention(successor, None);
    let (mut statements, mut names) = (Vec::new(), Vec::new());
    let mut value = naturals.number(builder, 0);
    for _ in 0..=count {
        statements.push(Bound::Bind {
            type_: natural,
            mark: None,
            constant: false,
            value,
        });
        let name = builder.bind();
        names.push((name, None));
        let before = builder.variable(name);
        value = builder.application(successor, &[before]);
    }
    let last = builder.variable(names[count as usize].0);
    builder.sequence(&statements, &names, last)
}

/// A sequence is typed, evaluated and compared in loops: thousands of
/// statements stand on a stack that may not grow, and the kernel
/// computes the number they come to.
#[test]
fn a_long_sequence_is_admitted_and_computes() {
    let mut kernel = Kernel::new(Limits {
        stack: 0,
        ..Limits::default()
    });
    let naturals = naturals(&mut kernel);
    let sized = sized(&mut kernel, &naturals);
    let count = 3000;

    let mut builder = TermBuilder::new();
    let expected = counting(&naturals, &mut builder, count);
    let given = counting(&naturals, &mut builder, count);
    sized.definition(&mut builder, expected, given);
    assert_eq!(admit(&mut kernel, builder), Ok(()));

    let mut builder = TermBuilder::new();
    let expected = counting(&naturals, &mut builder, count - 1);
    let given = counting(&naturals, &mut builder, count);
    let member = sized.definition(&mut builder, expected, given);
    assert_eq!(
        admit(&mut kernel, builder),
        refused(member, Wrong::Mismatch)
    );
}

#[test]
fn a_record_is_taken_apart_by_its_fields_alone() {
    let mut kernel = Kernel::default();
    let naturals = naturals(&mut kernel);
    let sized = sized(&mut kernel, &naturals);

    // `Box = type { (value: Natural) }`.
    let mut builder = TermBuilder::new();
    let (boxed, make) = (builder.reserve(), builder.reserve());
    let type_ = plain_type(&mut builder);
    builder.former(boxed, type_, 0, None);
    let natural = naturals.type_(&mut builder);
    let itself = builder.mention(Target::Own(boxed), None);
    let make_type = arrow(&mut builder, &[natural], itself);
    builder.constructor(make, boxed, make_type);
    let boxes = admitted(&mut kernel, builder);
    let box_type = writing(|builder| {
        let former = builder.import(&boxes, boxed);
        builder.mention(former, None)
    });

    // `function (made: Box) -> Natural { made.value }`, and the field of
    // a constructor written out is that field: `Sized(Box.(2).value)`.
    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let natural = naturals.type_(&mut builder);
    let two = naturals.number(&mut builder, 2);
    let record = box_type(&mut builder);
    let type_ = arrow(&mut builder, &[record], natural);
    let made = builder.bind();
    let made_term = builder.variable(made);
    let field = builder.projection(made_term, 0);
    let body = builder.function(Kind::Erased, &[(made, binder(record))], field);
    builder.define(member, type_, body);
    let make = builder.import(&boxes, make);
    let make = builder.mention(make, None);
    let written = builder.application(make, &[two]);
    let read = builder.projection(written, 0);
    sized.definition(&mut builder, read, two);
    assert_eq!(admit(&mut kernel, builder), Ok(()));

    // A `match` on it is refused: a record has eta.
    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let natural = naturals.type_(&mut builder);
    let record = box_type(&mut builder);
    let type_ = arrow(&mut builder, &[record], natural);
    let made = builder.bind();
    let scrutinee = builder.variable(made);
    let motive_variable = builder.bind();
    let motive = builder.branch(&[(motive_variable, None)], natural);
    let size = builder.bind();
    let size_term = builder.variable(size);
    let branch = builder.branch(&[(size, None)], size_term);
    let matched = builder.match_(scrutinee, motive, &[(0, branch)], None);
    let body = builder.function(Kind::Erased, &[(made, binder(record))], matched);
    builder.define(member, type_, body);
    assert_eq!(
        admit(&mut kernel, builder),
        refused(member, Wrong::RecordMatched)
    );

    // A field of a value whose constructor nothing tells: a variable of a
    // type of several, which no branch refined; and a tuple where no
    // tuple type is expected.
    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let natural = naturals.type_(&mut builder);
    let type_ = arrow(&mut builder, &[natural], natural);
    let made = builder.bind();
    let variable = builder.variable(made);
    let field = builder.projection(variable, 0);
    let body = builder.function(Kind::Erased, &[(made, binder(natural))], field);
    builder.define(member, type_, body);
    assert_eq!(
        admit(&mut kernel, builder),
        refused(member, Wrong::NotARecord)
    );

    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let natural = naturals.type_(&mut builder);
    let two = naturals.number(&mut builder, 2);
    let tuple = builder.tuple(&[two]);
    builder.define(member, natural, tuple);
    assert_eq!(
        admit(&mut kernel, builder),
        refused(member, Wrong::TupleUnexpected)
    );
}

/// The kernel counts the uses of a finished definition itself: a token
/// used once is admitted, and one used twice or never is refused, with no
/// count handed to it.
#[test]
fn the_count_of_uses_is_the_kernels_own() {
    use luminus_kernel::FaultKind;
    use luminus_terms::Class;

    // `external Token: tracked Type;` and a function of two tokens to one
    // that runs, whose body is given.
    let over_two = |body: fn(&mut TermBuilder, Variable, Variable) -> Term| {
        let mut builder = TermBuilder::new();
        let (token, function) = (builder.reserve(), builder.reserve());
        let site = builder.site();
        let tracked = builder.sort(Some(Class::Tracked), Some(site));
        builder.external(token, tracked);
        let token = builder.mention(Target::Own(token), None);
        let type_ = {
            let binders = [
                (builder.bind(), binder(token)),
                (builder.bind(), binder(token)),
            ];
            builder.function_type(Kind::Runs, &binders, token)
        };
        let (first, second) = (builder.bind(), builder.bind());
        let value = body(&mut builder, first, second);
        let binders = [(first, binder(token)), (second, binder(token))];
        let written = builder.function(Kind::Runs, &binders, value);
        builder.define(function, type_, written);
        (builder, function)
    };

    let mut kernel = Kernel::default();
    // function (first, second) { second }: `first` is never used.
    let (builder, function) = over_two(|builder, _, second| builder.variable(second));
    assert_eq!(
        admit(&mut kernel, builder),
        refused(function, Wrong::Fault(FaultKind::NeverUsed))
    );
    // function (first, second) { first }: `second` is never used.
    let (builder, function) = over_two(|builder, first, _| builder.variable(first));
    assert_eq!(
        admit(&mut kernel, builder),
        refused(function, Wrong::Fault(FaultKind::NeverUsed))
    );
    // function (first) -> (Token, Token) { (first, first) }: `first` is
    // used twice, as by a search whose index answered that a token spent
    // was still there (`luminus_elaborator`, `tokens/index.rs`).
    let mut builder = TermBuilder::new();
    let (token, function) = (builder.reserve(), builder.reserve());
    let site = builder.site();
    let tracked = builder.sort(Some(Class::Tracked), Some(site));
    builder.external(token, tracked);
    let token = builder.mention(Target::Own(token), None);
    let pair = {
        let fields = [
            (builder.bind(), binder(token)),
            (builder.bind(), binder(token)),
        ];
        builder.tuple_type(&fields)
    };
    let type_ = {
        let binders = [(builder.bind(), binder(token))];
        builder.function_type(Kind::Runs, &binders, pair)
    };
    let first = builder.bind();
    let (used, again) = (builder.variable(first), builder.variable(first));
    let value = builder.tuple(&[used, again]);
    let written = builder.function(Kind::Runs, &[(first, binder(token))], value);
    builder.define(function, type_, written);
    assert_eq!(
        admit(&mut kernel, builder),
        refused(function, Wrong::Fault(FaultKind::UsedTwice))
    );
}

/// The kind a function type holds is stated. A type that says it runs,
/// where the rule would find it erased, stands: the type of a field keeps
/// its kind when the parameters of its `type` are given, so such a type is
/// a value whatever the kernel says of the term. A function of another
/// kind than its type is refused.
#[test]
fn a_kind_is_taken_as_stated() {
    let mut kernel = Kernel::default();
    let naturals = naturals(&mut kernel);
    let mut builder = TermBuilder::new();
    let same = builder.reserve();
    let natural = naturals.type_(&mut builder);
    let type_ = {
        let binders = [(builder.bind(), binder(natural))];
        builder.function_type(Kind::Runs, &binders, natural)
    };
    let n = builder.bind();
    let value = builder.variable(n);
    let body = builder.function(Kind::Runs, &[(n, binder(natural))], value);
    builder.define(same, type_, body);
    let erased = builder.reserve();
    let n = builder.bind();
    let value = builder.variable(n);
    let body = builder.function(Kind::Erased, &[(n, binder(natural))], value);
    builder.define(erased, type_, body);
    assert_eq!(admit(&mut kernel, builder), refused(erased, Wrong::Kind));
}

/// What a block states of its actions is checked against what its bodies
/// mention where they run: an action stated none is refused, one stated
/// with nothing that shows it is refused, a cycle does not show itself,
/// and what a call that is no term gives has a name.
#[test]
fn what_a_block_states_of_its_actions_is_checked() {
    use luminus_terms::{Acts, Class};
    use std::num::NonZeroU32;

    let rank = |rank: u32| Acts::Yes {
        rank: NonZeroU32::new(rank).unwrap(),
    };
    // `external Word: free Type; external Resource: linear Type;
    // external make: function (word: Word) -> Resource;
    // external eat: function (resource: Resource) -> Word;
    // Fuel = free type { More(below: Self) };`
    struct Library {
        block: Arc<Block>,
        word: Member,
        resource: Member,
        make: Member,
        eat: Member,
        fuel: Member,
    }
    let mut kernel = Kernel::default();
    let library = {
        let mut builder = TermBuilder::new();
        let (word, resource, make, eat, fuel, more) = (
            builder.reserve(),
            builder.reserve(),
            builder.reserve(),
            builder.reserve(),
            builder.reserve(),
            builder.reserve(),
        );
        let site = builder.site();
        let free = builder.sort(Some(Class::Free), Some(site));
        builder.external(word, free);
        let site = builder.site();
        let linear = builder.sort(Some(Class::Linear), Some(site));
        builder.external(resource, linear);
        let word_type = builder.mention(Target::Own(word), None);
        let resource_type = builder.mention(Target::Own(resource), None);
        let binders = [(builder.bind(), binder(word_type))];
        let make_type = builder.function_type(Kind::Runs, &binders, resource_type);
        builder.external(make, make_type);
        let binders = [(builder.bind(), binder(resource_type))];
        let eat_type = builder.function_type(Kind::Runs, &binders, word_type);
        builder.external(eat, eat_type);
        let site = builder.site();
        let free = builder.sort(Some(Class::Free), Some(site));
        builder.former(fuel, free, 0, None);
        let fuel_type = builder.mention(Target::Own(fuel), None);
        let binders = [(builder.bind(), binder(fuel_type))];
        let more_type = builder.function_type(Kind::Erased, &binders, fuel_type);
        builder.constructor(more, fuel, more_type);
        let block = admitted(&mut kernel, builder);
        Library {
            block,
            word,
            resource,
            make,
            eat,
            fuel,
        }
    };
    let mention = writing_with(|builder, member: Member| {
        let target = builder.import(&library.block, member);
        let site = builder.site();
        builder.mention(target, Some(site))
    });
    // `function (word: Word) -> Word`.
    let word_to_word = writing(|builder| {
        let word = mention(builder, library.word);
        let binders = [(builder.bind(), binder(word))];
        let result = mention(builder, library.word);
        builder.function_type(Kind::Runs, &binders, result)
    });
    // `fresh = function (word) { made = make(word); eat(made) }`, or with
    // the call of `make` left inside the call of `eat`.
    let fresh = |named: bool, stated: Acts| {
        let mut builder = TermBuilder::new();
        let fresh = builder.reserve();
        let type_ = word_to_word(&mut builder);
        let word_type = mention(&mut builder, library.word);
        let word = builder.bind();
        let (make, eat) = (
            mention(&mut builder, library.make),
            mention(&mut builder, library.eat),
        );
        let given = builder.variable(word);
        let made = builder.application(make, &[given]);
        let value = if named {
            let resource = mention(&mut builder, library.resource);
            let name = builder.bind();
            let bound = builder.variable(name);
            let eaten = builder.application(eat, &[bound]);
            let statement = Bound::Bind {
                type_: resource,
                mark: None,
                constant: false,
                value: made,
            };
            builder.sequence(&[statement], &[(name, None)], eaten)
        } else {
            builder.application(eat, &[made])
        };
        let body = builder.function(Kind::Runs, &[(word, binder(word_type))], value);
        builder.define(fresh, type_, body);
        builder.set_acts(fresh, stated);
        (builder, fresh)
    };
    let (builder, member) = fresh(true, Acts::No);
    assert_eq!(
        admit(&mut kernel, builder),
        refused(member, Wrong::ActionNotStated)
    );
    let (builder, member) = fresh(false, rank(1));
    assert_eq!(
        admit(&mut kernel, builder),
        refused(member, Wrong::NewValueInsideExpression)
    );
    let (builder, _) = fresh(true, rank(1));
    assert_eq!(admit(&mut kernel, builder), Ok(()));

    // `same = function (word) { word }` runs no action.
    let mut builder = TermBuilder::new();
    let same = builder.reserve();
    let type_ = word_to_word(&mut builder);
    let word_type = mention(&mut builder, library.word);
    let word = builder.bind();
    let value = builder.variable(word);
    let body = builder.function(Kind::Runs, &[(word, binder(word_type))], value);
    builder.define(same, type_, body);
    builder.set_acts(same, rank(1));
    assert_eq!(
        admit(&mut kernel, builder),
        refused(same, Wrong::ActionNotWitnessed)
    );

    // `ping = function (word) { pong(word) }; pong = function (word) {
    // ping(word) }` mention each other and nothing else: each shows the
    // other only at a lower rank, so the two are no actions.
    let cycle = |ping_stated: Acts, pong_stated: Acts| {
        let mut builder = TermBuilder::new();
        let (ping, pong) = (builder.reserve(), builder.reserve());
        // Each takes a fuel, a record that holds the next one, and calls
        // the other with that field: the cycle ends.
        let signature = writing(|builder| {
            let (word_type, fuel_type) = (
                mention(builder, library.word),
                mention(builder, library.fuel),
            );
            [
                (builder.bind(), binder(word_type)),
                (builder.bind(), binder(fuel_type)),
            ]
        });
        let mut types = Vec::new();
        for member in [ping, pong] {
            let binders = signature(&mut builder);
            let result = mention(&mut builder, library.word);
            let type_ = builder.function_type(Kind::Runs, &binders, result);
            builder.declare_ahead(member, type_);
            types.push(type_);
        }
        for ((member, other), type_) in [(ping, pong), (pong, ping)].into_iter().zip(types) {
            let binders = signature(&mut builder);
            let callee = builder.mention(Target::Own(other), None);
            let given = builder.variable(binders[0].0);
            let fuel = builder.variable(binders[1].0);
            let below = builder.projection(fuel, 0);
            let value = builder.application(callee, &[given, below]);
            let body = builder.function(Kind::Runs, &binders, value);
            builder.define(member, type_, body);
        }
        let by_fuel = [Measure::Parameter(1)];
        builder.close_cycle(&[
            (ping, &by_fuel, Box::default()),
            (pong, &by_fuel, Box::default()),
        ]);
        builder.set_acts(ping, ping_stated);
        builder.set_acts(pong, pong_stated);
        (builder, pong)
    };
    let (builder, pong) = cycle(rank(2), rank(1));
    assert_eq!(
        admit(&mut kernel, builder),
        refused(pong, Wrong::ActionNotWitnessed)
    );
    let (builder, _) = cycle(Acts::No, Acts::No);
    assert_eq!(admit(&mut kernel, builder), Ok(()));
}

/// Ranks that answer what a test tells them: whether every fact can
/// stand, and no rank at all or the ranks a proposer finds.
struct Told {
    least: LeastRanks,
    answer: Option<bool>,
    gives_ranks: bool,
}

impl Ranks for Told {
    fn holds(
        &mut self,
        facts: &Facts<'_>,
        lower: Option<&[Site]>,
        steps: u32,
        upper: Option<&[Site]>,
    ) -> Result<bool, Wrong> {
        let found = self.least.holds(facts, lower, steps, upper)?;
        Ok(self.answer.unwrap_or(found))
    }

    fn linked(&mut self, facts: &Facts<'_>, left: &[Site], right: &[Site]) -> Result<bool, Wrong> {
        let found = self.least.linked(facts, left, right)?;
        Ok(self.answer.unwrap_or(found))
    }

    fn mark(&self) -> usize {
        self.least.mark()
    }

    fn undo(&mut self, mark: usize) {
        self.least.undo(mark);
    }

    fn ranks(&self) -> Vec<(Vec<Site>, u32)> {
        if self.gives_ranks {
            self.least.ranks()
        } else {
            Vec::new()
        }
    }
}

#[test]
fn the_ranks_a_block_is_shown_with_are_checked() {
    let mut kernel = Kernel::default();
    let told = |answer, gives_ranks| Told {
        least: LeastRanks::new(Limits::default()),
        answer,
        gives_ranks,
    };
    // `kind: Type = Type`: the sort that is the value is one level under
    // the sort that is its type.
    let kind_block = || {
        let mut builder = TermBuilder::new();
        let kind = builder.reserve();
        let (type_, body) = (plain_type(&mut builder), plain_type(&mut builder));
        builder.define(kind, type_, body);
        (frozen(builder), kind)
    };
    // The kernel's walk keeps the fact, and the block states it with the
    // rank found.
    let (block, kind) = kind_block();
    let shown_kind = shown(&mut kernel, block);
    shown_kind.admitted.unwrap();
    let kind_of = shown_kind.block;
    assert_eq!(kind_of.levels().edges().len(), 1);
    assert_eq!(kind_of.levels().edges()[0].steps, 1);
    assert_eq!(kind_of.levels().ranks().len(), 1);

    // No rank given: the fact the walk kept does not hold under the
    // ranks, and the kernel refuses for all the yes it was answered.
    let (block, _) = kind_block();
    let refusal = kernel
        .admit(
            block,
            luminus_kernel::RowsInForce::default(),
            told(Some(true), false),
        )
        .admitted;
    let refusal = refusal.map(|_| ()).unwrap_err();
    assert_eq!((refusal.member, refusal.reason), (None, Wrong::Level));
    // Every fact answered no: the rule that asked is refused where it
    // stands, and nothing is admitted.
    let (block, member) = kind_block();
    assert_eq!(
        kernel
            .admit(
                block,
                luminus_kernel::RowsInForce::default(),
                told(Some(false), true)
            )
            .admitted
            .map(|_| ()),
        refused(member, Wrong::Level)
    );

    // `inside: kind = Type`: the sort that is the value of `kind`, read
    // under the mention, is raised by one, and so is what `kind` puts
    // above it: the sort that is its type.
    let inside_block = || {
        let mut builder = TermBuilder::new();
        let inside = builder.reserve();
        let target = builder.import(&kind_of, kind);
        let site = builder.site();
        let type_ = builder.mention(target, Some(site));
        let body = plain_type(&mut builder);
        builder.define(inside, type_, body);
        frozen(builder)
    };
    let shown_inside = shown(&mut kernel, inside_block());
    shown_inside.admitted.unwrap();
    let levels = shown_inside.block.levels();
    let mut ranks: Vec<u32> = levels.ranks().iter().map(|rank| rank.1).collect();
    ranks.sort_unstable();
    assert_eq!(ranks, [1, 2]);
    // No rank given for the path raised: the kernel reads what the block
    // of `kind` puts above it, and refuses.
    let refusal = kernel
        .admit(
            inside_block(),
            luminus_kernel::RowsInForce::default(),
            told(Some(true), false),
        )
        .admitted;
    let refusal = refusal.map(|_| ()).unwrap_err();
    assert_eq!((refusal.member, refusal.reason), (None, Wrong::Level));
}

#[test]
fn levels_that_go_up_around_a_cycle_are_refused() {
    // `inside: local = local` where `local = Type` is a binding of one
    // body: the sort is at least one above itself.
    let cycle = || {
        let mut builder = TermBuilder::new();
        let member = builder.reserve();
        let local = builder.bind();
        let sort = plain_type(&mut builder);
        let sort_type = plain_type(&mut builder);
        let first = Bound::Bind {
            type_: sort_type,
            mark: None,
            constant: false,
            value: sort,
        };
        let mention = builder.variable(local);
        let second = Bound::Bind {
            type_: mention,
            mark: None,
            constant: false,
            value: mention,
        };
        let inside = builder.bind();
        let result = builder.variable(local);
        let body = builder.sequence(&[first, second], &[(local, None), (inside, None)], result);
        let type_ = plain_type(&mut builder);
        builder.define(member, type_, body);
        (frozen(builder), member)
    };
    // The ranks a proposer finds answer no to the fact that closes the
    // cycle, and the kernel names the site.
    let mut kernel = Kernel::default();
    let (block, member) = cycle();
    let answer = shown(&mut kernel, block);
    assert_eq!(answer.admitted.map(|_| ()), refused(member, Wrong::Level));
    assert!(answer.blamed.is_some());
    // Answered yes all the same, the walk goes on to facts no rank
    // satisfies: the kernel alone refuses.
    let (block, _) = cycle();
    let lying = Told {
        least: LeastRanks::new(Limits::default()),
        answer: Some(true),
        gives_ranks: true,
    };
    let refusal = kernel
        .admit(block, luminus_kernel::RowsInForce::default(), lying)
        .admitted
        .map(|_| ())
        .unwrap_err();
    assert_eq!(refusal.reason, Wrong::Level);
}

#[test]
fn what_a_block_states_of_how_it_ends_is_checked() {
    let mut kernel = Kernel::default();
    let naturals = naturals(&mut kernel);
    let refused = |order: &[Measure]| {
        let (block, add) = addition_by(&naturals, order);
        let mut kernel = kernel.beside();
        assert_eq!(
            shown(&mut kernel, block).admitted.map(|_| ()),
            Err(Refused {
                member: Some(add),
                reason: Wrong::Recursion,
            })
        );
    };
    // `add` calls itself on a piece of its first parameter, with its
    // second as it is: no list, the second parameter, a rank and a
    // parameter it does not have are each refused.
    refused(&[]);
    refused(&[Measure::Parameter(1)]);
    refused(&[Measure::Rank(0)]);
    refused(&[Measure::Parameter(7)]);
    // The second parameter first, which stays, then the first.
    let (block, _) = addition_by(&naturals, &[Measure::Parameter(1), Measure::Parameter(0)]);
    shown(&mut kernel, block).admitted.unwrap();
}

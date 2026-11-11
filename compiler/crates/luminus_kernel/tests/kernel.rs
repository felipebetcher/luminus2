//! The kernel through its public interface: blocks it admits, blocks it
//! refuses, and the rules run by someone who has unknowns.

use std::collections::HashMap;
use std::sync::Arc;

use luminus_kernel::{
    Check, Conversion, Environment, Kernel, Limits, RecordError, Refused, Region, Run, Value,
    Wrong, record_levels,
};
use luminus_terms::{
    Binder, Block, Bound, Declaration, Default, Import, Kind, Levels, Measure, Member, Read,
    Target, Term, TermBuilder, Unknown, Variable,
};

/// The block of a builder, with its levels recorded as whoever proposes
/// a block records them. A block that does not stand states what was kept
/// until it was refused, and the kernel refuses it there.
fn frozen(builder: TermBuilder) -> Block {
    let mut block = builder.freeze().unwrap();
    let _ = record_levels(&mut block, &mut Region::new(), Limits::default());
    block
}

fn binder(type_: Term) -> Binder {
    Binder {
        type_,
        name: None,
        mark: None,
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
    builder.sort(None, site)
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
    builder.former(natural, type_, 0);
    let itself = builder.mention(Target::Own(natural), None);
    builder.constructor(zero, natural, itself);
    let successor_type = arrow(&mut builder, &[itself], itself);
    builder.constructor(successor, natural, successor_type);
    let block = Arc::new(frozen(builder));
    kernel.admit(Arc::clone(&block)).unwrap();
    Naturals {
        block,
        natural,
        zero,
        successor,
    }
}

impl Naturals {
    fn type_(&self, builder: &mut TermBuilder) -> Term {
        let target = builder.import(&self.block, self.natural);
        builder.mention(target, None)
    }

    fn number(&self, builder: &mut TermBuilder, number: u32) -> Term {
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
    kernel.admit(Arc::clone(&block)).unwrap();
    (block, add)
}

/// The same, stated to end by a list.
fn addition_by(naturals: &Naturals, order: &[Measure]) -> (Arc<Block>, Member) {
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
    builder.close_cycle(&[(add, order)]);
    let block = Arc::new(frozen(builder));
    (block, add)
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
    builder.former(sized, former_type, 1);
    let size = builder.bind();
    let itself = builder.mention(Target::Own(sized), None);
    let size_term = builder.variable(size);
    let result = builder.application(itself, &[size_term]);
    let make_type = builder.function_type(Kind::Erased, &[(size, binder(natural))], result);
    builder.constructor(make, sized, make_type);
    let block = Arc::new(frozen(builder));
    kernel.admit(Arc::clone(&block)).unwrap();
    Sized { block, sized, make }
}

impl Sized {
    /// A definition `Sized(expected) = .Make(given)`.
    fn definition(&self, builder: &mut TermBuilder, expected: Term, given: Term) -> Member {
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
    kernel.admit(Arc::new(frozen(builder))).map(|_| ())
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

    let sum = |builder: &mut TermBuilder| {
        let add = builder.import(&add_block, add);
        let add = builder.mention(add, None);
        let two = naturals.number(builder, 2);
        builder.application(add, &[two, two])
    };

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
    builder.former(option, former_type, 1);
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
    let options = Arc::new(frozen(builder));
    kernel.admit(Arc::clone(&options)).unwrap();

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
    builder.close_cycle(&[(or, &[])]);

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
    let one_branch = |builder: &mut TermBuilder, default: bool| {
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
    };
    let mut builder = TermBuilder::new();
    let member = one_branch(&mut builder, false);
    assert_eq!(
        admit(&mut kernel, builder),
        refused(member, Wrong::MissingBranch)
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
    builder.former(former, type_, 0);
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
    for (stack, answer) in [(2 << 30, None), (8 << 20, Some(Wrong::Bound))] {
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
struct Trial<'s> {
    builder: TermBuilder,
    blocks: &'s [Arc<Block>],
    /// The term of each value the test may solve an unknown to.
    terms: HashMap<Value<Unknown>, Term>,
}

impl<'s> Run<'s> for Trial<'s> {
    type Unknown = Unknown;
    type Place = ();
    type Root = TermBuilder;

    fn root(&self) -> &TermBuilder {
        &self.builder
    }

    fn imported(&self, import: Import) -> (&'s Arc<Block>, Member) {
        let (block, member) = self.builder.imported(import);
        let held = self.blocks.iter().find(|held| Arc::ptr_eq(held, block));
        (held.unwrap(), member)
    }

    fn solution(&self, unknown: Unknown) -> Option<Term> {
        self.builder.solution(unknown)
    }

    fn whole(&self, member: Member) -> bool {
        self.builder.termination(member).is_some()
    }

    fn flexible(
        check: &mut Check<'s, Self>,
        unknown: Unknown,
        flexible: Value<Unknown>,
        other: Value<Unknown>,
    ) -> Result<Conversion<Unknown>, Wrong> {
        let solution = check.run().terms.get(&other).copied();
        match (flexible, solution) {
            (Value::Unknown(_), Some(solution)) => {
                check.run_mut().builder.solve(unknown, solution);
                Ok(Conversion::Equal)
            }
            _ => Ok(Conversion::Stuck(unknown)),
        }
    }
}

#[test]
fn a_comparison_waits_on_an_unknown_and_one_given_up_leaves_nothing() {
    let mut kernel = Kernel::default();
    let naturals = naturals(&mut kernel);
    let (add_block, add) = addition(&mut kernel, &naturals);
    let blocks = [Arc::clone(&naturals.block), Arc::clone(&add_block)];

    let mut builder = TermBuilder::new();
    let (unknown, unknown_term) = builder.unknown();
    let zero = naturals.number(&mut builder, 0);
    let one = naturals.number(&mut builder, 1);
    let add = builder.import(&add_block, add);
    let add = builder.mention(add, None);
    let sum = builder.application(add, &[unknown_term, zero]);

    let trial = Trial {
        builder,
        blocks: &blocks,
        terms: HashMap::new(),
    };
    let mut check = Check::new(trial, Region::new(), Limits::default());
    let mut value = |term| {
        let value = check.evaluate(term, Environment::EMPTY).unwrap();
        check.run_mut().terms.insert(value, term);
        value
    };
    let (unknown_value, zero, one, sum) =
        (value(unknown_term), value(zero), value(one), value(sum));

    // `add(?, 0)` against `0` waits on the unknown the `match` looks at.
    assert_eq!(check.convert(sum, zero), Ok(Conversion::Stuck(unknown)));

    // With the unknown solved to `0`, the sum is `0`.
    let checkpoint = check.checkpoint();
    assert_eq!(check.convert(unknown_value, zero), Ok(Conversion::Equal));
    assert_eq!(check.convert(sum, zero), Ok(Conversion::Equal));

    // Given up, and solved to `1` instead: the sum is `1`, and nothing the
    // first attempt computed or found equal is left.
    check.rollback(checkpoint);
    check.run_mut().builder.unsolve(unknown);
    assert_eq!(check.convert(unknown_value, one), Ok(Conversion::Equal));
    assert_eq!(check.convert(sum, zero), Ok(Conversion::Different));
    assert_eq!(check.convert(sum, one), Ok(Conversion::Equal));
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
fn counting(naturals: &Naturals, builder: &mut TermBuilder, count: u32) -> Term {
    let natural = naturals.type_(builder);
    let successor = builder.import(&naturals.block, naturals.successor);
    let successor = builder.mention(successor, None);
    let (mut statements, mut names) = (Vec::new(), Vec::new());
    let mut value = naturals.number(builder, 0);
    for _ in 0..=count {
        statements.push(Bound::Bind {
            type_: natural,
            mark: None,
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
    builder.former(boxed, type_, 0);
    let natural = naturals.type_(&mut builder);
    let itself = builder.mention(Target::Own(boxed), None);
    let make_type = arrow(&mut builder, &[natural], itself);
    builder.constructor(make, boxed, make_type);
    let boxes = Arc::new(frozen(builder));
    kernel.admit(Arc::clone(&boxes)).unwrap();
    let box_type = |builder: &mut TermBuilder| {
        let former = builder.import(&boxes, boxed);
        builder.mention(former, None)
    };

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

    // A field of what is no record, and a tuple where no tuple type is
    // expected.
    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let natural = naturals.type_(&mut builder);
    let two = naturals.number(&mut builder, 2);
    let field = builder.projection(two, 0);
    builder.define(member, natural, field);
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
        let tracked = builder.sort(Some(Class::Tracked), site);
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
        let free = builder.sort(Some(Class::Free), site);
        builder.external(word, free);
        let site = builder.site();
        let linear = builder.sort(Some(Class::Linear), site);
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
        let free = builder.sort(Some(Class::Free), site);
        builder.former(fuel, free, 0);
        let fuel_type = builder.mention(Target::Own(fuel), None);
        let binders = [(builder.bind(), binder(fuel_type))];
        let more_type = builder.function_type(Kind::Erased, &binders, fuel_type);
        builder.constructor(more, fuel, more_type);
        let block = Arc::new(frozen(builder));
        kernel.admit(Arc::clone(&block)).unwrap();
        Library {
            block,
            word,
            resource,
            make,
            eat,
            fuel,
        }
    };
    let mention = |builder: &mut TermBuilder, member: Member| {
        let target = builder.import(&library.block, member);
        let site = builder.site();
        builder.mention(target, Some(site))
    };
    // `function (word: Word) -> Word`.
    let word_to_word = |builder: &mut TermBuilder| {
        let word = mention(builder, library.word);
        let binders = [(builder.bind(), binder(word))];
        let result = mention(builder, library.word);
        builder.function_type(Kind::Runs, &binders, result)
    };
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
        let signature = |builder: &mut TermBuilder| {
            let (word_type, fuel_type) = (
                mention(builder, library.word),
                mention(builder, library.fuel),
            );
            [
                (builder.bind(), binder(word_type)),
                (builder.bind(), binder(fuel_type)),
            ]
        };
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
        builder.close_cycle(&[(ping, &by_fuel), (pong, &by_fuel)]);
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

#[test]
fn what_a_block_states_of_its_levels_is_checked() {
    let mut kernel = Kernel::default();
    // `kind: Type = Type`: the sort that is the value is one level under
    // the sort that is its type.
    let kind_block = |tamper: fn(&Block) -> Levels| {
        let mut builder = TermBuilder::new();
        let kind = builder.reserve();
        let (type_, body) = (plain_type(&mut builder), plain_type(&mut builder));
        builder.define(kind, type_, body);
        let mut block = frozen(builder);
        let levels = tamper(&block);
        block.set_levels(levels);
        (Arc::new(block), kind)
    };
    let stated = |block: &Block| {
        let levels = block.levels();
        Levels::new(
            levels.edges().to_vec(),
            levels.ranks().to_vec(),
            &[],
            Vec::new(),
            levels.places().to_vec(),
        )
    };
    let (kind_of, kind) = kind_block(stated);
    assert_eq!(kind_of.levels().edges().len(), 1);
    assert_eq!(kind_of.levels().edges()[0].steps, 1);
    assert_eq!(kind_of.levels().ranks().len(), 1);
    kernel.admit(Arc::clone(&kind_of)).unwrap();

    // A fact the typing asks and the block does not state.
    let (block, member) = kind_block(|block| {
        let levels = block.levels();
        Levels::new(
            Vec::new(),
            levels.ranks().to_vec(),
            &[],
            Vec::new(),
            levels.places().to_vec(),
        )
    });
    assert_eq!(
        kernel.admit(block).map(|_| ()),
        refused(member, Wrong::Level)
    );
    // An edge the ranks do not satisfy: the edges would go up a level
    // around a cycle for all the block shows.
    let (block, _) = kind_block(|block| {
        let levels = block.levels();
        Levels::new(
            levels.edges().to_vec(),
            Vec::new(),
            &[],
            Vec::new(),
            levels.places().to_vec(),
        )
    });
    let refusal = kernel.admit(block).map(|_| ()).unwrap_err();
    assert_eq!((refusal.member, refusal.reason), (None, Wrong::Level));
    // A place the terms do not give.
    let (block, _) = kind_block(|block| {
        let levels = block.levels();
        Levels::new(
            levels.edges().to_vec(),
            levels.ranks().to_vec(),
            &[],
            Vec::new(),
            Vec::new(),
        )
    });
    let refusal = kernel.admit(block).map(|_| ()).unwrap_err();
    assert_eq!((refusal.member, refusal.reason), (None, Wrong::Level));

    // `inside: kind = Type`: the sort that is the value of `kind`, read
    // under the mention, is raised by one, and so is what `kind` puts
    // above it: the sort that is its type.
    let inside_block = |tamper: fn(&Block) -> Levels| {
        let mut builder = TermBuilder::new();
        let inside = builder.reserve();
        let target = builder.import(&kind_of, kind);
        let site = builder.site();
        let type_ = builder.mention(target, Some(site));
        let body = plain_type(&mut builder);
        builder.define(inside, type_, body);
        let mut block = frozen(builder);
        let levels = tamper(&block);
        block.set_levels(levels);
        Arc::new(block)
    };
    let block = inside_block(stated);
    let mut ranks: Vec<u32> = block.levels().ranks().iter().map(|rank| rank.1).collect();
    ranks.sort_unstable();
    assert_eq!(ranks, [1, 2]);
    kernel.admit(block).unwrap();
    // The path raised with what the block read puts above it left where
    // it was: the kernel reads the edge that leaves the path in the block
    // of `kind`.
    let block = inside_block(|block| {
        let levels = block.levels();
        let lowest = levels.ranks().iter().map(|rank| rank.1).min();
        let ranks = levels
            .ranks()
            .iter()
            .copied()
            .filter(|rank| Some(rank.1) == lowest)
            .collect();
        Levels::new(
            levels.edges().to_vec(),
            ranks,
            &[],
            Vec::new(),
            levels.places().to_vec(),
        )
    });
    let refusal = kernel.admit(block).map(|_| ()).unwrap_err();
    assert_eq!((refusal.member, refusal.reason), (None, Wrong::Level));
}

#[test]
fn levels_that_go_up_around_a_cycle_are_not_recorded() {
    // `inside: local = local` where `local = Type` is a binding of one
    // body: the sort is at least one above itself.
    let mut builder = TermBuilder::new();
    let member = builder.reserve();
    let local = builder.bind();
    let sort = plain_type(&mut builder);
    let sort_type = plain_type(&mut builder);
    let first = Bound::Bind {
        type_: sort_type,
        mark: None,
        value: sort,
    };
    let mention = builder.variable(local);
    let second = Bound::Bind {
        type_: mention,
        mark: None,
        value: mention,
    };
    let inside = builder.bind();
    let result = builder.variable(local);
    let body = builder.sequence(&[first, second], &[(local, None), (inside, None)], result);
    let type_ = plain_type(&mut builder);
    builder.define(member, type_, body);
    let mut block = builder.freeze().unwrap();
    let recorded = record_levels(&mut block, &mut Region::new(), Limits::default());
    assert!(matches!(
        recorded,
        Err(RecordError::Cycle {
            member: Some(found),
            site: Some(_),
        }) if found == member
    ));
    // The kernel is shown what was kept until the cycle, and refuses the
    // fact that closes it.
    let mut kernel = Kernel::default();
    assert_eq!(
        kernel.admit(Arc::new(block)).map(|_| ()),
        refused(member, Wrong::Level)
    );
}

#[test]
fn what_a_block_states_of_how_it_ends_is_checked() {
    let mut kernel = Kernel::default();
    let naturals = naturals(&mut kernel);
    let refused = |order: &[Measure]| {
        let (block, add) = addition_by(&naturals, order);
        let mut kernel = Kernel::default();
        kernel.admit(Arc::clone(&naturals.block)).unwrap();
        assert_eq!(
            kernel.admit(block).map(|_| ()),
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
    kernel.admit(block).unwrap();
}

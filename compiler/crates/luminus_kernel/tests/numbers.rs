//! What a block states of the functions the kernel computes in binary:
//! the kernel checks the equations that define each, with nothing
//! computed in binary while it does, so a function that is not the one
//! stated is refused whatever its name.

use std::sync::Arc;

use luminus_kernel::{Kernel, LeastRanks, Limits, Refused, Wrong};
use luminus_terms::{
    Binder, Block, Class, Default, Kind, Known, Measure, Member, Operation, Target, Term,
    TermBuilder, Variable,
};

fn admit(kernel: &mut Kernel, builder: TermBuilder) -> Result<Arc<Block>, Refused> {
    let shown = kernel.admit(
        builder.freeze().unwrap(),
        luminus_kernel::RowsInForce::default(),
        LeastRanks::new(Limits::default()),
    );
    shown.admitted.map(|_| shown.block)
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

/// A member of an admitted block.
#[derive(Clone)]
struct Named(Arc<Block>, Member);

impl Named {
    fn target<'s>(&'s self, builder: &mut TermBuilder<'s>) -> Target {
        builder.import(&self.0, self.1)
    }

    fn mention<'s>(&'s self, builder: &mut TermBuilder<'s>) -> Term {
        let target = self.target(builder);
        builder.mention(target, None)
    }
}

/// The types the functions are over, each stated as the name it is.
struct Library {
    natural: Named,
    zero: Named,
    successor: Named,
    unit: Named,
    empty: Named,
    integer: Named,
    non_negative: Named,
    negative: Named,
}

fn library(kernel: &mut Kernel) -> Library {
    // `Natural = type { Zero, Successor(predecessor: Self) }`.
    let mut builder = TermBuilder::new();
    let (natural, zero, successor) = (builder.reserve(), builder.reserve(), builder.reserve());
    let site = builder.site();
    let sort = builder.sort(None, Some(site));
    builder.former(natural, sort, 0, None);
    let itself = builder.mention(Target::Own(natural), None);
    builder.constructor(zero, natural, itself);
    let field = builder.bind();
    let successor_type = builder.function_type(Kind::Erased, &[(field, binder(itself))], itself);
    builder.constructor(successor, natural, successor_type);
    builder.state_known(natural, Some(Known::Natural));
    let naturals = admit(kernel, builder).unwrap();
    let natural = Named(Arc::clone(&naturals), natural);

    // `Unit = proposition type { () }` and `Empty = proposition type {}`.
    let proposition = |kernel: &mut Kernel, constructors: usize, known: Known| {
        let mut builder = TermBuilder::new();
        let former = builder.reserve();
        let site = builder.site();
        let sort = builder.sort(Some(Class::Proposition), Some(site));
        builder.former(former, sort, 0, None);
        for _ in 0..constructors {
            let constructor = builder.reserve();
            let itself = builder.mention(Target::Own(former), None);
            builder.constructor(constructor, former, itself);
        }
        builder.state_known(former, Some(known));
        Named(admit(kernel, builder).unwrap(), former)
    };
    let unit = proposition(kernel, 1, Known::Unit);
    let empty = proposition(kernel, 0, Known::Empty);

    // `Integer = type { NonNegative(value: Natural), Negative(predecessor:
    // Natural) }`.
    let mut builder = TermBuilder::new();
    let (integer, non_negative, negative) =
        (builder.reserve(), builder.reserve(), builder.reserve());
    let site = builder.site();
    let sort = builder.sort(None, Some(site));
    builder.former(integer, sort, 0, None);
    for constructor in [non_negative, negative] {
        let itself = builder.mention(Target::Own(integer), None);
        let of = natural.mention(&mut builder);
        let field = builder.bind();
        let type_ = builder.function_type(Kind::Erased, &[(field, binder(of))], itself);
        builder.constructor(constructor, integer, type_);
    }
    let of = natural.target(&mut builder);
    builder.state_known(integer, Some(Known::Integer { natural: of }));
    let integers = admit(kernel, builder).unwrap();

    Library {
        zero: Named(Arc::clone(&naturals), zero),
        successor: Named(naturals, successor),
        natural,
        unit,
        empty,
        integer: Named(Arc::clone(&integers), integer),
        non_negative: Named(Arc::clone(&integers), non_negative),
        negative: Named(integers, negative),
    }
}

/// The body of a function over numbers, as it is written.
enum Body<'a> {
    /// A parameter, or a name a branch bound.
    Name(&'static str),
    /// A member of another block, at its arguments.
    At(&'a Named, Vec<Body<'a>>),
    /// The function itself, at its arguments.
    Itself(Vec<Body<'a>>),
    /// `match name { .Zero { first } .Successor(bound) { second } }`.
    Match(&'static str, Box<Body<'a>>, &'static str, Box<Body<'a>>),
}

use Body::{At, Itself, Name};

fn matched<'a>(
    name: &'static str,
    zero: Body<'a>,
    bound: &'static str,
    successor: Body<'a>,
) -> Body<'a> {
    Body::Match(name, Box::new(zero), bound, Box::new(successor))
}

struct Writer<'a> {
    builder: TermBuilder<'a>,
    names: Vec<(&'static str, Variable)>,
    itself: Member,
    /// What the function gives: a value of this type, or a proposition.
    result: Option<&'a Named>,
}

impl<'a> Writer<'a> {
    fn name(&mut self, name: &str) -> Term {
        let (_, variable) = self
            .names
            .iter()
            .rev()
            .find(|(held, _)| *held == name)
            .unwrap();
        self.builder.variable(*variable)
    }

    fn write(&mut self, body: &Body<'a>) -> Term {
        match body {
            Name(name) => self.name(name),
            At(member, arguments) => {
                let function = member.mention(&mut self.builder);
                let arguments: Vec<Term> = arguments.iter().map(|part| self.write(part)).collect();
                match arguments.is_empty() {
                    true => function,
                    false => self.builder.application(function, &arguments),
                }
            }
            Itself(arguments) => {
                let function = self.builder.mention(Target::Own(self.itself), None);
                let arguments: Vec<Term> = arguments.iter().map(|part| self.write(part)).collect();
                self.builder.application(function, &arguments)
            }
            Body::Match(name, zero, bound, successor) => {
                let scrutinee = self.name(name);
                let scrutinized = self.builder.bind();
                let result = match self.result {
                    Some(result) => result.mention(&mut self.builder),
                    None => {
                        let site = self.builder.site();
                        self.builder.sort(Some(Class::Proposition), Some(site))
                    }
                };
                let motive = self.builder.branch(&[(scrutinized, None)], result);
                let zero = self.write(zero);
                let zero = self.builder.branch(&[], zero);
                let field = self.builder.bind();
                self.names.push((bound, field));
                let successor = self.write(successor);
                self.names.pop();
                let successor = self.builder.branch(&[(field, None)], successor);
                self.builder
                    .match_(scrutinee, motive, &[(0, zero), (1, successor)], None)
            }
        }
    }
}

/// A function of some numbers, which ends by its first parameter, stated
/// to be a function the kernel computes: what the kernel says of it, and
/// the function where it is admitted. It gives a value of `result`, or
/// a proposition where there is none.
fn stated<'a>(
    kernel: &mut Kernel,
    library: &'a Library,
    parameters: &[&'static str],
    result: Option<&'a Named>,
    body: &Body<'a>,
    known: &dyn Fn(&mut TermBuilder<'a>) -> Known,
) -> Result<Named, Refused> {
    let mut builder = TermBuilder::new();
    let itself = builder.reserve();
    let natural = library.natural.mention(&mut builder);
    let binders: Vec<(Variable, Binder)> = parameters
        .iter()
        .map(|_| (builder.bind(), binder(natural)))
        .collect();
    let returned = match result {
        Some(result) => result.mention(&mut builder),
        None => {
            let site = builder.site();
            builder.sort(Some(Class::Proposition), Some(site))
        }
    };
    let type_ = builder.function_type(Kind::Erased, &binders, returned);
    let binders: Vec<(Variable, Binder)> = parameters
        .iter()
        .map(|_| (builder.bind(), binder(natural)))
        .collect();
    let names = parameters
        .iter()
        .zip(&binders)
        .map(|(name, (variable, _))| (*name, *variable))
        .collect();
    let mut writer = Writer {
        builder,
        names,
        itself,
        result,
    };
    let written = writer.write(body);
    let mut builder = writer.builder;
    let function = builder.function(Kind::Erased, &binders, written);
    builder.define(itself, type_, function);
    builder.close_cycle(&[(itself, &[Measure::Parameter(0)], Box::default())]);
    let known = known(&mut builder);
    builder.state_known(itself, Some(known));
    admit(kernel, builder).map(|block| Named(block, itself))
}

/// What a function is stated to be, written into a builder whose blocks
/// are held for `'a`: the type a closure's own annotation would make
/// hold for every lifetime.
fn known_as<'a, F: Fn(&mut TermBuilder<'a>) -> Known>(known: F) -> F {
    known
}

fn is_refused(answer: Result<Named, Refused>) -> bool {
    matches!(
        answer,
        Err(Refused {
            reason: Wrong::KnownShape,
            ..
        })
    )
}

#[test]
fn a_function_stated_as_one_the_kernel_computes_is_checked_by_its_equations() {
    let mut kernel = Kernel::new(Limits::default());
    let library = library(&mut kernel);
    let lib = &library;
    let zero = || At(&lib.zero, vec![]);
    let next = |of| At(&lib.successor, vec![of]);
    let natural = Some(&lib.natural);

    // The sum, and three functions that are not it: one more, the
    // recursion on the other operand, and the first operand alone.
    let sum_body = |base| matched("a", base, "p", next(Itself(vec![Name("p"), Name("b")])));
    let as_sum = known_as(|builder| Known::Operation {
        operation: Operation::Sum,
        of: lib.natural.target(builder),
    });
    // A macro, not a closure: each statement holds its bodies for itself.
    macro_rules! state {
        ($($argument:expr),* $(,)?) => {
            stated(&mut kernel, lib, $($argument),*)
        };
    }
    let sum = state!(&["a", "b"], natural, &sum_body(Name("b")), &as_sum).unwrap();
    assert!(is_refused(state!(
        &["a", "b"],
        natural,
        &sum_body(next(Name("b"))),
        &as_sum
    )));
    let on_the_other = matched(
        "b",
        Name("a"),
        "q",
        next(Itself(vec![Name("a"), Name("q")])),
    );
    assert!(is_refused(state!(
        &["a", "b"],
        natural,
        &on_the_other,
        &as_sum
    )));
    let first_alone = matched("a", zero(), "p", next(Itself(vec![Name("p"), Name("b")])));
    assert!(is_refused(state!(
        &["a", "b"],
        natural,
        &first_alone,
        &as_sum
    )));

    // The product goes by the sum: the product is no sum, the sum no
    // product, and a product that adds its factor twice is none.
    let add = |left, right| At(&sum, vec![left, right]);
    let product_body = |step| matched("a", zero(), "p", step);
    let product = product_body(add(Name("b"), Itself(vec![Name("p"), Name("b")])));
    let as_product = known_as(|builder| Known::Operation {
        operation: Operation::Product {
            sum: sum.target(builder),
        },
        of: lib.natural.target(builder),
    });
    state!(&["a", "b"], natural, &product, &as_product).unwrap();
    assert!(is_refused(state!(&["a", "b"], natural, &product, &as_sum)));
    assert!(is_refused(state!(
        &["a", "b"],
        natural,
        &sum_body(Name("b")),
        &as_product
    )));
    let twice = product_body(add(
        Name("b"),
        add(Name("b"), Itself(vec![Name("p"), Name("b")])),
    ));
    assert!(is_refused(state!(
        &["a", "b"],
        natural,
        &twice,
        &as_product
    )));

    // The truncated difference, and one that is zero from the start.
    let difference_body = |base| {
        matched(
            "b",
            base,
            "q",
            matched("a", zero(), "p", Itself(vec![Name("p"), Name("q")])),
        )
    };
    let as_difference = known_as(|builder| Known::Operation {
        operation: Operation::Difference,
        of: lib.natural.target(builder),
    });
    // It goes down on both operands: the list names the first.
    state!(
        &["a", "b"],
        natural,
        &difference_body(Name("a")),
        &as_difference,
    )
    .unwrap();
    assert!(is_refused(state!(
        &["a", "b"],
        natural,
        &difference_body(zero()),
        &as_difference
    )));
    assert!(is_refused(state!(
        &["a", "b"],
        natural,
        &sum_body(Name("b")),
        &as_difference
    )));

    // Half, and half rounded up.
    let half_body = |of_one| {
        matched(
            "n",
            zero(),
            "m",
            matched("m", of_one, "k", next(Itself(vec![Name("k")]))),
        )
    };
    let as_half = known_as(|builder| Known::Operation {
        operation: Operation::Half,
        of: lib.natural.target(builder),
    });
    state!(&["n"], natural, &half_body(zero()), &as_half).unwrap();
    assert!(is_refused(state!(
        &["n"],
        natural,
        &half_body(next(zero())),
        &as_half
    )));

    // The power of two, and one that starts at two.
    let power_body = |base| {
        matched(
            "w",
            base,
            "v",
            add(Itself(vec![Name("v")]), Itself(vec![Name("v")])),
        )
    };
    let as_power = known_as(|builder| Known::Operation {
        operation: Operation::PowerOfTwo {
            sum: sum.target(builder),
        },
        of: lib.natural.target(builder),
    });
    state!(&["w"], natural, &power_body(next(zero())), &as_power).unwrap();
    assert!(is_refused(state!(
        &["w"],
        natural,
        &power_body(next(next(zero()))),
        &as_power
    )));

    // The count of quotients, and one that forgets to count.
    let quotient_body = |counted| {
        matched(
            "a",
            Name("q"),
            "p",
            matched(
                "u",
                Itself(vec![Name("p"), Name("d"), counted, Name("d")]),
                "t",
                Itself(vec![Name("p"), Name("d"), Name("q"), Name("t")]),
            ),
        )
    };
    let as_quotient = known_as(|builder| Known::Operation {
        operation: Operation::QuotientCount,
        of: lib.natural.target(builder),
    });
    let parameters = ["a", "d", "q", "u"];
    state!(
        &parameters,
        natural,
        &quotient_body(next(Name("q"))),
        &as_quotient,
    )
    .unwrap();
    assert!(is_refused(state!(
        &parameters,
        natural,
        &quotient_body(Name("q")),
        &as_quotient
    )));

    // The countdown of the remainder, and one that starts again a unit
    // short.
    let remainder_body = |again| {
        matched(
            "a",
            Name("u"),
            "p",
            matched(
                "u",
                Itself(vec![Name("p"), Name("d"), again]),
                "t",
                Itself(vec![Name("p"), Name("d"), Name("t")]),
            ),
        )
    };
    let as_remainder = known_as(|builder| Known::Operation {
        operation: Operation::RemainderCount,
        of: lib.natural.target(builder),
    });
    let parameters = ["a", "d", "u"];
    state!(
        &parameters,
        natural,
        &remainder_body(Name("d")),
        &as_remainder,
    )
    .unwrap();
    assert!(is_refused(state!(
        &parameters,
        natural,
        &remainder_body(zero()),
        &as_remainder
    )));
    assert!(is_refused(state!(
        &["a", "d", "q", "u"],
        natural,
        &quotient_body(next(Name("q"))),
        &as_remainder
    )));

    // The order, and the strict one stated as it.
    let order_body = |of_zero| {
        matched(
            "m",
            At(&lib.unit, vec![]),
            "p",
            matched("n", of_zero, "q", Itself(vec![Name("p"), Name("q")])),
        )
    };
    let as_order = known_as(|builder| Known::Operation {
        operation: Operation::LessOrEqual {
            unit: lib.unit.target(builder),
            empty: lib.empty.target(builder),
        },
        of: lib.natural.target(builder),
    });
    let empty = || At(&lib.empty, vec![]);
    state!(&["m", "n"], None, &order_body(empty()), &as_order).unwrap();
    assert!(is_refused(state!(
        &["m", "n"],
        None,
        &order_body(At(&lib.unit, vec![])),
        &as_order
    )));
    let strict = matched(
        "n",
        empty(),
        "q",
        matched(
            "m",
            At(&lib.unit, vec![]),
            "p",
            Itself(vec![Name("p"), Name("q")]),
        ),
    );
    assert!(is_refused(state!(&["m", "n"], None, &strict, &as_order)));

    // The signed difference, and one that is a unit off below zero.
    let signed_body = |below| {
        matched(
            "b",
            At(&lib.non_negative, vec![Name("a")]),
            "q",
            matched(
                "a",
                At(&lib.negative, vec![below]),
                "p",
                Itself(vec![Name("p"), Name("q")]),
            ),
        )
    };
    let as_signed = known_as(|builder| Known::Operation {
        operation: Operation::SignedDifference {
            integer: lib.integer.target(builder),
        },
        of: lib.natural.target(builder),
    });
    state!(
        &["a", "b"],
        Some(&lib.integer),
        &signed_body(Name("q")),
        &as_signed,
    )
    .unwrap();
    assert!(is_refused(state!(
        &["a", "b"],
        Some(&lib.integer),
        &signed_body(next(Name("q"))),
        &as_signed
    )));
}

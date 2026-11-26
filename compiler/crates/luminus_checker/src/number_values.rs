//! Numbers as values (`language/values.md`, Literals): a closed number of
//! the `Natural` in binary, a closed number more than a value, a number
//! of an integer type, and a list as the constructors it stands for; and
//! the calls the rules compute on closed numbers.
//!
//! **One shape for one number.** `.Zero` and `.Successor` of a closed
//! number are made as the closed number, and `.Successor` of any other
//! value as one more than it (`constructed`): so a number written as a
//! literal and the same number written with constructors are one value
//! of the store, and only a `match` and a unification read a number as
//! the constructor it stands for (`rigid_parts`). A list is made of its
//! constructors, each item once.
//!
//! **What is computed.** A type of numbers is known by what its block
//! states of it (`luminus_terms`, `Known`), never by its name. A call of
//! an operation of the `Natural` on closed numbers is computed in binary
//! with `luminus_structures::natural`, where its definition unfolds: it
//! gives what unfolding gives, by the equations the operation is stated
//! to meet, in one step. Of those equations, the steps that peel a
//! closed number more than a value are taken in one too: `k + x` is `k`
//! more than `x`, and a difference or an order of two numbers each more
//! than a value drops the lesser closed part from both. The number of a
//! word (`NumberOf`) is the number of a literal word, and the bits of a
//! float literal are the word it is made of. `pack` of `unpack` of a
//! value, and `unpack` of `pack`, is the value.
//!
//! Time: O(1) to make a number; a computation O(the words of its
//! numbers), a product and a quotient O(n·m), and the power of two
//! O(the words of the result), each word a step of the budget. Space:
//! the result.

use luminus_structures::natural;
use luminus_terms::{Declaration, Form, Known, NumberOf, Operation};

use luminus_rules::{FrozenArray, InRun, Region, Spent, waits};

use crate::evaluate::Reader;
use crate::member_facts::Now;
use crate::values::{
    AtItsHead, Closure, Elimination, Global, Head, Instance, Magnitude, Node, Spine, Value,
    WeakHead,
};
use crate::world::Wrong;

/// What a type is to a number written at it (`language/values.md`,
/// Literals): the role of its head.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NumberType {
    /// The `Natural`.
    Natural(Global),
    /// An integer type of a closed sign and width.
    Fixed { signed: bool, bits: u32 },
    /// An integer type whose sign or width is not closed.
    Open,
    /// The `Integer`, whose constructors hold a number of `natural`.
    Integer { integer: Global, natural: Global },
    /// A `Part`: a number there is a fraction above zero.
    Part,
    /// A `Rational`: a number there is a fraction.
    Rational,
    /// A float: a number there is the float of it, of the precision of
    /// double where `double`, of single where not, and of a precision not
    /// closed where none.
    Float { double: Option<bool> },
    /// No type of numbers.
    Other,
}

/// A number of the `Natural` read one layer deep: its closed part, and
/// the value that is more than, where it is not closed.
#[derive(Clone)]
struct Layer {
    closed: Vec<u32>,
    rest: Option<Value>,
}

impl Layer {
    fn is_zero(&self) -> bool {
        self.closed.is_empty() && self.rest.is_none()
    }
}

impl<'w, 'b> Reader<'w, 'b> {
    /// A member of its own head applied to `arguments`, the parameters
    /// of a constructor first: a constructor of the `Natural` applied is
    /// the number it makes.
    #[waits]
    pub fn constructed<'a>(
        self,
        global: Global,
        instance: Instance,
        arguments: &'a [Value],
    ) -> Result<Value, Wrong> {
        let natural = self.natural_of_constructor(global).await?;
        Ok(self.built(global, instance, arguments, natural))
    }

    /// The `Natural` and the number of the constructor `global` is, where
    /// it is a constructor of the `Natural`: what `constructed` reads of a
    /// member, read once by whoever builds many values of it.
    #[waits]
    pub(crate) fn natural_of_constructor(
        self,
        global: Global,
    ) -> Result<Option<(Global, u32)>, Wrong> {
        loop {
            match self.natural_now(global) {
                Ok(natural) => return natural,
                Err(fact) => self.wait_for(fact).await?,
            }
        }
    }

    /// `natural_of_constructor`, read at once (`Now`).
    pub(crate) fn natural_now(self, global: Global) -> Now<Option<(Global, u32)>> {
        let declared = match self.whole_now(global)? {
            Ok(declared) => declared,
            Err(wrong) => return Ok(Err(wrong)),
        };
        let block = self.world.source(global.source);
        Ok(Ok(match declared {
            Some((Declaration::Constructor { former, number, .. }, _))
                if block.known(former) == Some(Known::Natural) =>
            {
                let natural = Global {
                    source: global.source,
                    member: former,
                };
                Some((natural, number))
            }
            _ => None,
        }))
    }

    /// `global` applied to `arguments`, where `natural` is what
    /// `natural_of_constructor` read of it (`constructed`).
    pub(crate) fn built(
        self,
        global: Global,
        instance: Instance,
        arguments: &[Value],
        natural: Option<(Global, u32)>,
    ) -> Value {
        match (natural, arguments) {
            (Some((natural, 0)), []) => self.natural_number(natural, &[]),
            (Some((natural, 1)), [predecessor]) => self.more(natural, &[1], *predecessor),
            _ => self.rigid(global, instance, arguments),
        }
    }

    /// Whether `value` is of the type of a number system, the `Natural`,
    /// the `Integer`, a `Part` or a `Rational`, which conversion reads as
    /// linear forms (`arithmetic.rs`). A value whose type is not found is
    /// taken as one: what is read as a number is opened by no comparison.
    #[waits]
    pub(crate) fn of_number_system(self, value: Value) -> Result<bool, Wrong> {
        let found = self.type_of(value).await;
        let Ok(Some(type_)) = crate::waiting::caught(found)? else {
            return Ok(true);
        };
        let type_ = self.weak_head(type_).await?;
        Ok(matches!(
            self.number_type(type_).await?,
            NumberType::Natural(_)
                | NumberType::Integer { .. }
                | NumberType::Part
                | NumberType::Rational
        ))
    }

    /// What a type, at its weak head, is to a number written at it.
    #[waits]
    pub fn number_type(self, type_: WeakHead) -> Result<NumberType, Wrong> {
        let Some((global, instance, arguments)) = self
            .applied(type_)
            .map(|(global, instance, arguments)| (global, instance, self.freeze(&arguments)))
        else {
            return Ok(NumberType::Other);
        };
        Ok(match self.known(global) {
            Some(Known::Natural) if arguments.is_empty() => NumberType::Natural(global),
            Some(Known::Integer { natural }) if arguments.is_empty() => NumberType::Integer {
                integer: global,
                natural: self.global(global.source, instance, natural, None).0,
            },
            Some(Known::Part) => NumberType::Part,
            Some(Known::Rational) => NumberType::Rational,
            Some(Known::Former {
                table: Some(luminus_terms::Table::Float),
                ..
            }) if arguments.len() == 1 => NumberType::Float {
                double: match self.head_constructor_number(arguments[0]).await? {
                    Some(0) => Some(false),
                    Some(1) => Some(true),
                    _ => None,
                },
            },
            Some(Known::FixedInteger { sign, width }) if arguments.len() == 2 => {
                let mut numbers = [None; 2];
                for position in 0..2 {
                    let of = [sign, width][position];
                    let (of, _) = self.global(global.source, instance, of, None);
                    let argument = self.weak_head(arguments[position]).await?;
                    let constructor = self
                        .rigid_parts(argument)
                        .map(|(constructor, ..)| constructor);
                    let declared = match constructor {
                        Some(constructor) => self.declaration_whole(constructor).await?,
                        None => None,
                    };
                    if let Some(constructor) = constructor
                        && let Some((Declaration::Constructor { former, number, .. }, _)) = declared
                        && constructor.source == of.source
                        && former == of.member
                    {
                        numbers[position] = Some(number);
                    }
                }
                match numbers {
                    [Some(sign), Some(width)] => NumberType::Fixed {
                        signed: sign == 1,
                        bits: 8 << width,
                    },
                    _ => NumberType::Open,
                }
            }
            _ => NumberType::Other,
        })
    }

    /// The value of a number, a number more than a value, or a list, as
    /// the type its term states makes it.
    #[waits]
    pub fn literal(self, closure: Closure) -> Result<Value, Wrong> {
        let store = self.store();
        let block = self.world.source(closure.source);
        let (source, instance, environment) =
            (closure.source, closure.instance, closure.environment);
        match block.form(closure.term) {
            Form::Number {
                type_,
                negative,
                magnitude,
            } => {
                let type_ = self.evaluate(source, instance, environment, type_).await?;
                let type_ = self.weak_head(type_).await?;
                Ok(match self.number_type(type_).await? {
                    NumberType::Natural(natural) if !negative => {
                        self.natural_number(natural, magnitude)
                    }
                    NumberType::Natural(_) => return Err(Wrong::Malformed),
                    _ => store.value(Node::Word {
                        type_: type_.value(),
                        negative: negative && !magnitude.is_empty(),
                        magnitude: store.magnitude(magnitude),
                    }),
                })
            }
            Form::Offset { type_, by, rest } => {
                let type_ = self.evaluate(source, instance, environment, type_).await?;
                let type_ = self.weak_head(type_).await?;
                let NumberType::Natural(natural) = self.number_type(type_).await? else {
                    return Err(Wrong::Malformed);
                };
                let rest = self.evaluate(source, instance, environment, rest).await?;
                Ok(self.more(natural, by, rest))
            }
            Form::List { type_, items } => {
                let type_ = self.evaluate(source, instance, environment, type_).await?;
                let type_ = self.weak_head(type_).await?;
                let Some((former, list_instance, parameters)) =
                    self.rigid_parts(type_)
                        .map(|(former, instance, parameters)| {
                            (former, instance, self.freeze(&parameters))
                        })
                else {
                    return Err(Wrong::Malformed);
                };
                let constructors = self.world.source(former.source).constructors(former.member);
                let (Some(Known::List), [empty, prepend]) = (self.known(former), constructors)
                else {
                    return Err(Wrong::Malformed);
                };
                let constructor = |member| Global {
                    source: former.source,
                    member,
                };
                let (empty, prepend) = (constructor(*empty), constructor(*prepend));
                let mut list = self.constructed(empty, list_instance, parameters).await?;
                let prepend_natural = self.natural_of_constructor(prepend).await?;
                for back in 0..items.len() {
                    let index = items.len() - 1 - back;
                    let item = self
                        .evaluate(source, instance, environment, items.get(index))
                        .await?;
                    let mut arguments = parameters.to_vec();
                    arguments.extend([item, list]);
                    list = self.built(prepend, list_instance, &arguments, prepend_natural);
                }
                Ok(list)
            }
            _ => Err(Wrong::Malformed),
        }
    }

    /// What a call of `global` given `spine` computes to where the rules
    /// compute it (the module's head, and `declared.rs`): the call at its
    /// first applications, which give every binder, computed, then what
    /// the rest of the spine does to it. None where the rules do not
    /// compute it, and the call opens as any other.
    #[waits]
    pub fn computed(
        self,
        global: Global,
        instance: Instance,
        spine: Spine,
    ) -> Result<Option<Value>, Wrong> {
        let known = self.known(global);
        let declared = matches!(
            self.declaration(global).await?,
            Some((Declaration::External { .. }, _))
        );
        if !declared && !matches!(known, Some(Known::Operation { .. })) {
            return Ok(None);
        }
        let Some(binders) = self.declared_binders(global).await? else {
            return Ok(None);
        };
        let store = self.store();
        let (arguments, rest) = {
            let eliminations = store.eliminations(spine);
            let mut arguments = Vec::with_capacity(binders);
            let mut used = 0;
            for elimination in &eliminations {
                match elimination {
                    Elimination::Apply(given) if arguments.len() < binders => {
                        arguments.extend_from_slice(store.list(*given));
                        used += 1;
                    }
                    _ => break,
                }
            }
            if arguments.len() != binders || binders == 0 {
                return Ok(None);
            }
            (self.freeze(&arguments), self.freeze(&eliminations[used..]))
        };
        let reader = self;
        let called = match known {
            Some(known @ (Known::Operation { .. } | Known::NumberOf { .. })) => {
                self.called(global, instance, known, arguments).await?
            }
            Some(Known::FromBits { .. }) => None,
            Some(Known::Layout) => match *arguments {
                [type_] => reader.layout_call((global, instance), type_).await?,
                _ => None,
            },
            Some(Known::Rep { layout }) => match *arguments {
                [type_, value] => {
                    reader
                        .rep_call((global, instance), layout, [type_, value])
                        .await?
                }
                _ => None,
            },
            Some(Known::Allocates) => self.allocated(global, instance, arguments).await?,
            // `outer` of the address of a field is the address of its
            // record (`language/memory.md`, The record of a field).
            Some(Known::Outer) => match *arguments {
                [_, _, field, _] => self.field_of(field).await?.map(|(record, _)| record),
                _ => None,
            },
            Some(Known::Packing { packs, .. }) => match *arguments {
                [_, item] => self.unpacked(packs, item).await?,
                _ => None,
            },
            _ if declared => self.declared_value(global, instance, arguments).await?,
            _ => None,
        };
        match called {
            Some(value) => self.eliminate(value, rest).await.map(Some),
            None => Ok(None),
        }
    }

    /// `pack(T, unpack(U, x))` or `unpack(T, pack(U, x))` is `x`: each
    /// undoes the other, keeping the bytes (`language/memory.md`, Bytes;
    /// `luminus_terms`, `Known::Packing`). None for any other item.
    #[waits]
    fn unpacked(self, packs: bool, item: Value) -> Result<Option<Value>, Wrong> {
        let item = self.weak_head(item).await?;
        let Some((inner, _, arguments)) = self.applied(item) else {
            return Ok(None);
        };
        Ok(match (self.known(inner), &arguments[..]) {
            (Some(Known::Packing { packs: other, .. }), [_, value]) if other != packs => {
                Some(*value)
            }
            _ => None,
        })
    }

    /// A call of an operation of the `Natural` or of the number of a
    /// word, computed where the rules compute it.
    #[waits]
    fn called(
        self,
        global: Global,
        instance: Instance,
        known: Known,
        arguments: &'w [Value],
    ) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        match known {
            Known::Operation { operation, of } => {
                let (system, _) = self.global(global.source, instance, of, None);
                if self.known(system) != Some(Known::Natural) {
                    return Ok(None);
                }
                let unfolds = loop {
                    match self.unfolds_now(global) {
                        Ok(unfolds) => break unfolds,
                        Err(wanted) => {
                            self.world.reply(self.region, wanted).await?;
                        }
                    }
                };
                if !unfolds {
                    return Ok(None);
                }
                let call = Call {
                    global,
                    instance,
                    natural: system,
                };
                self.operate(call, operation, arguments).await
            }
            Known::NumberOf { number, of } => {
                let Some(&word) = arguments.last() else {
                    return Ok(None);
                };
                let mut word = self.weak_head(word).await?;
                // The bits of a float literal are the word it is made of.
                if number == NumberOf::Bits {
                    match self.float_literal(word) {
                        Some(bits) => word = self.weak_head(bits).await?,
                        None => return Ok(None),
                    }
                }
                let Node::Word {
                    negative,
                    magnitude,
                    ..
                } = store.node(word)
                else {
                    return Ok(None);
                };
                let words = store.words(magnitude).to_vec();
                let (system, system_instance) = self.global(global.source, instance, of, None);
                Ok(match number {
                    NumberOf::Natural { .. } if !negative => {
                        Some(self.natural_number(system, &words))
                    }
                    NumberOf::Integer { .. } => {
                        self.integer(system, system_instance, negative, &words)
                    }
                    NumberOf::Natural { .. } if negative => None,
                    NumberOf::Natural { .. } | NumberOf::Bits => {
                        Some(self.natural_number(system, &words))
                    }
                })
            }
            _ => Ok(None),
        }
    }

    /// The bits a float literal is made of, where a value is one: the
    /// float of a call of the member stated `from_bits`, at a precision
    /// and a word (`language/values.md`, Literals, Floats).
    /// The sign and the magnitude of a number or a word written closed,
    /// `value` at its weak head: two of one type are one value where these
    /// are.
    pub(crate) fn literal_number(self, value: WeakHead) -> Option<(bool, Magnitude)> {
        match self.store().node(value) {
            Node::Natural { magnitude, .. } => Some((false, magnitude)),
            Node::Word {
                negative,
                magnitude,
                ..
            } => Some((negative, magnitude)),
            _ => None,
        }
    }

    pub fn float_literal(self, value: WeakHead) -> Option<Value> {
        let store = self.store();
        let Node::Waits {
            head: Head::Global(global, _),
            spine,
        } = store.node(value)
        else {
            return None;
        };
        if !matches!(self.known(global), Some(Known::FromBits { .. })) {
            return None;
        }
        match store.eliminations(spine)[..] {
            [Elimination::Apply(arguments), Elimination::Project(0)] => {
                store.list(arguments).last().copied()
            }
            _ => None,
        }
    }

    /// The integer of a sign and a magnitude, written with the
    /// constructors of the `Integer` `integer`: `.NonNegative(m)`, or
    /// `.Negative(p)` for `-(p + 1)`.
    pub fn integer(
        self,
        integer: Global,
        instance: Instance,
        negative: bool,
        words: &[u32],
    ) -> Option<Value> {
        let Some(Known::Integer { natural }) = self.known(integer) else {
            return None;
        };
        let (natural, _) = self.global(integer.source, instance, natural, None);
        let constructors = self
            .world
            .source(integer.source)
            .constructors(integer.member);
        let (number, field) = if negative && !words.is_empty() {
            (1, natural::difference(words, &[1])?)
        } else {
            (0, words.to_vec())
        };
        let constructor = Global {
            source: integer.source,
            member: *constructors.get(number)?,
        };
        let field = self.natural_number(natural, &field);
        Some(self.rigid(constructor, instance, &[field]))
    }

    /// A value of the `Natural` at its weak head, one layer deep.
    #[waits]
    fn layer(self, natural: Global, value: Value) -> Result<Layer, Wrong> {
        let store = self.store();
        let value = self.weak_head(value).await?;
        Ok(match store.node(value) {
            Node::Natural {
                natural: of,
                magnitude,
            } if of == natural => Layer {
                closed: store.words(magnitude).to_vec(),
                rest: None,
            },
            Node::Offset {
                natural: of,
                by,
                rest,
            } if of == natural => Layer {
                closed: store.words(by).to_vec(),
                rest: Some(rest),
            },
            _ => Layer {
                closed: Vec::new(),
                rest: Some(value.value()),
            },
        })
    }

    /// An operation of the `Natural` on its operands, by the equations
    /// it is stated to meet: computed where they are closed, and a step
    /// that peels a closed part where one is.
    #[waits]
    fn operate(
        self,
        call: Call,
        operation: Operation,
        arguments: &'w [Value],
    ) -> Result<Option<Value>, Wrong> {
        let natural = call.natural;
        let mut layers = FrozenArray::new();
        for &argument in arguments {
            let layer = self.layer(natural, argument).await?;
            charge(self.region, layer.closed.len())?;
            layers = layers.push(self, self.own(layer));
        }
        let layers: &[&Layer] = layers.read();
        let closed: Option<&[&[u32]]> = layers
            .iter()
            .map(|layer| layer.rest.is_none().then_some(&layer.closed[..]))
            .collect::<Option<Vec<&[u32]>>>()
            .map(|closed| self.freeze(&closed));
        let number = |words: Vec<u32>| Some(self.natural_number(natural, &words));
        let result = match (operation, layers, closed) {
            (Operation::Sum, _, Some([a, b])) => number(natural::sum(a, b)),
            // sum(k + x, b) is k more than sum(x, b), and sum(k, b) is
            // k more than b.
            (Operation::Sum, [a, _], None) if !a.closed.is_empty() => {
                let rest = match a.rest {
                    Some(rest) => call.again(self, &[rest, arguments[1]]),
                    None => arguments[1],
                };
                Some(self.more(natural, &a.closed, rest))
            }
            (Operation::Difference, _, Some([a, b])) => {
                number(natural::difference(a, b).unwrap_or_default())
            }
            (Operation::Difference, [a, _], None) if a.is_zero() => number(Vec::new()),
            (Operation::Difference, [_, b], None) if b.is_zero() => Some(arguments[0]),
            (
                Operation::Difference
                | Operation::LessOrEqual { .. }
                | Operation::SignedDifference { .. },
                [a, b],
                None,
            ) if !a.closed.is_empty() && !b.closed.is_empty() => Some(self.cancelled(call, a, b)),
            (Operation::Product { .. }, _, Some([a, b])) => {
                charge(self.region, a.len() * b.len())?;
                number(natural::product(a, b))
            }
            (Operation::Product { .. }, [a, _], None) if a.is_zero() => number(Vec::new()),
            (Operation::Half, _, Some([n])) => number(natural::shifted_right(n, 1)),
            (Operation::PowerOfTwo { .. }, _, Some([w])) => {
                let Some(power) = natural::to_word(w) else {
                    return Err(Wrong::Bound);
                };
                charge(
                    self.region,
                    usize::try_from(power / 32).unwrap_or(usize::MAX),
                )?;
                number(natural::shifted_left(&[1], power))
            }
            (Operation::QuotientCount, _, Some([a, d, q, u])) => {
                charge(self.region, a.len() * d.len())?;
                number(match counted(a, d, u) {
                    Some((quotients, _)) => natural::sum(q, &quotients),
                    None => q.to_vec(),
                })
            }
            (Operation::RemainderCount, _, Some([a, d, u])) => {
                charge(self.region, a.len() * d.len())?;
                number(match counted(a, d, u) {
                    Some((_, at)) => at,
                    None => natural::difference(u, a).unwrap_or_default(),
                })
            }
            (Operation::LessOrEqual { unit, empty }, _, Some([a, b])) => {
                let holds = natural::compare(a, b) != std::cmp::Ordering::Greater;
                let target = if holds { unit } else { empty };
                let (global, instance) =
                    self.global(call.global.source, call.instance, target, None);
                Some(self.mention(global, instance).await?)
            }
            (Operation::LessOrEqual { unit, empty }, [a, b], None)
                if a.is_zero() || (b.is_zero() && !a.closed.is_empty()) =>
            {
                let target = if a.is_zero() { unit } else { empty };
                let (global, instance) =
                    self.global(call.global.source, call.instance, target, None);
                Some(self.mention(global, instance).await?)
            }
            (Operation::SignedDifference { integer }, _, Some([a, b])) => {
                let (integer, instance) =
                    self.global(call.global.source, call.instance, integer, None);
                match natural::difference(a, b) {
                    Some(difference) => self.integer(integer, instance, false, &difference),
                    None => self.integer(
                        integer,
                        instance,
                        true,
                        &natural::difference(b, a).unwrap_or_default(),
                    ),
                }
            }
            _ => None,
        };
        Ok(result)
    }

    /// A call of a difference or an order of two numbers each above a
    /// closed part, with the lesser closed part dropped from both.
    fn cancelled(self, call: Call, one: &Layer, other: &Layer) -> Value {
        let lesser = match natural::compare(&one.closed, &other.closed) {
            std::cmp::Ordering::Greater => &other.closed,
            _ => &one.closed,
        };
        let side = |layer: &Layer| {
            let left = natural::difference(&layer.closed, lesser).unwrap_or_default();
            match layer.rest {
                Some(rest) => self.more(call.natural, &left, rest),
                None => self.natural_number(call.natural, &left),
            }
        };
        call.again(self, &[side(one), side(other)])
    }
}

impl<'w, 'b, R: Copy> Reader<'w, 'b, R> {
    /// The closed number `words` of the `Natural` `natural`.
    pub fn natural_number(self, natural: Global, words: &[u32]) -> Value {
        let store = self.store();
        store.value(Node::Natural {
            natural,
            magnitude: store.magnitude(words),
        })
    }

    /// `by` more than `rest`, a value of the `Natural` `natural`.
    pub fn more(self, natural: Global, by: &[u32], rest: Value) -> Value {
        let store = self.store();
        if by.is_empty() {
            return rest;
        }
        match store.node_as_it_stands(rest) {
            Node::Natural {
                natural: of,
                magnitude,
            } if of == natural => {
                self.natural_number(natural, &natural::sum(by, store.words(magnitude)))
            }
            Node::Offset {
                natural: of,
                by: inner,
                rest,
            } if of == natural => store.value(Node::Offset {
                natural,
                by: store.magnitude(&natural::sum(by, store.words(inner))),
                rest,
            }),
            _ => store.value(Node::Offset {
                natural,
                by: store.magnitude(by),
                rest,
            }),
        }
    }

    fn natural_constructor(self, natural: Global, number: usize) -> Option<Global> {
        let constructors = self
            .world
            .source(natural.source)
            .constructors(natural.member);
        constructors.get(number).map(|member| Global {
            source: natural.source,
            member: *member,
        })
    }
}

impl<'w, 'b, R: Copy> Reader<'w, 'b, R> {
    /// The name of the language a member is stated to be.
    pub fn known(self, global: Global) -> Option<Known> {
        self.world.source(global.source).known(global.member)
    }

    /// A member of its own head applied to `arguments`, as it stands: a
    /// constructor of a `type` that is no `Natural`, or a `type`.
    pub fn rigid(self, global: Global, instance: Instance, arguments: &[Value]) -> Value {
        let store = self.store();
        store.value(Node::Rigid {
            global,
            instance,
            arguments: store.values(arguments),
        })
    }

    /// A value of its own head, read at its head, as the member applied
    /// it is: a number of the `Natural` as the constructor it stands for,
    /// `.Zero`, or `.Successor` of the number before it. None for a value
    /// of another head.
    pub fn rigid_parts<Read>(
        self,
        read: AtItsHead<Read>,
    ) -> Option<(Global, Instance, Vec<Value>)> {
        let store = self.store();
        match store.node(read) {
            Node::Rigid {
                global,
                instance,
                arguments,
            } => Some((global, instance, store.list(arguments).to_vec())),
            Node::Natural { natural, magnitude } => {
                let words = store.words(magnitude);
                if words.is_empty() {
                    return Some((self.natural_constructor(natural, 0)?, Instance::OWN, vec![]));
                }
                let before = natural::difference(words, &[1])?;
                Some((
                    self.natural_constructor(natural, 1)?,
                    Instance::OWN,
                    vec![self.natural_number(natural, &before)],
                ))
            }
            Node::Offset { natural, by, rest } => {
                let before = natural::difference(store.words(by), &[1])?;
                Some((
                    self.natural_constructor(natural, 1)?,
                    Instance::OWN,
                    vec![self.more(natural, &before, rest)],
                ))
            }
            _ => None,
        }
    }

    /// A member applied to arguments, read at its head, whatever its
    /// kind: a `type` or a constructor, or a declared member called once.
    pub fn applied<Read>(self, read: AtItsHead<Read>) -> Option<(Global, Instance, Vec<Value>)> {
        let store = self.store();
        match store.node(read) {
            Node::Waits {
                head: Head::Global(global, instance),
                spine,
            } => match store.eliminations(spine)[..] {
                [] => Some((global, instance, Vec::new())),
                [Elimination::Apply(arguments)] => {
                    Some((global, instance, store.list(arguments).to_vec()))
                }
                _ => None,
            },
            _ => self.rigid_parts(read),
        }
    }
}

/// A call of an operation of the `Natural` in work.
#[derive(Clone, Copy)]
struct Call {
    global: Global,
    instance: Instance,
    natural: Global,
}

impl Call {
    /// The same function called on other operands.
    fn again<R: Copy>(self, reader: Reader<'_, '_, R>, arguments: &[Value]) -> Value {
        let store = reader.store();
        store.value(Node::Waits {
            head: Head::Global(self.global, self.instance).into(),
            spine: store.extend(Spine::NONE, Elimination::Apply(store.values(arguments))),
        })
    }
}

/// A step of the budget for each word a computation reads or makes.
fn charge(region: Region<'_>, words: usize) -> Result<(), Wrong> {
    region
        .spend(u64::try_from(words).unwrap_or(u64::MAX))
        .map_err(|Spent| Wrong::Bound)
}

/// A division by `d + 1` that takes one unit of `a` a step, counting
/// down from `u` and starting again at `d` (`library/prelude.lus`,
/// `quotient_count`): where `a` is above `u`, it counts
/// `1 + (a - u - 1) / (d + 1)` quotients and stands at
/// `d - (a - u - 1) mod (d + 1)`; none where it never reaches zero.
fn counted(a: &[u32], d: &[u32], u: &[u32]) -> Option<(Vec<u32>, Vec<u32>)> {
    let past = natural::difference(a, &natural::sum(u, &[1]))?;
    let divisor = natural::sum(d, &[1]);
    let (quotient, remainder) = natural::quotient_and_remainder(&past, &divisor);
    Some((
        natural::sum(&quotient, &[1]),
        natural::difference(d, &remainder)?,
    ))
}

/// Whether an integer is within the range of a fixed sign and width:
/// from zero to below `2^bits` unsigned, and from `-2^(bits-1)` to below
/// `2^(bits-1)` signed. O(the words).
pub fn fits(signed: bool, bits: u32, negative: bool, magnitude: &[u32]) -> bool {
    let width = if signed { bits - 1 } else { bits };
    let limit = natural::shifted_left(&[1], u64::from(width));
    match (signed, negative) {
        (false, true) => false,
        (_, false) => natural::compare(magnitude, &limit).is_lt(),
        (true, true) => natural::compare(magnitude, &limit).is_le(),
    }
}

/// Whether the rules compute a call of a member of the role `known` at
/// any arguments of the type they read (`Reader::computed`): `layout` and
/// `rep` compute from the structure of a type, so such a call is no head,
/// and stands for what it computes to. An operation computes only on
/// numbers, and on a variable stays as written, a head.
pub(crate) fn computed_by_role(known: Option<Known>) -> bool {
    matches!(known, Some(Known::Layout | Known::Rep { .. }))
}

//! A declared function computed by the equation of its result
//! (`language/values.md`, Constants and keys, What the checker
//! evaluates).
//!
//! **A value an equation names.** A declared function has no body. Where
//! its result is `(r: FixedInteger(s, w), same: P(r))` and `P(r)`, with
//! `r` a new variable, comes to `Equal(T, number(r), n)` or
//! `Equal(T, n, number(r))`, where `number` is the number of a word
//! (`Known::NumberOf`), or that number modulo the size of the range of
//! the type, and `n` a closed number, the call is `(k, p)`: `k` the word
//! of the type whose number is `n`, where the type has one, and `p` a
//! proof of `P(k)`. The number of a word is one to one within its range,
//! so the equation names one value. The rule reads the type and nothing
//! else, so the externals of `fixed_integers.lus` and any declared
//! function of that shape compute on literals: `4000 + 96` is `4096`.
//!
//! **One side.** A result of a `type` of two constructors of one field
//! each, a `Decision` or the `Result` of a checked form, is the first
//! constructor whose field computes: a value an equation names, or a
//! proposition that holds on closed values alone, its field then a proof
//! of it. On literals a decision is one side or the other.
//!
//! A proposition holds on closed values alone where it computes to the
//! `Unit`, is an `Equal` of two closed numbers that are one, a tuple of
//! such, or a function of one binder whose binder fails or whose result
//! holds; it fails where it computes to the `Empty`, is an `Equal` of two
//! closed numbers that differ, a tuple with such a field, or a function
//! of one binder whose binder holds and whose result fails. The negation
//! `Not(P)` is the function from `P` to the `Empty`.
//!
//! **A value a constructor names.** Where the result is a tuple whose
//! first field `r` the second names by an equation `C(r) == e`, or its
//! mirror, of a constructor `C` of one field, and `e` computes to `C(v)`,
//! the call is `(v, p, q...)`, each other field a proof of its type: so a
//! read gives what the access to its cell says the cell holds
//! (`.Initialized(got) == content`), and a write leaves that in the type
//! of the access, which needs no store of cells beside it.
//!
//! **The checker's memory** (`language/values.md`, The checker's
//! memory). An allocator (`Known::Allocates`) whose call names no
//! variable, as one at the checker's heap or at a state an allocation of
//! the checker gave, never fails: it gives the second constructor of its
//! last field, and each other part it makes, the state after it, the
//! address, its access and its allocation, is a value of its own made of
//! the call (`Node::Allocated`). Two allocations are two calls, the state
//! of the second made of the first, so they give two addresses. Such an
//! address is no value form, and no part the checker computes gives one
//! (`features/constants.rs`). An allocator in code that runs is called at
//! a variable, its heap, and does not compute.
//!
//! Time: the binders of the declared type, and the steps that read the
//! equation. Space: the values those make.

use luminus_structures::{Integer, natural};
use luminus_terms::{Declaration, Known, NumberOf, Operation, Stating, Table};

/// The level of a variable no context holds: what an equation of a
/// result type is read at.
const NAMED: u32 = u32::MAX;

use crate::evaluate::Reader;
use crate::number_values::{NumberType, fits};
use crate::values::{
    Closure, Elimination, Environment, Global, Head, Instance, Node, Spine, Value,
};
use crate::world::Wrong;
use luminus_rules::{InRun, waits};

/// How one side of an equation reads the number of the value it names.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Side {
    /// As it is.
    Number,
    /// Modulo the size of the range of its type.
    Modulo,
}

/// A closed value as a proposition reads it: a number, or a word.
#[derive(Clone, PartialEq, Eq)]
enum Closed {
    Number(luminus_structures::Rational),
    Word(bool, Vec<u32>),
}

impl<'w, 'b> Reader<'w, 'b> {
    /// What a call of the declared function `global` at every argument
    /// computes to, where its result names it; none where it does not.
    #[waits]
    pub fn declared_value(
        self,
        global: Global,
        instance: Instance,
        arguments: &'w [Value],
    ) -> Result<Option<Value>, Wrong> {
        let Some((declaration, source)) = self.declaration(global).await? else {
            return Ok(None);
        };
        let declared = self
            .evaluate(source, instance, Environment::EMPTY, declaration.type_())
            .await?;
        let declared = self.weak_head(declared).await?;
        let Node::FunctionType { closure, .. } = self.store().node(declared) else {
            return Ok(None);
        };
        if self.binders(closure) != arguments.len() {
            return Ok(None);
        }
        let result = self.result(closure, arguments).await?;
        let result = self.weak_head(result).await?;
        match self.store().node(result) {
            Node::TupleType(fields) => self.named_by_equation(fields).await,
            Node::Rigid { .. } => self.one_side(result.value()).await,
            _ => Ok(None),
        }
    }

    /// The value of a result type `(r: FixedInteger(s, w), same: P(r))`
    /// whose equation names `r`.
    #[waits]
    fn named_by_equation(self, fields: Closure) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        if let Some(value) = self.named_by_constructor(fields).await? {
            return Ok(Some(value));
        }
        if self.binders(fields) != 2 {
            return Ok(None);
        }
        let word_type = self.binder_type(fields, &[]).await?;
        let word_type = self.weak_head(word_type).await?;
        let NumberType::Fixed { signed, bits } = self.number_type(word_type.value()).await? else {
            return self.float_by_equation(fields, word_type.value()).await;
        };
        // A variable no context holds: the value the equation is read at.
        let named = store.variable(NAMED);
        let equation = self.binder_type(fields, self.freeze(&[named])).await?;
        let Some([_, left, right]) = self.equality(equation).await? else {
            return Ok(None);
        };
        let (side, number) = match self.number_side(left, named, bits).await? {
            Some(side) => (side, right),
            None => match self.number_side(right, named, bits).await? {
                Some(side) => (side, left),
                None => return Ok(None),
            },
        };
        let word = {
            let Some(Closed::Number(number)) = self.closed(number).await? else {
                return Ok(None);
            };
            if !number.is_whole() {
                return Ok(None);
            }
            let (mut negative, mut magnitude) = number.numerator().parts();
            // The number modulo the size of the range: within the range one
            // value has it, the number itself below half the size and that
            // less the size above.
            if side == Side::Modulo {
                let size = natural::shifted_left(&[1], u64::from(bits));
                let half = natural::shifted_left(&[1], u64::from(bits - 1));
                if negative || !natural::compare(&magnitude, &size).is_lt() {
                    return Ok(None);
                }
                if !natural::compare(&magnitude, &half).is_lt() {
                    magnitude = natural::difference(&size, &magnitude).ok_or(Wrong::Malformed)?;
                    negative = true;
                }
            }
            if !fits(signed, bits, negative, &magnitude) {
                return Ok(None);
            }
            store.value(Node::Word {
                type_: word_type.value(),
                negative,
                magnitude: store.magnitude(&magnitude),
            })
        };
        let proposition = self.binder_type(fields, self.freeze(&[word])).await?;
        let proof = store.value(Node::Proof { proposition });
        Ok(Some(store.value(Node::Tuple(store.values(&[word, proof])))))
    }

    /// The value of a result type `(r: T, same: C(r) == e, ...)` whose
    /// equation names `r` as the field of `e`, a value of the constructor
    /// `C` of one field: the field, then a proof of each other field.
    #[waits]
    fn named_by_constructor(self, fields: Closure) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let count = self.binders(fields);
        if count < 2 {
            return Ok(None);
        }
        // A variable no context holds: the value the equation is read at.
        let named = store.variable(u32::MAX);
        let equation = self.binder_type(fields, self.freeze(&[named])).await?;
        let Some([_, left, right]) = self.equality(equation).await? else {
            return Ok(None);
        };
        let mut found = None;
        for (one, other) in [(left, right), (right, left)] {
            let one = self.weak_head(one).await?;
            let Some((constructor, arguments)) = self
                .rigid_parts(one.value())
                .map(|(constructor, _, arguments)| (constructor, self.freeze(&arguments)))
            else {
                continue;
            };
            let Ok(parameters) = self.parameters_of_constructor(constructor).await else {
                continue;
            };
            let index = parameters as usize;
            if arguments.len() != index + 1 || !self.is_variable(arguments[index], NAMED).await? {
                continue;
            };
            let other = self.weak_head(other).await?;
            if let Some((given, _, arguments)) = self.rigid_parts(other.value())
                && given == constructor
                && let [field] = arguments[parameters as usize..]
            {
                found = Some(field);
                break;
            }
        }
        let Some(field) = found else {
            return Ok(None);
        };
        let mut values = self.freeze(&[field]);
        for _ in 1..count {
            let proposition = self.binder_type(fields, values).await?;
            values = self.with(values, store.value(Node::Proof { proposition }));
        }
        Ok(Some(store.value(Node::Tuple(store.values(values)))))
    }

    /// What a call of an allocator at every argument computes to in the
    /// checker's memory, where the call names no variable: the second
    /// constructor of its last field, at a new address.
    #[waits]
    pub fn allocated(
        self,
        global: Global,
        instance: Instance,
        arguments: &'w [Value],
    ) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let call = store.value(Node::Waits {
            head: Head::Global(global, instance),
            spine: store.extend(Spine::NONE, Elimination::Apply(store.values(arguments))),
        });
        if !self.world.named(call).await?.is_empty() {
            return Ok(None);
        }
        let Some((declaration, source)) = self.declaration(global).await? else {
            return Ok(None);
        };
        let declared = self
            .evaluate(source, instance, Environment::EMPTY, declaration.type_())
            .await?;
        let Node::FunctionType { closure, .. } =
            store.node_as_it_stands(self.weak_head(declared).await?.value())
        else {
            return Ok(None);
        };
        let result = self.result(closure, arguments).await?;
        let Node::TupleType(fields) =
            store.node_as_it_stands(self.weak_head(result).await?.value())
        else {
            return Ok(None);
        };
        let count = self.binders(fields);
        // The parts made so far, each numbered by its place.
        let mut part = 0;
        let made = move |part: &mut u32| {
            *part += 1;
            store.value(Node::Allocated {
                call,
                part: *part - 1,
            })
        };
        let values = self.freeze_each((1..count).map(|_| made(&mut part)));
        let last = self.binder_type(fields, values).await?;
        let last = self.weak_head(last).await?.value();
        let Some((former, former_instance, parameters)) = self
            .rigid_parts(last)
            .map(|(former, instance, parameters)| (former, instance, self.freeze(&parameters)))
        else {
            return Ok(None);
        };
        let block = self.world.source(former.source);
        let Some(&some) = block.constructors(former.member).get(1) else {
            return Ok(None);
        };
        let Some(&payload_type) = parameters.last() else {
            return Ok(None);
        };
        let payload = match store.node_as_it_stands(self.weak_head(payload_type).await?.value()) {
            Node::TupleType(inner) => {
                let parts: Vec<Value> = (0..self.binders(inner)).map(|_| made(&mut part)).collect();
                store.value(Node::Tuple(store.values(&parts)))
            }
            _ => made(&mut part),
        };
        let given = {
            let mut given = parameters.to_vec();
            given.push(payload);
            self.freeze(&given)
        };
        let some = Global {
            source: former.source,
            member: some,
        };
        let made = self.constructed(some, former_instance, given).await?;
        let mut values = values.to_vec();
        values.push(made);
        Ok(Some(store.value(Node::Tuple(store.values(&values)))))
    }

    /// The value of a result type `(r: Float(p), same: P(r))` whose
    /// equation, `P(r)` read to `Equal(bits_of(r), n)` or its mirror,
    /// names `r` by a closed `n`: the float literal of `n`, made with the
    /// member the block states `from_bits` of that `bits_of`, where `n`
    /// fits the word of `p` (`language/memory.md`, Floats).
    #[waits]
    fn float_by_equation(self, fields: Closure, float: Value) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let Some(precision) = self.applied(float).and_then(|(former, _, precision)| {
            match (&precision[..], self.known(former)) {
                (
                    &[precision],
                    Some(Known::Former {
                        table: Some(Table::Float),
                        ..
                    }),
                ) => Some(precision),
                _ => None,
            }
        }) else {
            return Ok(None);
        };
        let named = store.variable(u32::MAX);
        let equation = self.binder_type(fields, self.freeze(&[named])).await?;
        let Some([_, left, right]) = self.equality(equation).await? else {
            return Ok(None);
        };
        let (bits_of, number) = match self.bits_side(left, named).await? {
            Some(bits_of) => (bits_of, right),
            None => match self.bits_side(right, named).await? {
                Some(bits_of) => (bits_of, left),
                None => return Ok(None),
            },
        };
        let magnitude = {
            let Some(Closed::Number(number)) = self.closed(number).await? else {
                return Ok(None);
            };
            let (negative, magnitude) = number.numerator().parts();
            if !number.is_whole() || negative {
                return Ok(None);
            }
            store.magnitude(&magnitude)
        };
        let Some((from_bits, instance)) = self.world.stated(Stating::FromBits, Some(bits_of))
        else {
            return Ok(None);
        };
        if !matches!(
            self.declaration(from_bits).await?,
            Some((Declaration::External { .. }, _))
        ) {
            return Ok(None);
        }
        let declared = self.declared_type(from_bits, instance).await?;
        let Node::FunctionType { closure, .. } =
            store.node_as_it_stands(self.weak_head(declared).await?.value())
        else {
            return Ok(None);
        };
        if self.binders(closure) != 2 {
            return Ok(None);
        }
        let word_type = self.binder_type(closure, self.freeze(&[precision])).await?;
        let word_type = self.weak_head(word_type).await?.value();
        let NumberType::Fixed {
            signed: false,
            bits,
        } = self.number_type(word_type).await?
        else {
            return Ok(None);
        };
        if natural::bits(store.words(magnitude)) > u64::from(bits) {
            return Ok(None);
        }
        let word = store.value(Node::Word {
            type_: word_type,
            negative: false,
            magnitude,
        });
        let from_bits = self.mention(from_bits, instance).await?;
        let call = self
            .apply(from_bits, self.freeze(&[precision, word]))
            .await?;
        let literal = self
            .eliminate(call, self.freeze(&[Elimination::Project(0)]))
            .await?;
        let proposition = self.binder_type(fields, self.freeze(&[literal])).await?;
        let proof = store.value(Node::Proof { proposition });
        Ok(Some(
            store.value(Node::Tuple(store.values(&[literal, proof]))),
        ))
    }

    /// The member stated the bits of a float, where one side of an
    /// equation reads them of `named`; each step the side opens to is
    /// looked at.
    #[waits]
    fn bits_side(self, side: Value, named: Value) -> Result<Option<Global>, Wrong> {
        let mut at = side;
        loop {
            let bits =
                self.applied(at)
                    .and_then(|(global, _, arguments)| match self.known(global) {
                        Some(Known::NumberOf {
                            number: NumberOf::Bits,
                            ..
                        }) => arguments.last().map(|&last| (global, last)),
                        _ => None,
                    });
            if let Some((global, last)) = bits
                && self.is_named(last, named).await?
            {
                return Ok(Some(global));
            }
            match self.open(at).await? {
                Some(opened) => at = opened,
                None => return Ok(None),
            }
        }
    }

    /// The type and the two sides of an `Equal`, where a value is one at
    /// its weak head.
    #[waits]
    fn equality(self, value: Value) -> Result<Option<[Value; 3]>, Wrong> {
        let value = self.weak_head(value).await?;
        let Some((global, _, arguments)) = self.rigid_parts(value.value()) else {
            return Ok(None);
        };
        if !matches!(self.known(global), Some(Known::Equal { .. })) {
            return Ok(None);
        }
        Ok(match arguments[..] {
            [type_, left, right] => Some([type_, left, right]),
            _ => None,
        })
    }

    /// How one side of an equation reads the number of `named`, a word of
    /// `bits` bits: as it is, or modulo the size of the range of its
    /// type. Each step the side opens to is looked at. None for a side
    /// that reads it neither way.
    #[waits]
    fn number_side(self, side: Value, named: Value, bits: u32) -> Result<Option<Side>, Wrong> {
        let mut at = side;
        loop {
            if self.reads_number_of(at, named).await? {
                return Ok(Some(Side::Number));
            }
            let modulo = self.applied(at).and_then(|(global, _, arguments)| {
                match (self.known(global), &arguments[..]) {
                    (
                        Some(Known::Operation {
                            operation: Operation::Modulo,
                            ..
                        }),
                        &[read, by],
                    ) => Some((read, by)),
                    _ => None,
                }
            });
            let modulo = match modulo {
                Some((read, by)) => self.reads_number_of(read, named).await?.then_some(by),
                None => None,
            };
            if let Some(by) = modulo {
                let by = self.closed(by).await?;
                let size = natural::shifted_left(&[1], u64::from(bits));
                if by
                    == Some(Closed::Number(luminus_structures::Rational::whole(
                        Integer::from_natural(&size),
                    )))
                {
                    return Ok(Some(Side::Modulo));
                }
            }
            match self.open(at).await? {
                Some(opened) => at = opened,
                None => return Ok(None),
            }
        }
    }

    /// Whether a value is the number of `named`: a call of a member
    /// stated the number of a word, at it.
    #[waits]
    fn reads_number_of(self, value: Value, named: Value) -> Result<bool, Wrong> {
        let last =
            self.applied(value)
                .and_then(|(global, _, arguments)| match self.known(global) {
                    Some(Known::NumberOf {
                        number: NumberOf::Natural { .. } | NumberOf::Integer { .. },
                        ..
                    }) => arguments.last().copied(),
                    _ => None,
                });
        Ok(match last {
            Some(last) => self.is_named(last, named).await?,
            None => false,
        })
    }

    /// Whether `value`, at its weak head, is `named`, the variable an
    /// equation is read at.
    #[waits]
    fn is_named(self, value: Value, named: Value) -> Result<bool, Wrong> {
        Ok(match self.store().variable_level(named) {
            Some(level) => self.is_variable(value, level).await?,
            None => false,
        })
    }

    /// A value as a closed number or a closed word, where it is one.
    #[waits]
    fn closed(self, value: Value) -> Result<Option<Closed>, Wrong> {
        let head = self.weak_head(value).await?;
        if let Node::Word {
            negative,
            magnitude,
            ..
        } = self.store().node(head)
        {
            return Ok(Some(Closed::Word(
                negative,
                self.store().words(magnitude).to_vec(),
            )));
        }
        Ok(self.closed_number(value).await?.map(Closed::Number))
    }

    /// The value of a result of a `type` of two constructors of one field
    /// each: the first whose field computes.
    #[waits]
    fn one_side(self, result: Value) -> Result<Option<Value>, Wrong> {
        let Some((former, instance, parameters)) = self
            .rigid_parts(result)
            .map(|(former, instance, parameters)| (former, instance, self.freeze(&parameters)))
        else {
            return Ok(None);
        };
        let block = self.world.source(former.source);
        let Some((
            Declaration::Former {
                parameters: count, ..
            },
            _,
        )) = self.declaration_whole(former).await?
        else {
            return Ok(None);
        };
        let constructors = block.constructors(former.member);
        if constructors.len() != 2 || parameters.len() != count as usize {
            return Ok(None);
        }
        for member in constructors {
            let constructor = Global {
                source: former.source,
                member: *member,
            };
            let Some((declaration, source)) = self.declaration_whole(constructor).await? else {
                return Ok(None);
            };
            let declared = self
                .evaluate(source, instance, Environment::EMPTY, declaration.type_())
                .await?;
            let Node::FunctionType { closure, .. } = self.store().node_as_it_stands(declared)
            else {
                return Ok(None);
            };
            if self.binders(closure) != parameters.len() + 1 {
                return Ok(None);
            }
            let field = self.binder_type(closure, parameters).await?;
            let head = self.weak_head(field).await?;
            let named = match self.store().node(head) {
                Node::TupleType(fields) => self.named_by_equation(fields).await?,
                _ => None,
            };
            let value = match named {
                Some(value) => value,
                None => {
                    if !self.holds_closed(field, true).await? {
                        continue;
                    }
                    self.store().value(Node::Proof { proposition: field })
                }
            };
            let arguments = {
                let mut arguments = parameters.to_vec();
                arguments.push(value);
                self.freeze(&arguments)
            };
            return Ok(Some(
                self.constructed(constructor, instance, arguments).await?,
            ));
        }
        Ok(None)
    }

    /// Whether a proposition holds (`wanted`) or fails on closed values
    /// alone, as the module's head says.
    #[waits]
    fn holds_closed(self, proposition: Value, wanted: bool) -> Result<bool, Wrong> {
        let store = self.store();
        let head = self.weak_head(proposition).await?;
        let rigid = self
            .rigid_parts(head.value())
            .map(
                |(global, _, arguments)| match (self.known(global), &arguments[..]) {
                    (Some(Known::Unit), []) => Ok(wanted),
                    (Some(Known::Empty), []) => Ok(!wanted),
                    (Some(Known::Equal { .. }), [_, left, right]) => Err((*left, *right)),
                    _ => Ok(false),
                },
            );
        if let Some(rigid) = rigid {
            match rigid {
                Ok(holds) => return Ok(holds),
                Err((left, right)) => {
                    let settled = {
                        let left = self.own(self.closed(left).await?);
                        let right = self.closed(right).await?;
                        match (left.as_ref(), right.as_ref()) {
                            (Some(left), Some(right)) => Some((left == right) == wanted),
                            _ => None,
                        }
                    };
                    if let Some(holds) = settled {
                        return Ok(holds);
                    }
                    // Any other equality by what it stands for: two
                    // constructors that differ stand for the `Empty`.
                    let row = match self.as_equality(head.value()) {
                        Some(equality) => {
                            let reader = self;
                            reader.row(equality).await?
                        }
                        None => None,
                    };
                    return match row {
                        Some(row) => self.holds_closed(row, wanted).await,
                        None => Ok(false),
                    };
                }
            }
        }
        match store.node(head) {
            Node::TupleType(closure) => {
                let mut proofs: &[Value] = &[];
                for _ in 0..self.binders(closure) {
                    let field = self.binder_type(closure, proofs).await?;
                    let field_holds = self.holds_closed(field, true).await?;
                    if wanted && !field_holds {
                        return Ok(false);
                    }
                    if !wanted && self.holds_closed(field, false).await? {
                        return Ok(true);
                    }
                    proofs = self.with(proofs, store.value(Node::Proof { proposition: field }));
                }
                Ok(wanted)
            }
            // `P -> Q`: it holds where `P` fails or `Q` holds, and fails
            // where `P` holds and `Q` fails; `Not(P)` is `P -> Empty`.
            Node::FunctionType { closure, .. } if self.binders(closure) == 1 => {
                let premise = self.binder_type(closure, &[]).await?;
                let proof = store.value(Node::Proof {
                    proposition: premise,
                });
                let conclusion = self.result(closure, self.freeze(&[proof])).await?;
                let premise_settles = self.holds_closed(premise, !wanted).await?;
                if wanted && premise_settles {
                    return Ok(true);
                }
                if !wanted && !premise_settles {
                    return Ok(false);
                }
                self.holds_closed(conclusion, wanted).await
            }
            _ => Ok(false),
        }
    }
}

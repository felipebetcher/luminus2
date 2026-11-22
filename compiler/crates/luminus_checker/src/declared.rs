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
use luminus_terms::{Declaration, Known, NumberOf, Operation, Read as _, Stating, Table};

use crate::evaluate::Reader;
use crate::number_values::{NumberType, fits};
use crate::values::{
    Closure, Elimination, Environment, Global, Head, Instance, Node, Spine, Value,
};
use crate::waiting::RunFromPlain;
use crate::waiting::Work;
use crate::world::Wrong;

/// How one side of an equation reads the number of the value it names.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Side {
    /// As it is.
    Number,
    /// Modulo the size of the range of its type.
    Modulo,
}

/// A closed value as a proposition reads it: a number, or a word.
#[derive(PartialEq, Eq)]
enum Closed {
    Number(luminus_structures::Rational),
    Word(bool, Vec<u32>),
}

impl<'w, 'b> Reader<'w, 'b> {
    /// What a call of the declared function `global` at every argument
    /// computes to, where its result names it; none where it does not.
    pub fn declared_value(
        self,
        work: &mut Work<'_>,
        global: Global,
        instance: Instance,
        arguments: &[Value],
    ) -> Result<Option<Value>, Wrong> {
        let Some(declaration) = self.declaration(global) else {
            return Ok(None);
        };
        let declared = self
            .evaluate(
                global.source,
                instance,
                Environment::EMPTY,
                declaration.type_(),
            )
            .driven(work)?;
        let declared = self.weak_head(declared).driven(work)?;
        let Node::FunctionType { closure, .. } = self.store().node(declared) else {
            return Ok(None);
        };
        if self.binders(closure) != arguments.len() {
            return Ok(None);
        }
        let result = self.result_slice(closure, arguments).driven(work)?;
        let result = self.weak_head(result).driven(work)?;
        match self.store().node(result) {
            Node::TupleType(fields) => self.named_by_equation(work, fields),
            Node::Rigid { .. } => self.one_side(work, result),
            _ => Ok(None),
        }
    }

    /// The value of a result type `(r: FixedInteger(s, w), same: P(r))`
    /// whose equation names `r`.
    fn named_by_equation(
        self,
        work: &mut Work<'_>,
        fields: Closure,
    ) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        if let Some(value) = self.named_by_constructor(work, fields)? {
            return Ok(Some(value));
        }
        if self.binders(fields) != 2 {
            return Ok(None);
        }
        let word_type = self.binder_type_slice(fields, &[]).driven(work)?;
        let word_type = self.weak_head(word_type).driven(work)?;
        let NumberType::Fixed { signed, bits } = self.number_type(work, word_type)? else {
            return self.float_by_equation(work, fields, word_type);
        };
        // A variable no context holds: the value the equation is read at.
        let named = store.variable(u32::MAX);
        let equation = self.binder_type_slice(fields, &[named]).driven(work)?;
        let Some([_, left, right]) = self.equality(work, equation)? else {
            return Ok(None);
        };
        let (side, number) = match self.number_side(work, left, named, bits)? {
            Some(side) => (side, right),
            None => match self.number_side(work, right, named, bits)? {
                Some(side) => (side, left),
                None => return Ok(None),
            },
        };
        let Some(Closed::Number(number)) = self.closed(work, number)? else {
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
        let word = store.value(Node::Word {
            type_: word_type,
            negative,
            magnitude: store.magnitude(&magnitude),
        });
        let proposition = self.binder_type_slice(fields, &[word]).driven(work)?;
        let proof = store.value(Node::Proof { proposition });
        Ok(Some(store.value(Node::Tuple(store.values(&[word, proof])))))
    }

    /// The value of a result type `(r: T, same: C(r) == e, ...)` whose
    /// equation names `r` as the field of `e`, a value of the constructor
    /// `C` of one field: the field, then a proof of each other field.
    fn named_by_constructor(
        self,
        work: &mut Work<'_>,
        fields: Closure,
    ) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let count = self.binders(fields);
        if count < 2 {
            return Ok(None);
        }
        // A variable no context holds: the value the equation is read at.
        let named = store.variable(u32::MAX);
        let equation = self.binder_type_slice(fields, &[named]).driven(work)?;
        let Some([_, left, right]) = self.equality(work, equation)? else {
            return Ok(None);
        };
        let mut found = None;
        for (one, other) in [(left, right), (right, left)] {
            let one = self.weak_head(one).driven(work)?;
            let Some((constructor, _, arguments)) = self.rigid_parts(one) else {
                continue;
            };
            let Ok(parameters) = self.parameters_of_constructor(constructor) else {
                continue;
            };
            if arguments[parameters as usize..] != [named] {
                continue;
            }
            let other = self.weak_head(other).driven(work)?;
            if let Some((given, _, arguments)) = self.rigid_parts(other)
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
        let mut values = vec![field];
        for _ in 1..count {
            let proposition = self.binder_type_slice(fields, &values).driven(work)?;
            values.push(store.value(Node::Proof { proposition }));
        }
        Ok(Some(store.value(Node::Tuple(store.values(&values)))))
    }

    /// What a call of an allocator at every argument computes to in the
    /// checker's memory, where the call names no variable: the second
    /// constructor of its last field, at a new address.
    pub fn allocated(
        self,
        work: &mut Work<'_>,
        global: Global,
        instance: Instance,
        arguments: &[Value],
    ) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let call = store.value(Node::Waits {
            head: Head::Global(global, instance),
            spine: store.extend(Spine::NONE, Elimination::Apply(store.values(arguments))),
        });
        if !self.world.named(work, call)?.is_empty() {
            return Ok(None);
        }
        let Some(declaration) = self.declaration(global) else {
            return Ok(None);
        };
        let declared = self
            .evaluate(
                global.source,
                instance,
                Environment::EMPTY,
                declaration.type_(),
            )
            .driven(work)?;
        let Node::FunctionType { closure, .. } = store.node(self.weak_head(declared).driven(work)?)
        else {
            return Ok(None);
        };
        let result = self.result_slice(closure, arguments).driven(work)?;
        let Node::TupleType(fields) = store.node(self.weak_head(result).driven(work)?) else {
            return Ok(None);
        };
        let count = self.binders(fields);
        let mut part = 0;
        let mut made = |store: &crate::values::Store| {
            part += 1;
            store.value(Node::Allocated {
                call,
                part: part - 1,
            })
        };
        let mut values = Vec::with_capacity(count);
        for _ in 1..count {
            values.push(made(store));
        }
        let last = self.binder_type_slice(fields, &values).driven(work)?;
        let last = self.weak_head(last).driven(work)?;
        let Some((former, former_instance, parameters)) = self.rigid_parts(last) else {
            return Ok(None);
        };
        let block = self.world.source(former.source);
        let Some(&some) = block.constructors(former.member).get(1) else {
            return Ok(None);
        };
        let Some(&payload_type) = parameters.last() else {
            return Ok(None);
        };
        let payload = match store.node(self.weak_head(payload_type).driven(work)?) {
            Node::TupleType(inner) => {
                let parts: Vec<Value> = (0..self.binders(inner)).map(|_| made(store)).collect();
                store.value(Node::Tuple(store.values(&parts)))
            }
            _ => made(store),
        };
        let mut given = parameters.clone();
        given.push(payload);
        let some = Global {
            source: former.source,
            member: some,
        };
        values.push(self.constructed(some, former_instance, &given));
        Ok(Some(store.value(Node::Tuple(store.values(&values)))))
    }

    /// The value of a result type `(r: Float(p), same: P(r))` whose
    /// equation, `P(r)` read to `Equal(bits_of(r), n)` or its mirror,
    /// names `r` by a closed `n`: the float literal of `n`, made with the
    /// member the block states `from_bits` of that `bits_of`, where `n`
    /// fits the word of `p` (`language/memory.md`, Floats).
    fn float_by_equation(
        self,
        work: &mut Work<'_>,
        fields: Closure,
        float: Value,
    ) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let Some((former, _, precision)) = self.applied(float) else {
            return Ok(None);
        };
        let (
            &[precision],
            Some(Known::Former {
                table: Some(Table::Float),
                ..
            }),
        ) = (&precision[..], self.known(former))
        else {
            return Ok(None);
        };
        let named = store.variable(u32::MAX);
        let equation = self.binder_type_slice(fields, &[named]).driven(work)?;
        let Some([_, left, right]) = self.equality(work, equation)? else {
            return Ok(None);
        };
        let (bits_of, number) = match self.bits_side(work, left, named)? {
            Some(bits_of) => (bits_of, right),
            None => match self.bits_side(work, right, named)? {
                Some(bits_of) => (bits_of, left),
                None => return Ok(None),
            },
        };
        let Some(Closed::Number(number)) = self.closed(work, number)? else {
            return Ok(None);
        };
        let (negative, magnitude) = number.numerator().parts();
        if !number.is_whole() || negative {
            return Ok(None);
        }
        let Some((from_bits, instance)) = self
            .world
            .rules
            .as_ref()
            .ok()
            .and_then(|rules| rules.stated(Stating::FromBits, Some(bits_of)))
        else {
            return Ok(None);
        };
        if !matches!(
            self.declaration(from_bits),
            Some(Declaration::External { .. })
        ) {
            return Ok(None);
        }
        let declared = self.declared_type(work, from_bits, instance)?;
        let Node::FunctionType { closure, .. } = store.node(self.weak_head(declared).driven(work)?)
        else {
            return Ok(None);
        };
        if self.binders(closure) != 2 {
            return Ok(None);
        }
        let word_type = self.binder_type_slice(closure, &[precision]).driven(work)?;
        let word_type = self.weak_head(word_type).driven(work)?;
        let NumberType::Fixed {
            signed: false,
            bits,
        } = self.number_type(work, word_type)?
        else {
            return Ok(None);
        };
        if natural::bits(&magnitude) > u64::from(bits) {
            return Ok(None);
        }
        let word = store.value(Node::Word {
            type_: word_type,
            negative: false,
            magnitude: store.magnitude(&magnitude),
        });
        let call = self
            .apply_slice(self.mention(from_bits, instance)?, &[precision, word])
            .driven(work)?;
        let literal = self
            .eliminate_slice(call, &[Elimination::Project(0)])
            .driven(work)?;
        let proposition = self.binder_type_slice(fields, &[literal]).driven(work)?;
        let proof = store.value(Node::Proof { proposition });
        Ok(Some(
            store.value(Node::Tuple(store.values(&[literal, proof]))),
        ))
    }

    /// The member stated the bits of a float, where one side of an
    /// equation reads them of `named`; each step the side opens to is
    /// looked at.
    fn bits_side(
        self,
        work: &mut Work<'_>,
        side: Value,
        named: Value,
    ) -> Result<Option<Global>, Wrong> {
        let mut at = side;
        loop {
            work.step()?;
            if let Some((global, _, arguments)) = self.applied(at)
                && let Some(Known::NumberOf {
                    number: NumberOf::Bits,
                    ..
                }) = self.known(global)
                && arguments.last() == Some(&named)
            {
                return Ok(Some(global));
            }
            match self.open(at).driven(work)? {
                Some(opened) => at = opened,
                None => return Ok(None),
            }
        }
    }

    /// The type and the two sides of an `Equal`, where a value is one at
    /// its weak head.
    fn equality(self, work: &mut Work<'_>, value: Value) -> Result<Option<[Value; 3]>, Wrong> {
        let value = self.weak_head(value).driven(work)?;
        let Some((global, _, arguments)) = self.rigid_parts(value) else {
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
    fn number_side(
        self,
        work: &mut Work<'_>,
        side: Value,
        named: Value,
        bits: u32,
    ) -> Result<Option<Side>, Wrong> {
        let mut at = side;
        loop {
            work.step()?;
            if self.reads_number_of(at, named) {
                return Ok(Some(Side::Number));
            }
            if let Some((global, _, arguments)) = self.applied(at)
                && let Some(Known::Operation {
                    operation: Operation::Modulo,
                    ..
                }) = self.known(global)
                && let [read, by] = arguments[..]
                && self.reads_number_of(read, named)
            {
                let size = natural::shifted_left(&[1], u64::from(bits));
                let by = work.nested(|work| self.closed(work, by))?;
                if by
                    == Some(Closed::Number(luminus_structures::Rational::whole(
                        Integer::from_natural(&size),
                    )))
                {
                    return Ok(Some(Side::Modulo));
                }
            }
            match self.open(at).driven(work)? {
                Some(opened) => at = opened,
                None => return Ok(None),
            }
        }
    }

    /// Whether a value is the number of `named`: a call of a member
    /// stated the number of a word, at it.
    fn reads_number_of(self, value: Value, named: Value) -> bool {
        let Some((global, _, arguments)) = self.applied(value) else {
            return false;
        };
        matches!(
            self.known(global),
            Some(Known::NumberOf {
                number: NumberOf::Natural { .. } | NumberOf::Integer { .. },
                ..
            })
        ) && arguments.last() == Some(&named)
    }

    /// A value as a closed number or a closed word, where it is one.
    fn closed(self, work: &mut Work<'_>, value: Value) -> Result<Option<Closed>, Wrong> {
        let head = self.weak_head(value).driven(work)?;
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
        Ok(self.closed_number(work, value)?.map(Closed::Number))
    }

    /// The value of a result of a `type` of two constructors of one field
    /// each: the first whose field computes.
    fn one_side(self, work: &mut Work<'_>, result: Value) -> Result<Option<Value>, Wrong> {
        let Some((former, instance, parameters)) = self.rigid_parts(result) else {
            return Ok(None);
        };
        let block = self.world.source(former.source);
        let Some(Declaration::Former {
            parameters: count, ..
        }) = block.declaration(former.member)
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
            let Some(declaration) = block.declaration(*member) else {
                return Ok(None);
            };
            let declared = self
                .evaluate(
                    former.source,
                    instance,
                    Environment::EMPTY,
                    declaration.type_(),
                )
                .driven(work)?;
            let Node::FunctionType { closure, .. } = self.store().node(declared) else {
                return Ok(None);
            };
            if self.binders(closure) != parameters.len() + 1 {
                return Ok(None);
            }
            let field = self.binder_type_slice(closure, &parameters).driven(work)?;
            let head = self.weak_head(field).driven(work)?;
            let named = match self.store().node(head) {
                Node::TupleType(fields) => {
                    work.nested(|work| self.named_by_equation(work, fields))?
                }
                _ => None,
            };
            let value = match named {
                Some(value) => value,
                None if work.nested(|work| self.holds_closed(work, field, true))? => {
                    self.store().value(Node::Proof { proposition: field })
                }
                None => continue,
            };
            let mut arguments = parameters.clone();
            arguments.push(value);
            return Ok(Some(self.constructed(constructor, instance, &arguments)));
        }
        Ok(None)
    }

    /// Whether a proposition holds (`wanted`) or fails on closed values
    /// alone, as the module's head says.
    fn holds_closed(
        self,
        work: &mut Work<'_>,
        proposition: Value,
        wanted: bool,
    ) -> Result<bool, Wrong> {
        let store = self.store();
        let head = self.weak_head(proposition).driven(work)?;
        if let Some((global, _, arguments)) = self.rigid_parts(head) {
            match (self.known(global), &arguments[..]) {
                (Some(Known::Unit), []) => return Ok(wanted),
                (Some(Known::Empty), []) => return Ok(!wanted),
                (Some(Known::Equal { .. }), [_, left, right]) => {
                    let left = self.closed(work, *left)?;
                    let right = self.closed(work, *right)?;
                    if let (Some(left), Some(right)) = (left, right) {
                        return Ok((left == right) == wanted);
                    }
                    // Any other equality by what it stands for: two
                    // constructors that differ stand for the `Empty`.
                    let row = match self.as_equality(head) {
                        Some(equality) => self.row(work, equality)?,
                        None => None,
                    };
                    return match row {
                        Some(row) => work.nested(|work| self.holds_closed(work, row, wanted)),
                        None => Ok(false),
                    };
                }
                _ => return Ok(false),
            }
        }
        match store.node(head) {
            Node::TupleType(closure) => {
                let mut proofs = Vec::new();
                for _ in 0..self.binders(closure) {
                    let field = self.binder_type_slice(closure, &proofs).driven(work)?;
                    let field_holds = work.nested(|work| self.holds_closed(work, field, true))?;
                    if wanted && !field_holds {
                        return Ok(false);
                    }
                    if !wanted && work.nested(|work| self.holds_closed(work, field, false))? {
                        return Ok(true);
                    }
                    proofs.push(store.value(Node::Proof { proposition: field }));
                }
                Ok(wanted)
            }
            // `P -> Q`: it holds where `P` fails or `Q` holds, and fails
            // where `P` holds and `Q` fails; `Not(P)` is `P -> Empty`.
            Node::FunctionType { closure, .. } if self.binders(closure) == 1 => {
                let premise = self.binder_type_slice(closure, &[]).driven(work)?;
                let proof = store.value(Node::Proof {
                    proposition: premise,
                });
                let conclusion = self.result_slice(closure, &[proof]).driven(work)?;
                let premise_settles =
                    work.nested(|work| self.holds_closed(work, premise, !wanted))?;
                if wanted && premise_settles {
                    return Ok(true);
                }
                if !wanted && !premise_settles {
                    return Ok(false);
                }
                work.nested(|work| self.holds_closed(work, conclusion, wanted))
            }
            _ => Ok(false),
        }
    }
}

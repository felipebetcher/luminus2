//! Numbers in binary (`language/values.md`, Literals): what a closed
//! `Natural`, an integer of a fixed type and a list are as values, how
//! each is read as the constructor it stands for, and the functions of
//! the library that are computed in one step on closed numbers.
//!
//! **What is trusted.** `Natural` is a `type` of the library with `.Zero`
//! and `.Successor`, and its functions are definitions by recursion on
//! those. The rules hold a closed number in binary and computes a
//! function on it with `luminus_structures::natural`. It trusts that
//! those routines compute the sum, the difference, the product, the
//! quotient and the shifts of natural numbers, and nothing of the
//! library: a block states which of its members is which function
//! (`luminus_terms`, `Known::Operation` of the `Natural`), and `stated_computed` checks, by
//! conversion on variables and with nothing computed in binary, the
//! equations that define the function:
//!
//! | Function | Equations |
//! |---|---|
//! | sum | `f(0, b) = b`, `f(S a, b) = S f(a, b)` |
//! | truncated difference | `f(a, 0) = a`, `f(0, S b) = 0`, `f(S a, S b) = f(a, b)` |
//! | half | `f(0) = 0`, `f(1) = 0`, `f(S S n) = S f(n)` |
//! | product | `f(0, b) = 0`, `f(S a, b) = sum(b, f(a, b))` |
//! | power of two | `f(0) = 1`, `f(S w) = sum(f(w), f(w))` |
//! | quotient count | `f(0, d, q, u) = q`, `f(S a, d, q, 0) = f(a, d, S q, d)`, `f(S a, d, q, S u) = f(a, d, q, u)` |
//! | remainder count | `f(0, d, u) = u`, `f(S a, d, 0) = f(a, d, d)`, `f(S a, d, S u) = f(a, d, u)` |
//! | less or equal | `f(0, n) = Unit`, `f(S m, 0) = Empty`, `f(S m, S n) = f(m, n)` |
//! | signed difference | `f(a, 0) = NonNegative(a)`, `f(0, S b) = Negative(b)`, `f(S a, S b) = f(a, b)` |
//!
//! Each set covers every pair of closed numbers once, going down on one
//! of them, so by induction it has one solution on closed numbers, and
//! that solution is the function of arithmetic the table names: a count
//! that takes one unit of `a` a step, counting down from `u` and
//! starting again at `d`, has counted `1 + (a - u - 1) / (d + 1)`
//! quotients where `a > u` and none otherwise, and stands at
//! `d - (a - u - 1) mod (d + 1)`, or at `u - a`. Agda checks the same
//! equations of the function a program binds to `NATPLUS`
//! (`src/full/Agda/TypeChecking/Rules/Builtin.hs`, `verifyPlus`), and
//! lean4lean the shape of the definition
//! (`Lean4Lean/Primitive.lean`); Lean's own kernel takes `Nat.add` by its
//! name and trusts its library (`src/kernel/type_checker.cpp`,
//! `reduce_nat`).
//!
//! The same equations give the steps taken where one side is not
//! closed, with `k` closed and `x` any value: `sum(k, x)` is `k` more
//! than `x`, and a difference or an order of `j + x` and `k + y` drops
//! the lesser of `j` and `k` from both. A product of `k + x` by a closed
//! `b` is `k * b` more than the product of `x` and `b`. A count of a
//! division takes the closed units of `a` against a closed countdown at
//! once, whatever `d` and `q` are, where the countdown does not reach
//! zero or `d` is closed, and drops from `a` and from a countdown `j + y`
//! the lesser of their closed parts. A value `k + x` is one node, so none
//! of this costs `k`: where the definition went on, it would take `k`
//! steps, one unit at a time. A product by a closed `c` of a value that
//! only a rule opens waits whole on it, and is computed in one step where
//! the rule opens it (`waits_past_a_unit`): its definition would take `c`
//! a unit at a time, the rule opening the value again at each.
//!
//! The number of an integer of a fixed type, `natural(x)` and
//! `integer(x)`, is declared with no body: on a literal it is the
//! literal's magnitude, which is what a literal of that type means.
//!
//! **Read as a constructor.** A closed number is `.Zero` or `.Successor`
//! of the number before it, `k + x` is `.Successor` of `k - 1 + x`, and a
//! list is `.Nil` or `.Prepend` of its first value and of the rest.
//! `constructor_parts` says so to evaluation, which enters a branch of
//! a `match`, and `constructor_form` gives the same as a value written
//! with the constructor, to the rules that take two constructors apart.
//! Nothing else reads a literal as a constructor.
//!
//! **The rule of a number.** What a type is to a number written at it
//! (`Numeric`, `numeric`), and the rule of a number at a type: a
//! literal fits the range of an integer type (`number_fits`).
//!
//! **A repeated list.** `[e; n]` at an array where code runs, with `n`
//! closed as it stands, is one node of `e` and `n` (`ListItems::Repeated`), never
//! `n` items (with `n` a key it is a value evaluation does not open,
//! which a copy closes and a rule that compares opens to `replicate`,
//! `machine.rs`, `array_at`): it
//! is read as `.Prepend` of `e` and of the same list one fewer time, so
//! a `match` unfolds one copy at a time, and two repeats of one count are
//! equal where their items are (`luminus_rules_conversion`, `literals.rs`). Where nothing runs it is
//! the call `replicate(n, e)` of the library, which at a closed `n` is
//! that one node too (`lists.rs`), and whose `length` the checker brings
//! one step to a number
//! (`luminus_checker_propositions`, `contents.rs`). So `[0; 100000]` costs the
//! checker what `[0; 4]` does.
//!
//! Time: each step costs the words of its numbers, O(n), but a product,
//! a quotient and a remainder, O(n·m) (`luminus_structures::natural`).
//! Reading a literal as a constructor is O(n) for the number before it
//! and O(1) for a list. Space: the result.
//!
//! tidy(tests_variant ValueForm): the crate of values, whose machine reads each kind of value it
//! computes

use crate::enumerations::{IntegerForm, ListForm, NaturalForm};
use crate::value::ValueForm;
use luminus_structures::natural;
use luminus_terms::{ConstructorNumber, Known, NumberOf, Operation, Read, Target};

use crate::evaluate::State;
use crate::limits::Wrong;
use crate::value::{
    Arguments, Elimination, Global, Head, ListItems, Literal, LiteralNode, Magnitude, Neutral,
    Rigid, RigidNode, Value,
};
use luminus_terms::TermBuilder;

/// A value of a `Natural` read one layer deep: a closed part, and what
/// it is more than, where it is not closed.
pub struct Layer {
    /// The words of the closed part.
    pub(crate) closed: Vec<u32>,
    pub(crate) rest: Option<Value>,
    /// The `Natural` it is of, where the layer says.
    pub(crate) of: Option<Rigid>,
}

impl Layer {
    /// A layer of a closed part, what it is more than, and the `Natural`
    /// it is of.
    #[must_use]
    #[inline]
    pub fn new(closed: Vec<u32>, rest: Option<Value>, of: Option<Rigid>) -> Self {
        Self { closed, rest, of }
    }

    #[inline]
    #[must_use]
    pub fn closed(&self) -> &Vec<u32> {
        &self.closed
    }

    #[inline]
    #[must_use]
    pub fn of(&self) -> Option<Rigid> {
        self.of
    }

    #[inline]
    #[must_use]
    pub fn rest(&self) -> Option<Value> {
        self.rest
    }
}

impl Layer {
    /// Whether it is the closed number zero.
    fn is_zero(&self) -> bool {
        self.rest.is_none() && self.closed.is_empty()
    }

    /// Whether it is known to be above zero.
    fn is_positive(&self) -> bool {
        !self.closed.is_empty()
    }
}

/// The two slots of an operand of a call computed in binary: the operand
/// opened, and what it is more than as it was held (`operand_opened`).
#[derive(Clone, Copy)]
pub(crate) struct Operands {
    /// The run of the slots of every operand (`operand_slots`).
    run: Arguments,
    slot: u32,
    held: u32,
}

/// What a function computed in binary is: an operation of the `Natural`
/// or the number of a literal (`Known::Operation`, `Known::NumberOf`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Computed {
    Operation(Operation),
    NumberOf(NumberOf),
}

/// The operands of an operation of the `Natural` computed in binary: the
/// first argument that is one, and how many are; none for an operation
/// the rules read and do not compute.
pub fn computed_operands(operation: Operation) -> Option<(u32, u32)> {
    Some(match operation {
        Operation::Sum
        | Operation::Difference
        | Operation::Product { .. }
        | Operation::LessOrEqual { .. }
        | Operation::SignedDifference { .. } => (0, 2),
        Operation::Half | Operation::PowerOfTwo { .. } => (0, 1),
        Operation::QuotientCount => (0, 4),
        Operation::RemainderCount => (0, 3),
        Operation::Negation
        | Operation::Quotient
        | Operation::Remainder
        | Operation::FlooredQuotient
        | Operation::Modulo
        | Operation::Minimum
        | Operation::Maximum
        | Operation::Inverse
        | Operation::Less => return None,
    })
}

/// The operand every equation of a function computed in binary takes
/// apart (the table at the top of the module): the first of a sum, a
/// product, a half, a power of two, the counts of a division and an
/// order, the second of a difference and a signed difference. Where it
/// waits no equation steps. The first of any other call.
fn taken_apart(computed: Computed) -> u32 {
    match computed {
        Computed::Operation(Operation::Difference | Operation::SignedDifference { .. }) => 1,
        Computed::Operation(_) | Computed::NumberOf(_) => 0,
    }
}

/// A call of a function the rules compute, as the machine met it.
#[derive(Clone, Copy)]
pub struct Call {
    computed: Computed,
    /// The number system the function is of: the `Natural`, or the
    /// `Integer` of `IntegerOf`, as its block writes it.
    system: Target,
    /// The function, where it is a definition: the neutral of its
    /// mention, which a call on other arguments eliminates.
    function: Option<Neutral>,
    /// The member called.
    global: Global,
    arguments: Arguments,
    /// The first argument that is a number, and how many are.
    first: u32,
    operands: u32,
}

impl Call {
    #[inline]
    #[must_use]
    pub fn computed(&self) -> Computed {
        self.computed
    }

    #[inline]
    #[must_use]
    pub fn first(&self) -> u32 {
        self.first
    }

    #[inline]
    #[must_use]
    pub fn operands(&self) -> u32 {
        self.operands
    }
}

impl Call {
    /// Whether the function called is a definition, which answers in
    /// place of the computation where the shortcut is not taken.
    #[inline]
    pub(crate) fn is_definition(&self) -> bool {
        self.function.is_some()
    }
}

impl<'s> State<'s> {
    /// The known name a member is stated to be. O(1).
    #[inline]
    pub fn known(&self, work: &TermBuilder<'s>, global: Global) -> Option<Known> {
        match self.block_of(global) {
            None => work.known(global.member),
            Some(block) => block.known(global.member),
        }
    }

    /// The member a known name names beside itself: `target` is written
    /// in the block of `of`.
    // tidy(decides global): the member a known name names in its own block
    pub fn companion(
        &mut self,
        work: &TermBuilder<'s>,
        of: Global,
        target: Target,
    ) -> Result<Global, Wrong> {
        match target {
            Target::Own(member) => Ok(Global {
                source: of.source,
                member,
            }),
            Target::Imported(_) => {
                let root = self.root;
                let instance = self.instance_of(work, of, root, None)?;
                Ok(self.resolve(work, instance, target))
            }
        }
    }

    /// A member alone as a value, mentioned by a rule (`by_rule`).
    #[inline]
    pub fn bare(&mut self, global: Global) -> Result<Rigid, Wrong> {
        let mention = self.by_rule(global)?;
        Ok(self.rigid_member(mention))
    }

    /// A definition alone as a value, mentioned by a rule (`by_rule`).
    #[inline]
    pub fn defined(&mut self, global: Global) -> Result<Value, Wrong> {
        let head = Head::Definition(self.by_rule(global)?);
        Ok(self.region.nodes.neutral(head, None, None))
    }

    /// The constructor of that number of the type a former applied is,
    /// over a run of its parameters and then its fields.
    ///
    /// # Errors
    ///
    /// `Malformed` where the type has no such constructor, or the run is
    /// not its parameters and its fields.
    pub fn constructed(
        &mut self,
        work: &TermBuilder<'s>,
        former: RigidNode,
        number: ConstructorNumber,
        arguments: Arguments,
    ) -> Result<Value, Wrong> {
        let mention = self
            .constructor_mention(work, former.mention, number)
            .ok_or(Wrong::malformed())?;
        let shape = self
            .constructor_shape(work, mention)?
            .ok_or(Wrong::malformed())?;
        let node = crate::value::ConstructedNode::new(mention, shape, arguments);
        Ok(self
            .region
            .nodes
            .constructed(node.ok_or(Wrong::malformed())?))
    }

    /// A run of these values.
    #[inline]
    pub fn run_of(&mut self, values: &[Value]) -> Arguments {
        let run = self.region.nodes.reserve(values.len());
        for (position, value) in values.iter().enumerate() {
            self.region.give(run, position as u32, *value);
        }
        run
    }

    /// The magnitude of a number written as words, refused where the
    /// bytes of the check cannot hold the number alone, or the table of
    /// words cannot (`Budget::Space`). An operation makes a number of any
    /// size in one step, past what the bound asked at the turns of the
    /// machine (`machine.rs`, `collect_at`) sees in time, so the number
    /// is asked where it is made; what it is asked of is the number
    /// alone, so no answer depends on when a collection runs.
    #[inline]
    pub fn magnitude(&mut self, words: &[u32]) -> Result<Magnitude, Wrong> {
        if words.len().saturating_mul(size_of::<u32>()) > self.bounds.space() {
            return Err(Wrong::Bound(crate::limits::Budget::Space));
        }
        self.region
            .nodes
            .magnitude(words)
            .ok_or(Wrong::Bound(crate::limits::Budget::Space))
    }

    /// The closed number of these words, of a `Natural`.
    #[inline]
    pub fn number(&mut self, of: Rigid, words: &[u32]) -> Result<Value, Wrong> {
        let magnitude = self.magnitude(words)?;
        Ok(self
            .region
            .nodes
            .literal(LiteralNode::Natural { of, magnitude }))
    }

    /// `words` more than a value: the value where that is zero. Where
    /// the value is itself a number, or a number more than another
    /// value, the two are one node: a value shared by two sums is then
    /// read once, and not once for each sum over it.
    pub fn more(&mut self, of: Rigid, words: &[u32], rest: Value) -> Result<Value, Wrong> {
        if words.is_empty() {
            return Ok(rest);
        }
        if let ValueForm::Literal(literal) = rest.as_it_stands() {
            match self.region[literal] {
                LiteralNode::Natural { magnitude, .. } => {
                    let total = natural::sum(words, &self.region.words(magnitude));
                    return self.number(of, &total);
                }
                LiteralNode::Offset { by, rest, .. } => {
                    let total = natural::sum(words, &self.region.words(by));
                    let by = self.magnitude(&total)?;
                    return Ok(self
                        .region
                        .nodes
                        .literal(LiteralNode::Offset { of, by, rest }));
                }
                LiteralNode::Word { .. } | LiteralNode::List { .. } => {}
            }
        }
        let by = self.magnitude(words)?;
        Ok(self
            .region
            .nodes
            .literal(LiteralNode::Offset { of, by, rest }))
    }

    /// A closed `Natural` that many less: the number itself where
    /// nothing is taken from it.
    ///
    /// # Errors
    ///
    /// `Malformed` where the value is no closed number that large.
    pub fn less(&mut self, work: &TermBuilder<'s>, value: Value, by: u32) -> Result<Value, Wrong> {
        if by == 0 {
            return Ok(value);
        }
        let value = self.force(work, value)?;
        let layer = self.layer(work, value);
        match (layer.of, layer.rest) {
            (Some(of), None) => {
                let words = natural::difference(&layer.closed, &[by]).ok_or(Wrong::malformed())?;
                self.number(of, &words)
            }
            _ => Err(Wrong::malformed()),
        }
    }

    /// A layer as a value again.
    fn rebuilt(&mut self, layer: &Layer, of: Rigid) -> Result<Value, Wrong> {
        match layer.rest {
            None => self.number(of, &layer.closed),
            Some(rest) => self.more(of, &layer.closed, rest),
        }
    }

    /// Which constructor of a `type` stated to be `Natural` a value is
    /// written with, and the type.
    fn natural_constructor(
        &mut self,
        work: &TermBuilder<'s>,
        node: crate::value::ConstructedNode,
    ) -> Option<(NaturalForm, Rigid)> {
        let former = self.former_mention(work, node.mention())?;
        if self.known(work, former.global()) != Some(Known::Natural) {
            return None;
        }
        Some((
            NaturalForm::of_number(node.number())?,
            self.rigid_member(former),
        ))
    }

    /// A value whose head is opened, read as a number one layer deep. A
    /// value that is no number is zero more than itself. O(the words of
    /// its closed part).
    pub fn layer(&mut self, work: &TermBuilder<'s>, value: Value) -> Layer {
        let other = Layer {
            closed: Vec::new(),
            rest: Some(value),
            of: None,
        };
        match value.as_it_stands() {
            ValueForm::Literal(literal) => match self.region[literal] {
                LiteralNode::Natural { of, magnitude } => Layer {
                    closed: self.region.words(magnitude).to_vec(),
                    rest: None,
                    of: Some(of),
                },
                LiteralNode::Offset { of, by, rest } => Layer {
                    closed: self.region.words(by).to_vec(),
                    rest: Some(rest),
                    of: Some(of),
                },
                LiteralNode::Word { .. } | LiteralNode::List { .. } => other,
            },
            ValueForm::Constructed(constructed) => {
                let node = self.region[constructed];
                match self.natural_constructor(work, node) {
                    Some((NaturalForm::Zero, of)) => Layer {
                        closed: Vec::new(),
                        rest: None,
                        of: Some(of),
                    },
                    Some((NaturalForm::Successor, of)) => {
                        let fields = node.fields();
                        let field = (fields.count == 1)
                            .then(|| self.region.argument(fields, 0))
                            .flatten();
                        match field {
                            Some(rest) => Layer {
                                closed: vec![1],
                                rest: Some(rest),
                                of: Some(of),
                            },
                            None => other,
                        }
                    }
                    None => other,
                }
            }
            ValueForm::Sort(..)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Neutral(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Rigid(_) => other,
        }
    }

    /// The constructor a literal stands for, by its number, with its
    /// fields: none for a value that is no number and no list. O(the
    /// words of the number), O(1) for a list.
    ///
    /// # Errors
    ///
    /// `Bound` where the number one less cannot be held (`magnitude`).
    pub(crate) fn constructor_parts(
        &mut self,
        value: Value,
    ) -> Result<Option<(ConstructorNumber, Arguments)>, Wrong> {
        let ValueForm::Literal(literal) = value.as_it_stands() else {
            return Ok(None);
        };
        match self.region[literal] {
            LiteralNode::Natural { of, magnitude } => {
                let words = self.region.words(magnitude);
                if words.is_empty() {
                    return Ok(Some((NaturalForm::Zero.number(), Arguments::NONE)));
                }
                let before = natural::difference(&words, &[1]).expect("above zero");
                let before = self.number(of, &before)?;
                Ok(Some((
                    NaturalForm::Successor.number(),
                    self.run_of(&[before]),
                )))
            }
            LiteralNode::Offset { of, by, rest } => {
                let words = self.region.words(by);
                let before = natural::difference(&words, &[1]).expect("above zero");
                let before = self.more(of, &before, rest)?;
                Ok(Some((
                    NaturalForm::Successor.number(),
                    self.run_of(&[before]),
                )))
            }
            LiteralNode::List {
                of,
                items: ListItems::Repeated { item, count },
            } => {
                // One copy, and the rest: the item once fewer times.
                let words = self.region.words(count);
                let fewer = natural::difference(&words, &[1]).expect("above zero");
                let items = if fewer.is_empty() {
                    ListItems::Each(Arguments::NONE)
                } else {
                    let count = self.magnitude(&fewer)?;
                    ListItems::Repeated { item, count }
                };
                let rest = self.region.nodes.literal(LiteralNode::List { of, items });
                Ok(Some((
                    ListForm::Prepend.number(),
                    self.run_of(&[item, rest]),
                )))
            }
            LiteralNode::List {
                of,
                items: ListItems::Each(items),
            } => {
                if items.count == 0 {
                    return Ok(Some((ListForm::Nil.number(), Arguments::NONE)));
                }
                let Some(first) = self.region.argument(items, 0) else {
                    return Ok(None);
                };
                let rest = self.region.nodes.literal(LiteralNode::List {
                    of,
                    items: ListItems::Each(items.skipping(1).ok_or(Wrong::malformed())?),
                });
                Ok(Some((
                    ListForm::Prepend.number(),
                    self.run_of(&[first, rest]),
                )))
            }
            LiteralNode::Word { .. } => Ok(None),
        }
    }

    /// A literal as the value written with the constructor it stands
    /// for; any other value as it is.
    pub fn constructor_form(
        &mut self,
        work: &TermBuilder<'s>,
        value: Value,
    ) -> Result<Value, Wrong> {
        let ValueForm::Literal(literal) = value.as_it_stands() else {
            return Ok(value);
        };
        let of = match self.region[literal] {
            LiteralNode::Natural { of, .. }
            | LiteralNode::Offset { of, .. }
            | LiteralNode::List { of, .. } => of,
            LiteralNode::Word { .. } => return Ok(value),
        };
        let Some((number, fields)) = self.constructor_parts(value)? else {
            return Ok(value);
        };
        // The arguments of a constructor begin with the parameters of
        // its type.
        let parameters = self.region[of].given();
        let arguments = if parameters.count == 0 {
            fields
        } else if fields.count == 0 {
            parameters
        } else {
            let mut values = Vec::with_capacity((parameters.count + fields.count) as usize);
            for run in [parameters, fields] {
                for value in self.region.arguments(run) {
                    values.push(value.ok_or(Wrong::malformed())?);
                }
            }
            self.run_of(&values)
        };
        self.constructed(work, self.region[of], number, arguments)
    }

    /// Whether a neutral is a call, with every argument, of a function
    /// the rules compute. O(1).
    pub fn computed_call(&mut self, work: &TermBuilder<'s>, neutral: Neutral) -> Option<Call> {
        if !self.computing {
            return None;
        }
        let node = self.region[neutral];
        let arguments = node.elimination.and_then(Elimination::arguments)?;
        let (global, function) = match (node.head, node.of) {
            (Head::Definition(mention), Some(of)) => {
                let below = self.region[of];
                if below.of.is_some() || below.elimination.is_some() {
                    return None;
                }
                (mention.global(), Some(of))
            }
            (Head::Member(rigid), None) => {
                let rigid = self.region[rigid];
                if rigid.arguments.is_some() {
                    return None;
                }
                (rigid.global(), None)
            }
            _ => return None,
        };
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "an identity test: a known name but an operation and a number of a type is no computed call"
        )]
        let (computed, system) = match self.known(work, global)? {
            Known::Operation { operation, of } => (Computed::Operation(operation), of),
            Known::NumberOf { number, of } => (Computed::NumberOf(number), of),
            _ => return None,
        };
        let (first, operands) = match computed {
            // Only the `Natural` is computed in binary.
            Computed::Operation(operation) => {
                let natural = self.companion(work, global, system).ok()?;
                if self.known(work, natural) != Some(Known::Natural) {
                    return None;
                }
                computed_operands(operation)?
            }
            Computed::NumberOf(_) => (arguments.count.checked_sub(1)?, 1),
        };
        (arguments.count == first + operands).then_some(Call {
            computed,
            system,
            function,
            global,
            arguments,
            first,
            operands,
        })
    }

    /// The member of the number system a call computed in binary is of.
    #[inline]
    pub fn call_system(&mut self, work: &TermBuilder<'s>, call: &Call) -> Result<Global, Wrong> {
        self.companion(work, call.global, call.system)
    }

    /// The argument of a call at an operand.
    /// An argument of a call, a number or not, by its place.
    /// How many arguments a call is given.
    #[inline]
    pub fn arguments_given(call: &Call) -> u32 {
        call.arguments.count
    }

    #[inline]
    pub fn argument_of(&self, call: &Call, position: u32) -> Result<Value, Wrong> {
        self.region
            .argument(call.arguments, position)
            .ok_or(Wrong::malformed())
    }

    #[inline]
    pub fn operand(&self, call: &Call, position: u32) -> Result<Value, Wrong> {
        self.region
            .argument(call.arguments, call.first + position)
            .ok_or(Wrong::malformed())
    }

    /// Keeps an operand, opened, in its slot, under the closed part the
    /// slot holds already, and gives what is still to open: the value a
    /// number is more than. A tower of `.Successor` and of sums over one
    /// value comes out as one closed part over it. O(the words of the
    /// closed part) a layer.
    ///
    /// Its second slot (`Operands::held`) keeps what it is more than as
    /// the call or a constructor held it: the operand as written, or the
    /// field a layer read, never the value opening gave.
    pub(crate) fn operand_opened(
        &mut self,
        work: &TermBuilder<'s>,
        slots: Operands,
        written: Value,
        value: Value,
    ) -> Result<Option<Value>, Wrong> {
        let Operands { run, slot, held } = slots;
        if self.region.argument(run, held).is_none() {
            self.region.give(run, held, written);
        }
        let above = match self.region.argument(run, slot).map(Value::as_it_stands) {
            Some(ValueForm::Literal(literal)) => self.region[literal]
                .offset()
                .map(|(of, by, _)| (of, self.region.words(by).to_vec())),
            _ => None,
        };
        let layer = self.layer(work, value);
        let (kept, under) = match (above, layer.of) {
            (None, None) => (value, None),
            (Some((of, by)), None) => (self.more(of, &by, value)?, None),
            (above, Some(of)) => {
                let (of, by) = above.unwrap_or((of, Vec::new()));
                let closed = natural::sum(&by, &layer.closed);
                match layer.rest {
                    None => (self.number(of, &closed)?, None),
                    Some(rest) if closed.is_empty() => (rest, Some(rest)),
                    Some(rest) => {
                        let by = self.magnitude(&closed)?;
                        let kept = self
                            .region
                            .nodes
                            .literal(LiteralNode::Offset { of, by, rest });
                        (kept, Some(rest))
                    }
                }
            }
        };
        if let Some(rest) = under {
            self.region.give(run, held, rest);
        }
        self.region.give(run, slot, kept);
        Ok(under)
    }

    /// The slots of the operands of a call computed in binary: each
    /// opened, and after them what each is more than as it was held. The
    /// collection reads the run whole (`Pending::Operand`).
    #[inline]
    pub(crate) fn operand_slots(&mut self, call: &Call) -> Arguments {
        self.region.nodes.reserve(2 * call.operands as usize)
    }

    /// The two slots of an operand in a run `operand_slots` made.
    #[inline]
    pub(crate) fn operand_at(call: &Call, opened: Arguments, position: u32) -> Operands {
        Operands {
            run: opened,
            slot: position,
            held: call.operands + position,
        }
    }

    /// How many operands a call needs opened before it is computed.
    #[inline]
    pub(crate) fn operands_read(call: &Call) -> u32 {
        call.operands
    }

    /// The operand opened at a place of the order the operands open in:
    /// first the one every equation of the function takes apart
    /// (`taken_apart`), then the others in their order.
    #[inline]
    pub(crate) fn opened_at(call: &Call, place: u32) -> u32 {
        let first = taken_apart(call.computed);
        match place {
            0 => first,
            place if place <= first => place - 1,
            place => place,
        }
    }

    /// Whether a call waits on the operand every equation of its function
    /// takes apart, opened in `opened` where it was opened first: that
    /// operand is a value that waits, with no closed part, so no equation
    /// of the table above steps, whatever the other operands are, and
    /// `operate` gives nothing. The definition then waits on it too, as
    /// its equations hold of variables, so the call is opened by its
    /// definition and the other operands are not opened: `sum(x, y)`
    /// with `x` waiting opens nothing of `y`, and a product of a value
    /// that waits by a closed `c` costs a step, not `c`. O(1).
    pub(crate) fn waits_on_taken_apart(
        &mut self,
        work: &TermBuilder<'s>,
        call: &Call,
        opened: Arguments,
    ) -> bool {
        if !matches!(call.computed, Computed::Operation(_)) {
            return false;
        }
        let at = Self::operand_at(call, opened, taken_apart(call.computed));
        let Some(value) = self.region.argument(at.run, at.slot) else {
            return false;
        };
        let layer = self.layer(work, value);
        layer.closed.is_empty() && layer.rest.is_some()
    }

    /// Whether the equations of a call that `operate` did not step, its
    /// operands opened in `opened`, take apart a closed operand a unit at
    /// a time, each unit a call on one fewer under an operation that
    /// waits on another operand: then the call waits whole on that
    /// operand. Opened by its definition, it would be the operation over
    /// the call on one fewer, which waits on the same operand: every
    /// reading that opened the operand would take the next unit, and the
    /// closed one would cost its value in steps. Whole, it is computed in
    /// one step wherever the operand opens (`luminus_rules_conversion`,
    /// `operands.rs`), and is read as a number by its role
    /// (`polynomials.rs`).
    ///
    /// Of the table above only the product has such an equation: `f(S a,
    /// b) = sum(b, f(a, b))`. So `product(c, x)`, `c` closed and above
    /// zero and `x` a value that waits with no closed part, waits whole
    /// on `x`, and as a number it is `c` times the atom `x`
    /// (`language/theory.md`, Arithmetic). Where `x` has a closed part
    /// the sum steps; where the first is a closed part more than a value
    /// that waits, the definition goes on to a sum the reader of numbers
    /// reads further than the product whole. Every other equation takes
    /// apart a unit and then waits, or steps: its definition goes on.
    ///
    /// The units are taken again only where a rule opens `x` and
    /// evaluation does not: `x` a neutral whose head is no variable and
    /// no unknown, as the size of a layout the rules compute. A variable
    /// or an unknown, at its head or alone, no rule opens
    /// (`luminus_rules_conversion`, `spine.rs`), and evaluation reads it
    /// in each refinement: there the definition goes on.
    /// O(the words of the operands).
    pub(crate) fn waits_past_a_unit(
        &mut self,
        work: &TermBuilder<'s>,
        call: &Call,
        opened: Arguments,
    ) -> bool {
        if !matches!(
            call.computed,
            Computed::Operation(Operation::Product { .. })
        ) {
            return false;
        }
        let layer_at = |state: &mut Self, position: u32| {
            let at = Self::operand_at(call, opened, position);
            state
                .region
                .argument(at.run, at.slot)
                .map(|value| state.layer(work, value))
        };
        let closed =
            layer_at(self, 0).is_some_and(|layer| layer.rest.is_none() && layer.is_positive());
        closed
            && layer_at(self, 1).is_some_and(|layer| {
                layer.closed.is_empty()
                    && layer.rest.is_some_and(|rest| {
                        rest.as_it_stands().neutral().is_some_and(|neutral| {
                            let head = self.region[neutral].head;
                            head.local().is_none() && head.unknown().is_none()
                        })
                    })
            })
    }

    /// The same function called on other numbers.
    fn called(&mut self, call: &Call, values: &[Value]) -> Result<Value, Wrong> {
        let function = call.function.ok_or(Wrong::malformed())?;
        let arguments = self.run_of(values);
        Ok(self.region.nodes.neutral(
            self.region[function].head,
            Some(function),
            Some(Elimination::Apply(arguments)),
        ))
    }

    /// One step of a call of a function the rules compute, its operands
    /// opened in `opened`: what the call is, or none where the
    /// equations of the function say nothing of these operands and its
    /// definition goes on.
    ///
    /// # Errors
    ///
    /// `Bound` where a power of two would not fit the bytes of the
    /// check.
    pub(crate) fn operate(
        &mut self,
        work: &TermBuilder<'s>,
        call: &Call,
        opened: Arguments,
    ) -> Result<Option<Value>, Wrong> {
        let mut layers = Vec::with_capacity(opened.count as usize);
        for position in 0..Self::operands_read(call) {
            let value = self
                .region
                .argument(opened, position)
                .ok_or(Wrong::malformed())?;
            if let (
                Computed::NumberOf(NumberOf::Natural { .. } | NumberOf::Integer { .. }),
                ValueForm::Literal(word),
            ) = (call.computed, value.as_it_stands())
            {
                return self.number_of_word(work, call, word);
            }
            if call.computed == Computed::NumberOf(NumberOf::Bits) {
                // The bits of a float literal; any other float waits.
                return Ok(match self.float_bits(work, value) {
                    Some(bits) => {
                        let natural = self.companion(work, call.global, call.system)?;
                        let of = self.bare(natural)?;
                        Some(self.number(of, &bits)?)
                    }
                    None => None,
                });
            }
            layers.push(self.layer(work, value));
        }
        let (Computed::Operation(operation), natural) = (call.computed, call.system) else {
            return Ok(None);
        };
        let of = match layers.iter().find_map(|layer| layer.of) {
            Some(of) => of,
            None => {
                let natural = self.companion(work, call.global, natural)?;
                self.bare(natural)?
            }
        };
        Ok(match operation {
            Operation::Sum => {
                // The sum goes down on its first operand alone; the
                // second is opened so that a number under the sum is
                // one node with it.
                let first = &layers[0];
                let second = self.region.argument(opened, 1).ok_or(Wrong::malformed())?;
                match first.rest {
                    None => Some(self.more(of, &first.closed, second)?),
                    Some(_) if first.closed.is_empty() => None,
                    Some(rest) => {
                        let inner = self.called(call, &[rest, second])?;
                        Some(self.more(of, &first.closed, inner)?)
                    }
                }
            }
            Operation::Difference
            | Operation::LessOrEqual { .. }
            | Operation::SignedDifference { .. } => {
                let dropped = self.drop_common(&mut layers);
                let (left, right) = (
                    self.as_held(call, opened, 0, &layers[0]),
                    self.as_held(call, opened, 1, &layers[1]),
                );
                let (left, right) = (&left, &right);
                match operation {
                    Operation::Difference if right.is_zero() => Some(self.rebuilt(left, of)?),
                    Operation::Difference if left.is_zero() && right.is_positive() => {
                        Some(self.number(of, &[])?)
                    }
                    Operation::LessOrEqual { unit, .. } if left.is_zero() => {
                        let unit = self.companion(work, call.global, unit)?;
                        Some(Value::rigid(self.bare(unit)?))
                    }
                    Operation::LessOrEqual { empty, .. }
                        if right.is_zero() && left.is_positive() =>
                    {
                        let empty = self.companion(work, call.global, empty)?;
                        Some(Value::rigid(self.bare(empty)?))
                    }
                    Operation::SignedDifference { integer } if right.is_zero() => {
                        let value = self.rebuilt(left, of)?;
                        Some(self.signed(work, call, integer, IntegerForm::NonNegative, value)?)
                    }
                    Operation::SignedDifference { integer }
                        if left.is_zero() && right.is_positive() =>
                    {
                        let before = Layer {
                            closed: natural::difference(&right.closed, &[1]).expect("above zero"),
                            rest: right.rest,
                            of: None,
                        };
                        let value = self.rebuilt(&before, of)?;
                        Some(self.signed(work, call, integer, IntegerForm::Negative, value)?)
                    }
                    _ if dropped => {
                        // The call again, on what each is more than as it
                        // was held: the definition peels the closed part
                        // a constructor at a time and calls itself on the
                        // fields its `match` binds, and its body then
                        // waits on those.
                        let (left, right) = (self.rebuilt(left, of)?, self.rebuilt(right, of)?);
                        Some(self.called(call, &[left, right])?)
                    }
                    Operation::Sum
                    | Operation::Difference
                    | Operation::SignedDifference { .. }
                    | Operation::Negation
                    | Operation::Product { .. }
                    | Operation::Half
                    | Operation::Quotient
                    | Operation::Remainder
                    | Operation::FlooredQuotient
                    | Operation::Modulo
                    | Operation::Minimum
                    | Operation::Maximum
                    | Operation::Inverse
                    | Operation::PowerOfTwo { .. }
                    | Operation::QuotientCount
                    | Operation::RemainderCount
                    | Operation::LessOrEqual { .. }
                    | Operation::Less => None,
                }
            }
            Operation::Half => {
                let layer = &layers[0];
                let half = natural::shifted_right(&layer.closed, 1);
                match layer.rest {
                    None => Some(self.number(of, &half)?),
                    Some(_) if half.is_empty() => None,
                    Some(rest) => {
                        let odd = layer.closed[0] & 1;
                        let left = self.more(of, &[odd][..odd as usize], rest)?;
                        let inner = self.called(call, &[left])?;
                        Some(self.more(of, &half, inner)?)
                    }
                }
            }
            Operation::Product { .. } => {
                let (left, right) = (&layers[0], &layers[1]);
                if left.is_zero() {
                    Some(self.number(of, &[])?)
                } else if left.rest.is_none() && right.rest.is_none() {
                    Some(self.number(of, &natural::product(&left.closed, &right.closed))?)
                } else if right.rest.is_none() && !left.closed.is_empty() {
                    // `f(S a, b) = sum(b, f(a, b))` a unit of `i` at a
                    // time, over a closed `b`: `i * b` more than the
                    // product of what the first is more than.
                    let rest = self
                        .as_held(call, opened, 0, left)
                        .rest
                        .ok_or(Wrong::malformed())?;
                    let factor = self.number(of, &right.closed)?;
                    let inner = self.called(call, &[rest, factor])?;
                    Some(self.more(of, &natural::product(&left.closed, &right.closed), inner)?)
                } else {
                    None
                }
            }
            Operation::PowerOfTwo { .. } => {
                let layer = &layers[0];
                if layer.rest.is_some() {
                    return Ok(None);
                }
                // A power the bytes of the check cannot hold is refused.
                let exponent = natural::to_word(&layer.closed)
                    .filter(|exponent| exponent / 8 < self.bounds.space() as u64)
                    .ok_or(Wrong::Bound(crate::limits::Budget::Space))?;
                Some(self.number(of, &natural::shifted_left(&[1], exponent))?)
            }
            Operation::QuotientCount | Operation::RemainderCount => {
                self.counted(call, opened, &layers, of)?
            }
            Operation::Negation
            | Operation::Quotient
            | Operation::Remainder
            | Operation::FlooredQuotient
            | Operation::Modulo
            | Operation::Minimum
            | Operation::Maximum
            | Operation::Inverse
            | Operation::Less => None,
        })
    }

    /// A count of a division (the table at the top of the module), `(a,
    /// d, q, u)` or `(a, d, u)`, its equations taken on the closed parts
    /// of its operands at once: the units of `a` against a closed
    /// countdown, with `d` closed or where the countdown does not reach
    /// zero; one turn where it does and `d` is not closed, the count
    /// starting again at `d`; and against a countdown `k + y`, the lesser
    /// of the closed parts dropped from `a` and from it. What `a` is more
    /// than is counted by the same function again, whose definition waits
    /// on it, and so does `d` read where the countdown starts again at it.
    /// None where neither `a` nor the countdown has a closed part to take.
    /// O(the words of the operands).
    fn counted(
        &mut self,
        call: &Call,
        opened: Arguments,
        layers: &[Layer],
        of: Rigid,
    ) -> Result<Option<Value>, Wrong> {
        let quotient = layers.len() == 4;
        let last = layers.len() as u32 - 1;
        let (a, d, u) = (&layers[0], &layers[1], &layers[last as usize]);
        if a.closed.is_empty() && a.rest.is_some() {
            return Ok(None);
        }
        let held = |state: &Self, position: u32| {
            state.as_held(call, opened, position, &layers[position as usize])
        };
        // The units of `a` taken, the quotients counted, and where the
        // countdown stands after them.
        let (taken, counted, at) = match u.rest {
            None => match (d.rest, natural::compare(&a.closed, &u.closed)) {
                (_, std::cmp::Ordering::Less | std::cmp::Ordering::Equal) => {
                    let left = natural::difference(&u.closed, &a.closed).expect("at most");
                    (a.closed.clone(), Vec::new(), self.number(of, &left)?)
                }
                (None, std::cmp::Ordering::Greater) => {
                    let divisor = natural::sum(&d.closed, &[1]);
                    let after = natural::difference(&a.closed, &natural::sum(&u.closed, &[1]))
                        .expect("above");
                    let (turns, remainder) = natural::quotient_and_remainder(&after, &divisor);
                    let left = natural::difference(&d.closed, &remainder).expect("below");
                    (
                        a.closed.clone(),
                        natural::sum(&turns, &[1]),
                        self.number(of, &left)?,
                    )
                }
                (Some(_), std::cmp::Ordering::Greater) => {
                    let start = held(self, 1);
                    (
                        natural::sum(&u.closed, &[1]),
                        vec![1],
                        self.rebuilt(&start, of)?,
                    )
                }
            },
            Some(_) => {
                let lesser = match natural::compare(&a.closed, &u.closed) {
                    std::cmp::Ordering::Greater => u.closed.clone(),
                    std::cmp::Ordering::Less | std::cmp::Ordering::Equal => a.closed.clone(),
                };
                if lesser.is_empty() {
                    return Ok(None);
                }
                let countdown = held(self, last);
                let left = Layer {
                    closed: natural::difference(&u.closed, &lesser).expect("the lesser"),
                    rest: countdown.rest,
                    of: countdown.of,
                };
                (lesser, Vec::new(), self.rebuilt(&left, of)?)
            }
        };
        let quotients = quotient.then(|| held(self, 2));
        let quotients = match quotients {
            Some(layer) => Some(self.rebuilt(
                &Layer {
                    closed: natural::sum(&layer.closed, &counted),
                    rest: layer.rest,
                    of: layer.of,
                },
                of,
            )?),
            None => None,
        };
        let dividend = held(self, 0);
        let dividend = Layer {
            closed: natural::difference(&dividend.closed, &taken).expect("taken from it"),
            rest: dividend.rest,
            of: dividend.of,
        };
        if dividend.is_zero() {
            return Ok(Some(quotients.unwrap_or(at)));
        }
        let dividend = self.rebuilt(&dividend, of)?;
        let start = self.rebuilt(&held(self, 1), of)?;
        let operands: Vec<Value> = std::iter::once(dividend)
            .chain(std::iter::once(start))
            .chain(quotients)
            .chain(std::iter::once(at))
            .collect();
        Ok(Some(self.called(call, &operands)?))
    }

    /// A layer of an operand with what it is more than as the call or a
    /// constructor held it (`operand_opened`), never as opening gave it:
    /// an answer built on it holds what the definition's holds, the
    /// operand as written or the field its `match` binds. Built on the
    /// value opened, a call there would wait on another value than the
    /// definition's, and a rule on it would be read by one and not by the
    /// other; and an answer that is the operand would pass over the call
    /// the operand is, `i + 0` of `truncated_difference(i + 0, 0)`, which
    /// the reading of numbers reads, to the `match` it waits as. O(the
    /// words of the closed part).
    fn as_held(&self, call: &Call, opened: Arguments, position: u32, layer: &Layer) -> Layer {
        Layer {
            closed: layer.closed.clone(),
            rest: layer.rest.and_then(|_| {
                let at = Self::operand_at(call, opened, position);
                self.region.argument(at.run, at.held)
            }),
            of: layer.of,
        }
    }

    /// Drops from two layers the lesser of their closed parts, and says
    /// whether anything was dropped.
    fn drop_common(&self, layers: &mut [Layer]) -> bool {
        let lesser = match natural::compare(&layers[0].closed, &layers[1].closed) {
            std::cmp::Ordering::Greater => layers[1].closed.clone(),
            std::cmp::Ordering::Less | std::cmp::Ordering::Equal => layers[0].closed.clone(),
        };
        for layer in layers.iter_mut() {
            layer.closed = natural::difference(&layer.closed, &lesser).expect("the lesser");
        }
        !lesser.is_empty()
    }

    /// The constructor of that number of an `Integer`, over a number.
    fn signed(
        &mut self,
        work: &TermBuilder<'s>,
        call: &Call,
        integer: Target,
        constructor: IntegerForm,
        value: Value,
    ) -> Result<Value, Wrong> {
        let integer = self.companion(work, call.global, integer)?;
        let of = self.bare(integer)?;
        let arguments = self.run_of(&[value]);
        self.constructed(work, self.region[of], constructor.number(), arguments)
    }

    /// The number of a literal of a fixed type: its magnitude, and for
    /// `integer` the constructor its sign asks.
    fn number_of_word(
        &mut self,
        work: &TermBuilder<'s>,
        call: &Call,
        word: Literal,
    ) -> Result<Option<Value>, Wrong> {
        let Some((_, negative, magnitude)) = self.region[word].word() else {
            return Ok(None);
        };
        let words = self.region.words(magnitude).to_vec();
        match call.computed {
            Computed::NumberOf(NumberOf::Natural { .. }) => {
                if negative {
                    return Err(Wrong::malformed());
                }
                let natural = self.companion(work, call.global, call.system)?;
                let of = self.bare(natural)?;
                Ok(Some(self.number(of, &words)?))
            }
            Computed::NumberOf(NumberOf::Integer { .. }) => {
                let integer = call.system;
                let former = self.companion(work, call.global, integer)?;
                let Some(Known::Integer { natural }) = self.known(work, former) else {
                    return Err(Wrong::malformed());
                };
                let natural = self.companion(work, former, natural)?;
                let of = self.bare(natural)?;
                let (constructor, field) =
                    integer_spelling(negative, &words).ok_or(Wrong::malformed())?;
                let value = self.number(of, &field)?;
                Ok(Some(self.signed(
                    work,
                    call,
                    integer,
                    constructor,
                    value,
                )?))
            }
            Computed::Operation(_) | Computed::NumberOf(_) => Ok(None),
        }
    }
}

/// How an integer is written with the constructors of the `Integer`:
/// its constructor, and the magnitude of its field. None
/// for zero below zero, which no integer is. O(the words).
#[must_use]
pub fn integer_spelling(negative: bool, words: &[u32]) -> Option<(IntegerForm, Vec<u32>)> {
    if negative {
        Some((IntegerForm::Negative, natural::difference(words, &[1])?))
    } else {
        Some((IntegerForm::NonNegative, words.to_vec()))
    }
}

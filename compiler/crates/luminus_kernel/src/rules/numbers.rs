//! Numbers in binary (`language/values.md`, Literals): what a closed
//! `Natural`, an integer of a fixed type and a list are as values, how
//! each is read as the constructor it stands for, and the functions of
//! the library that are computed in one step on closed numbers.
//!
//! **What is trusted.** `Natural` is a `type` of the library with `.Zero`
//! and `.Successor`, and its functions are definitions by recursion on
//! those. The kernel holds a closed number in binary and computes a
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
//! the lesser of `j` and `k` from both. A value `k + x` is one node, so
//! none of this costs `k`.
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
//! closed as it stands, is one node of `e` and `n` (`repeated`), never
//! `n` items (with `n` a key it is a value evaluation does not open,
//! which a copy closes and a rule that compares opens to `replicate`,
//! `evaluate.rs`, `array_at`): it
//! is read as `.Prepend` of `e` and of the same list one fewer time, so
//! a `match` unfolds one copy at a time, and two repeats of one count are
//! equal where their items are (`convert.rs`). Where nothing runs it is
//! the call `replicate(n, e)` of the library, kept as a call, whose
//! `length` the elaborator brings one step to a number
//! (`luminus_elaborator`, `contents.rs`). So `[0; 100000]` costs the
//! checker what `[0; 4]` does.
//!
//! Time: each step costs the words of its numbers, O(n), but a product,
//! a quotient and a remainder, O(n·m) (`luminus_structures::natural`).
//! Reading a literal as a constructor is O(n) for the number before it
//! and O(1) for a list. Space: the result.

use crate::rules::enumerations::IntegerForm;
use luminus_structures::natural;
use luminus_terms::Unknown;
use luminus_terms::{Declaration, Form, Known, NumberOf, Operation, Read, Target};

use crate::rules::check::Check;
use crate::rules::evaluate::State;
use crate::rules::run::{Part, Refusal, Wrong};
use crate::rules::typed::Work;
use crate::rules::typed::{Expected, Fresh, Typed};
use crate::rules::value::{
    Arguments, Elimination, Global, Head, Literal, LiteralNode, Magnitude, Neutral, Rigid,
    RigidNode, Value,
};

/// A value of a `Natural` read one layer deep: a closed part, and what
/// it is more than, where it is not closed.
pub(crate) struct Layer {
    /// The words of the closed part.
    pub(crate) closed: Vec<u32>,
    pub(crate) rest: Option<Value>,
    /// The `Natural` it is of, where the layer says.
    pub(crate) of: Option<Rigid>,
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
    slot: u32,
    held: u32,
}

/// What a function computed in binary is: an operation of the `Natural`
/// or the number of a literal (`Known::Operation`, `Known::NumberOf`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Computed {
    Operation(Operation),
    NumberOf(NumberOf),
}

/// The operands of an operation of the `Natural` computed in binary: the
/// first argument that is one, and how many are; none for an operation
/// the rules read and do not compute.
pub(crate) fn computed_operands(operation: Operation) -> Option<(u32, u32)> {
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

/// A call of a function the rules compute, as the machine met it.
#[derive(Clone, Copy)]
pub(crate) struct Call {
    pub(crate) computed: Computed,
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
    pub(crate) first: u32,
    pub(crate) operands: u32,
}

impl Call {
    /// Whether the function called is a definition, which answers in
    /// place of the computation where the shortcut is not taken.
    pub(crate) fn is_definition(&self) -> bool {
        self.function.is_some()
    }
}

impl<'s> State<'s> {
    /// The known name a member is stated to be. O(1).
    pub(crate) fn known(&self, work: &Work<'s>, global: Global) -> Option<Known> {
        match self.block_of(global) {
            None => work.known(global.member),
            Some(block) => {
                self.read_of(block, global, crate::rules::run::Part::Kind);
                block.known(global.member)
            }
        }
    }

    /// The member a known name names beside itself: `target` is written
    /// in the block of `of`.
    pub(crate) fn companion(
        &mut self,
        work: &Work<'s>,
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
    pub(crate) fn bare(&mut self, global: Global) -> Result<Rigid, Wrong> {
        let mention = self.by_rule(global)?;
        Ok(self.rigid_member(mention))
    }

    /// A definition alone as a value, mentioned by a rule (`by_rule`).
    pub(crate) fn defined(&mut self, global: Global) -> Result<Value, Wrong> {
        let head = Head::Definition(self.by_rule(global)?);
        Ok(self.region.neutral(head, None, None))
    }

    /// The constructor of that number of the type a rigid value is,
    /// over a run of arguments.
    pub(crate) fn constructed(
        &mut self,
        work: &Work<'s>,
        of: Rigid,
        number: usize,
        arguments: Arguments,
    ) -> Result<Value, Wrong> {
        let former = self.region.rigids[of.0];
        let mention = self
            .constructor_mention(work, former.mention, number)
            .ok_or(Wrong::Malformed)?;
        // A constructor of no binder is its mention alone, as a term
        // writes it: no call of it exists.
        Ok(self.region.rigid(RigidNode {
            mention,
            arguments: (arguments.count > 0).then_some(arguments),
        }))
    }

    /// A run of these values.
    pub(crate) fn run_of(&mut self, values: &[Value]) -> Arguments {
        let run = self.region.reserve(values.len());
        for (position, value) in values.iter().enumerate() {
            self.region.give(run.start + position as u32, *value);
        }
        run
    }

    /// The magnitude of a number written as words, refused where the
    /// bytes of the check cannot hold the number alone, or the table of
    /// words cannot (`Budget::Space`). An operation makes a number of any
    /// size in one step, past what the bound asked at the turns of the
    /// machine (`evaluate.rs`, `collect_at`) sees in time, so the number
    /// is asked where it is made; what it is asked of is the number
    /// alone, so no answer depends on when a collection runs.
    pub(crate) fn magnitude(&mut self, words: &[u32]) -> Result<Magnitude, Wrong> {
        if words.len().saturating_mul(size_of::<u32>()) > self.limits.space {
            return Err(Wrong::Bound(crate::Budget::Space));
        }
        self.region
            .magnitude(words)
            .ok_or(Wrong::Bound(crate::Budget::Space))
    }

    /// The closed number of these words, of a `Natural`.
    pub(crate) fn number(&mut self, of: Rigid, words: &[u32]) -> Result<Value, Wrong> {
        let magnitude = self.magnitude(words)?;
        Ok(self.region.literal(LiteralNode::Natural { of, magnitude }))
    }

    /// `words` more than a value: the value where that is zero. Where
    /// the value is itself a number, or a number more than another
    /// value, the two are one node: a value shared by two sums is then
    /// read once, and not once for each sum over it.
    pub(crate) fn more(&mut self, of: Rigid, words: &[u32], rest: Value) -> Result<Value, Wrong> {
        if words.is_empty() {
            return Ok(rest);
        }
        if let Value::Literal(literal) = rest {
            match self.region.literals[literal.0] {
                LiteralNode::Natural { magnitude, .. } => {
                    let total = natural::sum(words, &self.region.words(magnitude));
                    return self.number(of, &total);
                }
                LiteralNode::Offset { by, rest, .. } => {
                    let total = natural::sum(words, &self.region.words(by));
                    let by = self.magnitude(&total)?;
                    return Ok(self.region.literal(LiteralNode::Offset { of, by, rest }));
                }
                LiteralNode::Word { .. } | LiteralNode::List { .. } => {}
            }
        }
        let by = self.magnitude(words)?;
        Ok(self.region.literal(LiteralNode::Offset { of, by, rest }))
    }

    /// A closed `Natural` that many less: the number itself where
    /// nothing is taken from it.
    ///
    /// # Errors
    ///
    /// `Malformed` where the value is no closed number that large.
    pub(crate) fn less(&mut self, work: &Work<'s>, value: Value, by: u32) -> Result<Value, Wrong> {
        if by == 0 {
            return Ok(value);
        }
        let value = self.force(work, value)?;
        let layer = self.layer(work, value);
        match (layer.of, layer.rest) {
            (Some(of), None) => {
                let words = natural::difference(&layer.closed, &[by]).ok_or(Wrong::Malformed)?;
                self.number(of, &words)
            }
            _ => Err(Wrong::Malformed),
        }
    }

    /// A layer as a value again.
    fn rebuilt(&mut self, layer: &Layer, of: Rigid) -> Result<Value, Wrong> {
        match layer.rest {
            None => self.number(of, &layer.closed),
            Some(rest) => self.more(of, &layer.closed, rest),
        }
    }

    /// Which constructor of a `type` stated to be `Natural` a rigid
    /// value is written with, and the type.
    fn natural_constructor(&mut self, work: &Work<'s>, rigid: RigidNode) -> Option<(u32, Rigid)> {
        let Declaration::Constructor { number, .. } =
            self.declaration(work, rigid.global(), Part::Kind)?
        else {
            return None;
        };
        let former = self.former_mention(work, rigid.mention)?;
        if self.known(work, former.global()) != Some(Known::Natural) {
            return None;
        }
        Some((number, self.rigid_member(former)))
    }

    /// A value whose head is opened, read as a number one layer deep. A
    /// value that is no number is zero more than itself. O(the words of
    /// its closed part).
    pub(crate) fn layer(&mut self, work: &Work<'s>, value: Value) -> Layer {
        let other = Layer {
            closed: Vec::new(),
            rest: Some(value),
            of: None,
        };
        match value {
            Value::Literal(literal) => match self.region.literals[literal.0] {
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
            Value::Rigid(rigid) => {
                let node = self.region.rigids[rigid.0];
                match self.natural_constructor(work, node) {
                    Some((0, of)) => Layer {
                        closed: Vec::new(),
                        rest: None,
                        of: Some(of),
                    },
                    Some((_, of)) => {
                        let field = node
                            .arguments
                            .filter(|arguments| arguments.count == 1)
                            .and_then(|arguments| self.region.value(arguments.start));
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
            _ => other,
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
    ) -> Result<Option<(u32, Arguments)>, Wrong> {
        let Value::Literal(literal) = value else {
            return Ok(None);
        };
        match self.region.literals[literal.0] {
            LiteralNode::Natural { of, magnitude } => {
                let words = self.region.words(magnitude);
                if words.is_empty() {
                    return Ok(Some((0, Arguments::NONE)));
                }
                let before = natural::difference(&words, &[1]).expect("above zero");
                let before = self.number(of, &before)?;
                Ok(Some((1, self.run_of(&[before]))))
            }
            LiteralNode::Offset { of, by, rest } => {
                let words = self.region.words(by);
                let before = natural::difference(&words, &[1]).expect("above zero");
                let before = self.more(of, &before, rest)?;
                Ok(Some((1, self.run_of(&[before]))))
            }
            LiteralNode::List {
                of,
                items,
                repeated: Some(count),
            } => {
                // One copy, and the rest: the item once fewer times.
                let Some(first) = self.region.value(items.start) else {
                    return Ok(None);
                };
                let words = self.region.words(count);
                let fewer = natural::difference(&words, &[1]).expect("above zero");
                let rest = if fewer.is_empty() {
                    self.region.literal(LiteralNode::List {
                        of,
                        items: Arguments::NONE,
                        repeated: None,
                    })
                } else {
                    let fewer = self.magnitude(&fewer)?;
                    self.region.literal(LiteralNode::List {
                        of,
                        items,
                        repeated: Some(fewer),
                    })
                };
                Ok(Some((1, self.run_of(&[first, rest]))))
            }
            LiteralNode::List {
                of,
                items,
                repeated: None,
            } => {
                if items.count == 0 {
                    return Ok(Some((0, Arguments::NONE)));
                }
                let Some(first) = self.region.value(items.start) else {
                    return Ok(None);
                };
                let rest = self.region.literal(LiteralNode::List {
                    of,
                    items: Arguments {
                        start: items.start + 1,
                        count: items.count - 1,
                    },
                    repeated: None,
                });
                Ok(Some((1, self.run_of(&[first, rest]))))
            }
            LiteralNode::Word { .. } => Ok(None),
        }
    }

    /// A literal as the value written with the constructor it stands
    /// for; any other value as it is.
    pub(crate) fn constructor_form(
        &mut self,
        work: &Work<'s>,
        value: Value,
    ) -> Result<Value, Wrong> {
        let Value::Literal(literal) = value else {
            return Ok(value);
        };
        let of = match self.region.literals[literal.0] {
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
        let parameters = self.region.rigids[of.0]
            .arguments
            .unwrap_or(Arguments::NONE);
        let arguments = if parameters.count == 0 {
            fields
        } else if fields.count == 0 {
            parameters
        } else {
            let mut values = Vec::with_capacity((parameters.count + fields.count) as usize);
            for run in [parameters, fields] {
                for position in 0..run.count {
                    values.push(
                        self.region
                            .value(run.start + position)
                            .ok_or(Wrong::Malformed)?,
                    );
                }
            }
            self.run_of(&values)
        };
        self.constructed(work, of, number as usize, arguments)
    }

    /// Whether a neutral is a call, with every argument, of a function
    /// the rules compute. O(1).
    pub(crate) fn computed_call(&mut self, work: &Work<'s>, neutral: Neutral) -> Option<Call> {
        if !self.computing {
            return None;
        }
        let node = self.region.neutrals[neutral.0];
        let Some(Elimination::Apply(arguments)) = node.elimination else {
            return None;
        };
        let (global, function) = match (node.head, node.of) {
            (Head::Definition(mention), Some(of)) => {
                let below = self.region.neutrals[of.0];
                if below.of.is_some() || below.elimination.is_some() {
                    return None;
                }
                (mention.global(), Some(of))
            }
            (Head::Member(rigid), None) => {
                let rigid = self.region.rigids[rigid.0];
                if rigid.arguments.is_some() {
                    return None;
                }
                (rigid.global(), None)
            }
            _ => return None,
        };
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
    pub(crate) fn call_system(&mut self, work: &Work<'s>, call: &Call) -> Result<Global, Wrong> {
        self.companion(work, call.global, call.system)
    }

    /// The argument of a call at an operand.
    /// An argument of a call, a number or not, by its place.
    /// How many arguments a call is given.
    pub(crate) fn arguments_given(call: &Call) -> u32 {
        call.arguments.count
    }

    pub(crate) fn argument_of(&self, call: &Call, position: u32) -> Result<Value, Wrong> {
        self.region
            .value(call.arguments.start + position)
            .ok_or(Wrong::Malformed)
    }

    pub(crate) fn operand(&self, call: &Call, position: u32) -> Result<Value, Wrong> {
        self.region
            .value(call.arguments.start + call.first + position)
            .ok_or(Wrong::Malformed)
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
        work: &Work<'s>,
        slots: Operands,
        written: Value,
        value: Value,
    ) -> Result<Option<Value>, Wrong> {
        let Operands { slot, held } = slots;
        if self.region.value(held).is_none() {
            self.region.give(held, written);
        }
        let above = match self.region.value(slot) {
            Some(Value::Literal(literal)) => match self.region.literals[literal.0] {
                LiteralNode::Offset { of, by, .. } => Some((of, self.region.words(by).to_vec())),
                _ => None,
            },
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
                        let kept = self.region.literal(LiteralNode::Offset { of, by, rest });
                        (kept, Some(rest))
                    }
                }
            }
        };
        if let Some(rest) = under {
            self.region.give(held, rest);
        }
        self.region.give(slot, kept);
        Ok(under)
    }

    /// The slots of the operands of a call computed in binary: each
    /// opened, and after them what each is more than as it was held. The
    /// collection reads the run whole (`Pending::Operand`).
    pub(crate) fn operand_slots(&mut self, call: &Call) -> Arguments {
        self.region.reserve(2 * call.operands as usize)
    }

    /// The two slots of an operand in a run `operand_slots` made.
    pub(crate) fn operand_at(call: &Call, opened: Arguments, position: u32) -> Operands {
        Operands {
            slot: opened.start + position,
            held: opened.start + call.operands + position,
        }
    }

    /// How many operands a call needs opened before it is computed.
    pub(crate) fn operands_read(call: &Call) -> u32 {
        call.operands
    }

    /// The same function called on other numbers.
    fn called(&mut self, call: &Call, values: &[Value]) -> Result<Value, Wrong> {
        let function = call.function.ok_or(Wrong::Malformed)?;
        let arguments = self.run_of(values);
        Ok(self.region.neutral(
            self.region.neutrals[function.0].head,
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
        work: &Work<'s>,
        call: &Call,
        opened: Arguments,
    ) -> Result<Option<Value>, Wrong> {
        let mut layers = Vec::with_capacity(opened.count as usize);
        for position in 0..Self::operands_read(call) {
            let value = self
                .region
                .value(opened.start + position)
                .ok_or(Wrong::Malformed)?;
            if let (
                Computed::NumberOf(NumberOf::Natural { .. } | NumberOf::Integer { .. }),
                Value::Literal(word),
            ) = (call.computed, value)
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
                let second = self
                    .region
                    .value(opened.start + 1)
                    .ok_or(Wrong::Malformed)?;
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
                let (left, right) = (&layers[0], &layers[1]);
                match operation {
                    Operation::Difference if right.is_zero() => Some(self.rebuilt(left, of)?),
                    Operation::Difference if left.is_zero() && right.is_positive() => {
                        Some(self.number(of, &[])?)
                    }
                    Operation::LessOrEqual { unit, .. } if left.is_zero() => {
                        let unit = self.companion(work, call.global, unit)?;
                        Some(Value::Rigid(self.bare(unit)?))
                    }
                    Operation::LessOrEqual { empty, .. }
                        if right.is_zero() && left.is_positive() =>
                    {
                        let empty = self.companion(work, call.global, empty)?;
                        Some(Value::Rigid(self.bare(empty)?))
                    }
                    Operation::SignedDifference { integer } if right.is_zero() => {
                        let value = self.rebuilt(left, of)?;
                        Some(self.signed(work, call, integer, 0, value)?)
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
                        Some(self.signed(work, call, integer, 1, value)?)
                    }
                    _ if dropped => {
                        // The call again, on what each is more than as it
                        // was held: the definition peels the closed part
                        // a constructor at a time and calls itself on the
                        // fields its `match` binds, never on what opening
                        // gave, and its body then waits on those. Built on
                        // the values opened, the call would wait on
                        // another value than the definition's, and a rule
                        // on a call there would be read by one and not by
                        // the other.
                        let held = |state: &Self, position: u32, layer: &Layer| Layer {
                            closed: layer.closed.clone(),
                            rest: layer.rest.and_then(|_| {
                                state
                                    .region
                                    .value(Self::operand_at(call, opened, position).held)
                            }),
                            of: layer.of,
                        };
                        let (left, right) = (held(self, 0, left), held(self, 1, right));
                        let (left, right) = (self.rebuilt(&left, of)?, self.rebuilt(&right, of)?);
                        Some(self.called(call, &[left, right])?)
                    }
                    _ => None,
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
                    .filter(|exponent| exponent / 8 < self.limits.space as u64)
                    .ok_or(Wrong::Bound(crate::Budget::Space))?;
                Some(self.number(of, &natural::shifted_left(&[1], exponent))?)
            }
            Operation::QuotientCount | Operation::RemainderCount => {
                if layers.iter().any(|layer| layer.rest.is_some()) {
                    return Ok(None);
                }
                let dividend = &layers[0].closed;
                let divisor = natural::sum(&layers[1].closed, &[1]);
                let countdown = &layers.last().expect("the countdown").closed;
                // The units taken after the countdown first reaches
                // zero and starts again.
                let after = natural::difference(dividend, &natural::sum(countdown, &[1]));
                let words = match (operation, after) {
                    (Operation::QuotientCount, None) => layers[2].closed.clone(),
                    (Operation::QuotientCount, Some(after)) => {
                        let (quotient, _) = natural::quotient_and_remainder(&after, &divisor);
                        natural::sum(&natural::sum(&layers[2].closed, &[1]), &quotient)
                    }
                    (_, None) => natural::difference(countdown, dividend).expect("at most"),
                    (_, Some(after)) => {
                        let (_, remainder) = natural::quotient_and_remainder(&after, &divisor);
                        natural::difference(&layers[1].closed, &remainder).expect("below")
                    }
                };
                Some(self.number(of, &words)?)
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

    /// Drops from two layers the lesser of their closed parts, and says
    /// whether anything was dropped.
    fn drop_common(&self, layers: &mut [Layer]) -> bool {
        let lesser = match natural::compare(&layers[0].closed, &layers[1].closed) {
            std::cmp::Ordering::Greater => layers[1].closed.clone(),
            _ => layers[0].closed.clone(),
        };
        for layer in layers.iter_mut() {
            layer.closed = natural::difference(&layer.closed, &lesser).expect("the lesser");
        }
        !lesser.is_empty()
    }

    /// The constructor of that number of an `Integer`, over a number.
    fn signed(
        &mut self,
        work: &Work<'s>,
        call: &Call,
        integer: Target,
        constructor: usize,
        value: Value,
    ) -> Result<Value, Wrong> {
        let integer = self.companion(work, call.global, integer)?;
        let of = self.bare(integer)?;
        let arguments = self.run_of(&[value]);
        self.constructed(work, of, constructor, arguments)
    }

    /// The number of a literal of a fixed type: its magnitude, and for
    /// `integer` the constructor its sign asks.
    fn number_of_word(
        &mut self,
        work: &Work<'s>,
        call: &Call,
        word: Literal,
    ) -> Result<Option<Value>, Wrong> {
        let LiteralNode::Word {
            negative,
            magnitude,
            ..
        } = self.region.literals[word.0]
        else {
            return Ok(None);
        };
        let words = self.region.words(magnitude).to_vec();
        match call.computed {
            Computed::NumberOf(NumberOf::Natural { .. }) => {
                if negative {
                    return Err(Wrong::Malformed);
                }
                let natural = self.companion(work, call.global, call.system)?;
                let of = self.bare(natural)?;
                Ok(Some(self.number(of, &words)?))
            }
            Computed::NumberOf(NumberOf::Integer { .. }) => {
                let integer = call.system;
                let former = self.companion(work, call.global, integer)?;
                let Some(Known::Integer { natural }) = self.known(work, former) else {
                    return Err(Wrong::Malformed);
                };
                let natural = self.companion(work, former, natural)?;
                let of = self.bare(natural)?;
                let (constructor, field) =
                    integer_spelling(negative, &words).ok_or(Wrong::Malformed)?;
                let value = self.number(of, &field)?;
                Ok(Some(self.signed(
                    work,
                    call,
                    integer,
                    constructor as usize,
                    value,
                )?))
            }
            _ => Ok(None),
        }
    }
}

/// How an integer is written with the constructors of the `Integer`:
/// the number of its constructor, and the magnitude of its field. None
/// for zero below zero, which no integer is. O(the words).
#[must_use]
pub fn integer_spelling(negative: bool, words: &[u32]) -> Option<(u32, Vec<u32>)> {
    if negative {
        Some((
            IntegerForm::Negative.number(),
            natural::difference(words, &[1])?,
        ))
    } else {
        Some((IntegerForm::NonNegative.number(), words.to_vec()))
    }
}

/// What a type is to a number written at it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Numeric {
    /// The `Natural`.
    Natural,
    /// The `Integer`, whose values are written with its constructors.
    Integer,
    /// An integer type: whether it is signed and how many bits it has,
    /// each where it is closed.
    Fixed {
        signed: Option<bool>,
        bits: Option<u32>,
    },
    /// The `Part`.
    Part,
    /// The `Rational`.
    Rational,
    /// A float type, `Float(precision)`: whether it is of double
    /// precision, where the precision is closed.
    Float {
        double: Option<bool>,
    },
    Other,
}

type Rule<T> = Result<T, Refusal>;

impl<'s> Check<'s> {
    /// What a type is to a number written at it
    /// (`language/values.md`, Literals). O(1) past the head of the type.
    ///
    /// # Errors
    ///
    /// The unknown the type waits on, and the bound of the check.
    pub fn numeric(&mut self, type_: Value) -> Rule<Numeric> {
        let head = self.weak_head(type_)?;
        if let Some(unknown) = self.state.flexible(head) {
            return Err(Refusal::Stuck(unknown));
        }
        let Value::Rigid(rigid) = head else {
            return Ok(Numeric::Other);
        };
        let node = self.state.region.rigids[rigid.0];
        let arguments = node.arguments.unwrap_or(Arguments::NONE);
        Ok(match self.known_name(node.global()) {
            Some(Known::Natural) => Numeric::Natural,
            Some(Known::Integer { .. }) => Numeric::Integer,
            Some(Known::Part) => Numeric::Part,
            Some(Known::Rational) => Numeric::Rational,
            Some(Known::FixedInteger { sign, width }) if arguments.count == 2 => {
                let mut numbers = [None; 2];
                for (position, of) in [(0, sign), (1, width)] {
                    let of = self.companion(node.global(), of)?;
                    let argument = self
                        .state
                        .region
                        .value(arguments.start + position)
                        .ok_or(Wrong::Malformed)?;
                    let argument = self.weak_head(argument)?;
                    if let Value::Rigid(written) = argument {
                        let written = self.state.region.rigids[written.0];
                        if let Some(Declaration::Constructor { number, .. }) = self
                            .state
                            .declaration(&self.work, written.global(), Part::Kind)
                            && let Some(former) = self.state.former_of(&self.work, written.global())
                            && self.state.same_global(former, of)
                        {
                            numbers[position as usize] = Some(number);
                        }
                    }
                }
                Numeric::Fixed {
                    signed: numbers[0]
                        .and_then(crate::rules::enumerations::Sign::of_number)
                        .map(|sign| sign == crate::rules::enumerations::Sign::Signed),
                    bits: numbers[1]
                        .and_then(crate::rules::enumerations::Width::of_number)
                        .map(crate::rules::enumerations::Width::bits),
                }
            }
            Some(Known::Former {
                table: Some(luminus_terms::Table::Float),
                ..
            }) if arguments.count == 1 => {
                let precision = self
                    .state
                    .region
                    .value(arguments.start)
                    .ok_or(Wrong::Malformed)?;
                let precision = self.weak_head(precision)?;
                Numeric::Float {
                    double: self
                        .state
                        .constructor_of(&self.work, precision)?
                        .and_then(|(_, number)| {
                            crate::rules::enumerations::Precision::of_number(number)
                        })
                        .map(|precision| {
                            precision == crate::rules::enumerations::Precision::Double
                        }),
                }
            }
            _ => Numeric::Other,
        })
    }

    /// The unknown the sign or the width of an integer type waits on,
    /// where one does: a number written at the type waits with it.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn numeric_waits(&mut self, type_: Value) -> Result<Option<Unknown>, Wrong> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Ok(None);
        };
        let node = self.state.region.rigids[rigid.0];
        if !matches!(
            self.known_name(node.global()),
            Some(Known::FixedInteger { .. })
        ) {
            return Ok(None);
        }
        let arguments = node.arguments.unwrap_or(Arguments::NONE);
        for position in 0..arguments.count {
            let argument = self
                .state
                .region
                .value(arguments.start + position)
                .ok_or(Wrong::Malformed)?;
            if let Some(unknown) = self.waits_on(argument)? {
                return Ok(Some(unknown));
            }
        }
        Ok(None)
    }

    /// The rule of a number: its type is the `Natural` and it is not
    /// below zero, or an integer type of a closed sign and width that
    /// it fits. O(the words of the number).
    ///
    /// # Errors
    ///
    /// `NoNumber` where the type is none of those, `Mismatch` for a
    /// number below zero at the `Natural`, `DoesNotFit`, and the
    /// unknown the type waits on.
    pub fn number(
        &mut self,
        node: Fresh,
        expected: Expected,
        negative: bool,
        magnitude: &[u32],
    ) -> Rule<Typed> {
        let type_ = expected.type_();
        self.number_fits(type_, negative, magnitude)?;
        // The type of a `Natural` is written as the `type` itself, which
        // is what evaluation reads of it.
        let stated = match self.numeric(type_)? {
            Numeric::Natural => self.weak_head(type_)?,
            _ => type_,
        };
        let sort = Value::sort(None);
        let stated = self.stated(node, stated, sort, |form| match form {
            Form::Number { type_, .. } => Some(type_),
            _ => None,
        })?;
        Ok(self.typed(node, type_, None, |builder| {
            builder.number(stated, negative, magnitude)
        }))
    }

    /// Whether a number fits a type: a `Natural` is no number below
    /// zero, and an integer type holds it in its width.
    pub(crate) fn number_fits(
        &mut self,
        type_: Value,
        negative: bool,
        magnitude: &[u32],
    ) -> Rule<()> {
        use luminus_structures::natural;
        match self.numeric(type_)? {
            Numeric::Natural if negative => Err(Wrong::Mismatch.into()),
            Numeric::Natural => Ok(()),
            Numeric::Fixed {
                signed: Some(signed),
                bits: Some(bits),
            } => {
                let fits = match (signed, negative) {
                    (false, false) => natural::bits(magnitude) <= u64::from(bits),
                    (false, true) => false,
                    (true, false) => natural::bits(magnitude) < u64::from(bits),
                    // The lowest value is one further from zero than
                    // the highest.
                    (true, true) => {
                        let before =
                            natural::difference(magnitude, &[1]).ok_or(Wrong::Malformed)?;
                        natural::bits(&before) < u64::from(bits)
                    }
                };
                if fits {
                    Ok(())
                } else {
                    Err(Wrong::DoesNotFit.into())
                }
            }
            Numeric::Integer
            | Numeric::Fixed { .. }
            | Numeric::Part
            | Numeric::Rational
            | Numeric::Float { .. }
            | Numeric::Other => Err(Wrong::NoNumber.into()),
        }
    }
}

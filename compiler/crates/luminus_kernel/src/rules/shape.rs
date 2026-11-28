//! A value read one level deep, for whoever writes a value back as a term.
//!
//! The kernel never reads a value this way: it compares values and types
//! terms. An elaborator does, to write the solution of an unknown and the
//! type it found for a definition. Each reading is O(1), but a `shape`
//! first computes what is suspended at the head of the value.
//!
//! The body of a function, a motive and a branch are read as a `Body`, a
//! term in its environment that is not evaluated yet. One that is a
//! sequence is read statement by statement, each name a binding, so that
//! whoever writes it back writes a sequence and not its result with every
//! name replaced: O(1) for each statement.

use luminus_terms::Unknown;
use std::sync::Arc;

use luminus_terms::{
    Block, Class, Default, Form, Member, SequenceStatement, Site, StatementCursor, Target,
};

use crate::rules::check::Check;
use crate::rules::evaluate::Arm;
use crate::rules::run::{Refusal, Wrong};
use crate::rules::typing::{Names, Telescope};
use crate::rules::value::{
    Arguments, Closure, ClosureNode, Elimination, Environment, Flexible, Head, Instance, Literal,
    LiteralNode, Local, Neutral, Value,
};

/// A member as a mention reads it: its block and the reading of that
/// block (`value.rs`, `Mention`).
#[derive(Clone, Copy, Debug)]
pub struct Mentioned<'s> {
    /// The block of the member; none for the block in work.
    pub block: Option<&'s Arc<Block>>,
    pub member: Member,
    pub reading: Instance,
}

/// The body of a branch, and the variables of its hypotheses.
pub type BranchBody = (Body, Vec<Value>);

/// A value, one level deep.
#[derive(Clone, Copy, Debug)]
pub enum Shape<'s> {
    Sort(Option<Class>, crate::rules::level::Found),
    /// Read through `Check::open`.
    FunctionType,
    /// Read through `Check::open`.
    Function,
    /// Read through `Check::open`: its fields are its binders.
    TupleType,
    /// A value of a tuple type, with its fields.
    Tuple(Arguments),
    /// A former, a constructor or a declared member, with its arguments
    /// once it is called.
    Rigid(Mentioned<'s>, Option<Arguments>),
    Local(Local),
    /// An unknown with no solution, in the environment it is read in.
    Unknown {
        unknown: Unknown,
        environment: Environment,
    },
    Neutral(Neutral),
    /// A number or a list, read through `Check::literal`.
    Literal(Literal),
}

/// A number or a list, with its type.
#[derive(Clone, Debug)]
pub enum LiteralShape {
    /// A closed number of the `Natural`, `of`.
    Natural { of: Value, words: Vec<u32> },
    /// `by` more than `rest`.
    Offset {
        of: Value,
        by: Vec<u32>,
        rest: Value,
    },
    /// An integer of the fixed type `of`.
    Word {
        of: Value,
        negative: bool,
        words: Vec<u32>,
    },
    /// The values of a list of the type `of`; where `repeated` is a
    /// number, its one item that many times.
    List {
        of: Value,
        items: Arguments,
        repeated: Option<Vec<u32>>,
    },
}

/// A shape and the value it is of, forced.
pub type Shaped<'s> = (Shape<'s>, Value);

/// What opens a function type on the way to a goal's head: its result,
/// or none to leave it as the result (`Check::goal_head`).
pub type Opens<'f, C, E> = dyn FnMut(&mut C, Value) -> Result<Option<Value>, E> + 'f;

/// What a reader of a goal says of a head it stops at, or none to open it
/// a step (`Check::goal_head`).
pub type Stops<'f, C, T, E> = dyn FnMut(&mut C, Value) -> Result<Option<T>, E> + 'f;

/// The reading of a goal's head in work (`Check::goal_reading`): the
/// value to read next, the result so far, and the value met that its
/// reader has not said it stops at.
#[derive(Clone, Copy, Debug)]
pub struct GoalReading {
    value: Value,
    result: Value,
    met: Option<Value>,
}

impl GoalReading {
    /// Goes on from the result of the function type met, which its
    /// reader opened.
    pub fn goes_on(&mut self, opened: Value) {
        self.value = opened;
        self.result = opened;
    }

    /// The result of the last function type opened, or the goal itself
    /// where none was.
    #[must_use]
    pub fn result(&self) -> Value {
        self.result
    }
}

/// A step of the reading of a goal's head (`Check::goal_read`).
#[derive(Clone, Copy, Debug)]
pub enum GoalRead {
    /// A value met on the way, forced: its reader stops at it, or reads
    /// on.
    Meets(Value),
    /// A function type its reader did not stop at: it opens it and goes
    /// on from its result (`GoalReading::goes_on`), or leaves it as the
    /// result.
    FunctionType(Value),
    /// The unknown of whoever runs the rules that the head waits on.
    Waits(Unknown),
    /// No head its reader stopped at: the result of the last function
    /// type opened, or the goal itself where none was.
    Result(Value),
}

/// What the reading of a goal's head met (`Check::goal_head`).
#[derive(Clone, Copy, Debug)]
pub enum GoalHead<T> {
    /// A head the reader stopped at, with what it said of it, and the goal
    /// there.
    Stopped(T, Value),
    /// An unknown of whoever runs the rules that the head waits on.
    Waits(Unknown),
    /// No head it stopped at: the result of the last function type
    /// opened, or the goal itself where none was.
    Result(Value),
}

/// A function and the arguments it is applied to (`Check::application`).
pub type Application = (Value, Vec<Value>);

/// A step of a path through applications (`Check::application`): the
/// value opened to its weak head, its function, or its argument at a
/// position.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    Unfold,
    Function,
    Argument(u32),
}

/// What stands at the head of a neutral.
#[derive(Clone, Copy, Debug)]
pub enum HeadShape<'s> {
    Local(Local),
    Unknown {
        unknown: Unknown,
        environment: Environment,
    },
    Definition(Mentioned<'s>),
    /// A `cast`: its two types, its value, and its proof where it has
    /// one. A cast a rule made on the way has none, and cannot be
    /// written back.
    Cast {
        from: Value,
        to: Value,
        value: Value,
        proof: Option<Value>,
        /// Where the cast is a list of cells seen as an array: how it
        /// was written.
        seen: Option<crate::rules::value::Seen>,
    },
    /// What a member with no body gives at its arguments.
    Member(Value),
    /// A term nothing opens, in its environment (`Head::Unopened`).
    Unopened(Closure),
    /// An `ap`: the family, the two values and the proof.
    Ap {
        family: Value,
        left: Value,
        right: Value,
        proof: Value,
    },
    /// A join point: the sequence that binds it read from its statement
    /// (`Check::stopped_sequence`), which is written back as that
    /// statement over its name.
    Join {
        sequence: Closure,
        cursor: u32,
    },
    /// A decided hole: its term in its environment, whose goal and
    /// hypotheses are written back from their values there.
    Decided(Closure),
}

/// A neutral, one elimination deep.
#[derive(Clone, Copy, Debug)]
pub struct NeutralShape<'s> {
    pub head: HeadShape<'s>,
    /// The neutral this one eliminates; none where it eliminates its head
    /// itself, or is its head alone.
    pub of: Option<Neutral>,
    pub elimination: Option<EliminationShape>,
}

#[derive(Clone, Copy, Debug)]
pub enum EliminationShape {
    Apply(Arguments),
    /// The `match` whose scrutinee is the neutral, read through
    /// `branches` and `branch_body`.
    Match(Closure),
    /// The sequence that stopped at a statement which takes the neutral
    /// apart, read from that statement on through `stopped_sequence`.
    Take(Closure, u32),
    /// The field of that number.
    Project(u32),
    /// The address of the field of that number, of the type the closure
    /// is, read through `address_type`.
    Address(Closure, crate::rules::cells::FieldAt),
    /// The view of the address at the values, of the type the closure
    /// is.
    View(Closure, Arguments),
}

/// A term in its environment, not evaluated yet: the body of a function,
/// a motive, a branch, or the result of a sequence.
#[derive(Clone, Copy, Debug)]
pub struct Body(ClosureNode);

/// A body, one level deep.
#[derive(Clone, Copy, Debug)]
pub enum BodyShape {
    Value(Value),
    /// A sequence, read through `Check::next_statement` and then
    /// `Check::sequence_result`.
    Sequence(SequenceReader),
}

/// A sequence being read statement by statement.
#[derive(Clone, Copy, Debug)]
pub struct SequenceReader {
    closure: ClosureNode,
    sequence: Names,
    cursor: StatementCursor,
}

/// A statement of a sequence read, with the bindings made for its names.
#[derive(Clone, Debug)]
pub enum StatementShape {
    Bind {
        name: Option<String>,
        mark: Option<Class>,
        constant: bool,
        type_: Value,
        value: Value,
        binding: Value,
    },
    Open {
        value: Value,
        names: Vec<Option<String>>,
        bindings: Vec<Value>,
    },
    /// A statement that takes apart a value which waits: its names are
    /// variables, and its other branches are read through
    /// `Check::other_branch`.
    Take {
        value: Value,
        /// The type of the sequence, as the statement states it.
        type_: Value,
        constructor: u32,
        names: Vec<Option<String>>,
        bindings: Vec<Value>,
        /// How many of the last names are hypotheses.
        hypotheses: usize,
        /// The other constructors that have a branch, each with how many
        /// fields its branch binds, in order.
        others: Vec<(u32, usize)>,
        default: bool,
        arms: Arms,
    },
    /// A statement that binds a join point: its name is a variable,
    /// which its function, read under that name, calls. A label's value
    /// is its entry, and its parameters are variables after its name.
    Join {
        name: Option<String>,
        type_: Value,
        value: Value,
        ends: luminus_terms::JoinEnds,
        binding: Value,
        parameters: Vec<(Option<String>, Value)>,
    },
    /// A statement that opens a tuple written out, or takes apart a
    /// value written with its constructor: each name is that field
    /// itself, and there is nothing to write.
    Fields,
    /// A statement that takes apart a value written with another
    /// constructor: the sequence is the branch of that one.
    Other(Body),
}

/// The other branches of a statement that takes a value apart.
#[derive(Clone, Copy, Debug)]
pub struct Arms {
    sequence: ClosureNode,
    cursor: StatementCursor,
    inside: Environment,
}

/// A binder at which two environments of one scope differ.
#[derive(Clone, Copy, Debug)]
pub struct Differs {
    /// How many binders stand outside it.
    pub level: u32,
    pub home: Value,
    pub read: Value,
}

/// What a binder says beside its type.
#[derive(Clone, Debug)]
pub struct BinderShape {
    pub name: Option<String>,
    pub mark: Option<Class>,
    pub constant: bool,
    pub default: DefaultShape,
}

/// What a binder writes beside its type.
#[derive(Clone, Debug)]
pub struct Sign {
    pub name: Option<String>,
    pub mark: Option<Class>,
    pub asked: Asked,
}

/// What a binder asks of a call: an entry, or nothing where it writes a
/// default, which makes it implicit (`language/syntax.md`, Application).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Asked {
    Written,
    /// `= _`.
    Found,
    /// `= e`.
    Given,
}

/// What a call that leaves a binder out gets for it, a given default as
/// its value under the binders before it.
#[derive(Clone, Copy, Debug)]
pub enum DefaultShape {
    Written,
    Found,
    Given(Value),
}

impl<'s> Check<'s> {
    fn mentioned(&self, mention: crate::rules::value::Mention) -> Mentioned<'s> {
        Mentioned {
            block: self.state.block_of(mention.global()),
            member: mention.global().member,
            reading: mention.reading(),
        }
    }

    /// The member a value is, as it stands, nothing opened: a former, a
    /// constructor or a declared member alone, or a definition alone.
    /// None for any other value. O(1).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn member_alone(&mut self, value: Value) -> Result<Option<Mentioned<'s>>, Wrong> {
        Ok(match self.state.force(&self.work, value)? {
            Value::Rigid(rigid) => {
                let node = self.state.region.rigids[rigid.0];
                node.arguments
                    .is_none()
                    .then(|| self.mentioned(node.mention))
            }
            Value::Neutral(neutral) => match self.state.region.neutrals[neutral.0] {
                crate::rules::value::NeutralNode {
                    head: crate::rules::value::Head::Definition(mention),
                    of: None,
                    elimination: None,
                    ..
                } => Some(self.mentioned(mention)),
                _ => None,
            },
            _ => None,
        })
    }

    fn flexible_shape(&self, flexible: Flexible) -> (Unknown, Environment) {
        let node = self.state.region.flexibles[flexible.0];
        (node.unknown, node.environment)
    }

    /// The value with what is suspended computed and a solved unknown at
    /// its head replaced. No definition is opened.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn force(&mut self, value: Value) -> Result<Value, Wrong> {
        self.state.force(&self.work, value)
    }

    /// The reading of the head of a goal, a step at a time
    /// (`goal_read`): each value met on the way is shown first to whoever
    /// reads, which says what it is where the reading stops there; a
    /// function type it does not stop at is opened by the reader, which
    /// gives its result or leaves it as the result; a member at its
    /// arguments or a value that waits is opened one step as a rule that
    /// compares opens it (`opened_value`). So a definition that plays a
    /// role is met before it unfolds to what it stands for: the one
    /// reader of a goal's head, for the rule of a judgment, the driver of
    /// the deciders, the table of instances and what decided arithmetic
    /// reads of a proposition. This is how Lean reads the head constant
    /// of a goal under reducible unfolding. O(1).
    #[must_use]
    pub fn goal_reading(&self, goal: Value) -> GoalReading {
        GoalReading {
            value: goal,
            result: goal,
            met: None,
        }
    }

    /// The next step of the reading of a goal's head. O(the steps to the
    /// next value met).
    ///
    /// # Errors
    ///
    /// The bound of the check.
    pub fn goal_read(&mut self, reading: &mut GoalReading) -> Result<GoalRead, Wrong> {
        loop {
            let Some(forced) = reading.met.take() else {
                let forced = self.force(reading.value)?;
                if let Some(unknown) = self.state.flexible(forced) {
                    return Ok(GoalRead::Waits(unknown));
                }
                reading.met = Some(forced);
                return Ok(GoalRead::Meets(forced));
            };
            match forced {
                Value::FunctionType(_) => return Ok(GoalRead::FunctionType(forced)),
                // One step, as a rule that compares takes it: a
                // definition, a rule of computation, a cast, a local a
                // refinement defined.
                Value::Rigid(_) | Value::Neutral(_) | Value::Local(_) => {
                    match self.opened_value(forced)? {
                        Some(next) => reading.value = next,
                        None => return Ok(GoalRead::Result(reading.result)),
                    }
                }
                _ => return Ok(GoalRead::Result(reading.result)),
            }
        }
    }

    /// The head of a goal read to its end by the kernel's own readers,
    /// with `stop` and `open` as `goal_reading` says.
    pub(crate) fn goal_head<T, E: From<Wrong>>(
        &mut self,
        goal: Value,
        open: &mut Opens<'_, Self, E>,
        stop: &mut Stops<'_, Self, T, E>,
    ) -> Result<GoalHead<T>, E> {
        let mut reading = self.goal_reading(goal);
        loop {
            match self.goal_read(&mut reading)? {
                GoalRead::Waits(unknown) => return Ok(GoalHead::Waits(unknown)),
                GoalRead::Result(result) => return Ok(GoalHead::Result(result)),
                GoalRead::Meets(forced) => {
                    if let Some(said) = stop(self, forced)? {
                        return Ok(GoalHead::Stopped(said, forced));
                    }
                }
                GoalRead::FunctionType(function) => match open(self, function)? {
                    Some(opened) => reading.goes_on(opened),
                    None => return Ok(GoalHead::Result(reading.result())),
                },
            }
        }
    }

    /// A value one level deep, and the value forced, which is the one the
    /// shape is of.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn shape(&mut self, value: Value) -> Result<Shaped<'s>, Wrong> {
        let value = self.force(value)?;
        let shape = match value {
            Value::Sort(class, level) => Shape::Sort(class, level),
            // A row type is read as the function type it is.
            Value::FunctionType(_) | Value::Over(_) => Shape::FunctionType,
            Value::Function(_) => Shape::Function,
            Value::TupleType(_) => Shape::TupleType,
            Value::Tuple(tuple) => Shape::Tuple(self.state.region.tuples[tuple.0].fields),
            Value::Rigid(rigid) => {
                let node = self.state.region.rigids[rigid.0];
                Shape::Rigid(self.mentioned(node.mention), node.arguments)
            }
            Value::Local(local) => Shape::Local(local),
            Value::Unknown(flexible) => {
                let (unknown, environment) = self.flexible_shape(flexible);
                Shape::Unknown {
                    unknown,
                    environment,
                }
            }
            Value::Neutral(neutral) => Shape::Neutral(neutral),
            Value::Literal(literal) => Shape::Literal(literal),
            Value::Suspended(_) => return Err(Wrong::Malformed),
        };
        Ok((shape, value))
    }

    /// The list of a list of cells seen as an array (`Primitive::Sized`
    /// or `Primitive::Array`), where the value is one; none otherwise.
    /// Decided equality reads it as the list under a head of its own,
    /// whose congruence is `equal_contents_give_equal_arrays`. O(1).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn list_seen_as_array(
        &mut self,
        value: Value,
    ) -> Result<Option<Value>, crate::rules::run::Wrong> {
        let value = self.force(value)?;
        Ok(self.state.sized_cells(value))
    }

    /// A value as a reader that steps what is written reads it: forced, a
    /// binding opened to what it is bound to, and a list of cells seen as
    /// an array (`Primitive::Sized`) as that list. Each reader that steps a
    /// value written in a type, a list among them, reads through this, so
    /// none reads a binding or a cast of its own as an atom. O(the
    /// bindings and the arrays on the way).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn read_through(&mut self, value: Value) -> Result<Value, crate::rules::run::Wrong> {
        let mut value = self.force(value)?;
        loop {
            if let Some(cells) = self.state.sized_cells(value) {
                value = self.force(cells)?;
            } else if let Value::Local(local) = value
                && let Some(bound) = self.state.opened_local(local)
            {
                value = self.force(bound)?;
            } else {
                return Ok(value);
            }
        }
    }

    /// A value at its weak head, a literal as the constructor it stands
    /// for: a number of the `Natural` and a list one constructor at a
    /// time. A value is asked for a constructor here, so a held definition
    /// opens whatever its arguments, as against a value of another head
    /// (`convert.rs`, `held_step`). O(1) beside the weak head, the words
    /// of a number aside.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn constructor_written(&mut self, value: Value) -> Result<Value, crate::rules::run::Wrong> {
        let mut weak = self.weak_head(value)?;
        while let Value::Neutral(neutral) = weak
            && let Some(step) = self.held_step(neutral, true)?
        {
            weak = self.weak_head(step)?;
        }
        self.state.constructor_form(&self.work, weak)
    }

    /// A closed number of the `Natural` that `like`, a closed number, is
    /// of, `words` its magnitude, the lowest first; none where `like` is no
    /// closed number.
    ///
    /// # Errors
    ///
    /// `Bound` where the number cannot be held.
    pub fn natural_like(&mut self, like: Value, words: &[u32]) -> Result<Option<Value>, Wrong> {
        let Ok(Value::Literal(literal)) = self.state.force(&self.work, like) else {
            return Ok(None);
        };
        let LiteralNode::Natural { of, .. } = self.state.region.literals[literal.0] else {
            return Ok(None);
        };
        self.state.number(of, words).map(Some)
    }

    /// A closed number of the `Natural` `of`, the former, `words` its
    /// magnitude, the lowest first; none where `of` is no former.
    ///
    /// # Errors
    ///
    /// `Bound` where the number cannot be held.
    pub fn natural_of(&mut self, of: Value, words: &[u32]) -> Result<Option<Value>, Wrong> {
        let Ok(Value::Rigid(rigid)) = self.state.force(&self.work, of) else {
            return Ok(None);
        };
        self.state.number(rigid, words).map(Some)
    }

    /// A number or a list, one level deep. O(the words of a number).
    #[must_use]
    pub fn literal(&self, literal: Literal) -> LiteralShape {
        let region = &self.state.region;
        match region.literals[literal.0] {
            LiteralNode::Natural { of, magnitude } => LiteralShape::Natural {
                of: Value::Rigid(of),
                words: region.words(magnitude).to_vec(),
            },
            LiteralNode::Offset { of, by, rest } => LiteralShape::Offset {
                of: Value::Rigid(of),
                by: region.words(by).to_vec(),
                rest,
            },
            LiteralNode::Word {
                of,
                negative,
                magnitude,
            } => LiteralShape::Word {
                of,
                negative,
                words: region.words(magnitude).to_vec(),
            },
            LiteralNode::List {
                of,
                items,
                repeated,
            } => LiteralShape::List {
                of: Value::Rigid(of),
                items,
                repeated: repeated.map(|count| region.words(count).to_vec()),
            },
        }
    }

    #[must_use]
    pub fn neutral(&self, neutral: Neutral) -> NeutralShape<'s> {
        let node = self.state.region.neutrals[neutral.0];
        NeutralShape {
            head: match node.head {
                Head::Local(local) => HeadShape::Local(local),
                Head::Unknown(flexible) => {
                    let (unknown, environment) = self.flexible_shape(flexible);
                    HeadShape::Unknown {
                        unknown,
                        environment,
                    }
                }
                Head::Definition(mention) => HeadShape::Definition(self.mentioned(mention)),
                Head::Cast(cast) => {
                    let cast = self.state.region.casts[cast.0];
                    HeadShape::Cast {
                        from: cast.from,
                        to: cast.to,
                        value: cast.value,
                        proof: cast.proof,
                        seen: cast.seen,
                    }
                }
                Head::Member(rigid) => HeadShape::Member(Value::Rigid(rigid)),
                Head::Join(sequence, cursor) => HeadShape::Join { sequence, cursor },
                Head::Decided(closure) => HeadShape::Decided(closure),
                Head::Unopened(closure) => HeadShape::Unopened(closure),
                Head::Ap(ap) => {
                    let ap = self.state.region.aps[ap.0];
                    HeadShape::Ap {
                        family: ap.family,
                        left: ap.left,
                        right: ap.right,
                        proof: ap.proof,
                    }
                }
            },
            of: node.of,
            elimination: node.elimination.map(|elimination| match elimination {
                Elimination::Apply(arguments) => EliminationShape::Apply(arguments),
                Elimination::Match(closure) => EliminationShape::Match(closure),
                Elimination::Take(closure, cursor) => EliminationShape::Take(closure, cursor),
                Elimination::Project(field) => EliminationShape::Project(field),
                Elimination::Address(type_, field) => EliminationShape::Address(type_, field),
                Elimination::View(type_, values) => EliminationShape::View(type_, values),
            }),
        }
    }

    /// A neutral with its head opened one step; none where it does not
    /// open.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn unfold(&mut self, neutral: Neutral) -> Result<Option<Value>, Wrong> {
        self.state.unfolded(&self.work, neutral)
    }

    /// A former, a constructor or a declared member called on other
    /// arguments, as many as it has: a token type with a part replaced,
    /// for a proposer that compares two of them where paths meet. None
    /// where the value is no such call. O(the arguments).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn with_arguments(
        &mut self,
        value: Value,
        arguments: &[Value],
    ) -> Result<Option<Value>, Wrong> {
        let Value::Rigid(rigid) = self.force(value)? else {
            return Ok(None);
        };
        let node = self.state.region.rigids[rigid.0];
        match node.arguments {
            Some(held) if held.count() == arguments.len() => {}
            _ => return Ok(None),
        }
        let arguments = self.values(arguments);
        Ok(Some(self.state.region.rigid(
            crate::rules::value::RigidNode {
                mention: node.mention,
                arguments: Some(arguments),
            },
        )))
    }

    /// One value of a run of arguments.
    ///
    /// # Errors
    ///
    /// `Malformed` where the run has no such value.
    pub fn argument_at(&self, arguments: Arguments, position: usize) -> Result<Value, Wrong> {
        if position >= arguments.count() {
            return Err(Wrong::Malformed);
        }
        self.state
            .region
            .value(arguments.start + position as u32)
            .ok_or(Wrong::Malformed)
    }

    /// The binders at which two environments of one scope of `depth`
    /// binders hold different values, innermost first: the level of the
    /// binder, its value in `home` and its value in `read`. None where
    /// one of them does not hold that many values. The walk stops at the
    /// first frame the two share, so it costs the binders from the
    /// innermost to the last that differs, and nothing in the scope
    /// outside them.
    #[must_use]
    pub fn differing(
        &self,
        mut home: Environment,
        mut read: Environment,
        depth: u32,
    ) -> Option<Vec<Differs>> {
        let mut differ = Vec::new();
        let mut level = depth;
        while home != read {
            level = level.checked_sub(1)?;
            let (at_home, in_read) = (self.innermost(&mut home)?, self.innermost(&mut read)?);
            if at_home != in_read {
                differ.push(Differs {
                    level,
                    home: at_home,
                    read: in_read,
                });
            }
        }
        Some(differ)
    }

    /// The innermost value of an environment, which is left as the
    /// environment outside that value.
    fn innermost(&self, environment: &mut Environment) -> Option<Value> {
        let frame = environment.frame?;
        let node = self.state.region.frames[frame.0];
        let value = self
            .state
            .region
            .value(node.start + environment.visible - 1)?;
        *environment = Environment::of(node.parent, frame, environment.visible - 1);
        Some(value)
    }

    /// Whether an instance is a reading of this block.
    #[must_use]
    pub fn reads(&self, instance: Instance, block: &Block) -> bool {
        self.state
            .block(instance)
            .is_some_and(|read| std::ptr::eq(read, block))
    }

    /// The mention the reading of a block stands under; none for the
    /// block in work.
    #[must_use]
    pub fn under_mention(&self, instance: Instance) -> Option<(Instance, Option<Site>)> {
        self.state.under(instance)
    }

    /// The type of a variable of the check.
    #[must_use]
    pub fn local_type(&self, local: Local) -> Value {
        self.state.region.locals[local.0].type_
    }

    /// Whether a local is the name of a join point (`join.rs`), which is
    /// never a value: it stands only as a callee, and inside its own
    /// function a call of it is the recursion of the body in work.
    #[must_use]
    pub fn is_join_point(&self, local: Local) -> bool {
        matches!(
            self.state.region.locals[local.0].origin,
            crate::rules::value::Origin::Join { .. }
        )
    }

    /// What a binding is bound to; none for a variable.
    #[must_use]
    pub fn local_value(&mut self, local: Local) -> Option<Value> {
        self.state.opened_local(local)
    }

    /// A new variable of a type.
    pub(crate) fn new_variable(&mut self, type_: Value) -> Value {
        self.state.region.local(type_)
    }

    /// The value of a term of the block in work that stands as an
    /// argument: a call or a `match` is computed when first asked.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a term no typed term reduces to.
    pub fn argument(
        &mut self,
        term: luminus_terms::Term,
        environment: Environment,
    ) -> Result<Value, Wrong> {
        let root = self.state.root;
        self.state.argument(&self.work, root, term, environment)
    }

    /// The binders of a function type, of a function or of a tuple type,
    /// with none given. For a function, `result` is its body; a tuple type
    /// has none.
    ///
    /// # Errors
    ///
    /// `NotAFunction` where the value is neither, and the unknown it waits
    /// on.
    pub fn open(&mut self, value: Value) -> Result<Telescope, Refusal> {
        match self.force(value)? {
            Value::FunctionType(closure) | Value::Function(closure) | Value::TupleType(closure) => {
                Ok(self.telescope_of(closure)?)
            }
            Value::Over(over) => Ok(self.over_telescope(over)?),
            other => Err(self.refuse(other, Wrong::NotAFunction)),
        }
    }

    /// What the next binder of a telescope says beside its type: its name,
    /// its mark, and its default under the values given so far.
    ///
    /// # Errors
    ///
    /// `ArgumentCount` where every binder has a value.
    pub fn binder_shape(&mut self, telescope: &Telescope) -> Result<BinderShape, Wrong> {
        let binder = self.next_binder(telescope)?;
        let closure = self.closure_of(telescope);
        let name = binder
            .name
            .map(|name| self.state.text(&self.work, closure, name).to_owned());
        Ok(BinderShape {
            name,
            mark: binder.mark,
            constant: binder.constant,
            default: self.default_of(telescope)?,
        })
    }

    /// What a call that leaves the next binder of a telescope out gets
    /// for it: a given default is its value under the values given so
    /// far, computed when first asked. O(1).
    pub(crate) fn default_of(&mut self, telescope: &Telescope) -> Result<DefaultShape, Wrong> {
        let closure = self.closure_of(telescope);
        Ok(match self.next_binder(telescope)?.default {
            Default::Written => DefaultShape::Written,
            Default::Found => DefaultShape::Found,
            Default::Given(term) => DefaultShape::Given(self.state.argument(
                &self.work,
                closure.instance,
                term,
                Self::inside(telescope),
            )?),
        })
    }

    /// The type a member is declared at, read before the member is
    /// mentioned: at no site, and with nothing counted, for whoever
    /// weighs how to write a mention.
    ///
    /// # Errors
    ///
    /// `Undeclared` where the member has no type yet.
    pub fn declared_type_of(&mut self, target: Target) -> Result<Value, Wrong> {
        let root = self.state.root;
        let global = self.state.resolve(&self.work, root, target);
        self.state.type_by_rule(&self.work, global)
    }

    /// What each binder of a telescope, given or not, writes beside its
    /// type, in order: what whoever reads the entries of a call arranges
    /// them by. O(the binders).
    ///
    /// # Errors
    ///
    /// `Malformed` for a telescope of no function type.
    pub fn signature(&self, telescope: &Telescope) -> Result<Vec<Sign>, Wrong> {
        let closure = self.closure_of(telescope);
        (0..telescope.count() as usize)
            .map(|position| {
                let binder = self.state.binder(&self.work, closure, position)?;
                Ok(Sign {
                    name: binder
                        .name
                        .map(|name| self.state.text(&self.work, closure, name).to_owned()),
                    mark: binder.mark,
                    asked: match binder.default {
                        Default::Written => Asked::Written,
                        Default::Found => Asked::Found,
                        Default::Given(_) => Asked::Given,
                    },
                })
            })
            .collect()
    }

    /// The first binder not given of a telescope whose type is, at its
    /// head, an unknown not solved, each binder before it a new variable:
    /// what a value there is of is not known yet. A lambda waits on it
    /// until the end of its statement (`luminus_elaborator`,
    /// `functions.rs`). O(the binders), a weak head each.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn open_binder(
        &mut self,
        telescope: &Telescope,
    ) -> Result<Option<(usize, Unknown)>, Wrong> {
        let mut telescope = self.telescope_anew(telescope)?;
        for position in telescope.given() as usize..telescope.count() as usize {
            let type_ = self.parameter(&telescope)?;
            let weak = self.weak_head(type_)?;
            if let Some(unknown) = self.state.flexible(weak) {
                return Ok(Some((position, unknown)));
            }
            let variable = self.new_variable(type_);
            self.give(&mut telescope, variable)?;
        }
        Ok(None)
    }

    /// The names of the binders of a telescope, given or not, in order.
    ///
    /// # Errors
    ///
    /// `Malformed` for a telescope of no function type.
    pub fn telescope_names(&self, telescope: &Telescope) -> Result<Vec<Option<String>>, Wrong> {
        let closure = self.closure_of(telescope);
        (0..telescope.count() as usize)
            .map(|position| {
                let binder = self.state.binder(&self.work, closure, position)?;
                Ok(binder
                    .name
                    .map(|name| self.state.text(&self.work, closure, name).to_owned()))
            })
            .collect()
    }

    fn match_of(&self, closure: Closure) -> ClosureNode {
        self.state.region.closures[closure.0]
    }

    /// The branches of the `match` of an elimination: the number of the
    /// constructor of each with how many fields it binds, in the order
    /// of the numbers, and whether there is a default branch.
    ///
    /// # Errors
    ///
    /// `Malformed` where the closure is of no `match`.
    pub fn branches(&self, closure: Closure) -> Result<(Vec<(u32, usize)>, bool), Wrong> {
        self.state
            .match_branches(&self.work, self.match_of(closure))
    }

    /// Whether the `match` of an elimination holds the proof a `match`
    /// on a class of a quotient owes: an arm under three names.
    #[must_use]
    pub fn holds_respects(&self, closure: Closure) -> bool {
        let node = self.match_of(closure);
        matches!(
            self.state.form(&self.work, node.instance, node.term),
            luminus_terms::Form::Match {
                respects: Some(_),
                ..
            }
        )
    }

    /// The body of a function, once every binder has a value, not
    /// evaluated.
    ///
    /// # Errors
    ///
    /// `ArgumentCount` where a binder has none.
    pub fn body(&self, telescope: &Telescope) -> Result<Body, Wrong> {
        if telescope.given() != telescope.count() {
            return Err(Wrong::ArgumentCount);
        }
        let node = self.closure_of(telescope);
        let (_, _, Some(term)) = self.state.shape(&self.work, node)? else {
            return Err(Wrong::Malformed);
        };
        Ok(Body(ClosureNode {
            instance: node.instance,
            term,
            environment: Self::inside(telescope),
        }))
    }

    /// A value read as a function at its arguments, as it stands: a
    /// former or a constructor at its arguments, or a neutral whose last
    /// elimination is a call, of a variable, of a definition, of what a
    /// declared member gives, or of the neutral before it (`F(a)(b)` is
    /// `F(a)` at `b`). The function, and the arguments. None for any
    /// other value. O(the arguments).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn application(&mut self, value: Value) -> Result<Option<Application>, Wrong> {
        let (function, arguments) = match self.force(value)? {
            Value::Rigid(rigid) => {
                let node = self.state.region.rigids[rigid.0];
                let Some(arguments) = node.arguments else {
                    return Ok(None);
                };
                let alone = self.state.region.rigid(crate::rules::value::RigidNode {
                    arguments: None,
                    ..node
                });
                (alone, arguments)
            }
            Value::Neutral(neutral) => {
                let node = self.state.region.neutrals[neutral.0];
                let Some(crate::rules::value::Elimination::Apply(arguments)) = node.elimination
                else {
                    return Ok(None);
                };
                let function = match (node.eliminated(), node.head) {
                    (Some(function), _) => function,
                    // A definition is called alone.
                    (None, head @ Head::Definition(_)) => {
                        self.state.region.neutral(head, None, None)
                    }
                    (None, _) => return Ok(None),
                };
                (function, arguments)
            }
            _ => return Ok(None),
        };
        let values = (0..arguments.count)
            .map(|at| self.state.region.value(arguments.start + at))
            .collect::<Option<Vec<_>>>()
            .ok_or(Wrong::Malformed)?;
        Ok(Some((function, values)))
    }

    /// The value at a path through applications (`Step`).
    ///
    /// # Errors
    ///
    /// `Malformed` where the path leaves the applications.
    pub fn at_path(&mut self, mut value: Value, path: &[Step]) -> Result<Value, Wrong> {
        for step in path {
            value = match step {
                Step::Unfold => self.weak_head(value)?,
                Step::Function | Step::Argument(_) => {
                    let (function, mut arguments) =
                        self.application(value)?.ok_or(Wrong::Malformed)?;
                    match step {
                        Step::Argument(position) => {
                            if *position as usize >= arguments.len() {
                                return Err(Wrong::Malformed);
                            }
                            arguments.swap_remove(*position as usize)
                        }
                        _ => function,
                    }
                }
            };
        }
        Ok(value)
    }

    /// A value with the part at a path through applications replaced,
    /// each application on the path applied again as evaluation applies
    /// a function: a driver that casts along one argument of a type asks
    /// it. O(the arguments on the path).
    ///
    /// # Errors
    ///
    /// `Malformed` where the path leaves the applications.
    pub fn replaced(&mut self, value: Value, path: &[Step], new: Value) -> Result<Value, Wrong> {
        let Some((step, rest)) = path.split_first() else {
            return Ok(new);
        };
        if let Step::Unfold = step {
            let unfolded = self.weak_head(value)?;
            return self.nested(|check| check.replaced(unfolded, rest, new));
        }
        let (mut function, mut arguments) = self.application(value)?.ok_or(Wrong::Malformed)?;
        let at = match step {
            Step::Argument(position) => arguments
                .get_mut(*position as usize)
                .ok_or(Wrong::Malformed)?,
            _ => &mut function,
        };
        *at = self.nested(|check| check.replaced(*at, rest, new))?;
        let arguments = self.values(&arguments);
        self.state.applied(&self.work, function, arguments)
    }

    /// The value of a branch of the block in work at values for its
    /// fields: what a driver answers where a rule asks a branch at a
    /// value.
    ///
    /// # Errors
    ///
    /// `Malformed` where the branch binds another number of fields, and
    /// at the bound of the check.
    pub fn branch_at(
        &mut self,
        branch: luminus_terms::Branch,
        environment: Environment,
        fields: &[Value],
    ) -> Result<Value, Wrong> {
        self.state
            .branch_at(&self.work, branch, environment, fields)
    }

    /// Where the `match` of an elimination takes apart a variable of its
    /// environment that now stands for a value that is no variable: the
    /// index of that variable. The rule refined the variable where it
    /// typed the `match`, and its branches may lean on that by
    /// conversion, so whoever writes the `match` back writes it over a
    /// variable again (`writer/quote.rs`, `match_over_variable`).
    ///
    /// # Errors
    ///
    /// `Malformed` where the closure is of no `match`.
    pub fn taken_variable(&mut self, closure: Closure) -> Result<Option<u32>, Wrong> {
        let node = self.match_of(closure);
        let Form::Match { scrutinee, .. } = self.state.form(&self.work, node.instance, node.term)
        else {
            return Err(Wrong::Malformed);
        };
        let Some(index) = self.variable_replaced(node.instance, scrutinee, node.environment)?
        else {
            return Ok(None);
        };
        Ok((!self.states_equation_of(node, index)?).then_some(index))
    }

    /// Whether a branch of a constructor of a `match` states a hypothesis
    /// that reads the variable at `index` of the `match`'s environment:
    /// the equation of a scrutinee the rule did not refine, as a name a
    /// statement bound to a value. The default branch is not read: it
    /// states that the scrutinee is none of the other constructors
    /// whatever it is. Such a `match` was not typed with the variable refined,
    /// so it is written over the value, where the rule asks that equation
    /// again; over a new variable it would ask none. A walk of the types
    /// of the hypotheses as written, O(their nodes).
    fn states_equation_of(&mut self, node: ClosureNode, index: u32) -> Result<bool, Wrong> {
        let Form::Match { branches, .. } = self.state.form(&self.work, node.instance, node.term)
        else {
            return Err(Wrong::Malformed);
        };
        // A term, and how many binders of the `match` stand around it.
        let mut work: Vec<(luminus_terms::Term, u32)> = Vec::new();
        for branch in branches.iter().map(|(_, branch)| branch) {
            let form = self.state.branch_form(&self.work, node.instance, branch);
            let fields = form.fields() as u32;
            for (position, type_) in form.hypotheses.iter().enumerate() {
                work.push((type_, fields + position as u32));
            }
        }
        while let Some((term, depth)) = work.pop() {
            self.state.step()?;
            if let Form::Variable(read) = self.state.form(&self.work, node.instance, term) {
                if read.checked_sub(depth) == Some(index) {
                    return Ok(true);
                }
                continue;
            }
            self.state
                .parts(&self.work, node.instance, term, &mut |part, binders| {
                    work.push((part, depth + binders));
                });
        }
        Ok(false)
    }

    /// Where the statement a sequence being read stands at takes apart a
    /// variable that now stands for a value that is no variable, as
    /// `taken_variable` for a `match`: the index of the variable.
    ///
    /// # Errors
    ///
    /// `Malformed` where the reader is of no sequence.
    pub fn taken_variable_at(&mut self, reader: &SequenceReader) -> Result<Option<u32>, Wrong> {
        let closure = reader.closure;
        let Form::Sequence { statements, .. } =
            self.state.form(&self.work, closure.instance, closure.term)
        else {
            return Err(Wrong::Malformed);
        };
        match statements.read(reader.cursor) {
            Some((SequenceStatement::Take { value, .. }, _)) => {
                self.variable_replaced(closure.instance, value, reader.sequence.inside())
            }
            _ => Ok(None),
        }
    }

    /// What the variable at `index` stands for where a reader stands.
    ///
    /// # Errors
    ///
    /// `Malformed` where the environment has no such variable.
    pub fn read_variable(&mut self, reader: &SequenceReader, index: u32) -> Result<Value, Wrong> {
        self.state.lookup(reader.sequence.inside(), index)
    }

    /// A reader with the variable at `index` standing for `value`, at the
    /// statement it stands at: its names copied, and the frames down to
    /// the variable where it is outside them. O(the names and the values
    /// of the frames copied).
    ///
    /// # Errors
    ///
    /// `Malformed` where the environment has no such variable.
    pub fn reader_replacing(
        &mut self,
        reader: &SequenceReader,
        index: u32,
        value: Value,
    ) -> Result<SequenceReader, Wrong> {
        let names = &reader.sequence;
        let (given, start, slots) = (names.given, names.start, names.slots);
        let outside = match index.checked_sub(given) {
            Some(outer) => self.state.replaced(names.outside, outer, value)?,
            None => names.outside,
        };
        let mut sequence = self.names(outside, slots as usize);
        for position in 0..given {
            let kept = match index < given && position == given - 1 - index {
                true => value,
                false => self
                    .state
                    .region
                    .value(start + position)
                    .ok_or(Wrong::Malformed)?,
            };
            self.give_value(&mut sequence, kept)?;
        }
        Ok(SequenceReader {
            closure: ClosureNode {
                environment: outside,
                ..reader.closure
            },
            sequence,
            cursor: reader.cursor,
        })
    }

    /// The type of the sequence the statement a reader stands at states,
    /// where it takes a value apart.
    ///
    /// # Errors
    ///
    /// `Malformed` where the statement takes nothing apart.
    pub fn stated_type_at(&mut self, reader: &SequenceReader) -> Result<Value, Wrong> {
        let closure = reader.closure;
        let Form::Sequence { statements, .. } =
            self.state.form(&self.work, closure.instance, closure.term)
        else {
            return Err(Wrong::Malformed);
        };
        let Some((SequenceStatement::Take { type_, .. }, _)) = statements.read(reader.cursor)
        else {
            return Err(Wrong::Malformed);
        };
        self.state.evaluate(
            &self.work,
            closure.instance,
            type_,
            reader.sequence.inside(),
        )
    }

    /// The index of a term that is a variable, where the environment
    /// gives it a value that is no variable and waits, or a variable that
    /// a refinement in force, or a binding, makes a constructor. Every
    /// binder the rules open stands for a variable while they type a
    /// term, so such a value is one a computation, or a branch, gave
    /// since: a `match` the rules typed with the variable free, written
    /// where the variable is a constructor, would owe the hypotheses of
    /// the branches that constructor leaves out.
    fn variable_replaced(
        &mut self,
        instance: Instance,
        term: luminus_terms::Term,
        environment: Environment,
    ) -> Result<Option<u32>, Wrong> {
        let Form::Variable(index) = self.state.form(&self.work, instance, term) else {
            return Ok(None);
        };
        let value = match self.state.lookup(environment, index)? {
            Value::Local(local) => {
                let head = self.weak_head(Value::Local(local))?;
                return Ok(self
                    .state
                    .taken(&self.work, head)?
                    .is_some()
                    .then_some(index));
            }
            value => value,
        };
        // A value of a constructor is taken apart as it stands.
        let head = self.weak_head(value)?;
        if matches!(head, Value::Local(_)) || self.state.taken(&self.work, head)?.is_some() {
            return Ok(None);
        }
        Ok(Some(index))
    }

    /// The `match` of an elimination read with the variable at `index`
    /// standing for `value`. O(the values of the frames down to it).
    ///
    /// # Errors
    ///
    /// `Malformed` where the environment has no such variable.
    pub fn match_replacing(
        &mut self,
        closure: Closure,
        index: u32,
        value: Value,
    ) -> Result<Closure, Wrong> {
        let node = self.match_of(closure);
        let environment = self.state.replaced(node.environment, index, value)?;
        Ok(self.state.region.closure(ClosureNode {
            environment,
            ..node
        }))
    }

    /// An arm of the `match` of an elimination at values for the fields
    /// it binds, not evaluated, and a new variable for each hypothesis it
    /// binds after them.
    ///
    /// # Errors
    ///
    /// `Malformed` where the closure is of no `match`, or has no such
    /// arm.
    pub fn branch_body(
        &mut self,
        closure: Closure,
        arm: Arm,
        values: &[Value],
    ) -> Result<BranchBody, Wrong> {
        let node = self.match_of(closure);
        let stated = self.state.branch(&self.work, node, arm)?.hypotheses.len();
        let body = self.state.branch_body(&self.work, node, arm, values)?;
        let hypotheses = self.after(body.environment, values.len(), stated)?;
        Ok((Body(body), hypotheses))
    }

    /// The hypotheses of a branch: the values of the frame of its body
    /// after its `fields`, as many as its form states. The form says how
    /// many: a branch that binds no name is read in the environment
    /// around it, whose frame is not the branch's.
    fn after(
        &self,
        environment: Environment,
        fields: usize,
        hypotheses: usize,
    ) -> Result<Vec<Value>, Wrong> {
        if hypotheses == 0 {
            return Ok(Vec::new());
        }
        let frame = environment.frame.ok_or(Wrong::Malformed)?;
        let start = self.state.region.frames[frame.0].start;
        (fields..fields + hypotheses)
            .map(|at| {
                self.state
                    .region
                    .value(start + at as u32)
                    .ok_or(Wrong::Malformed)
            })
            .collect()
    }

    /// Another branch of a statement that takes a value apart, at values
    /// for the fields it binds, not evaluated, and a new variable for
    /// each hypothesis it binds after them.
    ///
    /// # Errors
    ///
    /// `Malformed` where the statement has no such branch.
    pub fn other_branch(
        &mut self,
        arms: &Arms,
        arm: Arm,
        values: &[Value],
    ) -> Result<BranchBody, Wrong> {
        let sequence = arms.sequence;
        let Form::Sequence { statements, .. } =
            self.state
                .form(&self.work, sequence.instance, sequence.term)
        else {
            return Err(Wrong::Malformed);
        };
        let Some((
            SequenceStatement::Take {
                others, default, ..
            },
            _,
        )) = statements.read(arms.cursor)
        else {
            return Err(Wrong::Malformed);
        };
        let branch = match arm {
            Arm::Constructor(number) => others.get(number),
            Arm::Default => default,
            Arm::Motive | Arm::Respects => None,
        };
        let form = self.state.branch_form(
            &self.work,
            sequence.instance,
            branch.ok_or(Wrong::Malformed)?,
        );
        if form.fields() != values.len() {
            return Err(Wrong::Malformed);
        }
        let given = self.state.region.reserve(values.len());
        for (position, value) in values.iter().enumerate() {
            self.state
                .region
                .give(given.start + position as u32, *value);
        }
        let environment = self.state.under_names(
            &self.work,
            sequence.instance,
            arms.inside,
            given.start,
            form,
        )?;
        let hypotheses = self.after(environment, values.len(), form.hypotheses.len())?;
        let body = Body(ClosureNode {
            instance: sequence.instance,
            term: form.body,
            environment,
        });
        Ok((body, hypotheses))
    }

    /// A sequence that stopped at a statement, to read from that
    /// statement on: the names bound before it stand for their values.
    ///
    /// # Errors
    ///
    /// `Malformed` where the closure is of no sequence.
    pub fn stopped_sequence(
        &mut self,
        closure: Closure,
        cursor: u32,
    ) -> Result<SequenceReader, Wrong> {
        let stopped = self.state.region.closures[closure.0];
        let Form::Sequence { statements, .. } =
            self.state.form(&self.work, stopped.instance, stopped.term)
        else {
            return Err(Wrong::Malformed);
        };
        let (slots, at) = (statements.slots() as usize, statements.at(cursor));
        let before = self.state.names_before(&self.work, stopped, cursor)?;
        let outside = self.state.outside(stopped.environment, before)?;
        let mut sequence = self.names(outside, slots);
        for name in (0..before).rev() {
            let bound = self.state.lookup(stopped.environment, name)?;
            self.give_value(&mut sequence, bound)?;
        }
        Ok(SequenceReader {
            closure: ClosureNode {
                environment: outside,
                ..stopped
            },
            sequence,
            cursor: at,
        })
    }

    /// A body one level deep: a sequence to read, or its value.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a term no typed term reduces to.
    pub fn read_body(&mut self, body: Body) -> Result<BodyShape, Wrong> {
        let closure = body.0;
        match self.state.form(&self.work, closure.instance, closure.term) {
            Form::Sequence { statements, .. } => {
                let (slots, cursor) = (statements.slots() as usize, statements.start());
                Ok(BodyShape::Sequence(SequenceReader {
                    closure,
                    sequence: self.names(closure.environment, slots),
                    cursor,
                }))
            }
            _ => Ok(BodyShape::Value(self.state.evaluate(
                &self.work,
                closure.instance,
                closure.term,
                closure.environment,
            )?)),
        }
    }

    /// The next statement of a sequence being read, its names bound; none
    /// after the last. A name of a statement that binds has the type the
    /// statement writes. A name of one that opens has the type of its
    /// field where the value waits and its type is found, and otherwise a
    /// sort stands for it, which no rule reads. Where the value opened is
    /// a tuple written out, its names are the fields themselves.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a term no typed term reduces to.
    pub fn next_statement(
        &mut self,
        reader: &mut SequenceReader,
    ) -> Result<Option<StatementShape>, Wrong> {
        let closure = reader.closure;
        let Form::Sequence { statements, .. } =
            self.state.form(&self.work, closure.instance, closure.term)
        else {
            return Err(Wrong::Malformed);
        };
        let Some((statement, next)) = statements.read(reader.cursor) else {
            return Ok(None);
        };
        let at = reader.cursor;
        reader.cursor = next;
        let inside = reader.sequence.inside();
        let text = |check: &Self, name: Option<luminus_terms::Name>| {
            name.map(|name| check.state.text(&check.work, closure, name).to_owned())
        };
        match statement {
            SequenceStatement::Bind {
                type_,
                name,
                mark,
                constant,
                value,
            } => {
                let name = text(self, name);
                let type_ = self
                    .state
                    .evaluate(&self.work, closure.instance, type_, inside)?;
                let value = self
                    .state
                    .argument(&self.work, closure.instance, value, inside)?;
                let binding = self.give_name(&mut reader.sequence, type_, value)?;
                Ok(Some(StatementShape::Bind {
                    name,
                    mark,
                    constant,
                    type_,
                    value,
                    binding,
                }))
            }
            SequenceStatement::Join {
                type_,
                name,
                value,
                ends,
            } => {
                let name = text(self, name);
                let (ends, names) = match ends {
                    luminus_terms::Ends::Order(order) => {
                        (luminus_terms::JoinEnds::Order(order.to_vec()), None)
                    }
                    luminus_terms::Ends::Waits { waits, order } => (
                        luminus_terms::JoinEnds::Waits {
                            waits,
                            order: order.to_vec(),
                        },
                        None,
                    ),
                    luminus_terms::Ends::Unbounded => (luminus_terms::JoinEnds::Unbounded, None),
                    luminus_terms::Ends::Rest(names) => (
                        luminus_terms::JoinEnds::Rest(names.len() as u32),
                        Some(
                            (0..names.len())
                                .map(|at| text(self, names.get(at)))
                                .collect::<Vec<_>>(),
                        ),
                    ),
                };
                let type_ = self
                    .state
                    .evaluate(&self.work, closure.instance, type_, inside)?;
                let binding = self.state.region.local(type_);
                self.give_value(&mut reader.sequence, binding)?;
                let value = self.state.evaluate(
                    &self.work,
                    closure.instance,
                    value,
                    reader.sequence.inside(),
                )?;
                // A label's parameters are variables of the types its
                // type gives them.
                let mut parameters = Vec::new();
                if let Some(names) = names {
                    let mut telescope = self.telescope(type_).map_err(|refusal| match refusal {
                        crate::rules::run::Refusal::Wrong(wrong)
                        | crate::rules::run::Refusal::Differs(wrong, _) => wrong,
                        crate::rules::run::Refusal::Stuck(_) => Wrong::Malformed,
                    })?;
                    for name in names {
                        let parameter = self.parameter(&telescope)?;
                        let variable = self.state.region.local(parameter);
                        self.give(&mut telescope, variable)?;
                        self.give_value(&mut reader.sequence, variable)?;
                        parameters.push((name, variable));
                    }
                }
                Ok(Some(StatementShape::Join {
                    name,
                    type_,
                    value,
                    ends,
                    binding,
                    parameters,
                }))
            }
            SequenceStatement::Open { value, names } => {
                let names: Vec<Option<String>> = (0..names.len())
                    .map(|at| text(self, names.get(at)))
                    .collect();
                let value = self
                    .state
                    .evaluate(&self.work, closure.instance, value, inside)?;
                let value = self.force(value)?;
                if let Value::Tuple(_) = value {
                    // A tuple has no type to be found by, so it is not
                    // written as the value a statement opens.
                    for field in 0..names.len() {
                        let field = self.state.project(&self.work, value, field as u32)?;
                        self.give_value(&mut reader.sequence, field)?;
                    }
                    return Ok(Some(StatementShape::Fields));
                }
                let mut record = self
                    .record_of(value)?
                    .filter(|record| record.fields() as usize == names.len());
                let mut bindings = Vec::with_capacity(names.len());
                for field in 0..names.len() {
                    let type_ = match record.as_mut().and_then(|record| record.telescope.as_mut()) {
                        Some(telescope) => self.parameter(telescope)?,
                        None => Value::sort(None),
                    };
                    let projected = self.state.project(&self.work, value, field as u32)?;
                    let binding = self.give_name(&mut reader.sequence, type_, projected)?;
                    if let Some(telescope) =
                        record.as_mut().and_then(|record| record.telescope.as_mut())
                    {
                        self.give(telescope, binding)?;
                    }
                    bindings.push(binding);
                }
                Ok(Some(StatementShape::Open {
                    value,
                    names,
                    bindings,
                }))
            }
            SequenceStatement::Take {
                value,
                type_,
                constructor,
                names,
                hypotheses,
                others,
                default,
            } => {
                let names: Vec<Option<String>> = (0..names.len())
                    .map(|at| text(self, names.get(at)))
                    .collect();
                let hypotheses: Vec<luminus_terms::Term> = hypotheses.iter().collect();
                let others: Vec<(u32, luminus_terms::Branch)> = others.iter().collect();
                let arms = Arms {
                    sequence: closure,
                    cursor: at,
                    inside,
                };
                let value = self
                    .state
                    .evaluate(&self.work, closure.instance, value, inside)?;
                let value = self.force(value)?;
                if let Some((number, given)) = self.state.taken(&self.work, value)? {
                    if number != constructor {
                        let (arm, branch) = crate::rules::evaluate::other_arm(
                            |number| {
                                others
                                    .binary_search_by_key(&number, |other| other.0)
                                    .ok()
                                    .map(|found| others[found].1)
                            },
                            default,
                            number,
                        )
                        .ok_or(Wrong::Malformed)?;
                        let branch_fields = self
                            .state
                            .branch_form(&self.work, closure.instance, branch)
                            .fields();
                        let fields = (given.count as usize)
                            .checked_sub(branch_fields)
                            .ok_or(Wrong::Malformed)?;
                        let values: Vec<_> = (fields as u32..given.count)
                            .map(|at| self.state.region.value(given.start + at))
                            .collect::<Option<_>>()
                            .ok_or(Wrong::Malformed)?;
                        return Ok(Some(StatementShape::Other(
                            self.other_branch(&arms, arm, &values)?.0,
                        )));
                    }
                    let parameters = (given.count as usize)
                        .checked_sub(names.len() - hypotheses.len())
                        .ok_or(Wrong::Malformed)?;
                    for field in parameters as u32..given.count {
                        let field = self.state.region.value(given.start + field);
                        self.give_value(&mut reader.sequence, field.ok_or(Wrong::Malformed)?)?;
                    }
                    self.stated_hypotheses(closure.instance, &hypotheses, &mut reader.sequence)?;
                    return Ok(Some(StatementShape::Fields));
                }
                // The fields of the constructor at the type of the value,
                // where that type is found.
                let mut telescope = match self.matched_type(value)? {
                    Some(type_) => match self.weak_head(type_)? {
                        Value::Rigid(former) => {
                            let former = self.state.region.rigids[former.0];
                            match self.state.constructor_mention(
                                &self.work,
                                former.mention,
                                constructor as usize,
                            ) {
                                Some(mention) => self.fields_of(former, mention)?.0,
                                None => None,
                            }
                        }
                        _ => None,
                    },
                    None => None,
                };
                let mut bindings = Vec::with_capacity(names.len());
                for _ in 0..names.len() - hypotheses.len() {
                    let type_ = match &telescope {
                        Some(telescope) => self.parameter(telescope)?,
                        None => Value::sort(None),
                    };
                    let variable = self.state.region.local(type_);
                    self.give_value(&mut reader.sequence, variable)?;
                    if let Some(telescope) = &mut telescope {
                        self.give(telescope, variable)?;
                    }
                    bindings.push(variable);
                }
                bindings.extend(self.stated_hypotheses(
                    closure.instance,
                    &hypotheses,
                    &mut reader.sequence,
                )?);
                let others: Vec<(u32, usize)> = others
                    .iter()
                    .map(|&(number, branch)| {
                        let form = self.state.branch_form(&self.work, closure.instance, branch);
                        (number, form.fields())
                    })
                    .collect();
                let type_ = self
                    .state
                    .evaluate(&self.work, closure.instance, type_, inside)?;
                Ok(Some(StatementShape::Take {
                    value,
                    type_,
                    constructor,
                    names,
                    bindings,
                    hypotheses: hypotheses.len(),
                    others,
                    default: default.is_some(),
                    arms,
                }))
            }
        }
    }

    /// Gives a sequence a new variable for each hypothesis a statement
    /// states, of the type stated for it under the names before it.
    fn stated_hypotheses(
        &mut self,
        instance: Instance,
        types: &[luminus_terms::Term],
        sequence: &mut crate::rules::typing::Names,
    ) -> Result<Vec<Value>, Wrong> {
        let mut variables = Vec::with_capacity(types.len());
        for &type_ in types {
            let inside = sequence.inside();
            let type_ = self.state.argument(&self.work, instance, type_, inside)?;
            let variable = self.state.region.local(type_);
            self.give_value(sequence, variable)?;
            variables.push(variable);
        }
        Ok(variables)
    }

    /// The result of a sequence whose statements were all read, not
    /// evaluated.
    ///
    /// # Errors
    ///
    /// `Malformed` where a statement is left.
    pub fn sequence_result(&self, reader: &SequenceReader) -> Result<Body, Wrong> {
        let closure = reader.closure;
        let Form::Sequence { statements, result } =
            self.state.form(&self.work, closure.instance, closure.term)
        else {
            return Err(Wrong::Malformed);
        };
        if statements.read(reader.cursor).is_some() {
            return Err(Wrong::Malformed);
        }
        Ok(Body(ClosureNode {
            instance: closure.instance,
            term: result,
            environment: reader.sequence.inside(),
        }))
    }
}

impl<'s> Check<'s> {
    pub(crate) fn closure_of(&self, telescope: &Telescope) -> ClosureNode {
        self.state.region.closures[telescope.closure().0]
    }

    /// Whether a reading is that of the block in work.
    #[must_use]
    pub fn is_root(&self, instance: Instance) -> bool {
        instance == self.state.root
    }
}

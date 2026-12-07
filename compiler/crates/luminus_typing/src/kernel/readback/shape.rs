//! A value read one level deep, for whoever writes a value back as a term.
//!
//! The rules never read a value this way: it compares values and types
//! terms. A checker does, to write the solution of an unknown and the
//! type it found for a definition. Each reading is O(1), but a `shape`
//! first computes what is suspended at the head of the value.
//!
//! The body of a function, a motive and a branch are read as a `Body`, a
//! term in its environment that is not evaluated yet. One that is a
//! sequence is read statement by statement, each name a binding, so that
//! whoever writes it back writes a sequence and not its result with every
//! name replaced: O(1) for each statement. A case that waits, a `match`
//! or a binding with a rest, is read where its sequence stopped, the
//! case first, each of its arms through `Check::case_branch`.
//!
//! tidy(as_it_stands): the shape of a value as it stands, one level deep: the reading whoever
//! writes a value back reads it through (`quote.rs`), which writes an unknown as itself

use luminus_conversion::layer::Aside;
use luminus_conversion::layer::HoldsConversionKept;
use luminus_conversion::layer::HoldsConverting;
use luminus_conversion::rules_only::ConstructorsForRules;
use luminus_conversion::rules_only::EqualityForRules;
use luminus_conversion::rules_only::HeldForRules;
use luminus_conversion::rules_only::OpenedForRules;
use luminus_conversion::rules_only::TelescopeForRules;
use luminus_conversion::weak_head::SettledHead;
use luminus_count::layer::HoldsCountKept;
use luminus_terms::ConstructorNumber;
use luminus_terms::Unknown;
use luminus_work::layer::HoldsWork;
use std::sync::Arc;

use luminus_terms::{
    Among, Block, CaseAt, Class, Form, Index, Inside, Member, SequenceStatement, Site,
    StatementCursor, Target,
};

use crate::kernel::layer::Typing;
use crate::kernel::scope::Names;
use crate::value::{
    Arguments, Closure, ClosureNode, ConstructedNode, Elimination, Environment, Head, Instance,
    ListItems, Literal, LiteralNode, Local, Neutral, Value,
};
use luminus_conversion::telescope::Telescope;
use luminus_terms::Default;
use luminus_work::layer::Nesting;
use luminus_work::run::{Refusal, Wrong};

/// A member as a mention reads it: its block and the reading of that
/// block (`luminus_values`, `environment.rs`, `Mention`).
#[derive(Clone, Copy, Debug)]
pub struct Mentioned<'s> {
    /// The block of the member; none for the block in work.
    pub block: Option<&'s Arc<Block>>,
    pub member: Member,
    pub(super) reading: Instance,
}

/// The body of a branch, and the variables of its hypotheses.
pub(crate) type BranchBody = (Body, Vec<Local>);

/// A value, one level deep.
#[derive(Clone, Copy, Debug)]
pub enum Shape<'s> {
    Sort(Option<Class>, luminus_conversion::level::Found),
    /// Read through `Check::open`.
    FunctionType,
    /// Read through `Check::open`.
    Function,
    /// Read through `Check::open`: its fields are its binders.
    TupleType,
    /// A value of a tuple type, with its fields.
    Tuple(Arguments),
    /// A former or a declared member, with its arguments once it is
    /// called.
    Rigid(Mentioned<'s>, Option<Arguments>),
    /// A constructor at the parameters of its type and its fields: its
    /// number, parameters and fields are read off the node
    /// (`ConstructedNode`), and no reader asks its declaration.
    Constructed(Mentioned<'s>, ConstructedNode),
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

impl<'s> Shape<'s> {
    /// The unknown a value is, with no solution, and the environment it
    /// is read in. O(1).
    #[must_use]
    pub fn unknown(self) -> Option<(Unknown, Environment)> {
        match self {
            Self::Unknown {
                unknown,
                environment,
            } => Some((unknown, environment)),
            Self::Sort(..)
            | Self::FunctionType
            | Self::Function
            | Self::TupleType
            | Self::Tuple(_)
            | Self::Rigid(..)
            | Self::Constructed(..)
            | Self::Local(_)
            | Self::Neutral(_)
            | Self::Literal(_) => None,
        }
    }

    /// The local a value is, as it stands. O(1).
    #[must_use]
    pub fn local(self) -> Option<Local> {
        match self {
            Self::Local(local) => Some(local),
            Self::Sort(..)
            | Self::FunctionType
            | Self::Function
            | Self::TupleType
            | Self::Tuple(_)
            | Self::Rigid(..)
            | Self::Constructed(..)
            | Self::Unknown { .. }
            | Self::Neutral(_)
            | Self::Literal(_) => None,
        }
    }

    /// The neutral a value is, as it stands. O(1).
    #[must_use]
    pub fn neutral(self) -> Option<Neutral> {
        match self {
            Self::Neutral(neutral) => Some(neutral),
            Self::Sort(..)
            | Self::FunctionType
            | Self::Function
            | Self::TupleType
            | Self::Tuple(_)
            | Self::Rigid(..)
            | Self::Constructed(..)
            | Self::Local(_)
            | Self::Unknown { .. }
            | Self::Literal(_) => None,
        }
    }

    /// The number or the list a value is. O(1).
    #[must_use]
    pub fn literal(self) -> Option<Literal> {
        match self {
            Self::Literal(literal) => Some(literal),
            Self::Sort(..)
            | Self::FunctionType
            | Self::Function
            | Self::TupleType
            | Self::Tuple(_)
            | Self::Rigid(..)
            | Self::Constructed(..)
            | Self::Local(_)
            | Self::Unknown { .. }
            | Self::Neutral(_) => None,
        }
    }

    /// The fields of a value of a tuple type. O(1).
    #[must_use]
    pub fn tuple(self) -> Option<Arguments> {
        match self {
            Self::Tuple(fields) => Some(fields),
            Self::Sort(..)
            | Self::FunctionType
            | Self::Function
            | Self::TupleType
            | Self::Rigid(..)
            | Self::Constructed(..)
            | Self::Local(_)
            | Self::Unknown { .. }
            | Self::Neutral(_)
            | Self::Literal(_) => None,
        }
    }

    /// The member applied, of every kind, with its arguments: a former, a
    /// declared member or a constructor. None for any other shape. For a
    /// reader of every member applied alike, as one that writes the value
    /// again or walks its parts; a reader of one kind matches its
    /// variant. O(1).
    #[must_use]
    pub fn member_applied(self) -> Option<(Mentioned<'s>, Option<Arguments>)> {
        match self {
            Self::Rigid(mentioned, arguments) => Some((mentioned, arguments)),
            Self::Constructed(mentioned, node) => Some((mentioned, node.as_member().arguments())),
            Self::Sort(..)
            | Self::FunctionType
            | Self::Function
            | Self::TupleType
            | Self::Tuple(_)
            | Self::Local(_)
            | Self::Unknown { .. }
            | Self::Neutral(_)
            | Self::Literal(_) => None,
        }
    }
}

impl<'s> HeadShape<'s> {
    /// The unknown at the head of a neutral, and the environment it is
    /// read in. O(1).
    #[must_use]
    pub fn unknown(self) -> Option<(Unknown, Environment)> {
        match self {
            Self::Unknown {
                unknown,
                environment,
            } => Some((unknown, environment)),
            Self::Local(_)
            | Self::Definition(_)
            | Self::Cast { .. }
            | Self::Member(_)
            | Self::Unopened(_)
            | Self::Ap { .. }
            | Self::Join { .. }
            | Self::Decided(_) => None,
        }
    }

    /// The variable at the head of a neutral. O(1).
    #[must_use]
    pub fn local(self) -> Option<Local> {
        match self {
            Self::Local(local) => Some(local),
            Self::Unknown { .. }
            | Self::Definition(_)
            | Self::Cast { .. }
            | Self::Member(_)
            | Self::Unopened(_)
            | Self::Ap { .. }
            | Self::Join { .. }
            | Self::Decided(_) => None,
        }
    }

    /// The definition a neutral is a call of. O(1).
    #[must_use]
    pub fn definition(self) -> Option<Mentioned<'s>> {
        match self {
            Self::Definition(mentioned) => Some(mentioned),
            Self::Local(_)
            | Self::Unknown { .. }
            | Self::Cast { .. }
            | Self::Member(_)
            | Self::Unopened(_)
            | Self::Ap { .. }
            | Self::Join { .. }
            | Self::Decided(_) => None,
        }
    }

    /// The member with no body at the head of a neutral, at its arguments.
    /// O(1).
    #[must_use]
    pub fn member(self) -> Option<Value> {
        match self {
            Self::Member(member) => Some(member),
            Self::Local(_)
            | Self::Unknown { .. }
            | Self::Definition(_)
            | Self::Cast { .. }
            | Self::Unopened(_)
            | Self::Ap { .. }
            | Self::Join { .. }
            | Self::Decided(_) => None,
        }
    }
}

impl EliminationShape {
    /// The arguments a neutral is applied to, where it is a call. O(1).
    #[must_use]
    pub fn arguments(self) -> Option<Arguments> {
        match self {
            Self::Apply(arguments) => Some(arguments),
            Self::Case(..) | Self::Project(_) | Self::Address(..) => None,
        }
    }

    /// The case that takes a neutral apart, its sequence and its cursor. O(1).
    #[must_use]
    pub fn case(self) -> Option<(Closure, u32)> {
        match self {
            Self::Case(sequence, cursor) => Some((sequence, cursor)),
            Self::Apply(_) | Self::Project(_) | Self::Address(..) => None,
        }
    }

    /// The field a neutral is read at, where it is a projection. O(1).
    #[must_use]
    pub fn projection(self) -> Option<u32> {
        match self {
            Self::Project(field) => Some(field),
            Self::Apply(_) | Self::Case(..) | Self::Address(..) => None,
        }
    }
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
    /// The values of a list of the type `of`.
    List { of: Value, items: ListShape },
}

/// The values a list holds: each item, or one item taken a closed number
/// of times above zero (`luminus_values`, `ListItems`).
#[derive(Clone, Debug)]
pub enum ListShape {
    Each(Arguments),
    Repeated { item: Value, count: Vec<u32> },
}

impl LiteralShape {
    /// The values of a list: its type and its items. O(1).
    #[must_use]
    pub fn list(self) -> Option<(Value, ListShape)> {
        match self {
            Self::List { of, items } => Some((of, items)),
            Self::Natural { .. } | Self::Offset { .. } | Self::Word { .. } => None,
        }
    }
}

/// A shape and the value it is of, forced.
type Shaped<'s> = (Shape<'s>, Value);

/// A function and the arguments it is applied to (`Check::application`).
type Application = (Value, Vec<Value>);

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
        seen: Option<crate::value::Seen>,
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
// tidy(asked_whole): a question of `EliminationShape`
pub enum EliminationShape {
    Apply(Arguments),
    /// The case that takes the neutral apart, its sequence stopped at
    /// the cursor, read from there on through `stopped_sequence`.
    Case(Closure, u32),
    /// The field of that number.
    Project(u32),
    /// The address of a field, or the view of the address at values, of
    /// the type the closure is.
    Address(Closure, crate::value::Addressed),
}

/// A term in its environment, not evaluated yet: the body of a function,
/// a motive, a branch, or the result of a sequence.
#[derive(Clone, Copy, Debug)]
pub struct Body(ClosureNode);

/// A body, one level deep.
#[derive(Clone, Copy, Debug)]
pub(super) enum BodyShape {
    Value(Value),
    /// A sequence, read through `Check::next_statement` and then
    /// `Check::sequence_result`.
    Sequence(SequenceReader),
}

/// A sequence being read statement by statement.
#[derive(Clone, Copy, Debug)]
pub(super) struct SequenceReader {
    closure: ClosureNode,
    sequence: Names,
    cursor: StatementCursor,
    /// The value the case the reader stands at waits on, where the reader
    /// is of a case that waits: the first statement read takes it.
    waits: Option<Value>,
}

/// What a case holds, with nothing borrowed, as `CaseAt` holds it: a
/// `match`, its scrutinee, its motive and its arms; or a statement, its
/// scrutinee, its motive, its branches, its default branch, and the
/// constructor, the names and the types of the hypotheses of its rest.
enum CaseHeld {
    Match {
        scrutinee: luminus_terms::Term,
        motive: luminus_terms::Branch,
        arms: ArmsShape,
    },
    Statement {
        scrutinee: luminus_terms::Term,
        motive: luminus_terms::Branch,
        branches: Vec<(ConstructorNumber, luminus_terms::Branch, usize)>,
        default: Option<luminus_terms::Branch>,
        rest: (
            ConstructorNumber,
            Vec<Option<luminus_terms::Name>>,
            Vec<luminus_terms::Term>,
        ),
    },
}

impl CaseHeld {
    /// What a case holds, `fields` giving how many fields a branch binds.
    fn of(case: CaseAt<'_>, fields: impl Fn(luminus_terms::Branch) -> usize) -> Self {
        let own = |branches: luminus_terms::Branches<'_>| -> Vec<_> {
            branches
                .iter()
                .map(|(number, branch)| (number, branch, fields(branch)))
                .collect()
        };
        match case {
            CaseAt::Match(case) => Self::Match {
                scrutinee: case.scrutinee.term(),
                motive: case.motive,
                arms: match case.arms {
                    luminus_terms::Arms::Constructors { branches, default } => {
                        ArmsShape::Constructors {
                            branches: own(branches),
                            default,
                        }
                    }
                    luminus_terms::Arms::Quotient { class, respects } => ArmsShape::Quotient {
                        class: (class, fields(class)),
                        respects,
                    },
                },
            },
            CaseAt::Statement(take) => Self::Statement {
                scrutinee: take.scrutinee.term(),
                motive: take.motive,
                branches: own(take.branches),
                default: take.default,
                rest: (
                    take.rest.constructor,
                    (0..take.rest.names.len())
                        .map(|at| take.rest.names.get(at))
                        .collect(),
                    take.rest.hypotheses.iter().collect(),
                ),
            },
        }
    }
}

/// What takes each constructor of a `match` read, as `Arms` of the
/// terms, each branch with how many fields it binds.
#[derive(Clone, Debug)]
pub(super) enum ArmsShape {
    /// The branch of each constructor that has one, in order, and the
    /// default branch.
    Constructors {
        branches: Vec<(ConstructorNumber, luminus_terms::Branch, usize)>,
        default: Option<luminus_terms::Branch>,
    },
    /// The branch of the one constructor of a class of a quotient, and
    /// the proof that it gives one value for related values.
    Quotient {
        class: (luminus_terms::Branch, usize),
        respects: luminus_terms::Branch,
    },
}

/// The branch that takes the constructor of a number among the branches
/// of a case and its default: none where nothing does.
fn taking(
    branches: &[(ConstructorNumber, luminus_terms::Branch, usize)],
    default: Option<luminus_terms::Branch>,
    number: ConstructorNumber,
) -> Option<luminus_terms::Branch> {
    match branches.binary_search_by_key(&number, |own| own.0) {
        Ok(found) => Some(branches[found].1),
        Err(_) => default,
    }
}

/// How a join point read ends (`luminus_terms`, `Ends`): the positions
/// its calls go down by, unbounded, or a label, whose parameters the
/// statement read binds after its name.
#[derive(Clone, Debug)]
pub(super) enum JoinShape {
    Order(Vec<u32>),
    Unbounded,
    Label,
}

/// A statement of a sequence read, with the bindings made for its names.
#[derive(Clone, Debug)]
pub(super) enum StatementShape {
    Bind {
        name: Option<String>,
        mark: Option<Class>,
        constant: bool,
        type_: Value,
        value: Value,
        binding: Local,
    },
    Open {
        value: Value,
        names: Vec<Option<String>>,
        bindings: Vec<Local>,
    },
    /// A `match` that takes apart a value which waits: its motive and
    /// its arms are read through `Check::case_branch`.
    Match {
        value: Value,
        arms: ArmsShape,
        case: Arms,
    },
    /// A statement that takes apart a value which waits: the names of its
    /// rest are variables, and its motive and its branches are read
    /// through `Check::case_branch`.
    Case {
        value: Value,
        rest: RestShape,
        /// The constructors that have a branch, each with its branch and
        /// how many fields it binds, in order.
        branches: Vec<(ConstructorNumber, luminus_terms::Branch, usize)>,
        default: Option<luminus_terms::Branch>,
        case: Arms,
    },
    /// A statement that binds a join point: its name is a variable,
    /// which its function, read under that name, calls. A label's value
    /// is its entry, and its parameters are variables after its name.
    Join {
        name: Option<String>,
        type_: Value,
        value: Value,
        ends: JoinShape,
        binding: Local,
        parameters: Vec<(Option<String>, Local)>,
    },
    /// A statement that opens a tuple written out, or takes apart a
    /// value written with its constructor: each name is that field
    /// itself, and there is nothing to write.
    Fields,
    /// A statement that takes apart a value written with another
    /// constructor: the sequence is the branch of that one.
    Other(Body),
}

/// The rest of a case read: its constructor, and its names, each a
/// variable, the last of which are hypotheses.
#[derive(Clone, Debug)]
pub(super) struct RestShape {
    pub(super) constructor: ConstructorNumber,
    pub(super) names: Vec<Option<String>>,
    pub(super) bindings: Vec<Local>,
    /// How many of the last names are hypotheses.
    pub(super) hypotheses: usize,
}

/// The arms of a case read: its sequence, its cursor, the environment
/// it stands in, and its motive.
#[derive(Clone, Copy, Debug)]
pub(super) struct Arms {
    sequence: ClosureNode,
    cursor: StatementCursor,
    inside: Environment,
    motive: luminus_terms::Branch,
}

impl Arms {
    /// The environment the case stands in, where its arms are read.
    #[must_use]
    pub(super) fn inside(&self) -> Environment {
        self.inside
    }

    #[must_use]
    pub(super) fn motive(&self) -> luminus_terms::Branch {
        self.motive
    }
}

/// What a binder says beside its type.
#[derive(Clone, Debug)]
pub struct BinderShape {
    pub name: Option<String>,
    pub mark: Option<Class>,
    pub constant: bool,
    pub default: DefaultShape,
}

/// What a call that leaves a binder out gets for it, a given default as
/// its value under the binders before it.
#[derive(Clone, Copy, Debug)]
pub enum DefaultShape {
    Written,
    Found,
    Given(Value),
}

impl<'s> Typing<'s> {
    fn mentioned(&self, mention: crate::value::Mention) -> Mentioned<'s> {
        Mentioned {
            block: self.state().block_of(mention.global()),
            member: mention.global().member(),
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
        let value = self.evaluating(|machine, work| machine.force(work, value))?;
        if let Some(node) = value.as_it_stands().application(self.state().region()) {
            return Ok(node
                .arguments()
                .is_none()
                .then(|| self.mentioned(node.mention())));
        }
        Ok(match value {
            Value::Neutral(neutral) => {
                let node = self.state().region()[neutral];
                match (node.head(), node.of(), node.elimination()) {
                    (crate::value::Head::Definition(mention), None, None) => {
                        Some(self.mentioned(mention))
                    }
                    _ => None,
                }
            }
            // A member applied is read above.
            Value::Rigid(_)
            | Value::Constructed(_)
            | Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        })
    }

    /// A value one level deep, and the value forced, which is the one the
    /// shape is of.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn shape(&mut self, value: Value) -> Result<Shaped<'s>, Wrong> {
        let value = self.converting().force(value)?;
        if let Some(node) = value
            .as_it_stands()
            .constructor_applied(self.state().region())
        {
            let shape = Shape::Constructed(self.mentioned(node.mention()), node);
            return Ok((shape, value));
        }
        if let Some(node) = value.as_it_stands().member_applied(self.state().region()) {
            let shape = Shape::Rigid(self.mentioned(node.mention()), node.arguments());
            return Ok((shape, value));
        }
        let shape = match value {
            Value::Sort(class, level) => Shape::Sort(class, level),
            // A row type is read as the function type it is.
            Value::FunctionType(_) | Value::Over(_) => Shape::FunctionType,
            Value::Function(_) => Shape::Function,
            Value::TupleType(_) => Shape::TupleType,
            Value::Tuple(tuple) => Shape::Tuple(self.state().region()[tuple].fields()),
            Value::Local(local) => Shape::Local(local),
            Value::Unknown(flexible) => {
                let flexible = self.state().region()[flexible];
                let (unknown, environment) = (flexible.unknown(), flexible.environment());
                Shape::Unknown {
                    unknown,
                    environment,
                }
            }
            Value::Neutral(neutral) => Shape::Neutral(neutral),
            Value::Literal(literal) => Shape::Literal(literal),
            // A member applied is read above.
            Value::Rigid(_) | Value::Constructed(_) | Value::Suspended(_) => {
                return Err(Wrong::malformed());
            }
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
    ) -> Result<Option<Value>, luminus_work::run::Wrong> {
        let value = self.converting().force(value)?;
        Ok(self.state().sized_cells(value))
    }

    /// A value at its weak head, a literal as the constructor it stands
    /// for: a number of the `Natural` and a list one constructor at a
    /// time. A value is asked for a constructor here, so a held definition
    /// opens whatever its arguments, as against a value of another head
    /// (`luminus_conversion`, `held.rs`, `held_step`). O(1) beside the weak head, the words
    /// of a number aside.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn constructor_written(&mut self, value: Value) -> Result<Value, luminus_work::run::Wrong> {
        let mut weak = self.converting().weak_head(value)?;
        while let Some(neutral) = weak.as_it_stands().neutral()
            && let Some(step) = self.converting().held_step(neutral, true)?
        {
            weak = self.converting().weak_head(step)?;
        }
        Ok(self.evaluating(|machine, work| machine.constructor_form(work, weak))?)
    }

    /// A closed number of the `Natural` `of`, the former, `words` its
    /// magnitude, the lowest first; none where `of` is no former.
    ///
    /// # Errors
    ///
    /// `Bound` where the number cannot be held.
    pub fn natural_of(&mut self, of: Value, words: &[u32]) -> Result<Option<Value>, Wrong> {
        let Ok(Some(rigid)) = self
            .evaluating(|machine, work| machine.force(work, of))
            .map(|forced| forced.as_it_stands().rigid())
        else {
            return Ok(None);
        };
        Ok(self.state_mut().number(rigid, words).map(Some)?)
    }

    /// A number or a list, one level deep. O(the words of a number).
    #[must_use]
    pub fn literal(&self, literal: Literal) -> LiteralShape {
        let region = self.state().region();
        match region[literal] {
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
            LiteralNode::List { of, items } => LiteralShape::List {
                of: Value::Rigid(of),
                items: match items {
                    ListItems::Each(items) => ListShape::Each(items),
                    ListItems::Repeated { item, count } => ListShape::Repeated {
                        item,
                        count: region.words(count).to_vec(),
                    },
                },
            },
        }
    }

    #[must_use]
    pub fn neutral(&self, neutral: Neutral) -> NeutralShape<'s> {
        let node = self.state().region()[neutral];
        NeutralShape {
            head: match node.head() {
                Head::Local(local) => HeadShape::Local(local),
                Head::Unknown(flexible) => {
                    let flexible = self.state().region()[flexible];
                    let (unknown, environment) = (flexible.unknown(), flexible.environment());
                    HeadShape::Unknown {
                        unknown,
                        environment,
                    }
                }
                Head::Definition(mention) => HeadShape::Definition(self.mentioned(mention)),
                Head::Cast(cast) => {
                    let cast = self.state().region()[cast];
                    HeadShape::Cast {
                        from: cast.from(),
                        to: cast.to(),
                        value: cast.value(),
                        proof: cast.proof(),
                        seen: cast.seen(),
                    }
                }
                Head::Member(rigid) => HeadShape::Member(Value::Rigid(rigid)),
                Head::Join(sequence, cursor) => HeadShape::Join { sequence, cursor },
                Head::Decided(closure) => HeadShape::Decided(closure),
                Head::Unopened(closure) => HeadShape::Unopened(closure),
                Head::Ap(ap) => {
                    let ap = self.state().region()[ap];
                    HeadShape::Ap {
                        family: ap.family(),
                        left: ap.left(),
                        right: ap.right(),
                        proof: ap.proof(),
                    }
                }
            },
            of: node.of(),
            elimination: node.elimination().map(|elimination| match elimination {
                Elimination::Apply(arguments) => EliminationShape::Apply(arguments),
                Elimination::Case(closure, cursor) => EliminationShape::Case(closure, cursor),
                Elimination::Project(field) => EliminationShape::Project(field),
                Elimination::Address(type_, addressed) => {
                    EliminationShape::Address(type_, addressed)
                }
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
        Ok(self.evaluating(|machine, work| machine.unfolded(work, neutral))?)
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
        // A member applied of every kind is called again.
        let forced = self.converting().force(value)?;
        let Some(node) = forced.as_it_stands().application(self.state().region()) else {
            return Ok(None);
        };
        match node.arguments() {
            Some(held) if held.count() as usize == arguments.len() => {}
            _ => return Ok(None),
        }
        let arguments = self.converting().values(arguments);
        Ok(Some(self.evaluating(|machine, work| {
            machine.member_at(
                work,
                crate::value::RigidNode::new(node.mention(), Some(arguments)),
            )
        })?))
    }

    /// The mention the reading of a block stands under; none for the
    /// block in work.
    #[must_use]
    pub(super) fn under_mention(&self, instance: Instance) -> Option<(Instance, Option<Site>)> {
        self.state().under(instance)
    }

    /// The type of a variable of the check.
    #[must_use]
    pub fn local_type(&self, local: Local) -> Value {
        self.state().region()[local].type_()
    }

    /// Whether a local is the name of a join point (`join.rs`), which is
    /// never a value: it stands only as a callee, and inside its own
    /// function a call of it is the recursion of the body in work.
    #[must_use]
    pub fn is_join_point(&self, local: Local) -> bool {
        matches!(
            self.state().region()[local].origin(),
            crate::value::Origin::Join { .. }
        )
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
        match self.converting().settled_forced(value)?.head() {
            SettledHead::FunctionType(closure)
            | SettledHead::Function(closure)
            | SettledHead::TupleType(closure) => Ok(self.converting().telescope_of(closure)?),
            SettledHead::Over(over) => Ok(self.converting().over_telescope(over)?),
            SettledHead::Sort(..)
            | SettledHead::Rigid(_)
            | SettledHead::Constructed(_)
            | SettledHead::Tuple(_)
            | SettledHead::Local(_)
            | SettledHead::Neutral(_)
            | SettledHead::Literal(_) => Err(Wrong::NotAFunction.into()),
        }
    }

    /// What the next binder of a telescope says beside its type: its name,
    /// its mark, and its default under the values given so far.
    ///
    /// # Errors
    ///
    /// `ArgumentCount` where every binder has a value.
    pub fn binder_shape(&mut self, telescope: &Telescope) -> Result<BinderShape, Wrong> {
        let binder = self.converting().next_binder(telescope)?;
        let closure = self.state().region()[telescope.closure()];
        let name = binder
            .name
            .map(|name| self.state().text(self.work(), closure, name).to_owned());
        Ok(BinderShape {
            name,
            mark: binder.mark,
            constant: binder.constant,
            default: self.default_of(telescope)?,
        })
    }

    /// The type a member is declared at, read before the member is
    /// mentioned, with nothing counted, for whoever weighs how to write a
    /// mention. A check that keeps the levels of the block it writes
    /// reads it at a site of its own (`member_site`), so its levels have
    /// names and a rule given the type compares them; any other reads it
    /// at no site.
    ///
    /// # Errors
    ///
    /// `Undeclared` where the member has no type yet.
    pub fn declared_type_of(&mut self, target: Target) -> luminus_work::run::Rule<Value> {
        if self.conversion_kept().keeps_facts() {
            let site = self.member_site(target)?;
            self.count_kept_mut().enter_erased();
            let type_ = self.mention_type(target, site);
            self.count_kept_mut().leave();
            return type_;
        }
        let root = self.state().root();
        let global = self.evaluating(|machine, work| machine.resolve(work, root, target));
        Ok(self.evaluating(|machine, work| machine.type_by_rule(work, global))?)
    }

    /// The type a member gives, for the words of a message: its declared
    /// type read at no site, since a message decides nothing of its
    /// levels, and where that is a function type its result over a new
    /// variable for each binder. O(the binders).
    ///
    /// # Errors
    ///
    /// `Undeclared` where the member has no type yet, and what reading
    /// the type refuses.
    pub fn given_type_for_words(&mut self, target: Target) -> luminus_work::run::Rule<Value> {
        let root = self.state().root();
        let global = self.evaluating(|machine, work| machine.resolve(work, root, target));
        let type_ = self.evaluating(|machine, work| machine.type_by_rule(work, global))?;
        if self
            .converting()
            .weak_head(type_)?
            .as_it_stands()
            .function_type()
            .is_none()
        {
            return Ok(type_);
        }
        let mut telescope = self.converting().telescope(type_)?;
        self.open_binders(&mut telescope)?;
        Ok(self.converting().result(&telescope)?)
    }

    /// The first binder not given of a telescope whose type is, at its
    /// head, an unknown not solved, each binder before it a new variable:
    /// what a value there is of is not known yet. A lambda waits on it
    /// until the end of its statement (`luminus_checker`,
    /// `function.rs`). O(the binders), a weak head each.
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
            let type_ = self.converting().parameter(&telescope)?;
            // The unknown the binder's type waits on is the answer.
            match self.converting().settled_head(type_) {
                Ok(_) => {}
                Err(Refusal::Stuck(unknown)) => return Ok(Some((position, unknown))),
                Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
            }
            let variable = self.new_variable(type_);
            self.converting().give(&mut telescope, variable)?;
        }
        Ok(None)
    }

    /// The names of the binders of a telescope, given or not, in order.
    ///
    /// # Errors
    ///
    /// `Malformed` for a telescope of no function type.
    pub(crate) fn telescope_names(
        &self,
        telescope: &Telescope,
    ) -> Result<Vec<Option<String>>, Wrong> {
        let closure = self.state().region()[telescope.closure()];
        (0..telescope.count() as usize)
            .map(|position| {
                let binder = self.state().binder(self.work(), closure, position)?;
                Ok(binder
                    .name
                    .map(|name| self.state().text(self.work(), closure, name).to_owned()))
            })
            .collect()
    }

    /// The case a reader of a sequence stands at, and its arms.
    ///
    /// # Errors
    ///
    /// `Malformed` where the reader stands at no case.
    pub(super) fn arms_at(&self, reader: &SequenceReader) -> Result<Arms, Wrong> {
        let case = self
            .state()
            .case_at(self.work(), reader.closure, reader.cursor.word())?;
        Ok(Arms {
            sequence: reader.closure,
            cursor: reader.cursor,
            inside: reader.sequence.inside(),
            motive: case.motive(),
        })
    }

    /// The body of a function, once every binder has a value, not
    /// evaluated.
    ///
    /// # Errors
    ///
    /// `ArgumentCount` where a binder has none.
    pub(super) fn body(&self, telescope: &Telescope) -> Result<Body, Wrong> {
        if telescope.given() != telescope.count() {
            return Err(Wrong::ArgumentCount);
        }
        let node = self.state().region()[telescope.closure()];
        let (_, _, Some(term)) = self.state().shape(self.work(), node)? else {
            return Err(Wrong::malformed());
        };
        Ok(Body(ClosureNode::new(
            node.instance(),
            term,
            luminus_conversion::layer::Converting::inside(telescope),
        )))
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
        let forced = self.converting().force(value)?;
        let (function, arguments) = match forced.as_it_stands().application(self.state().region()) {
            Some(node) => {
                let Some(arguments) = node.arguments() else {
                    return Ok(None);
                };
                let alone =
                    self.evaluating(|machine, work| machine.member_at(work, node.at(None)))?;
                (alone, arguments)
            }
            None => match forced {
                Value::Neutral(neutral) => {
                    let node = self.state().region()[neutral];
                    let Some(arguments) = node
                        .elimination()
                        .and_then(crate::value::Elimination::arguments)
                    else {
                        return Ok(None);
                    };
                    let function = match (node.eliminated(), node.head()) {
                        (Some(function), _) => function,
                        // A definition is called alone.
                        (None, head @ Head::Definition(_)) => {
                            self.state_mut().values().neutral(head, None, None)
                        }
                        (None, _) => return Ok(None),
                    };
                    (function, arguments)
                }
                // A member applied is read above.
                Value::Rigid(_)
                | Value::Constructed(_)
                | Value::Sort(..)
                | Value::FunctionType(_)
                | Value::Function(_)
                | Value::TupleType(_)
                | Value::Tuple(_)
                | Value::Local(_)
                | Value::Unknown(_)
                | Value::Suspended(_)
                | Value::Over(_)
                | Value::Literal(_) => return Ok(None),
            },
        };
        let values = (0..arguments.count())
            .map(|at| self.state().region().argument(arguments, at))
            .collect::<Option<Vec<_>>>()
            .ok_or(Wrong::malformed())?;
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
                Step::Unfold => self.converting().weak_head(value)?,
                Step::Function | Step::Argument(_) => {
                    let (function, mut arguments) =
                        self.application(value)?.ok_or(Wrong::malformed())?;
                    match step {
                        Step::Argument(position) => {
                            if *position as usize >= arguments.len() {
                                return Err(Wrong::malformed());
                            }
                            arguments.swap_remove(*position as usize)
                        }
                        Step::Unfold | Step::Function => function,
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
            let unfolded = self.converting().weak_head(value)?;
            return self.nested(|check| check.replaced(unfolded, rest, new));
        }
        let (mut function, mut arguments) = self.application(value)?.ok_or(Wrong::malformed())?;
        let at = match step {
            Step::Argument(position) => arguments
                .get_mut(*position as usize)
                .ok_or(Wrong::malformed())?,
            Step::Unfold | Step::Function => &mut function,
        };
        *at = self.nested(|check| check.replaced(*at, rest, new))?;
        let arguments = self.converting().values(&arguments);
        Ok(self.evaluating(|machine, work| machine.applied(work, function, arguments))?)
    }

    /// Whether an arm of a constructor of a case, its branch or its rest,
    /// states a hypothesis that reads the variable at `index` of the
    /// environment the case stands in: the equation of a scrutinee the
    /// rule did not refine, as a name a statement bound to a value. The
    /// default branch is not read: it states that the scrutinee is none
    /// of the other constructors whatever it is. Such a case was not typed
    /// with the variable refined, so it is written over the value, where
    /// the rule asks that equation again; over a new variable it would ask
    /// none. A walk of the types of the hypotheses as written, O(their
    /// nodes).
    fn states_equation_of(&mut self, arms: &Arms, index: Index) -> Result<bool, Wrong> {
        let instance = arms.sequence.instance();
        let case = self
            .state()
            .case_at(self.work(), arms.sequence, arms.cursor.word())?;
        // A term, and where it stands in the case.
        let mut work: Vec<(luminus_terms::Term, Inside)> = Vec::new();
        for branch in case.own().map(|(_, branch)| branch) {
            let form = self.state().branch_form(self.work(), instance, branch);
            let fields = form.fields() as u32;
            for (position, type_) in form.hypotheses.iter().enumerate() {
                work.push((type_, Inside::ROOT.under(fields + position as u32)));
            }
        }
        if let Some(rest) = case.rest() {
            let fields = (rest.names.len() - rest.hypotheses.len()) as u32;
            for (position, type_) in rest.hypotheses.iter().enumerate() {
                work.push((type_, Inside::ROOT.under(fields + position as u32)));
            }
        }
        while let Some((term, inside)) = work.pop() {
            self.state_mut().step()?;
            if let Some(read) = self.state().form(self.work(), instance, term).variable() {
                if inside.outside(read) == Some(index) {
                    return Ok(true);
                }
                continue;
            }
            self.state()
                .parts(self.work(), instance, term, &mut |part, binders| {
                    work.push((part, inside.under(binders)));
                });
        }
        Ok(false)
    }

    /// Where the case a sequence being read stands at takes apart a
    /// variable of its environment that now stands for a value that is no
    /// variable: the index of that variable. The rule refined the
    /// variable where it typed the case, and its arms may lean on that by
    /// conversion, so whoever writes the case back writes it over a
    /// variable again (`quote.rs`, `case_over_variable`).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub(super) fn taken_variable_at(
        &mut self,
        reader: &SequenceReader,
    ) -> Result<Option<Index>, Wrong> {
        let closure = reader.closure;
        let Some(case) = self
            .state()
            .form(self.work(), closure.instance(), closure.term())
            .case_at(reader.cursor.word())
        else {
            return Ok(None);
        };
        let Some(index) = self.variable_replaced(
            closure.instance(),
            case.scrutinee().term(),
            reader.sequence.inside(),
        )?
        else {
            return Ok(None);
        };
        let arms = self.arms_at(reader)?;
        Ok((!self.states_equation_of(&arms, index)?).then_some(index))
    }

    /// What the variable at `index` stands for where a reader stands, the
    /// case there takes apart: the value the case waits on, where the
    /// reader is of a case that waits, else the variable's value.
    ///
    /// # Errors
    ///
    /// `Malformed` where the environment has no such variable.
    pub(super) fn read_variable(
        &mut self,
        reader: &SequenceReader,
        index: Index,
    ) -> Result<Value, Wrong> {
        match reader.waits {
            Some(waits) => Ok(waits),
            None => Ok(self.state().lookup(reader.sequence.inside(), index)?),
        }
    }

    /// A reader with the variable at `index` standing for `value`, at the
    /// statement it stands at: its names copied, and the frames down to
    /// the variable where it is outside them. O(the names and the values
    /// of the frames copied).
    ///
    /// # Errors
    ///
    /// `Malformed` where the environment has no such variable.
    pub(super) fn reader_replacing(
        &mut self,
        reader: &SequenceReader,
        index: Index,
        value: Value,
    ) -> Result<SequenceReader, Wrong> {
        let names = &reader.sequence;
        let (given, frame, slots) = (names.given, names.frame, names.slots);
        let (outside, replaced) = match index.among(given) {
            Among::Outside(outer) => (
                self.state_mut().replaced(names.outside, outer, value)?,
                None,
            ),
            Among::Binder(position) => (names.outside, Some(position)),
        };
        let mut sequence = self.names(outside, slots as usize);
        for position in 0..given {
            let kept = match replaced == Some(position) {
                true => value,
                false => self
                    .state()
                    .region()
                    .frame_value(frame, position)
                    .ok_or(Wrong::malformed())?,
            };
            self.give_value(&mut sequence, kept)?;
        }
        Ok(SequenceReader {
            closure: reader.closure.in_environment(outside),
            sequence,
            cursor: reader.cursor,
            waits: None,
        })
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
    ) -> Result<Option<Index>, Wrong> {
        let Some(index) = self.state().form(self.work(), instance, term).variable() else {
            return Ok(None);
        };
        let value = match self.state().lookup(environment, index)? {
            Value::Local(local) => {
                let head = self.converting().weak_head(Value::Local(local))?;
                return Ok(self
                    .evaluating(|machine, work| machine.taken(work, head))?
                    .is_some()
                    .then_some(index));
            }
            value @ (Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::Constructed(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_)) => value,
        };
        // A value of a constructor is taken apart as it stands.
        let head = self.converting().weak_head(value)?;
        if head.as_it_stands().local().is_some()
            || self
                .evaluating(|machine, work| machine.taken(work, head))?
                .is_some()
        {
            return Ok(None);
        }
        Ok(Some(index))
    }

    /// The names a branch of the case of a reader of a sequence binds,
    /// its fields then its hypotheses, as the source wrote them. O(the
    /// names).
    pub(super) fn case_branch_names(
        &mut self,
        arms: &Arms,
        branch: luminus_terms::Branch,
    ) -> Vec<Option<String>> {
        let closure = arms.sequence;
        let names = self
            .state()
            .branch_form(self.work(), closure.instance(), branch)
            .names;
        (0..names.len())
            .map(|at| {
                names
                    .get(at)
                    .map(|name| self.state().text(self.work(), closure, name).to_owned())
            })
            .collect()
    }

    /// A branch of the case of a reader of a sequence at values for the
    /// fields it binds, not evaluated, and a new variable for each
    /// hypothesis it binds after them: its motive, the branch of a
    /// constructor, the default branch, or the proof of a quotient, each
    /// as the case holds it (`Arms`, `ArmsShape`).
    ///
    /// # Errors
    ///
    /// `Malformed` where the branch binds another number of fields than
    /// the values given.
    pub(super) fn case_branch(
        &mut self,
        arms: &Arms,
        branch: luminus_terms::Branch,
        values: &[Value],
    ) -> Result<BranchBody, Wrong> {
        let sequence = arms.sequence;
        let (environment, hypotheses, body) = self.evaluating(|machine, work| {
            let form = machine.branch_form(work, sequence.instance(), branch);
            if form.fields() != values.len() {
                return Err(Wrong::malformed());
            }
            let given = machine.values().reserve(values.len());
            for (position, value) in values.iter().enumerate() {
                machine.values().give(given, position as u32, *value);
            }
            let hypotheses = form.hypotheses.len();
            let body = form.body;
            let environment =
                machine.under_names(work, sequence.instance(), arms.inside, given, form)?;
            Ok::<_, Wrong>((environment, hypotheses, body))
        })?;
        let hypotheses = self.after(environment, values.len(), hypotheses)?;
        let body = Body(ClosureNode::new(sequence.instance(), body, environment));
        Ok((body, hypotheses))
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
    ) -> Result<Vec<Local>, Wrong> {
        if hypotheses == 0 {
            return Ok(Vec::new());
        }
        let frame = environment.frame().ok_or(Wrong::malformed())?;
        // Each is the variable the machine made for its hypothesis
        // (`State::hypotheses`), read back from the frame it gave it.
        (fields..fields + hypotheses)
            .map(|at| {
                self.state()
                    .region()
                    .frame_value(frame, at as u32)
                    .and_then(|value| value.as_it_stands().local())
                    .ok_or(Wrong::malformed())
            })
            .collect()
    }

    /// A sequence that stopped at a statement, to read from that
    /// statement on: the names bound before it stand for their values,
    /// and the case it stopped at for `waits`, the value it waits on,
    /// where it is one.
    ///
    /// # Errors
    ///
    /// `Malformed` where the closure is of no sequence and no `match`.
    pub(super) fn stopped_sequence(
        &mut self,
        closure: Closure,
        cursor: u32,
        waits: Option<Value>,
    ) -> Result<SequenceReader, Wrong> {
        let stopped = self.state().region()[closure];
        let form = self
            .state()
            .form(self.work(), stopped.instance(), stopped.term());
        // A `match` binds no name, and stands at its one case.
        let (slots, at) = match form.case() {
            Some(_) => (0, StatementCursor::MATCH),
            None => {
                let (statements, _) = form.sequence().ok_or(Wrong::malformed())?;
                (statements.slots() as usize, statements.at(cursor))
            }
        };
        let before = self.state().names_before(self.work(), stopped, cursor)?;
        let outside = self.state().outside(stopped.environment(), before)?;
        let mut sequence = self.names(outside, slots);
        for name in (0..before).rev() {
            let bound = self
                .state()
                .lookup(stopped.environment(), Index::INNERMOST.under(name))?;
            self.give_value(&mut sequence, bound)?;
        }
        Ok(SequenceReader {
            closure: stopped.in_environment(outside),
            sequence,
            cursor: at,
            waits,
        })
    }

    /// A body one level deep: a sequence to read, or its value.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a term no typed term reduces to.
    pub(super) fn read_body(&mut self, body: Body) -> Result<BodyShape, Wrong> {
        let closure = body.0;
        match self
            .state()
            .form(self.work(), closure.instance(), closure.term())
        {
            Form::Sequence { statements, .. } => {
                let (slots, cursor) = (statements.slots() as usize, statements.start());
                Ok(BodyShape::Sequence(SequenceReader {
                    closure,
                    sequence: self.names(closure.environment(), slots),
                    cursor,
                    waits: None,
                }))
            }
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Application { .. }
            // A `match` is read as its value.
            | Form::Match(..)
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => Ok(BodyShape::Value(self.evaluating(|machine, work| {
                machine.evaluate(
                    work,
                    closure.instance(),
                    closure.term(),
                    closure.environment(),
                )
            })?)),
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
    pub(super) fn next_statement(
        &mut self,
        reader: &mut SequenceReader,
    ) -> Result<Option<StatementShape>, Wrong> {
        let closure = reader.closure;
        let at = reader.cursor;
        let form = self
            .state()
            .form(self.work(), closure.instance(), closure.term());
        // A `match` is read as its one case, a case with no rest.
        if let Some(case) = form.case() {
            if at != StatementCursor::MATCH {
                return Ok(None);
            }
            reader.cursor = StatementCursor::PAST_MATCH;
            let instance = closure.instance();
            let fields = |branch| {
                self.state()
                    .branch_form(self.work(), instance, branch)
                    .fields()
            };
            let case = CaseHeld::of(CaseAt::Match(case), fields);
            return self.case_statement(reader, at, case).map(Some);
        }
        let (statements, _) = form.sequence().ok_or(Wrong::malformed())?;
        let Some((statement, next)) = statements.read(at) else {
            return Ok(None);
        };
        reader.cursor = next;
        let waits = reader.waits.take();
        let inside = reader.sequence.inside();
        let text = |check: &Self, name: Option<luminus_terms::Name>| {
            name.map(|name| check.state().text(check.work(), closure, name).to_owned())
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
                let type_ = self.evaluating(|machine, work| {
                    machine.evaluate(work, closure.instance(), type_, inside)
                })?;
                let value = self.evaluating(|machine, work| {
                    machine.argument(work, closure.instance(), value, inside)
                })?;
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
                    luminus_terms::Ends::Order(order) => (JoinShape::Order(order.to_vec()), None),
                    luminus_terms::Ends::Unbounded => (JoinShape::Unbounded, None),
                    luminus_terms::Ends::Rest(names) => (
                        JoinShape::Label,
                        Some(
                            (0..names.len())
                                .map(|at| text(self, names.get(at)))
                                .collect::<Vec<_>>(),
                        ),
                    ),
                };
                let type_ = self.evaluating(|machine, work| {
                    machine.evaluate(work, closure.instance(), type_, inside)
                })?;
                let binding = self.state_mut().values().local(type_);
                self.give_value(&mut reader.sequence, binding)?;
                let value = self.evaluating(|machine, work| {
                    machine.evaluate(work, closure.instance(), value, reader.sequence.inside())
                })?;
                // A label's parameters are variables of the types its
                // type gives them.
                let mut parameters = Vec::new();
                if let Some(names) = names {
                    let mut telescope = self
                        .converting()
                        .telescope(type_)
                        .map_err(luminus_work::run::Refusal::where_nothing_waits)?;
                    for name in names {
                        let parameter = self.converting().parameter(&telescope)?;
                        let variable = self.state_mut().values().local(parameter);
                        self.converting().give(&mut telescope, variable)?;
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
                let value = self.evaluating(|machine, work| {
                    machine.evaluate(work, closure.instance(), value.term(), inside)
                })?;
                let value = self.converting().force(value)?;
                if value.as_it_stands().tuple().is_some() {
                    // A tuple has no type to be found by, so it is not
                    // written as the value a statement opens.
                    for field in 0..names.len() {
                        let field = self.evaluating(|machine, work| {
                            machine.project(work, value, field as u32)
                        })?;
                        self.give_value(&mut reader.sequence, field)?;
                    }
                    return Ok(Some(StatementShape::Fields));
                }
                let mut record = self
                    .converting()
                    .record_of(value)?
                    .filter(|record| record.fields() as usize == names.len());
                let mut bindings = Vec::with_capacity(names.len());
                for field in 0..names.len() {
                    let type_ = match record.as_mut().and_then(|record| record.telescope.as_mut()) {
                        Some(telescope) => self.converting().parameter(telescope)?,
                        None => Value::sort(None),
                    };
                    let projected = self
                        .evaluating(|machine, work| machine.project(work, value, field as u32))?;
                    let binding = self.give_name(&mut reader.sequence, type_, projected)?;
                    if let Some(telescope) =
                        record.as_mut().and_then(|record| record.telescope.as_mut())
                    {
                        self.converting().give(telescope, binding)?;
                    }
                    bindings.push(binding);
                }
                Ok(Some(StatementShape::Open {
                    value,
                    names,
                    bindings,
                }))
            }
            SequenceStatement::Case(take) => {
                reader.waits = waits;
                let instance = closure.instance();
                let fields = |branch| {
                    self.state()
                        .branch_form(self.work(), instance, branch)
                        .fields()
                };
                let case = CaseHeld::of(CaseAt::Statement(take), fields);
                self.case_statement(reader, at, case).map(Some)
            }
        }
    }

    /// The case a reader stands at, a statement's or a `match`'s, its
    /// names bound where its value is of the rest's constructor: the
    /// statement read, or the branch it takes where its value is of
    /// another constructor.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a term no typed term reduces to.
    fn case_statement(
        &mut self,
        reader: &mut SequenceReader,
        at: StatementCursor,
        case: CaseHeld,
    ) -> Result<StatementShape, Wrong> {
        let closure = reader.closure;
        let waits = reader.waits.take();
        let inside = reader.sequence.inside();
        let text = |check: &Self, name: Option<luminus_terms::Name>| {
            name.map(|name| check.state().text(check.work(), closure, name).to_owned())
        };
        let (CaseHeld::Match {
            scrutinee, motive, ..
        }
        | CaseHeld::Statement {
            scrutinee, motive, ..
        }) = case;
        let arms = Arms {
            sequence: closure,
            cursor: at,
            inside,
            motive,
        };
        let value = match waits {
            Some(value) => value,
            None => self.evaluating(|machine, work| {
                machine.evaluate(work, closure.instance(), scrutinee, inside)
            })?,
        };
        let value = self.converting().force(value)?;
        if let Some((number, given)) =
            self.evaluating(|machine, work| machine.taken(work, value))?
        {
            let taker = match &case {
                CaseHeld::Statement { rest, .. } if rest.0 == number => None,
                CaseHeld::Statement {
                    branches, default, ..
                }
                | CaseHeld::Match {
                    arms: ArmsShape::Constructors { branches, default },
                    ..
                } => taking(branches, *default, number),
                CaseHeld::Match {
                    arms: ArmsShape::Quotient { class, .. },
                    ..
                } => (number == ConstructorNumber::ONLY).then_some(class.0),
            };
            match (&case, taker) {
                (_, Some(branch)) => {
                    let branch_fields = self
                        .state()
                        .branch_form(self.work(), closure.instance(), branch)
                        .fields();
                    let values: Vec<_> = (0..branch_fields as u32)
                        .map(|at| self.state().region().argument(given, at))
                        .collect::<Option<_>>()
                        .ok_or(Wrong::malformed())?;
                    return Ok(StatementShape::Other(
                        self.case_branch(&arms, branch, &values)?.0,
                    ));
                }
                (CaseHeld::Statement { rest, .. }, None) if rest.0 == number => {
                    let (_, names, hypotheses) = rest;
                    if given.count() as usize != names.len() - hypotheses.len() {
                        return Err(Wrong::malformed());
                    }
                    for field in 0..given.count() {
                        let field = self.state().region().argument(given, field);
                        self.give_value(&mut reader.sequence, field.ok_or(Wrong::malformed())?)?;
                    }
                    let hypotheses = hypotheses.clone();
                    self.stated_hypotheses(closure.instance(), &hypotheses, &mut reader.sequence)?;
                    return Ok(StatementShape::Fields);
                }
                // Nothing takes the constructor: the rule found that no
                // value of it reaches the case, so the case is written
                // as it stands, as over a value that waits.
                (CaseHeld::Statement { .. } | CaseHeld::Match { .. }, None) => {}
            }
        }
        let (branches, default, (constructor, names, hypotheses)) = match case {
            CaseHeld::Match { arms: shape, .. } => {
                return Ok(StatementShape::Match {
                    value,
                    arms: shape,
                    case: arms,
                });
            }
            CaseHeld::Statement {
                branches,
                default,
                rest,
                ..
            } => (branches, default, rest),
        };
        let names: Vec<Option<String>> = names.into_iter().map(|name| text(self, name)).collect();
        // The fields of the constructor at the type of the
        // value, where that type is found.
        let mut telescope = match self.converting().matched_type(value)? {
            Some(type_) => match self
                .converting()
                .weak_head(type_)?
                .as_it_stands()
                .member_applied(self.state().region())
            {
                Some(former) => {
                    match self.state().constructor_mention(
                        self.work(),
                        former.mention(),
                        constructor,
                    ) {
                        Some(mention) => self.converting().fields_of(former, mention)?.0,
                        None => None,
                    }
                }
                None => None,
            },
            None => None,
        };
        let mut bindings = Vec::with_capacity(names.len());
        for _ in 0..names.len() - hypotheses.len() {
            let type_ = match &telescope {
                Some(telescope) => self.converting().parameter(telescope)?,
                None => Value::sort(None),
            };
            let variable = self.state_mut().values().local(type_);
            self.give_value(&mut reader.sequence, variable)?;
            if let Some(telescope) = &mut telescope {
                self.converting().give(telescope, variable)?;
            }
            bindings.push(variable);
        }
        bindings.extend(self.stated_hypotheses(
            closure.instance(),
            &hypotheses,
            &mut reader.sequence,
        )?);
        let rest = RestShape {
            constructor,
            names,
            bindings,
            hypotheses: hypotheses.len(),
        };
        Ok(StatementShape::Case {
            value,
            rest,
            branches,
            default,
            case: arms,
        })
    }

    /// Gives a sequence a new variable for each hypothesis a statement
    /// states, of the type stated for it under the names before it.
    fn stated_hypotheses(
        &mut self,
        instance: Instance,
        types: &[luminus_terms::Term],
        sequence: &mut crate::kernel::scope::Names,
    ) -> Result<Vec<Local>, Wrong> {
        let mut variables = Vec::with_capacity(types.len());
        for &type_ in types {
            let inside = sequence.inside();
            let type_ =
                self.evaluating(|machine, work| machine.argument(work, instance, type_, inside))?;
            let variable = self.state_mut().values().local(type_);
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
    pub(super) fn sequence_result(&self, reader: &SequenceReader) -> Result<Body, Wrong> {
        let closure = reader.closure;
        let Some((statements, result)) = self
            .state()
            .form(self.work(), closure.instance(), closure.term())
            .sequence()
        else {
            return Err(Wrong::malformed());
        };
        if statements.read(reader.cursor).is_some() {
            return Err(Wrong::malformed());
        }
        Ok(Body(ClosureNode::new(
            closure.instance(),
            result,
            reader.sequence.inside(),
        )))
    }
}

impl<'s> Typing<'s> {
    /// Whether a reading is that of the block in work.
    #[must_use]
    pub(super) fn is_root(&self, instance: Instance) -> bool {
        instance == self.state().root()
    }
}

impl<'s> Typing<'s> {
    /// A new variable of a type.
    pub(crate) fn new_variable(&mut self, type_: Value) -> Local {
        self.state_mut().values().local(type_)
    }

    /// What a call that leaves the next binder of a telescope out gets
    /// for it: a given default is its value under the values given so
    /// far, computed when first asked. O(1).
    pub(crate) fn default_of(&mut self, telescope: &Telescope) -> Result<DefaultShape, Wrong> {
        let closure = self.state().region()[telescope.closure()];
        Ok(match self.converting().next_binder(telescope)?.default {
            Default::Written => DefaultShape::Written,
            Default::Found => DefaultShape::Found,
            Default::Given(term) => DefaultShape::Given(self.evaluating(|machine, work| {
                machine.argument(
                    work,
                    closure.instance(),
                    term,
                    luminus_conversion::layer::Converting::inside(telescope),
                )
            })?),
        })
    }

    /// The value of a branch of the block in work at values for its
    /// fields: what a driver answers where a rule asks a branch at a
    /// value.
    ///
    /// # Errors
    ///
    /// `Malformed` where the branch binds another number of fields, and
    /// at the bound of the check.
    pub(crate) fn branch_at(
        &mut self,
        branch: luminus_terms::Branch,
        environment: Environment,
        fields: &[Value],
    ) -> Result<Value, Wrong> {
        Ok(self.evaluating(|machine, work| machine.branch_at(work, branch, environment, fields))?)
    }
}

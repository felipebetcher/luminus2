//! The forms of a reduced statement, read from a node.
//!
//! A form is made when it is asked for, from the kind, the bits, the
//! field and the children of its node, in O(1): a reader matches on forms
//! and never on how a node is laid out. A name, a literal, an operator,
//! a mark and whether a part is written are fields of the form, read with
//! no token. A node the form does not fit reads as the `Error` of the
//! form.

use luminus_structures::Id;

use crate::nodes::{Literal, Name, Node, NodeKind, Operator, bit};
use crate::statement::{Children, Statement};

#[cfg(test)]
thread_local! {
    /// How many times the form of an expression was read on this
    /// thread, which the tests of what the forms cost read
    /// (`tests.rs`).
    pub(crate) static EXPRESSIONS_READ: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// A statement, of the top level or of a block.
#[derive(Clone, Copy)]
pub enum StatementForm<'file> {
    Definition {
        attributes: Option<Children<'file>>,
        public: bool,
        name: Name,
        declared_type: Option<Node>,
        value: Node,
    },
    Declaration {
        public: bool,
        name: Name,
        declared_type: Node,
    },
    External {
        attributes: Option<Children<'file>>,
        public: bool,
        name: Name,
        declared_type: Node,
        symbol: Option<Literal>,
    },
    Binding {
        pattern: Node,
        value: Node,
        /// The branches after `else`.
        exits: Option<Children<'file>>,
    },
    Write {
        name: Name,
        /// `Postfix::Field`, `Postfix::Dereference` and `Postfix::Index`.
        steps: Children<'file>,
        value: Node,
    },
    /// An expression standing as a statement, or as the value of a block.
    Expression(Node),
    Error,
}

/// A statement that gives a name its declaration: a forward declaration,
/// a definition, or an `external`.
#[derive(Clone, Copy)]
pub enum Declaring {
    Declaration {
        name: Name,
        declared_type: Node,
    },
    Definition {
        name: Name,
        declared_type: Option<Node>,
        value: Node,
    },
    External {
        name: Name,
        declared_type: Node,
    },
}

impl Declaring {
    /// The name it declares.
    #[must_use]
    pub fn name(self) -> Name {
        match self {
            Self::Declaration { name, .. }
            | Self::Definition { name, .. }
            | Self::External { name, .. } => name,
        }
    }
}

/// A binding, `pattern = value;`, with the branches after its `else`.
#[derive(Clone, Copy)]
pub struct Binding<'file> {
    pub pattern: Node,
    pub value: Node,
    pub exits: Option<Children<'file>>,
}

impl<'file> StatementForm<'file> {
    /// The name a statement declares, where it declares one.
    #[must_use]
    pub fn declaring(self) -> Option<Declaring> {
        match self {
            Self::Declaration {
                name,
                declared_type,
                ..
            } => Some(Declaring::Declaration {
                name,
                declared_type,
            }),
            Self::Definition {
                name,
                declared_type,
                value,
                ..
            } => Some(Declaring::Definition {
                name,
                declared_type,
                value,
            }),
            Self::External {
                name,
                declared_type,
                ..
            } => Some(Declaring::External {
                name,
                declared_type,
            }),
            Self::Binding { .. } | Self::Write { .. } | Self::Expression(_) | Self::Error => None,
        }
    }

    /// The expression a statement is, where it is one.
    #[must_use]
    pub fn expression(self) -> Option<Node> {
        match self {
            Self::Expression(node) => Some(node),
            Self::Definition { .. }
            | Self::Declaration { .. }
            | Self::External { .. }
            | Self::Binding { .. }
            | Self::Write { .. }
            | Self::Error => None,
        }
    }

    /// The binding a statement is, where it is one.
    #[must_use]
    pub fn binding(self) -> Option<Binding<'file>> {
        match self {
            Self::Binding {
                pattern,
                value,
                exits,
            } => Some(Binding {
                pattern,
                value,
                exits,
            }),
            Self::Definition { .. }
            | Self::Declaration { .. }
            | Self::External { .. }
            | Self::Write { .. }
            | Self::Expression(_)
            | Self::Error => None,
        }
    }
}

/// `name` or `name(arguments)` in `#[...]`.
#[derive(Clone, Copy)]
pub struct Attribute<'file> {
    pub name: Name,
    pub arguments: Children<'file>,
}

/// A mark before an operand, and the level at which operators bind: the
/// words of the tree, and how a node holds a mark, are one in both forms.
pub use luminus_syntax::{Level, Mark};

/// What a literal is written as.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LiteralKind {
    /// Decimal or hexadecimal digits, with a `-` or not.
    Number,
    /// Digits with a point or an exponent.
    Float,
    /// Bytes between `"` and `"`.
    String,
}

impl LiteralKind {
    /// The bits a node holds its kind in: the one coding of a kind, which
    /// the nodes write and its form reads.
    #[must_use]
    pub(crate) fn code(self) -> u8 {
        match self {
            Self::Number => 0,
            Self::Float => 1,
            Self::String => 2,
        }
    }

    /// The kind the bits of a node hold (`code`).
    pub(crate) fn of_code(code: u8) -> Self {
        [Self::Float, Self::String]
            .into_iter()
            .find(|kind| kind.code() == code)
            .unwrap_or(Self::Number)
    }

    /// Whether a literal of this kind takes the type expected of it: a
    /// number and a float do, "a literal is typed by the type expected of
    /// it", and a string has its own, "a string literal is a
    /// `Pointer(Text)`", a `Text` in an erased position
    /// (`language/values.md`, Literals, Strings).
    #[must_use]
    pub fn takes_the_type_expected(self) -> bool {
        match self {
            Self::Number | Self::Float => true,
            Self::String => false,
        }
    }
}

/// An expression.
#[derive(Clone, Copy)]
pub enum Expression<'file> {
    Name(Name),
    /// A number, a float or a string, as written.
    Literal {
        kind: LiteralKind,
        literal: Literal,
    },
    Hole,
    Sort,
    SelfValue,
    SelfType,
    /// A constructor by its name, none for the one with no name. Its
    /// entries are the `Call` after it in an operand, which the one with
    /// no name always has.
    Constructor {
        name: Option<Name>,
    },
    /// `lowest` stands only before a mark and `Type`.
    Marked {
        mark: Option<Mark>,
        lowest: bool,
        constant: bool,
        operand: Node,
    },
    Operand {
        primary: Node,
        postfixes: Children<'file>,
    },
    TupleType {
        binders: Children<'file>,
    },
    Tuple {
        entries: Children<'file>,
    },
    List {
        items: Children<'file>,
    },
    Array {
        item: Node,
        count: Node,
    },
    Block {
        /// The statements, and after them the value where `has_value`.
        items: Children<'file>,
        has_value: bool,
    },
    Type {
        name: Option<Name>,
        parameters: Option<Children<'file>>,
        constructors: Children<'file>,
    },
    /// A function, with its body.
    Function {
        name: Option<Name>,
        binders: Children<'file>,
        result: Option<Node>,
        body: Node,
    },
    /// `function (binders) -> result` with no body: a function type,
    /// which has no label.
    FunctionType {
        binders: Children<'file>,
        result: Option<Node>,
    },
    Lambda {
        parameters: Children<'file>,
        body: Node,
    },
    Match {
        scrutinee: Node,
        branches: Children<'file>,
    },
    Loop {
        name: Name,
        invariants: Option<Children<'file>>,
        unbounded: bool,
        body: Node,
    },
    /// Operands joined by the operators of one level, read from the left.
    Operation {
        level: Level,
        operands: Operands<'file>,
    },
    Error,
}

/// What a primary names: a name, `self` or `Self`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Naming {
    Name(Name),
    /// `self`, the function in whose body it stands.
    SelfValue,
    /// `Self`, the `type` in whose body it stands.
    SelfType,
}

impl<'file> Expression<'file> {
    /// What an expression names, where it is a name, `self` or `Self`.
    #[must_use]
    pub fn named(self) -> Option<Naming> {
        match self {
            Self::Name(name) => Some(Naming::Name(name)),
            Self::SelfValue => Some(Naming::SelfValue),
            Self::SelfType => Some(Naming::SelfType),
            Self::Literal { .. }
            | Self::Hole
            | Self::Sort
            | Self::Constructor { .. }
            | Self::Marked { .. }
            | Self::Operand { .. }
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::List { .. }
            | Self::Array { .. }
            | Self::Block { .. }
            | Self::Type { .. }
            | Self::Function { .. }
            | Self::FunctionType { .. }
            | Self::Lambda { .. }
            | Self::Match { .. }
            | Self::Loop { .. }
            | Self::Operation { .. }
            | Self::Error => None,
        }
    }

    /// The name an expression is, where it is a bare name.
    #[must_use]
    pub fn name(self) -> Option<Name> {
        match self.named() {
            Some(Naming::Name(name)) => Some(name),
            Some(Naming::SelfValue | Naming::SelfType) | None => None,
        }
    }

    /// The constructor an expression names, by its name or none for the
    /// one with no name, where it is a constructor.
    #[must_use]
    pub fn constructor(self) -> Option<Option<Name>> {
        match self {
            Self::Constructor { name } => Some(name),
            Self::Name(_)
            | Self::Literal { .. }
            | Self::Hole
            | Self::Sort
            | Self::SelfValue
            | Self::SelfType
            | Self::Marked { .. }
            | Self::Operand { .. }
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::List { .. }
            | Self::Array { .. }
            | Self::Block { .. }
            | Self::Type { .. }
            | Self::Function { .. }
            | Self::FunctionType { .. }
            | Self::Lambda { .. }
            | Self::Match { .. }
            | Self::Loop { .. }
            | Self::Operation { .. }
            | Self::Error => None,
        }
    }

    /// The function an expression writes, where it writes one.
    #[must_use]
    pub fn function(self) -> Option<FunctionWritten<'file>> {
        match self {
            Self::Function {
                name,
                binders,
                result,
                body,
            } => Some(FunctionWritten::Function {
                label: name,
                binders,
                result,
                body,
            }),
            Self::Lambda { parameters, body } => Some(FunctionWritten::Lambda { parameters, body }),
            Self::FunctionType { binders, result } => {
                Some(FunctionWritten::Type { binders, result })
            }
            Self::Name(_)
            | Self::Literal { .. }
            | Self::Hole
            | Self::Sort
            | Self::SelfValue
            | Self::SelfType
            | Self::Constructor { .. }
            | Self::Marked { .. }
            | Self::Operand { .. }
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::List { .. }
            | Self::Array { .. }
            | Self::Block { .. }
            | Self::Type { .. }
            | Self::Match { .. }
            | Self::Loop { .. }
            | Self::Operation { .. }
            | Self::Error => None,
        }
    }

    /// The `type` an expression is, where it is one.
    #[must_use]
    pub fn inductive_type(self) -> Option<InductiveType<'file>> {
        match self {
            Self::Type {
                name,
                parameters,
                constructors,
            } => Some(InductiveType {
                label: name,
                parameters,
                constructors,
            }),
            Self::Name(_)
            | Self::Literal { .. }
            | Self::Hole
            | Self::Sort
            | Self::SelfValue
            | Self::SelfType
            | Self::Constructor { .. }
            | Self::Marked { .. }
            | Self::Operand { .. }
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::List { .. }
            | Self::Array { .. }
            | Self::Block { .. }
            | Self::Function { .. }
            | Self::FunctionType { .. }
            | Self::Lambda { .. }
            | Self::Match { .. }
            | Self::Loop { .. }
            | Self::Operation { .. }
            | Self::Error => None,
        }
    }

    /// The part with ends of its own an expression is, where it is one.
    #[must_use]
    pub fn part_with_ends(self) -> Option<PartWithEnds<'file>> {
        match self {
            Self::Block { items, has_value } => Some(PartWithEnds::Block { items, has_value }),
            Self::Match {
                scrutinee,
                branches,
            } => Some(PartWithEnds::Match {
                scrutinee,
                branches,
            }),
            Self::Loop {
                name,
                invariants,
                unbounded,
                body,
            } => Some(PartWithEnds::Loop {
                name,
                invariants,
                unbounded,
                body,
            }),
            Self::Name(_)
            | Self::Literal { .. }
            | Self::Hole
            | Self::Sort
            | Self::SelfValue
            | Self::SelfType
            | Self::Constructor { .. }
            | Self::Marked { .. }
            | Self::Operand { .. }
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::List { .. }
            | Self::Array { .. }
            | Self::Type { .. }
            | Self::Function { .. }
            | Self::FunctionType { .. }
            | Self::Lambda { .. }
            | Self::Operation { .. }
            | Self::Error => None,
        }
    }

    /// The prefixes an expression writes before its operand, where it
    /// writes any.
    #[must_use]
    pub fn marked(self) -> Option<Marked> {
        match self {
            Self::Marked {
                mark,
                lowest,
                constant,
                operand,
            } => Some(Marked {
                mark,
                lowest,
                constant,
                operand,
            }),
            Self::Name(_)
            | Self::Literal { .. }
            | Self::Hole
            | Self::Sort
            | Self::SelfValue
            | Self::SelfType
            | Self::Constructor { .. }
            | Self::Operand { .. }
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::List { .. }
            | Self::Array { .. }
            | Self::Block { .. }
            | Self::Type { .. }
            | Self::Function { .. }
            | Self::FunctionType { .. }
            | Self::Lambda { .. }
            | Self::Match { .. }
            | Self::Loop { .. }
            | Self::Operation { .. }
            | Self::Error => None,
        }
    }

    /// The binders of a tuple type, where the expression is one.
    #[must_use]
    pub fn tuple_type(self) -> Option<Children<'file>> {
        match self {
            Self::TupleType { binders } => Some(binders),
            Self::Name(_)
            | Self::Literal { .. }
            | Self::Hole
            | Self::Sort
            | Self::SelfValue
            | Self::SelfType
            | Self::Constructor { .. }
            | Self::Marked { .. }
            | Self::Operand { .. }
            | Self::Tuple { .. }
            | Self::List { .. }
            | Self::Array { .. }
            | Self::Block { .. }
            | Self::Type { .. }
            | Self::Function { .. }
            | Self::FunctionType { .. }
            | Self::Lambda { .. }
            | Self::Match { .. }
            | Self::Loop { .. }
            | Self::Operation { .. }
            | Self::Error => None,
        }
    }

    /// Whether an expression is `_`.
    #[must_use]
    pub fn is_hole(self) -> bool {
        match self {
            Self::Hole => true,
            Self::Name(_)
            | Self::Literal { .. }
            | Self::Sort
            | Self::SelfValue
            | Self::SelfType
            | Self::Constructor { .. }
            | Self::Marked { .. }
            | Self::Operand { .. }
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::List { .. }
            | Self::Array { .. }
            | Self::Block { .. }
            | Self::Type { .. }
            | Self::Function { .. }
            | Self::FunctionType { .. }
            | Self::Lambda { .. }
            | Self::Match { .. }
            | Self::Loop { .. }
            | Self::Operation { .. }
            | Self::Error => false,
        }
    }

    /// Whether an expression is `Type`.
    #[must_use]
    pub fn is_sort(self) -> bool {
        match self {
            Self::Sort => true,
            Self::Name(_)
            | Self::Literal { .. }
            | Self::Hole
            | Self::SelfValue
            | Self::SelfType
            | Self::Constructor { .. }
            | Self::Marked { .. }
            | Self::Operand { .. }
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::List { .. }
            | Self::Array { .. }
            | Self::Block { .. }
            | Self::Type { .. }
            | Self::Function { .. }
            | Self::FunctionType { .. }
            | Self::Lambda { .. }
            | Self::Match { .. }
            | Self::Loop { .. }
            | Self::Operation { .. }
            | Self::Error => false,
        }
    }

    /// The entries of a tuple value, where the expression is one.
    #[must_use]
    pub fn tuple(self) -> Option<Children<'file>> {
        match self {
            Self::Tuple { entries } => Some(entries),
            Self::Name(_)
            | Self::Literal { .. }
            | Self::Hole
            | Self::Sort
            | Self::SelfValue
            | Self::SelfType
            | Self::Constructor { .. }
            | Self::Marked { .. }
            | Self::Operand { .. }
            | Self::TupleType { .. }
            | Self::List { .. }
            | Self::Array { .. }
            | Self::Block { .. }
            | Self::Type { .. }
            | Self::Function { .. }
            | Self::FunctionType { .. }
            | Self::Lambda { .. }
            | Self::Match { .. }
            | Self::Loop { .. }
            | Self::Operation { .. }
            | Self::Error => None,
        }
    }

    /// The item and the count of a value repeated, `[e; n]`, where the
    /// expression is one.
    #[must_use]
    pub fn repeated(self) -> Option<(Node, Node)> {
        match self {
            Self::Array { item, count } => Some((item, count)),
            Self::Name(_)
            | Self::Literal { .. }
            | Self::Hole
            | Self::Sort
            | Self::SelfValue
            | Self::SelfType
            | Self::Constructor { .. }
            | Self::Marked { .. }
            | Self::Operand { .. }
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::List { .. }
            | Self::Block { .. }
            | Self::Type { .. }
            | Self::Function { .. }
            | Self::FunctionType { .. }
            | Self::Lambda { .. }
            | Self::Match { .. }
            | Self::Loop { .. }
            | Self::Operation { .. }
            | Self::Error => None,
        }
    }

    /// The literal an expression is, with its kind, where it is one.
    #[must_use]
    pub fn literal(self) -> Option<(LiteralKind, Literal)> {
        match self {
            Self::Literal { kind, literal } => Some((kind, literal)),
            Self::Name(_)
            | Self::Hole
            | Self::Sort
            | Self::SelfValue
            | Self::SelfType
            | Self::Constructor { .. }
            | Self::Marked { .. }
            | Self::Operand { .. }
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::List { .. }
            | Self::Array { .. }
            | Self::Block { .. }
            | Self::Type { .. }
            | Self::Function { .. }
            | Self::FunctionType { .. }
            | Self::Lambda { .. }
            | Self::Match { .. }
            | Self::Loop { .. }
            | Self::Operation { .. }
            | Self::Error => None,
        }
    }

    /// The operation an expression is, by what its operators are.
    #[must_use]
    pub fn operation(self) -> Option<OperationForm<'file>> {
        match self {
            Self::Operation { level, operands } => Some(match level {
                Level::Product | Level::Sum => OperationForm::Arithmetic(operands),
                Level::Comparison => OperationForm::Comparison(operands),
            }),
            Self::Name(_)
            | Self::Literal { .. }
            | Self::Hole
            | Self::Sort
            | Self::SelfValue
            | Self::SelfType
            | Self::Constructor { .. }
            | Self::Marked { .. }
            | Self::Operand { .. }
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::List { .. }
            | Self::Array { .. }
            | Self::Block { .. }
            | Self::Type { .. }
            | Self::Function { .. }
            | Self::FunctionType { .. }
            | Self::Lambda { .. }
            | Self::Match { .. }
            | Self::Loop { .. }
            | Self::Error => None,
        }
    }

    /// The primary of an operand and the postfixes after it, where the
    /// expression is an operand.
    #[must_use]
    pub fn operand(self) -> Option<(Node, Children<'file>)> {
        match self {
            Self::Operand { primary, postfixes } => Some((primary, postfixes)),
            Self::Name(_)
            | Self::Literal { .. }
            | Self::Hole
            | Self::Sort
            | Self::SelfValue
            | Self::SelfType
            | Self::Constructor { .. }
            | Self::Marked { .. }
            | Self::TupleType { .. }
            | Self::Tuple { .. }
            | Self::List { .. }
            | Self::Array { .. }
            | Self::Block { .. }
            | Self::Type { .. }
            | Self::Function { .. }
            | Self::FunctionType { .. }
            | Self::Lambda { .. }
            | Self::Match { .. }
            | Self::Loop { .. }
            | Self::Operation { .. }
            | Self::Error => None,
        }
    }
}

/// A form that writes a function: with its body, a lambda, or its type
/// alone.
#[derive(Clone, Copy)]
pub enum FunctionWritten<'file> {
    /// `function label(binders) -> result { body }`.
    Function {
        label: Option<Name>,
        binders: Children<'file>,
        result: Option<Node>,
        body: Node,
    },
    /// `function (parameters) { body }`: its parameters are names and `_`.
    Lambda {
        parameters: Children<'file>,
        body: Node,
    },
    /// `function (binders) -> result`, with no body.
    Type {
        binders: Children<'file>,
        result: Option<Node>,
    },
}

impl<'file> FunctionWritten<'file> {
    /// The body, where it is written.
    #[must_use]
    pub fn body(self) -> Option<Node> {
        match self {
            Self::Function { body, .. } | Self::Lambda { body, .. } => Some(body),
            Self::Type { .. } => None,
        }
    }

    /// The label a `function` writes.
    #[must_use]
    pub fn label(self) -> Option<Name> {
        match self {
            Self::Function { label, .. } => label,
            Self::Lambda { .. } | Self::Type { .. } => None,
        }
    }

    /// The binders and the result a signature writes: of a `function`,
    /// with its body or not; none for a lambda, whose type comes from
    /// where it stands.
    #[must_use]
    pub fn signature(self) -> Option<(Children<'file>, Option<Node>)> {
        match self {
            Self::Function {
                binders, result, ..
            }
            | Self::Type { binders, result } => Some((binders, result)),
            Self::Lambda { .. } => None,
        }
    }
}

/// A `type`: its label, its parameters and its constructors.
#[derive(Clone, Copy)]
pub struct InductiveType<'file> {
    pub label: Option<Name>,
    pub parameters: Option<Children<'file>>,
    pub constructors: Children<'file>,
}

/// A part whose value is what its ends give: a block, its value or the
/// jumps out of it; a `match`, its branches; a `loop`, its exits.
#[derive(Clone, Copy)]
pub enum PartWithEnds<'file> {
    Block {
        /// The statements, and after them the value where `has_value`.
        items: Children<'file>,
        has_value: bool,
    },
    Match {
        scrutinee: Node,
        branches: Children<'file>,
    },
    Loop {
        name: Name,
        invariants: Option<Children<'file>>,
        unbounded: bool,
        body: Node,
    },
}

/// The prefixes before an operand: a mark, `constant`, or both.
#[derive(Clone, Copy)]
pub struct Marked {
    pub mark: Option<Mark>,
    /// `lowest` stands only before a mark and `Type`.
    pub lowest: bool,
    pub constant: bool,
    pub operand: Node,
}

/// What gives an expression its type, as written: itself, or the type
/// expected of it, which the walk of each form reads its own way
/// (`language/syntax.md`, Application; `language/values.md`, Literals).
#[derive(Clone, Copy)]
pub enum TypeSource<'file> {
    /// A name, or an operand that no constructor starts: what it names
    /// or calls.
    Named,
    /// Any other form with a type of its own: a string, `Type`, `self`,
    /// `Self`, a type, a function, a comparison, a mark, a `loop`.
    Own,
    /// A constructor, bare or at the head of its operand, by its node and
    /// its name: the type expected, which it cannot do without.
    Constructor { node: Node, name: Option<Name> },
    /// A lambda: the type expected gives its binders theirs.
    Lambda,
    /// `_`: found as a binder left out is.
    Hole,
    /// A number or a float: the type expected, or else the number the
    /// literal is.
    Literal { kind: LiteralKind, literal: Literal },
    /// A tuple: the type expected, or that of its fields.
    Tuple,
    /// A list: the type expected, and none of its own.
    List,
    /// An array of one item repeated: the type expected, or its item's.
    Array,
    /// A block or a `match`: the type expected, handed on to what it ends
    /// in.
    EndsIn,
    /// An operator of arithmetic: what its operands take.
    Arithmetic(Operands<'file>),
}

impl TypeSource<'_> {
    /// Whether the form cannot begin without the type expected of it: a
    /// lambda, a constructor, a tuple and a list read their binders,
    /// fields or items off it, and wait where its head is not known.
    #[must_use]
    pub fn needs_the_type_expected(self) -> bool {
        match self {
            Self::Lambda | Self::Constructor { .. } | Self::Tuple | Self::List => true,
            Self::Named
            | Self::Own
            | Self::Hole
            | Self::Literal { .. }
            | Self::Array
            | Self::EndsIn
            | Self::Arithmetic(_) => false,
        }
    }
}

/// An operation, by what its operators are.
#[derive(Clone, Copy)]
pub enum OperationForm<'file> {
    /// Operators of arithmetic, of products or of sums.
    Arithmetic(Operands<'file>),
    /// A comparison.
    Comparison(Operands<'file>),
}

/// What follows a primary in an operand, or a name in a write.
#[derive(Clone, Copy)]
pub enum Postfix<'file> {
    Call(Children<'file>),
    Field(Name),
    Dereference,
    Pointer,
    Break,
    Index(Node),
    /// `.(`: the constructor with no name of the type on the left, whose
    /// entries are the `Call` after it. A constructor named after an
    /// operand is a `Field`.
    Constructor,
    Error,
}

/// A step along a place, as written: a field, an index, `.dereference`.
#[derive(Clone, Copy)]
pub enum Step {
    Field(Name),
    Index(Node),
    Dereference,
}

impl Step {
    /// The name of the field a step reads, where it reads one.
    #[must_use]
    pub fn field(self) -> Option<Name> {
        match self {
            Self::Field(name) => Some(name),
            Self::Index(_) | Self::Dereference => None,
        }
    }
}

/// What a postfix does to the place before it.
#[derive(Clone, Copy)]
pub enum OfPlace {
    /// A step along it.
    Step(Step),
    /// `.pointer`: its address.
    Pointer,
}

impl<'file> Postfix<'file> {
    /// The name of the field a postfix reads, where it reads one.
    #[must_use]
    pub fn field(self) -> Option<Name> {
        self.step().and_then(Step::field)
    }

    /// What a postfix does to the place before it, where it reads one; none
    /// for a postfix that reads the value as it stands.
    #[must_use]
    pub fn of_place(self) -> Option<OfPlace> {
        match self {
            Self::Field(name) => Some(OfPlace::Step(Step::Field(name))),
            Self::Index(index) => Some(OfPlace::Step(Step::Index(index))),
            Self::Dereference => Some(OfPlace::Step(Step::Dereference)),
            Self::Pointer => Some(OfPlace::Pointer),
            Self::Call(_) | Self::Break | Self::Constructor | Self::Error => None,
        }
    }

    /// The step a postfix takes along a place, where it takes one.
    #[must_use]
    pub fn step(self) -> Option<Step> {
        match self.of_place() {
            Some(OfPlace::Step(step)) => Some(step),
            Some(OfPlace::Pointer) | None => None,
        }
    }

    /// The entries a postfix calls with, where it is a call.
    #[must_use]
    pub fn call(self) -> Option<Children<'file>> {
        match self {
            Self::Call(entries) => Some(entries),
            Self::Field(_)
            | Self::Dereference
            | Self::Pointer
            | Self::Break
            | Self::Index(_)
            | Self::Constructor
            | Self::Error => None,
        }
    }
}

/// What a pattern that takes a value apart takes it apart by.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Head {
    /// A constructor by its name, none for the one with no name.
    Constructor(Option<Name>),
    /// A tuple.
    Tuple,
}

/// A pattern. Each form but the error holds the name `as` gives the
/// whole value, none where no `as` is written.
#[derive(Clone, Copy)]
pub enum Pattern<'file> {
    /// A name, or none for `_`: the whole value, taken apart by nothing.
    Binder {
        name: Option<Name>,
        alias: Option<Name>,
    },
    /// A pattern that takes the value apart by its head: its fields, each
    /// an entry whose value is a pattern, none where nothing is written
    /// after a constructor.
    Apart {
        head: Head,
        fields: Children<'file>,
        alias: Option<Name>,
    },
    /// `p | q`: the value taken by either side.
    Alternatives {
        sides: Children<'file>,
        alias: Option<Name>,
    },
    Error,
}

impl Head {
    /// Whether it is a tuple.
    #[must_use]
    pub fn is_tuple(self) -> bool {
        match self {
            Self::Tuple => true,
            Self::Constructor(_) => false,
        }
    }

    /// The constructor it names, by its name or none for the one with no
    /// name, where it names one.
    #[must_use]
    pub fn constructor(self) -> Option<Option<Name>> {
        match self {
            Self::Constructor(name) => Some(name),
            Self::Tuple => None,
        }
    }
}

impl<'file> Pattern<'file> {
    /// What a pattern takes the value apart by, and its fields, where it
    /// takes it apart.
    #[must_use]
    pub fn apart(self) -> Option<(Head, Children<'file>)> {
        match self {
            Self::Apart { head, fields, .. } => Some((head, fields)),
            Self::Binder { .. } | Self::Alternatives { .. } | Self::Error => None,
        }
    }

    /// The name a pattern that takes nothing apart binds; none for `_`.
    #[must_use]
    pub fn binder_name(self) -> Option<Name> {
        match self {
            Self::Binder { name, .. } => name,
            Self::Apart { .. } | Self::Alternatives { .. } | Self::Error => None,
        }
    }

    /// The fields of a tuple pattern that no `as` names: the pattern on a
    /// module, each entry a name of it (`language/syntax.md`, Modules and
    /// visibility).
    #[must_use]
    pub fn on_module(self) -> Option<Children<'file>> {
        match self {
            Self::Apart {
                head,
                fields,
                alias: None,
            } if head.is_tuple() => Some(fields),
            Self::Binder { .. } | Self::Apart { .. } | Self::Alternatives { .. } | Self::Error => {
                None
            }
        }
    }

    /// Whether a pattern binds nothing and takes nothing apart: `_`.
    #[must_use]
    pub fn discards(self) -> bool {
        match self {
            Self::Binder {
                name: None,
                alias: None,
            } => true,
            Self::Binder { .. } | Self::Apart { .. } | Self::Alternatives { .. } | Self::Error => {
                false
            }
        }
    }

    /// The name `as` gives the whole value.
    #[must_use]
    pub fn alias(self) -> Option<Name> {
        match self {
            Self::Binder { alias, .. }
            | Self::Apart { alias, .. }
            | Self::Alternatives { alias, .. } => alias,
            Self::Error => None,
        }
    }

    /// A bare name: the name of a binder no `as` names again.
    #[must_use]
    pub fn bare(self) -> Option<Name> {
        match self.alias() {
            Some(_) => None,
            None => self.binder_name(),
        }
    }
}

/// An entry of a call, a constructor, a tuple or a pattern.
#[derive(Clone, Copy)]
pub struct Entry {
    pub public: bool,
    pub name: Option<Name>,
    pub value: Node,
}

/// An entry of a list of binders.
#[derive(Clone, Copy)]
pub enum BinderForm {
    Binder {
        name: Name,
        declared_type: Node,
        default: Option<Node>,
    },
    /// A name with no type in a result: the parameter of that name given
    /// back.
    Given {
        name: Name,
        default: Option<Node>,
    },
    /// `...`.
    Variadic,
    Error,
}

impl BinderForm {
    /// The name a binder binds and its type, where it is written
    /// `name: type`; none for a name given back, `...` and an error.
    #[must_use]
    pub fn bound(self) -> Option<(Name, Node)> {
        match self {
            Self::Binder {
                name,
                declared_type,
                ..
            } => Some((name, declared_type)),
            Self::Given { .. } | Self::Variadic | Self::Error => None,
        }
    }

    /// The name a binder writes: the one it binds, or the parameter a name
    /// given back names.
    #[must_use]
    pub fn name(self) -> Option<Name> {
        match self {
            Self::Binder { name, .. } | Self::Given { name, .. } => Some(name),
            Self::Variadic | Self::Error => None,
        }
    }

    /// The default a binder writes after `=`.
    #[must_use]
    pub fn default(self) -> Option<Node> {
        match self {
            Self::Binder { default, .. } | Self::Given { default, .. } => default,
            Self::Variadic | Self::Error => None,
        }
    }

    /// Whether the binder is `...`.
    #[must_use]
    pub fn is_variadic(self) -> bool {
        match self {
            Self::Variadic => true,
            Self::Binder { .. } | Self::Given { .. } | Self::Error => false,
        }
    }
}

/// A constructor in the body of a `type`.
#[derive(Clone, Copy)]
pub struct ConstructorDeclaration<'file> {
    pub public: bool,
    pub name: Option<Name>,
    /// The fields, where the constructor writes parentheses.
    pub fields: Option<Children<'file>>,
    pub result: Option<Node>,
}

/// A branch of a `match` or of an `else`.
#[derive(Clone, Copy)]
pub struct Branch {
    pub pattern: Node,
    pub body: Node,
}

/// The operands of an operation not yet walked.
#[derive(Clone, Copy)]
pub struct Operands<'file> {
    statement: Statement<'file>,
    children: Children<'file>,
    /// Where the operator before the next operand is, none before the
    /// first.
    operator: Option<u32>,
    first: u32,
}

impl Iterator for Operands<'_> {
    /// The operator before the operand, none before the first, and the
    /// operand.
    type Item = (Option<Operator>, Node);

    fn next(&mut self) -> Option<Self::Item> {
        let operand = self.children.next()?;
        let operator = self
            .operator
            .map(|at| self.statement.nodes.operators[at as usize]);
        self.operator = Some(self.operator.map_or(self.first, |at| at + 1));
        Some((operator, operand))
    }
}

impl<'file> Statement<'file> {
    /// The children of the next child, where `present`.
    fn optional_list(
        self,
        children: &mut Children<'file>,
        present: bool,
    ) -> Option<Children<'file>> {
        present
            .then(|| children.next())
            .flatten()
            .map(|list| self.children(list))
    }

    /// The name a node writes, where `named`.
    fn optional_name(self, node: Node, named: bool) -> Option<Name> {
        named.then(|| self.name_of(node))
    }

    /// The attributes written before a statement of the top level: a
    /// definition, a forward declaration or an `external`.
    #[must_use]
    pub fn attributes(self, node: Node) -> Option<Children<'file>> {
        match self.statement(node) {
            StatementForm::Definition { attributes, .. }
            | StatementForm::External { attributes, .. } => attributes,
            StatementForm::Declaration { .. } if self.has(node, bit::ATTRIBUTES) => {
                self.children(node).next().map(|list| self.children(list))
            }
            StatementForm::Declaration { .. }
            | StatementForm::Binding { .. }
            | StatementForm::Write { .. }
            | StatementForm::Expression(_)
            | StatementForm::Error => None,
        }
    }

    /// The statement a node of a block or of the top level is.
    #[must_use]
    pub fn statement(self, node: Node) -> StatementForm<'file> {
        let mut children = self.children(node);
        let public = self.has(node, bit::PUBLIC);
        let kind = self.kind(node);
        let attributes = if matches!(
            kind,
            NodeKind::Definition | NodeKind::Declaration | NodeKind::External
        ) && self.has(node, bit::ATTRIBUTES)
        {
            children.next().map(|list| self.children(list))
        } else {
            None
        };
        let form = match kind {
            NodeKind::Definition => {
                let declared_type = self
                    .has(node, bit::TYPED)
                    .then(|| children.next())
                    .flatten();
                children.next().map(|value| StatementForm::Definition {
                    attributes,
                    public,
                    name: self.name_of(node),
                    declared_type,
                    value,
                })
            }
            NodeKind::Declaration => {
                children
                    .next()
                    .map(|declared_type| StatementForm::Declaration {
                        public,
                        name: self.name_of(node),
                        declared_type,
                    })
            }
            NodeKind::External => children.next().map(|declared_type| {
                let name = self.name_of(node);
                StatementForm::External {
                    attributes,
                    public,
                    name,
                    declared_type,
                    // The symbol is the text after the name.
                    symbol: self
                        .has(node, bit::SYMBOL)
                        .then(|| Literal(Id::from_index(name.0.index() + 1))),
                }
            }),
            NodeKind::Binding => children
                .next()
                .zip(children.next())
                .map(|(pattern, value)| StatementForm::Binding {
                    pattern,
                    value,
                    exits: self.has(node, bit::EXITS).then_some(children),
                }),
            NodeKind::Write => {
                children
                    .next()
                    .zip(children.next())
                    .map(|(path, value)| StatementForm::Write {
                        name: self.name_of(path),
                        steps: self.children(path),
                        value,
                    })
            }
            NodeKind::Error => None,
            NodeKind::Path
            | NodeKind::Attributes
            | NodeKind::Attribute
            | NodeKind::Name
            | NodeKind::Literal
            | NodeKind::Hole
            | NodeKind::Sort
            | NodeKind::SelfValue
            | NodeKind::SelfType
            | NodeKind::Constructor
            | NodeKind::Marked
            | NodeKind::Operand
            | NodeKind::Call
            | NodeKind::Field
            | NodeKind::Dereference
            | NodeKind::Pointer
            | NodeKind::Break
            | NodeKind::Index
            | NodeKind::ConstructorStep
            | NodeKind::Entry
            | NodeKind::Binders
            | NodeKind::Binder
            | NodeKind::Given
            | NodeKind::Variadic
            | NodeKind::Tuple
            | NodeKind::List
            | NodeKind::Array
            | NodeKind::Block
            | NodeKind::Type
            | NodeKind::ConstructorDeclaration
            | NodeKind::Function
            | NodeKind::FunctionType
            | NodeKind::Lambda
            | NodeKind::Match
            | NodeKind::Branch
            | NodeKind::Loop
            | NodeKind::Product
            | NodeKind::Sum
            | NodeKind::Comparison
            | NodeKind::Alternatives
            | NodeKind::As => Some(StatementForm::Expression(node)),
        };
        form.unwrap_or(StatementForm::Error)
    }

    /// What gives an expression its type (`TypeSource`).
    #[must_use]
    pub fn type_source(self, node: Node) -> TypeSource<'file> {
        match self.expression(node) {
            Expression::Name(_) => TypeSource::Named,
            Expression::Operand { primary, .. } => match self.expression(primary).constructor() {
                Some(name) => TypeSource::Constructor {
                    node: primary,
                    name,
                },
                None => TypeSource::Named,
            },
            Expression::Constructor { name } => TypeSource::Constructor { node, name },
            Expression::Lambda { .. } => TypeSource::Lambda,
            Expression::Hole => TypeSource::Hole,
            Expression::Literal { kind, literal } => match kind.takes_the_type_expected() {
                true => TypeSource::Literal { kind, literal },
                false => TypeSource::Own,
            },
            Expression::Tuple { .. } => TypeSource::Tuple,
            Expression::List { .. } => TypeSource::List,
            Expression::Array { .. } => TypeSource::Array,
            Expression::Block { .. } | Expression::Match { .. } => TypeSource::EndsIn,
            Expression::Operation { .. } => match self.expression(node).operation() {
                Some(OperationForm::Arithmetic(operands)) => TypeSource::Arithmetic(operands),
                Some(OperationForm::Comparison(_)) | None => TypeSource::Own,
            },
            Expression::Sort
            | Expression::SelfValue
            | Expression::SelfType
            | Expression::Marked { .. }
            | Expression::TupleType { .. }
            | Expression::Type { .. }
            | Expression::Function { .. }
            | Expression::FunctionType { .. }
            | Expression::Loop { .. }
            | Expression::Error => TypeSource::Own,
        }
    }

    /// The primary of an operand called once and the entries of the call,
    /// where nothing else follows the primary: `f(a)`, `.Some(x)`.
    #[must_use]
    pub fn called_once(self, node: Node) -> Option<(Node, Children<'file>)> {
        let (primary, mut postfixes) = self.expression(node).operand()?;
        let (Some(call), None) = (postfixes.next(), postfixes.next()) else {
            return None;
        };
        self.postfix(call).call().map(|entries| (primary, entries))
    }

    /// The name and the fields of an expression that is nothing but a
    /// path, `name` or `name.field.field`; none for any other.
    #[must_use]
    pub fn path(self, node: Node) -> Option<(Name, Vec<Name>)> {
        let expression = self.expression(node);
        let Some((primary, postfixes)) = expression.operand() else {
            return expression.name().map(|name| (name, Vec::new()));
        };
        let name = self.expression(primary).name()?;
        let fields = postfixes
            .map(|postfix| self.postfix(postfix).field())
            .collect::<Option<Vec<Name>>>()?;
        Some((name, fields))
    }

    /// The attribute a child of the attributes of a statement is.
    #[must_use]
    pub fn attribute(self, node: Node) -> Attribute<'file> {
        Attribute {
            name: self.name_of(node),
            arguments: self.children(node),
        }
    }

    /// The expression a node is.
    #[must_use]
    pub fn expression(self, node: Node) -> Expression<'file> {
        #[cfg(test)]
        EXPRESSIONS_READ.with(|read| read.set(read.get() + 1));
        let mut children = self.children(node);
        let form = match self.kind(node) {
            NodeKind::Name => Some(Expression::Name(self.name_of(node))),
            NodeKind::Literal => Some(Expression::Literal {
                kind: LiteralKind::of_code(self.bits(node) & bit::LITERAL),
                literal: self.literal_of(node),
            }),
            NodeKind::Hole => Some(Expression::Hole),
            NodeKind::Sort => Some(Expression::Sort),
            NodeKind::SelfValue => Some(Expression::SelfValue),
            NodeKind::SelfType => Some(Expression::SelfType),
            NodeKind::Constructor => Some(Expression::Constructor {
                name: self.optional_name(node, self.has(node, bit::NAMED)),
            }),
            NodeKind::Marked => children.next().map(|operand| Expression::Marked {
                mark: Mark::of_code(self.bits(node) & bit::MARK),
                lowest: self.has(node, bit::LOWEST),
                constant: self.has(node, bit::CONSTANT),
                operand,
            }),
            NodeKind::Operand => children.next().map(|primary| Expression::Operand {
                primary,
                postfixes: children,
            }),
            NodeKind::Binders => Some(Expression::TupleType { binders: children }),
            NodeKind::Tuple => Some(Expression::Tuple { entries: children }),
            NodeKind::List => Some(Expression::List { items: children }),
            NodeKind::Array => children
                .next()
                .zip(children.next())
                .map(|(item, count)| Expression::Array { item, count }),
            NodeKind::Block => Some(Expression::Block {
                items: children,
                has_value: self.has(node, bit::VALUE),
            }),
            NodeKind::Type => {
                let parameters = self.optional_list(&mut children, self.has(node, bit::PARAMETERS));
                Some(Expression::Type {
                    name: self.optional_name(node, self.has(node, bit::NAMED)),
                    parameters,
                    constructors: children,
                })
            }
            NodeKind::Function => children.next().and_then(|binders| {
                let result = self
                    .has(node, bit::RESULT)
                    .then(|| children.next())
                    .flatten();
                children.next().map(|body| Expression::Function {
                    name: self.optional_name(node, self.has(node, bit::NAMED)),
                    binders: self.children(binders),
                    result,
                    body,
                })
            }),
            NodeKind::FunctionType => children.next().map(|binders| Expression::FunctionType {
                binders: self.children(binders),
                result: children.next(),
            }),
            NodeKind::Lambda => children
                .next()
                .zip(children.next())
                .map(|(parameters, body)| Expression::Lambda {
                    parameters: self.children(parameters),
                    body,
                }),
            NodeKind::Match => children.next().map(|scrutinee| Expression::Match {
                scrutinee,
                branches: children,
            }),
            NodeKind::Loop => {
                let invariants = self.optional_list(&mut children, self.has(node, bit::PARAMETERS));
                children.next().map(|body| Expression::Loop {
                    name: self.name_of(node),
                    invariants,
                    unbounded: self.has(node, bit::UNBOUNDED),
                    body,
                })
            }
            NodeKind::Product => Some(self.operation(node, Level::Product, children)),
            NodeKind::Sum => Some(self.operation(node, Level::Sum, children)),
            NodeKind::Comparison => Some(self.operation(node, Level::Comparison, children)),
            NodeKind::Error
            | NodeKind::Definition
            | NodeKind::Declaration
            | NodeKind::External
            | NodeKind::Binding
            | NodeKind::Write
            | NodeKind::Path
            | NodeKind::Attributes
            | NodeKind::Attribute
            | NodeKind::Call
            | NodeKind::Field
            | NodeKind::Dereference
            | NodeKind::Pointer
            | NodeKind::Break
            | NodeKind::Index
            | NodeKind::ConstructorStep
            | NodeKind::Entry
            | NodeKind::Binder
            | NodeKind::Given
            | NodeKind::Variadic
            | NodeKind::ConstructorDeclaration
            | NodeKind::Branch
            | NodeKind::Alternatives
            | NodeKind::As => None,
        };
        form.unwrap_or(Expression::Error)
    }

    fn literal_of(self, node: Node) -> Literal {
        Literal(self.name_of(node).0)
    }

    fn operation(self, node: Node, level: Level, children: Children<'file>) -> Expression<'file> {
        Expression::Operation {
            level,
            operands: Operands {
                statement: self,
                children,
                operator: None,
                first: self.field(node),
            },
        }
    }

    /// The postfix a child of an operand after the first, or a step of a
    /// write, is.
    #[must_use]
    pub fn postfix(self, node: Node) -> Postfix<'file> {
        let mut children = self.children(node);
        match self.kind(node) {
            NodeKind::Call => Postfix::Call(children),
            NodeKind::Field => Postfix::Field(self.name_of(node)),
            NodeKind::Dereference => Postfix::Dereference,
            NodeKind::Pointer => Postfix::Pointer,
            NodeKind::Break => Postfix::Break,
            NodeKind::Index => children.next().map_or(Postfix::Error, Postfix::Index),
            NodeKind::ConstructorStep => Postfix::Constructor,
            NodeKind::Error
            | NodeKind::Definition
            | NodeKind::Declaration
            | NodeKind::External
            | NodeKind::Binding
            | NodeKind::Write
            | NodeKind::Path
            | NodeKind::Attributes
            | NodeKind::Attribute
            | NodeKind::Name
            | NodeKind::Literal
            | NodeKind::Hole
            | NodeKind::Sort
            | NodeKind::SelfValue
            | NodeKind::SelfType
            | NodeKind::Constructor
            | NodeKind::Marked
            | NodeKind::Operand
            | NodeKind::Entry
            | NodeKind::Binders
            | NodeKind::Binder
            | NodeKind::Given
            | NodeKind::Variadic
            | NodeKind::Tuple
            | NodeKind::List
            | NodeKind::Array
            | NodeKind::Block
            | NodeKind::Type
            | NodeKind::ConstructorDeclaration
            | NodeKind::Function
            | NodeKind::FunctionType
            | NodeKind::Lambda
            | NodeKind::Match
            | NodeKind::Branch
            | NodeKind::Loop
            | NodeKind::Product
            | NodeKind::Sum
            | NodeKind::Comparison
            | NodeKind::Alternatives
            | NodeKind::As => Postfix::Error,
        }
    }

    /// The pattern a node is, where a pattern stands: before the `=` of a
    /// binding, at the head of a branch, as a parameter of a lambda, or as
    /// the value of an entry of one of these. `p as name` is the node of
    /// `as`, read as `p` with its alias.
    #[must_use]
    pub fn pattern(self, node: Node) -> Pattern<'file> {
        if self.kind(node) != NodeKind::As {
            return self.unaliased(node, None);
        }
        match self.children(node).next() {
            Some(inner) if self.kind(inner) != NodeKind::As => {
                self.unaliased(inner, Some(self.name_of(node)))
            }
            _ => Pattern::Error,
        }
    }

    /// The pattern a node is, written with no `as`, given the alias `as`
    /// gives it.
    fn unaliased(self, node: Node, alias: Option<Name>) -> Pattern<'file> {
        let mut children = self.children(node);
        let form = match self.kind(node) {
            NodeKind::Name => Some(Pattern::Binder {
                name: Some(self.name_of(node)),
                alias,
            }),
            NodeKind::Hole => Some(Pattern::Binder { name: None, alias }),
            // A constructor with nothing written after it.
            NodeKind::Constructor => match self.expression(node).constructor() {
                Some(Some(name)) => Some(Pattern::Apart {
                    head: Head::Constructor(Some(name)),
                    fields: self.children(node),
                    alias,
                }),
                Some(None) | None => None,
            },
            // A constructor and the `Call` of its fields.
            NodeKind::Operand => {
                children
                    .next()
                    .zip(children.next())
                    .and_then(|(primary, call)| {
                        let name = self.expression(primary).constructor()?;
                        let fields = self.postfix(call).call()?;
                        Some(Pattern::Apart {
                            head: Head::Constructor(name),
                            fields,
                            alias,
                        })
                    })
            }
            NodeKind::Tuple => Some(Pattern::Apart {
                head: Head::Tuple,
                fields: children,
                alias,
            }),
            NodeKind::Alternatives => Some(Pattern::Alternatives {
                sides: children,
                alias,
            }),
            NodeKind::Error
            | NodeKind::Definition
            | NodeKind::Declaration
            | NodeKind::External
            | NodeKind::Binding
            | NodeKind::Write
            | NodeKind::Path
            | NodeKind::Attributes
            | NodeKind::Attribute
            | NodeKind::Literal
            | NodeKind::Sort
            | NodeKind::SelfValue
            | NodeKind::SelfType
            | NodeKind::Marked
            | NodeKind::Call
            | NodeKind::Field
            | NodeKind::Dereference
            | NodeKind::Pointer
            | NodeKind::Break
            | NodeKind::Index
            | NodeKind::ConstructorStep
            | NodeKind::Entry
            | NodeKind::Binders
            | NodeKind::Binder
            | NodeKind::Given
            | NodeKind::Variadic
            | NodeKind::List
            | NodeKind::Array
            | NodeKind::Block
            | NodeKind::Type
            | NodeKind::ConstructorDeclaration
            | NodeKind::Function
            | NodeKind::FunctionType
            | NodeKind::Lambda
            | NodeKind::Match
            | NodeKind::Branch
            | NodeKind::Loop
            | NodeKind::Product
            | NodeKind::Sum
            | NodeKind::Comparison
            | NodeKind::As => None,
        };
        form.unwrap_or(Pattern::Error)
    }

    /// The patterns right inside a pattern: the value of each field of
    /// one that takes the value apart, and each side of `p | q`; none of
    /// a binder. A walk of a pattern whole is a loop over these, and
    /// whoever walks one reads here what each form holds. O(1) to make.
    pub fn pattern_parts(self, pattern: Node) -> impl Iterator<Item = Node> + use<'file> {
        let (fields, sides) = match self.pattern(pattern) {
            Pattern::Apart { fields, .. } => (Some(fields), None),
            Pattern::Alternatives { sides, .. } => (None, Some(sides)),
            Pattern::Binder { .. } | Pattern::Error => (None, None),
        };
        fields
            .into_iter()
            .flatten()
            .map(move |field| self.entry(field).value)
            .chain(sides.into_iter().flatten())
    }

    /// The names a pattern binds, each name `as` gives before the names
    /// of the pattern it names, and of `p | q` those of each side. O(the
    /// nodes of the pattern), with a stack of its own.
    #[must_use]
    pub fn bound_names(self, pattern: Node) -> Vec<Name> {
        let mut names = Vec::new();
        let mut patterns = vec![pattern];
        while let Some(pattern) = patterns.pop() {
            let form = self.pattern(pattern);
            names.extend(form.alias());
            names.extend(form.binder_name());
            patterns.extend(self.pattern_parts(pattern));
        }
        names
    }

    /// Whether nothing in an expression runs where it stands, by its form:
    /// names, literals, holes, types, functions and lambdas, whose bodies
    /// run where they are called, and constructors, tuples, lists and
    /// marks of such, read through fields and `.pointer`. A call that is
    /// not a constructor's, an operator, a part with ends of its own, a
    /// read through `.dereference` and an index may run, and so may a
    /// call after a field, which only the checker tells from a
    /// constructor (`language/values.md`, Hoisting). O(1): it is answered
    /// once for each node, as the statement is made (`nodes.rs`).
    #[must_use]
    pub fn runs_nothing(self, expression: Node) -> bool {
        self.nodes.runs_nothing[expression.index()]
    }

    /// Whether nothing in an expression runs where it stands
    /// (`runs_nothing`), given that answer of each expression right
    /// inside it, which `inside` reads. O(its children).
    pub(crate) fn runs_nothing_given(
        self,
        expression: Node,
        inside: impl Fn(Node) -> bool,
    ) -> bool {
        match self.expression(expression) {
            Expression::Name(_)
            | Expression::Literal { .. }
            | Expression::Hole
            | Expression::Sort
            | Expression::SelfValue
            | Expression::SelfType
            | Expression::Constructor { .. }
            | Expression::TupleType { .. }
            | Expression::Type { .. }
            | Expression::Function { .. }
            | Expression::FunctionType { .. }
            | Expression::Lambda { .. } => true,
            Expression::Marked { operand, .. } => inside(operand),
            Expression::Tuple { mut entries } => {
                entries.all(|entry| inside(self.entry(entry).value))
            }
            Expression::List { mut items } => items.all(inside),
            Expression::Array { item, count } => inside(item) && inside(count),
            Expression::Operand { primary, postfixes } => {
                // A call stands for a constructor only right after one.
                let mut constructor = self.expression(primary).constructor().is_some();
                if !inside(primary) {
                    return false;
                }
                for postfix in postfixes {
                    match self.postfix(postfix) {
                        Postfix::Call(mut entries) if constructor => {
                            if !entries.all(|entry| inside(self.entry(entry).value)) {
                                return false;
                            }
                            constructor = false;
                        }
                        Postfix::Constructor => constructor = true,
                        Postfix::Field(_) | Postfix::Pointer => constructor = false,
                        Postfix::Call(_)
                        | Postfix::Dereference
                        | Postfix::Break
                        | Postfix::Index(_)
                        | Postfix::Error => return false,
                    }
                }
                true
            }
            Expression::Block { .. }
            | Expression::Match { .. }
            | Expression::Loop { .. }
            | Expression::Operation { .. }
            | Expression::Error => false,
        }
    }

    /// The entry a child of a call, a constructor, a tuple or a pattern is.
    #[must_use]
    pub fn entry(self, node: Node) -> Entry {
        if self.kind(node) != NodeKind::Entry {
            return Entry {
                public: false,
                name: None,
                value: node,
            };
        }
        Entry {
            public: self.has(node, bit::PUBLIC),
            name: self.optional_name(node, self.has(node, bit::NAMED)),
            value: self.children(node).next().unwrap_or(node),
        }
    }

    /// The binder a child of a list of binders is.
    #[must_use]
    pub fn binder(self, node: Node) -> BinderForm {
        let mut children = self.children(node);
        match self.kind(node) {
            NodeKind::Binder => {
                children
                    .next()
                    .map_or(BinderForm::Error, |declared_type| BinderForm::Binder {
                        name: self.name_of(node),
                        declared_type,
                        default: children.next(),
                    })
            }
            NodeKind::Given => BinderForm::Given {
                name: self.name_of(node),
                default: children.next(),
            },
            NodeKind::Variadic => BinderForm::Variadic,
            NodeKind::Error
            | NodeKind::Definition
            | NodeKind::Declaration
            | NodeKind::External
            | NodeKind::Binding
            | NodeKind::Write
            | NodeKind::Path
            | NodeKind::Attributes
            | NodeKind::Attribute
            | NodeKind::Name
            | NodeKind::Literal
            | NodeKind::Hole
            | NodeKind::Sort
            | NodeKind::SelfValue
            | NodeKind::SelfType
            | NodeKind::Constructor
            | NodeKind::Marked
            | NodeKind::Operand
            | NodeKind::Call
            | NodeKind::Field
            | NodeKind::Dereference
            | NodeKind::Pointer
            | NodeKind::Break
            | NodeKind::Index
            | NodeKind::ConstructorStep
            | NodeKind::Entry
            | NodeKind::Binders
            | NodeKind::Tuple
            | NodeKind::List
            | NodeKind::Array
            | NodeKind::Block
            | NodeKind::Type
            | NodeKind::ConstructorDeclaration
            | NodeKind::Function
            | NodeKind::FunctionType
            | NodeKind::Lambda
            | NodeKind::Match
            | NodeKind::Branch
            | NodeKind::Loop
            | NodeKind::Product
            | NodeKind::Sum
            | NodeKind::Comparison
            | NodeKind::Alternatives
            | NodeKind::As => BinderForm::Error,
        }
    }

    /// The constructor a child of a `type` after its parameters is.
    #[must_use]
    pub fn constructor(self, node: Node) -> ConstructorDeclaration<'file> {
        let mut children = self.children(node);
        ConstructorDeclaration {
            public: self.has(node, bit::PUBLIC),
            name: self.optional_name(node, self.has(node, bit::NAMED)),
            fields: self.optional_list(&mut children, self.has(node, bit::PARAMETERS)),
            result: children.next(),
        }
    }

    /// The branch a child of a `match` after its scrutinee, or of a binding
    /// after its value, is.
    #[must_use]
    pub fn branch(self, node: Node) -> Option<Branch> {
        let mut children = self.children(node);
        children
            .next()
            .zip(children.next())
            .map(|(pattern, body)| Branch { pattern, body })
    }
}

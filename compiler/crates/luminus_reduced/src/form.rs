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

/// `name` or `name(arguments)` in `#[...]`.
#[derive(Clone, Copy)]
pub struct Attribute<'file> {
    pub name: Name,
    pub arguments: Children<'file>,
}

/// A mark before an operand.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mark {
    Free,
    Linear,
    Ghost,
    Tracked,
    Proposition,
}

/// The level at which operators bind, tightest first.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Level {
    Product,
    Sum,
    Comparison,
}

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
        match self.of_place() {
            Some(OfPlace::Step(Step::Field(name))) => Some(name),
            Some(OfPlace::Step(Step::Index(_) | Step::Dereference) | OfPlace::Pointer) | None => {
                None
            }
        }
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

impl Pattern<'_> {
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
        match self {
            Self::Binder { name, alias: None } => name,
            Self::Binder { .. } | Self::Apart { .. } | Self::Alternatives { .. } | Self::Error => {
                None
            }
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
        let mut children = self.children(node);
        let form = match self.kind(node) {
            NodeKind::Name => Some(Expression::Name(self.name_of(node))),
            NodeKind::Literal => Some(Expression::Literal {
                kind: match self.bits(node) & bit::LITERAL {
                    0 => LiteralKind::Number,
                    1 => LiteralKind::Float,
                    _ => LiteralKind::String,
                },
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
                mark: match self.bits(node) & bit::MARK {
                    1 => Some(Mark::Free),
                    2 => Some(Mark::Linear),
                    3 => Some(Mark::Ghost),
                    4 => Some(Mark::Tracked),
                    5 => Some(Mark::Proposition),
                    _ => None,
                },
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
            NodeKind::Constructor => match self.expression(node) {
                Expression::Constructor { name: Some(name) } => Some(Pattern::Apart {
                    head: Head::Constructor(Some(name)),
                    fields: self.children(node),
                    alias,
                }),
                Expression::Name(_)
                | Expression::Literal { .. }
                | Expression::Hole
                | Expression::Sort
                | Expression::SelfValue
                | Expression::SelfType
                | Expression::Constructor { .. }
                | Expression::Marked { .. }
                | Expression::Operand { .. }
                | Expression::TupleType { .. }
                | Expression::Tuple { .. }
                | Expression::List { .. }
                | Expression::Array { .. }
                | Expression::Block { .. }
                | Expression::Type { .. }
                | Expression::Function { .. }
                | Expression::FunctionType { .. }
                | Expression::Lambda { .. }
                | Expression::Match { .. }
                | Expression::Loop { .. }
                | Expression::Operation { .. }
                | Expression::Error => None,
            },
            // A constructor and the `Call` of its fields.
            NodeKind::Operand => {
                children
                    .next()
                    .zip(children.next())
                    .and_then(
                        |(primary, call)| match (self.expression(primary), self.kind(call)) {
                            (Expression::Constructor { name }, NodeKind::Call) => {
                                Some(Pattern::Apart {
                                    head: Head::Constructor(name),
                                    fields: self.children(call),
                                    alias,
                                })
                            }
                            _ => None,
                        },
                    )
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
            match form {
                Pattern::Binder { name, .. } => names.extend(name),
                Pattern::Apart { fields, .. } => {
                    patterns.extend(fields.map(|field| self.entry(field).value));
                }
                Pattern::Alternatives { sides, .. } => patterns.extend(sides),
                Pattern::Error => {}
            }
        }
        names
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

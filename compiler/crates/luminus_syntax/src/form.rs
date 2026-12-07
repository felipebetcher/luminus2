//! The forms of the grammar, read from a node.
//!
//! A form is made when it is asked for, from the kind, the flags and the
//! children of its node, in O(1): a reader matches on forms and never on
//! how a node is laid out. A node the form does not fit, which only a
//! syntax error leaves, reads as the `Error` of the form.

use crate::token::TokenKind;
use crate::tree::{Children, Node, NodeKind, Statement, Token, flag};

/// A statement, of the top level or of a block.
#[derive(Clone, Copy)]
pub enum StatementForm<'tree> {
    Definition {
        attributes: Option<Children<'tree>>,
        public: bool,
        name: Token,
        declared_type: Option<Node>,
        value: Node,
    },
    Declaration {
        public: bool,
        name: Token,
        declared_type: Node,
    },
    External {
        attributes: Option<Children<'tree>>,
        public: bool,
        name: Token,
        declared_type: Node,
        symbol: Option<Token>,
    },
    Binding {
        pattern: Node,
        value: Node,
        /// The branches after `else`.
        exits: Option<Children<'tree>>,
    },
    Write {
        name: Token,
        /// `Postfix::Field`, `Postfix::Dereference` and `Postfix::Index`.
        steps: Children<'tree>,
        value: Node,
    },
    /// An expression standing as a statement, or as the value of a block.
    Expression(Node),
    Error,
}

/// `name` or `name(arguments)` in `#[...]`.
#[derive(Clone, Copy)]
pub struct Attribute<'tree> {
    pub name: Token,
    pub arguments: Children<'tree>,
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

impl Mark {
    /// The mark a token writes, where it writes one.
    #[must_use]
    pub(crate) fn of_token(kind: TokenKind) -> Option<Self> {
        match kind {
            TokenKind::Free => Some(Self::Free),
            TokenKind::Linear => Some(Self::Linear),
            TokenKind::Ghost => Some(Self::Ghost),
            TokenKind::Tracked => Some(Self::Tracked),
            TokenKind::Proposition => Some(Self::Proposition),
            TokenKind::LeftParenthesis
            | TokenKind::RightParenthesis
            | TokenKind::LeftBrace
            | TokenKind::RightBrace
            | TokenKind::LeftBracket
            | TokenKind::RightBracket
            | TokenKind::Comma
            | TokenKind::Colon
            | TokenKind::Semicolon
            | TokenKind::Dot
            | TokenKind::Ellipsis
            | TokenKind::Equal
            | TokenKind::EqualEqual
            | TokenKind::NotEqual
            | TokenKind::Arrow
            | TokenKind::FatArrow
            | TokenKind::Star
            | TokenKind::Slash
            | TokenKind::Percent
            | TokenKind::Plus
            | TokenKind::Minus
            | TokenKind::Less
            | TokenKind::LessEqual
            | TokenKind::Greater
            | TokenKind::GreaterEqual
            | TokenKind::Bar
            | TokenKind::Hash
            | TokenKind::Underscore
            | TokenKind::Sort
            | TokenKind::Type
            | TokenKind::Function
            | TokenKind::Match
            | TokenKind::As
            | TokenKind::Else
            | TokenKind::Loop
            | TokenKind::Break
            | TokenKind::Unbounded
            | TokenKind::Public
            | TokenKind::External
            | TokenKind::SelfValue
            | TokenKind::SelfType
            | TokenKind::Constant
            | TokenKind::Pointer
            | TokenKind::Mutable
            | TokenKind::Dereference
            | TokenKind::Name
            | TokenKind::Number
            | TokenKind::Float
            | TokenKind::String
            | TokenKind::UnclosedString
            | TokenKind::Unknown
            | TokenKind::End => None,
        }
    }

    /// The bits a node holds its mark in, zero for none: the one coding
    /// of a mark, which the tree and the reduced form both hold.
    #[must_use]
    pub fn code(mark: Option<Self>) -> u8 {
        match mark {
            None => 0,
            Some(Self::Free) => 1,
            Some(Self::Linear) => 2,
            Some(Self::Ghost) => 3,
            Some(Self::Tracked) => 4,
            Some(Self::Proposition) => 5,
        }
    }

    /// The mark the bits of a node hold, none for zero (`code`).
    #[must_use]
    pub fn of_code(code: u8) -> Option<Self> {
        [
            Self::Free,
            Self::Linear,
            Self::Ghost,
            Self::Tracked,
            Self::Proposition,
        ]
        .into_iter()
        .find(|mark| Self::code(Some(*mark)) == code)
    }
}

/// The level at which operators bind, tightest first.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Level {
    Product,
    Sum,
    Comparison,
}

/// An expression.
#[derive(Clone, Copy)]
pub enum Expression<'tree> {
    Name(Token),
    Number(Token),
    Float(Token),
    String(Token),
    Hole,
    Sort,
    SelfValue,
    SelfType,
    Constructor {
        name: Token,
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
        postfixes: Children<'tree>,
    },
    UnnamedConstructor {
        entries: Children<'tree>,
    },
    TupleType {
        binders: Children<'tree>,
    },
    Tuple {
        entries: Children<'tree>,
    },
    List {
        items: Children<'tree>,
    },
    Array {
        item: Node,
        count: Node,
    },
    Block {
        /// The statements, and after them the value where `has_value`.
        items: Children<'tree>,
        has_value: bool,
    },
    Type {
        name: Option<Token>,
        parameters: Option<Children<'tree>>,
        constructors: Children<'tree>,
    },
    Function {
        name: Option<Token>,
        binders: Children<'tree>,
        result: Option<Node>,
        body: Option<Node>,
    },
    Lambda {
        parameters: Children<'tree>,
        body: Node,
    },
    Match {
        scrutinee: Node,
        branches: Children<'tree>,
    },
    Loop {
        name: Token,
        invariants: Option<Children<'tree>>,
        unbounded: bool,
        body: Node,
    },
    /// Operands joined by the operators of one level, read from the left.
    Operation {
        level: Level,
        operands: Operands<'tree>,
    },
    Error,
}

/// What follows a primary in an operand, or a name in a write.
#[derive(Clone, Copy)]
pub enum Postfix<'tree> {
    Call(Children<'tree>),
    Field(Token),
    Dereference,
    Pointer,
    Break,
    Index(Node),
    UnnamedConstructor(Children<'tree>),
    Error,
}

/// A pattern.
#[derive(Clone, Copy)]
pub enum Pattern<'tree> {
    Name(Token),
    Hole,
    Constructor {
        name: Token,
        /// The fields, where the pattern writes parentheses.
        fields: Option<Children<'tree>>,
    },
    UnnamedConstructor {
        fields: Children<'tree>,
    },
    Tuple {
        fields: Children<'tree>,
    },
    Alternatives(Children<'tree>),
    As {
        pattern: Node,
        name: Token,
    },
    Error,
}

/// An entry of a call, a constructor, a tuple or a pattern.
#[derive(Clone, Copy)]
pub struct Entry {
    pub public: bool,
    pub name: Option<Token>,
    pub value: Node,
}

/// An entry of a list of binders.
#[derive(Clone, Copy)]
pub enum BinderForm {
    Binder {
        name: Token,
        declared_type: Node,
        default: Option<Node>,
    },
    /// A name with no type in a result: the parameter of that name given
    /// back.
    Given {
        name: Token,
        default: Option<Node>,
    },
    /// `...`.
    Variadic,
    Error,
}

/// A constructor in the body of a `type`.
#[derive(Clone, Copy)]
pub struct ConstructorDeclaration<'tree> {
    pub public: bool,
    pub name: Option<Token>,
    /// The fields, where the constructor writes parentheses.
    pub fields: Option<Children<'tree>>,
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
pub struct Operands<'tree> {
    statement: Statement<'tree>,
    children: Children<'tree>,
    first: bool,
}

impl Iterator for Operands<'_> {
    /// The operator before the operand, none before the first, and the
    /// operand.
    type Item = (Option<TokenKind>, Node);

    fn next(&mut self) -> Option<Self::Item> {
        let operand = self.children.next()?;
        let operator = if self.first {
            None
        } else {
            let before = self.statement.first_token(operand).index() - 1;
            Some(self.statement.token_kind(Token::from_index(before)))
        };
        self.first = false;
        Some((operator, operand))
    }
}

impl<'tree> Statement<'tree> {
    fn has(self, node: Node, flag: u8) -> bool {
        self.flags(node) & flag != 0
    }

    /// The token `offset` places after the first of `node`.
    fn token_at(self, node: Node, offset: usize) -> Token {
        self.token_after(self.first_token(node), offset)
    }

    fn last_token(self, node: Node) -> Token {
        self.token_at(node, self.token_count(node) - 1)
    }

    /// The children of the next child, where `present`.
    fn optional_list(
        self,
        children: &mut Children<'tree>,
        present: bool,
    ) -> Option<Children<'tree>> {
        present
            .then(|| children.next())
            .flatten()
            .map(|list| self.children(list))
    }

    /// The attributes written before a statement of the top level: a
    /// definition, a forward declaration or an `external`.
    #[must_use]
    pub fn attributes(self, node: Node) -> Option<Children<'tree>> {
        match self.statement(node) {
            StatementForm::Definition { attributes, .. }
            | StatementForm::External { attributes, .. } => attributes,
            StatementForm::Declaration { .. } if self.has(node, flag::ATTRIBUTES) => {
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
    pub fn statement(self, node: Node) -> StatementForm<'tree> {
        let mut children = self.children(node);
        let public = self.has(node, flag::PUBLIC);
        let mut head = usize::from(public);
        let kind = self.kind(node);
        let attributes = if matches!(
            kind,
            NodeKind::Definition | NodeKind::Declaration | NodeKind::External
        ) && self.has(node, flag::ATTRIBUTES)
        {
            let list = children.next();
            head += list.map_or(0, |list| self.token_count(list));
            list.map(|list| self.children(list))
        } else {
            None
        };
        let form = match kind {
            NodeKind::Definition => {
                let declared_type = self
                    .has(node, flag::TYPED)
                    .then(|| children.next())
                    .flatten();
                children.next().map(|value| StatementForm::Definition {
                    attributes,
                    public,
                    name: self.token_at(node, head),
                    declared_type,
                    value,
                })
            }
            NodeKind::Declaration => {
                children
                    .next()
                    .map(|declared_type| StatementForm::Declaration {
                        public,
                        name: self.token_at(node, head),
                        declared_type,
                    })
            }
            NodeKind::External => children
                .next()
                .map(|declared_type| StatementForm::External {
                    attributes,
                    public,
                    name: self.token_at(node, head + 1),
                    declared_type,
                    symbol: self
                        .has(node, flag::SYMBOL)
                        .then(|| self.token_at(node, self.token_count(node) - 2)),
                }),
            NodeKind::Binding => children
                .next()
                .zip(children.next())
                .map(|(pattern, value)| StatementForm::Binding {
                    pattern,
                    value,
                    exits: self.has(node, flag::EXITS).then_some(children),
                }),
            NodeKind::Write => {
                children
                    .next()
                    .zip(children.next())
                    .map(|(path, value)| StatementForm::Write {
                        name: self.first_token(path),
                        steps: self.children(path),
                        value,
                    })
            }
            NodeKind::Error => None,
            NodeKind::Path
            | NodeKind::Attributes
            | NodeKind::Attribute
            | NodeKind::Name
            | NodeKind::Number
            | NodeKind::Float
            | NodeKind::String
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
            | NodeKind::UnnamedConstructor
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

    /// The attribute a child of the attributes of a statement is.
    #[must_use]
    pub fn attribute(self, node: Node) -> Attribute<'tree> {
        Attribute {
            name: self.first_token(node),
            arguments: self.children(node),
        }
    }

    /// The expression a node is.
    #[must_use]
    pub fn expression(self, node: Node) -> Expression<'tree> {
        let mut children = self.children(node);
        let first = self.first_token(node);
        let form = match self.kind(node) {
            NodeKind::Name => Some(Expression::Name(first)),
            NodeKind::Number => Some(Expression::Number(first)),
            NodeKind::Float => Some(Expression::Float(first)),
            NodeKind::String => Some(Expression::String(first)),
            NodeKind::Hole => Some(Expression::Hole),
            NodeKind::Sort => Some(Expression::Sort),
            NodeKind::SelfValue => Some(Expression::SelfValue),
            NodeKind::SelfType => Some(Expression::SelfType),
            NodeKind::Constructor => Some(Expression::Constructor {
                name: self.token_at(node, 1),
            }),
            NodeKind::Marked => children.next().map(|operand| Expression::Marked {
                mark: Mark::of_code(self.flags(node) & flag::MARK),
                lowest: self.has(node, flag::LOWEST),
                constant: self.has(node, flag::CONSTANT),
                operand,
            }),
            NodeKind::Operand => children.next().map(|primary| Expression::Operand {
                primary,
                postfixes: children,
            }),
            NodeKind::UnnamedConstructor => {
                Some(Expression::UnnamedConstructor { entries: children })
            }
            NodeKind::Binders => Some(Expression::TupleType { binders: children }),
            NodeKind::Tuple => Some(Expression::Tuple { entries: children }),
            NodeKind::List => Some(Expression::List { items: children }),
            NodeKind::Array => children
                .next()
                .zip(children.next())
                .map(|(item, count)| Expression::Array { item, count }),
            NodeKind::Block => Some(Expression::Block {
                items: children,
                has_value: self.has(node, flag::VALUE),
            }),
            NodeKind::Type => {
                let parameters =
                    self.optional_list(&mut children, self.has(node, flag::PARAMETERS));
                Some(Expression::Type {
                    name: self.has(node, flag::NAMED).then(|| self.token_at(node, 1)),
                    parameters,
                    constructors: children,
                })
            }
            NodeKind::Function => children.next().map(|binders| Expression::Function {
                name: self.has(node, flag::NAMED).then(|| self.token_at(node, 1)),
                binders: self.children(binders),
                result: self
                    .has(node, flag::RESULT)
                    .then(|| children.next())
                    .flatten(),
                body: self
                    .has(node, flag::BODY)
                    .then(|| children.next())
                    .flatten(),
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
                let invariants =
                    self.optional_list(&mut children, self.has(node, flag::PARAMETERS));
                children.next().map(|body| Expression::Loop {
                    name: self.token_at(node, 1),
                    invariants,
                    unbounded: self.has(node, flag::UNBOUNDED),
                    body,
                })
            }
            NodeKind::Product => Some(self.operation(Level::Product, children)),
            NodeKind::Sum => Some(self.operation(Level::Sum, children)),
            NodeKind::Comparison => Some(self.operation(Level::Comparison, children)),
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

    fn operation(self, level: Level, children: Children<'tree>) -> Expression<'tree> {
        Expression::Operation {
            level,
            operands: Operands {
                statement: self,
                children,
                first: true,
            },
        }
    }

    /// The postfix a child of an operand after the first, or a step of a
    /// write, is.
    #[must_use]
    pub fn postfix(self, node: Node) -> Postfix<'tree> {
        let mut children = self.children(node);
        match self.kind(node) {
            NodeKind::Call => Postfix::Call(children),
            NodeKind::Field => Postfix::Field(self.token_at(node, 1)),
            NodeKind::Dereference => Postfix::Dereference,
            NodeKind::Pointer => Postfix::Pointer,
            NodeKind::Break => Postfix::Break,
            NodeKind::Index => children.next().map_or(Postfix::Error, Postfix::Index),
            NodeKind::UnnamedConstructor => Postfix::UnnamedConstructor(children),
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
            | NodeKind::Number
            | NodeKind::Float
            | NodeKind::String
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
    /// the value of an entry of one of these.
    #[must_use]
    pub fn pattern(self, node: Node) -> Pattern<'tree> {
        let mut children = self.children(node);
        let form = match self.kind(node) {
            NodeKind::Name => Some(Pattern::Name(self.first_token(node))),
            NodeKind::Hole => Some(Pattern::Hole),
            NodeKind::Constructor => Some(Pattern::Constructor {
                name: self.token_at(node, 1),
                fields: None,
            }),
            NodeKind::Operand => {
                children
                    .next()
                    .zip(children.next())
                    .map(|(primary, call)| Pattern::Constructor {
                        name: self.token_at(primary, 1),
                        fields: Some(self.children(call)),
                    })
            }
            NodeKind::UnnamedConstructor => Some(Pattern::UnnamedConstructor { fields: children }),
            NodeKind::Tuple => Some(Pattern::Tuple { fields: children }),
            NodeKind::Alternatives => Some(Pattern::Alternatives(children)),
            NodeKind::As => children.next().map(|pattern| Pattern::As {
                pattern,
                name: self.last_token(node),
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
            | NodeKind::Number
            | NodeKind::Float
            | NodeKind::String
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
            | NodeKind::Lambda
            | NodeKind::Match
            | NodeKind::Branch
            | NodeKind::Loop
            | NodeKind::Product
            | NodeKind::Sum
            | NodeKind::Comparison => None,
        };
        form.unwrap_or(Pattern::Error)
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
        let public = self.has(node, flag::PUBLIC);
        Entry {
            public,
            name: self
                .has(node, flag::NAMED)
                .then(|| self.token_at(node, usize::from(public))),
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
                        name: self.first_token(node),
                        declared_type,
                        default: children.next(),
                    })
            }
            NodeKind::Given => BinderForm::Given {
                name: self.first_token(node),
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
            | NodeKind::Number
            | NodeKind::Float
            | NodeKind::String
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
            | NodeKind::UnnamedConstructor
            | NodeKind::Entry
            | NodeKind::Binders
            | NodeKind::Tuple
            | NodeKind::List
            | NodeKind::Array
            | NodeKind::Block
            | NodeKind::Type
            | NodeKind::ConstructorDeclaration
            | NodeKind::Function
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
    pub fn constructor(self, node: Node) -> ConstructorDeclaration<'tree> {
        let mut children = self.children(node);
        let public = self.has(node, flag::PUBLIC);
        ConstructorDeclaration {
            public,
            name: self
                .has(node, flag::NAMED)
                .then(|| self.token_at(node, usize::from(public))),
            fields: self.optional_list(&mut children, self.has(node, flag::PARAMETERS)),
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

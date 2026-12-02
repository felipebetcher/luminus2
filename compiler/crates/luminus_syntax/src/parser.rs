//! The parser: the tokens of a file into its tree.
//!
//! **No recursion.** The parser is a loop that takes a state from a stack
//! on the heap and runs it; a state that needs an inner form pushes what
//! comes after it and then the inner form, as Carbon's parser does
//! (`toolchain/docs/parse.md`, "Parse stack"). The stack of the thread
//! stays constant, so nesting is bounded by memory alone and no program is
//! refused for its depth. Time is O(tokens). Space is one state, of at most
//! 36 bytes, for each form that is open.
//!
//! **Nodes.** A node is written when its form ends, after its children,
//! with the size of its subtree. So a parent that is known only after its
//! first child, as the sum around `a` in `a + b`, costs nothing to add.
//! When a top-level statement ends its nodes are moved to preorder in one
//! pass (`SyntaxTree::push_statement`).
//!
//! **No scan ahead.** A state decides by the next three tokens at most.
//! The head of a statement of a block may be a pattern or an expression,
//! and which one is known only at the `=` or the `;` after it. It is read
//! once as an entry that may be either; then one walk checks that it is a
//! pattern, or that it holds no `|`, `as` or `public`. This is the cover
//! grammar of ECMAScript for a destructuring assignment.
//!
//! **Operators.** The three levels are one state that holds where the
//! comparison, the sum and the product in progress started. An operation
//! is one node with all its operands, so a long chain does not nest.
//!
//! **Recovery.** On a token a state cannot take, the error is reported
//! once. Tokens are then skipped, a bracketed group as a whole, until one
//! that a state on the stack awaits: its `,`, its `;`, its closing bracket,
//! or the end of the file. The states above that one are dropped and the
//! parse goes on there. A `,` is awaited only inside the innermost
//! brackets; a `;` also through parentheses; `)` and `]` through
//! parentheses and square brackets; `}` and the end of the file through
//! everything. No statement start is awaited, since a statement of
//! Luminus starts with no keyword. No other error is reported until a
//! token has been taken. These are the recovery sets of Kladov's
//! "Resilient LL Parsing Tutorial", the follow sets of the ancestors,
//! found on the stack and not listed by hand.
//!
//! Every node that was open when an error was found is written as
//! `Error`, up to its top-level statement: each mark holds the count of
//! errors at its time, and a node closes as itself only when the count has
//! not moved.

use crate::error::{Expectation, Expectations, Misplaced, SyntaxError, SyntaxErrorKind};
use crate::token::TokenKind;
use crate::tree::{NodeKind, Record, SyntaxTree, flag};

/// Where a node that is still open started.
#[derive(Clone, Copy)]
struct Mark {
    /// How many nodes the statement had.
    record: u32,
    /// The token the parser stood at.
    token: u32,
    /// How many errors had been found.
    damage: u32,
}

/// What an entry may be.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Expression,
    /// A pattern or an expression: the head of a statement of a block.
    Either,
    Pattern,
    /// The tuple pattern of a top-level statement, where `public` stands.
    Module,
}

/// A list between brackets, its entries separated by `,`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ListKind {
    Call,
    UnnamedConstructor,
    Tuple,
    LambdaParameters,
    /// The binders of a tuple type, a type, a constructor or a loop.
    Binders,
    /// The binders of a function.
    Parameters,
    /// The binders of the function type of an `external`, before its `...`.
    VariadicParameters,
    /// The fields of a result: binders, and names with no type.
    Given,
    /// The items of `[...]`.
    Items,
    Attributes,
    AttributeArguments,
}

impl ListKind {
    fn closer(self) -> TokenKind {
        match self {
            Self::Items | Self::Attributes => TokenKind::RightBracket,
            Self::Call
            | Self::UnnamedConstructor
            | Self::Tuple
            | Self::LambdaParameters
            | Self::Binders
            | Self::Parameters
            | Self::VariadicParameters
            | Self::Given
            | Self::AttributeArguments => TokenKind::RightParenthesis,
        }
    }
}

/// What a state is to a recovery: the brackets it stands for, or a statement
/// that waits for its `;`.
#[derive(Clone, Copy)]
enum Anchor {
    Round,
    Square,
    Curly,
    Statement,
}

const PRODUCT: u8 = 1;
const SUM: u8 = 2;
const COMPARISON: u8 = 4;

/// No token index.
const NONE: u32 = u32::MAX;

/// What is left to do of a form that is open.
#[derive(Clone, Copy)]
enum Frame {
    /// Between two top-level statements.
    File,
    /// At the start of a statement.
    Statement {
        top: bool,
    },
    /// After the attributes of a statement.
    StatementHead {
        mark: Mark,
        flags: u8,
        top: bool,
    },
    /// After the type of an `external`.
    ExternalType {
        mark: Mark,
        flags: u8,
    },
    /// After the type of `name: type`.
    TypedAfterType {
        mark: Mark,
        flags: u8,
        top: bool,
    },
    /// After the entry a statement starts with.
    HeadEnd {
        mark: Mark,
        top: bool,
    },
    /// After the value of a binding.
    BindingAfterValue {
        mark: Mark,
        top: bool,
    },
    /// Among the steps of a write.
    WritePath {
        mark: Mark,
        path: Mark,
    },
    /// Before the `;` of a statement.
    StatementEnd {
        mark: Mark,
        kind: NodeKind,
        flags: u8,
    },
    /// At the start of an entry: an expression, a pattern, or either.
    Entry {
        mode: Mode,
    },
    /// At the start of an operand, before its prefixes.
    Operand {
        mode: Mode,
    },
    /// After a primary or one of its postfixes.
    Postfix {
        mark: Mark,
        mode: Mode,
        constructor: bool,
        any: bool,
    },
    /// After an operand of an operation. `side` and `term` are the node
    /// count and the token where the sum and the product in progress
    /// started; `open` says which of the three levels has an operator.
    Chain {
        start: Mark,
        side: (u32, u32),
        term: (u32, u32),
        mode: Mode,
        open: u8,
    },
    /// After a pattern that follows a `|`.
    Alternatives {
        start: Mark,
        mode: Mode,
    },
    /// In a list: before an entry, or after one.
    List {
        kind: ListKind,
        mark: Mark,
        mode: Mode,
        after: bool,
    },
    /// After the first item of `[...]`.
    FirstItem {
        mark: Mark,
    },
    /// After the type of a binder.
    BinderType {
        mark: Mark,
    },
    /// Between two statements of a block. `errors` is how many errors had
    /// been reported when the block opened.
    Block {
        mark: Mark,
        errors: u32,
    },
    /// Between two branches.
    Branches,
    /// After the pattern of a branch.
    BranchBody {
        mark: Mark,
    },
    /// After the head of a `type`.
    TypeBody {
        mark: Mark,
        flags: u8,
    },
    /// Between two constructors. `unnamed` is the token of a constructor
    /// with no name.
    Constructors {
        mark: Mark,
        flags: u8,
        after: bool,
        count: u32,
        unnamed: u32,
    },
    /// After the name and the fields of a constructor.
    ConstructorResult {
        mark: Mark,
        flags: u8,
    },
    FunctionAfterBinders {
        mark: Mark,
        flags: u8,
    },
    /// After the result of a function.
    FunctionBody {
        mark: Mark,
        flags: u8,
    },
    /// After the parameters of a lambda.
    LambdaBody {
        mark: Mark,
        parameters: Mark,
    },
    /// After the scrutinee of a `match`.
    MatchBody {
        mark: Mark,
    },
    /// After the invariants of a loop.
    LoopHead {
        mark: Mark,
        flags: u8,
    },
    /// Before the closing bracket of an index or of an array.
    Close {
        mark: Mark,
        kind: NodeKind,
    },
    /// A node to close with no token more.
    Finish {
        mark: Mark,
        kind: NodeKind,
        flags: u8,
    },
}

impl Frame {
    /// Whether the state takes `kind` when the parse comes back to it.
    fn awaits(self, kind: TokenKind) -> bool {
        match self {
            Self::File => kind == TokenKind::End,
            Self::StatementEnd { .. }
            | Self::ExternalType { .. }
            | Self::TypedAfterType { .. }
            | Self::HeadEnd { .. }
            | Self::BindingAfterValue { .. } => kind == TokenKind::Semicolon,
            Self::List {
                kind: list,
                after: true,
                ..
            } => kind == TokenKind::Comma || kind == list.closer(),
            Self::FirstItem { .. } => matches!(
                kind,
                TokenKind::Comma | TokenKind::Semicolon | TokenKind::RightBracket
            ),
            Self::Block { .. } | Self::Branches => kind == TokenKind::RightBrace,
            Self::Constructors { after: true, .. } => matches!(
                kind,
                TokenKind::Comma | TokenKind::Semicolon | TokenKind::RightBrace
            ),
            Self::Close { .. } => kind == TokenKind::RightBracket,
            Self::Statement { .. }
            | Self::StatementHead { .. }
            | Self::WritePath { .. }
            | Self::Entry { .. }
            | Self::Operand { .. }
            | Self::Postfix { .. }
            | Self::Chain { .. }
            | Self::Alternatives { .. }
            | Self::List { .. }
            | Self::BinderType { .. }
            | Self::BranchBody { .. }
            | Self::TypeBody { .. }
            | Self::Constructors { .. }
            | Self::ConstructorResult { .. }
            | Self::FunctionAfterBinders { .. }
            | Self::FunctionBody { .. }
            | Self::LambdaBody { .. }
            | Self::MatchBody { .. }
            | Self::LoopHead { .. }
            | Self::Finish { .. } => false,
        }
    }

    fn anchor(self) -> Option<Anchor> {
        match self {
            Self::List { kind, .. } => Some(if kind.closer() == TokenKind::RightBracket {
                Anchor::Square
            } else {
                Anchor::Round
            }),
            Self::FirstItem { .. } | Self::Close { .. } => Some(Anchor::Square),
            Self::Block { .. } | Self::Branches | Self::Constructors { .. } => Some(Anchor::Curly),
            Self::StatementEnd { .. }
            | Self::ExternalType { .. }
            | Self::TypedAfterType { .. }
            | Self::HeadEnd { .. }
            | Self::BindingAfterValue { .. } => Some(Anchor::Statement),
            Self::File
            | Self::Statement { .. }
            | Self::StatementHead { .. }
            | Self::WritePath { .. }
            | Self::Entry { .. }
            | Self::Operand { .. }
            | Self::Postfix { .. }
            | Self::Chain { .. }
            | Self::Alternatives { .. }
            | Self::BinderType { .. }
            | Self::BranchBody { .. }
            | Self::TypeBody { .. }
            | Self::ConstructorResult { .. }
            | Self::FunctionAfterBinders { .. }
            | Self::FunctionBody { .. }
            | Self::LambdaBody { .. }
            | Self::MatchBody { .. }
            | Self::LoopHead { .. }
            | Self::Finish { .. } => None,
        }
    }
}

/// A state is at most 36 bytes.
const _: () = assert!(size_of::<Frame>() <= 36);

const fn token(kind: TokenKind) -> Expectation {
    Expectation::Token(kind)
}

const EXPRESSION: Expectations = Expectations::one(Expectation::Expression);
const PATTERN: Expectations = Expectations::one(Expectation::Pattern);
const BINDER: Expectations = Expectations::one(Expectation::Binder);
const ATTRIBUTE: Expectations = Expectations::one(Expectation::Attribute);
const CONSTRUCTOR: Expectations = Expectations::one(Expectation::Constructor);
const NAME: Expectations = Expectations::one(token(TokenKind::Name));
const COLON: Expectations = Expectations::one(token(TokenKind::Colon));
const EQUAL: Expectations = Expectations::one(token(TokenKind::Equal));
const STRING: Expectations = Expectations::one(token(TokenKind::String));
const SORT: Expectations = Expectations::one(token(TokenKind::Sort));
const SEMICOLON: Expectations = Expectations::one(token(TokenKind::Semicolon));
const LEFT_BRACE: Expectations = Expectations::one(token(TokenKind::LeftBrace));
const LEFT_BRACKET: Expectations = Expectations::one(token(TokenKind::LeftBracket));
const LEFT_PARENTHESIS: Expectations = Expectations::one(token(TokenKind::LeftParenthesis));
const RIGHT_BRACKET: Expectations = Expectations::one(token(TokenKind::RightBracket));
const DEFINITION: Expectations =
    Expectations::new(token(TokenKind::Name), &[token(TokenKind::External)]);
const EQUAL_OR_SEMICOLON: Expectations =
    Expectations::new(token(TokenKind::Equal), &[token(TokenKind::Semicolon)]);
const AFTER_HEAD: Expectations = Expectations::new(
    token(TokenKind::Equal),
    &[token(TokenKind::Semicolon), token(TokenKind::RightBrace)],
);
const AFTER_ENTRY: Expectations = Expectations::new(
    token(TokenKind::Comma),
    &[token(TokenKind::RightParenthesis)],
);
const AFTER_ITEM: Expectations =
    Expectations::new(token(TokenKind::Comma), &[token(TokenKind::RightBracket)]);
const AFTER_FIRST_ITEM: Expectations = Expectations::new(
    token(TokenKind::Comma),
    &[token(TokenKind::Semicolon), token(TokenKind::RightBracket)],
);
const AFTER_CONSTRUCTOR: Expectations =
    Expectations::new(token(TokenKind::Comma), &[token(TokenKind::RightBrace)]);
const AFTER_DOT: Expectations = Expectations::new(
    token(TokenKind::Name),
    &[
        token(TokenKind::LeftParenthesis),
        token(TokenKind::Dereference),
        token(TokenKind::Pointer),
        token(TokenKind::Break),
    ],
);
const CONSTRUCTOR_NAME: Expectations =
    Expectations::new(token(TokenKind::Name), &[token(TokenKind::LeftParenthesis)]);
/// After a comparison, where a second one stands: comparisons do not chain.
const COMPARISON_END: Expectations = Expectations::one(Expectation::ComparisonEnd);

/// The parse of one file.
pub(crate) struct Parser {
    tree: SyntaxTree,
    /// The token the parser stands at, never an `Unknown` one.
    position: u32,
    /// One past the last token taken.
    taken: u32,
    /// The nodes of the top-level statement in progress, in postorder.
    records: Vec<Record>,
    /// The token the top-level statement in progress starts at.
    statement_first: u32,
    stack: Vec<Frame>,
    /// For each `Anchor`, the indices on the stack of the states that are
    /// one, in order.
    anchors: [Vec<u32>; 4],
    errors: Vec<SyntaxError>,
    /// An error was reported and no token was taken since.
    quiet: bool,
    /// How many errors were found.
    damage: u32,
    /// The last statement of the block that closes next is its value.
    value_last: bool,
    /// The `function` token that may hold `...`: the one the type of an
    /// `external` starts with.
    variadic_at: u32,
    /// The nodes a check of a pattern has still to read.
    pending: Vec<(u32, bool)>,
}

impl Parser {
    pub(crate) fn new(tree: SyntaxTree, errors: Vec<SyntaxError>) -> Self {
        let mut parser = Self {
            tree,
            position: 0,
            taken: 0,
            records: Vec::new(),
            statement_first: 0,
            stack: Vec::new(),
            anchors: [const { Vec::new() }; 4],
            errors,
            quiet: false,
            damage: 0,
            value_last: false,
            variadic_at: NONE,
            pending: Vec::new(),
        };
        if parser.at() == TokenKind::Unknown {
            parser.position = parser.after(0);
        }
        parser
    }

    /// Parses the file and gives its tree, with the errors of the lexer and
    /// of the parser in the order of the file.
    pub(crate) fn run(mut self) -> SyntaxTree {
        self.push(Frame::File);
        while let Some(frame) = self.pop() {
            self.step(frame);
        }
        self.errors.sort_by_key(|error| error.start);
        self.tree.set_errors(self.errors);
        self.tree
    }

    // ---- Tokens ----------------------------------------------------------

    fn kind_at(&self, position: u32) -> TokenKind {
        self.tree.token_kinds()[position as usize]
    }

    fn at(&self) -> TokenKind {
        self.kind_at(self.position)
    }

    /// The token after `position` that is not `Unknown`.
    fn after(&self, position: u32) -> u32 {
        let mut position = position;
        while self.kind_at(position) != TokenKind::End {
            position += 1;
            if self.kind_at(position) != TokenKind::Unknown {
                break;
            }
        }
        position
    }

    /// The kind of the token after the one the parser stands at.
    fn next(&self) -> TokenKind {
        self.kind_at(self.after(self.position))
    }

    /// The text of the token the parser stands at.
    fn text_here(&self) -> &[u8] {
        let range = self.tree.bytes_of_tokens(self.position, self.position + 1);
        &self.tree.text().as_bytes()[range.start as usize..range.end as usize]
    }

    /// The kinds of the token the parser stands at and of the one after.
    fn two(&self) -> (TokenKind, TokenKind) {
        (self.at(), self.next())
    }

    /// Passes the token the parser stands at, as part of an error.
    fn skip(&mut self) {
        if self.at() != TokenKind::End {
            self.taken = self.position + 1;
            self.position = self.after(self.position);
        }
    }

    /// Takes the token the parser stands at.
    fn advance(&mut self) {
        self.skip();
        self.quiet = false;
    }

    /// Passes the group that opens at the token the parser stands at, to
    /// its closing bracket or the end of the file.
    fn skip_group(&mut self) {
        let mut depth = 0_u32;
        loop {
            #[expect(
                clippy::wildcard_enum_match_arm,
                reason = "every other token inside a group is skipped"
            )]
            match self.at() {
                TokenKind::LeftParenthesis | TokenKind::LeftBracket | TokenKind::LeftBrace => {
                    depth += 1;
                }
                TokenKind::RightParenthesis | TokenKind::RightBracket | TokenKind::RightBrace => {
                    depth -= 1;
                }
                TokenKind::End => return,
                _ => {}
            }
            self.skip();
            if depth == 0 {
                return;
            }
        }
    }

    // ---- Nodes -----------------------------------------------------------

    fn mark(&self) -> Mark {
        Mark {
            record: self.records.len() as u32,
            token: self.position,
            damage: self.damage,
        }
    }

    /// Where the parser stands, as the two numbers a `Chain` keeps.
    fn here(&self) -> (u32, u32) {
        (self.records.len() as u32, self.position)
    }

    /// Writes the node that started at `mark` and ends at the last token
    /// taken. It is an `Error` where an error was found since the mark.
    fn close(&mut self, mark: Mark, kind: NodeKind, flags: u8) {
        let whole = mark.damage == self.damage;
        self.records.push(Record {
            kind: if whole { kind } else { NodeKind::Error },
            flags: if whole { flags } else { 0 },
            first_token: mark.token,
            token_count: self.taken.saturating_sub(mark.token),
            size: self.records.len() as u32 - mark.record + 1,
        });
    }

    /// Takes `tokens` tokens as a node with no child.
    fn leaf(&mut self, kind: NodeKind, tokens: u32) {
        let mark = self.mark();
        for _ in 0..tokens {
            self.advance();
        }
        self.close(mark, kind, 0);
    }

    /// Opens a block at the `{` the parser stands at.
    fn block(&mut self) {
        let mark = self.mark();
        self.advance();
        self.value_last = false;
        self.push(Frame::Block {
            mark,
            errors: self.errors.len() as u32,
        });
    }

    // ---- Errors ----------------------------------------------------------

    fn push_error(&mut self, kind: SyntaxErrorKind, first: u32, end: u32) {
        // A token right after characters that start no token, or after a
        // string its line does not close, has their cause, which the lexer
        // reported.
        let after_lexer_error = first == self.position
            && (self.position > self.taken
                || (first > 0 && self.kind_at(first - 1) == TokenKind::UnclosedString));
        if self.quiet || after_lexer_error {
            return;
        }
        let bytes = if self.kind_at(first) == TokenKind::End && first > 0 {
            let last = self.tree.bytes_of_tokens(first - 1, first).end;
            last..last
        } else {
            self.tree.bytes_of_tokens(first, end.max(first + 1))
        };
        self.errors.push(SyntaxError {
            kind,
            start: bytes.start,
            end: bytes.end,
        });
    }

    /// Reports an error at the tokens from `first` to before `end`.
    fn report(&mut self, kind: SyntaxErrorKind, first: u32, end: u32) {
        self.push_error(kind, first, end);
        self.quiet = true;
        self.damage += 1;
    }

    /// Reports an error at the token the parser stands at.
    fn report_here(&mut self, kind: SyntaxErrorKind) {
        self.report(kind, self.position, self.position + 1);
    }

    /// Reports a statement that is whole but stands where it may not.
    fn misplaced(&mut self, what: Misplaced, first: u32) {
        self.push_error(
            SyntaxErrorKind::NotAllowedHere(what),
            first,
            self.position + 1,
        );
    }

    /// The string at the parser names a C symbol: the bytes it stands for
    /// are at least one, and none is zero, as an object file and LLVM name
    /// a symbol (`language/syntax.md`, Top-level statements). Else LUS0001,
    /// and the statement is whole.
    fn symbol(&mut self) {
        let range = self.tree.bytes_of_tokens(self.position, self.position + 1);
        let bytes =
            crate::lexer::string_bytes(&self.tree.text()[range.start as usize..range.end as usize]);
        if bytes.is_empty() || bytes.contains(&0) {
            self.report_here(SyntaxErrorKind::SymbolNotC);
        }
    }

    fn unexpected(&mut self, expected: Expectations) {
        self.report_here(SyntaxErrorKind::Unexpected {
            found: self.at(),
            expected,
        });
    }

    /// Reports the token the parser stands at and recovers.
    fn fail(&mut self, expected: Expectations) {
        self.unexpected(expected);
        self.recover();
    }

    /// Skips to a token that a state on the stack awaits, and drops the
    /// states above that one.
    fn recover(&mut self) {
        self.damage += 1;
        self.quiet = true;
        loop {
            let kind = self.at();
            if let Some(depth) = self.awaiting(kind) {
                if kind == TokenKind::End {
                    self.forget_misplaced(depth);
                }
                self.truncate(depth + 1);
                return;
            }
            if matches!(
                kind,
                TokenKind::LeftParenthesis | TokenKind::LeftBracket | TokenKind::LeftBrace
            ) {
                self.skip_group();
            } else {
                self.skip();
            }
        }
    }

    /// The index of the state that takes `kind`, if one does. O(1): the
    /// parser keeps, for each kind of bracket, where the states that stand
    /// for one are on the stack, and the same for the statements that wait
    /// for their `;`.
    fn awaiting(&self, kind: TokenKind) -> Option<usize> {
        let last = |anchor: Anchor| self.anchors[anchor as usize].last().map(|&at| at as usize);
        let (round, square, curly) = (
            last(Anchor::Round),
            last(Anchor::Square),
            last(Anchor::Curly),
        );
        let state = match kind {
            TokenKind::End => Some(0),
            TokenKind::RightBrace => curly,
            TokenKind::RightParenthesis => {
                round.filter(|&round| curly.is_none_or(|curly| round > curly))
            }
            TokenKind::RightBracket => {
                square.filter(|&square| curly.is_none_or(|curly| square > curly))
            }
            TokenKind::Comma => round.max(square).max(curly),
            TokenKind::Semicolon => last(Anchor::Statement).max(square).max(curly),
            TokenKind::LeftParenthesis
            | TokenKind::LeftBrace
            | TokenKind::LeftBracket
            | TokenKind::Colon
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
            | TokenKind::Free
            | TokenKind::Linear
            | TokenKind::Ghost
            | TokenKind::Tracked
            | TokenKind::Proposition
            | TokenKind::Pointer
            | TokenKind::Mutable
            | TokenKind::Dereference
            | TokenKind::Name
            | TokenKind::Number
            | TokenKind::Float
            | TokenKind::String
            | TokenKind::UnclosedString
            | TokenKind::Unknown => None,
        };
        state.filter(|&state| self.stack[state].awaits(kind))
    }

    fn push(&mut self, frame: Frame) {
        if let Some(anchor) = frame.anchor() {
            self.anchors[anchor as usize].push(self.stack.len() as u32);
        }
        self.stack.push(frame);
    }

    fn pop(&mut self) -> Option<Frame> {
        let frame = self.stack.pop()?;
        if let Some(anchor) = frame.anchor() {
            self.anchors[anchor as usize].pop();
        }
        Some(frame)
    }

    /// Drops the states from `length` up.
    fn truncate(&mut self, length: usize) {
        for anchors in &mut self.anchors {
            while anchors.last().is_some_and(|&at| at as usize >= length) {
                anchors.pop();
            }
        }
        self.stack.truncate(length);
    }

    /// At the end of the file, with a block still open above `depth`:
    /// forgets the statements reported as standing in a block since the
    /// outermost such block opened. They have the cause of the missing `}`.
    fn forget_misplaced(&mut self, depth: usize) {
        let opened = self.stack[depth + 1..]
            .iter()
            .find_map(|frame| match frame {
                Frame::Block { errors, .. } => Some(*errors as usize),
                Frame::File
                | Frame::Statement { .. }
                | Frame::StatementHead { .. }
                | Frame::ExternalType { .. }
                | Frame::TypedAfterType { .. }
                | Frame::HeadEnd { .. }
                | Frame::BindingAfterValue { .. }
                | Frame::WritePath { .. }
                | Frame::StatementEnd { .. }
                | Frame::Entry { .. }
                | Frame::Operand { .. }
                | Frame::Postfix { .. }
                | Frame::Chain { .. }
                | Frame::Alternatives { .. }
                | Frame::List { .. }
                | Frame::FirstItem { .. }
                | Frame::BinderType { .. }
                | Frame::Branches
                | Frame::BranchBody { .. }
                | Frame::TypeBody { .. }
                | Frame::Constructors { .. }
                | Frame::ConstructorResult { .. }
                | Frame::FunctionAfterBinders { .. }
                | Frame::FunctionBody { .. }
                | Frame::LambdaBody { .. }
                | Frame::MatchBody { .. }
                | Frame::LoopHead { .. }
                | Frame::Close { .. }
                | Frame::Finish { .. } => None,
            });
        if let Some(opened) = opened {
            let mut index = 0;
            self.errors.retain(|error| {
                index += 1;
                index <= opened
                    || error.kind != SyntaxErrorKind::NotAllowedHere(Misplaced::TopLevelOnly)
            });
        }
    }

    // ---- Checks of a finished entry --------------------------------------

    /// The root of the entry that started at `mark`, where it is whole.
    fn entry_root(&self, mark: Mark) -> Option<u32> {
        let count = self.records.len() as u32;
        (mark.damage == self.damage && count > mark.record)
            .then(|| count - 1)
            .filter(|&root| self.records[root as usize].size == count - mark.record)
    }

    /// Reports the entry that started at `mark` where it is no pattern.
    /// O(the nodes of the entry).
    fn check_pattern(&mut self, mark: Mark) {
        let Some(root) = self.entry_root(mark) else {
            return;
        };
        let mut fault: Option<(u32, u32, SyntaxErrorKind)> = None;
        self.pending.clear();
        self.pending.push((root, false));
        while let Some((index, field)) = self.pending.pop() {
            let record = self.records[index as usize];
            let first_child = index + 1 - record.size;
            let mut wrong = None;
            #[expect(
                clippy::wildcard_enum_match_arm,
                reason = "every other node is no pattern"
            )]
            match record.kind {
                NodeKind::Name | NodeKind::Hole | NodeKind::Constructor => {}
                NodeKind::Entry if field => self.pending.push((index - 1, false)),
                NodeKind::UnnamedConstructor | NodeKind::Tuple => {
                    self.push_children(index, true);
                }
                NodeKind::Alternatives | NodeKind::As => self.push_children(index, false),
                NodeKind::Operand => {
                    let call = index - 1;
                    let primary = call - self.records[call as usize].size;
                    if primary == first_child
                        && self.records[primary as usize].kind == NodeKind::Constructor
                        && self.records[call as usize].kind == NodeKind::Call
                    {
                        self.push_children(call, true);
                    } else {
                        wrong = Some(SyntaxErrorKind::PathAsPattern);
                    }
                }
                NodeKind::List | NodeKind::Array => wrong = Some(SyntaxErrorKind::ListPattern),
                _ => {
                    wrong = Some(SyntaxErrorKind::Unexpected {
                        found: self.kind_at(record.first_token),
                        expected: PATTERN,
                    });
                }
            }
            if let Some(kind) = wrong
                && fault.is_none_or(|(first, _, _)| record.first_token < first)
            {
                fault = Some((record.first_token, record.token_count, kind));
            }
        }
        if let Some((first, count, kind)) = fault {
            self.report(kind, first, first + count);
        }
    }

    /// Adds the children of the node at `index` to the nodes a check has
    /// still to read.
    fn push_children(&mut self, index: u32, field: bool) {
        let first = index + 1 - self.records[index as usize].size;
        let mut child = index;
        while child > first {
            child -= 1;
            self.pending.push((child, field));
            child = child + 1 - self.records[child as usize].size;
        }
    }

    /// Reports the entry that started at `mark` where it holds what only a
    /// pattern has. O(the nodes of the entry).
    fn check_expression(&mut self, mark: Mark) {
        let Some(root) = self.entry_root(mark) else {
            return;
        };
        let mut fault = None;
        let mut index = root + 1;
        while index > mark.record {
            index -= 1;
            let record = self.records[index as usize];
            let found = match record.kind {
                NodeKind::Block
                | NodeKind::Match
                | NodeKind::Lambda
                | NodeKind::Function
                | NodeKind::Loop
                | NodeKind::Type => {
                    index = index + 1 - record.size;
                    continue;
                }
                NodeKind::Alternatives => TokenKind::Bar,
                NodeKind::As => TokenKind::As,
                NodeKind::Entry if record.flags & flag::PUBLIC != 0 => TokenKind::Public,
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
                | NodeKind::Binder
                | NodeKind::Given
                | NodeKind::Variadic
                | NodeKind::Tuple
                | NodeKind::List
                | NodeKind::Array
                | NodeKind::ConstructorDeclaration
                | NodeKind::Branch
                | NodeKind::Product
                | NodeKind::Sum
                | NodeKind::Comparison => continue,
            };
            fault = Some((record.first_token, record.token_count, found));
        }
        if let Some((first, count, found)) = fault {
            self.report(
                SyntaxErrorKind::Unexpected {
                    found,
                    expected: EXPRESSION,
                },
                first,
                first + count,
            );
        }
    }

    // ---- The states ------------------------------------------------------

    fn step(&mut self, frame: Frame) {
        match frame {
            Frame::File => {
                self.flush();
                if self.at() != TokenKind::End {
                    self.statement_first = self.position;
                    self.push(Frame::File);
                    self.push(Frame::Statement { top: true });
                }
            }
            Frame::Statement { top } => {
                let mark = self.mark();
                self.variadic_at = NONE;
                if self.at() != TokenKind::Hash {
                    self.statement_head(mark, 0, top);
                    return;
                }
                if !top {
                    self.misplaced(Misplaced::TopLevelOnly, mark.token);
                }
                self.advance();
                if self.at() == TokenKind::LeftBracket {
                    self.advance();
                    self.push(Frame::StatementHead {
                        mark,
                        flags: flag::ATTRIBUTES,
                        top,
                    });
                    self.list(ListKind::Attributes, mark, Mode::Expression);
                } else {
                    self.fail_statement(mark, LEFT_BRACKET);
                }
            }
            Frame::StatementHead { mark, flags, top } => self.statement_head(mark, flags, top),
            Frame::ExternalType { mark, mut flags } => {
                self.variadic_at = NONE;
                let symbol = self.at() == TokenKind::Equal;
                if symbol {
                    self.advance();
                    if self.at() == TokenKind::String {
                        self.symbol();
                        self.advance();
                        flags |= flag::SYMBOL;
                    }
                }
                self.push(Frame::StatementEnd {
                    mark,
                    kind: NodeKind::External,
                    flags,
                });
                if symbol && flags & flag::SYMBOL == 0 {
                    self.fail(STRING);
                }
            }
            #[expect(
                clippy::wildcard_enum_match_arm,
                reason = "every other token is unexpected where a frame stands: the grammar's refusal"
            )]
            Frame::TypedAfterType { mark, flags, top } => match self.at() {
                TokenKind::Equal => {
                    self.advance();
                    self.push(Frame::StatementEnd {
                        mark,
                        kind: NodeKind::Definition,
                        flags: flags | flag::TYPED,
                    });
                    self.push(Frame::Entry {
                        mode: Mode::Expression,
                    });
                }
                TokenKind::Semicolon => {
                    // Attributes in a block were said where they stand.
                    if !top && flags & flag::ATTRIBUTES == 0 {
                        self.misplaced(Misplaced::TopLevelOnly, mark.token);
                    }
                    self.advance();
                    self.value_last = false;
                    self.close(mark, NodeKind::Declaration, flags);
                }
                _ => {
                    self.push(frame);
                    self.fail(EQUAL_OR_SEMICOLON);
                }
            },
            #[expect(
                clippy::wildcard_enum_match_arm,
                reason = "every other token is unexpected where a frame stands: the grammar's refusal"
            )]
            Frame::HeadEnd { mark, top } => match self.at() {
                TokenKind::Equal => {
                    self.check_pattern(mark);
                    let tuple = self
                        .records
                        .last()
                        .is_some_and(|record| record.kind == NodeKind::Tuple);
                    if top && !tuple {
                        self.misplaced(Misplaced::BlockOnly, mark.token);
                    }
                    self.advance();
                    self.push(Frame::BindingAfterValue { mark, top });
                    self.push(Frame::Entry {
                        mode: Mode::Expression,
                    });
                }
                TokenKind::Semicolon => {
                    self.check_expression(mark);
                    if top {
                        self.misplaced(Misplaced::BlockOnly, mark.token);
                    }
                    self.advance();
                    self.value_last = false;
                }
                TokenKind::RightBrace if !top => {
                    self.check_expression(mark);
                    self.value_last = true;
                }
                _ => {
                    self.push(frame);
                    self.fail(if top { EQUAL_OR_SEMICOLON } else { AFTER_HEAD });
                }
            },
            Frame::BindingAfterValue { mark, top } => {
                let exits = self.at() == TokenKind::Else && !top;
                self.push(Frame::StatementEnd {
                    mark,
                    kind: NodeKind::Binding,
                    flags: if exits { flag::EXITS } else { 0 },
                });
                if exits {
                    self.advance();
                    if self.at() == TokenKind::LeftBrace {
                        self.advance();
                        self.push(Frame::Branches);
                    } else {
                        self.fail(LEFT_BRACE);
                    }
                }
            }
            Frame::WritePath { mark, path } => self.write_path(mark, path),
            Frame::StatementEnd { mark, kind, flags } => {
                if self.at() == TokenKind::Semicolon {
                    self.advance();
                    self.value_last = false;
                    self.close(mark, kind, flags);
                } else {
                    self.push(frame);
                    self.fail(SEMICOLON);
                }
            }
            Frame::Entry { mode } => {
                let start = self.mark();
                let here = self.here();
                self.push(Frame::Chain {
                    start,
                    side: here,
                    term: here,
                    mode,
                    open: 0,
                });
                self.push(Frame::Operand { mode });
            }
            Frame::Operand { mode } => {
                let mark = self.mark();
                // `lowest` is a word of its own only before a mark: as a
                // name nothing may follow it there.
                let lowest = self.at() == TokenKind::Name
                    && is_mark(self.next())
                    && self.text_here() == b"lowest";
                if lowest {
                    self.advance();
                }
                let mut flags = match self.at() {
                    TokenKind::Free => 1,
                    TokenKind::Linear => 2,
                    TokenKind::Ghost => 3,
                    TokenKind::Tracked => 4,
                    TokenKind::Proposition => 5,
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
                    | TokenKind::End => 0,
                };
                if flags != 0 {
                    self.advance();
                }
                if lowest {
                    flags |= flag::LOWEST;
                    if self.at() != TokenKind::Sort {
                        self.fail(SORT);
                        return;
                    }
                }
                if self.at() == TokenKind::Constant {
                    flags |= flag::CONSTANT;
                    self.advance();
                }
                if flags == 0 {
                    self.primary(mode);
                } else {
                    self.push(Frame::Finish {
                        mark,
                        kind: NodeKind::Marked,
                        flags,
                    });
                    self.primary(Mode::Expression);
                }
            }
            Frame::Postfix {
                mark,
                mode,
                constructor,
                any,
            } => {
                self.postfix(mark, mode, constructor, any);
            }
            Frame::Chain {
                start,
                side,
                term,
                mode,
                open,
            } => {
                self.chain(start, side, term, mode, open);
            }
            Frame::Alternatives { start, mode } => {
                if self.at() == TokenKind::Bar {
                    self.advance();
                    self.push(frame);
                    self.push(Frame::Operand { mode });
                } else {
                    self.close(start, NodeKind::Alternatives, 0);
                    self.as_name(start);
                }
            }
            Frame::List {
                kind,
                mark,
                mode,
                after,
            } => {
                let closer = kind.closer();
                if after {
                    if self.at() == TokenKind::Comma {
                        self.advance();
                    } else if self.at() != closer {
                        self.push(frame);
                        self.fail(if closer == TokenKind::RightBracket {
                            AFTER_ITEM
                        } else {
                            AFTER_ENTRY
                        });
                        return;
                    }
                }
                // A result lists one field at least: `()` does not exist.
                if !after && kind == ListKind::Given && self.at() == closer {
                    self.push(Frame::List {
                        kind,
                        mark,
                        mode,
                        after: true,
                    });
                    self.fail(BINDER);
                    return;
                }
                if self.at() == closer {
                    self.advance();
                    self.finish_list(kind, mark);
                } else if kind == ListKind::VariadicParameters && self.at() == TokenKind::Ellipsis {
                    self.leaf(NodeKind::Variadic, 1);
                    self.push(Frame::List {
                        kind: ListKind::Parameters,
                        mark,
                        mode,
                        after: true,
                    });
                } else {
                    self.push(Frame::List {
                        kind,
                        mark,
                        mode,
                        after: true,
                    });
                    self.list_entry(kind, mode);
                }
            }
            #[expect(
                clippy::wildcard_enum_match_arm,
                reason = "every other token is unexpected where a frame stands: the grammar's refusal"
            )]
            Frame::FirstItem { mark } => match self.at() {
                TokenKind::Semicolon => {
                    self.advance();
                    self.push(Frame::Close {
                        mark,
                        kind: NodeKind::Array,
                    });
                    self.push(Frame::Entry {
                        mode: Mode::Expression,
                    });
                }
                TokenKind::Comma | TokenKind::RightBracket => self.push(Frame::List {
                    kind: ListKind::Items,
                    mark,
                    mode: Mode::Expression,
                    after: true,
                }),
                _ => {
                    self.push(frame);
                    self.fail(AFTER_FIRST_ITEM);
                }
            },
            Frame::BinderType { mark } => {
                if self.at() == TokenKind::Equal {
                    self.advance();
                    self.push(Frame::Finish {
                        mark,
                        kind: NodeKind::Binder,
                        flags: flag::DEFAULT,
                    });
                    self.push(Frame::Entry {
                        mode: Mode::Expression,
                    });
                } else {
                    self.close(mark, NodeKind::Binder, 0);
                }
            }
            Frame::Block { mark, .. } => {
                if self.at() == TokenKind::RightBrace {
                    self.advance();
                    let valued = self.value_last && self.records.len() as u32 > mark.record;
                    self.close(mark, NodeKind::Block, if valued { flag::VALUE } else { 0 });
                } else {
                    self.push(frame);
                    self.push(Frame::Statement { top: false });
                }
            }
            Frame::Branches => {
                if self.at() == TokenKind::RightBrace {
                    self.advance();
                } else {
                    let mark = self.mark();
                    self.push(Frame::Branches);
                    self.push(Frame::BranchBody { mark });
                    self.push(Frame::Entry {
                        mode: Mode::Pattern,
                    });
                }
            }
            Frame::BranchBody { mark } => {
                self.check_pattern(mark);
                self.body(mark, NodeKind::Branch, 0);
            }
            Frame::TypeBody { mark, flags } => {
                if self.at() == TokenKind::LeftBrace {
                    self.advance();
                    self.push(Frame::Constructors {
                        mark,
                        flags,
                        after: false,
                        count: 0,
                        unnamed: NONE,
                    });
                } else {
                    self.fail(LEFT_BRACE);
                }
            }
            Frame::Constructors {
                mark,
                flags,
                after,
                count,
                unnamed,
            } => {
                self.constructors(mark, flags, after, count, unnamed);
            }
            Frame::ConstructorResult { mark, flags } => {
                if self.at() == TokenKind::Colon {
                    self.advance();
                    self.push(Frame::Finish {
                        mark,
                        kind: NodeKind::ConstructorDeclaration,
                        flags,
                    });
                    self.push(Frame::Entry {
                        mode: Mode::Expression,
                    });
                } else {
                    self.close(mark, NodeKind::ConstructorDeclaration, flags);
                }
            }
            Frame::FunctionAfterBinders { mark, flags } => {
                if self.at() != TokenKind::Arrow {
                    self.function_body(mark, flags);
                    return;
                }
                self.advance();
                self.push(Frame::FunctionBody {
                    mark,
                    flags: flags | flag::RESULT,
                });
                if self.at() == TokenKind::LeftParenthesis {
                    let list = self.mark();
                    self.advance();
                    self.list(ListKind::Given, list, Mode::Expression);
                } else {
                    self.push(Frame::Entry {
                        mode: Mode::Expression,
                    });
                }
            }
            Frame::FunctionBody { mark, flags } => self.function_body(mark, flags),
            Frame::LambdaBody { mark, parameters } => {
                self.check_pattern(parameters);
                self.body(mark, NodeKind::Lambda, 0);
            }
            Frame::MatchBody { mark } => {
                if self.at() == TokenKind::As {
                    self.report_here(SyntaxErrorKind::AsAfterScrutinee);
                    self.skip();
                    if self.at() == TokenKind::Name {
                        self.skip();
                    }
                }
                if self.at() == TokenKind::LeftBrace {
                    self.advance();
                    self.push(Frame::Finish {
                        mark,
                        kind: NodeKind::Match,
                        flags: 0,
                    });
                    self.push(Frame::Branches);
                } else {
                    self.fail(LEFT_BRACE);
                }
            }
            Frame::LoopHead { mark, flags } => self.loop_head(mark, flags),
            Frame::Close { mark, kind } => {
                if self.at() == TokenKind::RightBracket {
                    self.advance();
                    self.close(mark, kind, 0);
                } else {
                    self.push(frame);
                    self.fail(RIGHT_BRACKET);
                }
            }
            Frame::Finish { mark, kind, flags } => self.close(mark, kind, flags),
        }
    }

    /// Hands the top-level statement that just ended to the tree.
    fn flush(&mut self) {
        let count = self.records.len() as u32;
        let Some(root) = self.records.last() else {
            return;
        };
        if root.size != count {
            self.records.push(Record {
                kind: NodeKind::Error,
                flags: 0,
                first_token: self.statement_first,
                token_count: self.taken.saturating_sub(self.statement_first),
                size: count + 1,
            });
        }
        self.tree
            .push_statement(self.statement_first, &self.records);
        self.records.clear();
    }

    /// Pushes a list whose opening bracket was taken.
    fn list(&mut self, kind: ListKind, mark: Mark, mode: Mode) {
        self.push(Frame::List {
            kind,
            mark,
            mode,
            after: false,
        });
    }

    /// Reports the token the parser stands at inside a statement, which
    /// still ends at its `;`.
    fn fail_statement(&mut self, mark: Mark, expected: Expectations) {
        self.push(Frame::StatementEnd {
            mark,
            kind: NodeKind::Error,
            flags: 0,
        });
        self.fail(expected);
    }

    /// A statement after its attributes.
    fn statement_head(&mut self, mark: Mark, flags: u8, top: bool) {
        let mut flags = flags;
        if self.at() == TokenKind::Public {
            if self.next() == TokenKind::LeftParenthesis {
                self.report_here(SyntaxErrorKind::PublicBeforePattern);
                self.skip();
            } else {
                if !top && flags == 0 {
                    self.misplaced(Misplaced::TopLevelOnly, mark.token);
                }
                flags |= flag::PUBLIC;
                self.advance();
            }
        }
        let expression = Frame::Entry {
            mode: Mode::Expression,
        };
        match self.two() {
            (TokenKind::External, _) => {
                if !top && flags == 0 {
                    self.misplaced(Misplaced::TopLevelOnly, mark.token);
                }
                self.advance();
                if self.at() != TokenKind::Name {
                    self.fail_statement(mark, NAME);
                    return;
                }
                self.advance();
                if self.at() != TokenKind::Colon {
                    self.fail_statement(mark, COLON);
                    return;
                }
                self.advance();
                if self.at() == TokenKind::Function {
                    self.variadic_at = self.position;
                }
                self.push(Frame::ExternalType { mark, flags });
                self.push(expression);
            }
            (TokenKind::Name, TokenKind::Colon) => {
                self.advance();
                self.advance();
                self.push(Frame::TypedAfterType { mark, flags, top });
                self.push(expression);
            }
            (TokenKind::Name, TokenKind::Equal) if top || flags != 0 => {
                self.advance();
                self.advance();
                self.push(Frame::StatementEnd {
                    mark,
                    kind: NodeKind::Definition,
                    flags,
                });
                self.push(expression);
            }
            _ if flags != 0 => self.fail_statement(mark, DEFINITION),
            (TokenKind::Mutable, _) => {
                if top {
                    self.misplaced(Misplaced::BlockOnly, mark.token);
                }
                self.advance();
                if self.at() == TokenKind::Name {
                    let path = self.mark();
                    self.advance();
                    self.write_path(mark, path);
                } else {
                    self.fail_statement(mark, NAME);
                }
            }
            (first, _) => {
                self.push(Frame::HeadEnd { mark, top });
                self.push(Frame::Entry {
                    mode: if top && first == TokenKind::LeftParenthesis {
                        Mode::Module
                    } else {
                        Mode::Either
                    },
                });
            }
        }
    }

    /// The steps of a write, to its `=`.
    fn write_path(&mut self, mark: Mark, path: Mark) {
        loop {
            match self.two() {
                (TokenKind::Dot, TokenKind::Name) => self.leaf(NodeKind::Field, 2),
                (TokenKind::Dot, TokenKind::Dereference) => self.leaf(NodeKind::Dereference, 2),
                (TokenKind::Dot, TokenKind::Pointer) => {
                    self.report(
                        SyntaxErrorKind::PointerInWrite,
                        self.position,
                        self.position + 2,
                    );
                    self.leaf(NodeKind::Pointer, 2);
                }
                (TokenKind::LeftBracket, _) => {
                    let index = self.mark();
                    self.advance();
                    self.push(Frame::WritePath { mark, path });
                    self.push(Frame::Close {
                        mark: index,
                        kind: NodeKind::Index,
                    });
                    self.push(Frame::Entry {
                        mode: Mode::Expression,
                    });
                    return;
                }
                (TokenKind::Equal, _) => {
                    self.close(path, NodeKind::Path, 0);
                    self.advance();
                    self.push(Frame::StatementEnd {
                        mark,
                        kind: NodeKind::Write,
                        flags: 0,
                    });
                    self.push(Frame::Entry {
                        mode: Mode::Expression,
                    });
                    return;
                }
                _ => {
                    self.fail_statement(mark, EQUAL);
                    return;
                }
            }
        }
    }

    /// A primary, at the token the parser stands at.
    fn primary(&mut self, mode: Mode) {
        let mark = self.mark();
        let postfix = Frame::Postfix {
            mark,
            mode,
            constructor: false,
            any: false,
        };
        let leaf = match self.at() {
            TokenKind::Name => Some(NodeKind::Name),
            TokenKind::Number => Some(NodeKind::Number),
            TokenKind::Float => Some(NodeKind::Float),
            TokenKind::String | TokenKind::UnclosedString => Some(NodeKind::String),
            TokenKind::Underscore => Some(NodeKind::Hole),
            TokenKind::Sort => Some(NodeKind::Sort),
            TokenKind::SelfValue => Some(NodeKind::SelfValue),
            TokenKind::SelfType => Some(NodeKind::SelfType),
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
            | TokenKind::Constant
            | TokenKind::Free
            | TokenKind::Linear
            | TokenKind::Ghost
            | TokenKind::Tracked
            | TokenKind::Proposition
            | TokenKind::Pointer
            | TokenKind::Mutable
            | TokenKind::Dereference
            | TokenKind::Unknown
            | TokenKind::End => None,
        };
        if let Some(kind) = leaf {
            self.leaf(kind, 1);
            self.push(postfix);
            return;
        }
        match self.two() {
            (TokenKind::Dot, TokenKind::Name) => {
                self.leaf(NodeKind::Constructor, 2);
                self.push(Frame::Postfix {
                    mark,
                    mode,
                    constructor: true,
                    any: false,
                });
            }
            (TokenKind::Dot, TokenKind::LeftParenthesis) => {
                self.advance();
                self.advance();
                self.push(postfix);
                self.list(ListKind::UnnamedConstructor, mark, mode);
            }
            (TokenKind::Dot, _) => {
                self.advance();
                self.fail(CONSTRUCTOR_NAME);
            }
            (TokenKind::LeftParenthesis, first) => {
                let binders = first == TokenKind::Name
                    && self.kind_at(self.after(self.after(self.position))) == TokenKind::Colon;
                self.advance();
                self.push(postfix);
                if binders {
                    self.list(ListKind::Binders, mark, Mode::Expression);
                } else {
                    self.list(ListKind::Tuple, mark, mode);
                }
            }
            (TokenKind::LeftBracket, first) => {
                if matches!(mode, Mode::Pattern | Mode::Module) {
                    self.report_here(SyntaxErrorKind::ListPattern);
                    self.skip_group();
                    return;
                }
                self.advance();
                if first == TokenKind::RightBracket {
                    self.advance();
                    self.close(mark, NodeKind::List, 0);
                    self.push(postfix);
                } else {
                    self.push(postfix);
                    self.push(Frame::FirstItem { mark });
                    self.list_entry(ListKind::Items, Mode::Expression);
                }
            }
            (TokenKind::LeftBrace, _) => self.block(),
            (TokenKind::Type, _) => {
                self.advance();
                let mut flags = 0;
                if self.at() == TokenKind::Name
                    && matches!(
                        self.next(),
                        TokenKind::LeftParenthesis | TokenKind::LeftBrace
                    )
                {
                    flags |= flag::NAMED;
                    self.advance();
                }
                if self.at() == TokenKind::LeftParenthesis {
                    let list = self.mark();
                    self.advance();
                    self.push(Frame::TypeBody {
                        mark,
                        flags: flags | flag::PARAMETERS,
                    });
                    self.list(ListKind::Binders, list, Mode::Expression);
                } else {
                    self.push(Frame::TypeBody { mark, flags });
                }
            }
            (TokenKind::Function, _) => self.function(mark),
            (TokenKind::Match, _) => {
                self.advance();
                self.push(Frame::MatchBody { mark });
                self.push(Frame::Entry {
                    mode: Mode::Expression,
                });
            }
            (TokenKind::Loop, _) => {
                let word = self.position;
                self.advance();
                #[expect(
                    clippy::wildcard_enum_match_arm,
                    reason = "every other token after `loop` is unexpected: the grammar's refusal"
                )]
                match self.at() {
                    TokenKind::Name => self.advance(),
                    TokenKind::LeftParenthesis => {
                        self.report(SyntaxErrorKind::LoopWithoutName, word, word + 1);
                        self.skip_group();
                    }
                    TokenKind::LeftBrace => {
                        self.report(SyntaxErrorKind::LoopWithoutName, word, word + 1);
                    }
                    _ => {
                        self.fail(NAME);
                        return;
                    }
                }
                if self.at() == TokenKind::LeftParenthesis {
                    let list = self.mark();
                    self.advance();
                    self.push(Frame::LoopHead {
                        mark,
                        flags: flag::PARAMETERS,
                    });
                    self.list(ListKind::Binders, list, Mode::Expression);
                } else {
                    self.loop_head(mark, 0);
                }
            }
            (TokenKind::Break, _) => {
                self.report_here(SyntaxErrorKind::BreakAlone);
                self.recover();
            }
            _ => self.fail(if matches!(mode, Mode::Pattern | Mode::Module) {
                PATTERN
            } else {
                EXPRESSION
            }),
        }
    }

    /// The postfixes of the operand that started at `mark`.
    fn postfix(&mut self, mark: Mark, mode: Mode, constructor: bool, any: bool) {
        let mut any = any;
        let again = Frame::Postfix {
            mark,
            mode,
            constructor: false,
            any: true,
        };
        loop {
            let step = self.mark();
            match self.two() {
                (TokenKind::LeftParenthesis, _) => {
                    self.advance();
                    self.push(again);
                    self.list(
                        ListKind::Call,
                        step,
                        if constructor && !any {
                            mode
                        } else {
                            Mode::Expression
                        },
                    );
                    return;
                }
                (TokenKind::Dot, TokenKind::Name) => self.leaf(NodeKind::Field, 2),
                (TokenKind::Dot, TokenKind::Dereference) => self.leaf(NodeKind::Dereference, 2),
                (TokenKind::Dot, TokenKind::Pointer) => self.leaf(NodeKind::Pointer, 2),
                (TokenKind::Dot, TokenKind::Break) => self.leaf(NodeKind::Break, 2),
                (TokenKind::Dot, TokenKind::LeftParenthesis) => {
                    self.advance();
                    self.advance();
                    self.push(again);
                    self.list(ListKind::UnnamedConstructor, step, Mode::Expression);
                    return;
                }
                (TokenKind::Dot, _) => {
                    self.advance();
                    self.fail(AFTER_DOT);
                    return;
                }
                (TokenKind::LeftBracket, _) => {
                    self.advance();
                    self.push(again);
                    self.push(Frame::Close {
                        mark: step,
                        kind: NodeKind::Index,
                    });
                    self.push(Frame::Entry {
                        mode: Mode::Expression,
                    });
                    return;
                }
                _ => break,
            }
            any = true;
        }
        if any {
            self.close(mark, NodeKind::Operand, 0);
        }
    }

    /// After an operand: the operator that follows it, or the end of the
    /// operation.
    fn chain(&mut self, start: Mark, side: (u32, u32), term: (u32, u32), mode: Mode, open: u8) {
        let level = match self.at() {
            TokenKind::Star | TokenKind::Slash | TokenKind::Percent => PRODUCT,
            TokenKind::Plus | TokenKind::Minus => SUM,
            TokenKind::Less
            | TokenKind::LessEqual
            | TokenKind::Greater
            | TokenKind::GreaterEqual
            | TokenKind::EqualEqual
            | TokenKind::NotEqual => COMPARISON,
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
            | TokenKind::Arrow
            | TokenKind::FatArrow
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
            | TokenKind::Free
            | TokenKind::Linear
            | TokenKind::Ghost
            | TokenKind::Tracked
            | TokenKind::Proposition
            | TokenKind::Pointer
            | TokenKind::Mutable
            | TokenKind::Dereference
            | TokenKind::Name
            | TokenKind::Number
            | TokenKind::Float
            | TokenKind::String
            | TokenKind::UnclosedString
            | TokenKind::Unknown
            | TokenKind::End => 0,
        };
        let operators = matches!(mode, Mode::Expression | Mode::Either);
        let at = |(record, token): (u32, u32)| Mark {
            record,
            token,
            damage: start.damage,
        };
        let mut open = open;
        if level != PRODUCT && open & PRODUCT != 0 {
            self.close(at(term), NodeKind::Product, 0);
            open &= !PRODUCT;
        }
        if (level == COMPARISON || level == 0 || !operators) && open & SUM != 0 {
            self.close(at(side), NodeKind::Sum, 0);
            open &= !SUM;
        }
        if level != 0 && operators {
            if level == COMPARISON && open & COMPARISON != 0 {
                self.fail(COMPARISON_END);
                return;
            }
            self.advance();
            let here = self.here();
            let (side, term) = match level {
                PRODUCT => (side, term),
                SUM => (side, here),
                _ => (here, here),
            };
            self.push(Frame::Chain {
                start,
                side,
                term,
                mode: Mode::Expression,
                open: open | level,
            });
            self.push(Frame::Operand {
                mode: Mode::Expression,
            });
            return;
        }
        if open & COMPARISON != 0 {
            self.close(start, NodeKind::Comparison, 0);
        }
        if mode == Mode::Expression {
            return;
        }
        if self.at() == TokenKind::Bar {
            self.advance();
            self.push(Frame::Alternatives { start, mode });
            self.push(Frame::Operand { mode });
        } else {
            self.as_name(start);
        }
    }

    /// `as name` after the pattern that started at `start`, where it stands.
    fn as_name(&mut self, start: Mark) {
        if self.at() != TokenKind::As {
            return;
        }
        self.advance();
        if self.at() == TokenKind::Name {
            self.advance();
            self.close(start, NodeKind::As, 0);
        } else {
            self.fail(NAME);
        }
    }

    /// An entry of a list, at the token the parser stands at.
    fn list_entry(&mut self, kind: ListKind, mode: Mode) {
        match kind {
            ListKind::Call
            | ListKind::UnnamedConstructor
            | ListKind::Tuple
            | ListKind::LambdaParameters
            | ListKind::AttributeArguments => {
                let mark = self.mark();
                let mut flags = 0;
                if self.at() == TokenKind::Public && mode != Mode::Expression {
                    if mode != Mode::Module {
                        self.misplaced(Misplaced::PublicInBlock, mark.token);
                    }
                    flags |= flag::PUBLIC;
                    self.advance();
                }
                match self.two() {
                    (TokenKind::Name, TokenKind::Equal) => {
                        flags |= flag::NAMED;
                        self.advance();
                        self.advance();
                    }
                    (TokenKind::Name, TokenKind::Colon) => {
                        self.report(
                            SyntaxErrorKind::ArgumentByColon,
                            self.position,
                            self.position + 2,
                        );
                        self.recover();
                        return;
                    }
                    _ => {}
                }
                if flags != 0 {
                    self.push(Frame::Finish {
                        mark,
                        kind: NodeKind::Entry,
                        flags,
                    });
                }
                self.push(Frame::Entry { mode });
            }
            ListKind::Binders
            | ListKind::Parameters
            | ListKind::VariadicParameters
            | ListKind::Given => match self.two() {
                (TokenKind::Name, TokenKind::Colon) => {
                    let mark = self.mark();
                    self.advance();
                    self.advance();
                    self.push(Frame::BinderType { mark });
                    self.push(Frame::Entry {
                        mode: Mode::Expression,
                    });
                }
                (TokenKind::Name, after) if kind == ListKind::Given => {
                    let mark = self.mark();
                    self.advance();
                    if after == TokenKind::Equal {
                        self.advance();
                        self.push(Frame::Finish {
                            mark,
                            kind: NodeKind::Given,
                            flags: 0,
                        });
                        self.push(Frame::Entry {
                            mode: Mode::Expression,
                        });
                    } else {
                        self.close(mark, NodeKind::Given, 0);
                    }
                }
                _ => self.fail(BINDER),
            },
            ListKind::Items => {
                if self.two() == (TokenKind::Dot, TokenKind::Dot) {
                    self.report(
                        SyntaxErrorKind::ListPattern,
                        self.position,
                        self.position + 2,
                    );
                    self.recover();
                } else {
                    self.push(Frame::Entry {
                        mode: Mode::Expression,
                    });
                }
            }
            ListKind::Attributes => {
                if self.at() != TokenKind::Name {
                    self.fail(ATTRIBUTE);
                    return;
                }
                let mark = self.mark();
                self.advance();
                if self.at() == TokenKind::LeftParenthesis {
                    self.advance();
                    self.list(ListKind::AttributeArguments, mark, Mode::Expression);
                } else {
                    self.close(mark, NodeKind::Attribute, 0);
                }
            }
        }
    }

    /// Closes a list whose closing bracket was taken.
    fn finish_list(&mut self, kind: ListKind, mark: Mark) {
        let node = match kind {
            ListKind::Call => NodeKind::Call,
            ListKind::UnnamedConstructor => NodeKind::UnnamedConstructor,
            ListKind::Tuple => {
                self.check_tuple(mark);
                NodeKind::Tuple
            }
            ListKind::LambdaParameters => NodeKind::Tuple,
            ListKind::Binders
            | ListKind::Parameters
            | ListKind::VariadicParameters
            | ListKind::Given => NodeKind::Binders,
            ListKind::Items => NodeKind::List,
            ListKind::Attributes => NodeKind::Attributes,
            ListKind::AttributeArguments => NodeKind::Attribute,
        };
        self.close(mark, node, 0);
    }

    /// Reports a tuple of no entry, and one of a single entry that is
    /// neither a name nor `name = entry`.
    fn check_tuple(&mut self, mark: Mark) {
        let count = self.records.len() as u32;
        let Some(&last) = self.records.last().filter(|_| count > mark.record) else {
            self.report(
                SyntaxErrorKind::Unexpected {
                    found: TokenKind::RightParenthesis,
                    expected: EXPRESSION,
                },
                self.taken - 1,
                self.taken,
            );
            return;
        };
        if last.size != count - mark.record {
            return;
        }
        let allowed = match last.kind {
            NodeKind::Name | NodeKind::Error => true,
            NodeKind::Entry => {
                last.flags & flag::NAMED != 0
                    || self.records[count as usize - 2].kind == NodeKind::Name
            }
            NodeKind::Definition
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
            | NodeKind::As => false,
        };
        if !allowed {
            self.report(SyntaxErrorKind::Grouped, mark.token, self.taken);
        }
    }

    /// Between two constructors of a `type`.
    fn constructors(&mut self, mark: Mark, flags: u8, after: bool, count: u32, unnamed: u32) {
        let again = Frame::Constructors {
            mark,
            flags,
            after,
            count,
            unnamed,
        };
        if after {
            #[expect(
                clippy::wildcard_enum_match_arm,
                reason = "every other token after a constructor is unexpected: the grammar's refusal"
            )]
            match self.at() {
                TokenKind::Comma => self.advance(),
                TokenKind::Semicolon => {
                    self.report_here(SyntaxErrorKind::SemicolonAfterConstructor);
                    self.skip();
                }
                TokenKind::RightBrace => {}
                _ => {
                    self.push(again);
                    self.fail(AFTER_CONSTRUCTOR);
                    return;
                }
            }
        }
        if self.at() == TokenKind::RightBrace {
            self.advance();
            if unnamed != NONE && count > 1 {
                self.report(
                    SyntaxErrorKind::UnnamedConstructorBesideAnother,
                    unnamed,
                    unnamed + 1,
                );
            }
            self.close(mark, NodeKind::Type, flags);
            return;
        }
        let constructor = self.mark();
        let mut own = 0;
        if self.at() == TokenKind::Public {
            own |= flag::PUBLIC;
            self.advance();
        }
        let mut unnamed = unnamed;
        match self.at() {
            TokenKind::Name => {
                own |= flag::NAMED;
                self.advance();
            }
            TokenKind::LeftParenthesis => unnamed = self.position,
            TokenKind::RightParenthesis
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
            | TokenKind::Free
            | TokenKind::Linear
            | TokenKind::Ghost
            | TokenKind::Tracked
            | TokenKind::Proposition
            | TokenKind::Pointer
            | TokenKind::Mutable
            | TokenKind::Dereference
            | TokenKind::Number
            | TokenKind::Float
            | TokenKind::String
            | TokenKind::UnclosedString
            | TokenKind::Unknown
            | TokenKind::End => {
                self.push(Frame::Constructors {
                    mark,
                    flags,
                    after: true,
                    count,
                    unnamed,
                });
                self.fail(CONSTRUCTOR);
                return;
            }
        }
        self.push(Frame::Constructors {
            mark,
            flags,
            after: true,
            count: count + 1,
            unnamed,
        });
        if self.at() == TokenKind::LeftParenthesis {
            let list = self.mark();
            self.advance();
            self.push(Frame::ConstructorResult {
                mark: constructor,
                flags: own | flag::PARAMETERS,
            });
            self.list(ListKind::Binders, list, Mode::Expression);
        } else {
            self.push(Frame::ConstructorResult {
                mark: constructor,
                flags: own,
            });
        }
    }

    /// A function or a lambda, at its `function`.
    fn function(&mut self, mark: Mark) {
        let variadic = self.position == self.variadic_at;
        self.advance();
        let label = self.position;
        let mut flags = 0;
        if self.two() == (TokenKind::Name, TokenKind::LeftParenthesis) {
            flags |= flag::NAMED;
            self.advance();
        }
        if self.at() != TokenKind::LeftParenthesis {
            self.fail(LEFT_PARENTHESIS);
            return;
        }
        let list = self.mark();
        self.advance();
        let binders = match self.two() {
            (TokenKind::Name, TokenKind::Colon) | (TokenKind::Ellipsis, _) => true,
            (TokenKind::RightParenthesis, after) => {
                after != TokenKind::LeftBrace || flags & flag::NAMED != 0
            }
            _ => false,
        };
        if binders {
            self.push(Frame::FunctionAfterBinders { mark, flags });
            let kind = if variadic {
                ListKind::VariadicParameters
            } else {
                ListKind::Parameters
            };
            self.list(kind, list, Mode::Expression);
        } else {
            if flags & flag::NAMED != 0 {
                self.report(
                    SyntaxErrorKind::Unexpected {
                        found: TokenKind::Name,
                        expected: LEFT_PARENTHESIS,
                    },
                    label,
                    label + 1,
                );
            }
            self.push(Frame::LambdaBody {
                mark,
                parameters: list,
            });
            self.list(ListKind::LambdaParameters, list, Mode::Pattern);
        }
    }

    /// After the binders or the result of a function: its body, or none.
    fn function_body(&mut self, mark: Mark, flags: u8) {
        if self.at() == TokenKind::LeftBrace {
            self.push(Frame::Finish {
                mark,
                kind: NodeKind::Function,
                flags: flags | flag::BODY,
            });
            self.block();
        } else {
            self.close(mark, NodeKind::Function, flags);
        }
    }

    /// The block that ends the node that started at `mark`.
    fn body(&mut self, mark: Mark, kind: NodeKind, flags: u8) {
        if self.at() == TokenKind::LeftBrace {
            self.push(Frame::Finish { mark, kind, flags });
            self.block();
        } else {
            self.fail(LEFT_BRACE);
        }
    }

    /// A loop after its name and its invariants.
    fn loop_head(&mut self, mark: Mark, flags: u8) {
        if self.at() == TokenKind::Arrow {
            self.report_here(SyntaxErrorKind::LoopWithResult);
            self.skip();
            self.push(Frame::LoopHead { mark, flags });
            self.push(Frame::Entry {
                mode: Mode::Expression,
            });
            return;
        }
        let mut flags = flags;
        if self.at() == TokenKind::Unbounded {
            flags |= flag::UNBOUNDED;
            self.advance();
        }
        self.body(mark, NodeKind::Loop, flags);
    }
}

/// Whether a token is a mark.
fn is_mark(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Free
            | TokenKind::Linear
            | TokenKind::Ghost
            | TokenKind::Tracked
            | TokenKind::Proposition
    )
}

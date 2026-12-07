//! The features of the language the table of meetings is over, and
//! which of them a top-level statement has.
//!
//! A feature is told from the syntax alone: a kind of node, a name the
//! rules know, or a name the file declares in some way. So the table
//! says that a shape of source stands in an accepted statement, not that
//! a rule ran; it is where to look for a meeting no program has, and no
//! proof that one is checked.
//!
//! Two things keep the list whole without anyone remembering it. Every
//! kind of node is given a feature or said to be plain by a `match` with
//! no catch-all (`of_kind`), so a form the parser gains does not compile
//! here until it is placed. And every folder of `tests/` is claimed by a
//! feature (`Feature::folders`), which the test checks at each run.
//!
//! The features of a statement cost O(its nodes and its tokens), after
//! one walk of the file for the names it declares.

use luminus_syntax::{
    Expression, Mark, Node, NodeKind, Pattern, Postfix, Statement, StatementForm, SyntaxTree,
    TokenKind,
};

use super::rewrites::name_of;

/// A feature of the language.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Feature {
    Match,
    DefaultBranch,
    OrPattern,
    LocalBinding,
    PatternBinding,
    BindingWithElse,
    FunctionInPlace,
    Hole,
    DeclaredAhead,
    Cycle,
    Recursion,
    AnotherModule,
    Tuple,
    Field,
    IndexedType,
    SomeType,
    Cast,
    Hypothesis,
    Quotient,
    Computation,
    Proposition,
    Level,
    UsedOnce,
    Ghost,
    Action,
    Number,
    Constant,
    Trait,
    Loop,
    Write,
    Memory,
}

impl Feature {
    pub(super) const ALL: [Self; 31] = [
        Self::Match,
        Self::DefaultBranch,
        Self::OrPattern,
        Self::LocalBinding,
        Self::PatternBinding,
        Self::BindingWithElse,
        Self::FunctionInPlace,
        Self::Hole,
        Self::DeclaredAhead,
        Self::Cycle,
        Self::Recursion,
        Self::AnotherModule,
        Self::Tuple,
        Self::Field,
        Self::IndexedType,
        Self::SomeType,
        Self::Cast,
        Self::Hypothesis,
        Self::Quotient,
        Self::Computation,
        Self::Proposition,
        Self::Level,
        Self::UsedOnce,
        Self::Ghost,
        Self::Action,
        Self::Number,
        Self::Constant,
        Self::Trait,
        Self::Loop,
        Self::Write,
        Self::Memory,
    ];

    /// The name of its row and of its column.
    fn name(self) -> &'static str {
        match self {
            Self::Match => "match",
            Self::DefaultBranch => "default-branch",
            Self::OrPattern => "or-pattern",
            Self::LocalBinding => "local-binding",
            Self::PatternBinding => "pattern-binding",
            Self::BindingWithElse => "binding-with-else",
            Self::FunctionInPlace => "function-in-place",
            Self::Hole => "hole",
            Self::DeclaredAhead => "declared-ahead",
            Self::Cycle => "cycle",
            Self::Recursion => "recursion",
            Self::AnotherModule => "another-module",
            Self::Tuple => "tuple",
            Self::Field => "field",
            Self::IndexedType => "indexed-type",
            Self::SomeType => "some-type",
            Self::Cast => "cast",
            Self::Hypothesis => "hypothesis",
            Self::Quotient => "quotient",
            Self::Computation => "computation",
            Self::Proposition => "proposition",
            Self::Level => "level",
            Self::UsedOnce => "used-once",
            Self::Ghost => "ghost",
            Self::Action => "action",
            Self::Number => "number",
            Self::Constant => "constant",
            Self::Trait => "trait",
            Self::Loop => "loop",
            Self::Write => "write",
            Self::Memory => "memory",
        }
    }

    /// The folders of `tests/` whose programs are about it.
    pub(super) fn folders(self) -> &'static [&'static str] {
        match self {
            Self::Match | Self::DefaultBranch | Self::OrPattern | Self::BindingWithElse => {
                &["matching"]
            }
            Self::LocalBinding
            | Self::PatternBinding
            | Self::FunctionInPlace
            | Self::Tuple
            | Self::Field => &["elaboration"],
            // A goal the checker decides is a `_`.
            Self::Hole => &["elaboration", "arithmetic", "judgments"],
            Self::DeclaredAhead | Self::Cycle | Self::Recursion => &["termination"],
            Self::AnotherModule => &["modules"],
            Self::IndexedType | Self::SomeType => &["inductive"],
            Self::Cast | Self::Quotient => &["equality"],
            Self::Hypothesis | Self::Proposition => &["propositions"],
            Self::Computation => &["computation"],
            Self::Level => &["levels"],
            Self::UsedOnce | Self::Ghost => &["usage"],
            Self::Action => &["actions"],
            Self::Number => &["literals", "operators"],
            Self::Constant => &["constants"],
            Self::Trait => &["traits"],
            Self::Loop | Self::Write => &["loops"],
            // A token a call leaves out is found by the search: an access
            // a read or a write of a cell takes. What crosses to C is read
            // off the layout of each binder. An atomic region is calls
            // of `open` and `close` around the instructions on a cell.
            Self::Memory => &["memory", "tokens", "externals", "concurrency"],
        }
    }
}

/// The folders of `tests/` that are about no feature: what the parser
/// says, and the programs written for a meeting.
pub(super) const NO_FEATURE: [&str; 2] = ["syntax", "meetings"];

/// The feature a kind of node shows wherever it stands, or none for a
/// kind that is plain or told by more than its kind (`of`).
fn of_kind(kind: NodeKind) -> Option<Feature> {
    match kind {
        NodeKind::Match => Some(Feature::Match),
        NodeKind::Alternatives => Some(Feature::OrPattern),
        NodeKind::Hole => Some(Feature::Hole),
        NodeKind::Tuple => Some(Feature::Tuple),
        NodeKind::Field => Some(Feature::Field),
        NodeKind::Sort => Some(Feature::Level),
        NodeKind::Number
        | NodeKind::Float
        | NodeKind::List
        | NodeKind::Array
        | NodeKind::Product
        | NodeKind::Sum
        | NodeKind::Comparison => Some(Feature::Number),
        NodeKind::SelfValue => Some(Feature::Recursion),
        NodeKind::Loop | NodeKind::Break => Some(Feature::Loop),
        NodeKind::Write => Some(Feature::Write),
        NodeKind::Dereference | NodeKind::Pointer => Some(Feature::Memory),
        // Told with what stands around them.
        NodeKind::Definition
        | NodeKind::Declaration
        | NodeKind::Binding
        | NodeKind::Branch
        | NodeKind::Function
        | NodeKind::Lambda
        | NodeKind::Marked
        | NodeKind::Operand
        | NodeKind::Name
        | NodeKind::Constructor => None,
        // Plain: a form every program has, or one no rule reads yet.
        NodeKind::Error
        | NodeKind::External
        | NodeKind::Path
        | NodeKind::Attributes
        | NodeKind::Attribute
        | NodeKind::String
        | NodeKind::SelfType
        | NodeKind::Call
        | NodeKind::Index
        | NodeKind::UnnamedConstructor
        | NodeKind::Entry
        | NodeKind::Binders
        | NodeKind::Binder
        | NodeKind::Given
        | NodeKind::Variadic
        | NodeKind::Block
        | NodeKind::Type
        | NodeKind::ConstructorDeclaration
        | NodeKind::As => None,
    }
}

/// A set of features.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct Features(u32);

impl Features {
    fn add(&mut self, feature: Feature) {
        self.0 |= 1 << feature as u32;
    }

    pub(super) fn has(self, feature: Feature) -> bool {
        self.0 & (1 << feature as u32) != 0
    }

    /// The features of either set.
    pub(super) fn with(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }
}

/// What a file declares, which tells a feature of a statement that
/// names it.
pub(super) struct Declared<'tree> {
    /// The names declared ahead.
    ahead: Vec<&'tree str>,
    /// The types whose constructors write their result.
    indexed: Vec<&'tree str>,
    /// The types with parameters, and how many.
    formers: Vec<(&'tree str, usize)>,
    /// The types marked `linear` or `tracked`.
    once: Vec<&'tree str>,
    /// The functions declared `external`: a call of one runs.
    external: Vec<&'tree str>,
    /// The functions with a key: a call of one gives it a value the
    /// checker computes.
    keyed: Vec<&'tree str>,
    /// The names that stand for another module or come from one: those
    /// its top-level patterns bind, and the roots of the run.
    modules: Vec<String>,
    /// The names of the declarations that play `Equal` and `Empty` in the
    /// run, and `absurd`, which the run says (`Stage::propositions`).
    propositions: &'tree [String],
    absurd: Option<&'tree str>,
}

impl<'tree> Declared<'tree> {
    /// What a file declares, in a run with the given roots and the names
    /// of the declarations that play the roles of propositions.
    pub(super) fn new(
        tree: &'tree SyntaxTree,
        roots: &[String],
        (propositions, absurd): (&'tree [String], Option<&'tree str>),
    ) -> Self {
        let mut declared = Self {
            ahead: Vec::new(),
            indexed: Vec::new(),
            formers: Vec::new(),
            once: Vec::new(),
            external: Vec::new(),
            keyed: Vec::new(),
            modules: roots.to_vec(),
            propositions,
            absurd,
        };
        for statement in tree.statements() {
            let root = statement.root();
            let name = name_of(statement);
            if has_key(statement) {
                declared.keyed.extend(name);
            }
            match statement.statement(root) {
                StatementForm::Declaration { .. } => declared.ahead.extend(name),
                StatementForm::External { declared_type, .. } => {
                    match statement.expression(declared_type) {
                        Expression::Function { .. } => declared.external.extend(name),
                        Expression::Marked {
                            mark: Some(Mark::Linear | Mark::Tracked),
                            ..
                        } => declared.once.extend(name),
                        Expression::Name(_)
                        | Expression::Number(_)
                        | Expression::Float(_)
                        | Expression::String(_)
                        | Expression::Hole
                        | Expression::Sort
                        | Expression::SelfValue
                        | Expression::SelfType
                        | Expression::Constructor { .. }
                        | Expression::Marked { .. }
                        | Expression::Operand { .. }
                        | Expression::UnnamedConstructor { .. }
                        | Expression::TupleType { .. }
                        | Expression::Tuple { .. }
                        | Expression::List { .. }
                        | Expression::Array { .. }
                        | Expression::Block { .. }
                        | Expression::Type { .. }
                        | Expression::Lambda { .. }
                        | Expression::Match { .. }
                        | Expression::Loop { .. }
                        | Expression::Operation { .. }
                        | Expression::Error => {}
                    }
                }
                StatementForm::Definition { value, .. } => {
                    let (mark, value) = match statement.expression(value) {
                        Expression::Marked { mark, operand, .. } => (mark, operand),
                        Expression::Name(_)
                        | Expression::Number(_)
                        | Expression::Float(_)
                        | Expression::String(_)
                        | Expression::Hole
                        | Expression::Sort
                        | Expression::SelfValue
                        | Expression::SelfType
                        | Expression::Constructor { .. }
                        | Expression::Operand { .. }
                        | Expression::UnnamedConstructor { .. }
                        | Expression::TupleType { .. }
                        | Expression::Tuple { .. }
                        | Expression::List { .. }
                        | Expression::Array { .. }
                        | Expression::Block { .. }
                        | Expression::Type { .. }
                        | Expression::Function { .. }
                        | Expression::Lambda { .. }
                        | Expression::Match { .. }
                        | Expression::Loop { .. }
                        | Expression::Operation { .. }
                        | Expression::Error => (None, value),
                    };
                    let Expression::Type {
                        parameters,
                        constructors,
                        ..
                    } = statement.expression(value)
                    else {
                        // A name bound to a path stands for a module or
                        // for a name of one.
                        if statement.kind(value) == NodeKind::Operand
                            && declared.names_module(statement, value)
                        {
                            declared.modules.extend(name.map(str::to_owned));
                        }
                        continue;
                    };
                    if matches!(mark, Some(Mark::Linear | Mark::Tracked)) {
                        declared.once.extend(name);
                    }
                    if let (Some(name), Some(parameters)) = (name, parameters) {
                        declared.formers.push((name, parameters.count()));
                    }
                    if constructors
                        .into_iter()
                        .any(|constructor| statement.constructor(constructor).result.is_some())
                    {
                        declared.indexed.extend(name);
                    }
                }
                StatementForm::Binding { pattern, .. } => {
                    for token in statement.tokens(pattern) {
                        if statement.token_kind(token) == TokenKind::Name {
                            declared
                                .modules
                                .push(statement.token_text(token).to_owned());
                        }
                    }
                }
                StatementForm::Write { .. }
                | StatementForm::Expression(_)
                | StatementForm::Error => {}
            }
        }
        declared
    }

    /// Whether an operand starts with a name that stands for a module.
    fn names_module(&self, statement: Statement<'_>, operand: Node) -> bool {
        let first = statement.token_text(statement.first_token(operand));
        self.modules.iter().any(|module| module == first)
    }

    /// The features of a top-level statement.
    pub(super) fn of(&self, statement: Statement<'tree>) -> Features {
        let mut features = Features::default();
        let root = statement.root();
        let own = name_of(statement);
        let top_value = match statement.statement(root) {
            StatementForm::Definition { value, .. } => Some(value),
            StatementForm::Declaration { .. }
            | StatementForm::External { .. }
            | StatementForm::Binding { .. }
            | StatementForm::Write { .. }
            | StatementForm::Expression(_)
            | StatementForm::Error => None,
        };
        let ahead = own.is_some_and(|own| self.ahead.contains(&own));
        if ahead {
            features.add(Feature::DeclaredAhead);
        }
        // The tokens of the type a definition states are no mention by
        // its value.
        let value_starts = top_value.map_or(0, |value| statement.first_token(value).index());
        for token in statement.tokens(root) {
            if statement.token_kind(token) != TokenKind::Name {
                continue;
            }
            let text = statement.token_text(token);
            let in_value = top_value.is_some() && token.index() >= value_starts;
            if Some(text) == own && in_value {
                features.add(Feature::Recursion);
            }
            if ahead && Some(text) != own && in_value && self.ahead.contains(&text) {
                features.add(Feature::Cycle);
            }
            if self.indexed.contains(&text) {
                features.add(Feature::IndexedType);
            }
            if self.once.contains(&text) {
                features.add(Feature::UsedOnce);
            }
            if self.external.contains(&text) && Some(text) != own {
                features.add(Feature::Action);
            }
            if self.modules.iter().any(|module| module == text) {
                features.add(Feature::AnotherModule);
            }
            if Some(text) == self.absurd {
                features.add(Feature::Hypothesis);
                features.add(Feature::Proposition);
            }
            if self.propositions.iter().any(|name| name == text) {
                features.add(Feature::Proposition);
            }
            match text {
                "Quotient" => features.add(Feature::Quotient),
                "Computes" => features.add(Feature::Computation),
                // An address, a cell and what its layout gives.
                "Pointer" | "Access" | "layout" | "size" | "align" | "NoSize" => {
                    features.add(Feature::Memory);
                }
                // A trait of the prelude, a function of one of its
                // operations, or an instance of the table.
                "Order" | "DecidableOrder" | "DecidableEquality" | "Addition" | "Subtraction"
                | "Multiplication" | "Division" | "Remainder" | "Less" | "LessOrEqual"
                | "minimum" | "maximum" => features.add(Feature::Trait),
                _ if text.starts_with("order_of_")
                    || text.starts_with("decidable_order_of_")
                    || text.starts_with("addition_of_") =>
                {
                    features.add(Feature::Trait);
                }
                _ => {}
            }
        }
        for node in (0..statement.node_count()).map(Node::from_index) {
            let kind = statement.kind(node);
            if let Some(feature) = of_kind(kind) {
                features.add(feature);
            }
            match kind {
                NodeKind::Definition if node != root => features.add(Feature::LocalBinding),
                NodeKind::Binding if node != root => {
                    if let StatementForm::Binding { pattern, exits, .. } = statement.statement(node)
                    {
                        features.add(match (exits, statement.pattern(pattern)) {
                            (Some(_), _) => Feature::BindingWithElse,
                            (None, Pattern::Name(_)) => Feature::LocalBinding,
                            (None, _) => Feature::PatternBinding,
                        });
                    }
                }
                NodeKind::Branch => {
                    let Some(branch) = statement.branch(node) else {
                        continue;
                    };
                    match statement.pattern(branch.pattern) {
                        Pattern::Name(_) | Pattern::Hole => features.add(Feature::DefaultBranch),
                        Pattern::Constructor { name, .. } => match statement.token_text(name) {
                            "Reflexivity" => features.add(Feature::Cast),
                            "Class" => features.add(Feature::Quotient),
                            _ => {}
                        },
                        Pattern::UnnamedConstructor { .. }
                        | Pattern::Tuple { .. }
                        | Pattern::Alternatives(_)
                        | Pattern::As { .. }
                        | Pattern::Error => {}
                    }
                }
                // A function that is the value of a definition is the
                // definition.
                NodeKind::Lambda if Some(node) != top_value => {
                    features.add(Feature::FunctionInPlace);
                }
                NodeKind::Function => {
                    let body = matches!(
                        statement.expression(node),
                        Expression::Function { body: Some(_), .. }
                    );
                    let marked_value = top_value.is_some_and(|value| {
                        matches!(
                            statement.expression(value),
                            Expression::Marked { operand, .. } if operand == node
                        )
                    });
                    if body && Some(node) != top_value && !marked_value {
                        features.add(Feature::FunctionInPlace);
                    }
                }
                NodeKind::Marked => {
                    if let Expression::Marked { mark, constant, .. } = statement.expression(node) {
                        if constant {
                            features.add(Feature::Constant);
                        }
                        match mark {
                            Some(Mark::Linear | Mark::Tracked) => features.add(Feature::UsedOnce),
                            Some(Mark::Ghost) => features.add(Feature::Ghost),
                            Some(Mark::Proposition) => features.add(Feature::Proposition),
                            Some(Mark::Free) | None => {}
                        }
                    }
                }
                NodeKind::Operand => {
                    if let Some((name, _)) = applied(statement, node)
                        && self.keyed.contains(&name)
                    {
                        features.add(Feature::Constant);
                    }
                    if let Some((name, entries)) = applied(statement, node)
                        && self
                            .formers
                            .iter()
                            .any(|(former, count)| *former == name && entries < *count)
                    {
                        features.add(Feature::SomeType);
                    }
                }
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
                | NodeKind::Lambda
                | NodeKind::Match
                | NodeKind::Loop
                | NodeKind::Product
                | NodeKind::Sum
                | NodeKind::Comparison
                | NodeKind::Alternatives
                | NodeKind::As => {}
            }
        }
        features
    }
}

/// Whether a top-level statement declares a function with a key: a
/// binder of its function, or of the function type it is declared at,
/// written `constant`.
fn has_key(statement: Statement<'_>) -> bool {
    let root = statement.root();
    let functions = match statement.statement(root) {
        StatementForm::Definition {
            declared_type,
            value,
            ..
        } => vec![declared_type, Some(value)],
        StatementForm::External { declared_type, .. } => vec![Some(declared_type)],
        StatementForm::Declaration { .. }
        | StatementForm::Binding { .. }
        | StatementForm::Write { .. }
        | StatementForm::Expression(_)
        | StatementForm::Error => Vec::new(),
    };
    functions.into_iter().flatten().any(|node| {
        let node = match statement.expression(node) {
            Expression::Marked { operand, .. } => operand,
            Expression::Name(_)
            | Expression::Number(_)
            | Expression::Float(_)
            | Expression::String(_)
            | Expression::Hole
            | Expression::Sort
            | Expression::SelfValue
            | Expression::SelfType
            | Expression::Constructor { .. }
            | Expression::Operand { .. }
            | Expression::UnnamedConstructor { .. }
            | Expression::TupleType { .. }
            | Expression::Tuple { .. }
            | Expression::List { .. }
            | Expression::Array { .. }
            | Expression::Block { .. }
            | Expression::Type { .. }
            | Expression::Function { .. }
            | Expression::Lambda { .. }
            | Expression::Match { .. }
            | Expression::Loop { .. }
            | Expression::Operation { .. }
            | Expression::Error => node,
        };
        match statement.expression(node) {
            Expression::Function { binders, .. } => binders.into_iter().any(|binder| {
                statement
                    .tokens(binder)
                    .any(|token| statement.token_kind(token) == TokenKind::Constant)
            }),
            Expression::Name(_)
            | Expression::Number(_)
            | Expression::Float(_)
            | Expression::String(_)
            | Expression::Hole
            | Expression::Sort
            | Expression::SelfValue
            | Expression::SelfType
            | Expression::Constructor { .. }
            | Expression::Marked { .. }
            | Expression::Operand { .. }
            | Expression::UnnamedConstructor { .. }
            | Expression::TupleType { .. }
            | Expression::Tuple { .. }
            | Expression::List { .. }
            | Expression::Array { .. }
            | Expression::Block { .. }
            | Expression::Type { .. }
            | Expression::Lambda { .. }
            | Expression::Match { .. }
            | Expression::Loop { .. }
            | Expression::Operation { .. }
            | Expression::Error => false,
        }
    })
}

/// The name an operand applies and how many entries it gives it, where
/// it is a name followed by a call.
fn applied<'tree>(statement: Statement<'tree>, operand: Node) -> Option<(&'tree str, usize)> {
    let Expression::Operand {
        primary,
        mut postfixes,
    } = statement.expression(operand)
    else {
        return None;
    };
    let Expression::Name(name) = statement.expression(primary) else {
        return None;
    };
    match postfixes.next().map(|postfix| statement.postfix(postfix)) {
        Some(Postfix::Call(entries)) => Some((statement.token_text(name), entries.count())),
        _ => None,
    }
}

/// Which pairs of features have an accepted statement, and whether the
/// statement is of a program as written or only of one a rewrite gave.
#[derive(Clone)]
pub(super) struct Table {
    cells: Vec<u8>,
}

/// A statement of a program as it is written.
pub(super) const WRITTEN: u8 = 1;
/// A statement of a program a rewrite gave.
pub(super) const REWRITTEN: u8 = 2;

impl Default for Table {
    fn default() -> Self {
        Self {
            cells: vec![0; Feature::ALL.len() * Feature::ALL.len()],
        }
    }
}

impl Table {
    /// Adds a statement that has the features.
    pub(super) fn add(&mut self, features: Features, how: u8) {
        for (row, first) in Feature::ALL.iter().enumerate() {
            if !features.has(*first) {
                continue;
            }
            for (column, second) in Feature::ALL.iter().enumerate().take(row) {
                if features.has(*second) {
                    self.cells[row * Feature::ALL.len() + column] |= how;
                }
            }
        }
    }

    pub(super) fn join(&mut self, other: &Self) {
        for (cell, other) in self.cells.iter_mut().zip(&other.cells) {
            *cell |= other;
        }
    }

    /// The table as `tests/meetings/pairs.txt` holds it: a row for each
    /// feature, with one letter for each feature before it. `p` says a
    /// program as written has a statement with both, `r` that only a
    /// program a rewrite gave has one, and `.` that none has.
    pub(super) fn written(&self) -> String {
        let width = Feature::ALL
            .iter()
            .map(|feature| feature.name().len())
            .max()
            .unwrap_or(0);
        let mut text = String::new();
        for (row, feature) in Feature::ALL.iter().enumerate() {
            text.push_str(&format!("{:<width$}", feature.name()));
            for column in 0..row {
                let cell = self.cells[row * Feature::ALL.len() + column];
                text.push(' ');
                text.push(match cell {
                    0 => '.',
                    REWRITTEN => 'r',
                    _ => 'p',
                });
            }
            text.push('\n');
        }
        text
    }

    /// How many pairs have no statement, and how many only a rewritten
    /// one.
    pub(super) fn counts(&self) -> (usize, usize) {
        let mut counts = (0, 0);
        for row in 0..Feature::ALL.len() {
            for column in 0..row {
                match self.cells[row * Feature::ALL.len() + column] {
                    0 => counts.0 += 1,
                    REWRITTEN => counts.1 += 1,
                    _ => {}
                }
            }
        }
        counts
    }
}

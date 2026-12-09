//! The rewrites of the test of meetings: each reads the tree of a file
//! and gives the places where it applies, as edits of the text.
//!
//! A rewrite keeps the meaning of a program. Most make a part of it pass
//! through one more feature, and apply at a place where the source
//! writes the type expected, since a wrapper that hides that type would
//! change what a constructor with no type, a number or a `_` is read
//! as. There are three such places, found from the syntax alone: the
//! value of a definition that states its type, at the top level or in a
//! block, and the body of a function that writes its result. The
//! reductions (`reductions.rs`) write a form as what the text says it
//! stands for, wherever the form stands, so that a program and its
//! reduced writing are told the same.
//!
//! A site is the edits of one place. An edit replaces a range of the
//! text by pieces, each a text or a range of the source written again.
//! A range written again is rendered with the sites inside it, so a
//! rewrite that copies a branch copies it as rewritten: the text grows
//! by a factor for each level at which sites nest, which is two or three
//! levels in the programs of `tests/`.
//!
//! Finding the sites of a rewrite is O(the nodes of the file). Rendering
//! is O(the edits) for each range rendered, over the text written.

use std::ops::Range;

use luminus_syntax::{
    BinderForm, Expression, Mark, NodeKind, Pattern, Statement, StatementForm, SyntaxTree,
};

use super::reductions;

/// What the compiler must say of a rewritten program.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Expectation {
    /// What it said of the program before: the rewrite keeps the
    /// meaning, and each message says the same of the values it names,
    /// since a message is a function of the value and not of how a
    /// producer spelled it (`quote_settled`).
    Same,
    /// The same codes on the same statements: the rewrite writes a value
    /// that a message may write otherwise, as a type by a name it gives
    /// it, or a value equal by a proof and not by computation.
    SameCodes,
}

impl Expectation {
    /// What a rewrite applied to what another gave keeps: the less of
    /// the two.
    #[must_use]
    pub(super) fn and(self, other: Self) -> Self {
        match (self, other) {
            (Self::Same, Self::Same) => Self::Same,
            _ => Self::SameCodes,
        }
    }
}

/// A rewrite, named by the feature it makes a program pass through.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub(crate) enum Rewrite {
    /// The value is the one row of a `match` on a closed scrutinee, which
    /// computes: the row of the other constructor is left out, since a
    /// row that does not fit is no code and a call that runs is refused
    /// in it.
    UnderMatch,
    /// The value is both rows of a `match` on a scrutinee that waits.
    UnderWaitingMatch,
    /// The same, the second row a default branch.
    UnderDefault,
    /// The same, as one row of two patterns joined by `|`.
    UnderOrPattern,
    /// The value is the row of a `match` on a proof that never unfolds.
    UnderProof,
    /// The value after a binding by a pattern on a scrutinee that waits,
    /// whose `else` gives it too.
    BindingWithElse,
    /// The rows of a `match` after the first go behind a default branch
    /// that names the scrutinee and matches on the name. Where the
    /// scrutinee waits, the two `match`es are one by a proof, not by
    /// computation: the inner one waits on the scrutinee again, which no
    /// branch reduces, and "two `match`es of two terms that wait on one
    /// value are one where their motives and their branches are one"
    /// (`language/theory.md`, Conversion and equality). The compiler
    /// takes one for the other by a cast, the two proved equal by cases
    /// (`language/proofs.md`, Equal types). So a message that writes the
    /// value may write it otherwise: the same codes are asked.
    RowsBehindName,
    /// The value is bound to a local of its type and the local given.
    BoundLocal,
    /// A stated type is bound to a local that states no type.
    TypeBoundLocal,
    /// A stated type becomes a definition that states no type.
    TypeNamed,
    /// The value is the body of a function written in place and called.
    CalledFunction,
    /// The value goes through a tuple and is read by its field.
    TupleField,
    /// The value goes through a tuple and is taken by a pattern.
    TuplePattern,
    /// The value is the value of a loop that leaves at once with it:
    /// `loop meeting_loop { meeting_loop.break(e) }` is `e`, in a function
    /// only, since a loop runs (`language/values.md`, `loop`).
    ThroughLoop,
    /// A definition is declared, then defined.
    DeclaredAhead,
    /// Two definitions that follow one another are both declared, then
    /// both defined.
    DeclaredTogether,
    /// The first statements of a file become another module, and the
    /// rest read its names.
    AnotherModule,
    /// A number of type `Natural` is written as successors of zero.
    NumeralAsSuccessors,
    /// Successors of zero of type `Natural` are written as a number.
    SuccessorsAsNumeral,
    /// The value of a top-level definition of a type the file declares
    /// in the program is written `constant`: the top level computes the
    /// value of a definition whatever is written, and a value there is
    /// closed, so `constant` changes nothing (`language/values.md`, One
    /// modality).
    AsConstant,
    /// A comparison `<`, `<=`, `>` or `>=` that is the type of a binder
    /// is the call of `Less` or `LessOrEqual` of the prelude on its
    /// operands: a binder's type is a type, where a comparison is its
    /// proposition, and at a number of the table of instances the
    /// function is the operation (`language/tokens.md`, A function of a
    /// trait).
    OrderAsFunction,
    /// The reductions, each in `reductions.rs` with its places: a written
    /// form is written as what the text says it stands for, with the
    /// forms that remain. Their names start with `reduce`.
    ///
    /// A binding by a pattern other than a name, with no `else`, in a
    /// block: `p = e; rest` is `match e { p { rest } }`.
    ReduceBindingPattern,
    /// A binding with `else`: `p = e else { rows }; rest` is
    /// `match e { p { rest } rows }`.
    ReduceBindingElse,
    /// A binding by a name: the name is a pattern, so `x = e; rest` is
    /// `match e { x { rest } }`.
    ReduceBindingName,
    /// `self` in the body of a function is the label of the function.
    ReduceSelfValue,
    /// `Self` in the constructors of a `type` is the label of the type.
    ReduceSelfType,
    /// A row `p | q { body }` is the rows `p { body } q { body }`.
    ReduceAlternatives,
    /// A pattern that takes apart two levels is one level and a binding
    /// of the next.
    ReduceNestedPattern,
    /// `p as n` is `p`, with `n` bound to the whole value.
    ReduceAsPattern,
    /// `_` where a pattern stands is a name nothing reads.
    ReduceHolePattern,
    /// `p.dereference.x` is `p.x`, and so before an index.
    ReduceDereferenceStep,
    /// A write to a local with no address rebinds it at its type.
    ReduceWrite,
    /// A constructor where the source writes the type expected, `.C` or
    /// `.(...)`, written with that type before the dot
    /// (`language/syntax.md`, Application, Constructors).
    ReduceTypedConstructor,
    /// A list or an array where the source writes a `List` expected,
    /// written as its constructors, and `[e; n]` as `replicate`
    /// (`language/values.md`, Literals, Lists and arrays).
    ReduceList,
}

/// What the rewrites that match on a value declare, at the top of the
/// file, each by the name it declares: a type of two constructors, and a
/// declared function that gives a value of it that waits (a declared
/// value in the program is an address). The proof about it is
/// `Equality::proof`.
const MEETING: (&str, &str) = ("Meeting", "Meeting = free type { Here, There };\n");
const WAITING: (&str, &str) = (
    "meeting_where",
    "external meeting_where: function () -> Meeting;\n",
);
/// The name of the proof `under-proof` declares.
const PROOF: &str = "meeting_same";

/// How a program writes the `Equal` of its run: the declaration that
/// plays the role, behind the path of its module, and its constructor.
/// The run says which declaration it is (`Sources::role_declaration`), so
/// a program whose library plays `Equal` under another name is rewritten
/// in its own names (`language/library.md`, Roles).
#[derive(Clone)]
pub(super) struct Equality {
    type_: String,
    constructor: String,
}

impl Equality {
    /// The `Equal` of a run, where a declaration plays it and is a `type`
    /// whose first constructor has a name.
    pub(super) fn of(sources: &luminus_cli::Sources) -> Option<Self> {
        let (module, statement) = sources.role_declaration(luminus_names::Role::Equal)?;
        let StatementForm::Definition { name, value, .. } = statement.statement(statement.root())
        else {
            return None;
        };
        // A mark before the `type`, as `proposition type`, is read through.
        let value = match statement.expression(value) {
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
            | Expression::Error => value,
        };
        let Expression::Type { constructors, .. } = statement.expression(value) else {
            return None;
        };
        let first = constructors.into_iter().next()?;
        let constructor = statement.constructor(first).name?;
        Some(Self {
            type_: format!("{module}.{}", statement.token_text(name)),
            constructor: statement.token_text(constructor).to_owned(),
        })
    }

    /// The proof about a `Meeting` that `under-proof` declares, which
    /// never unfolds.
    fn proof(&self) -> String {
        format!(
            "{PROOF} = function (m: Meeting) -> {}(m, m) {{ .{} }};\n",
            self.type_, self.constructor
        )
    }
}

impl Rewrite {
    pub(super) const ALL: [Self; 34] = [
        Self::UnderMatch,
        Self::UnderWaitingMatch,
        Self::UnderDefault,
        Self::UnderOrPattern,
        Self::UnderProof,
        Self::BindingWithElse,
        Self::RowsBehindName,
        Self::BoundLocal,
        Self::TypeBoundLocal,
        Self::TypeNamed,
        Self::CalledFunction,
        Self::TupleField,
        Self::TuplePattern,
        Self::ThroughLoop,
        Self::DeclaredAhead,
        Self::DeclaredTogether,
        Self::AnotherModule,
        Self::NumeralAsSuccessors,
        Self::SuccessorsAsNumeral,
        Self::AsConstant,
        Self::OrderAsFunction,
        Self::ReduceBindingPattern,
        Self::ReduceBindingElse,
        Self::ReduceBindingName,
        Self::ReduceSelfValue,
        Self::ReduceSelfType,
        Self::ReduceAlternatives,
        Self::ReduceNestedPattern,
        Self::ReduceAsPattern,
        Self::ReduceHolePattern,
        Self::ReduceDereferenceStep,
        Self::ReduceWrite,
        Self::ReduceTypedConstructor,
        Self::ReduceList,
    ];

    /// The name a run is given it by.
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::UnderMatch => "under-match",
            Self::UnderWaitingMatch => "under-waiting-match",
            Self::UnderDefault => "under-default",
            Self::UnderOrPattern => "under-or-pattern",
            Self::UnderProof => "under-proof",
            Self::BindingWithElse => "binding-with-else",
            Self::RowsBehindName => "rows-behind-name",
            Self::BoundLocal => "bound-local",
            Self::TypeBoundLocal => "type-bound-local",
            Self::TypeNamed => "type-named",
            Self::CalledFunction => "called-function",
            Self::TupleField => "tuple-field",
            Self::TuplePattern => "tuple-pattern",
            Self::ThroughLoop => "through-loop",
            Self::DeclaredAhead => "declared-ahead",
            Self::DeclaredTogether => "declared-together",
            Self::AnotherModule => "another-module",
            Self::NumeralAsSuccessors => "numeral-as-successors",
            Self::SuccessorsAsNumeral => "successors-as-numeral",
            Self::AsConstant => "as-constant",
            Self::OrderAsFunction => "order-as-function",
            Self::ReduceBindingPattern => "reduce-binding-pattern",
            Self::ReduceBindingElse => "reduce-binding-else",
            Self::ReduceBindingName => "reduce-binding-name",
            Self::ReduceSelfValue => "reduce-self-value",
            Self::ReduceSelfType => "reduce-self-type",
            Self::ReduceAlternatives => "reduce-alternatives",
            Self::ReduceNestedPattern => "reduce-nested-pattern",
            Self::ReduceAsPattern => "reduce-as-pattern",
            Self::ReduceHolePattern => "reduce-hole-pattern",
            Self::ReduceDereferenceStep => "reduce-dereference-step",
            Self::ReduceWrite => "reduce-write",
            Self::ReduceTypedConstructor => "reduce-typed-constructor",
            Self::ReduceList => "reduce-list",
        }
    }

    /// What the compiler must say of the program it gives. A rewrite
    /// that breaks the meaning says the code it must be refused with
    /// here, and the rest of the test does not change.
    pub(super) fn expects(self) -> Expectation {
        match self {
            Self::TypeNamed | Self::RowsBehindName => Expectation::SameCodes,
            Self::UnderMatch
            | Self::UnderWaitingMatch
            | Self::UnderDefault
            | Self::UnderOrPattern
            | Self::UnderProof
            | Self::BindingWithElse
            | Self::BoundLocal
            | Self::TypeBoundLocal
            | Self::CalledFunction
            | Self::TupleField
            | Self::TuplePattern
            | Self::ThroughLoop
            | Self::DeclaredAhead
            | Self::DeclaredTogether
            | Self::AnotherModule
            | Self::NumeralAsSuccessors
            | Self::SuccessorsAsNumeral
            | Self::AsConstant
            | Self::OrderAsFunction
            | Self::ReduceBindingPattern
            | Self::ReduceBindingElse
            | Self::ReduceBindingName
            | Self::ReduceSelfValue
            | Self::ReduceSelfType
            | Self::ReduceAlternatives
            | Self::ReduceNestedPattern
            | Self::ReduceAsPattern
            | Self::ReduceHolePattern
            | Self::ReduceDereferenceStep
            | Self::ReduceWrite
            | Self::ReduceTypedConstructor
            | Self::ReduceList => Expectation::Same,
        }
    }

    /// The site that declares what it needs in a file it has a site in,
    /// but for what the file declares already: at the top of the file,
    /// or after the type where the file declares that.
    pub(super) fn preamble(self, tree: &SyntaxTree, equality: Option<&Equality>) -> Option<Site> {
        let declared: String = self
            .declarations(equality)
            .iter()
            .filter(|(name, _)| !defines(tree, name))
            .map(|(_, declaration)| declaration.as_str())
            .collect();
        let after = tree
            .statements()
            .find(|statement| name_of(*statement) == Some(MEETING.0))
            .map_or(0, |statement| statement.node_bytes(statement.root()).end);
        (!declared.is_empty()).then(|| Site {
            statement: 0,
            more: 0,
            edits: vec![Edit {
                range: after..after,
                pieces: vec![Piece::Text(if after == 0 {
                    declared
                } else {
                    format!("\n{}", declared.trim_end())
                })],
            }],
        })
    }

    /// What its sites read that it declares, each by its name and with
    /// its declaration (`preamble`).
    fn declarations(self, equality: Option<&Equality>) -> Vec<(&'static str, String)> {
        let owned = |(name, text): (&'static str, &str)| (name, text.to_owned());
        let proof = equality.map(|equality| (PROOF, equality.proof()));
        match self {
            Self::UnderMatch => vec![owned(MEETING)],
            Self::UnderWaitingMatch
            | Self::UnderDefault
            | Self::UnderOrPattern
            | Self::BindingWithElse => vec![owned(MEETING), owned(WAITING)],
            Self::UnderProof => [owned(MEETING)].into_iter().chain(proof).collect(),
            Self::RowsBehindName
            | Self::BoundLocal
            | Self::TypeBoundLocal
            | Self::TypeNamed
            | Self::CalledFunction
            | Self::TupleField
            | Self::TuplePattern
            | Self::ThroughLoop
            | Self::DeclaredAhead
            | Self::DeclaredTogether
            | Self::AnotherModule
            | Self::NumeralAsSuccessors
            | Self::SuccessorsAsNumeral
            | Self::AsConstant
            | Self::OrderAsFunction
            | Self::ReduceBindingPattern
            | Self::ReduceBindingElse
            | Self::ReduceBindingName
            | Self::ReduceSelfValue
            | Self::ReduceSelfType
            | Self::ReduceAlternatives
            | Self::ReduceNestedPattern
            | Self::ReduceAsPattern
            | Self::ReduceHolePattern
            | Self::ReduceDereferenceStep
            | Self::ReduceWrite
            | Self::ReduceTypedConstructor
            | Self::ReduceList => Vec::new(),
        }
    }

    /// Whether its sites are taken one at a time, each a program of its
    /// own, and not all together.
    pub(super) fn one_at_a_time(self) -> bool {
        self == Self::AnotherModule
    }
}

/// A part of what an edit writes.
pub(super) enum Piece {
    Text(String),
    /// A range of the source, written with the sites inside it.
    Source(Range<u32>),
}

/// A range of the text and what stands in its place.
pub(super) struct Edit {
    pub(super) range: Range<u32>,
    pub(super) pieces: Vec<Piece>,
}

/// One place where a rewrite applies.
pub(super) struct Site {
    /// The top-level statement it is in.
    pub(super) statement: usize,
    /// How many statements after that one it writes in too.
    pub(super) more: usize,
    pub(super) edits: Vec<Edit>,
}

fn text(text: &str) -> Piece {
    Piece::Text(text.to_owned())
}

/// A place where the source writes the type expected.
struct Place {
    statement: usize,
    /// Whether it is the value of a top-level definition, which is
    /// closed.
    top: bool,
    /// Whether no other statement of the program names the definition
    /// it is in, nor the table of instances fills a slot with it, so
    /// that nothing asks what the definition computes to.
    leaf: bool,
    /// Whether it is the body of the function a top-level definition
    /// is.
    outer: bool,
    /// Whether the stated type is a name the file declares in the
    /// program: a field of it in a tuple is held, so what is given for
    /// it runs. Not in the body of a tracked function, which holds a
    /// `free` field of a value at `ghost`, so what is given for it is not
    /// counted (`language/theory.md`, Three kinds of function).
    held: bool,
    /// Whether the stated type reads the same wherever a type stands.
    plain: bool,
    /// Whether the stated type is a function type: the value names a
    /// function, which may be an action.
    function_typed: bool,
    /// Whether it is the body of a function, which must stay a block.
    body: bool,
    /// The type as written, where it can be written again as a type: not
    /// one under a mark, and not a result that gives a parameter back.
    stated: Option<Range<u32>>,
    value: Range<u32>,
    /// The kind of the value.
    kind: NodeKind,
}

/// Whether a stated type can be written again where a type stands: a
/// `_` written again is another unknown, and `...` stands only in the
/// whole type of an `external`.
fn written_again(statement: Statement<'_>, stated: luminus_syntax::Node) -> bool {
    let hole = statement.tokens(stated).any(|token| {
        matches!(
            statement.token_kind(token),
            luminus_syntax::TokenKind::Underscore | luminus_syntax::TokenKind::Ellipsis
        )
    });
    if hole {
        return false;
    }
    match statement.kind(stated) {
        NodeKind::Marked => false,
        NodeKind::Binders => statement
            .children(stated)
            .all(|binder| matches!(statement.binder(binder), BinderForm::Binder { .. })),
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
        | NodeKind::Operand
        | NodeKind::Call
        | NodeKind::Field
        | NodeKind::Dereference
        | NodeKind::Pointer
        | NodeKind::Break
        | NodeKind::Index
        | NodeKind::UnnamedConstructor
        | NodeKind::Entry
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
        | NodeKind::As => true,
    }
}

/// The places of a file, in the order of the source.
fn places(tree: &SyntaxTree, named_elsewhere: &dyn Fn(&str) -> bool) -> Vec<Place> {
    let mut places = Vec::new();
    let statements: Vec<_> = tree.statements().collect();
    let in_program = in_program(tree);
    // The compiler's readers of a mark and of a start read the reduced
    // form: a written node is the first reduced node made from it.
    let reduced = luminus_abstract_syntax::ReducedFile::parse(tree.text().to_owned())
        .expect("the text parsed once");
    for (index, statement) in tree.statements().enumerate() {
        let reduced_statement = reduced.statement(index);
        let origin = reduced_statement.origin();
        let mut made = vec![None; statement.node_count()];
        for node in
            (0..reduced_statement.node_count()).map(luminus_abstract_syntax::Node::from_index)
        {
            made[origin.written_node(node).index()].get_or_insert(node);
        }
        // A block that only groups gives no node: its value stands for it.
        let as_reduced = |mut node: luminus_syntax::Node| loop {
            match made[node.index()] {
                Some(reduced) => break reduced,
                None => {
                    node = statement
                        .children(node)
                        .next()
                        .expect("a written node that gives no node is a group of its value");
                }
            }
        };
        let tracked = tracked_bodies(statement);
        let top_value = match statement.statement(statement.root()) {
            StatementForm::Definition { value, .. } => Some(value),
            StatementForm::Declaration { .. }
            | StatementForm::External { .. }
            | StatementForm::Binding { .. }
            | StatementForm::Write { .. }
            | StatementForm::Expression(_)
            | StatementForm::Error => None,
        };
        // The table of instances names an `#[instance]` wherever it
        // fills the slot, a mention the syntax does not show
        // (`language/tokens.md`, From where an instance counts), and a
        // key it fills is computed there (`language/values.md`, Keys).
        let leaf = name_of(statement).is_some_and(|name| {
            !has_attribute(statement, "instance")
                && !named_elsewhere(name)
                && statements.iter().enumerate().all(|(other, statement)| {
                    other == index || !mentions(*statement, &(0..u32::MAX), name)
                })
        });
        for node in (0..statement.node_count()).map(luminus_syntax::Node::from_index) {
            let (stated, value, body) = match statement.kind(node) {
                NodeKind::Definition => match statement.statement(node) {
                    StatementForm::Definition {
                        declared_type: Some(stated),
                        value,
                        ..
                    } => (stated, value, false),
                    StatementForm::Definition { .. }
                    | StatementForm::Declaration { .. }
                    | StatementForm::External { .. }
                    | StatementForm::Binding { .. }
                    | StatementForm::Write { .. }
                    | StatementForm::Expression(_)
                    | StatementForm::Error => continue,
                },
                NodeKind::Function => match statement.expression(node) {
                    Expression::Function {
                        result: Some(result),
                        body: Some(body),
                        ..
                    } => (result, body, true),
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
                    | Expression::Function { .. }
                    | Expression::Lambda { .. }
                    | Expression::Match { .. }
                    | Expression::Loop { .. }
                    | Expression::Operation { .. }
                    | Expression::Error => continue,
                },
                NodeKind::Error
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
                | NodeKind::Block
                | NodeKind::Type
                | NodeKind::ConstructorDeclaration
                | NodeKind::Lambda
                | NodeKind::Match
                | NodeKind::Branch
                | NodeKind::Loop
                | NodeKind::Product
                | NodeKind::Sum
                | NodeKind::Comparison
                | NodeKind::Alternatives
                | NodeKind::As => continue,
            };
            // A `type`, marked or not, is named only as the whole value
            // of a definition: under a wrapper it is one that nothing
            // binds.
            let under = luminus_names::marks::marking(reduced_statement, as_reduced(value))
                .operand(as_reduced(value));
            if reduced_statement.kind(under) == luminus_abstract_syntax::NodeKind::Type {
                continue;
            }
            // A start is a form of the binding, not a value: its
            // `.Uninitialized` entry stands only where it is the whole
            // value of a local with its type written, and elsewhere is
            // LUS2024 (`language/memory.md`, A local with an address).
            if !body && luminus_checker::is_start(reduced_statement, as_reduced(value)) {
                continue;
            }
            let top = node.index() == 0;
            // A function written as a field of a record, in the value of
            // a top-level definition, is a definition of its own: under
            // a wrapper it is a function of the value.
            // And a definition that is a function is one by its value:
            // `self` names it there, and its calls go down by its
            // binders.
            if top && (holds_function(statement, value) || is_function(statement, value)) {
                continue;
            }
            places.push(Place {
                statement: index,
                top,
                leaf,
                plain: !reads_what_is_expected(tree, statement, stated),
                function_typed: function_type(tree, statement, stated),
                outer: body && top_value == Some(node),
                held: in_program.contains(&source(tree, &statement.node_bytes(stated)))
                    && !tracked.iter().any(|body| {
                        let value = statement.node_bytes(value);
                        body.start <= value.start && value.end <= body.end
                    }),
                body,
                stated: written_again(statement, stated).then(|| statement.node_bytes(stated)),
                value: statement.node_bytes(value),
                kind: statement.kind(value),
            });
        }
    }
    places
}

/// The nodes of a statement that stand in a range of its bytes.
fn nodes_in<'tree>(
    statement: Statement<'tree>,
    bytes: Range<u32>,
) -> impl Iterator<Item = luminus_syntax::Node> + 'tree {
    (0..statement.node_count())
        .map(luminus_syntax::Node::from_index)
        .filter(move |node| {
            let inner = statement.node_bytes(*node);
            inner.start >= bytes.start && inner.end <= bytes.end
        })
}

/// Whether a function with a body or a lambda stands inside a value
/// that is neither.
fn holds_function(statement: Statement<'_>, value: luminus_syntax::Node) -> bool {
    nodes_in(statement, statement.node_bytes(value))
        .filter(|node| *node != value)
        .any(|node| match statement.expression(node) {
            Expression::Function { body, .. } => body.is_some(),
            Expression::Lambda { .. } => true,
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
            | Expression::Match { .. }
            | Expression::Loop { .. }
            | Expression::Operation { .. }
            | Expression::Error => false,
        })
}

/// Whether a value is a function written with its body, under a mark or
/// not.
fn is_function(statement: Statement<'_>, value: luminus_syntax::Node) -> bool {
    let form = match statement.expression(value) {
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
        | Expression::Error => value,
    };
    matches!(
        statement.expression(form),
        Expression::Function { body: Some(_), .. } | Expression::Lambda { .. }
    )
}

/// Whether a stated type is a function type: written so, or the name of a
/// definition of the file whose value is one, or a block whose value is
/// one, through names that name names and blocks, at most once for each
/// statement of the file.
fn function_type(
    tree: &SyntaxTree,
    statement: Statement<'_>,
    stated: luminus_syntax::Node,
) -> bool {
    let form =
        |statement: Statement<'_>, node: luminus_syntax::Node| match statement.expression(node) {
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
    let (mut statement, mut node) = (statement, form(statement, stated));
    for _ in 0..=tree.statements().count() {
        let name = match statement.expression(node) {
            Expression::Function { body: None, .. } => return true,
            Expression::Name(name) => statement.token_text(name),
            // A block is its value, or what a binding of it gives the
            // name its value is.
            Expression::Block {
                items,
                has_value: true,
            } => {
                let items: Vec<luminus_syntax::Node> = items.collect();
                let Some((&value, statements)) = items.split_last() else {
                    return false;
                };
                let bound = match statement.expression(value) {
                    Expression::Name(name) => {
                        let name = statement.token_text(name);
                        statements
                            .iter()
                            .rev()
                            .find_map(|&item| match statement.statement(item) {
                                StatementForm::Binding { pattern, value, .. }
                                    if matches!(
                                        statement.pattern(pattern),
                                        luminus_syntax::Pattern::Name(token)
                                            if statement.token_text(token) == name
                                    ) =>
                                {
                                    Some(value)
                                }
                                StatementForm::Definition { .. }
                                | StatementForm::Declaration { .. }
                                | StatementForm::External { .. }
                                | StatementForm::Binding { .. }
                                | StatementForm::Write { .. }
                                | StatementForm::Expression(_)
                                | StatementForm::Error => None,
                            })
                    }
                    Expression::Number(_)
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
                    | Expression::Function { .. }
                    | Expression::Lambda { .. }
                    | Expression::Match { .. }
                    | Expression::Loop { .. }
                    | Expression::Operation { .. }
                    | Expression::Error => None,
                };
                node = form(statement, bound.unwrap_or(value));
                continue;
            }
            Expression::Number(_)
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
            | Expression::Function { .. }
            | Expression::Lambda { .. }
            | Expression::Match { .. }
            | Expression::Loop { .. }
            | Expression::Operation { .. }
            | Expression::Error => return false,
        };
        let Some((other, value)) =
            tree.statements()
                .find_map(|other| match other.statement(other.root()) {
                    StatementForm::Definition { value, .. } if name_of(other) == Some(name) => {
                        Some((other, value))
                    }
                    StatementForm::Definition { .. }
                    | StatementForm::Declaration { .. }
                    | StatementForm::External { .. }
                    | StatementForm::Binding { .. }
                    | StatementForm::Write { .. }
                    | StatementForm::Expression(_)
                    | StatementForm::Error => None,
                })
        else {
            return false;
        };
        (statement, node) = (other, form(other, value));
    }
    false
}

/// The bytes of each tracked function a statement writes.
fn tracked_bodies(statement: Statement<'_>) -> Vec<Range<u32>> {
    (0..statement.node_count())
        .map(luminus_syntax::Node::from_index)
        .filter_map(|node| match statement.expression(node) {
            Expression::Marked {
                mark: Some(Mark::Tracked),
                operand,
                ..
            } if statement.kind(operand) == NodeKind::Function => {
                Some(statement.node_bytes(operand))
            }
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
            | Expression::Function { .. }
            | Expression::Lambda { .. }
            | Expression::Match { .. }
            | Expression::Loop { .. }
            | Expression::Operation { .. }
            | Expression::Error => None,
        })
        .collect()
}

/// The names a file declares of a class in the program: a `type` or an
/// `external` type marked `free`, `linear` or `tracked`.
fn in_program(tree: &SyntaxTree) -> Vec<&str> {
    let mut names = Vec::new();
    for statement in tree.statements() {
        let marked = match statement.statement(statement.root()) {
            StatementForm::Definition { value, .. } => value,
            StatementForm::External { declared_type, .. } => declared_type,
            StatementForm::Declaration { .. }
            | StatementForm::Binding { .. }
            | StatementForm::Write { .. }
            | StatementForm::Expression(_)
            | StatementForm::Error => continue,
        };
        if let Expression::Marked {
            mark: Some(Mark::Free | Mark::Linear | Mark::Tracked),
            ..
        } = statement.expression(marked)
        {
            names.extend(name_of(statement));
        }
    }
    names
}

impl Place {
    /// Whether the value may come to wait and the program mean the
    /// same: it is in a function, since nothing runs at the top level,
    /// and of a definition no other statement names, since a definition
    /// that waits no longer computes where a type calls it.
    fn waits(&self) -> Option<()> {
        (self.outer && self.leaf).then_some(())
    }

    /// Whether the value may be an entry of a tuple and the program
    /// mean the same: nothing runs at the top level, and elsewhere an
    /// entry for a field that is not held is erased, so a call that
    /// runs is refused in it and a value used once is not used.
    fn enters(&self) -> Option<()> {
        (self.top || self.held).then_some(())
    }

    /// The value as a block.
    fn block(&self) -> Vec<Piece> {
        if self.body {
            vec![Piece::Source(self.value.clone())]
        } else {
            vec![text("{ "), Piece::Source(self.value.clone()), text(" }")]
        }
    }

    /// The site that puts `pieces` where the value stands, in braces
    /// where the value is a body.
    fn site(&self, mut pieces: Vec<Piece>) -> Site {
        if self.body {
            pieces.insert(0, text("{ "));
            pieces.push(text(" }"));
        }
        Site {
            statement: self.statement,
            more: 0,
            edits: vec![Edit {
                range: self.value.clone(),
                pieces,
            }],
        }
    }

    /// The site made of the texts and, between them, the value: as a
    /// block where `blocks`, and as it stands otherwise.
    fn around(&self, texts: &[&str], blocks: bool) -> Site {
        let mut pieces = Vec::new();
        for (index, part) in texts.iter().enumerate() {
            if index > 0 {
                if blocks {
                    pieces.extend(self.block());
                } else {
                    pieces.push(Piece::Source(self.value.clone()));
                }
            }
            pieces.push(text(part));
        }
        self.site(pieces)
    }

    /// The same, with the stated type between two of the texts where a
    /// text is `None`.
    fn typed(&self, parts: &[Option<&str>]) -> Option<Site> {
        let stated = self.stated.clone()?;
        let mut pieces = Vec::new();
        let mut value = false;
        for part in parts {
            match part {
                Some(part) => {
                    if value {
                        pieces.push(Piece::Source(self.value.clone()));
                    }
                    pieces.push(text(part));
                    value = true;
                }
                None => {
                    pieces.push(Piece::Source(stated.clone()));
                    value = false;
                }
            }
        }
        Some(self.site(pieces))
    }
}

/// The sites of a rewrite in a file, in the order of the source. `roots`
/// are the names of the roots of the run, the library's among them.
pub(super) fn sites(
    rewrite: Rewrite,
    tree: &SyntaxTree,
    roots: &[&str],
    prelude: bool,
    named_elsewhere: &dyn Fn(&str) -> bool,
    equality: Option<&Equality>,
) -> Vec<Site> {
    // A site reads the names the rewrite declares; where the file
    // declares one itself, a statement before that declaration cannot
    // read it, and holds no site.
    let declared_at = rewrite
        .declarations(equality)
        .iter()
        .filter_map(|(name, _)| {
            tree.statements()
                .position(|statement| name_of(statement) == Some(*name))
        })
        .max();
    let mut found = sites_anywhere(rewrite, tree, roots, prelude, named_elsewhere, equality);
    if let Some(declared_at) = declared_at {
        found.retain(|site| site.statement > declared_at);
    }
    found
}

/// The sites of a rewrite in a file, wherever they are.
fn sites_anywhere(
    rewrite: Rewrite,
    tree: &SyntaxTree,
    roots: &[&str],
    prelude: bool,
    named_elsewhere: &dyn Fn(&str) -> bool,
    equality: Option<&Equality>,
) -> Vec<Site> {
    let places = places(tree, named_elsewhere);
    let each = |site: &dyn Fn(&Place) -> Option<Site>| places.iter().filter_map(site).collect();
    match rewrite {
        Rewrite::UnderMatch => {
            each(&|place| Some(place.around(&["match Meeting.Here { .Here ", " }"], true)))
        }
        Rewrite::UnderWaitingMatch => each(&|place| {
            place.waits()?;
            Some(place.around(&["match meeting_where() { .Here ", " .There ", " }"], true))
        }),
        Rewrite::UnderDefault => each(&|place| {
            place.waits()?;
            Some(place.around(&["match meeting_where() { .Here ", " _ ", " }"], true))
        }),
        Rewrite::UnderOrPattern => each(&|place| {
            place.waits()?;
            Some(place.around(&["match meeting_where() { .Here | .There ", " }"], true))
        }),
        Rewrite::UnderProof => each(&|place| {
            place.waits()?;
            let opened = format!("match {PROOF}(.Here) {{ .{} ", equality?.constructor);
            Some(place.around(&[&opened, " }"], true))
        }),
        Rewrite::BindingWithElse => each(&|place| {
            place.waits()?;
            let mut pieces = vec![text("{ .Here = meeting_where() else { .There ")];
            pieces.extend(place.block());
            pieces.push(text(" }; "));
            pieces.push(Piece::Source(place.value.clone()));
            pieces.push(text(" }"));
            Some(place.site(pieces))
        }),
        Rewrite::AsConstant => each(&|place| {
            // Before a type `constant` is the type of the values the
            // checker computes, which stands only at the head of a
            // binder: the value is of a type the file declares in the
            // program, and so no type.
            (place.top && place.held).then_some(())?;
            Some(place.around(&["constant ", ""], true))
        }),
        Rewrite::BoundLocal => each(&|place| {
            place.typed(&[Some("{ meeting: "), None, Some(" = "), Some("; meeting }")])
        }),
        Rewrite::TupleField => each(&|place| {
            place.enters()?;
            place.typed(&[
                Some("{ meeting_pair: (meeting: "),
                None,
                Some(") = (meeting = "),
                Some("); meeting_pair.meeting }"),
            ])
        }),
        Rewrite::ThroughLoop => each(&|place| {
            place.waits()?;
            place.typed(&[
                Some("{ meeting: "),
                None,
                Some(" = loop meeting_loop { meeting_loop.break("),
                Some(") }; meeting }"),
            ])
        }),
        Rewrite::TuplePattern => each(&|place| {
            place.enters()?;
            place.typed(&[
                Some("{ meeting_pair: (meeting: "),
                None,
                Some(") = (meeting = "),
                Some("); (meeting) = meeting_pair; meeting }"),
            ])
        }),
        // A function that runs captures erased variables only, so one is
        // written only where the value is closed.
        // And its result is no type read by what is expected of it.
        // And the value is of no function type: a value of one names a
        // function, and one that names an action where it runs makes the
        // function around it an action, whose call where nothing runs is
        // LUS4021, where the name alone at the top runs nothing
        // (`language/theory.md`, rule 6 of Rules).
        Rewrite::CalledFunction => each(&|place| {
            (place.top && place.plain && !place.function_typed).then_some(())?;
            place.typed(&[
                // A type that is a function type would take the block
                // after it for its body.
                Some("{ meeting = function () -> { "),
                None,
                Some(" } { "),
                Some(" }; meeting() }"),
            ])
        }),
        Rewrite::NumeralAsSuccessors => {
            if !prelude || defines(tree, "Natural") {
                return Vec::new();
            }
            each(&|place| {
                let stated = place.stated.clone()?;
                let written = &tree.text()[place.value.start as usize..place.value.end as usize];
                let count: usize = written.parse().ok().filter(|count| *count <= 16)?;
                (place.kind == NodeKind::Number && source(tree, &stated) == "Natural")
                    .then_some(())?;
                let successors =
                    format!("{}.Zero{}", ".Successor(".repeat(count), ")".repeat(count));
                Some(place.site(vec![Piece::Text(successors)]))
            })
        }
        Rewrite::SuccessorsAsNumeral => {
            if !prelude || defines(tree, "Natural") {
                return Vec::new();
            }
            each(&|place| {
                let stated = place.stated.clone()?;
                (source(tree, &stated) == "Natural").then_some(())?;
                let mut written: String = source(tree, &place.value)
                    .chars()
                    .filter(|character| !character.is_whitespace())
                    .collect();
                let mut count = 0;
                while let Some(inner) = written
                    .strip_prefix(".Successor(")
                    .and_then(|rest| rest.strip_suffix(')'))
                {
                    written = inner.to_owned();
                    count += 1;
                }
                (written == ".Zero").then_some(())?;
                Some(place.site(vec![Piece::Text(count.to_string())]))
            })
        }
        Rewrite::RowsBehindName => rows_behind_name(tree),
        Rewrite::TypeBoundLocal => stated_types(tree, |_, stated, _| {
            vec![Edit {
                range: stated.clone(),
                pieces: vec![
                    text("{ meeting = "),
                    Piece::Source(stated),
                    text("; meeting }"),
                ],
            }]
        }),
        Rewrite::TypeNamed => stated_types(tree, |name, stated, start| {
            // A forward declaration and its definition share a name, so
            // the place of the statement tells their types apart.
            let named = format!("meeting_type_{name}_{start}");
            vec![
                Edit {
                    range: start..start,
                    pieces: vec![
                        Piece::Text(format!("{named} = ")),
                        Piece::Source(stated.clone()),
                        text(";\n"),
                    ],
                },
                Edit {
                    range: stated,
                    pieces: vec![Piece::Text(named)],
                },
            ]
        }),
        Rewrite::DeclaredAhead => declared_ahead(tree),
        Rewrite::DeclaredTogether => declared_together(tree),
        Rewrite::AnotherModule => another_module(tree),
        Rewrite::OrderAsFunction => {
            if !prelude || defines(tree, "Less") || defines(tree, "LessOrEqual") {
                return Vec::new();
            }
            orders_as_functions(tree)
        }
        Rewrite::ReduceBindingPattern => reductions::bindings(tree, roots, false, false),
        Rewrite::ReduceBindingElse => reductions::bindings(tree, roots, true, false),
        Rewrite::ReduceBindingName => reductions::bindings(tree, roots, false, true),
        Rewrite::ReduceSelfValue => reductions::self_values(tree),
        Rewrite::ReduceSelfType => reductions::self_types(tree),
        Rewrite::ReduceAlternatives => reductions::alternatives(tree),
        Rewrite::ReduceNestedPattern => reductions::nested(tree),
        Rewrite::ReduceAsPattern => reductions::as_patterns(tree),
        Rewrite::ReduceHolePattern => reductions::holes(tree),
        Rewrite::ReduceDereferenceStep => reductions::dereferences(tree),
        Rewrite::ReduceWrite => reductions::writes(tree),
        Rewrite::ReduceTypedConstructor => each(&|place| {
            // The type before the dot is a name, or a former applied, or a
            // path of a module to one.
            let stated = place.stated.clone()?;
            place.plain.then_some(())?;
            let (statement, stated_node) = node_at(tree, place.statement, &stated)?;
            let stated_form = match statement.kind(stated_node) {
                NodeKind::Name => true,
                NodeKind::Operand => statement.children(stated_node).skip(1).all(|postfix| {
                    matches!(
                        statement.postfix(postfix),
                        luminus_syntax::Postfix::Call(_) | luminus_syntax::Postfix::Field(_)
                    )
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
                | NodeKind::Hole
                | NodeKind::Sort
                | NodeKind::SelfValue
                | NodeKind::SelfType
                | NodeKind::Constructor
                | NodeKind::Marked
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
                | NodeKind::As => false,
            };
            stated_form.then_some(())?;
            let (statement, value) = node_at(tree, place.statement, &place.value)?;
            let constructor = match statement.expression(value) {
                Expression::Constructor { .. } | Expression::UnnamedConstructor { .. } => true,
                Expression::Operand { primary, postfixes } => {
                    statement.kind(primary) == NodeKind::Constructor
                        && postfixes.into_iter().count() == 1
                        && statement.kind(value) == NodeKind::Operand
                }
                Expression::Name(_)
                | Expression::Number(_)
                | Expression::Float(_)
                | Expression::String(_)
                | Expression::Hole
                | Expression::Sort
                | Expression::SelfValue
                | Expression::SelfType
                | Expression::Marked { .. }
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
                | Expression::Error => false,
            };
            constructor.then_some(())?;
            Some(place.site(vec![
                Piece::Source(stated),
                Piece::Source(place.value.clone()),
            ]))
        }),
        Rewrite::ReduceList => {
            if !prelude || defines(tree, "List") || defines(tree, "replicate") {
                return Vec::new();
            }
            each(&|place| {
                let stated = place.stated.clone()?;
                let written = source(tree, &stated);
                (written == "List" || written.starts_with("List(")).then_some(())?;
                let (statement, value) = node_at(tree, place.statement, &place.value)?;
                let pieces = match statement.expression(value) {
                    Expression::List { items } => {
                        let items: Vec<_> = items.collect();
                        let mut pieces = Vec::new();
                        for item in &items {
                            pieces.push(text("List.Prepend("));
                            pieces.push(Piece::Source(statement.node_bytes(*item)));
                            pieces.push(text(", "));
                        }
                        pieces.push(text("List.Nil"));
                        pieces.push(Piece::Text(")".repeat(items.len())));
                        pieces
                    }
                    Expression::Array { item, count } => vec![
                        text("replicate(count = "),
                        Piece::Source(statement.node_bytes(count)),
                        text(", item = "),
                        Piece::Source(statement.node_bytes(item)),
                        text(")"),
                    ],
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
                    | Expression::Block { .. }
                    | Expression::Type { .. }
                    | Expression::Function { .. }
                    | Expression::Lambda { .. }
                    | Expression::Match { .. }
                    | Expression::Loop { .. }
                    | Expression::Operation { .. }
                    | Expression::Error => return None,
                };
                Some(place.site(pieces))
            })
        }
    }
}

/// A site at each comparison of order that is the type of a binder: the
/// call of the function of its operation on its operands, `>` and `>=`
/// with the two swapped.
fn orders_as_functions(tree: &SyntaxTree) -> Vec<Site> {
    let mut sites = Vec::new();
    for (index, statement) in tree.statements().enumerate() {
        for node in (0..statement.node_count()).map(luminus_syntax::Node::from_index) {
            if statement.kind(node) != NodeKind::Binder {
                continue;
            }
            let BinderForm::Binder { declared_type, .. } = statement.binder(node) else {
                continue;
            };
            let Expression::Operation {
                level: luminus_syntax::Level::Comparison,
                operands,
            } = statement.expression(declared_type)
            else {
                continue;
            };
            let operands: Vec<_> = operands.collect();
            let [(None, left), (Some(operator), right)] = operands[..] else {
                continue;
            };
            let (function, left, right) = match operator {
                luminus_syntax::TokenKind::Less => ("Less", left, right),
                luminus_syntax::TokenKind::LessEqual => ("LessOrEqual", left, right),
                luminus_syntax::TokenKind::Greater => ("Less", right, left),
                luminus_syntax::TokenKind::GreaterEqual => ("LessOrEqual", right, left),
                luminus_syntax::TokenKind::LeftParenthesis
                | luminus_syntax::TokenKind::RightParenthesis
                | luminus_syntax::TokenKind::LeftBrace
                | luminus_syntax::TokenKind::RightBrace
                | luminus_syntax::TokenKind::LeftBracket
                | luminus_syntax::TokenKind::RightBracket
                | luminus_syntax::TokenKind::Comma
                | luminus_syntax::TokenKind::Colon
                | luminus_syntax::TokenKind::Semicolon
                | luminus_syntax::TokenKind::Dot
                | luminus_syntax::TokenKind::Ellipsis
                | luminus_syntax::TokenKind::Equal
                | luminus_syntax::TokenKind::EqualEqual
                | luminus_syntax::TokenKind::NotEqual
                | luminus_syntax::TokenKind::Arrow
                | luminus_syntax::TokenKind::FatArrow
                | luminus_syntax::TokenKind::Star
                | luminus_syntax::TokenKind::Slash
                | luminus_syntax::TokenKind::Percent
                | luminus_syntax::TokenKind::Plus
                | luminus_syntax::TokenKind::Minus
                | luminus_syntax::TokenKind::Bar
                | luminus_syntax::TokenKind::Hash
                | luminus_syntax::TokenKind::Underscore
                | luminus_syntax::TokenKind::Sort
                | luminus_syntax::TokenKind::Type
                | luminus_syntax::TokenKind::Function
                | luminus_syntax::TokenKind::Match
                | luminus_syntax::TokenKind::As
                | luminus_syntax::TokenKind::Else
                | luminus_syntax::TokenKind::Loop
                | luminus_syntax::TokenKind::Break
                | luminus_syntax::TokenKind::Unbounded
                | luminus_syntax::TokenKind::Public
                | luminus_syntax::TokenKind::External
                | luminus_syntax::TokenKind::SelfValue
                | luminus_syntax::TokenKind::SelfType
                | luminus_syntax::TokenKind::Constant
                | luminus_syntax::TokenKind::Free
                | luminus_syntax::TokenKind::Linear
                | luminus_syntax::TokenKind::Ghost
                | luminus_syntax::TokenKind::Tracked
                | luminus_syntax::TokenKind::Proposition
                | luminus_syntax::TokenKind::Pointer
                | luminus_syntax::TokenKind::Mutable
                | luminus_syntax::TokenKind::Dereference
                | luminus_syntax::TokenKind::Name
                | luminus_syntax::TokenKind::Number
                | luminus_syntax::TokenKind::Float
                | luminus_syntax::TokenKind::String
                | luminus_syntax::TokenKind::UnclosedString
                | luminus_syntax::TokenKind::Unknown
                | luminus_syntax::TokenKind::End => continue,
            };
            sites.push(Site {
                statement: index,
                more: 0,
                edits: vec![Edit {
                    range: statement.node_bytes(declared_type),
                    pieces: vec![
                        Piece::Text(format!("{function}(")),
                        Piece::Source(statement.node_bytes(left)),
                        text(", "),
                        Piece::Source(statement.node_bytes(right)),
                        text(")"),
                    ],
                }],
            });
        }
    }
    sites
}

/// The statement of a file, by its place, and its node of exactly these
/// bytes.
fn node_at<'tree>(
    tree: &'tree SyntaxTree,
    index: usize,
    bytes: &Range<u32>,
) -> Option<(Statement<'tree>, luminus_syntax::Node)> {
    let statement = tree.statements().nth(index)?;
    let node =
        nodes_in(statement, bytes.clone()).find(|node| statement.node_bytes(*node) == *bytes)?;
    Some((statement, node))
}

fn source<'tree>(tree: &'tree SyntaxTree, range: &Range<u32>) -> &'tree str {
    &tree.text()[range.start as usize..range.end as usize]
}

/// The name a top-level statement defines or declares.
pub(super) fn name_of<'tree>(statement: Statement<'tree>) -> Option<&'tree str> {
    match statement.statement(statement.root()) {
        StatementForm::Definition { name, .. }
        | StatementForm::Declaration { name, .. }
        | StatementForm::External { name, .. } => Some(statement.token_text(name)),
        StatementForm::Binding { .. }
        | StatementForm::Write { .. }
        | StatementForm::Expression(_)
        | StatementForm::Error => None,
    }
}

/// Whether a file defines a name at its top level, or takes it from a
/// module there.
fn defines(tree: &SyntaxTree, name: &str) -> bool {
    tree.statements().any(|statement| match name_of(statement) {
        Some(defined) => defined == name,
        None => mentions(statement, &(0..u32::MAX), name),
    })
}

/// A site at each `match` of two rows or more whose first row names a
/// constructor: the rows after the first go behind a row that names the
/// scrutinee.
fn rows_behind_name(tree: &SyntaxTree) -> Vec<Site> {
    let mut sites = Vec::new();
    for (index, statement) in tree.statements().enumerate() {
        for node in (0..statement.node_count()).map(luminus_syntax::Node::from_index) {
            let Expression::Match { branches, .. } = statement.expression(node) else {
                continue;
            };
            if statement.kind(node) != NodeKind::Match {
                continue;
            }
            let rows: Vec<_> = branches.collect();
            let [first, second, ..] = rows[..] else {
                continue;
            };
            let names_constructor = statement.branch(first).is_some_and(|branch| {
                matches!(
                    statement.pattern(branch.pattern),
                    Pattern::Constructor { .. } | Pattern::UnnamedConstructor { .. }
                )
            });
            if !names_constructor {
                continue;
            }
            let last = rows[rows.len() - 1];
            let all = statement.node_bytes(first).start..statement.node_bytes(last).end;
            sites.push(Site {
                statement: index,
                more: 0,
                edits: vec![Edit {
                    range: statement.node_bytes(second).start..all.end,
                    pieces: vec![
                        text("meeting_other { match meeting_other { "),
                        Piece::Source(all),
                        text(" } }"),
                    ],
                }],
            });
        }
    }
    sites
}

/// Whether a stated type is read by what is expected where it stands,
/// or by how it is written: a comparison, which is a proposition where a
/// sort is expected; a former given fewer entries than it has
/// parameters, or none and written bare, which is some value of the type
/// there or the type at the defaults of its parameters, and the former
/// itself where no type is expected; and the statement of a rule of
/// computation or of a goal, which is one by its `Computes` or its
/// `Gives` as written (`luminus_rules_block_in_work`, `rules_in_force.rs`, `stated`).
fn reads_what_is_expected(
    tree: &SyntaxTree,
    statement: Statement<'_>,
    stated: luminus_syntax::Node,
) -> bool {
    let bytes = statement.node_bytes(stated);
    if states_a_rule(statement, &bytes) {
        return true;
    }
    let parameters = |name: &str| {
        tree.statements().find_map(|former| {
            let StatementForm::Definition { value, .. } = former.statement(former.root()) else {
                return None;
            };
            let value = match former.expression(value) {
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
                | Expression::Error => value,
            };
            match former.expression(value) {
                Expression::Type {
                    parameters: Some(parameters),
                    ..
                } if name_of(former) == Some(name) => Some(parameters.count()),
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
                | Expression::Function { .. }
                | Expression::Lambda { .. }
                | Expression::Match { .. }
                | Expression::Loop { .. }
                | Expression::Operation { .. }
                | Expression::Error => None,
            }
        })
    };
    // A bare name bound from a module may be such a former: what it is
    // is read in the other file, so it is not written again.
    if let Expression::Name(name) = statement.expression(stated)
        && (parameters(statement.token_text(name)).is_some()
            || imported(tree, statement.token_text(name)))
    {
        return true;
    }
    nodes_in(statement, bytes).any(|node| match statement.expression(node) {
        Expression::Operation {
            level: luminus_syntax::Level::Comparison,
            ..
        } => true,
        Expression::Operand {
            primary,
            mut postfixes,
        } => {
            let Expression::Name(name) = statement.expression(primary) else {
                return false;
            };
            let entries = match postfixes.next().map(|postfix| statement.postfix(postfix)) {
                Some(luminus_syntax::Postfix::Call(entries)) => entries.count(),
                _ => return false,
            };
            parameters(statement.token_text(name)).is_some_and(|count| entries < count)
        }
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
        | Expression::Error => false,
    })
}

/// Whether a top-level pattern binds a name from a module.
fn imported(tree: &SyntaxTree, name: &str) -> bool {
    tree.statements().any(|statement| {
        let StatementForm::Binding { pattern, .. } = statement.statement(statement.root()) else {
            return false;
        };
        let luminus_syntax::Pattern::Tuple { fields } = statement.pattern(pattern) else {
            return false;
        };
        fields.into_iter().any(|field| {
            matches!(
                statement.pattern(statement.entry(field).value),
                luminus_syntax::Pattern::Name(bound) if statement.token_text(bound) == name
            )
        })
    })
}

/// A site at each top-level statement that states a type which can be
/// written again, given its name, the type and where the statement
/// starts.
fn stated_types(
    tree: &SyntaxTree,
    edits: impl Fn(&str, Range<u32>, u32) -> Vec<Edit>,
) -> Vec<Site> {
    let mut sites = Vec::new();
    for (index, statement) in tree.statements().enumerate() {
        let (name, stated) = match statement.statement(statement.root()) {
            StatementForm::Definition {
                name,
                declared_type: Some(stated),
                ..
            }
            | StatementForm::Declaration {
                name,
                declared_type: stated,
                ..
            }
            | StatementForm::External {
                name,
                declared_type: stated,
                ..
            } => (name, stated),
            StatementForm::Definition { .. }
            | StatementForm::Binding { .. }
            | StatementForm::Write { .. }
            | StatementForm::Expression(_)
            | StatementForm::Error => continue,
        };
        if !written_again(statement, stated)
            || reads_what_is_expected(tree, statement, stated)
            || mentions_declared_ahead(tree, statement, stated)
            || abstracts_a_name(tree, statement, stated)
        {
            continue;
        }
        sites.push(Site {
            statement: index,
            more: 0,
            edits: edits(
                statement.token_text(name),
                statement.node_bytes(stated),
                statement.node_bytes(statement.root()).start,
            ),
        });
    }
    sites
}

/// Whether the statement holds a `match` on a name of the top level that
/// its stated type mentions. Each branch reads the type expected with the
/// occurrences of that name, as written, read as its constructor
/// (`language/syntax.md`, Refinement): behind a name or a local of its
/// own the type mentions it nowhere, and a branch no value reaches is
/// checked at the type the name's value gives.
fn abstracts_a_name(
    tree: &SyntaxTree,
    statement: Statement<'_>,
    stated: luminus_syntax::Node,
) -> bool {
    let bytes = statement.node_bytes(stated);
    (0..statement.node_count())
        .map(luminus_syntax::Node::from_index)
        .any(|node| {
            let Some(Expression::Match { scrutinee, .. }) =
                (statement.kind(node) == NodeKind::Match).then(|| statement.expression(node))
            else {
                return false;
            };
            let Expression::Name(name) = statement.expression(scrutinee) else {
                return false;
            };
            let name = statement.token_text(name);
            defines(tree, name) && mentions(statement, &bytes, name)
        })
}

/// Whether a stated type mentions a name declared ahead, which may be of
/// the cycle of the member that states it. A call there of such a member
/// is read against the binders of the type as written, its function type
/// (`language/syntax.md`, Termination): behind a name the type is a
/// member of the cycle itself, and in a block it is no function type as
/// written, so the call passes no parameter.
fn mentions_declared_ahead(
    tree: &SyntaxTree,
    statement: Statement<'_>,
    stated: luminus_syntax::Node,
) -> bool {
    let bytes = statement.node_bytes(stated);
    tree.statements().any(|other| {
        matches!(
            other.statement(other.root()),
            StatementForm::Declaration { .. }
        ) && name_of(other).is_some_and(|name| mentions(statement, &bytes, name))
    })
}

/// A top-level definition that can be declared ahead: one that states
/// its type, or one whose value is a function that writes its result,
/// which is its type but for the body. It has no attribute but
/// `#[instance]`, which the declaration takes, so that the statements up
/// to the definition are its stretch (`language/tokens.md`, A stretch);
/// it is not `public`, and is not declared ahead already.
struct Declarable<'tree> {
    name: &'tree str,
    /// The type as the declaration writes it.
    stated: Range<u32>,
    /// The `: type` of the definition, which the declaration takes.
    written: Option<Range<u32>>,
    /// The definition from its start to its name: its attribute, which
    /// the declaration takes, where it has one.
    head: Range<u32>,
}

impl Declarable<'_> {
    /// The declaration.
    fn declaration(&self) -> Vec<Piece> {
        let attribute = if self.head.is_empty() {
            ""
        } else {
            "#[instance]\n"
        };
        vec![
            Piece::Text(format!("{attribute}{}: ", self.name)),
            Piece::Source(self.stated.clone()),
            text(";\n"),
        ]
    }

    /// The edit that leaves the definition with no type of its own.
    fn defined(&self) -> Option<Edit> {
        self.written.clone().map(|range| Edit {
            range,
            pieces: Vec::new(),
        })
    }

    /// The edit that leaves the definition with no attribute, where the
    /// declaration did not take its place.
    fn bare(&self) -> Option<Edit> {
        (!self.head.is_empty()).then(|| Edit {
            range: self.head.clone(),
            pieces: Vec::new(),
        })
    }
}

fn declarable<'tree>(
    tree: &'tree SyntaxTree,
    statement: Statement<'tree>,
) -> Option<Declarable<'tree>> {
    let StatementForm::Definition {
        attributes,
        public: false,
        name,
        declared_type,
        value,
    } = statement.statement(statement.root())
    else {
        return None;
    };
    // An instance alone: another attribute may not stand before a
    // declaration, or reads the definition's form.
    if !attributes
        .into_iter()
        .flatten()
        .all(|attribute| statement.token_text(statement.attribute(attribute).name) == "instance")
    {
        return None;
    }
    let declared = tree.statements().any(|other| {
        matches!(
            other.statement(other.root()),
            StatementForm::Declaration { .. }
        ) && name_of(other) == name_of(statement)
    });
    if declared {
        return None;
    }
    let (stated, written) = match declared_type {
        Some(stated) => {
            let bytes = statement.node_bytes(stated);
            let written = statement.token_bytes(name).end..bytes.end;
            (stated, Some((bytes, written)))
        }
        None => match statement.expression(value) {
            Expression::Function {
                result: Some(result),
                body: Some(_),
                ..
            } => (result, None),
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
            | Expression::Function { .. }
            | Expression::Lambda { .. }
            | Expression::Match { .. }
            | Expression::Loop { .. }
            | Expression::Operation { .. }
            | Expression::Error => return None,
        },
    };
    let header = statement.node_bytes(value).start..statement.node_bytes(stated).end;
    let hole = statement.tokens(statement.root()).any(|token| {
        let bytes = statement.token_bytes(token);
        bytes.end <= header.end
            && statement.token_kind(token) == luminus_syntax::TokenKind::Underscore
    });
    (!hole).then(|| Declarable {
        name: statement.token_text(name),
        stated: written.as_ref().map_or(header, |(bytes, _)| bytes.clone()),
        written: written.map(|(_, written)| written),
        head: statement.node_bytes(statement.root()).start..statement.token_bytes(name).start,
    })
}

fn declared_ahead(tree: &SyntaxTree) -> Vec<Site> {
    let mut sites = Vec::new();
    for (index, statement) in tree.statements().enumerate() {
        let Some(definition) = declarable(tree, statement) else {
            continue;
        };
        let mut edits = vec![Edit {
            range: definition.head.clone(),
            pieces: definition.declaration(),
        }];
        edits.extend(definition.defined());
        sites.push(Site {
            statement: index,
            more: 0,
            edits,
        });
    }
    sites
}

/// Whether a name is written in a range of a statement.
pub(super) fn mentions(statement: Statement<'_>, range: &Range<u32>, name: &str) -> bool {
    statement.tokens(statement.root()).any(|token| {
        let bytes = statement.token_bytes(token);
        bytes.start >= range.start && bytes.end <= range.end && statement.token_text(token) == name
    })
}

/// A site at each two definitions that follow one another, taken in
/// pairs that share none, where the type of the second does not mention
/// the first and the first does not mention the second: both are
/// declared, then both defined.
fn declared_together(tree: &SyntaxTree) -> Vec<Site> {
    let statements: Vec<_> = tree.statements().collect();
    let mut sites = Vec::new();
    let mut index = 0;
    while index + 1 < statements.len() {
        let pair = declarable(tree, statements[index]).zip(declarable(tree, statements[index + 1]));
        let Some((first, second)) = pair.filter(|(first, second)| {
            // A name declared hides what the name stood for before.
            first.name != second.name
                && !mentions(statements[index + 1], &second.stated, first.name)
                && !mentions(statements[index], &(0..u32::MAX), second.name)
        }) else {
            index += 1;
            continue;
        };
        let mut pieces = first.declaration();
        pieces.extend(second.declaration());
        let mut edits = vec![Edit {
            range: first.head.clone(),
            pieces,
        }];
        edits.extend(first.defined());
        edits.extend(second.bare());
        edits.extend(second.defined());
        sites.push(Site {
            statement: index,
            more: 1,
            edits,
        });
        index += 2;
    }
    sites
}

/// What `another_module` cuts a file into: the statement the second
/// module starts at, and the line that brings the names of the first
/// into it.
pub(super) struct Cut {
    pub(super) at: u32,
    pub(super) import: String,
}

/// The module the first statements of a file become, as the second
/// reads it.
pub(super) const FIRST_MODULE: &str = "meeting.first";

/// The cut of a site of `another_module`.
pub(super) fn cut_of(tree: &SyntaxTree, site: &Site) -> Cut {
    let statements: Vec<_> = tree.statements().collect();
    let mut names: Vec<&str> = Vec::new();
    for statement in &statements[..site.statement] {
        if let Some(name) = name_of(*statement)
            && !names.contains(&name)
        {
            names.push(name);
        }
    }
    let before = statements[site.statement - 1];
    Cut {
        at: before.node_bytes(before.root()).end,
        import: format!("({}) = {FIRST_MODULE};\n", names.join(", ")),
    }
}

/// Whether a statement of the top level is written with an attribute of
/// this name, a forward declaration among them.
fn has_attribute(statement: Statement<'_>, name: &str) -> bool {
    statement
        .attributes(statement.root())
        .into_iter()
        .flatten()
        .any(|attribute| statement.token_text(statement.attribute(attribute).name) == name)
}

/// Whether the bytes of a statement write a rule of computation or of a
/// goal: `Computes` or `Gives`, which a lemma states a rule by as its
/// type is written.
fn states_a_rule(statement: Statement<'_>, bytes: &Range<u32>) -> bool {
    mentions(statement, bytes, "Computes") || mentions(statement, bytes, "Gives")
}

/// One site, at the statement nearest the middle of the file where it
/// can be cut: no declaration is cut from its definition, and no
/// statement before the cut is said `public` twice. Its edits make every
/// name and every constructor before the cut `public`. A file with a
/// rule of computation is not cut, since the rules in force follow the
/// order of the blocks of a file, and one that takes names from a module
/// at its top level is a file of a program of several already.
fn another_module(tree: &SyntaxTree) -> Vec<Site> {
    let statements: Vec<_> = tree.statements().collect();
    // A rule of computation or of a goal is stated in the module of its
    // head, and an instance in the module of its trait or of its former:
    // moved to another module, either is refused there.
    let plain = statements.iter().all(|statement| {
        name_of(*statement).is_some()
            && !states_a_rule(*statement, &(0..u32::MAX))
            && !has_attribute(*statement, "instance")
    });
    if !plain || statements.len() < 2 {
        return Vec::new();
    }
    let declared_across = |cut: usize| {
        statements[..cut].iter().any(|declaration| {
            matches!(
                declaration.statement(declaration.root()),
                StatementForm::Declaration { .. }
            ) && statements[cut..]
                .iter()
                .any(|statement| name_of(*statement) == name_of(*declaration))
        })
    };
    let middle = statements.len() / 2;
    let Some(cut) = (0..statements.len())
        .flat_map(|step| [middle + step, middle.wrapping_sub(step)])
        .find(|cut| (1..statements.len()).contains(cut) && !declared_across(*cut))
    else {
        return Vec::new();
    };
    let mut edits = Vec::new();
    let mut said: Vec<&str> = Vec::new();
    for statement in &statements[..cut] {
        let public = |at: u32, edits: &mut Vec<Edit>| {
            edits.push(Edit {
                range: at..at,
                pieces: vec![text("public ")],
            });
        };
        let root = statement.root();
        let (already, name) = match statement.statement(root) {
            StatementForm::Definition { public, name, .. }
            | StatementForm::Declaration { public, name, .. } => (public, name),
            StatementForm::External { public, name, .. } => {
                // `public` stands before `external`.
                let external = luminus_syntax::Token::from_index(name.index() - 1);
                (public, external)
            }
            StatementForm::Binding { .. }
            | StatementForm::Write { .. }
            | StatementForm::Expression(_)
            | StatementForm::Error => continue,
        };
        let written = name_of(*statement).unwrap_or_default();
        if !already && !said.contains(&written) {
            public(statement.token_bytes(name).start, &mut edits);
        }
        said.push(written);
        // The constructors of the `type` the statement defines: one that
        // nothing binds belongs to no module, and `public` there is
        // LUS0005.
        let value = match statement.statement(statement.root()) {
            StatementForm::Definition { value, .. } => Some(value),
            StatementForm::Declaration { .. }
            | StatementForm::External { .. }
            | StatementForm::Binding { .. }
            | StatementForm::Write { .. }
            | StatementForm::Expression(_)
            | StatementForm::Error => None,
        };
        let value = value.map(|value| match statement.expression(value) {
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
            | Expression::Error => value,
        });
        if let Some(value) = value
            && let Expression::Type { constructors, .. } = statement.expression(value)
        {
            for node in constructors {
                if !statement.constructor(node).public {
                    public(statement.node_bytes(node).start, &mut edits);
                }
            }
        }
    }
    vec![Site {
        statement: cut,
        more: 0,
        edits,
    }]
}

/// Where a place of a rendered text comes from: a run of text kept as it
/// was, or text an edit wrote, which comes from where the edit stands.
#[derive(Clone, Copy)]
struct Segment {
    new: u32,
    old: u32,
    kept: bool,
}

/// The map from a rendered text back to the text it was rendered from.
/// O(edits) in space, and O(log edits) for a place.
#[derive(Default, Clone)]
pub(super) struct Moved {
    segments: Vec<Segment>,
}

impl Moved {
    /// A text that starts with `added` bytes, all from `at`, and goes on
    /// as the text it came from does at `at`.
    pub(super) fn after(added: u32, at: u32) -> Self {
        Self {
            segments: vec![
                Segment {
                    new: 0,
                    old: at,
                    kept: false,
                },
                Segment {
                    new: added,
                    old: at,
                    kept: true,
                },
            ],
        }
    }

    /// The place of the text before that a place of the rendered text
    /// comes from.
    pub(super) fn original(&self, place: u32) -> u32 {
        let after = self
            .segments
            .partition_point(|segment| segment.new <= place);
        let Some(segment) = after.checked_sub(1).map(|index| self.segments[index]) else {
            return place;
        };
        if segment.kept {
            segment.old + (place - segment.new)
        } else {
            segment.old
        }
    }
}

/// A text with sites applied.
pub(super) struct Rendered {
    pub(super) text: String,
    pub(super) moved: Moved,
}

struct Renderer<'run> {
    text: &'run str,
    /// The edits with the site each is of, by where they start, the
    /// widest first.
    edits: Vec<(usize, &'run Edit)>,
}

impl Renderer<'_> {
    /// Writes a range with the edits inside it, but for those of one
    /// site.
    fn write(
        &self,
        range: Range<u32>,
        except: Option<usize>,
        out: &mut String,
        mut moved: Option<&mut Moved>,
    ) {
        let mut at = range.start;
        let mut segment = |out: &String, old: u32, kept: bool| {
            if let Some(moved) = moved.as_deref_mut() {
                moved.segments.push(Segment {
                    new: out.len() as u32,
                    old,
                    kept,
                });
            }
        };
        for (site, edit) in &self.edits {
            if Some(*site) == except || edit.range.start < at || edit.range.end > range.end {
                continue;
            }
            segment(out, at, true);
            out.push_str(&self.text[at as usize..edit.range.start as usize]);
            for piece in &edit.pieces {
                match piece {
                    Piece::Text(text) => {
                        segment(out, edit.range.start, false);
                        out.push_str(text);
                    }
                    Piece::Source(source) => {
                        segment(out, source.start, false);
                        self.write(source.clone(), Some(*site), out, None);
                    }
                }
            }
            at = edit.range.end;
        }
        segment(out, at, true);
        out.push_str(&self.text[at as usize..range.end as usize]);
    }
}

/// The text with the sites applied.
pub(super) fn render(text: &str, sites: &[&Site]) -> Rendered {
    let mut edits: Vec<(usize, &Edit)> = sites
        .iter()
        .enumerate()
        .flat_map(|(index, site)| site.edits.iter().map(move |edit| (index, edit)))
        .collect();
    edits.sort_by_key(|(site, edit)| (edit.range.start, std::cmp::Reverse(edit.range.end), *site));
    let renderer = Renderer { text, edits };
    let mut out = String::new();
    let mut moved = Moved::default();
    renderer.write(0..text.len() as u32, None, &mut out, Some(&mut moved));
    Rendered { text: out, moved }
}

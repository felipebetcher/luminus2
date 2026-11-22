//! The forms of the syntax (`scratchpad/kernel-on-machine/design.md`, A
//! hole that stands for a node): `NodeTerm` is answered by a rule for each
//! form, chosen by the node's kind and how it is read, each in the feature
//! of its form. Each writes one layer: the form, and a new hole for each
//! part, with the names in scope there. It computes no type.
//!
//! A form no rule reads yet is refused with its name
//! (`Wrong::Unwritten`): the measure counts its definition apart.
//!
//! Time: each rule O(the parts of its node), besides the reads of the
//! heads it needs.

use std::any::TypeId;

use luminus_checker::{Scope, Wrong};
use luminus_rules::{Cell, Feature, Refusal, Rules, rule};
use luminus_syntax::{Node, NodeKind, Statement, Token};
use luminus_terms::Term;

use crate::Elaborating;
use crate::holes::{Locals, NodeTerm, Reading, Stands, TypeOfHole, Written, made};

pub(crate) mod calls;
pub(crate) mod functions;
pub(crate) mod matches;
pub(crate) mod mentions;
pub(crate) mod types;

/// The name of each kind of node, in the order of `NodeKind`.
const NODE_NAMES: [&str; NodeKind::COUNT] = [
    "Error",
    "Definition",
    "Declaration",
    "External",
    "Binding",
    "Write",
    "Path",
    "Attributes",
    "Attribute",
    "Name",
    "Number",
    "Float",
    "String",
    "Hole",
    "Sort",
    "SelfValue",
    "SelfType",
    "Constructor",
    "Marked",
    "Operand",
    "Call",
    "Field",
    "Dereference",
    "Pointer",
    "Break",
    "Index",
    "UnnamedConstructor",
    "Entry",
    "Binders",
    "Binder",
    "Given",
    "Variadic",
    "Tuple",
    "List",
    "Array",
    "Block",
    "Type",
    "ConstructorDeclaration",
    "Function",
    "Lambda",
    "Match",
    "Branch",
    "Loop",
    "Product",
    "Sum",
    "Comparison",
    "Alternatives",
    "As",
];

/// The form of a node: its kind, and how it is read.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct NodeForm {
    pub kind: NodeKind,
    pub reading: Reading,
}

impl NodeForm {
    pub(crate) fn word(self) -> u32 {
        u32::from(self.kind as u8) * 2 + u32::from(self.reading == Reading::Signature)
    }

    pub(crate) fn of_word(word: u32) -> NodeForm {
        let kind = (0..NodeKind::COUNT)
            .map(|index| node_kind(index as u8))
            .find(|kind| u32::from(*kind as u8) == word / 2)
            .expect("the word of a node form");
        NodeForm {
            kind,
            reading: match word % 2 {
                0 => Reading::Value,
                _ => Reading::Signature,
            },
        }
    }

    /// The name a definition counted apart is reported by.
    pub fn name(self) -> &'static str {
        match self.reading {
            Reading::Value => NODE_NAMES[self.kind as usize],
            Reading::Signature => match self.kind {
                NodeKind::Function => "Function as a signature",
                NodeKind::Type => "Type as a signature",
                NodeKind::ConstructorDeclaration => "ConstructorDeclaration",
                _ => "a signature",
            },
        }
    }

    /// The kind of the nodes of this form, the subject of its rules.
    pub(crate) fn kind(self) -> TypeId {
        use NodeKind as K;
        match (self.kind, self.reading) {
            (K::Type, Reading::Signature) => TypeId::of::<types::TypeSignature>(),
            (K::ConstructorDeclaration, _) => TypeId::of::<types::ConstructorSignature>(),
            (K::SelfType, Reading::Value) => TypeId::of::<types::SelfTypeForm>(),
            (K::Function, Reading::Signature) => TypeId::of::<functions::FunctionSignature>(),
            (K::Function, Reading::Value) => TypeId::of::<functions::FunctionValue>(),
            (K::Block, Reading::Value) => TypeId::of::<functions::BlockForm>(),
            (K::Name, Reading::Value) => TypeId::of::<mentions::NameForm>(),
            (K::SelfValue, Reading::Value) => TypeId::of::<mentions::SelfValueForm>(),
            (K::Sort, Reading::Value) => TypeId::of::<mentions::SortForm>(),
            (K::Operand, Reading::Value) => TypeId::of::<calls::OperandForm>(),
            (K::Constructor, Reading::Value) => TypeId::of::<calls::ConstructorForm>(),
            (K::Match, Reading::Value) => TypeId::of::<matches::MatchForm>(),
            _ => TypeId::of::<UnwrittenForm>(),
        }
    }
}

/// The node kind of a number, read back.
fn node_kind(word: u8) -> NodeKind {
    use NodeKind as K;
    const ALL: [NodeKind; NodeKind::COUNT] = [
        K::Error,
        K::Definition,
        K::Declaration,
        K::External,
        K::Binding,
        K::Write,
        K::Path,
        K::Attributes,
        K::Attribute,
        K::Name,
        K::Number,
        K::Float,
        K::String,
        K::Hole,
        K::Sort,
        K::SelfValue,
        K::SelfType,
        K::Constructor,
        K::Marked,
        K::Operand,
        K::Call,
        K::Field,
        K::Dereference,
        K::Pointer,
        K::Break,
        K::Index,
        K::UnnamedConstructor,
        K::Entry,
        K::Binders,
        K::Binder,
        K::Given,
        K::Variadic,
        K::Tuple,
        K::List,
        K::Array,
        K::Block,
        K::Type,
        K::ConstructorDeclaration,
        K::Function,
        K::Lambda,
        K::Match,
        K::Branch,
        K::Loop,
        K::Product,
        K::Sum,
        K::Comparison,
        K::Alternatives,
        K::As,
    ];
    ALL[word as usize]
}

/// The feature that owns `NodeTerm`: what a node is written as.
pub struct Forms;
impl Feature for Forms {}

/// The nodes of a form no rule reads yet: no rule is for them.
pub struct UnwrittenForm;

/// Declares the kinds of nodes a feature's rules are for.
macro_rules! node_kinds {
    ($owner:ty: $($kind:ident),* $(,)?) => {
        $(
            pub struct $kind;
            impl luminus_rules::Kind for $kind {
                type Owner = $owner;
            }
        )*
    };
}
pub(crate) use node_kinds;

/// `rules` with the rules of the forms.
pub(crate) fn listed<'w, 'b: 'w>(
    rules: impl Rules<'w, Elaborating<'b>>,
) -> impl Rules<'w, Elaborating<'b>> {
    rules
        .feature::<Forms, _>(|forms| forms.rule(unwritten))
        .feature::<types::Types, _>(types::listed)
        .feature::<functions::Functions, _>(functions::listed)
        .feature::<mentions::Mentions, _>(mentions::listed)
        .feature::<calls::Calls, _>(calls::listed)
        .feature::<matches::Matches, _>(matches::listed)
}

/// A form no rule reads yet: refused with its name.
#[rule]
pub(crate) fn unwritten<'w, 'b>(
    question: NodeTerm,
    world: &'w Elaborating<'b>,
) -> Result<Written, Refusal> {
    Err(world.node_fault(Wrong::Unwritten(question.form.name())))
}

/// What a rule for a node reads of the hole it writes: the statement, the
/// node, the names in scope and the hole's scope.
#[derive(Clone, Copy)]
pub(crate) struct At<'b> {
    pub statement: Statement<'b>,
    pub index: u32,
    pub node: Node,
    pub locals: Locals,
    pub scope: Scope,
}

impl<'b> Elaborating<'b> {
    /// The form of the node a hole stands for.
    pub(crate) fn node_form(&self, stands: Stands) -> NodeForm {
        let Stands::Node {
            statement,
            node,
            reading,
            ..
        } = stands
        else {
            unreachable!("the form of a hole that stands for a node");
        };
        NodeForm {
            kind: self.syntax.statements[statement as usize].kind(node),
            reading,
        }
    }

    /// Where the node `hole` stands for is.
    pub(crate) fn at(&self, hole: Cell) -> Option<At<'b>> {
        let entry = self.hole(hole)?;
        let Stands::Node {
            statement,
            node,
            locals,
            ..
        } = entry.stands
        else {
            return None;
        };
        Some(At {
            statement: self.syntax.statements[statement as usize],
            index: statement,
            node,
            locals,
            scope: entry.scope,
        })
    }

    /// The names of the variables of a scope.
    pub(crate) fn locals(&self, locals: Locals) -> &[Option<Token>] {
        self.locals.get(locals.0)
    }

    /// The names `locals`, with `more` after them.
    pub(crate) fn locals_with(&self, locals: Locals, more: &[Option<Token>]) -> Locals {
        let mut all = self.locals(locals).to_vec();
        all.extend_from_slice(more);
        Locals(self.locals.intern(all.into()))
    }

    /// The names of no variable.
    pub(crate) fn no_locals(&self) -> Locals {
        Locals(self.locals.intern(Box::default()))
    }
}

/// A hole for `node`, read as `reading`, of `at`'s statement, at `scope`
/// with the names `locals`, of the type `typed` says; and its mention
/// where it stands.
#[rule]
pub(crate) fn part<'w, 'b>(
    at: At<'b>,
    (node, reading): (Node, Reading),
    (scope, locals, typed): (Scope, Locals, TypeOfHole),
    world: &'w Elaborating<'b>,
) -> Result<(Cell, Term), Refusal> {
    let stands = Stands::Node {
        statement: at.index,
        node,
        reading,
        locals,
    };
    let cell = made(stands, (scope, typed), world).await?;
    let depth = world.locals(locals).len() as u32;
    let renaming: Vec<u32> = (0..depth).map(|level| depth - 1 - level).collect();
    let mention = world
        .world
        .growing()
        .unknown(depth, cell, &renaming)
        .map_err(|_| world.node_fault(Wrong::Malformed))?;
    Ok((cell, mention))
}

/// The binders written by the `Binder` nodes `nodes` of `at`'s statement,
/// at `scope` with the names `locals`: a type hole for each, under the
/// binders before it. The binders, and the scope and the names under all
/// of them.
#[rule]
pub(crate) fn binders<'w, 'b>(
    at: At<'b>,
    nodes: luminus_rules::Array<Node>,
    (scope, locals): (Scope, Locals),
    world: &'w Elaborating<'b>,
) -> Result<(luminus_rules::Array<luminus_terms::Binder>, Scope, Locals), Refusal> {
    let checker = &world.world;
    let mut written = luminus_rules::Array::new();
    let (mut scope, mut locals) = (scope, locals);
    for index in luminus_rules::indices(0..nodes.len()) {
        let node = nodes.read(world)[index];
        let luminus_syntax::BinderForm::Binder {
            name,
            declared_type,
            default: None,
        } = at.statement.binder(node)
        else {
            return Err(world.node_fault(Wrong::Unwritten(
                "a binder with a default, given back or variadic",
            )));
        };
        let (_, type_) = part(
            at,
            (declared_type, Reading::Value),
            (scope, locals, TypeOfHole::None),
            world,
        )
        .await?;
        let value =
            luminus_checker::value_at(checker.asked_at(scope, type_), type_, checker).await?;
        let text = at.statement.token_text(name);
        written = written.with(
            luminus_terms::Binder {
                type_,
                name: Some(checker.growing().name(text)),
                mark: None,
                constant: false,
                default: luminus_terms::Default::Written,
            },
            world,
        );
        scope = checker.scope_bound(scope, value);
        locals = world.locals_with(locals, &[Some(name)]);
    }
    Ok((written, scope, locals))
}

/// A kind hole: the kind of a function or a function type that writes no
/// mark, which the checker's rule finds.
#[rule]
pub(crate) fn kind_hole<'w, 'b>(world: &'w Elaborating<'b>) -> Result<Cell, Refusal> {
    let _ = world;
    Ok(luminus_rules::hole().await)
}

/// A hole for the binder `binder` a call written by `call` of `at`'s
/// statement leaves out, at `scope` with the names `locals`, with a type
/// hole made with it; and its mention where it stands. Unification
/// decides it.
#[rule]
pub(crate) fn left_out<'w, 'b>(
    at: At<'b>,
    (call, binder): (Node, u32),
    (scope, locals): (Scope, Locals),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let stands = Stands::LeftOut {
        statement: at.index,
        call,
        binder,
    };
    let cell = made(stands, (scope, TypeOfHole::Made), world).await?;
    let depth = world.locals(locals).len() as u32;
    let renaming: Vec<u32> = (0..depth).map(|level| depth - 1 - level).collect();
    world
        .world
        .growing()
        .unknown(depth, cell, &renaming)
        .map_err(|_| world.node_fault(Wrong::Malformed))
}

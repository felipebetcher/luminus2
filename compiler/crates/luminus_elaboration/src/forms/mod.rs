//! The forms of the syntax (`scratchpad/kernel-on-machine/design.md`, A
//! hole that stands for a node): `Elaborate` is performed by a function
//! for each form, chosen by the node's kind and how it is read, each in
//! the feature of its form. Each writes one layer: the form, and a new
//! hole for each part, with the names in scope there, each of which posts
//! its own `Elaborate` (`made`). Then the hole is filled with that layer
//! (`written`). It computes no type: it waits on the head of the type
//! expected only where its form needs it.
//!
//! A fault of a form is placed at its node (`At::fault`).
//!
//! **A form talks to another by asking.** It asks for another form's node
//! by making a hole for it (`part`), and posts another's action through
//! the method of the world that makes it. From another form it names its
//! types and its actions; never one of its functions, which would run that
//! form's rule inside its own, unseen by the engine. What reads the
//! syntax, the scope and the names alone is the crate's (`holes.rs`,
//! `paths.rs`, `marks.rs`). The modules made to be shared are named
//! freely: this one (what a form reads of its hole and writes into it),
//! `entries.rs` (the one loop that places a call's entries on the binders
//! of its callee), `names.rs` (what a name written at a node stands for,
//! and the mention there of a member), `joins.rs` (the join point) and
//! `patterns.rs` (the decision tree). The structure test of the CLI holds
//! this (`a_form_asks_another_and_runs_none_of_its_functions`).
//!
//! A form no function reads yet is refused with its name
//! (`Wrong::Unwritten`): the measure counts its definition apart.
//!
//! Time: each function O(the parts of its node), besides the reads of the
//! heads it needs.

use std::any::TypeId;

use luminus_checker::{
    NumberType, Played, Scope, SolutionNode, Value, Wrong, played_at, type_written, value_at,
};
use luminus_names::Role;
use luminus_rules::{
    Acting, Action, Choice, ContentOrder, Datum, DecidedHole, Feature, Hole, Refusal, Rules, Stage,
    decide, post, settled_value, waits,
};
use luminus_syntax::{Expression, Level, Node, NodeKind, Statement, StatementForm, Token};
use luminus_terms::{SourcePlace, Term};

use crate::Elaborating;
use crate::holes::{
    Elaborate, HoleDescription, KindOf, Left, Local, Locals, Reading, Stands, TypeOfHole, entry,
    made,
};
use crate::marks::marking;
use crate::paths::{Misnamed, Spot};

pub(crate) mod calls;
pub(crate) mod entries;
pub(crate) mod functions;
pub(crate) mod joins;
pub(crate) mod loops;
pub(crate) mod matches;
pub(crate) mod mentions;
pub(crate) mod names;
pub(crate) mod operators;
pub(crate) mod patterns;
pub(crate) mod roles;
pub(crate) mod tuples;
pub(crate) mod types;

/// The form of a node: its kind, and how it is read.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct NodeForm {
    pub kind: NodeKind,
    pub read: Read,
}

/// How a form reads its node, which chooses its function: a reading
/// (`Reading`) with what it carries left out.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub enum Read {
    Value,
    Signature,
    Rest,
    Patterned,
    End,
    NoValue,
}

impl Read {
    /// How a form reads a node read as `reading`: a value whose type is
    /// found from it is a value to its form.
    fn of(reading: Reading) -> Read {
        match reading {
            Reading::Value
            | Reading::Result(_)
            | Reading::Inferred
            | Reading::Subject
            | Reading::OverNumbers => Read::Value,
            Reading::Signature => Read::Signature,
            Reading::Rest(..) => Read::Rest,
            Reading::End(_) => Read::End,
            Reading::Patterned(_) => Read::Patterned,
            Reading::NoValue => Read::NoValue,
        }
    }
}

impl NodeForm {
    /// The name a definition counted apart is reported by.
    pub fn name(self) -> &'static str {
        match self.read {
            Read::Value | Read::Rest | Read::Patterned | Read::End => self.kind.name(),
            Read::NoValue => "a block with no value",
            Read::Signature => match self.kind {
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
        match (self.kind, self.read) {
            (K::Type, Read::Signature) => TypeId::of::<types::TypeSignature>(),
            (K::ConstructorDeclaration, _) => TypeId::of::<types::ConstructorSignature>(),
            (K::SelfType, Read::Value) => TypeId::of::<types::SelfTypeForm>(),
            (K::Function, Read::Signature) => TypeId::of::<functions::FunctionSignature>(),
            (K::Function, Read::Value) => TypeId::of::<functions::FunctionValue>(),
            (K::Marked, Read::Signature) => TypeId::of::<functions::MarkedSignature>(),
            (K::Marked, Read::Value) => TypeId::of::<functions::MarkedValue>(),
            (K::Block, Read::Value) => TypeId::of::<functions::BlockForm>(),
            (K::Block, Read::Rest) => TypeId::of::<functions::BlockRestForm>(),
            (K::Block, Read::End) => TypeId::of::<functions::BlockEndForm>(),
            (_, Read::NoValue) => TypeId::of::<functions::NoValueForm>(),
            (K::Match, Read::End) => TypeId::of::<matches::MatchEndForm>(),
            (K::Loop, Read::Value | Read::End) => TypeId::of::<loops::LoopForm>(),
            (_, Read::End) => TypeId::of::<loops::EndForm>(),
            (K::Lambda, Read::Value) => TypeId::of::<functions::LambdaForm>(),
            (K::Lambda, Read::Patterned) => TypeId::of::<functions::LambdaBodyForm>(),
            (K::Name, Read::Value) => TypeId::of::<mentions::NameForm>(),
            (K::SelfValue, Read::Value) => TypeId::of::<mentions::SelfValueForm>(),
            (K::Sort, Read::Value) => TypeId::of::<mentions::SortForm>(),
            (K::Operand, Read::Value) => TypeId::of::<calls::OperandForm>(),
            (K::Constructor, Read::Value) => TypeId::of::<calls::ConstructorForm>(),
            (K::UnnamedConstructor, Read::Value) => TypeId::of::<calls::UnnamedConstructorForm>(),
            (K::Match, Read::Value) => TypeId::of::<matches::MatchForm>(),
            (K::Number, Read::Value) => TypeId::of::<roles::NumberForm>(),
            (K::Float, Read::Value) => TypeId::of::<roles::FloatForm>(),
            (K::List, Read::Value) => TypeId::of::<roles::ListForm>(),
            (K::Array, Read::Value) => TypeId::of::<roles::RepeatedForm>(),
            (K::Comparison, Read::Value) => TypeId::of::<operators::ComparisonForm>(),
            (K::Sum | K::Product, Read::Value) => TypeId::of::<operators::ArithmeticForm>(),
            (K::Binders, Read::Value) => TypeId::of::<tuples::TupleTypeForm>(),
            (K::Tuple, Read::Value) => TypeId::of::<tuples::TupleForm>(),
            _ => TypeId::of::<UnwrittenForm>(),
        }
    }
}

/// The feature that owns `Elaborate`: what a node is written as.
pub struct Forms;
impl Feature for Forms {}

/// The nodes of a form no function reads yet: no function is for them.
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
        .feature::<Forms, _>(|forms| {
            forms
                .perform(unwritten)
                .choose(as_written_taken)
                .perform(crate::tokens::token_asked)
                .choose(crate::tokens::from_tokens)
                .choose(crate::tokens::from_facts)
                .choose(entries::default_required)
                .choose(crate::table::from_table)
                .choose(crate::decided::decided)
                .choose(crate::decided::not_proved)
                .choose(crate::hypothesis::from_hypothesis)
        })
        .feature::<types::Types, _>(types::listed)
        .feature::<functions::Functions, _>(functions::listed)
        .feature::<mentions::Mentions, _>(mentions::listed)
        .feature::<calls::Calls, _>(calls::listed)
        .feature::<matches::Matches, _>(matches::listed)
        .feature::<roles::Roles, _>(roles::listed)
        .feature::<operators::Operators, _>(operators::listed)
        .feature::<tuples::Tuples, _>(tuples::listed)
        .feature::<loops::Loops, _>(loops::listed)
}

/// A form no function reads yet: refused with its name.
#[waits]
pub(crate) fn unwritten<'w, 'b>(
    action: Elaborate,
    _: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    Err(at.fault(world, Wrong::Unwritten(action.form.name())))
}

/// What a function for a node reads of the hole it writes: the hole, the
/// statement, the node, how it is read, the names in scope, the hole's
/// scope and its type hole.
#[derive(Clone, Copy)]
pub(crate) struct At<'b> {
    pub hole: Hole,
    pub statement: Statement<'b>,
    pub index: u32,
    pub node: Node,
    pub reading: Reading,
    pub locals: Locals,
    pub scope: Scope,
    pub type_: Option<Hole>,
}

impl At<'_> {
    /// The place of the node.
    pub(crate) fn place(self) -> SourcePlace {
        crate::holes::place_of(self.index, self.node)
    }

    /// `asked`, a question the form asks of what it writes for the node,
    /// standing for the node: a pair its comparison leaves to unify is
    /// said there, as its own fault is (`luminus_checker`, `Asked::node`).
    pub(crate) fn standing(
        self,
        world: &Elaborating<'_>,
        asked: luminus_checker::Asked,
    ) -> luminus_checker::Asked {
        world.world.standing_for(asked, self.place())
    }

    /// A fault of the node.
    pub(crate) fn fault(self, world: &Elaborating<'_>, wrong: Wrong) -> Refusal {
        let checker = &world.world;
        checker.node_fault(checker.scope_member(self.scope), self.place(), wrong)
    }

    /// A fault of `node`, a node of this node's statement.
    pub(crate) fn fault_at(self, world: &Elaborating<'_>, node: Node, wrong: Wrong) -> Refusal {
        let checker = &world.world;
        let place = crate::holes::place_of(self.index, node);
        checker.node_fault(checker.scope_member(self.scope), place, wrong)
    }

    /// A fault of names, at its token or its node of this node's
    /// statement (`paths.rs`).
    pub(crate) fn misnamed(self, world: &Elaborating<'_>, misnamed: Misnamed) -> Refusal {
        match misnamed.at {
            Spot::Token(token) => self.fault_at_token(world, token, misnamed.wrong),
            Spot::Node(node) => self.fault_at(world, node, misnamed.wrong),
        }
    }

    /// A fault of `token`, a token of this node's statement.
    pub(crate) fn fault_at_token(
        self,
        world: &Elaborating<'_>,
        token: luminus_syntax::Token,
        wrong: Wrong,
    ) -> Refusal {
        let checker = &world.world;
        let place = luminus_checker::TokenPlace {
            statement: self.index,
            token: token.word(),
        };
        checker.token_fault(checker.scope_member(self.scope), place, wrong)
    }

    /// The mention of `hole`, a hole of this node's scope, where the node
    /// stands.
    pub(crate) fn mention(self, world: &Elaborating<'_>, hole: Hole) -> Result<Term, Refusal> {
        let depth = world.locals(self.locals).len() as u32;
        let renaming: Vec<u32> = (0..depth).rev().collect();
        world
            .world
            .growing()
            .unknown(depth, hole, &renaming)
            .map_err(|_| self.fault(world, Wrong::Malformed))
    }

    /// Whether the node is the whole value of its definition, of the top
    /// level: a function there is its member, which `self` names.
    pub(crate) fn whole_value(self, world: &Elaborating<'_>) -> bool {
        let StatementForm::Definition { value, .. } =
            self.statement.statement(self.statement.root())
        else {
            return false;
        };
        value == self.node && world.locals(self.locals).is_empty()
    }
}

/// Where the node `action` writes stands, read off its hole's
/// description: a fault of the elaborator where the hole stands for no
/// node.
#[waits]
pub(crate) fn at<'w, 'b>(action: Elaborate, world: &'w Elaborating<'b>) -> Result<At<'b>, Refusal> {
    let malformed = move || {
        let (member, place) = (
            world.elaborated_member(action),
            world.elaborated_place(action),
        );
        world.world.node_fault(member, place, Wrong::Malformed)
    };
    let hole = world.elaborated_hole(action).hole();
    let entry = entry(hole, world).await;
    let Stands::Node {
        statement,
        node,
        reading,
        locals,
    } = entry.stands
    else {
        return Err(malformed());
    };
    Ok(At {
        hole,
        statement: world.syntax.statements[statement as usize],
        index: statement,
        node,
        reading,
        locals,
        scope: entry.scope,
        type_: entry.type_,
    })
}

/// The type expected of the node `at` writes, as a value at its scope: its
/// type hole, which reads its head once told; none where the node is read
/// with no type expected, or has no type hole.
#[waits]
pub(crate) fn expected<'w, 'b>(
    at: At<'b>,
    world: &'w Elaborating<'b>,
) -> Result<Option<Value>, Refusal> {
    let (
        Some(type_),
        Reading::Value
        | Reading::Result(_)
        | Reading::NoValue
        | Reading::Signature
        | Reading::Rest(..)
        | Reading::Patterned(_)
        | Reading::End(_),
    ) = (at.type_, at.reading)
    else {
        return Ok(None);
    };
    let checker = &world.world;
    let mention = at.mention(world, type_)?;
    Ok(Some(
        value_at(checker.asked_at(at.scope, mention), mention, checker).await?,
    ))
}

/// The end of every form: `term`, the layer written for the node of `at`,
/// fills its hole, as it meets the type expected of it (`met`). The
/// question that asks of the hole checks it, where it is asked
/// (`holes.rs`).
#[waits]
pub(crate) fn written<'w, 'b>(
    at: At<'b>,
    term: Term,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = &world.world;
    // The hole of a node is one its form decides (`Elaborate`).
    let Some(hole) = at.hole.decided() else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let term = met((at, acting), (hole, term), world).await?;
    decide(
        acting,
        hole,
        checker.solved(SolutionNode::Scoped(term, at.scope)),
    )
    .await;
    Ok(())
}

/// What a node with a type of its own is written as where it meets the
/// type expected of it, `term` being what its form wrote, for the hole
/// `hole` (`language/values.md`, Numbers): a word where the `Natural` is
/// expected is read by `natural`, and where the `Integer` is by `integer`,
/// wherever it stands; anything else is written as it is. A signed word
/// where the `Natural` is expected is written as it is, and its check says
/// it is LUS2001.
///
/// Every form ends here, so this is the one place a value meets its type,
/// as Lean's `ensureHasType` is the one place a coercion is inserted
/// (`Lean.Elab.Term`), and Coq's `inh_conv_coerce_to` (`pretyping/coercion.ml`). Both
/// unify first and coerce where the two types are both known and differ;
/// a type still open takes the value's as it is. Here the term's own type
/// is read first, off its head as Lean's `inferType` reads it, and the
/// type expected only where the term is a word: a type not known waits,
/// where unification would have guessed.
/// What tells neither a meeting through an open type nor a type found
/// through the type expected (an argument at a binder whose type only it
/// gives, a call whose result only the type expected gives) is the choice
/// of the first stage (`AsWritten`): where nothing else decided the node,
/// it is written as it is, outer nodes first, which is unification's
/// guess, and the types then flow as they would have.
///
/// A node read with no type expected (`Reading::Inferred`, `Subject`),
/// and a form that writes the hole of another node (an operand with no
/// postfix), meet no type here: the node they stand for does.
///
/// Time: the type of the term read off its head and one weak head of it;
/// where it is a word, one weak head of the type expected, and the view.
#[waits]
fn met<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (hole, term): (DecidedHole, Term),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let checker = &world.world;
    let (Some(type_hole), Reading::Value | Reading::Result(_)) = (at.type_, at.reading) else {
        return Ok(term);
    };
    if world.term_hole(term).is_some() || !has_a_type_of_its_own(at, at.node) {
        return Ok(term);
    }
    post(world.as_written(hole, at.scope, term)).await;
    // The term's own type first, read off its head with its parts not
    // checked (they are checked once, by the term's check): a term of no
    // word is written as it is at once, whatever type is expected of it,
    // and so is one whose type is not read so, whose check says what is
    // wrong with it.
    let own = at.standing(world, checker.asked_at(at.scope, term));
    let Ok(Some(found)) = type_written(own, checker).await else {
        return Ok(term);
    };
    let signed = match played_at(own, found, checker).await? {
        Played::Number(NumberType::Fixed { signed, .. }) => Some(signed),
        Played::Number(NumberType::Open) => None,
        _ => return Ok(term),
    };
    let expected = at.mention(world, type_hole)?;
    let asked = checker.asked_at(at.scope, expected);
    let expected = value_at(asked, expected, checker).await?;
    let view = match (played_at(asked, expected, checker).await?, signed) {
        (Played::Number(NumberType::Natural(_)), Some(true)) => return Ok(term),
        (Played::Number(NumberType::Natural(_)), _) => Role::NaturalOf,
        (Played::Number(NumberType::Integer { .. }), _) => Role::IntegerOf,
        _ => return Ok(term),
    };
    view_written((at, acting), (term, view), world).await
}

/// `term`, written for the node of `at`, read by the view `view`
/// (`natural` or `integer`): the call of the member that plays it, on
/// `term`. The view's application is written over the node's type hole,
/// so the binders it leaves out are its own, apart from those of the
/// application the node's form wrote in the node's hole at the same node
/// (`holes.rs`, `Left::Binder`), which would otherwise be described alike
/// and so be one hole.
#[waits]
pub(crate) fn view_written<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (term, view): (Term, Role),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let Some(type_hole) = at.type_ else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let over = At {
        hole: type_hole,
        ..at
    };
    let x = luminus_rules::Array::of([("x", term)], world);
    entries::role_applied((over, acting), view, x, world).await
}

/// That the node of a hole, with a type of its own, is written as its
/// form wrote it where nothing else decided how it meets the type
/// expected of it (`met`): a choice of the first stage, which reads the
/// hole settled and decides it only where it is open. Interned in the
/// world.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct AsWritten(pub(crate) luminus_structures::Handle<Meeting>);

/// What an `AsWritten` carries: the hole, the scope it is written at and
/// what its form wrote, a term of the store that grows.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct Meeting {
    #[store]
    terms: luminus_checker::GrownTerms,
    pub(crate) hole: DecidedHole,
    pub(crate) scope: Scope,
    pub(crate) term: Term,
}

/// The stage of a node written as its form wrote it: the first of the
/// choices, before every way of finding what is left out, since what it
/// tells is what unification would have told at once.
pub(crate) const MEETING: Stage = Stage(1);

impl Action for AsWritten {
    type Owner = Forms;
}

impl<'b> Choice<Elaborating<'b>> for AsWritten {
    const STAGE: Stage = MEETING;
    fn hole(self, world: &Elaborating<'b>) -> Option<Hole> {
        Some(world.meetings.get(self.0).hole.hole())
    }
}

impl Elaborating<'_> {
    /// That the node of `hole`, at `scope`, is `term` where nothing else
    /// decided it.
    pub(crate) fn as_written(&self, hole: DecidedHole, scope: Scope, term: Term) -> AsWritten {
        AsWritten(self.meetings.intern(Meeting {
            terms: luminus_checker::GrownTerms,
            hole,
            scope,
            term,
        }))
    }
}

/// That the node of `action` is written as its form wrote it, where its
/// hole is open once the choices before it are taken: a decided hole
/// answers the read and nothing is written, so no trial opens.
#[waits]
pub(crate) fn as_written_taken<'w, 'b>(
    action: AsWritten,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let Meeting {
        hole, scope, term, ..
    } = *world.meetings.get(action.0);
    let decided: Option<luminus_checker::Solved> = settled_value(acting, hole.hole()).await;
    if decided.is_none() {
        let checker = &world.world;
        decide(
            acting,
            hole,
            checker.solved(SolutionNode::Scoped(term, scope)),
        )
        .await;
    }
    Ok(())
}

/// The node an operand is written by: past what only stands around it, a
/// mark, an operand with no postfix or a block with no statement, which
/// only groups (`language/values.md`, Hoisting), which are of the type of
/// what they hold.
pub(crate) fn written_by(at: At<'_>, node: Node) -> Node {
    let statement = at.statement;
    let mut node = node;
    loop {
        node = match statement.expression(node) {
            Expression::Operand { primary, .. } => primary,
            Expression::Marked { operand, .. } => operand,
            Expression::Block {
                mut items,
                has_value: true,
            } => match (items.next(), items.next()) {
                (Some(value), None) => value,
                _ => return node,
            },
            _ => return node,
        };
    }
}

/// Whether a node has a type of its own (`language/values.md`,
/// Operators): one written by a form that reads the type expected of it
/// has none; an operator of arithmetic has the type of its first leaf with
/// one, and a block that only groups, its value's (`written_by`). A loop
/// over a stack of its own.
pub(crate) fn has_a_type_of_its_own(at: At<'_>, node: Node) -> bool {
    let statement = at.statement;
    let mut work = vec![node];
    while let Some(node) = work.pop() {
        let node = written_by(at, node);
        match statement.expression(node) {
            Expression::Operation { level, operands } if level != Level::Comparison => {
                work.extend(operands.map(|(_, operand)| operand));
            }
            _ if !matches!(
                statement.kind(node),
                NodeKind::Number
                    | NodeKind::Float
                    | NodeKind::String
                    | NodeKind::Hole
                    | NodeKind::Constructor
                    | NodeKind::UnnamedConstructor
                    | NodeKind::Tuple
                    | NodeKind::List
                    | NodeKind::Array
                    | NodeKind::Block
                    | NodeKind::Match
                    | NodeKind::Lambda
                    | NodeKind::Comparison
            ) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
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
            read: Read::of(reading),
        }
    }

    /// The variables of a scope, as the source names them.
    pub(crate) fn locals(&self, locals: Locals) -> &[Local] {
        self.locals.get(locals.0)
    }

    /// The names `locals`, with values of the names `more` after them.
    pub(crate) fn locals_with(&self, locals: Locals, more: &[Option<Token>]) -> Locals {
        let more: Vec<Local> = more
            .iter()
            .map(|&name| Local::Value {
                name,
                type_: None,
                key: false,
                value: None,
            })
            .collect();
        self.locals_then(locals, &more)
    }

    /// The names `locals`, with `more` after them.
    pub(crate) fn locals_then(&self, locals: Locals, more: &[Local]) -> Locals {
        let mut all = self.locals(locals).to_vec();
        all.extend_from_slice(more);
        Locals(self.locals.intern(all.into()))
    }

    /// The names of no variable.
    pub(crate) fn no_locals(&self) -> Locals {
        Locals(self.locals.intern(Box::default()))
    }
}

/// The sort of `class` written by the node of `at`: at a site of its own,
/// or at the lowest level where it is written `lowest`.
pub(crate) fn sort_written(
    at: At<'_>,
    class: Option<luminus_terms::Class>,
    lowest: bool,
    world: &Elaborating<'_>,
) -> luminus_terms::Term {
    let written = world.world.growing();
    match lowest {
        true => written.sort_at(class, None),
        false => written.sort(class, at.place()),
    }
}

/// A hole for `node`, read as `reading`, of `at`'s statement, at `scope`
/// with the names `locals`, of the type `typed` says; and its mention
/// where it stands.
#[waits]
pub(crate) fn part<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (node, reading): (Node, Reading),
    (scope, locals, typed): (Scope, Locals, TypeOfHole),
    world: &'w Elaborating<'b>,
) -> Result<(Hole, Term), Refusal> {
    let stands = Stands::Node {
        statement: at.index,
        node,
        reading,
        locals,
    };
    let cell = made(acting, stands, (scope, typed), world).await?;
    let mention = At { locals, ..at }.mention(world, cell)?;
    Ok((cell, mention))
}

/// The binders written by the `Binder` nodes `nodes` of `at`'s statement,
/// at `scope` with the names `locals`: a type hole for each, under the
/// binders before it, and its default: `= _` found at each call, `= e` a
/// hole for `e` of the binder's type, under the binders before it. The
/// binders, and the scope and the names under all of them.
#[waits]
pub(crate) fn binders<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    nodes: luminus_rules::Array<Node>,
    (scope, locals): (Scope, Locals),
    world: &'w Elaborating<'b>,
) -> Result<(luminus_rules::Array<luminus_terms::Binder>, Scope, Locals), Refusal> {
    let (written, _, scope, locals) =
        binders_holed((at, acting), nodes, (scope, locals), world).await?;
    Ok((written, scope, locals))
}

/// The holes a binder is written of: its type's, and its default's where
/// it is a value `= e`, each over the scope of the binders before it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct BinderHoles {
    pub type_: Hole,
    pub default: Option<Hole>,
}

/// `binders`, with the holes each binder is written of, so that a binder
/// may be written again elsewhere, its holes mentioned under another
/// renaming (`joins.rs`).
#[waits]
pub(crate) fn binders_holed<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    nodes: luminus_rules::Array<Node>,
    (scope, locals): (Scope, Locals),
    world: &'w Elaborating<'b>,
) -> Result<
    (
        luminus_rules::Array<luminus_terms::Binder>,
        luminus_rules::Array<BinderHoles>,
        Scope,
        Locals,
    ),
    Refusal,
> {
    let checker = &world.world;
    let mut written = luminus_rules::Array::new();
    let mut holes = luminus_rules::Array::new();
    let (mut scope, mut locals) = (scope, locals);
    for index in luminus_rules::indices(0..nodes.len()) {
        let node = nodes.read(world)[index];
        let (name, mark, constant, (type_hole, type_), default) = match at.statement.binder(node) {
            luminus_syntax::BinderForm::Binder {
                name,
                declared_type,
                default,
            } => {
                let (mark, constant, declared_type) =
                    marking(at.statement, declared_type).of_binder(declared_type);
                let typed = part(
                    (at, acting),
                    (declared_type, Reading::Value),
                    (scope, locals, TypeOfHole::None),
                    world,
                )
                .await?;
                (name, mark, constant, typed, default)
            }
            luminus_syntax::BinderForm::Given { name, default } => {
                let at = At { locals, ..at };
                let (mark, typed) = given_back((at, acting), (node, name), scope, world).await?;
                (name, mark, false, typed, default)
            }
            // `...` is no binder: the declaration of an `external` says
            // where it stands, the one place the syntax lets it stand.
            luminus_syntax::BinderForm::Variadic => continue,
            luminus_syntax::BinderForm::Error => return Err(at.fault(world, Wrong::Malformed)),
        };
        let (default, default_hole) = match default {
            None => (luminus_terms::Default::Written, None),
            Some(default) => match at.statement.expression(default) {
                luminus_syntax::Expression::Hole => (luminus_terms::Default::Found, None),
                _ => {
                    let typed = TypeOfHole::Given(type_hole);
                    let (cell, value) = part(
                        (at, acting),
                        (default, Reading::Value),
                        (scope, locals, typed),
                        world,
                    )
                    .await?;
                    (luminus_terms::Default::Given(value), Some(cell))
                }
            },
        };
        holes = holes.with(
            BinderHoles {
                type_: type_hole,
                default: default_hole,
            },
            world,
        );
        let value =
            luminus_checker::value_at(checker.asked_at(scope, type_), type_, checker).await?;
        let text = at.statement.token_text(name);
        written = written.with(
            luminus_terms::Binder {
                type_,
                name: Some(checker.growing().name(text)),
                mark,
                constant,
                default,
            },
            world,
        );
        scope = checker.scope_bound(scope, value, mark);
        let local = Local::Value {
            name: Some(name),
            type_: Some(type_hole),
            key: constant,
            value: None,
        };
        locals = world.locals_then(locals, &[local]);
    }
    Ok((written, holes, scope, locals))
}

/// The binder `node` of a result, the bare `name` of a parameter given
/// back (`language/syntax.md`, Functions, The result), at `scope` with the
/// names of `at`: the mark the parameter's binder writes, and a hole of
/// `scope` told the parameter's type, with its mention. A name that names
/// no parameter of the function, or a bare name in any other tuple type,
/// is LUS2036.
#[waits]
fn given_back<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (node, name): (Node, Token),
    scope: Scope,
    world: &'w Elaborating<'b>,
) -> Result<(Option<luminus_terms::Class>, (Hole, Term)), Refusal> {
    let text = at.statement.token_text(name);
    let locals = world.locals(at.locals);
    let innermost = (0..locals.len()).rev().find(|&level| {
        locals[level]
            .name()
            .is_some_and(|named| at.statement.token_text(named) == text)
    });
    let (level, parameter) = match (at.reading, innermost) {
        (Reading::Result(first), Some(level)) if level as u32 >= first => (level, locals[level]),
        _ => return Err(at.fault_at_token(world, name, Wrong::TupleWhereATypeGoes)),
    };
    let Local::Value {
        type_: Some(parameter_type),
        ..
    } = parameter
    else {
        return Err(at.fault_at_token(world, name, Wrong::Malformed));
    };
    let checker = &world.world;
    // The parameter's type hole is of the scope before it: mentioned again
    // under the binders after it, through a hole of its own scope.
    let renamable = crate::holes::renamable(acting, parameter_type, world).await?;
    let type_ = {
        let depth = world.locals(at.locals).len() as u32;
        let renaming: Vec<u32> = (0..level as u32).map(|before| depth - 1 - before).collect();
        checker
            .growing()
            .unknown(depth, renamable, &renaming)
            .map_err(|_| at.fault(world, Wrong::Malformed))?
    };
    let of = Stands::Node {
        statement: at.index,
        node,
        reading: Reading::Value,
        locals: at.locals,
    };
    let place = crate::holes::place_of(at.index, node);
    let type_hole = crate::holes::told(acting, (of, place), (scope, type_), world).await?;
    let mark = checker.scope_mark(scope, level as u32);
    Ok((mark, (type_hole, at.mention(world, type_hole)?)))
}

/// A kind hole: the kind of the function or function type `at` writes
/// with no mark, `of` saying which, and so what decides it.
#[waits]
pub(crate) fn kind_hole<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    of: KindOf,
    world: &'w Elaborating<'b>,
) -> Result<Hole, Refusal> {
    Ok(crate::holes::described_made(acting, kind_described(at, of, world), world).await)
}

/// The kind hole of a function type `at` writes with no mark, which the
/// language's rule finds (`FindKind`).
#[waits]
pub(crate) fn function_type_kind_hole<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    world: &'w Elaborating<'b>,
) -> Result<DecidedHole, Refusal> {
    let stands = kind_described(at, KindOf::FunctionType, world).stands;
    crate::holes::made_decided(acting, stands, at.scope, world).await
}

/// What the maker of the kind hole of `at`, `of` saying which, says of it.
fn kind_described(at: At<'_>, of: KindOf, world: &Elaborating<'_>) -> HoleDescription {
    let stands = Stands::Kind {
        statement: at.index,
        node: at.node,
        of,
    };
    let under = world.world.scope_taught(at.scope);
    world.description(stands, at.scope, (None, None, under))
}

/// A hole for the binder `left` a call written by `call` of `at`'s
/// statement leaves out, at `scope` with the names `locals`, with a type
/// hole made with it; and its mention where it stands. Unification
/// decides it, or a later stage (`entries.rs`).
#[waits]
pub(crate) fn left_out<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (call, left): (Node, Left),
    (scope, locals): (Scope, Locals),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let stands = Stands::LeftOut {
        statement: at.index,
        node: call,
        left,
        locals,
    };
    let cell = made(acting, stands, (scope, TypeOfHole::Made), world).await?;
    At { locals, ..at }.mention(world, cell)
}

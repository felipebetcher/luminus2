//! Holes (`scratchpad/kernel-on-machine/design.md`, Holes, and A hole
//! that stands for a node): each hole has an entry, written by the rule
//! that makes it right after `hole()`, and the questions the checker asks
//! of a term that is a hole are answered here.
//!
//! - **The entry** (`Hole`): what the hole stands for, its scope, and its
//!   type, a hole made with it; a type hole has none, since it is compared
//!   whole and never applied.
//! - **A hole that stands for a node** is asked where it stands, its
//!   mention the variables of its scope in order; anywhere else is a fault
//!   of the elaborator. Its rule asks `NodeTerm`, the term written for the
//!   node at the type asked, requires the hole to be that term, and asks
//!   the question it was asked of that term.
//! - **A hole no node gives** (a binder left out, a pruned hole, a type)
//!   answers its type, the type asked where it is checked, with no use:
//!   it does not wait on its value, which unification may need its type
//!   to find.
//! - In both, the type hole is required to be the type asked.
//!
//! Time: O(the scope of the hole) for each question, besides what the
//! questions it asks cost.

use luminus_checker::{
    Asked, Check, Infer, Scope, Source, Typed, Value, Wrong, same_at, typed_alone, value_at,
};
use luminus_rules::{
    Cell, Question, Refusal, Value as RuleValue, ValueId, ask, description, hole, require_that,
    waits,
};
use luminus_structures::Handle;
use luminus_terms::{Form, Term};

use crate::Elaborating;
use crate::forms::NodeForm;

/// What a hole stands for.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Stands {
    /// A node of the source: its statement, by its index among the
    /// statements of the file, the node, how it is read, and the names
    /// of the variables of the hole's scope.
    Node {
        statement: u32,
        node: luminus_syntax::Node,
        reading: Reading,
        locals: Locals,
    },
    /// A binder a call leaves out: the call's statement and node, and the
    /// binder's place.
    LeftOut {
        statement: u32,
        call: luminus_syntax::Node,
        binder: u32,
    },
    /// The hole it was pruned from.
    PrunedFrom(Cell),
    /// The kind of the function or function type a node of a statement
    /// writes with no mark.
    Kind {
        statement: u32,
        node: luminus_syntax::Node,
    },
    /// The type of the hole that stands for what it names, made after
    /// it, interned in the world.
    TypeOf(Handle<Stands>),
    /// The type a definition does not write: of the hole that stands for
    /// `of`, its value, the definition at `place`. It is of the sort
    /// written there.
    Unwritten {
        of: Handle<Stands>,
        place: luminus_terms::SourcePlace,
    },
}

/// How a node is read: as the value it writes, or as the type of the
/// value it writes, as a function written with its body is the signature
/// of its member; or as the value of a definition that writes no type,
/// whose type is found from it: it is read with no type expected, whatever
/// type it is checked against, so its node is read once.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Reading {
    Value,
    Signature,
    Inferred,
}

/// The names of the variables of a scope, by level: a name the source
/// gives, or none where it gives none. Interned in the world.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Locals(pub(crate) luminus_structures::Handle<Box<[Option<luminus_syntax::Token>]>>);

/// What a hole is, as its maker says: the description it is made with
/// (`luminus_rules::hole`), which lives and dies with it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Hole {
    pub stands: Stands,
    /// Where it is read.
    pub scope: Scope,
    /// The hole that is its type; none for a type hole.
    pub type_: Option<Cell>,
}

/// The term written for the node `hole` stands for, at the type asked,
/// where one is: kept once for each pair, so the node is read once. A rule
/// for each form of the syntax answers it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct NodeTerm {
    /// The hole, what it is, and the type asked, interned in the world.
    asked: Handle<(Cell, Hole, Option<Value>)>,
    /// The form of the node, the question's subject: the rule of the form
    /// answers it.
    pub form: NodeForm,
}

impl RuleValue for NodeTerm {
    fn id(self) -> ValueId {
        (self.asked, self.form.word()).id()
    }
    fn of(id: ValueId) -> NodeTerm {
        let (asked, form) = <(Handle<(Cell, Hole, Option<Value>)>, u32)>::of(id);
        NodeTerm {
            asked,
            form: NodeForm::of_word(form),
        }
    }
}

impl<'b> Elaborating<'b> {
    /// The term written for the node `hole` stands for, `entry` what
    /// its maker said it is, at `expected`.
    pub fn node_term(&self, hole: Cell, entry: Hole, expected: Option<Value>) -> NodeTerm {
        NodeTerm {
            asked: self.node_terms.intern((hole, entry, expected)),
            form: self.node_form(entry.stands),
        }
    }

    /// The hole a node term is asked of, and the type asked.
    pub fn node_asked(&self, question: NodeTerm) -> (Cell, Option<Value>) {
        let (hole, _, expected) = *self.node_terms.get(question.asked);
        (hole, expected)
    }

    /// What the hole a node term is asked of is, as its maker said.
    pub fn node_entry(&self, question: NodeTerm) -> Hole {
        self.node_terms.get(question.asked).1
    }
}

impl Question for NodeTerm {
    type Answer = Written;
    type Owner = crate::forms::Forms;
    fn subject(self) -> Option<std::any::TypeId> {
        Some(self.form.kind())
    }
    fn join(self, first: Written, second: Written) -> Option<Written> {
        (first == second).then_some(first)
    }
}

/// A term of the store that grows, as an answer: the word of its handle.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Written(pub Term);

impl RuleValue for Written {
    fn id(self) -> ValueId {
        self.0.structure().id()
    }
    fn of(id: ValueId) -> Written {
        Written(
            luminus_checker::GrowingTerms::<Cell>::term_of(u32::of(id))
                .expect("a written term is a term of the store that grows"),
        )
    }
}

/// The type of a hole being made.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum TypeOfHole {
    /// None: it is a type hole.
    None,
    /// A type hole made with it.
    Made,
    /// A hole made before it.
    Given(Cell),
    /// A type hole made with it, which stands for the type of a definition
    /// that writes none, at the place (`Stands::Unwritten`).
    Sorted(luminus_terms::SourcePlace),
}

/// A hole made at `scope`, standing for `stands`, of the type `typed`
/// says, made with what it is; a type hole made with it is made first,
/// and names what the hole stands for.
#[waits]
pub(crate) fn made<'w, 'b>(
    stands: Stands,
    (scope, typed): (Scope, TypeOfHole),
    world: &'w Elaborating<'b>,
) -> Result<Cell, Refusal> {
    let of = || world.stands.intern(stands);
    let type_stands = match typed {
        TypeOfHole::None | TypeOfHole::Given(_) => None,
        TypeOfHole::Made => Some(Stands::TypeOf(of())),
        TypeOfHole::Sorted(place) => Some(Stands::Unwritten { of: of(), place }),
    };
    let type_ = match (typed, type_stands) {
        (TypeOfHole::Given(type_), _) => Some(type_),
        (_, Some(stands)) => Some(
            hole(world.described.intern(Hole {
                stands,
                scope,
                type_: None,
            }))
            .await,
        ),
        (_, None) => None,
    };
    Ok(hole(world.described.intern(Hole {
        stands,
        scope,
        type_,
    }))
    .await)
}

/// What the maker of `hole` said it is: none where it is no hole the
/// space sees.
#[waits]
pub(crate) fn entry<'w, 'b>(hole: Cell, world: &'w Elaborating<'b>) -> Option<Hole> {
    let described: Option<Handle<Hole>> = description(hole).await;
    described.map(|described| *world.described.get(described))
}

#[waits]
pub(crate) fn infer_hole<'w, 'b>(
    question: Infer,
    world: &'w Elaborating<'b>,
) -> Result<Typed, Refusal> {
    hole_typed(world.world.inferring(question), world).await
}

#[waits]
pub(crate) fn check_hole<'w, 'b>(
    question: Check,
    world: &'w Elaborating<'b>,
) -> Result<Typed, Refusal> {
    hole_typed(world.world.checking(question), world).await
}

/// What `asked`, a question of a term that is a hole, answers.
#[waits]
fn hole_typed<'w, 'b>(asked: Asked, world: &'w Elaborating<'b>) -> Result<Typed, Refusal> {
    let checker = &world.world;
    let Some((cell, entry, type_term, in_place)) = mention(asked, world).await else {
        return Err(checker.fault(asked, Wrong::Malformed));
    };
    let expected = asked.expected();
    let type_ = match type_term {
        Some(term) => {
            let at = asked.of_term(term, Source::Written).expecting(None);
            Some(value_at(at, term, checker).await?)
        }
        None => None,
    };
    if let (Some(type_), Some(expected)) = (type_, expected) {
        require_that(same_at(asked, (type_, expected), checker)).await;
    }
    match entry.stands {
        Stands::Node { reading, .. } => {
            if !in_place {
                return Err(checker.fault(asked, Wrong::Malformed));
            }
            let read_at = match reading {
                Reading::Inferred => None,
                Reading::Value | Reading::Signature => expected,
            };
            let Written(term) = ask(world.node_term(cell, entry, read_at))
                .await
                .map_err(|refused| placed(asked, refused, world))?;
            let at = asked.of_term(term, Source::Written);
            let hole_value = value_at(asked, asked.term(), checker).await?;
            let term_value = value_at(at, term, checker).await?;
            require_that(same_at(asked, (hole_value, term_value), checker)).await;
            match expected {
                Some(_) => ask(checker.check(at)).await,
                None => ask(checker.infer(at)).await,
            }
            .map_err(|refused| placed(asked, refused, world))
        }
        Stands::LeftOut { .. }
        | Stands::PrunedFrom(_)
        | Stands::TypeOf(_)
        | Stands::Kind { .. } => {
            let type_ = expected
                .or(type_)
                .ok_or_else(|| checker.fault(asked, Wrong::Malformed))?;
            typed_alone(asked, type_, checker).await
        }
        // Where a type is written, its type is a sort written there: the
        // type a definition does not write is of the sort written at the
        // definition, where no sort of its value stands, so the sort is no
        // level its value holds.
        Stands::Unwritten { place, .. } => {
            let type_ = match expected {
                Some(expected) => expected,
                None => {
                    let sort = checker.growing().sort(None, place);
                    value_at(asked.of_term(sort, Source::Written), sort, checker).await?
                }
            };
            typed_alone(asked, type_, checker).await
        }
    }
}

/// The hole `asked`'s term mentions, its entry, the mention of its type
/// hole by the same renaming, and whether it is mentioned where it
/// stands: at a context as deep as its scope, each variable of the scope
/// in order.
#[waits]
fn mention<'w, 'b>(
    asked: Asked,
    world: &'w Elaborating<'b>,
) -> Option<(Cell, Hole, Option<Term>, bool)> {
    let checker = &world.world;
    let written = checker.growing();
    let Form::Unknown {
        unknown: cell,
        renaming,
    } = written.form(asked.term())
    else {
        return None;
    };
    let entry = entry(cell, world).await?;
    let depth = checker.depth_of(asked.context());
    let indices: Vec<u32> = renaming.iter().collect();
    let in_place = indices.len() as u32 == depth
        && indices
            .iter()
            .enumerate()
            .all(|(level, &index)| index == depth - 1 - level as u32);
    let type_term = match entry.type_ {
        Some(type_) => Some(written.unknown(depth, type_, &indices).ok()?),
        None => None,
    };
    Some((cell, entry, type_term, in_place))
}

impl Elaborating<'_> {
    /// The node of the hole `question` is asked of, where it is a question
    /// of a hole that stands for a node: `Check` or `Infer` of its mention,
    /// or the term written for it (`NodeTerm`). A conflict is placed at the
    /// innermost such question it was met under.
    pub(crate) fn node_of_question(
        &self,
        question: luminus_rules::Asked,
        described: impl Fn(Cell) -> Option<Hole>,
    ) -> Option<(u32, luminus_syntax::Node)> {
        use std::any::TypeId;
        let checker = &self.world;
        let cell = if question.question == TypeId::of::<NodeTerm>() {
            return node_of(self.node_entry(NodeTerm::of(question.value)));
        } else {
            let asked = if question.question == TypeId::of::<Check>() {
                checker.checking(Check::of(question.value))
            } else if question.question == TypeId::of::<Infer>() {
                checker.inferring(Infer::of(question.value))
            } else {
                return None;
            };
            match checker.growing().form(asked.term()) {
                Form::Unknown { unknown, .. } => unknown,
                _ => return None,
            }
        };
        described(cell).and_then(node_of)
    }

    /// The node of the hole whose two values `question` equates, where it
    /// is an `Equate` of a hole that stands for a node: where no task told
    /// the equation, a conflict met in it is placed there.
    pub(crate) fn node_of_equation(
        &self,
        question: luminus_rules::Asked,
        described: impl Fn(Cell) -> Option<Hole>,
    ) -> Option<(u32, luminus_syntax::Node)> {
        if question.question != std::any::TypeId::of::<luminus_rules::Performed<crate::Equate>>() {
            return None;
        }
        described(self.equations.get(crate::Equate::of(question.value).0).0).and_then(node_of)
    }
}

/// The node a hole stands for, where it stands for one.
pub(crate) fn node_of(entry: Hole) -> Option<(u32, luminus_syntax::Node)> {
    match entry.stands {
        Stands::Node {
            statement, node, ..
        } => Some((statement, node)),
        _ => None,
    }
}

/// `refused`, placed at the hole `asked` is of where no hole inside placed
/// it: a fault whose term is no mention of a hole is made again at this
/// one.
fn placed(asked: Asked, refused: Refusal, world: &Elaborating<'_>) -> Refusal {
    let checker = &world.world;
    let Some(fault) = checker.fault_of(refused) else {
        return refused;
    };
    let at_a_hole = fault
        .written_term()
        .is_some_and(|term| matches!(checker.growing().form(term), Form::Unknown { .. }));
    match at_a_hole {
        true => refused,
        false => checker.fault(asked, fault.wrong),
    }
}

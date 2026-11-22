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
    Asked, Check, Expected, Infer, Scope, Source, Typed, Value, Wrong, same_at, typed_alone,
    value_at,
};
use luminus_rules::{
    Cell, Question, Refusal, Value as RuleValue, ValueId, ask, hole, require_that, rule,
};
use luminus_terms::{Form, Term};

use crate::Elaborating;

/// What a hole stands for.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Stands {
    /// A node of the source: its statement, by its index among the
    /// statements of the file, and the node.
    Node {
        statement: u32,
        node: luminus_syntax::Node,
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
    /// The type of another hole.
    TypeOf(Cell),
}

/// What is kept beside a hole.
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
    pub hole: Cell,
    pub expected: Option<Value>,
}

impl RuleValue for NodeTerm {
    fn id(self) -> ValueId {
        (self.hole, Expected(self.expected)).id()
    }
    fn of(id: ValueId) -> NodeTerm {
        let (hole, Expected(expected)) = <(Cell, Expected)>::of(id);
        NodeTerm { hole, expected }
    }
}

impl Question for NodeTerm {
    type Answer = Written;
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
}

/// A hole made at `scope`, standing for `stands`, of the type `typed`
/// says; its entry, and its type's where it is made with it, written.
#[rule]
pub(crate) fn made<'w, 'b>(
    stands: Stands,
    (scope, typed): (Scope, TypeOfHole),
    world: &'w Elaborating<'b>,
) -> Result<Cell, Refusal> {
    let cell = hole().await;
    let type_ = match typed {
        TypeOfHole::None => None,
        TypeOfHole::Given(type_) => Some(type_),
        TypeOfHole::Made => {
            let type_ = hole().await;
            world.holes.fill(
                type_,
                Hole {
                    stands: Stands::TypeOf(cell),
                    scope,
                    type_: None,
                },
            );
            Some(type_)
        }
    };
    world.holes.fill(
        cell,
        Hole {
            stands,
            scope,
            type_,
        },
    );
    Ok(cell)
}

#[rule]
pub(crate) fn infer_hole<'w, 'b>(
    question: Infer,
    world: &'w Elaborating<'b>,
) -> Result<Typed, Refusal> {
    hole_typed(world.world.inferring(question), world).await
}

#[rule]
pub(crate) fn check_hole<'w, 'b>(
    question: Check,
    world: &'w Elaborating<'b>,
) -> Result<Typed, Refusal> {
    hole_typed(world.world.checking(question), world).await
}

/// What `asked`, a question of a term that is a hole, answers.
#[rule]
fn hole_typed<'w, 'b>(asked: Asked, world: &'w Elaborating<'b>) -> Result<Typed, Refusal> {
    let checker = &world.world;
    let Some((cell, entry, type_term, in_place)) = mention(asked, world) else {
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
        require_that(same_at(checker, asked, (type_, expected))).await;
    }
    match entry.stands {
        Stands::Node { .. } => {
            if !in_place {
                return Err(checker.fault(asked, Wrong::Malformed));
            }
            let Written(term) = ask(NodeTerm {
                hole: cell,
                expected,
            })
            .await?;
            let at = asked.of_term(term, Source::Written);
            let hole_value = value_at(asked, asked.term(), checker).await?;
            let term_value = value_at(at, term, checker).await?;
            require_that(same_at(checker, asked, (hole_value, term_value))).await;
            match expected {
                Some(_) => ask(checker.check(at)).await,
                None => ask(checker.infer(at)).await,
            }
        }
        Stands::LeftOut { .. } | Stands::PrunedFrom(_) | Stands::TypeOf(_) => {
            let type_ = expected
                .or(type_)
                .ok_or_else(|| checker.fault(asked, Wrong::Malformed))?;
            typed_alone(asked, type_, checker).await
        }
    }
}

/// The hole `asked`'s term mentions, its entry, the mention of its type
/// hole by the same renaming, and whether it is mentioned where it
/// stands: at a context as deep as its scope, each variable of the scope
/// in order.
fn mention(asked: Asked, world: &Elaborating<'_>) -> Option<(Cell, Hole, Option<Term>, bool)> {
    let checker = &world.world;
    let written = checker.growing();
    let Form::Unknown {
        unknown: cell,
        renaming,
    } = written.form(asked.term())
    else {
        return None;
    };
    let entry = world.hole(cell)?;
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

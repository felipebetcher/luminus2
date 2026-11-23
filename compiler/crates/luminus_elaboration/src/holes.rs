//! Holes (`scratchpad/kernel-on-machine/design.md`, Holes, and A hole
//! that stands for a node): each hole is made with what it is, its
//! description, which the engine keeps beside it; a hole that stands for
//! a node has an action of its own that writes the node; and the questions
//! the checker asks of a term that is a hole are answered here, with no
//! effect.
//!
//! - **The description** (`Hole`): what the hole stands for, its scope,
//!   and its type, a hole made with it; a type hole, a kind hole and a
//!   pruned hole's type have none, since they are compared whole and
//!   never applied.
//! - **A hole that stands for a node** is made by `made`, which posts
//!   `Elaborate` of it: so its node is read once, by the function of its
//!   form (`forms`), which writes one layer and fills the hole with it.
//! - **A question of a hole** (`Check` or `Infer` of its mention) reads
//!   its description, and first says what it knows: where a type is
//!   asked, the hole's type must fit it, a requirement that tells the
//!   type hole where nothing else has. It makes nothing and reads no node.
//!   - A hole that stands for a node is asked where it stands, its mention
//!     the variables of its scope in order; anywhere else is a fault of
//!     the elaborator. The question waits until the node's `Elaborate`
//!     fills the hole, and asks the checker's question of the term written
//!     there, as it was asked: where the term stands, whether it is its
//!     member's whole body and what it uses are properties of where it is
//!     asked, which the question carries and the hole does not. A refusal
//!     is placed at the node. Where no type is asked, the type found is
//!     required to fit the hole's type: a hole only ever inferred, as a
//!     callee, is pruned as any other, and a prune reads its type.
//!   - A hole no node gives (a binder left out, a type, a pruned hole)
//!     answers its type, or the type asked, with no use: it does not wait
//!     on its value, which unification may need its type to find. A binder
//!     left out where it runs is refused: a written binder that runs is
//!     never left out, and a token is found by the search for tokens.
//!
//! Time: O(the scope of the hole) for each question, besides what the
//! questions it asks cost.

use luminus_checker::{
    Asked, Check, Comparison, EntriesWrong, Infer, Scope, Solution, Source, Standing, Typed, Wrong,
    typed_alone, value_at,
};
use luminus_rules::{
    Acting, Action, Cell, FactRef, Refusal, Value as RuleValue, ValueId, ask, description,
    final_value, hole, post, require, waits,
};
use luminus_structures::Handle;
use luminus_terms::{Form, SourcePlace, Term};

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
    /// What the hole it was pruned from stands for, interned in the
    /// world: a pruned hole stands for the same.
    PrunedFrom(Handle<Stands>),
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

/// That the node a hole stands for is written: an action, posted where
/// the hole is made, whose function is its form's (`forms`). It carries
/// the hole and the node's place, interned in the world, so a conflict met
/// under it is placed at the node by the log alone, whether or not the
/// hole's space still stands.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Elaborate {
    pub(crate) written: Handle<(Cell, SourcePlace)>,
    /// The form of the node, its subject: the function of the form
    /// performs it.
    pub form: NodeForm,
}

impl RuleValue for Elaborate {
    fn id(self) -> ValueId {
        (self.written, self.form.word()).id()
    }
    fn of(id: ValueId) -> Elaborate {
        let (written, form) = <(Handle<(Cell, SourcePlace)>, u32)>::of(id);
        Elaborate {
            written,
            form: NodeForm::of_word(form),
        }
    }
}

impl Elaborating<'_> {
    /// What a hole stands for, said in full: the type of what, read
    /// through each type hole and each prune. A loop down the chain.
    pub(crate) fn stands_said(&self, stands: Stands) -> String {
        let mut around = Vec::new();
        let mut stands = stands;
        loop {
            stands = match stands {
                Stands::TypeOf(of) => {
                    around.push("TypeOf");
                    *self.stands.get(of)
                }
                Stands::Unwritten { of, .. } => {
                    around.push("Unwritten");
                    *self.stands.get(of)
                }
                Stands::PrunedFrom(of) => {
                    around.push("PrunedFrom");
                    *self.stands.get(of)
                }
                _ => break,
            };
        }
        let said = match stands {
            Stands::Node {
                statement, node, ..
            } => format!(
                "Node(`{}`)",
                self.syntax.statements[statement as usize].node_text(node)
            ),
            Stands::LeftOut {
                statement,
                call,
                binder,
            } => format!(
                "LeftOut(binder {binder} of `{}`)",
                self.syntax.statements[statement as usize].node_text(call)
            ),
            stands => format!("{stands:?}"),
        };
        around
            .iter()
            .rev()
            .fold(said, |inner, what| format!("{what}({inner})"))
    }

    /// What a hole a pruned one was pruned from stands for.
    pub(crate) fn origin(&self, of: Handle<Stands>) -> Stands {
        *self.stands.get(of)
    }

    /// The hole an `Elaborate` writes the node of.
    pub(crate) fn elaborated_hole(&self, action: Elaborate) -> Cell {
        self.elaborations.get(action.written).0
    }

    /// The place of the node an `Elaborate` writes.
    pub fn elaborated_place(&self, action: Elaborate) -> SourcePlace {
        self.elaborations.get(action.written).1
    }
}

impl Action for Elaborate {
    type Owner = crate::forms::Forms;
    fn subject(self) -> Option<std::any::TypeId> {
        Some(self.form.kind())
    }
}

/// The place of a node of a statement.
pub(crate) fn place_of(statement: u32, node: luminus_syntax::Node) -> SourcePlace {
    SourcePlace {
        statement,
        node: node.word(),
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
/// and names what the hole stands for. A hole that stands for a node has
/// its node written by `Elaborate`, posted here.
#[waits]
pub(crate) fn made<'w, 'b>(
    acting: Acting,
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
            hole(
                acting,
                world.described.intern(Hole {
                    stands,
                    scope,
                    type_: None,
                }),
            )
            .await,
        ),
        (_, None) => None,
    };
    let made = hole(
        acting,
        world.described.intern(Hole {
            stands,
            scope,
            type_,
        }),
    )
    .await;
    if let Stands::Node {
        statement, node, ..
    } = stands
    {
        post(Elaborate {
            written: world.elaborations.intern((made, place_of(statement, node))),
            form: world.node_form(stands),
        })
        .await;
    }
    Ok(made)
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

/// What `asked`, a question of a term that is a hole, answers: for a hole
/// that stands for a node, what the term written there answers, asked as
/// `asked` is; for any other, its type, or the type asked, which its type
/// must fit.
#[waits]
fn hole_typed<'w, 'b>(asked: Asked, world: &'w Elaborating<'b>) -> Result<Typed, Refusal> {
    let checker = &world.world;
    let Some((cell, entry, type_term, in_place)) = mention(asked, world).await else {
        return Err(checker.fault(asked, Wrong::Malformed));
    };
    if matches!(entry.stands, Stands::Node { .. }) && !in_place {
        return Err(checker.fault(asked, Wrong::Malformed));
    }
    // A written binder that runs is never left out, and a token left out
    // is found by the search for tokens alone.
    if let Stands::LeftOut {
        statement, call, ..
    } = entry.stands
    {
        let wrong = match asked.standing() {
            Standing::Erased => None,
            Standing::Runs => Some(Wrong::Entries(EntriesWrong::Count)),
            Standing::Tracked => Some(Wrong::Unwritten("a token left out")),
        };
        if let Some(wrong) = wrong {
            let place = place_of(statement, call);
            return Err(checker.node_fault(asked.member(), place, wrong));
        }
    }
    let expected = asked.expected();
    let type_ = match type_term {
        Some(term) => {
            let at = asked.of_term(term, Source::Written).expecting(None);
            Some(value_at(at, term, checker).await?)
        }
        None => None,
    };
    if let (Some(type_), Some(expected)) = (type_, expected) {
        let fits = (asked.context(), type_, expected, Comparison::Fits);
        require(checker.converts(asked, fits), &[], ()).await;
    }
    if let Some(place) = node_of(entry) {
        // In place, the hole's scope is the question's context: the term
        // written there reads as it stands.
        let Solution::Scoped(term, _) = checker.solution(final_value(FactRef::Made(cell)).await)
        else {
            return Err(checker.fault(asked, Wrong::Malformed));
        };
        let at = asked.of_term(term, Source::Written);
        let answered = match expected {
            Some(_) => ask(checker.check(at)).await,
            None => ask(checker.infer(at)).await,
        };
        let answered = answered.map_err(|refused| checker.placed_at_node(refused, place))?;
        // Where no type is asked, the type found fits the hole's type,
        // which a prune of the hole reads.
        if let (Some(type_), None) = (type_, expected) {
            let found = checker.type_found(answered);
            let fits = (asked.context(), found, type_, Comparison::Fits);
            require(checker.converts(asked, fits), &[], ()).await;
        }
        return Ok(answered);
    }
    let type_ = match (expected, type_, entry.stands) {
        (Some(expected), _, _) => expected,
        (None, Some(type_), _) => type_,
        // Where a type is written, its type is a sort written there: the
        // type a definition does not write is of the sort written at the
        // definition, where no sort of its value stands, so the sort is no
        // level its value holds.
        (None, None, Stands::Unwritten { place, .. }) => {
            let sort = checker.growing().sort(None, place);
            value_at(asked.of_term(sort, Source::Written), sort, checker).await?
        }
        (None, None, _) => return Err(checker.fault(asked, Wrong::Malformed)),
    };
    typed_alone(asked, type_, checker).await
}

/// What the hole `asked`'s term mentions is, the mention of its type hole
/// by the same renaming, and whether it is mentioned where it stands: at
/// a context as deep as its scope, each variable of the scope in order.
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

/// The node a hole stands for, where it stands for one.
pub(crate) fn node_of(entry: Hole) -> Option<SourcePlace> {
    match entry.stands {
        Stands::Node {
            statement, node, ..
        } => Some(place_of(statement, node)),
        _ => None,
    }
}

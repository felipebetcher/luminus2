//! A name, `self` and `Type`.
//!
//! - **A name** is, in this order: a variable of the hole's scope, the
//!   innermost first; a member of the block in work its statement names;
//!   what the names of the file give it, a member of another block, by
//!   the import of the frame, at a site of its own where its block has
//!   levels.
//! - **`self`** is the member of its statement.
//! - **`Type`** is a sort at a site of its own.
//!
//! A site is keyed by the node it is written at (`written_at`), so a node
//! written again stands at the same levels.
//!
//! Time: O(the variables of the scope) for a name, and a lookup.

use luminus_checker::Wrong;
use luminus_elaborator::Stands;
use luminus_rules::{Feature, Refusal, Rules, Within, waits};

use luminus_terms::{SourcePlace, Target};

use crate::Elaborating;
use crate::forms::{At, node_kinds};
use crate::holes::{NodeTerm, Written};

pub struct Mentions;
impl Feature for Mentions {}

node_kinds!(Mentions: NameForm, SelfValueForm, SortForm);

pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Mentions, R>,
) -> Within<'w, Elaborating<'b>, Mentions, impl Rules<'w, Elaborating<'b>>> {
    feature
        .answer_for::<NameForm, _, _, _>(name)
        .answer_for::<SelfValueForm, _, _, _>(self_value)
        .answer_for::<SortForm, _, _, _>(sort)
}

#[waits]
pub(crate) fn name<'w, 'b>(
    question: NodeTerm,
    world: &'w Elaborating<'b>,
) -> Result<Written, Refusal> {
    let (hole, _) = world.node_asked(question);
    let at = world
        .at(hole)
        .ok_or_else(|| world.node_fault(Wrong::Malformed))?;
    let text = at.statement.node_text(at.node);
    Ok(Written(world.name_written(
        written_at(at),
        at.locals,
        text,
    )?))
}

impl Elaborating<'_> {
    /// What the name `text`, written at `place` where the variables are
    /// `locals`, stands for.
    pub(crate) fn name_written(
        &self,
        place: SourcePlace,
        locals: crate::holes::Locals,
        text: &str,
    ) -> Result<luminus_terms::Term, Refusal> {
        let statement = place.statement;
        let written = self.world.growing();
        let source = self.syntax.statements[statement as usize];
        let names = self.locals(locals);
        let depth = names.len() as u32;
        if let Some(level) = names
            .iter()
            .rposition(|name| name.is_some_and(|name| source.token_text(name) == text))
        {
            return written
                .variable(depth, depth - 1 - level as u32)
                .map_err(|_| self.node_fault(Wrong::Malformed));
        }
        let frame = self.syntax.frame;
        let own = frame.members.iter().position(|laid| {
            !matches!(laid.kind, crate::Laying::Constructor { .. })
                && named_as(self.syntax.statements[laid.statement as usize]) == Some(text)
        });
        if let Some(index) = own {
            return Ok(
                written.mention_at(Target::Own(luminus_terms::Member::of_index(index)), None)
            );
        }
        match self.syntax.names.stands(text, statement) {
            Some(Stands::Member(block, member)) => {
                Ok(written.mention(written.import(block, *member), place))
            }
            Some(Stands::Module(_)) => Err(self.node_fault(Wrong::Unwritten("a module"))),
            Some(Stands::Failed(_)) => {
                Err(self.node_fault(Wrong::Unwritten("a name of a failed definition")))
            }
            None => Err(self.node_fault(Wrong::Unwritten("a name nothing binds"))),
        }
    }
}

/// The name a statement defines.
fn named_as(statement: luminus_syntax::Statement<'_>) -> Option<&str> {
    match statement.statement(statement.root()) {
        luminus_syntax::StatementForm::Definition { name, .. } => Some(statement.token_text(name)),
        _ => None,
    }
}

#[waits]
pub(crate) fn self_value<'w, 'b>(
    question: NodeTerm,
    world: &'w Elaborating<'b>,
) -> Result<Written, Refusal> {
    let (hole, _) = world.node_asked(question);
    let at = world
        .at(hole)
        .ok_or_else(|| world.node_fault(Wrong::Malformed))?;
    let member = world
        .syntax
        .frame
        .named(at.index)
        .ok_or_else(|| world.node_fault(Wrong::Malformed))?;
    Ok(Written(
        world.world.growing().mention_at(Target::Own(member), None),
    ))
}

#[waits]
pub(crate) fn sort<'w, 'b>(
    question: NodeTerm,
    world: &'w Elaborating<'b>,
) -> Result<Written, Refusal> {
    let (hole, _) = world.node_asked(question);
    let at = world
        .at(hole)
        .ok_or_else(|| world.node_fault(Wrong::Malformed))?;
    Ok(Written(world.world.growing().sort(None, written_at(at))))
}

/// The place in the source a node is written at, which keys the site of
/// a sort or a mention written there (`GrowingTerms::sort`).
pub(crate) fn written_at(at: At<'_>) -> SourcePlace {
    SourcePlace {
        statement: at.index,
        node: at.node.word(),
    }
}

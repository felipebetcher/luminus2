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
use luminus_rules::{Acting, Feature, Refusal, Rules, Within, waits};

use luminus_terms::{SourcePlace, Target};

use crate::Elaborating;
use crate::forms::{At, at, node_kinds, written};
use crate::holes::{Elaborate, Local};

pub struct Mentions;
impl Feature for Mentions {}

node_kinds!(Mentions: NameForm, SelfValueForm, SortForm);

pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Mentions, R>,
) -> Within<'w, Elaborating<'b>, Mentions, impl Rules<'w, Elaborating<'b>>> {
    feature
        .perform_for::<NameForm, _, _, _>(name)
        .perform_for::<SelfValueForm, _, _, _>(self_value)
        .perform_for::<SortForm, _, _, _>(sort)
}

#[waits]
pub(crate) fn name<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let text = at.statement.node_text(at.node);
    let term = world.name_written(at, text)?;
    written(at, term, acting, world).await
}

/// What a name stands for, in the order the name is looked up.
pub(crate) enum Named<'b> {
    /// A variable of the hole's scope, by its level.
    Variable(u32),
    /// A member of the block in work.
    Own(luminus_terms::Member),
    /// A member of another block.
    Imported(
        &'b std::sync::Arc<luminus_terms::Block>,
        luminus_terms::Member,
    ),
}

impl<'b> Elaborating<'b> {
    /// What the name `text`, written at the node of `at`, stands for: a
    /// variable of the scope, the innermost first; a member of the block
    /// in work its statement names; what the names of the file give it.
    pub(crate) fn named(&self, at: At<'b>, text: &str) -> Result<Named<'b>, Refusal> {
        let source = at.statement;
        if let Some(level) = self.locals(at.locals).iter().rposition(|local| {
            local
                .name()
                .is_some_and(|name| source.token_text(name) == text)
        }) {
            return Ok(Named::Variable(level as u32));
        }
        // The label of the function that is its definition's whole value
        // names the member, as `self` does.
        if whole_label(source) == Some(text)
            && let Some(member) = self.syntax.frame.named(at.index)
        {
            return Ok(Named::Own(member));
        }
        let frame = self.syntax.frame;
        let own = frame.members.iter().position(|laid| {
            !matches!(laid.kind, crate::Laying::Constructor { .. })
                && named_as(self.syntax.statements[laid.statement as usize]) == Some(text)
        });
        if let Some(index) = own {
            return Ok(Named::Own(luminus_terms::Member::of_index(index)));
        }
        match self.syntax.names.stands(text, at.index) {
            Some(Stands::Member(block, member)) => Ok(Named::Imported(block, *member)),
            Some(Stands::Module(_)) => Err(at.fault(self, Wrong::Unwritten("a module"))),
            Some(Stands::Failed(_)) => {
                Err(at.fault(self, Wrong::Unwritten("a name of a failed definition")))
            }
            None => Err(at.fault(self, Wrong::Unwritten("a name nothing binds"))),
        }
    }

    /// The term the name `text`, written at the node of `at`, stands for.
    pub(crate) fn name_written(
        &self,
        at: At<'b>,
        text: &str,
    ) -> Result<luminus_terms::Term, Refusal> {
        let written = self.world.growing();
        match self.named(at, text)? {
            Named::Variable(level) => {
                let depth = self.locals(at.locals).len() as u32;
                written
                    .variable(depth, depth - 1 - level)
                    .map_err(|_| at.fault(self, Wrong::Malformed))
            }
            Named::Own(member) => Ok(written.mention_at(Target::Own(member), None)),
            Named::Imported(block, member) => Ok(written.mention(
                Target::Imported(written.import(block, member)),
                written_at(at),
            )),
        }
    }
}

impl<'b> Elaborating<'b> {
    /// What `self` written at the node of `at` names: the innermost
    /// function around it, the join point of a function inside a body,
    /// which its scope binds, or the member its statement defines.
    pub(crate) fn self_written(&self, at: At<'b>) -> Result<luminus_terms::Term, Refusal> {
        let source = at.statement;
        let locals = self.locals(at.locals);
        let joined = locals.iter().rposition(|local| {
            matches!(local, Local::Join { node, .. }
                if source.kind(*node) == luminus_syntax::NodeKind::Function)
        });
        let written = self.world.growing();
        if let Some(level) = joined {
            let depth = locals.len() as u32;
            return written
                .variable(depth, depth - 1 - level as u32)
                .map_err(|_| at.fault(self, Wrong::Malformed));
        }
        let member = self
            .syntax
            .frame
            .named(at.index)
            .ok_or_else(|| at.fault(self, Wrong::Malformed))?;
        Ok(written.mention_at(Target::Own(member), None))
    }
}

/// The label of the function that is the whole value of the definition a
/// statement writes, under its marks.
fn whole_label(statement: luminus_syntax::Statement<'_>) -> Option<&str> {
    let luminus_syntax::StatementForm::Definition { value, .. } =
        statement.statement(statement.root())
    else {
        return None;
    };
    let mut node = value;
    loop {
        match statement.expression(node) {
            luminus_syntax::Expression::Marked { operand, .. } => node = operand,
            luminus_syntax::Expression::Function {
                name: Some(name), ..
            } => return Some(statement.token_text(name)),
            _ => return None,
        }
    }
}

/// The name a statement defines.
fn named_as(statement: luminus_syntax::Statement<'_>) -> Option<&str> {
    match statement.statement(statement.root()) {
        luminus_syntax::StatementForm::Definition { name, .. }
        | luminus_syntax::StatementForm::External { name, .. } => Some(statement.token_text(name)),
        _ => None,
    }
}

#[waits]
pub(crate) fn self_value<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let term = world.self_written(at)?;
    written(at, term, acting, world).await
}

#[waits]
pub(crate) fn sort<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let term = sort_written(at, None, false, world);
    written(at, term, acting, world).await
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
        false => written.sort(class, written_at(at)),
    }
}

/// The place in the source a node is written at, which keys the site of
/// a sort or a mention written there (`GrowingTerms::sort`).
pub(crate) fn written_at(at: At<'_>) -> SourcePlace {
    SourcePlace {
        statement: at.index,
        node: at.node.word(),
    }
}

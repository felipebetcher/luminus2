//! What a name written at a node stands for, and the mention written there
//! of a member a name, a role or a constructor's place finds: the reads
//! every form that names a member shares. Each reads the scope of the
//! hole, the frame, the names of the file and the modules of the run,
//! complete before the run: no hole and no question.
//!
//! - **A name** is, in this order: a variable of the hole's scope, the
//!   innermost first; a member of the block in work its statement names;
//!   what the names of the file give it (`paths.rs`), a member of another
//!   block, by the import of the frame, at a site of its own where its
//!   block has levels. A module stands where no value is asked, so a name
//!   of one here is LUS1010; one no scope binds is LUS1004. The label of a
//!   `type` is its former in its constructors.
//! - **`self`** is the innermost function around it, the join point of a
//!   function inside a body, or the member of its statement.
//! - **A role** is the member that plays it for the file.
//! - **A constructor** is found among those of its `type`, by its name or
//!   its place, and one of another module only where it may be written.
//!
//! A mention is keyed by the place of its node (`At::place`), so a node
//! written again stands at the same levels.
//!
//! Time: O(the variables of the scope) for a name; a lookup for the rest.

use luminus_checker::{Global, Wrong};
use luminus_names::{Role, Stands};
use luminus_rules::Refusal;
use luminus_syntax::Token;
use luminus_terms::{Declaration, Member, Read as _, Target, Term};

use crate::features::At;
use crate::holes::Local;
use crate::paths::{FileScope, OfFile};
use crate::{Elaborating, Laying, Syntax};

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
        if let Some(named) = self.named_here(at, text) {
            return Ok(named);
        }
        match self.scope_of(at).of_file(text) {
            Some(OfFile::Stands(stands)) => self.stands_written(at, stands),
            Some(OfFile::Root) => Err(at.fault(self, Wrong::ModuleWhereValueIsAsked)),
            None => Err(at.fault(self, Wrong::Unbound)),
        }
    }

    /// What the name `text`, written at the node of `at`, stands for where
    /// the scope or the block in work binds it: a variable of the scope,
    /// the innermost first; a member of the block its statement names.
    pub(crate) fn named_here(&self, at: At<'b>, text: &str) -> Option<Named<'b>> {
        let source = at.statement;
        if let Some(level) = self.locals(at.locals).iter().rposition(|local| {
            local
                .name()
                .is_some_and(|name| source.token_text(name) == text)
        }) {
            return Some(Named::Variable(level as u32));
        }
        // The label of the function that is its definition's whole value
        // names the member, as `self` does.
        if whole_label(source) == Some(text)
            && let Some(member) = self.syntax.frame.named(at.index)
        {
            return Some(Named::Own(member));
        }
        let frame = self.syntax.frame;
        // The label of a `type` names its former in its constructors, and
        // not in its parameters (`language/syntax.md`, Inductive types).
        let working = frame.members.get(self.world.scope_member(at.scope).index());
        if let Some(crate::Laying::Constructor { former, .. }) = working.map(|laid| laid.kind)
            && let crate::Laying::Former { node, .. } = frame.members[former.index()].kind
            && let luminus_syntax::Expression::Type {
                name: Some(label), ..
            } = source.expression(node)
            && source.token_text(label) == text
        {
            return Some(Named::Own(former));
        }
        let own = frame.members.iter().position(|laid| {
            !matches!(laid.kind, crate::Laying::Constructor { .. })
                && crate::frame::name_given(self.syntax.statements[laid.statement as usize])
                    == Some(text)
        });
        own.map(|index| Named::Own(luminus_terms::Member::of_index(index)))
    }

    /// What a name of the file or a path, written at the node of `at`,
    /// stands for where a value is asked: a member of another block. A
    /// module has no type (LUS1010).
    pub(crate) fn stands_written(
        &self,
        at: At<'b>,
        stands: &'b Stands,
    ) -> Result<Named<'b>, Refusal> {
        match stands {
            Stands::Member(block, member) => Ok(Named::Imported(block, *member)),
            Stands::Module(_) => Err(at.fault(self, Wrong::ModuleWhereValueIsAsked)),
            Stands::Failed(_) => Err(at.fault(self, Wrong::Unwritten(FAILED_NAME))),
        }
    }

    /// The names of the file and the modules of the run, as the statement
    /// of `at` reads them.
    pub(crate) fn scope_of(&self, at: At<'b>) -> FileScope<'b> {
        FileScope {
            names: self.syntax.names,
            program: self.syntax.program,
            before: at.index,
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
            Named::Imported(block, member) => {
                Ok(written.mention(Target::Imported(written.import(block, member)), at.place()))
            }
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

/// Whether `global` is the former of a `type`.
pub(crate) fn is_former(global: luminus_checker::Global, world: &Elaborating<'_>) -> bool {
    match world.world.imported_block(global.source) {
        None => matches!(
            world.syntax.frame.members[global.member.index()].kind,
            Laying::Former { .. }
        ),
        Some(block) => matches!(
            block.declaration(global.member),
            Some(Declaration::Former { .. })
        ),
    }
}

/// The constructor named `name` of the `type` `former`, or the one with no
/// name where `name` is none, written at the node of `at`: its mention,
/// how many parameters its `type` has, and the constructor.
pub(crate) fn constructor_in<'b>(
    at: At<'b>,
    (former, name): (Global, Option<Token>),
    world: &Elaborating<'b>,
) -> Result<(Term, u32, Member), Refusal> {
    let text = name.map(|name| at.statement.token_text(name));
    constructor_named(at, (former, text), world)
}

/// The name of the one constructor of the `type` `former`, none inside
/// where it has no name; none where it has not exactly one.
pub(crate) fn only_constructor<'b>(
    former: Global,
    world: &Elaborating<'b>,
) -> Option<Option<&'b str>> {
    match world.world.imported_block(former.source) {
        None => world.syntax.frame.only_constructor(former.member),
        Some(block) => {
            let Syntax { names, program, .. } = world.syntax;
            match names.constructors_of(program, block, former.member) {
                [only] => Some(only.name.as_deref()),
                _ => None,
            }
        }
    }
}

/// The constructor named `text`, or with no name where it is none, of the
/// `type` `former`, as `constructor_in`.
pub(crate) fn constructor_named<'b>(
    at: At<'b>,
    (former, text): (Global, Option<&str>),
    world: &Elaborating<'b>,
) -> Result<(Term, u32, Member), Refusal> {
    let checker = &world.world;
    let written = checker.growing();
    match checker.imported_block(former.source) {
        None => {
            let frame = world.syntax.frame;
            let Laying::Former { parameters, .. } = frame.members[former.member.index()].kind
            else {
                return Err(at.fault(world, Wrong::Malformed));
            };
            let member = frame.constructor(former.member, text).ok_or_else(|| {
                at.fault(world, Wrong::Unwritten("a constructor its type has not"))
            })?;
            Ok((
                written.mention_at(Target::Own(member), None),
                parameters,
                member,
            ))
        }
        Some(block) => {
            let Some(Declaration::Former { parameters, .. }) = block.declaration(former.member)
            else {
                return Err(at.fault(world, Wrong::Malformed));
            };
            let Syntax { names, program, .. } = world.syntax;
            let constructor = names
                .constructors_of(program, block, former.member)
                .iter()
                .find(|constructor| constructor.name.as_deref() == text)
                .ok_or_else(|| {
                    at.fault(world, Wrong::Unwritten("a constructor its type has not"))
                })?;
            if !names.may_write(program, block, constructor) {
                return Err(at.fault(world, Wrong::NotExported));
            }
            let target = Target::Imported(written.import(block, constructor.member));
            Ok((
                written.mention(target, at.place()),
                parameters,
                constructor.member,
            ))
        }
    }
}

/// The mention, written where the node of `at` stands, of the member that
/// plays `role` for the file; none where none does.
pub(crate) fn role_written(at: At<'_>, role: Role, world: &Elaborating<'_>) -> Option<Term> {
    let (block, member) = world.syntax.names.role_played(world.syntax.program, role)?;
    let written = world.world.growing();
    Some(written.mention(Target::Imported(written.import(block, member)), at.place()))
}

/// What a form that reads a role no declaration of the run plays for the
/// file is counted as.
pub(crate) fn missing_role(role: Role) -> &'static str {
    match role {
        Role::Equal => "a comparison where no Equal is played",
        Role::Same => "a comparison where no Same is played",
        Role::Not => "a comparison where no Not is played",
        _ => "a form whose role is not played",
    }
}

/// The mention of the constructor `number` of `former`, a `type` of
/// another block, written where the node of `at` stands; none for a `type`
/// of the block in work.
pub(crate) fn constructor_written(
    at: At<'_>,
    former: luminus_checker::Global,
    number: usize,
    world: &Elaborating<'_>,
) -> Option<Term> {
    let block = world.world.imported_block(former.source)?;
    let (names, program) = (world.syntax.names, world.syntax.program);
    let constructor = names
        .constructors_of(program, block, former.member)
        .get(number)
        .filter(|constructor| names.may_write(program, block, constructor))?;
    let written = world.world.growing();
    Some(written.mention(
        Target::Imported(written.import(block, constructor.member)),
        at.place(),
    ))
}

/// The `Unit` a function with no `->` gives (`language/syntax.md`,
/// Functions), written where the node of `at` stands.
pub(crate) fn unit_written(at: At<'_>, world: &Elaborating<'_>) -> Result<Term, Refusal> {
    role_written(at, Role::Unit, world).ok_or_else(|| at.fault(world, Wrong::Unbound))
}

/// What a mention of a definition that failed and left no type refuses
/// with: its block rests on that failure, whose error is said where it
/// failed (`said.rs`, `language/errors.md`, What a run reports).
pub(crate) const FAILED_NAME: &str = "a name of a failed definition";

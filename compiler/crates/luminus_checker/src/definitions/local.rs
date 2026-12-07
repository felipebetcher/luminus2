//! A member a block binds by name and writes over the locals it
//! mentions (`language/values.md`, What is chosen at compile time;
//! `language/syntax.md`, A `type` in a block).
//!
//! A local function that runs and has a key is compiled once for each
//! value of its keys, so it is a definition of the block of its own,
//! made where the block binds it: its first binders are the locals of
//! the scope it names, and those their types name, in the order of the
//! scope, a key staying a key and any other an erased binder. Its
//! signature is read once, where it is written, and that reading decides
//! (`read`): the member's declared type is it written back with those
//! binders before its own (`SettledSignature::over_locals`), whatever its types
//! hold, a block or a `match` among them. It is
//! lambda lifting (Johnsson, "Lambda lifting: transforming programs to
//! recursive equations", 1985; recalled, not read). Lean's auxiliary
//! definitions do the same (`Lean.Meta.Closure`, read through an agent),
//! and keep a local with a value as a `let` where checking the body
//! needed the value; here such a local is a binder as any other, since a
//! value the body needs can be written in the body at no cost, and a
//! value of the program cannot be copied, which would run it again.
//!
//! A local function the checker runs is a definition of its own too, and
//! closes over nothing: it names no local of the scope (LUS2018), so its
//! value is the same function at every call (`language/values.md`,
//! Functions the checker runs).
//!
//! A new member a block binds by name goes through `over_locals`. Its
//! name stands only as a callee (LUS2018), and a call of it is the
//! member at the locals it closes over, then at the entries written. A
//! `type` a block binds is a former over the same locals, before its
//! declared parameters, and its name and `Self` are the former at them.
//! The label of a `type` being written names it in its body as `Self`
//! does, innermost first (`TypeLabel`, a frame of the context). A member
//! written inside that body closes over the locals of each label it
//! names, as over a local it names, and the label there is the former at
//! the binders of that member that stand for them.
//!
//! A `type` that nothing binds is the same former, and its value where
//! it is written is the former at those locals. Once it has its last
//! constructor it is frozen alone (`luminus_terms`, `freeze_group`), and
//! the run keeps one block for each shape (`Check::shape_apart`,
//! `compiler/architecture.md`, A block). A shape new to the run is
//! judged as a block where it ends and admitted by what the check kept of
//! its levels so far, and from then on the check reads the sort of the
//! `type` as that block states it. It is
//! the former of a block the file reaches where one holds the shape (an
//! earlier block of the file or a module below it, never a module it
//! does not reach, which may have written the shape first), of
//! a `type` written before in the block where it is that shape, and its
//! own otherwise, set apart in the block of its shape when the block
//! freezes. One that mentions another member of the block is of its
//! cycle and stays its own. Its constructors are `public` to every
//! module, and `public` written there is LUS0005.
//!
//! Time: the names the function mentions, and for the locals its types
//! name, each mentioned local's type asked of each local in scope; the
//! signature once, and once more as a term where it is lifted; the
//! function once. A `type` that nothing binds adds the freeze of its
//! members and a lookup of their words, and where its shape is new to the
//! run the facts about levels the check kept so far. Space: one entry for each local
//! closed over.

use crate::calls::written::call_with;
use crate::functions::function::SettledSignature;
use crate::walk::root::Walking;
use luminus_abstract_syntax::{Children, FunctionWritten, Name, Node};
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::{
    Parts, Stop, Stopping, Surroundings, name as at_name, node as at_node,
};
use luminus_checker_state::context::PushedFrame;
use luminus_checker_state::roles::own;
use luminus_checker_unification::operands::Operand;
use luminus_diagnostics::{Code, Message};
use luminus_names::names::At;
use luminus_rules::CountReads;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::TypingReads;
use luminus_rules::terms::Member;
use luminus_rules::{Fresh, Local, Subject, Typed, Value};

/// A local of the scope a member closes over, which is a binder of the
/// member: its name, the local, its type there, whether it is a
/// constant, and the level of the binder that stands for it once open.
#[derive(Clone, Copy)]
pub(crate) struct Closed<'s> {
    pub(crate) name: &'s str,
    pub(crate) local: Local,
    pub(crate) type_: Value,
    constant: bool,
    pub(crate) level: Option<luminus_rules::terms::BinderLevel>,
    /// Whether the member is a `type`, whose parameters are only that:
    /// a function makes a key a key and any other erased.
    of_former: bool,
}

impl Closed<'_> {
    /// How the binder that stands for the local holds it: a key a key and
    /// any other erased, but in a `type`, whose parameters are only that.
    /// The mark, and whether it is a key.
    pub(crate) fn binder(&self) -> (Option<luminus_rules::terms::Class>, bool) {
        match self.of_former {
            true => (None, false),
            false => (
                (!self.constant).then_some(luminus_rules::terms::Class::Ghost),
                self.constant,
            ),
        }
    }
}

/// A member a block bound by name: the depth of the scope where its name
/// came in, the member, and the locals it closes over.
pub(crate) struct LocalMember<'s> {
    name: &'s str,
    depth: usize,
    member: Member,
    closed: Vec<Local>,
    /// Whether it is a `type`, whose name stands alone for the type at
    /// the locals it closes over.
    pub(crate) former: bool,
}

/// What the walk holds of the members the blocks bind by name, a part
/// of the walk's root: the locals the member being written closes over,
/// which its first binders stand for (`Closed`), and the members the
/// blocks bound by name (`LocalMember`). Marked by their lengths, and
/// the level a binder was found at by what undoes it.
#[derive(Default)]
pub(crate) struct LocalMembers<'s> {
    closed: Vec<Closed<'s>>,
    members: Vec<LocalMember<'s>>,
    levels: luminus_structures::Trail<FoundLevel>,
}

/// A level found for the binder of a local a member closes over, as what
/// undoes it.
struct FoundLevel {
    index: usize,
    before: Option<luminus_rules::terms::BinderLevel>,
}

/// Where the members bound by name stood at a mark.
pub(crate) struct LocalMembersMark {
    closed: usize,
    members: usize,
    levels: luminus_structures::TrailMark,
}

impl<'s> LocalMembers<'s> {
    /// The local the binder at `index` of the member being written stands
    /// for. O(1).
    pub(crate) fn closed(&self, index: u32) -> Closed<'s> {
        self.closed[index as usize]
    }

    /// The locals the member being written closes over before `index`.
    pub(crate) fn closed_before(&self, index: u32) -> &[Closed<'s>] {
        &self.closed[..index as usize]
    }

    /// A local a member closes over is found at `level` from here.
    pub(crate) fn closed_at(&mut self, index: usize, level: luminus_rules::terms::BinderLevel) {
        let before = self.closed[index].level.replace(level);
        self.levels.record(|| FoundLevel { index, before });
    }

    /// The member a name stands for among those bound by name, the
    /// innermost first, of those bound at `depth` of the scope or above.
    fn find(&self, name: &str, depth: usize) -> Option<&LocalMember<'s>> {
        self.members
            .iter()
            .rev()
            .find(|local| local.name == name && local.depth <= depth)
    }
}

impl luminus_structures::Part for LocalMembers<'_> {
    type Mark = LocalMembersMark;

    fn mark(&mut self) -> LocalMembersMark {
        LocalMembersMark {
            closed: self.closed.len(),
            members: self.members.len(),
            levels: self.levels.mark(),
        }
    }

    fn keep(&mut self, mark: LocalMembersMark) {
        self.levels.commit(mark.levels);
    }

    fn back(&mut self, mark: LocalMembersMark) {
        let closed = &mut self.closed;
        self.levels
            .back(mark.levels, |FoundLevel { index, before }| {
                if let Some(closed) = closed.get_mut(index) {
                    closed.level = before;
                }
            });
        self.closed.truncate(mark.closed);
        self.members.truncate(mark.members);
    }
}

/// Each `type` that nothing binds and mentions no other member of the
/// block, its former and then its constructors, with the block of its
/// shape the rules admitted when it had its last constructor, a part of
/// the walk's root: it is set apart in that block when the block freezes
/// (`unbound_type`). Marked by its length.
#[derive(Default)]
pub(crate) struct ShapesApart {
    shapes: Vec<(Vec<Member>, std::sync::Arc<luminus_rules::terms::Block>)>,
}

impl ShapesApart {
    /// What the block sets apart, where the walk is done.
    pub(crate) fn into_list(
        self,
    ) -> Vec<(Vec<Member>, std::sync::Arc<luminus_rules::terms::Block>)> {
        self.shapes
    }
}

impl luminus_structures::Part for ShapesApart {
    type Mark = usize;

    fn mark(&mut self) -> usize {
        self.shapes.len()
    }

    fn keep(&mut self, _: usize) {}

    fn back(&mut self, mark: usize) {
        self.shapes.truncate(mark);
    }
}

/// A function a block binds by name, its signature read once where it
/// is written (`function::signature`): a member of its own, or a
/// function in the body.
pub(crate) enum Function {
    Member(SettledSignature),
    InBody(SettledSignature),
}

/// Reads the signature of a function a block binds by name where code
/// runs, and says whether the function is a member of its own: what it
/// has is chosen at compile time, a result `constant U`, a key, or a
/// binder whose type is a sort or a family of types (`language/values.md`,
/// What is chosen at compile time). The admissions's rule says which binder
/// is chosen (`Check::type_chooses_at_compile_time`), asked of the
/// signature once what it leaves open is filled. A function type is a
/// type, and no member. O(the binders), beside the walk of the signature.
// tidy(decides functions_signature): the signature of a function a block binds, read where it is
// written
// tidy(decides type_chooses_at_compile_time): whether that function is a member of its own, asked
// of the one reading
pub(crate) fn read(check: &mut Walking<'_>, node: Node) -> Stopping<Function> {
    let signature =
        crate::functions::function::signature(check, node, None, None)?.settled(check)?;
    let chooses = runs_in_checker(&check.checker.here, node)
        || check
            .typing()
            .type_chooses_at_compile_time(signature.type_())?;
    Ok(match chooses {
        true => Function::Member(signature),
        false => Function::InBody(signature),
    })
}

/// Whether a function is one the checker runs: its result is written
/// `constant U`.
fn runs_in_checker(here: &luminus_checker_state::here::StatementInWork<'_>, node: Node) -> bool {
    let statement = here.statement();
    let result = match statement.expression(node).function() {
        Some(FunctionWritten::Function {
            result: Some(result),
            ..
        }) => result,
        Some(
            FunctionWritten::Function { result: None, .. }
            | FunctionWritten::Lambda { .. }
            | FunctionWritten::Type { .. },
        )
        | None => return false,
    };
    matches!(
        luminus_names::marks::marking(statement, result),
        luminus_names::marks::Marking::Constant(_)
    )
}

/// A function the checker runs that a block binds names no local of the
/// scope, nor the label of a `type` that closes over one (LUS2018): the
/// checker decides it at its end, and it is the same function wherever it
/// is called. The answer is where the first such name is written.
fn names_a_local(check: &Walking<'_>, node: Node) -> Option<At> {
    let statement = check.checker.here.statement();
    let mut first = None;
    luminus_names::blocks::walk_from(
        statement,
        node,
        &|name| {
            luminus_checker_unification::heads::local_of(&check.checker.scope, name).is_some()
                || label(check, name).is_some_and(|label| label.closed.is_some())
        },
        &mut |_, at, _| {
            first = Some(at);
            true
        },
    );
    first
}

/// The locals of the scope a part names, and those their types name, in
/// the order of the scope. The label of a `type` around it names the
/// locals that `type` closes over, since the label stands for the former
/// at them.
fn mentioned<'s>(check: &mut Walking<'s>, node: Node) -> Stopping<Vec<Closed<'s>>> {
    let statement = check.checker.here.statement();
    let mut named: Vec<&'s str> = Vec::new();
    luminus_names::blocks::walk_from(
        statement,
        node,
        &|name| {
            luminus_checker_unification::heads::local_of(&check.checker.scope, name).is_some()
                || label(check, name).is_some_and(|label| label.closed.is_some())
        },
        &mut |text, _, _| {
            if !named.contains(&text) {
                named.push(text);
            }
            false
        },
    );
    let mut closed: Vec<(usize, Closed<'s>)> = Vec::new();
    for name in named {
        let locals = match luminus_checker_unification::heads::local_of(&check.checker.scope, name)
        {
            Some((local, depth)) => vec![(depth, name, local)],
            None => label(check, name)
                .and_then(|label| label.closed)
                .map(|items| standing_for(check, &items))
                .transpose()?
                .unwrap_or_default(),
        };
        for (depth, name, local) in locals {
            if !closed.iter().any(|(_, held)| held.local == local) {
                closed.push((depth, closed_local(&mut check.checker.rules, name, local)));
            }
        }
    }
    // The locals the types of those name, until none is added.
    let scope: Vec<(usize, Option<&'s str>, luminus_rules::Local)> = check
        .checker
        .scope
        .entries()
        .iter()
        .enumerate()
        .map(|(depth, entry)| (depth, entry.name, entry.local))
        .collect();
    let mut at = 0;
    while at < closed.len() {
        let type_ = closed[at].1.type_;
        for &(depth, name, local) in &scope {
            let Some(name) = name else {
                continue;
            };
            if closed.iter().any(|(_, held)| held.local == local) {
                continue;
            }
            if check
                .checker
                .rules
                .converting()
                .names_any(type_, &[local])?
            {
                closed.push((depth, closed_local(&mut check.checker.rules, name, local)));
            }
        }
        at += 1;
    }
    closed.sort_by_key(|(depth, _)| *depth);
    Ok(closed.into_iter().map(|(_, closed)| closed).collect())
}

/// The local of the scope each binder of a member being written stands
/// for, by the items of its prefix: the depth of the binder, the name of
/// the local it closes over, and the binder.
fn standing_for<'s>(
    check: &Walking<'s>,
    items: &[luminus_checker_unification::function_drivers::Item],
) -> Stopping<Vec<(usize, &'s str, Local)>> {
    let mut locals = Vec::new();
    for item in items {
        let luminus_checker_unification::function_drivers::Item::Closed(index, _) = *item else {
            return Err(luminus_rules::Wrong::malformed().into());
        };
        let closed = check.local_members.closed(index);
        let level = closed.level.ok_or(luminus_rules::Wrong::malformed())?;
        let level =
            luminus_checker_state::checker::position_of(check.checker.scope.entries(), level)
                .ok_or(luminus_rules::Wrong::malformed())?;
        let Some(local) = check
            .checker
            .scope
            .entries()
            .get(level)
            .map(|entry| entry.local)
        else {
            return Err(luminus_rules::Wrong::malformed().into());
        };
        locals.push((level, closed.name, local));
    }
    Ok(locals)
}

fn closed_local<'s>(
    check: &mut luminus_rules::Check<'s>,
    name: &'s str,
    local: Local,
) -> Closed<'s> {
    Closed {
        name,
        local,
        type_: check.local_type(local),
        constant: check.is_constant(local),
        level: None,
        of_former: false,
    }
}

/// A function a block binds by name, `name = function ...`, that is a
/// member of its own (`read`): written at the top of the block, over the
/// locals it closes over, its signature the one read where it is
/// written, and its name the member's from here on.
pub(crate) fn function(
    check: &mut Walking<'_>,
    name: Name,
    node: Node,
    signature: SettledSignature,
) -> Stopping<()> {
    if runs_in_checker(&check.checker.here, node)
        && let Some(local) = names_a_local(check, node)
    {
        return Err(check.checker.error_found_by(
            Code::MarkDoesNotFit,
            "values.md#constants-and-keys",
            local,
            Message::new(
                "a function the checker runs that a block binds names no local of the scope: give it as an argument",
            ),
        ));
    }
    let member = crate::definitions::statement::reserve(&mut check.checker, at_node(node));
    let written = over_locals(check, (Some(name), node, false), |check, prefix| {
        // `self` and its label name the member at the binders that stand
        // for what it closes over: a function that calls itself is a
        // cycle of one, and its keys are those of each call.
        let label = check
            .checker
            .here
            .statement()
            .expression(node)
            .function()
            .and_then(FunctionWritten::label)
            .map(|label| check.checker.here.statement().text(label));
        let closed = prefix.clone();
        let names = (
            luminus_checker_state::checker::SelfValue(Some(member)),
            crate::walk::statement::SelfFunction(Some(node)),
            crate::walk::statement::SelfLabel(label.map(|label| (label, member))),
            crate::walk::statement::SelfValueClosed(Some(closed)),
        );
        luminus_structures::setting::with(check, names, |check| {
            function_member(check, member, node, prefix, signature)
        })
    });
    written.map(|_| ())
}

/// Keeps the label of a `type` in work as a part in work of the walk
/// from here, for the rest of its declaration: it outlives the function
/// that pushes it, and `label_left` pops it, which alone takes what this
/// gives (`luminus_checker_state`, `context.rs`, `PushedFrame`).
pub(super) fn label_kept<'s>(
    frames: &mut luminus_checker_state::context::Context<'s, crate::walk::root::WalkFrame<'s>>,
    label: TypeLabel<'s>,
) -> PushedFrame<TypeLabel<'s>> {
    frames.push_kept(label)
}

/// The label `kept` stands for is left.
pub(super) fn label_left<'s>(
    frames: &mut luminus_checker_state::context::Context<'s, crate::walk::root::WalkFrame<'s>>,
    kept: PushedFrame<TypeLabel<'s>>,
) -> Result<(), luminus_rules::Wrong> {
    frames.pop_kept(kept).map(drop)
}

/// The function of a member a block binds, over the binders of `prefix`.
fn function_member<'s>(
    check: &mut Walking<'s>,
    member: Member,
    node: Node,
    prefix: Vec<luminus_checker_unification::function_drivers::Item>,
    signature: SettledSignature,
) -> Stopping<Member> {
    // The signature is the member's declared type before the body is
    // read, so a call of `self` there is a call of the member.
    let mut declare = |check: &mut Walking<'s>, signature: &Typed| {
        check.checker.rules.declare(member, signature)?;
        let type_ = check.typing().value(signature)?;
        crate::definitions::statement::decide_by_type(&mut check.checker.rules, member, type_);
        Ok(())
    };
    let written =
        luminus_rules::Typing::member_inside(check, member, |check, awaited, declared| {
            // It is the whole value of a definition, where a function may
            // have keys.
            luminus_rules::Typing::definition_walk(check, |check| {
                let signature = signature.over_locals(check, prefix, declared)?;
                crate::functions::function::function_read(
                    check,
                    node,
                    (
                        crate::functions::function::Before::DeclareOnceEnded(&mut declare),
                        Some(awaited),
                    ),
                    signature,
                )
            })
        });
    let defined = written.and_then(|written| match written.signature {
        Some(_) => Ok(check
            .checker
            .rules
            .typing()
            .body_at_declared(member, written.typed)?),
        None => Err(luminus_rules::Wrong::malformed().into()),
    });
    match defined {
        Ok(defined) => {
            crate::statement_end::members_owed::member_written(check, defined)?;
            Ok(member)
        }
        Err(stop) => {
            match check.checker.rules.failed(member) {
                // The statement that binds it fails with it, and binds
                // no name to it.
                luminus_rules::FailedMember::KeepsItsType
                | luminus_rules::FailedMember::HasNoType => {}
            }
            Err(stop)
        }
    }
}

/// A `type` a block binds by name (`language/syntax.md`, A `type` inside
/// another value): a former over the locals it mentions, and those their
/// types mention, before its declared parameters; its name and `Self`
/// are the former at those locals.
pub(crate) fn type_(
    check: &mut Walking<'_>,
    name: Name,
    class: Option<luminus_rules::terms::Class>,
    node: Node,
) -> Stopping<()> {
    let at = at_name(name);
    former_over_locals(check, (Some(name), at, class, node)).map(|_| ())
}

/// A `type` that nothing binds, as the type of a field: the same former,
/// whose value where it is written is the former at the locals it closes
/// over. It belongs to no module (`types.rs`, `type_over`).
pub(crate) fn unbound_type(
    check: &mut Walking<'_>,
    class: Option<luminus_rules::terms::Class>,
    node: Node,
) -> Stopping<Typed> {
    let (member, closed) = former_over_locals(check, (None, at_node(node), class, node))?;
    let function = shaped(check, member)?;
    let subject = check.checker.rules.counting().subject();
    callee_at_locals(check, node, function, &closed, None, subject)
}

/// The former of a `type` that nothing binds, which has its last
/// constructor, by its shape: set apart with its constructors in a block
/// of its own, admitted as the block of that shape in the run
/// (`Admissions::admit_shape`). Where a block the file reaches holds it,
/// its former there; where a `type` written before in the block is that
/// shape, its former; and its own former otherwise, which is the same
/// type once the block freezes. One that mentions another member of the
/// block is in a cycle with it and stays its own.
///
/// Time: the freeze of its members and a lookup of their words; for a
/// shape new to the run, the facts about levels the check kept so far.
fn shaped<'s>(check: &mut Walking<'s>, former: Member) -> Stopping<Typed> {
    let writer = &mut check.checker.rules;
    let constructors = check
        .checker
        .members
        .own_types()
        .get(&former)
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    let group: Vec<Member> = std::iter::once(former)
        .chain(constructors.iter().map(|constructor| constructor.member))
        .collect();
    let before: Vec<(&[Member], &std::sync::Arc<luminus_rules::terms::Block>)> = check
        .shapes
        .shapes
        .iter()
        .map(|(members, block)| (members.as_slice(), block))
        .collect();
    // A shape new to the check.checker states the levels the check kept of its
    // members, and from here on the check reads the sort of the `type`
    // as the block of the shape states it.
    let Some((shown, sites)) =
        writer.shape_apart(&group, &before, check.checker.members.admissions())
    else {
        return own(&mut check.checker, former);
    };
    if let Err(refused) = shown.admitted {
        // What the block of the shape does not stand by is said at its
        // former, where no member of it is named.
        let refused = luminus_rules::Refused {
            member: refused.member.or(Some(former)),
            ..refused
        };
        let said = crate::definitions::block::admission_refused(
            refused,
            shown.blamed,
            check.checker.members.places(),
            check.checker.rules.sites_made(),
            &sites,
        );
        check.checker.said.say_all(said);
        return Err(Stop::Reported);
    }
    let block = shown.block;
    let earlier = check
        .shapes
        .shapes
        .iter()
        .find(|(_, held)| std::sync::Arc::ptr_eq(held, &block))
        .map(|(members, _)| members[0]);
    check
        .shapes
        .shapes
        .push((group, std::sync::Arc::clone(&block)));
    if let Some((held, member)) = held(check, &block) {
        return luminus_checker_state::resolve::member(&mut check.checker, held, member);
    }
    own(&mut check.checker, earlier.unwrap_or(former))
}

/// The block of a shape as a block the file reaches holds it, and its
/// former: of an earlier block of the file, or of a module below it
/// (`outside::shape`), asked as a question of the block.
// tidy(decides shape): `Names::shape`, the block of a shape, no value
fn held<'s>(
    check: &Walking<'s>,
    block: &std::sync::Arc<luminus_rules::terms::Block>,
) -> Option<(&'s std::sync::Arc<luminus_rules::terms::Block>, Member)> {
    let names: &'s luminus_names::names::Names = check.checker.members.names();
    let held = luminus_names::outside::shape(names, block)?
        .shape(std::sync::Arc::as_ptr(block) as usize)?;
    Some((held, held.members().next()?))
}

fn former_over_locals(
    check: &mut Walking<'_>,
    (name, at, class, node): (Option<Name>, At, Option<luminus_rules::terms::Class>, Node),
) -> Stopping<(Member, Vec<Local>)> {
    // What `Self` names inside is put back with the rest of where the
    // walk stood, as the member is written elsewhere (`over_locals`).
    over_locals(check, (name, node, true), |check, prefix| {
        let closed = crate::walk::statement::SelfClosed(Some(prefix.clone()));
        luminus_structures::setting::with(check, closed, |check| {
            crate::definitions::types::type_in_block(
                check,
                (at, class, node),
                (&prefix, name.is_none()),
            )
        })
    })
}

/// Writes a member at the top of the block, over the locals the node
/// mentions, by `write`, and binds its name, where it has one, to it from
/// here on. The answer is the member and the locals it closes over.
fn over_locals<'s>(
    check: &mut Walking<'s>,
    (name, node, former): (Option<Name>, Node, bool),
    write: impl FnOnce(
        &mut Walking<'s>,
        Vec<luminus_checker_unification::function_drivers::Item>,
    ) -> Stopping<Member>,
) -> Stopping<(Member, Vec<Local>)> {
    let mut closed = mentioned(check, node)?;
    for closed in &mut closed {
        closed.of_former = former;
    }
    let locals: Vec<Local> = closed.iter().map(|closed| closed.local).collect();
    let first = check.local_members.closed.len();
    check.local_members.closed.extend(closed);
    let count = check.local_members.closed.len() - first;
    let prefix: Vec<luminus_checker_unification::function_drivers::Item> = (first..first + count)
        .map(|index| {
            luminus_checker_unification::function_drivers::Item::Closed(index as u32, node)
        })
        .collect();
    // The member stands at the top of the block: no local of the body
    // is in scope, nothing is bound in front, and no loop is in work.
    let top = Surroundings::new(
        luminus_checker_state::scope::Standing {
            scope: None,
            environment: luminus_rules::Environment::EMPTY,
            surrounding: check.checker.scope.surrounding_with_no_self_value(),
        },
        Parts::Apart,
    );
    // The labels of the `type`s around name them inside it too, though
    // it is written apart from the parts in work: each at the binders of
    // this member that stand for the locals its `type` closes over. A
    // label this member does not name closes over none of its binders,
    // and is left out.
    let around: Vec<TypeLabel<'s>> = check
        .frames
        .iter::<TypeLabel<'s>>()
        .map(|(_, label)| label.clone())
        .collect();
    let mut labels = Vec::with_capacity(around.len());
    for label in around {
        let Some(items) = &label.closed else {
            labels.push(label);
            continue;
        };
        let inside: Option<Vec<luminus_checker_unification::function_drivers::Item>> =
            standing_for(check, items)?
                .into_iter()
                .map(|(_, _, local)| {
                    (first..first + count)
                        .find(|&index| check.local_members.closed[index].local == local)
                        .map(|index| {
                            luminus_checker_unification::function_drivers::Item::Closed(
                                index as u32,
                                node,
                            )
                        })
                })
                .collect();
        if let Some(inside) = inside {
            labels.push(TypeLabel {
                closed: Some(inside),
                ..label
            });
        }
    }
    // The writer stands at the top, under no refinement, as the rules
    // put it (`Check::at_top`).
    let written = luminus_rules::Typing::at_top(check, |check| {
        luminus_structures::setting::with(check, top, |check| {
            let kept: Vec<PushedFrame<TypeLabel<'s>>> = labels
                .into_iter()
                .rev()
                .map(|label| label_kept(&mut check.frames, label))
                .collect();
            let written = write(check, prefix);
            for kept in kept.into_iter().rev() {
                label_left(&mut check.frames, kept)?;
            }
            written
        })
    });
    check.local_members.closed.truncate(first);
    let member = written?;
    if let Some(name) = name {
        let depth = check.checker.scope.entries().len();
        let text = check.checker.here.statement().text(name);
        check.local_members.members.push(LocalMember {
            name: text,
            depth,
            member,
            closed: locals.clone(),
            former,
        });
    }
    Ok((member, locals))
}

/// The member a name stands for, where a block bound it so and no local
/// bound since hides it.
pub(crate) fn find<'r, 's>(check: &'r Walking<'s>, name: &str) -> Option<&'r LocalMember<'s>> {
    let found = check
        .local_members
        .find(name, check.checker.scope.entries().len())?;
    match check.checker.scope.find_depth(name) {
        Some(depth) if depth >= found.depth => None,
        _ => Some(found),
    }
}

/// A call of a member a block bound: the member at the locals it closes
/// over, then at the entries written.
pub(crate) fn called<'s>(
    check: &mut Walking<'s>,
    node: Node,
    name: &str,
    entries: Option<Children<'s>>,
    subject: Subject,
) -> Stopping<Typed> {
    let Some(local) = find(check, name) else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let (member, closed) = (local.member, local.closed.clone());
    let function = own(&mut check.checker, member)?;
    callee_at_locals(check, node, function, &closed, entries, subject)
}

/// A member at the locals it closes over, then at the entries written.
fn callee_at_locals<'s>(
    check: &mut Walking<'s>,
    node: Node,
    function: Typed,
    closed: &[Local],
    entries: Option<Children<'s>>,
    subject: Subject,
) -> Stopping<Typed> {
    let mut operands: Vec<Operand> = Vec::new();
    for &local in closed {
        let part = luminus_rules::Typing::part_apart(check, |check| {
            check.typing().variable(Fresh::NEW, local)
        })?;
        operands.push(Operand::Walked { node, part });
    }
    let entries = entries.filter(|entries| entries.into_iter().next().is_some());
    if operands.is_empty() && entries.is_none() {
        return Ok(function);
    }
    let written = match entries {
        Some(entries) => Some((
            entries,
            crate::calls::call::callee_of(&mut check.checker.rules, function.type_())?,
        )),
        None => None,
    };
    call_with(check, node, function, subject, operands, written)
}

/// A member a block bound, named where it is no callee (LUS2018).
pub(crate) fn not_called(check: &mut Checker<'_>, name: Name) -> Stop {
    check.error_found_by(
        Code::MarkDoesNotFit,
        "values.md#constants-and-keys",
        at_name(name),
        Message::new(
            "a function with a key, or one the checker runs, that a block binds stands only as a callee: it is a definition of its own",
        ),
    )
}

/// The label of a `type` being written, which names it in its body as
/// `Self` does there: the former, and the binders it is applied to first
/// where it closes over locals.
#[derive(Clone)]
pub(crate) struct TypeLabel<'s> {
    pub(super) name: &'s str,
    pub(crate) former: Member,
    pub(crate) closed: Option<Vec<luminus_checker_unification::function_drivers::Item>>,
}

/// The label of a `type` being written that a name is, where no binder
/// hides it: the innermost of that name.
pub(crate) fn label<'s>(check: &Walking<'s>, name: &str) -> Option<TypeLabel<'s>> {
    if check.checker.scope.find(name).is_some() {
        return None;
    }
    check
        .frames
        .iter::<TypeLabel<'s>>()
        .map(|(_, label)| label)
        .find(|label| label.name == name)
        .cloned()
}

/// `Self` inside a `type` a block binds: the former at the binders that
/// stand for the locals it closes over, then at the entries written.
pub(crate) fn self_called<'s>(
    check: &mut Walking<'s>,
    node: Node,
    entries: Option<Children<'s>>,
    subject: Subject,
) -> Stopping<Typed> {
    let former = check
        .checker
        .scope
        .self_type()
        .ok_or(luminus_rules::Wrong::malformed())?;
    let closed = check
        .statement_walk
        .self_closed()
        .cloned()
        .unwrap_or_default();
    member_at(check, node, (former, &closed), entries, subject)
}

/// A member a block binds named in its body, a `type` by `Self` or by
/// its label and a function by `self` or by its label: the member at
/// the binders that stand for the locals it closes over, then at the
/// entries written.
pub(crate) fn member_at<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (former, closed): (
        Member,
        &[luminus_checker_unification::function_drivers::Item],
    ),
    entries: Option<Children<'s>>,
    subject: Subject,
) -> Stopping<Typed> {
    let mut levels = Vec::new();
    for item in closed {
        let luminus_checker_unification::function_drivers::Item::Closed(index, _) = *item else {
            return Err(luminus_rules::Wrong::malformed().into());
        };
        let level = check
            .local_members
            .closed(index)
            .level
            .and_then(|level| {
                luminus_checker_state::checker::position_of(check.checker.scope.entries(), level)
            })
            .ok_or(luminus_rules::Wrong::malformed())?;
        levels.push(level);
    }
    let mut operands: Vec<Operand> = Vec::new();
    for level in levels {
        let local = check.checker.scope.entries()[level].local;
        let part = luminus_rules::Typing::part_apart(check, |check| {
            check.typing().variable(Fresh::NEW, local)
        })?;
        operands.push(Operand::Walked { node, part });
    }
    let function = own(&mut check.checker, former)?;
    let entries = entries.filter(|entries| entries.into_iter().next().is_some());
    if operands.is_empty() && entries.is_none() {
        return Ok(function);
    }
    let written = match entries {
        Some(entries) => Some((
            entries,
            crate::calls::call::callee_of(&mut check.checker.rules, function.type_())?,
        )),
        None => None,
    };
    call_with(check, node, function, subject, operands, written)
}

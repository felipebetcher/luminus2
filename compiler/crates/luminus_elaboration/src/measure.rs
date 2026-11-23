//! The measure of the core against the elaborator of today
//! (`scratchpad/kernel-on-machine/design.md`, The measure): the core
//! elaborates the statements of a block with the same names and imported
//! blocks, freezes what it told, and the checker admits that block as it
//! admits any; where both stand, the two frozen terms are compared and the
//! first node where they part is named. The language decides which is
//! right; the measure only finds the place.
//!
//! Time: the run of the core, the check of the block it froze, and one
//! walk of each pair of terms compared.

use std::ops::Range;
use std::sync::Arc;

use luminus_checker::{World, Wrong};
use luminus_elaborator::{Names, Program};
use luminus_machine::{Ending, Failure, Machine};
use luminus_rules::{Order, Refusal, Value as _, asked};
use luminus_syntax::Statement;
use luminus_terms::{
    Block, Declaration, Form, Measure, Member, Read, Target, Term, TermBuilder, WrittenSites,
};

use crate::frame::{Frame, Laying};
use crate::{Elaborating, Syntax, block_question, language};

/// What the core says of a definition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoreSaid {
    Stands,
    /// Refused, with what was wrong and the bytes of its node where it is
    /// placed at one.
    Refused {
        wrong: String,
        bytes: Option<Range<u32>>,
    },
    /// A form no rule reads yet, by its name.
    Apart(&'static str),
    /// The run ended for a reason of its own.
    Stopped(String),
}

/// What the measure says of one statement of a block.
#[derive(Clone, Debug)]
pub struct Measured {
    /// The statement, by its index among the statements of the file.
    pub statement: u32,
    pub core: CoreSaid,
    /// Whether the checker admits the block the core froze; none where
    /// the core froze none.
    pub admitted: Option<Result<(), String>>,
    /// Where today's block and the core's both stand: none where the
    /// terms are the same, or the first node where they part.
    pub parts: Option<Option<String>>,
}

/// The measure of the block of the statements `block` among `statements`,
/// against today's frozen block, `today`, where it has one.
pub fn measure(
    statements: &[Statement<'_>],
    block: &[u32],
    (names, program): (&Names, &Program),
    today: Option<&Arc<Block>>,
) -> Vec<Measured> {
    // The list each definition goes down by is found by a search the core
    // does not run yet: it is today's.
    let today_frame = today.map(|_| Frame::of(statements, block, &|_| Vec::new()));
    let order = |statement: u32| -> Vec<Measure> {
        let (Some(today), Some(frame)) = (today, &today_frame) else {
            return Vec::new();
        };
        if frame.members.len() != today.members().count() {
            return Vec::new();
        }
        frame
            .members
            .iter()
            .position(|laid| laid.statement == statement && laid.kind == Laying::Definition)
            .and_then(|index| today.termination(Member::of_index(index)))
            .map(|termination| termination.order.to_vec())
            .unwrap_or_default()
    };
    let frame = Frame::of(statements, block, &order);
    let world = Elaborating::new(
        World::in_work(&frame.block, Order::Any),
        Syntax {
            statements,
            frame: &frame,
            names,
            program,
        },
    );
    let question = block_question(Order::Any);
    let mut machine = Machine::conduct(language(), &world, &[asked(question)]);
    let ending = machine.run(u64::MAX);
    let stopped = |why: String| {
        block
            .iter()
            .map(|&statement| Measured {
                statement,
                core: CoreSaid::Stopped(why.clone()),
                admitted: None,
                parts: None,
            })
            .collect()
    };
    if matches!(ending, Ending::Faulted) {
        return stopped(format!("{:?}", machine.fault()));
    }
    let said = match machine.verdict(asked(question)) {
        Some(Ok(answer)) => world
            .world()
            .members_said(luminus_checker::Elaborated::of(answer))
            .to_vec(),
        Some(Err(refusal)) => return stopped(said_of(refusal, None, &machine, &world).describe()),
        None => return stopped(format!("{ending:?}")),
    };
    let frozen = freeze(&world, (&frame, &said), &order);
    let admitted = frozen
        .as_ref()
        .map(|frozen| match luminus_checker::admit_described(frozen) {
            (luminus_checker::Verdict::Admitted, _) => Ok(()),
            (_, described) => Err(described),
        });
    block
        .iter()
        .map(|&statement| {
            let members: Vec<Member> = frame
                .members
                .iter()
                .enumerate()
                .filter(|(_, laid)| laid.statement == statement)
                .map(|(index, _)| Member::of_index(index))
                .collect();
            let core = members
                .iter()
                .find_map(|member| {
                    said[member.index()]
                        .map(|refused| said_of(refused, Some(*member), &machine, &world))
                })
                .unwrap_or(CoreSaid::Stands);
            let parts = match (&core, today, &frozen) {
                (CoreSaid::Stands, Some(today), Some(frozen))
                    if today.members().count() == frame.members.len() =>
                {
                    Some(
                        members
                            .iter()
                            .find_map(|member| parted(today, frozen, *member)),
                    )
                }
                (CoreSaid::Stands, Some(_), Some(_)) => Some(Some("the members".to_owned())),
                _ => None,
            };
            Measured {
                statement,
                core,
                admitted: admitted.clone(),
                parts,
            }
        })
        .collect()
}

impl CoreSaid {
    fn describe(&self) -> String {
        format!("{self:?}")
    }
}

/// What a refusal of a member says: a conflict is the first failure of
/// the run whose fault names the member. Its place is the node of the
/// hole its term mentions; else of the innermost question of a hole that
/// stands for a node that the conflict was met under; else of the hole of
/// the equation it was met in; a field that is not positive, at the
/// field.
fn said_of<'w, R: luminus_rules::Rules<'w, Elaborating<'w>>>(
    refusal: Refusal,
    member: Option<Member>,
    machine: &Machine<'w, Elaborating<'w>, R>,
    world: &'w Elaborating<'w>,
) -> CoreSaid {
    let checker = world.world();
    let found = checker
        .fault_of(refusal)
        .map(|fault| (fault, None))
        .or_else(|| {
            machine
                .failures()
                .iter()
                .enumerate()
                .filter_map(|(index, (_, failure))| match failure {
                    Failure::Unmet {
                        given: Err(given), ..
                    }
                    | Failure::Required(given)
                    | Failure::Refused(given) => {
                        checker.fault_of(*given).map(|fault| (fault, Some(index)))
                    }
                    _ => None,
                })
                .find(|(fault, _)| member.is_none() || fault.member == member)
        });
    let Some((fault, logged)) = found else {
        let failures: Vec<String> = machine
            .failures()
            .iter()
            .take(3)
            .map(|(_, failure)| format!("{failure:?}"))
            .collect();
        return CoreSaid::Stopped(format!("{refusal:?} {}", failures.join("; ")));
    };
    if let Wrong::Unwritten(form) = fault.wrong {
        return CoreSaid::Apart(form);
    }
    let at_hole = fault
        .written_term()
        .and_then(|term| match checker.growing().form(term) {
            Form::Unknown { unknown, .. } => world.node_of_hole(unknown),
            _ => None,
        });
    let under = || {
        let index = logged?;
        machine
            .failed_under(index)
            .find_map(|question| world.node_of_question(question))
            .or_else(|| {
                machine
                    .failed_under(index)
                    .find_map(|question| world.node_of_equation(question))
            })
    };
    let at_field = || match (fault.wrong, fault.member) {
        (Wrong::NotPositive { field }, Some(member)) => field_node(world, member, field),
        _ => None,
    };
    let bytes = at_hole
        .or_else(under)
        .or_else(at_field)
        .map(|(statement, node)| world.syntax().statements[statement as usize].node_bytes(node));
    CoreSaid::Refused {
        wrong: wrong_name(fault.wrong),
        bytes,
    }
}

/// The node of the field at `field` among the fields of the constructor
/// `member`, or of its result where none is given.
fn field_node(
    world: &Elaborating<'_>,
    member: Member,
    field: Option<u32>,
) -> Option<(u32, luminus_syntax::Node)> {
    let laid = world.syntax().frame.members.get(member.index())?;
    let Laying::Constructor { node, .. } = laid.kind else {
        return None;
    };
    let statement = world.syntax().statements[laid.statement as usize];
    let declared = statement.constructor(node);
    let at = match field {
        Some(field) => declared.fields.into_iter().flatten().nth(field as usize)?,
        None => declared.result.unwrap_or(node),
    };
    Some((laid.statement, at))
}

/// The name of what was wrong, with no value it holds.
fn wrong_name(wrong: Wrong) -> String {
    let written = format!("{wrong:?}");
    let end = written
        .find(|c: char| !c.is_alphanumeric())
        .unwrap_or(written.len());
    match wrong {
        Wrong::RestsOn(member) => format!("RestsOn({})", member.index()),
        _ => written[..end].to_owned(),
    }
}

/// What a member leaves in the block the core freezes
/// (`language/errors.md`, What a run reports): its declaration where its
/// statement stood. A member fails with its statement, which gives one
/// error. A `type` that failed after its parameters keeps the type they
/// give, with no constructor, and its constructors bind their names to
/// nothing (`Ok(None)`), as does a member that failed with no type. A
/// definition that failed keeps its declared type, assumed, which no
/// declaration of a frozen block holds: there is no frozen block (`Err`).
fn left(
    member: Member,
    (frame, said): (&Frame, &[Option<Refusal>]),
    world: &Elaborating<'_>,
) -> Result<Option<Declaration>, ()> {
    let statement = frame.members[member.index()].statement;
    let failed = frame
        .members
        .iter()
        .zip(said)
        .any(|(laid, refused)| laid.statement == statement && refused.is_some());
    match (world.frozen(member), failed) {
        (None, _) | (Some(Declaration::Constructor { .. }), true) => Ok(None),
        (Some(Declaration::Definition { .. }), true) | (Some(Declaration::Declared { .. }), _) => {
            Err(())
        }
        (declaration, _) => Ok(declaration),
    }
}

/// The block the core froze: what each member leaves (`left`), written
/// into a builder laid as the frame is. A member that leaves nothing is
/// declared of the type `()`, which nothing mentions, since what mentions
/// it rests on its failure.
fn freeze(
    world: &Elaborating<'_>,
    (frame, said): (&Frame, &[Option<Refusal>]),
    order: &dyn Fn(u32) -> Vec<Measure>,
) -> Option<Block> {
    let growing = world.world().growing();
    let mut builder = TermBuilder::new();
    for _ in &frame.members {
        builder.reserve();
    }
    let declarations: Vec<Option<Declaration>> = (0..frame.members.len())
        .map(|index| left(Member::of_index(index), (frame, said), world))
        .collect::<Result<_, ()>>()
        .ok()?;
    // The sites of the store, numbered as freezing first meets each.
    let mut sites = WrittenSites::default();
    let write = |into: (&mut TermBuilder, &mut WrittenSites), term: Term| {
        growing
            .write_into(into, term, &mut |_| None, &mut |_| None)
            .ok()
    };
    for (index, declaration) in declarations.iter().enumerate() {
        let member = Member::of_index(index);
        let Some(declaration) = declaration else {
            let nothing = builder.tuple_type(&[]);
            builder.external(member, nothing);
            continue;
        };
        match *declaration {
            Declaration::Former {
                type_,
                parameters,
                tag,
            } => {
                let type_ = write((&mut builder, &mut sites), type_)?;
                builder.former(member, type_, parameters, tag);
            }
            Declaration::Constructor { type_, former, .. } => {
                let type_ = write((&mut builder, &mut sites), type_)?;
                builder.constructor(member, former, type_);
            }
            _ => {}
        }
    }
    let definitions: Vec<(Member, Term, Term, u32)> = declarations
        .iter()
        .enumerate()
        .filter_map(|(index, declaration)| match (*declaration)? {
            Declaration::Definition { type_, body } => Some((
                Member::of_index(index),
                type_,
                body,
                frame.members[index].statement,
            )),
            _ => None,
        })
        .collect();
    let orders: Vec<Vec<Measure>> = definitions.iter().map(|d| order(d.3)).collect();
    let holds = Box::default();
    let ending = |at: usize| (definitions[at].0, &orders[at][..], Box::clone(&holds));
    match definitions.len() {
        0 => {}
        1 => {
            let (member, type_, body, _) = definitions[0];
            let (type_, body) = (
                write((&mut builder, &mut sites), type_)?,
                write((&mut builder, &mut sites), body)?,
            );
            builder.define(member, type_, body);
            builder.close_cycle(&[ending(0)]);
        }
        _ => {
            for &(member, type_, _, _) in &definitions {
                let type_ = write((&mut builder, &mut sites), type_)?;
                builder.declare_ahead(member, type_);
            }
            for &(member, type_, body, _) in &definitions {
                let (type_, body) = (
                    write((&mut builder, &mut sites), type_)?,
                    write((&mut builder, &mut sites), body)?,
                );
                builder.define(member, type_, body);
            }
            let cycle: Vec<_> = (0..definitions.len()).map(ending).collect();
            builder.close_cycle(&cycle);
        }
    }
    builder.freeze().ok()
}

/// The first node where the declarations of `member` in today's block and
/// the core's part, where they do.
fn parted(today: &Block, core: &Block, member: Member) -> Option<String> {
    let (Some(today_declared), Some(core_declared)) =
        (today.declaration(member), core.declaration(member))
    else {
        return Some(format!(
            "member {}: a declaration on one side",
            member.index()
        ));
    };
    let pairs: Vec<(&str, Term, Term)> = match (today_declared, core_declared) {
        (
            Declaration::Definition { type_: a, body: b },
            Declaration::Definition { type_: c, body: d },
        ) => vec![("type", a, c), ("body", b, d)],
        (Declaration::Former { type_: a, .. }, Declaration::Former { type_: c, .. })
        | (Declaration::Constructor { type_: a, .. }, Declaration::Constructor { type_: c, .. }) => {
            vec![("type", a, c)]
        }
        _ => {
            return Some(format!(
                "member {}: the kind of its declaration",
                member.index()
            ));
        }
    };
    pairs.into_iter().find_map(|(what, a, b)| {
        compared(
            today,
            core,
            (a, b),
            &mut format!("member {}: {what}", member.index()),
        )
    })
}

/// The first node where `left` of `today` and `right` of `core` part,
/// named by the path to it, where they do. Sites and names are no part of
/// the comparison. A loop over a stack of the pairs still to compare,
/// each with its path, so a deep term nests nothing.
fn compared(
    today: &Block,
    core: &Block,
    (left, right): (Term, Term),
    path: &str,
) -> Option<String> {
    let mut pending = vec![(left, right, path.to_owned())];
    while let Some((left, right, path)) = pending.pop() {
        let (left_head, left_parts) = head(today, left);
        let (right_head, right_parts) = head(core, right);
        if left_head != right_head || left_parts.len() != right_parts.len() {
            return Some(format!("{path}: today {left_head}, the core {right_head}"));
        }
        // The first part is compared first: pushed last.
        for (index, (left, right)) in left_parts.into_iter().zip(right_parts).enumerate().rev() {
            pending.push((left, right, format!("{path}.{left_head}[{index}]")));
        }
    }
    None
}

/// What a node is, with no part, and its parts in order.
fn head(block: &Block, term: Term) -> (String, Vec<Term>) {
    let target = |target: Target| match target {
        Target::Own(member) => format!("own {}", member.index()),
        Target::Imported(import) => {
            let (imported, member) = block.imported(import);
            format!("{:p}/{}", Arc::as_ptr(imported), member.index())
        }
    };
    match block.form(term) {
        Form::Variable(index) => (format!("Variable({index})"), Vec::new()),
        Form::Mention(at, _) => (format!("Mention({})", target(at)), Vec::new()),
        Form::Sort(class, _) => (format!("Sort({class:?})"), Vec::new()),
        Form::FunctionType {
            kind,
            binders,
            result,
        } => {
            let mut parts: Vec<Term> = (0..binders.len())
                .map(|index| binders.get(index).type_)
                .collect();
            parts.push(result);
            (format!("FunctionType({kind:?}, {})", binders.len()), parts)
        }
        Form::Function {
            kind,
            binders,
            body,
        } => {
            let mut parts: Vec<Term> = (0..binders.len())
                .map(|index| binders.get(index).type_)
                .collect();
            parts.push(body);
            (format!("Function({kind:?}, {})", binders.len()), parts)
        }
        Form::Application {
            function,
            arguments,
        } => {
            let mut parts = vec![function];
            parts.extend((0..arguments.len()).map(|index| arguments.get(index)));
            (format!("Application({})", arguments.len()), parts)
        }
        Form::Match {
            scrutinee,
            motive,
            branches,
            default,
            ..
        } => {
            let mut parts = vec![scrutinee, block.branch_form(motive).body];
            let numbers: Vec<u32> = branches.iter().map(|(number, _)| number).collect();
            parts.extend(
                branches
                    .iter()
                    .map(|(_, branch)| block.branch_form(branch).body),
            );
            parts.extend(default.map(|branch| block.branch_form(branch).body));
            (
                format!("Match({numbers:?}, default {})", default.is_some()),
                parts,
            )
        }
        Form::TupleType { binders } => (
            format!("TupleType({})", binders.len()),
            (0..binders.len())
                .map(|index| binders.get(index).type_)
                .collect(),
        ),
        Form::Tuple { fields } => (
            format!("Tuple({})", fields.len()),
            (0..fields.len()).map(|index| fields.get(index)).collect(),
        ),
        Form::Projection { value, field } => (format!("Projection({field})"), vec![value]),
        Form::Number {
            type_,
            negative,
            magnitude,
        } => (format!("Number({negative}, {magnitude:?})"), vec![type_]),
        other => {
            let written = format!("{other:?}");
            let end = written
                .find(|c: char| !c.is_alphanumeric())
                .unwrap_or(written.len());
            (written[..end].to_owned(), Vec::new())
        }
    }
}

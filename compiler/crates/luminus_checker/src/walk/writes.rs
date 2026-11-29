//! A write to a local, a part that writes, and the ends of a part
//! (`language/syntax.md`, Blocks; `language/values.md`, `loop`).
//!
//! **A write** `mutable x = e;` binds a new local of the name `x`, of the
//! type of the local it hides read over the current values of the names
//! the loops and parts in work write (`telescoped`), for the rest of its
//! block. A part of a
//! statement that writes a local bound outside it, a block or a `match`,
//! gives the tuple of the values its writes leave and of its own value,
//! and the statement in front opens it: the names written are bound again
//! for the rest of the block, as a branch of `match` would hand them on.
//! So values flow through terms, and the sequence stays flat. Which names
//! a part writes is read once for each statement, by the walk that reads
//! what it mentions (`luminus_names`, `blocks.rs`, `writes`).
//!
//! A write binds a constant where the local it hides is one. A part that
//! writes a constant binds it again as a constant after it, and a loop
//! that writes one gives its join point a constant binder, which the
//! rules refuse (LUS2034). A write through a path, `mutable
//! p.dereference = e;` or `mutable a[i] = e;`, writes the place the path
//! names (`walk/places.rs`): the cell and not the local `p`
//! (`written_locals`), its access left out for the search.
//!
//! The types of a loop, and the value of each part in work while its
//! body is walked (`under_binders`), are written over its binders in
//! place of the locals they stand for, as its body reads them
//! (`Rebinding`).
//!
//! **An end** of a part is a block whose value is the part's. Which part
//! a block ends is read from the walk by the block's node, never from the
//! type it is checked against (`hand_on`): a part in work begins at its
//! node, a `match` hands what it ends on to each branch, a block to a
//! value that is a block, a `match` or a loop that jumps, a binding with
//! `else` to its other branches, and a join point to its body. This is
//! the destination rustc's MIR builder threads through each expression it
//! lowers. At an end, a call of a loop or
//! `name.break(e)` is a jump, of the result of the loop; any other value
//! is the tuple of the current values of the names written and carried
//! and of that value (`exit`). A jump anywhere else in code that runs is
//! LUS5002.
//!
//! Not read yet: a write through a field or an index other than those
//! above; a token in a field of a local a loop carries, given back by a
//! use of that field, which the call does not carry as the whole local
//! (`carried_operand`).
//!
//! Time: for each part that writes, its tuple, and one statement in
//! front. Space: one entry for each part in work.

use luminus_diagnostics::{Code, Message};
use luminus_rules::{BinderPart, DefaultPart, Expected, Fresh, Standing, Subject, Typed, Value};
use luminus_syntax::{Children, Node, NodeKind, Postfix, Token};

use crate::asking::heads::standing;
use crate::asking::operands::Operand;
use crate::state::checker::{Stop, Stopping, node as at_node, token as at_token};
use crate::tokens::checked::{stand_at, unknown_type};
use crate::walk::expression::call_with;
use crate::walk::front;
use crate::walk::labels::{jumps_out, label};
use crate::walk::layer::Walking;
use crate::walk::loops::{Handed, InWork, current_standing, handed_type, of_a_cell, used_once};
use luminus_structures::Map;

/// A part in work whose ends give what it writes.
pub(crate) struct Ends<'s> {
    /// The tuple type of its result.
    pub(crate) result: Expected,
    /// The names its ends give the current values of, written then
    /// carried, before and after the value.
    pub(crate) written: Vec<&'s str>,
    pub(crate) carried: Vec<Handed<'s>>,
    /// The type of its value.
    pub(crate) value: Value,
    /// Where it is a label's entry: the label, which each end that
    /// does not jump calls, and the part in work at whose end the
    /// label's sequence stands, so that a jump of that part's stands at
    /// an end of this one too.
    pub(crate) label: Option<(luminus_rules::Local, usize)>,
    /// How deep the scope was where it began: a cell bound deeper ends
    /// at each of its ends.
    pub(crate) depth: usize,
    /// Where its ends meet as those of a `match`, its place among
    /// `CheckerState::meetings` (`walk/meetings.rs`).
    pub(crate) meeting: Option<usize>,
    /// The nodes it was handed on to, each with the part it ended before,
    /// given back where this one ends (`hand_on`).
    pub(crate) tails: Vec<(Node, Option<usize>)>,
}

impl Ends<'_> {
    /// How deep the scope was where the part began.
    pub(crate) fn depth(&self) -> usize {
        self.depth
    }

    /// The type of its value.
    pub(crate) fn value(&self) -> Value {
        self.value
    }

    /// Where its ends meet as those of a `match`.
    pub(crate) fn meeting(&self) -> Option<usize> {
        self.meeting
    }
}

/// Of the names a part writes, those read after it: written in what
/// follows the part on its way out of the body of the function in work,
/// or handed on by a loop or a part in work around it, at a call or an
/// end. What follows a part is what follows it in each form around it:
/// the items after it in a block, the parts after it in any other form,
/// and nothing of the other branches of a `match`, nor of the block an
/// exit of a binding with `else` leaves. A name read on no way out of a
/// part is not handed out of it, so a value used once that its value
/// takes is not taken twice. A constant is handed out whether read or
/// not, since where the paths meet the checker computes it. O(the forms around the part, and the log
/// of the places of each name), beside the places and the parents of
/// the statement, read once.
pub(crate) fn read_after<'s>(
    check: &mut Walking<'s>,
    node: Node,
    names: &[&'s str],
) -> Vec<&'s str> {
    let run = &mut check.below.state;
    let statement = run.statement();
    let body = check.of_statement.body.unwrap_or_else(|| statement.root());
    let (places, parents) = check
        .of_statement
        .name_places
        .get_or_insert_with(|| places_of(statement));
    let end =
        |node: Node| (statement.first_token(node).index() + statement.token_count(node)) as u32;
    // The ranges of tokens that follow the part on its way out.
    let mut after = Vec::new();
    let (mut at, mut leaving) = (node, false);
    while at != body {
        let Some(parent) = parents[at.index()] else {
            break;
        };
        match statement.kind(parent) {
            // The other branches of a `match` do not follow one.
            NodeKind::Match if statement.kind(at) == NodeKind::Branch => {}
            // An exit of a binding with `else` leaves the block of the
            // binding.
            NodeKind::Binding if statement.kind(at) == NodeKind::Branch => leaving = true,
            NodeKind::Block if leaving => leaving = false,
            _ => after.push((end(at), end(parent))),
        }
        at = parent;
    }
    let follows = |name: &str| {
        places.get(name).is_some_and(|places| {
            after.iter().any(|&(from, until)| {
                let first = places.partition_point(|&place| place < from);
                places.get(first).is_some_and(|&place| place < until)
            })
        })
    };
    // An end of a part in work hands out what it writes, and a call of a
    // loop in work that follows passes all it writes and carries.
    let handed_on = |name: &str| {
        run.context()
            .iter::<Ends>()
            .any(|(_, ends)| ends.written.contains(&name) || carries(&ends.carried, name))
            || run.context().iter::<InWork>().any(|(_, in_work)| {
                (in_work.written.contains(&name) || carries(&in_work.carried, name))
                    && follows(in_work.name)
            })
    };
    // A constant written is handed out whether read or not: where the
    // paths meet the checker computes it, which a branch it cannot decide
    // stops (`language/values.md`, Constants that change).
    let constant = |check: &Walking<'s>, name: &str| matches!(local_of(check, name), Some((Value::Local(local), _)) if check.is_constant(local));
    let read: Vec<bool> = names
        .iter()
        .map(|name| follows(name) || handed_on(name))
        .collect();
    let mut read: Vec<bool> = names
        .iter()
        .zip(read)
        .map(|(name, read)| read || constant(check, name))
        .collect();
    // A name read after whose type names another of them hands that one
    // out too: after the part its type reads the value the other had at
    // the same end (`language/values.md`, `loop`, After the loop).
    let mut work: Vec<usize> = (0..names.len()).filter(|&at| read[at]).collect();
    while let Some(at) = work.pop() {
        let Ok(type_) = type_of(check, names[at]) else {
            continue;
        };
        let Ok(named) = check.locals_named(type_) else {
            continue;
        };
        for (other, name) in names.iter().enumerate() {
            if !read[other]
                && matches!(local_of(check, name), Some((Value::Local(local), _)) if named.contains(&local))
            {
                read[other] = true;
                work.push(other);
            }
        }
    }
    names
        .iter()
        .zip(read)
        .filter_map(|(name, read)| read.then_some(*name))
        .collect()
}

/// Whether a local handed on is read by a name.
fn carries(carried: &[Handed<'_>], name: &str) -> bool {
    carried.iter().any(|handed| handed.name == Some(name))
}

/// Of what a loop carries, what it hands out: the access to each cell,
/// which the end of the cell takes, each local read after it by its name
/// (`read_after`), and each local not used once whose type
/// names one handed out, so that a fact of the scope after the loop
/// reads the value handed out. In the order of the scope.
pub(crate) fn handed_out<'s>(
    check: &mut Walking<'s>,
    node: Node,
    carried: &[Handed<'s>],
) -> Stopping<Vec<Handed<'s>>> {
    let named: Vec<&'s str> = carried.iter().filter_map(|handed| handed.name).collect();
    let read = read_after(check, node, &named);
    let mut out = Vec::new();
    let mut locals = Vec::new();
    for &handed in carried {
        if handed.cell {
            out.push(handed);
            continue;
        }
        let local = standing(check, handed)?;
        let taken = match handed.name {
            _ if handed.token && of_a_cell(check, local)? => true,
            Some(name) if read.contains(&name) => true,
            _ => {
                !used_once(check, local) && {
                    let type_ = check.local_type(local);
                    check.names_any(type_, &locals)?
                }
            }
        };
        if taken {
            out.push(handed);
            locals.push(local);
        }
    }
    Ok(out)
}

/// Where each name is written in a statement, by the place of its token,
/// and the parent of each node. O(the tokens and the nodes).
pub(crate) fn places_of<'s>(statement: luminus_syntax::Statement<'s>) -> NamePlaces<'s> {
    let mut places: Map<&'s str, Vec<u32>> = Map::default();
    for token in statement.tokens(statement.root()) {
        if statement.token_kind(token) == luminus_syntax::TokenKind::Name {
            places
                .entry(statement.token_text(token))
                .or_default()
                .push(token.index() as u32);
        }
    }
    let mut parents = vec![None; statement.node_count()];
    let mut work = vec![statement.root()];
    while let Some(node) = work.pop() {
        for child in statement.children(node) {
            parents[child.index()] = Some(node);
            work.push(child);
        }
    }
    (places, parents)
}

/// Where each name is written in a statement, and the parent of each
/// node (`places_of`).
pub(crate) type NamePlaces<'s> = (Map<&'s str, Vec<u32>>, Vec<Option<Node>>);

/// The names a part of the statement in work writes and does not bind,
/// each with whether some write is of the name whole.
pub(crate) fn written_by<'s>(
    check: &mut Walking<'s>,
    node: Node,
) -> Vec<luminus_names::blocks::Written<'s>> {
    let run = &mut check.below.state;
    let statement = run.statement();
    check
        .of_statement
        .uses
        .get_or_insert_with(|| luminus_names::blocks::uses(statement))
        .written
        .get(&node)
        .cloned()
        .unwrap_or_default()
}

/// The locals around a part that it writes: the names it writes, bound
/// where the walk stands, but a local with an address, whose write is
/// one to its access, a token handed on as any other, and an address
/// written only by a path, which writes the cell it points to and not
/// the local.
pub(crate) fn written_locals<'s>(check: &mut Walking<'s>, node: Node) -> Stopping<Vec<&'s str>> {
    let mut locals = Vec::new();
    for written in written_by(check, node) {
        let kept = match local_of(check, written.name) {
            Some((Value::Local(local), _)) => {
                crate::walk::cells::cell_of(check, local).is_none()
                    && (written.whole || {
                        let type_ = check.local_type(local);
                        !crate::asking::addresses::is_address_type(check, type_)?
                    })
            }
            Some(_) => true,
            None => false,
        };
        if kept {
            locals.push(written.name);
        }
    }
    Ok(locals)
}

/// The local a name is bound to where the walk stands, and how many
/// binders stand outside it.
pub(crate) fn local_of(check: &Walking<'_>, name: &str) -> Option<(Value, usize)> {
    let run = &check.below.state;
    let depth = run.find_depth(name)?;
    let entry = run.find(name)?;
    Some((run.binders()[entry.binder as usize].local, depth))
}

/// The locals that the binders of a join point, or the fields of a
/// part's result, stand for, in their order: a type of the scope outside
/// written under those binders names each binder in place of the local
/// it stands for, as what is read under them does. It is the one writer
/// of a join point's types, so that none is written over a local its
/// binder rebinds: the body of a loop reads the binder, and a type over
/// the local outside would be another type.
#[derive(Clone)]
pub(crate) struct Rebinding {
    locals: Vec<Option<luminus_rules::Local>>,
}

/// A level of the writer: how many binders its builder had open, where a
/// binder written next stands. It is the writer's, never the depth of the
/// scope of the walk, which can stand a binder short of it, where a join
/// point is bound in the writer and not entered in the scope yet. Only
/// the writer gives one (`now`), so the one cannot be passed where the
/// other is asked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct WriterLevel(luminus_rules::terms::Depth);

impl WriterLevel {
    /// The level of the binder the writer opens next.
    pub(crate) fn now(check: &Walking<'_>) -> Self {
        Self(check.writer().depth())
    }

    /// The level `binders` binders further in.
    pub(crate) fn after(self, binders: usize) -> Self {
        Self(self.0.deeper(binders as u32))
    }

    /// The binder the writer opens at this level.
    pub(crate) fn get(self) -> luminus_rules::terms::BinderLevel {
        self.0.next_binder()
    }
}

impl Rebinding {
    /// The binders stand for these locals, in order, none where a binder
    /// stands for no local.
    pub(crate) fn standing_for(locals: Vec<Option<luminus_rules::Local>>) -> Self {
        Self { locals }
    }

    /// The locals the names written are bound to where the walk
    /// stands, then none for the value where `value`, then those that
    /// stand for what is carried.
    pub(crate) fn of(
        check: &Walking<'_>,
        written: &[&str],
        value: bool,
        carried: &[Handed<'_>],
    ) -> Stopping<Self> {
        let mut locals: Vec<Option<luminus_rules::Local>> = written
            .iter()
            .map(|name| match local_of(check, name) {
                Some((Value::Local(local), _)) => Some(local),
                _ => None,
            })
            .collect();
        if value {
            locals.push(None);
        }
        for &handed in carried {
            locals.push(match handed.cell {
                true => None,
                false => Some(standing(check, handed)?),
            });
        }
        Ok(Self { locals })
    }

    /// A type of the scope outside, written where the first `open`
    /// binders are open, the first at `level` of the writer.
    pub(crate) fn written(
        &self,
        check: &mut crate::state::checker::Checker<'_>,
        type_: Value,
        level: WriterLevel,
        open: usize,
    ) -> Stopping<Typed> {
        let naming: Vec<(luminus_rules::Local, luminus_rules::terms::BinderLevel)> = self.locals
            [..open.min(self.locals.len())]
            .iter()
            .enumerate()
            .filter_map(|(position, local)| local.map(|local| (local, level.after(position).get())))
            .collect();
        Ok(check.written_typed_naming(type_, &naming)?)
    }

    /// A type of the scope outside as it reads where every binder is
    /// open, the first at `level` of the writer.
    fn read(&self, check: &mut Walking<'_>, type_: Value, level: WriterLevel) -> Stopping<Value> {
        let typed = self.written(check, type_, level, self.locals.len())?;
        Ok(check.value(&typed)?)
    }
}

/// The value a name has where the walk stands, typed apart, for a rule
/// that places it.
pub(crate) fn current<'s>(check: &mut Walking<'s>, name: &'s str) -> Stopping<Typed> {
    let local = current_local(check, name)?;
    Ok(luminus_rules::Typing::part_apart(check, |check| {
        check.variable(Fresh::NEW, local)
    })?)
}

/// The local that holds the value a name has where the walk stands: the
/// innermost local of the name that is no binding hiding a variable a
/// loop in work writes, nor a write of one, which write nothing of the
/// variable (`language/syntax.md`, Blocks; `hiding`).
pub(crate) fn current_local<'s>(
    check: &mut Walking<'s>,
    name: &'s str,
) -> Stopping<luminus_rules::Local> {
    let run = &check.below.state;
    let Some(local) =
        run.innermost_named_unless(name, |run, local| run.hides(run.origin_of(local)))
    else {
        return Err(luminus_rules::Wrong::Malformed.into());
    };
    // A record whose fields were written is the record of them now.
    let node = check.state.statement().root();
    Ok(crate::walk::records::whole(check, node, name, local)?.unwrap_or(local))
}

/// A binding of the source of `name` to `binding`: where a loop in work
/// writes a variable of the name and the binding stands in its body, it
/// hides the variable and writes nothing of it, so the variable's current
/// value passes over it, and over what writes it (`current_local`). A
/// write stands for what it writes (`write`), so a write of the binding
/// is passed over with it.
pub(crate) fn hiding(check: &mut Walking<'_>, name: &str, binding: Value) {
    let Value::Local(local) = binding else {
        return;
    };
    let run = &check.below.state;
    let hides = run
        .context()
        .iter::<InWork>()
        .any(|(_, in_work)| in_work.written.contains(&name) && in_work.depth < run.scope().len());
    if hides {
        check.state.mark_hiding(local);
    }
}

/// The mark of the binder a name is bound to where the walk stands: a
/// binder or a field that holds the local takes it, so that it holds the
/// value as the local does.
pub(crate) fn mark_of(check: &Walking<'_>, name: &str) -> Option<luminus_rules::terms::Class> {
    let run = &check.below.state;
    run.find(name)
        .and_then(|entry| run.binders()[entry.binder as usize].mark)
}

/// The type of a local a name is bound to where the walk stands.
pub(crate) fn type_of(check: &Walking<'_>, name: &str) -> Stopping<Value> {
    let Some((Value::Local(local), _)) = local_of(check, name) else {
        return Err(luminus_rules::Wrong::Malformed.into());
    };
    Ok(check.local_type(local))
}

/// The tuple type of a part's result: its written names at their types,
/// its value, then what it carries.
fn result_type<'s>(
    check: &mut Walking<'s>,
    written: &[&'s str],
    carried: &[Handed<'s>],
    value: Value,
) -> Stopping<Typed> {
    let mut fields = Vec::with_capacity(written.len() + carried.len() + 1);
    for name in written {
        fields.push((Some(*name), type_of(check, name)?, mark_of(check, name)));
    }
    fields.push((Some("value"), value, None));
    let rebinding = Rebinding::of(check, written, true, carried)?;
    let depth = check.state.scope().len();
    let level = WriterLevel::now(check);
    let first = fields.len();
    let count = first + carried.len();
    crate::asking::function_drivers::tuple_type_driven(
        check,
        count,
        |check, position, _| {
            let (name, type_, mark) = match position.checked_sub(first) {
                Some(index) => {
                    let (type_, mark) = handed_type(check, carried, index, (depth, position))?;
                    (carried[index].name, type_, mark)
                }
                None => fields[position],
            };
            let type_ = rebinding.written(check, type_, level, position)?;
            let name = name.map(|name| check.rules.name(name));
            Ok::<_, Stop>(BinderPart {
                name,
                mark,
                constant: false,
                type_,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, local| check.state.enter(None, local),
    )
}

/// The part in work whose end the block, `match` or loop at `node` is.
/// O(1).
pub(crate) fn ends_at(check: &Walking<'_>, node: Node) -> Option<usize> {
    check.of_statement.ends_at.get(&node).copied()
}

/// The part at `node` ends the part in work `ends`: a block there is an
/// end of it, a `match` there hands it on to each branch, and a block
/// to a value that is a block, a `match` or a loop that jumps. So which
/// part a path ends is read from the walk, and never from the type it
/// is checked against. O(1).
pub(crate) fn hand_on(check: &mut Walking<'_>, node: Node, ends: usize) {
    let run = &mut check.below.state;
    let before = check.of_statement.ends_at.replace(node, ends);
    run.context_mut().change::<Ends, ()>(ends, |frame| {
        frame.tails.push((node, before));
        (
            (),
            Box::new(|frame| {
                frame.tails.pop();
            }),
        )
    });
}

/// A part in work begins at `node`: its frame, handed on to the node.
pub(crate) fn begin_ends<'s>(check: &mut Walking<'s>, node: Node, ends: Ends<'s>) -> usize {
    let at = check.state.context_mut().push(ends);
    hand_on(check, node, at);
    at
}

/// Walks a body that reads the binders of a join point in place of the
/// locals they stand for: the value of each part in work is read under
/// them while it is walked, as an end there gives it.
pub(crate) fn under_binders<'s, T>(
    check: &mut Walking<'s>,
    (rebinding, inside): (&Rebinding, WriterLevel),
    walk: impl FnOnce(&mut Walking<'s>) -> Stopping<T>,
) -> Stopping<T> {
    let saved: Vec<(usize, Value)> = check
        .state
        .context()
        .iter::<Ends>()
        .map(|(at, end)| (at, end.value))
        .collect();
    let mut seen = Vec::with_capacity(saved.len());
    for &(at, value) in &saved {
        seen.push((at, rebinding.read(check, value, inside)?));
    }
    let context = check.state.context_mut();
    for (at, value) in seen {
        context.change::<Ends, ()>(at, |frame| {
            let before = std::mem::replace(&mut frame.value, value);
            ((), Box::new(move |frame| frame.value = before))
        });
    }
    let walked = walk(check);
    let context = check.state.context_mut();
    for (at, value) in saved {
        context.change::<Ends, ()>(at, |frame| {
            let before = std::mem::replace(&mut frame.value, value);
            ((), Box::new(move |frame| frame.value = before))
        });
    }
    walked
}

/// The part in work innermost ends: the nodes it was handed on to end
/// what they ended before.
pub(crate) fn end_ends(check: &mut Walking<'_>) -> Stopping<()> {
    let run = &mut check.below.state;
    let ends = run.context_mut().pop::<Ends>()?;
    for (node, before) in ends.tails.into_iter().rev() {
        match before {
            Some(before) => check.of_statement.ends_at.replace(node, before),
            None => check.of_statement.ends_at.remove(&node),
        };
    }
    Ok(())
}

/// The tuple a part's end gives: the current value of each name written,
/// the value, named where the path left (`walk/paths.rs`), or written where
/// the rule asks it as a block ends with none, then each name carried.
pub(crate) fn exit<'s>(
    check: &mut Walking<'s>,
    node: Node,
    ends: usize,
    value: Option<luminus_rules::Local>,
    expected: Expected,
) -> Stopping<Typed> {
    let (written, carried) = {
        let ends = &check.state.context().get::<Ends>(ends);
        (ends.written.clone(), ends.carried.clone())
    };
    // The value ran as a statement of the block, whatever its type
    // (`walk/paths.rs`), and the tuple holds its name.
    stand_at(check, at_node(node));
    // A meeting decided to give the value alone gives it so.
    if let Some(meeting) = check.state.context().get::<Ends>(ends).meeting
        && !crate::walk::meetings::gives_tuple(check, meeting)
    {
        return match value {
            Some(local) => {
                let typed = check.variable(Fresh::NEW, local)?;
                crate::tokens::checked::checked(check, node, typed, expected)
            }
            None => crate::walk::statements::block_value(check, node, None, Some(expected)),
        };
    }
    let value = value.map(Value::Local);
    if let Some((label, _)) = check.state.context().get::<Ends>(ends).label {
        // The end of a label's entry goes on with the rest of its
        // sequence: a call of the label with what the tuple would hold.
        let mut operands: Vec<Operand> = Vec::new();
        for name in &written {
            operands.push(Operand::Walked {
                node,
                part: current(check, name)?,
            });
        }
        let part = match value {
            Some(Value::Local(local)) => {
                luminus_rules::Typing::part_apart(check, |check| check.variable(Fresh::NEW, local))?
            }
            _ => {
                let asked = check.state.context().get::<Ends>(ends).value;
                let asked = check.written_typed(asked)?;
                let asked = check.as_expected(&asked)?;
                luminus_rules::Typing::part_apart(check, |check| {
                    crate::walk::statements::block_value(check, node, None, Some(asked))
                })?
            }
        };
        operands.push(Operand::Walked { node, part });
        for handed in &carried {
            operands.push(carried_operand(check, node, *handed)?);
        }
        let subject = check.subject();
        let function = check.variable(Fresh::NEW, label)?;
        let called = call_with(check, node, function, subject, operands, None)?;
        return crate::tokens::checked::checked(check, node, called, expected);
    }
    // A token handed on is asked of the search, as a call asks one it
    // leaves out.
    let weak = check.weak_head(expected.type_())?;
    let telescope = check.open(weak)?;
    let signs = check.signature(&telescope)?;
    let mut left_out = vec![false; signs.len()];
    for (at, &handed) in carried.iter().enumerate() {
        left_out[written.len() + 1 + at] = searched(check, handed)?;
    }
    let last = crate::tokens::given_last(check, &telescope, &left_out)?;
    let count = written.len() + 1 + carried.len();
    let step = check.tuple(Fresh::NEW, expected, count)?;
    crate::tokens::checked::driven(check, last, step, |check, parameter| {
        let position = parameter.position;
        if left_out[position] {
            return crate::walk::call::argument(check, node, None, parameter, &signs[position]);
        }
        let part = if position < written.len() {
            current(check, written[position])?
        } else if position == written.len() {
            let Some(Value::Local(local)) = value else {
                let asked = parameter.expected;
                return crate::walk::statements::block_value(check, node, None, Some(asked))
                    .map(crate::walk::call::Answer::from);
            };
            check.variable(Fresh::NEW, local)?
        } else {
            current_standing(check, carried[position - written.len() - 1].origin)?
        };
        crate::tokens::checked::checked(check, node, part, parameter.expected)
            .map(crate::walk::call::Answer::from)
    })
}

/// What a part hands on of a local it carries, at a call or an end: the
/// local that stands for it, but a token that a use on the path spent,
/// which a call gave back as another, is left out for the search to find
/// as it stands there, and so is the value of a cell, which the token
/// found holds.
pub(crate) fn carried_operand<'s>(
    check: &mut Walking<'s>,
    node: Node,
    handed: Handed<'s>,
) -> Stopping<Operand> {
    if searched(check, handed)? {
        return Ok(Operand::LeftOut(node));
    }
    let part = current_standing(check, handed.origin)?;
    Ok(Operand::Walked { node, part })
}

/// Whether what a part hands on is left out for the search where it is
/// handed (`carried_operand`).
pub(crate) fn searched(check: &mut Walking<'_>, handed: Handed<'_>) -> Stopping<bool> {
    if handed.cell || !handed.token {
        return Ok(handed.cell);
    }
    let local = standing(check, handed)?;
    Ok(crate::state::path_index::spent(check, local, &[]).is_some())
}

/// The result of a part opened in front of the statement in work: each
/// name written and carried bound again, and the value. The answer is
/// the value.
pub(crate) fn opened<'s>(
    check: &mut Walking<'s>,
    node: Node,
    subject: &Subject,
    result: Typed,
    written: &[&'s str],
    carried: &[Option<Handed<'s>>],
) -> Stopping<Typed> {
    let began = subject.began();
    // The tuple is a name in front, and the statement opens the name:
    // its fields are those of the name's slot, held as the tuple is.
    let Some(local) = crate::tokens::in_front::bound_local(check, node, began, result)? else {
        return Err(check.state.error_found_by(
            Code::CallIsNoTerm,
            "theory.md#rules",
            at_node(node),
            Message::new("this writes a local, and nothing runs here"),
        ));
    };
    let Some(mut writing) = crate::tokens::in_front::take(check) else {
        return Err(check.state.error_found_by(
            Code::CallIsNoTerm,
            "theory.md#rules",
            at_node(node),
            Message::new("this writes a local, and nothing runs here"),
        ));
    };
    writing.reserve(check, written.len() + 1 + carried.len());
    let mut names: Vec<Option<&'s str>> = written.iter().map(|name| Some(*name)).collect();
    names.push(None);
    names.extend(
        carried
            .iter()
            .map(|handed| handed.and_then(|handed| handed.name)),
    );
    let interned: Vec<Option<luminus_rules::terms::Name>> = names
        .iter()
        .map(|name| name.map(|name| check.rules.name(name)))
        .collect();
    let mut bindings = Vec::with_capacity(names.len());
    // The name is opened where the statement in front stands, its use
    // and all.
    let statement = writing.statement;
    let outcome = crate::tokens::in_front::write_in_front(check, statement, (), |check, ()| {
        let subject = check.subject();
        let result = check.variable(Fresh::NEW, local)?;
        bindings = check.open_statement(&mut writing.sequence, result, &subject, &interned)?;
        Ok::<_, Stop>(())
    });
    let value = bindings.get(written.len()).copied();
    for (field, (binding, name)) in bindings.iter().zip(&names).enumerate() {
        match field
            .checked_sub(written.len() + 1)
            .and_then(|at| carried[at])
        {
            Some(handed) if !handed.cell => {
                writing.entered_standing_for(check, *name, *binding, handed.origin)
            }
            _ => {
                writing.entered(check, *name, *binding);
            }
        }
    }
    crate::tokens::in_front::put(check, writing);
    outcome?;
    stand_at(check, at_node(node));
    let Some(Value::Local(value)) = value else {
        return Err(luminus_rules::Wrong::Malformed.into());
    };
    Ok(check.variable(Fresh::NEW, value)?)
}

/// A block or a `match` that writes locals bound outside it, or whose
/// ends meet where code runs, where its value is no end of a part in
/// work: it gives its writes and the tokens that leave it beside its
/// value, opened in front of the statement in work.
pub(crate) fn writing_part<'s>(
    check: &mut Walking<'s>,
    node: Node,
    (expected, meets): (Option<Expected>, bool),
    walk: impl FnOnce(&mut Walking<'s>, Expected) -> Stopping<Typed>,
) -> Stopping<Option<Typed>> {
    if ends_at(check, node).is_some() || check.of_statement.body == Some(node) {
        return Ok(None);
    }
    // A part that jumps out of itself is the entry of a label, whose body
    // is the rest of the statement and of its sequence.
    if jumps_out(check, node) {
        return label(check, node, expected).map(Some);
    }
    let written = written_locals(check, node)?;
    let written = read_after(check, node, &written);
    // Where nothing runs nothing is counted, and no token is spent on a
    // path: the ends meet only where code runs or is tracked.
    let meets = meets && !matches!(check.standing(), Standing::Erased);
    if written.is_empty() && !meets {
        return Ok(None);
    }
    let subject = check.subject();
    let value = match expected {
        Some(expected) => expected,
        None => {
            let typed = unknown_type(check, at_node(node))?;
            check.as_expected(&typed)?
        }
    };
    // The ends of a `match` meet: what crosses is decided once each is
    // walked, and its result waits until then (`walk/meetings.rs`).
    let (asked, meeting) = match meets {
        true => {
            let (meeting, result) =
                crate::walk::meetings::begin(check, node, (written.clone(), Vec::new()), value)?;
            (result, Some(meeting))
        }
        false => {
            let result = result_type(check, &written, &[], value.type_())?;
            (check.as_expected(&result)?, None)
        }
    };
    let depth = check.state.scope().len();
    begin_ends(
        check,
        node,
        Ends {
            result: asked,
            written: written.clone(),
            carried: Vec::new(),
            value: value.type_(),
            label: None,
            depth,
            meeting,
            tails: Vec::new(),
        },
    );
    // A constant the part writes is a constant after it: the checker
    // computes it there, which a branch on a value of the program stops
    // (LUS2034).
    let constants: Vec<&'s str> = written
        .iter()
        .copied()
        .filter(|name| matches!(local_of(check, name), Some((Value::Local(local), _)) if check.is_constant(local)))
        .collect();
    // The part is bound in front of the statement, as the value of a
    // name of its tuple: it is walked apart, as that value, and stands
    // where the statement in front takes it.
    let walked = luminus_rules::Typing::part_apart(check, |check| {
        luminus_rules::Typing::given_to_name(check, asked.type_(), |check| walk(check, asked))
            .map_err(Stop::from)
            .and_then(|walked| walked)
    });
    end_ends(check)?;
    let walked = walked?;
    let after = match meeting {
        Some(meeting) => {
            if !crate::walk::meetings::decide(check, node, meeting)? {
                return crate::tokens::checked::checked(check, node, walked, value).map(Some);
            }
            crate::walk::meetings::opened_fields(check, meeting)
        }
        None => Vec::new(),
    };
    let opened = opened(check, node, &subject, walked, &written, &after)?;
    for name in constants {
        let Some((Value::Local(local), _)) = local_of(check, name) else {
            return Err(luminus_rules::Wrong::Malformed.into());
        };
        let began = check.began();
        let part =
            luminus_rules::Typing::computed(check, |check| check.variable(Fresh::NEW, local))?;
        front::bound_constant(check, (node, name), began, part)?;
    }
    crate::tokens::checked::checked(check, node, opened, value).map(Some)
}

/// `mutable name = value;` (`language/syntax.md`, Blocks): a new local
/// of the name, of the type of the local it hides, read over the current
/// values of the names written around it (`telescoped`).
pub(crate) fn write<'s>(
    check: &mut Walking<'s>,
    item: Node,
    name: Token,
    steps: Children<'s>,
    value: Node,
) -> Stopping<()> {
    let statement = check.state.statement();
    let text = statement.token_text(name);
    let steps: Vec<Postfix<'s>> = steps.map(|step| statement.postfix(step)).collect();
    // A write through a path writes the place it names (`walk/places.rs`).
    if !steps.is_empty() {
        let Some((Value::Local(local), _)) = local_of(check, text) else {
            return Err(no_local(check, name));
        };
        let mut place = crate::walk::places::Place {
            root: crate::walk::places::Root::Local(local),
            steps: Vec::with_capacity(steps.len()),
        };
        for step in steps {
            let step =
                crate::walk::places::Step::of(step).ok_or(luminus_rules::Wrong::Malformed)?;
            place.steps.push((step, check.subject()));
        }
        return crate::walk::places::write(check, item, place, value);
    }
    let Some((Value::Local(local), _)) = local_of(check, text) else {
        return Err(no_local(check, name));
    };
    // A local with an address is written through its cell.
    if crate::walk::cells::cell_of(check, local).is_some() {
        return crate::walk::cells::written(check, item, local, value);
    }
    if matches!(check.standing(), Standing::Erased) && check.bound_where_counted(local) {
        return Err(check.state.error(
            Code::ErasedWriteToOuterLocal,
            at_token(name),
            Message::new(
                "nothing runs here, so a write changes nothing after it: `{name}` is bound outside",
            )
            .with("name", crate::report::blame::text(text)),
        ));
    }
    // A write to a constant is a constant (`language/values.md`,
    // Constants that change).
    let type_ = check.local_type(local);
    let type_ = telescoped(check, type_)?;
    let constant = check.is_constant(local);
    let origin = check.state.origin_of(local);
    let written = crate::walk::statements::bind_written(check, name, (type_, constant), value)?;
    // The new local stands for what the local it writes stood for, so a
    // binding that hides the name after it hides no write (`current`).
    if let Value::Local(written) = written {
        check.state.stands_for(written, origin);
    }
    Ok(())
}

/// The type of the local a write hides, read over the current values of
/// the names the parts in work around write (`language/values.md`,
/// `loop`, Written variables): where it names the local such a name was
/// bound to, it names the local the name stands for now. So the written
/// variables of a loop, and the names a part writes, are a telescope at
/// every write, as the binders of the loop and the fields of the part's
/// result are (`Rebinding`). O(the locals the type names).
pub(crate) fn telescoped(check: &mut Walking<'_>, type_: Value) -> Stopping<Value> {
    let mut naming = Vec::new();
    for local in check.locals_named(type_)? {
        let run = &check.below.state;
        let Some((name, level)) = run.bound_as(local) else {
            continue;
        };
        let written = run
            .context()
            .iter::<InWork>()
            .any(|(_, in_work)| in_work.written.contains(&name))
            || run
                .context()
                .iter::<Ends>()
                .any(|(_, ends)| ends.written.contains(&name));
        if !written {
            continue;
        }
        if let Some((Value::Local(now), depth)) = local_of(check, name)
            && now != local
            && depth > level
        {
            naming.push((local, crate::state::checker::level_at(depth)));
        }
    }
    if naming.is_empty() {
        return Ok(type_);
    }
    let typed = check.written_typed_naming(type_, &naming)?;
    Ok(check.value(&typed)?)
}

/// A write to a name that is no local: LUS2040 where it names a
/// definition, which is never written, and LUS1004 where nothing binds
/// it.
fn no_local(check: &mut Walking<'_>, name: Token) -> Stop {
    let run = &mut check.below.state;
    let text = run.statement().token_text(name);
    let named = match crate::state::resolve::resolve(run, text, false) {
        crate::state::resolve::Resolved::Outside | crate::state::resolve::Resolved::Root => {
            crate::state::resolve::bare(run, text).is_some()
        }
        _ => true,
    };
    if !named && crate::walk::local::find(check, text).is_none() {
        return crate::walk::expression::unknown_name(&mut check.state, name);
    }
    check.state.error(
        Code::WriteToTopLevelDefinition,
        at_token(name),
        Message::new("`{name}` is no local: a top-level definition is never written")
            .with("name", crate::report::blame::text(text)),
    )
}

//! A write to a local, a `loop`, and the ends of a part that writes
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
//! what it mentions (`blocks.rs`, `writes`).
//!
//! A write binds a constant where the local it hides is one. A part that
//! writes a constant binds it again as a constant after it, and a loop
//! that writes one gives its join point a constant binder, which the
//! kernel refuses (LUS2034). A write through a path, `mutable
//! p.dereference = e;` or `mutable a[i] = e;`, writes the place the path
//! names (`places.rs`): the cell and not the local `p`
//! (`written_locals`), its access left out for the search.
//!
//! **A loop** is a join point (`luminus_kernel`, `join.rs`) bound in front
//! of its statement and called where it is written. Its binders are its
//! written variables, what it carries, and its invariants: it carries the
//! values used once around it that its body names and each local whose
//! type names one of those, a hypothesis among them, each found by the
//! local it stands for and not by its name (`Handed`), and the tokens the
//! search could take inside; its result is the tuple of the written
//! variables, its value and what it carries, which the statement in front
//! opens. The entry is a path of the loop: its invariants are found in
//! front of the statement before the body is walked, so a token one takes
//! is spent there and not carried, and the binder of each stands for what
//! the entry found (`entry_invariants`). A token a use on the path spent is asked of the search at a call
//! and at an end. A local with an address the loop writes is no written
//! variable: the value of its cell is one, erased, and the access to the
//! cell holds it (`with_cells`). A loop at an end of another part gives
//! that part's result only where it jumps to a loop around it; any other
//! is a value there, with a result of its own (`paths.rs`, `hands_on`).
//!
//! The types of a loop, and the value of each part in work while its
//! body is walked (`under_binders`), are written over its binders in
//! place of the locals they stand for, as its body reads them
//! (`Rebinding`). A join
//! point, a loop and a label are handed the values used once that their
//! body reads and every local whose type names one handed, with a name or
//! with none, each found by the local it stands for (`Handed`,
//! `Elaboration::standing_for`), the dependents by an index of the scope
//! (`Dependents`). A loop's exits meet as the ends of a `match` do
//! (`meetings.rs`): its result is decided once its body is walked, the
//! result of its join point an unknown under its binders that the meeting
//! solves. A loop none of whose binders takes a value used once carries no
//! token and is decided before its body. Where a value it carries has a
//! type that is a former called on arguments, those arguments are parts
//! its head decides once the body is walked (`heads.rs`): each is an
//! unknown made outside the join point (`part_unknowns`), the join point
//! has one more erased binder, after its written variables, with a field
//! for each part (`opened_tuple`), and a call is a path that waits on the
//! head (`jumped`, `turned`).
//!
//! **A call that comes back.** Where nothing runs, a call of a loop that
//! is no jump is the call of its join point at the current values,
//! opened in front of its statement as the loop's result is
//! (`comes_back`): the written variables are bound to what that run left,
//! and its value is the call's. So a loop there hands out every written
//! variable, and its fuel goes down at the call as at a jump.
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
//! and of that value. A jump anywhere else in code that runs is LUS5002.
//!
//! **A function in a body** whose body names `self` or its label is a join
//! point called with its binders. A join point of a loop or of such a
//! function, where the library gives a fuel, has one more binder, last,
//! its fuel (`measure.rs`).
//!
//! **A label.** A block, `match` or `loop` that jumps out of itself and is
//! the whole value of its statement is the entry of a label bound in front
//! of the statement: its ends call the label with what it writes, its
//! value and what is used once after it, and the rest of the sequence is
//! the label's body (`label`). One inside an expression is the entry of
//! a label the same way, bound in front of its statement in the order the
//! statement runs: the terms of the statement written before it are raised
//! under the label's parameters (`front.rs`), and the rest of the
//! statement is the start of the label's body. A statement form that
//! takes the value of a part that jumps out of itself some other way than
//! by a name, as a pattern does, joins `label` where it walks it.
//!
//! Not read yet: a call that comes back in a tracked function; a write
//! through a field or an index other than those above; a token given
//! back in the entry of a label, which
//! does not reach the label's body; a token in a field of a local a loop
//! carries, given back by a use of that field, which the call does not
//! carry as the whole local.
//!
//! Time: for each part that writes, its tuple, and one statement in
//! front; for a loop, its body once, and O(its binders) at each call.
//! Space: one entry for each part and loop in work.

use luminus_diagnostics::{Code, Message};
use luminus_kernel::{
    BinderPart, DefaultPart, Expected, Fresh, Held, Standing, Subject, Typed, Value,
};
use luminus_syntax::{Children, Expression, Node, NodeKind, Postfix, Token};

use crate::elaboration::{Elab, Elaborator, Stop, node as at_node, token as at_token};
use crate::expression::{Operand, call_with, check_against, stand_at, unknown_type};
use crate::front;
use crate::signatures::{Item, SourceBinders};
use luminus_structures::Map;

/// A part in work whose ends give what it writes.
pub(crate) struct Ends<'s> {
    /// The tuple type of its result.
    result: Expected,
    /// The names its ends give the current values of, written then
    /// carried, before and after the value.
    written: Vec<&'s str>,
    carried: Vec<Handed<'s>>,
    /// The type of its value.
    value: Value,
    /// Where it is a label's entry: the label, which each end that
    /// does not jump calls, and the part in work at whose end the
    /// label's sequence stands, so that a jump of that part's stands at
    /// an end of this one too.
    label: Option<(luminus_kernel::Local, usize)>,
    /// How deep the scope was where it began: a cell bound deeper ends
    /// at each of its ends.
    depth: usize,
    /// Where its ends meet as those of a `match`, its place among
    /// `Elaboration::meetings` (`meetings.rs`).
    meeting: Option<usize>,
    /// The nodes it was handed on to, each with the part it ended before,
    /// given back where this one ends (`hand_on`).
    tails: Vec<(Node, Option<usize>)>,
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

/// A loop in work.
pub(crate) struct InWork<'s> {
    name: &'s str,
    /// The `loop` itself.
    node: Node,
    /// Its join point.
    join: Value,
    /// The scope where its name came in: a local bound since hides it.
    depth: usize,
    /// The part whose result it gives, by the place of its frame (`context.rs`).
    ends: usize,
    written: Vec<&'s str>,
    carried: Vec<Handed<'s>>,
    /// Its head, where something it carries has parts
    /// (`Elaboration::heads`).
    head: Option<usize>,
}

impl InWork<'_> {
    /// The scope where its name came in.
    pub(crate) fn depth(&self) -> usize {
        self.depth
    }

    /// The part whose result it gives, by the place of its frame (`context.rs`).
    pub(crate) fn ends(&self) -> usize {
        self.ends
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
fn read_after<'s>(check: &mut Elaborator<'s>, node: Node, names: &[&'s str]) -> Vec<&'s str> {
    let run = &mut check.elaboration;
    let statement = run.statement;
    let body = run.of_statement.body.unwrap_or_else(|| statement.root());
    let (places, parents) = run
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
        run.context
            .iter::<Ends>()
            .any(|(_, ends)| ends.written.contains(&name) || carries(&ends.carried, name))
            || run.context.iter::<InWork>().any(|(_, in_work)| {
                (in_work.written.contains(&name) || carries(&in_work.carried, name))
                    && follows(in_work.name)
            })
    };
    // A constant written is handed out whether read or not: where the
    // paths meet the checker computes it, which a branch it cannot decide
    // stops (`language/values.md`, Constants that change).
    let constant = |check: &Elaborator<'s>, name: &str| matches!(local_of(check, name), Some((Value::Local(local), _)) if check.is_constant(local));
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
fn handed_out<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    carried: &[Handed<'s>],
) -> Elab<Vec<Handed<'s>>> {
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

/// Whether a local is an access to the cell of a local with an address.
fn of_a_cell(check: &mut Elaborator<'_>, local: luminus_kernel::Local) -> Elab<bool> {
    let type_ = check.local_type(local);
    Ok(match crate::tokens::access_address(check, type_)? {
        Some(address) => matches!(check.force(address)?,
            Value::Local(at) if crate::cells::cell_of(check, at).is_some()),
        None => false,
    })
}

/// Whether a local of the scope holds a value used once.
fn used_once(check: &mut Elaborator<'_>, local: luminus_kernel::Local) -> bool {
    let mark = check.elaboration.mark_of_local(local);
    let type_ = check.local_type(local);
    matches!(
        check.held(mark, type_, Held::Linear),
        Ok(Held::Linear | Held::Tracked)
    )
}

/// The local that stands for one handed on where the walk is.
pub(crate) fn standing(check: &Elaborator<'_>, handed: Handed<'_>) -> Elab<luminus_kernel::Local> {
    standing_for(check, handed.origin)
}

/// The local that stands for an origin where the walk is.
fn standing_for(
    check: &Elaborator<'_>,
    origin: luminus_kernel::Local,
) -> Elab<luminus_kernel::Local> {
    match check.elaboration.standing_for(origin) {
        Some((_, local)) => Ok(local),
        None => Err(luminus_kernel::Wrong::Malformed.into()),
    }
}

/// The value of a local handed on where the walk stands, typed apart,
/// for a rule that places it.
pub(crate) fn current_standing<'s>(
    check: &mut Elaborator<'s>,
    origin: luminus_kernel::Local,
) -> Elab<Typed> {
    let local = standing_for(check, origin)?;
    Ok(check.walked_apart(|check| check.variable(Fresh::NEW, local))?)
}

/// The node a node of the statement in work stands in; none for its
/// root. O(1), beside the parents of the statement, read once.
pub(crate) fn parent_of(check: &mut Elaborator<'_>, node: Node) -> Option<Node> {
    let run = &mut check.elaboration;
    let statement = run.statement;
    let (_, parents) = run
        .of_statement
        .name_places
        .get_or_insert_with(|| places_of(statement));
    parents[node.index()]
}

/// Where each name is written in a statement, by the place of its token,
/// and the parent of each node. O(the tokens and the nodes).
fn places_of<'s>(statement: luminus_syntax::Statement<'s>) -> NamePlaces<'s> {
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
fn written_by<'s>(check: &mut Elaborator<'s>, node: Node) -> Vec<crate::blocks::Written<'s>> {
    let run = &mut check.elaboration;
    let statement = run.statement;
    run.of_statement
        .uses
        .get_or_insert_with(|| crate::blocks::uses(statement))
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
fn written_locals<'s>(check: &mut Elaborator<'s>, node: Node) -> Elab<Vec<&'s str>> {
    let mut locals = Vec::new();
    for written in written_by(check, node) {
        let kept = match local_of(check, written.name) {
            Some((Value::Local(local), _)) => {
                crate::cells::cell_of(check, local).is_none()
                    && (written.whole || {
                        let type_ = check.local_type(local);
                        !crate::operators::is_pointer(check, type_)?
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
pub(crate) fn local_of(check: &Elaborator<'_>, name: &str) -> Option<(Value, usize)> {
    let run = &check.elaboration;
    let depth = run.find_depth(name)?;
    let entry = run.find(name)?;
    Some((run.binders[entry.binder as usize].local, depth))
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
    locals: Vec<Option<luminus_kernel::Local>>,
}

/// A level of the writer: how many binders its builder had open, where a
/// binder written next stands. It is the writer's, never the depth of the
/// scope of the walk, which can stand a binder short of it, where a join
/// point is bound in the writer and not entered in the scope yet. Only
/// the writer gives one (`now`), so the one cannot be passed where the
/// other is asked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct WriterLevel(u32);

impl WriterLevel {
    /// The level of the binder the writer opens next.
    pub(crate) fn now(check: &Elaborator<'_>) -> Self {
        Self(check.writer().depth())
    }

    /// The level `binders` binders further in.
    pub(crate) fn after(self, binders: usize) -> Self {
        Self(self.0 + binders as u32)
    }

    /// The level as the writer reads it.
    pub(crate) fn get(self) -> u32 {
        self.0
    }
}

impl Rebinding {
    /// The binders stand for these locals, in order, none where a binder
    /// stands for no local.
    pub(crate) fn standing_for(locals: Vec<Option<luminus_kernel::Local>>) -> Self {
        Self { locals }
    }

    /// The locals the names written are bound to where the walk
    /// stands, then none for the value where `value`, then those that
    /// stand for what is carried.
    pub(crate) fn of(
        check: &Elaborator<'_>,
        written: &[&str],
        value: bool,
        carried: &[Handed<'_>],
    ) -> Elab<Self> {
        let mut locals: Vec<Option<luminus_kernel::Local>> = written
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
        check: &mut Elaborator<'_>,
        type_: Value,
        level: WriterLevel,
        open: usize,
    ) -> Elab<Typed> {
        let naming: Vec<(luminus_kernel::Local, u32)> = self.locals[..open.min(self.locals.len())]
            .iter()
            .enumerate()
            .filter_map(|(position, local)| local.map(|local| (local, level.after(position).get())))
            .collect();
        Ok(check.written_typed_naming(type_, &naming)?)
    }

    /// A type of the scope outside as it reads where every binder is
    /// open, the first at `level` of the writer.
    fn read(&self, check: &mut Elaborator<'_>, type_: Value, level: WriterLevel) -> Elab<Value> {
        let typed = self.written(check, type_, level, self.locals.len())?;
        Ok(check.value(&typed)?)
    }
}

/// The value a name has where the walk stands, typed apart, for a rule
/// that places it.
pub(crate) fn current<'s>(check: &mut Elaborator<'s>, name: &'s str) -> Elab<Typed> {
    let local = current_local(check, name)?;
    Ok(check.walked_apart(|check| check.variable(Fresh::NEW, local))?)
}

/// The local that holds the value a name has where the walk stands: the
/// innermost local of the name that is no binding hiding a variable a
/// loop in work writes, nor a write of one, which write nothing of the
/// variable (`language/syntax.md`, Blocks; `hiding`).
pub(crate) fn current_local<'s>(
    check: &mut Elaborator<'s>,
    name: &'s str,
) -> Elab<luminus_kernel::Local> {
    let run = &check.elaboration;
    let Some(local) =
        run.innermost_named_unless(name, |run, local| run.hides(run.origin_of(local)))
    else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    // A record whose fields were written is the record of them now.
    let node = check.elaboration.statement.root();
    Ok(crate::records::whole(check, node, name, local)?.unwrap_or(local))
}

/// A binding of the source of `name` to `binding`: where a loop in work
/// writes a variable of the name and the binding stands in its body, it
/// hides the variable and writes nothing of it, so the variable's current
/// value passes over it, and over what writes it (`current_local`). A
/// write stands for what it writes (`write`), so a write of the binding
/// is passed over with it.
pub(crate) fn hiding(check: &mut Elaborator<'_>, name: &str, binding: Value) {
    let Value::Local(local) = binding else {
        return;
    };
    let run = &check.elaboration;
    let hides = run
        .context
        .iter::<InWork>()
        .any(|(_, in_work)| in_work.written.contains(&name) && in_work.depth < run.scope.len());
    if hides {
        check.elaboration.mark_hiding(local);
    }
}

/// The mark of the binder a name is bound to where the walk stands: a
/// binder or a field that holds the local takes it, so that it holds the
/// value as the local does.
pub(crate) fn mark_of(check: &Elaborator<'_>, name: &str) -> Option<luminus_terms::Class> {
    let run = &check.elaboration;
    run.find(name)
        .and_then(|entry| run.binders[entry.binder as usize].mark)
}

/// The type of a local a name is bound to where the walk stands.
pub(crate) fn type_of(check: &Elaborator<'_>, name: &str) -> Elab<Value> {
    let Some((Value::Local(local), _)) = local_of(check, name) else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    Ok(check.local_type(local))
}

/// The tuple type of a part's result: its written names at their types,
/// its value, then what it carries.
fn result_type<'s>(
    check: &mut Elaborator<'s>,
    written: &[&'s str],
    carried: &[Handed<'s>],
    value: Value,
) -> Elab<Typed> {
    let mut fields = Vec::with_capacity(written.len() + carried.len() + 1);
    for name in written {
        fields.push((Some(*name), type_of(check, name)?, mark_of(check, name)));
    }
    fields.push((Some("value"), value, None));
    let rebinding = Rebinding::of(check, written, true, carried)?;
    let depth = check.elaboration.scope.len();
    let level = WriterLevel::now(check);
    let first = fields.len();
    let count = first + carried.len();
    let typed = crate::signatures::tuple_type_driven(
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
            let name = name.map(|name| check.writer_mut().name(name));
            Ok::<_, Stop>(BinderPart {
                name,
                mark,
                constant: false,
                type_,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, local| check.elaboration.enter(None, local),
    );
    check.elaboration.leave(depth);
    typed
}

/// The part in work whose end the block, `match` or loop at `node` is.
/// O(1).
pub(crate) fn ends_at(check: &Elaborator<'_>, node: Node) -> Option<usize> {
    check.elaboration.of_statement.ends_at.get(&node).copied()
}

/// The part at `node` ends the part in work `ends`: a block there is an
/// end of it, a `match` there hands it on to each branch, and a block
/// to a value that is a block, a `match` or a loop that jumps. So which
/// part a path ends is read from the walk, and never from the type it
/// is checked against. O(1).
pub(crate) fn hand_on(check: &mut Elaborator<'_>, node: Node, ends: usize) {
    let run = &mut check.elaboration;
    let before = run.of_statement.ends_at.insert(node, ends);
    run.context.get_mut::<Ends>(ends).tails.push((node, before));
}

/// A part in work begins at `node`: its frame, handed on to the node.
fn begin_ends<'s>(check: &mut Elaborator<'s>, node: Node, ends: Ends<'s>) -> usize {
    let at = check.elaboration.context.push(ends);
    hand_on(check, node, at);
    at
}

/// Walks a body that reads the binders of a join point in place of the
/// locals they stand for: the value of each part in work is read under
/// them while it is walked, as an end there gives it.
pub(crate) fn under_binders<'s, T>(
    check: &mut Elaborator<'s>,
    (rebinding, inside): (&Rebinding, WriterLevel),
    walk: impl FnOnce(&mut Elaborator<'s>) -> Elab<T>,
) -> Elab<T> {
    let saved: Vec<(usize, Value)> = check
        .elaboration
        .context
        .iter::<Ends>()
        .map(|(at, end)| (at, end.value))
        .collect();
    let mut seen = Vec::with_capacity(saved.len());
    for &(at, value) in &saved {
        seen.push((at, rebinding.read(check, value, inside)?));
    }
    let context = &mut check.elaboration.context;
    for (at, value) in seen {
        context.get_mut::<Ends>(at).value = value;
    }
    let walked = walk(check);
    let context = &mut check.elaboration.context;
    for (at, value) in saved {
        context.get_mut::<Ends>(at).value = value;
    }
    walked
}

/// The part in work innermost ends: the nodes it was handed on to end
/// what they ended before.
fn end_ends(check: &mut Elaborator<'_>) {
    let run = &mut check.elaboration;
    let ends = run.context.pop::<Ends>();
    for (node, before) in ends.tails.into_iter().rev() {
        match before {
            Some(before) => run.of_statement.ends_at.insert(node, before),
            None => run.of_statement.ends_at.remove(&node),
        };
    }
}

/// The tuple a part's end gives: the current value of each name written,
/// the value, named where the path left (`paths.rs`), or written where
/// the rule asks it as a block ends with none, then each name carried.
pub(crate) fn exit<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    ends: usize,
    value: Option<luminus_kernel::Local>,
    expected: Expected,
) -> Elab<Typed> {
    let (written, carried) = {
        let ends = &check.elaboration.context.get::<Ends>(ends);
        (ends.written.clone(), ends.carried.clone())
    };
    // The value ran as a statement of the block, whatever its type
    // (`paths.rs`), and the tuple holds its name.
    stand_at(check, at_node(node));
    // A meeting decided to give the value alone gives it so.
    if let Some(meeting) = check.elaboration.context.get::<Ends>(ends).meeting
        && !crate::meetings::gives_tuple(check, meeting)
    {
        return match value {
            Some(local) => {
                let typed = check.variable(Fresh::NEW, local)?;
                crate::expression::checked(check, node, typed, expected)
            }
            None => crate::statements::block_value(check, node, None, Some(expected)),
        };
    }
    let value = value.map(Value::Local);
    if let Some((label, _)) = check.elaboration.context.get::<Ends>(ends).label {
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
                check.walked_apart(|check| check.variable(Fresh::NEW, local))?
            }
            _ => {
                let asked = check.elaboration.context.get::<Ends>(ends).value;
                let asked = check.written_typed(asked)?;
                let asked = check.as_expected(&asked)?;
                check.walked_apart(|check| {
                    crate::statements::block_value(check, node, None, Some(asked))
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
        return crate::expression::checked(check, node, called, expected);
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
    crate::call::driven(check, last, step, |check, parameter| {
        let position = parameter.position;
        if left_out[position] {
            return crate::call::argument(check, node, None, parameter, &signs[position]);
        }
        let part = if position < written.len() {
            current(check, written[position])?
        } else if position == written.len() {
            let Some(Value::Local(local)) = value else {
                let asked = parameter.expected;
                return crate::statements::block_value(check, node, None, Some(asked))
                    .map(crate::call::Answer::from);
            };
            check.variable(Fresh::NEW, local)?
        } else {
            current_standing(check, carried[position - written.len() - 1].origin)?
        };
        crate::expression::checked(check, node, part, parameter.expected)
            .map(crate::call::Answer::from)
    })
}

/// What a part hands on of a local it carries, at a call or an end: the
/// local that stands for it, but a token that a use on the path spent,
/// which a call gave back as another, is left out for the search to find
/// as it stands there, and so is the value of a cell, which the token
/// found holds.
fn carried_operand<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    handed: Handed<'s>,
) -> Elab<Operand> {
    if searched(check, handed)? {
        return Ok(Operand::LeftOut(node));
    }
    let part = current_standing(check, handed.origin)?;
    Ok(Operand::Walked { node, part })
}

/// Whether what a part hands on is left out for the search where it is
/// handed (`carried_operand`).
fn searched(check: &mut Elaborator<'_>, handed: Handed<'_>) -> Elab<bool> {
    if handed.cell || !handed.token {
        return Ok(handed.cell);
    }
    let local = standing(check, handed)?;
    Ok(crate::tokens::index::spent(check, local, &[]).is_some())
}

/// What a jump is: a call of a loop in work, `name(...)`, or its
/// `name.break(...)`.
#[derive(Clone, Copy)]
pub(crate) struct Jump<'s> {
    /// Which loop in work, by the place of its frame (`context.rs`).
    pub(crate) of: usize,
    pub(crate) breaks: bool,
    entries: Children<'s>,
    /// The expression of the jump, where a call that does not fit is
    /// blamed.
    call: Node,
}

/// Whether an expression is a jump.
pub(crate) fn is_jump(check: &Elaborator<'_>, node: Node) -> bool {
    jump(check, node).is_some()
}

/// The jump an expression is, where it is one: a call of a loop in work
/// whose body holds the expression outside every function written in
/// it, which a call of the loop would leave (`FunctionBody`).
pub(crate) fn jump<'s>(check: &Elaborator<'s>, node: Node) -> Option<Jump<'s>> {
    let statement = check.elaboration.statement;
    let Expression::Operand { primary, postfixes } = statement.expression(node) else {
        return None;
    };
    let Expression::Name(name) = statement.expression(primary) else {
        return None;
    };
    let of = reached(check, statement.token_text(name))?;
    let postfixes: Vec<Postfix<'s>> = postfixes
        .map(|postfix| statement.postfix(postfix))
        .collect();
    match postfixes[..] {
        [Postfix::Call(entries)] => Some(Jump {
            of,
            breaks: false,
            entries,
            call: node,
        }),
        [Postfix::Break, Postfix::Call(entries)] => Some(Jump {
            of,
            breaks: true,
            entries,
            call: node,
        }),
        _ => None,
    }
}

/// The loop in work a name names whose body holds the walk outside every
/// function written in it, which a call of the loop would leave
/// (`FunctionBody`).
fn reached(check: &Elaborator<'_>, name: &str) -> Option<usize> {
    let of = loop_named(check, name)?;
    let crossed = check
        .elaboration
        .context
        .innermost::<FunctionBody>()
        .is_some_and(|(body, _)| body > of);
    (!crossed).then_some(of)
}

/// A call of a loop that is no jump, `name(...)` where nothing runs
/// (`language/values.md`, `loop`, Where nothing runs): it comes back. It
/// is the call of the loop's join point at the current values, opened in
/// front of its statement as the result of the loop is: the written
/// variables hold what that run left, and its value is the call's. None
/// where code runs, or the call is of no loop the walk is in.
pub(crate) fn comes_back<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    name: &str,
    postfixes: &[Postfix<'s>],
) -> Elab<Option<Typed>> {
    let ([Postfix::Call(entries)], Standing::Erased) = (postfixes, check.standing()) else {
        return Ok(None);
    };
    let Some(of) = reached(check, name) else {
        return Ok(None);
    };
    let subject = check.subject();
    let (written, meeting) = {
        let context = &check.elaboration.context;
        let ends = context.get::<Ends>(context.get::<InWork>(of).ends);
        (ends.written.clone(), ends.meeting)
    };
    let call = call_loop(check, node, of, Some(*entries))?;
    if !meeting.is_none_or(|meeting| crate::meetings::gives_tuple(check, meeting)) {
        return Ok(Some(call));
    }
    let after = match meeting {
        Some(meeting) => crate::meetings::opened_fields(check, meeting),
        None => Vec::new(),
    };
    opened(check, node, &subject, call, &written, &after).map(Some)
}

/// The loop in work a name names, where no local bound since hides it.
pub(crate) fn loop_named(check: &Elaborator<'_>, name: &str) -> Option<usize> {
    let run = &check.elaboration;
    let (of, _) = run
        .context
        .iter::<InWork>()
        .find(|(_, in_work)| in_work.name == name)?;
    match run.find_depth(name) {
        Some(depth) if depth >= run.context.get::<InWork>(of).depth => None,
        _ => Some(of),
    }
}

/// The error of the name of a loop in an expression that is no jump at
/// an end: a call of it, or its `break`, comes back nowhere in code that
/// runs (LUS5002); the name is no value, and `break` is its only field
/// (LUS2011).
pub(crate) fn misplaced_name<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    postfixes: &[Postfix<'s>],
) -> Stop {
    match postfixes {
        [Postfix::Call(_), ..] | [Postfix::Break, Postfix::Call(_), ..] => not_a_jump(check, node),
        _ => check.elaboration.error_found_by(
            Code::NoSuchField,
            "values.md#loop",
            at_node(node),
            Message::new(
                "the name of a loop is no value: it is called, `name()`, or left, `name.break(value)`",
            ),
        ),
    }
}

/// The error of a jump of a loop where it ends no path (LUS5002): a call
/// in code that runs, which comes back nowhere, or a `break` anywhere.
pub(crate) fn not_a_jump(check: &mut Elaborator<'_>, node: Node) -> Stop {
    let message = match check.standing() {
        luminus_kernel::Standing::Erased => Message::new(
            "`name.break(...)` is a jump: it stands as the last expression, or the last statement, of a block that ends a path of the loop's body",
        ),
        _ => Message::new(
            "a call of a loop and `name.break(...)` are jumps: each stands as the last expression, or the last statement, of a block that ends a path of the loop's body",
        ),
    };
    check.elaboration.error_found_by(
        Code::LoopCallNotInTailPosition,
        "values.md#loop",
        at_node(node),
        message,
    )
}

/// What `name.break(...)` leaves its loop with: the one value, or none.
pub(crate) fn break_value(
    check: &mut Elaborator<'_>,
    node: Node,
    jump: Jump<'_>,
) -> Elab<Option<Node>> {
    let statement = check.elaboration.statement;
    let entries: Vec<Node> = jump.entries.collect();
    match entries[..] {
        [] => Ok(None),
        [entry] => Ok(Some(statement.entry(entry).value)),
        _ => Err(check.elaboration.error(
            Code::WrongNumberOfArguments,
            at_node(node),
            Message::new("`break` leaves a loop with one value, or with none"),
        )),
    }
}

/// A jump at an end of a part in work: a call of the loop, at its
/// binders, or the tuple its exit gives, with the value of a `break`
/// named where the path left (`paths.rs`).
pub(crate) fn jumped<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    jump: Jump<'s>,
    ends: usize,
    value: Option<luminus_kernel::Local>,
    expected: Expected,
) -> Elab<Typed> {
    let gives = check.elaboration.context.get::<InWork>(jump.of).ends;
    // An end of a label's entry is an end of the part at whose end the
    // label's sequence stands.
    let mut at = ends;
    while at != gives {
        let Some((_, outer)) = check.elaboration.context.get::<Ends>(at).label else {
            return Err(not_a_jump(check, node));
        };
        at = outer;
    }
    if jump.breaks {
        return match check.elaboration.context.get::<Ends>(gives).meeting {
            Some(meeting) => {
                crate::meetings::broken(check, node, (gives, meeting), value, expected)
            }
            None => exit(check, node, gives, value, expected),
        };
    }
    // A call of a loop stands where it is written.
    let node = jump.call;
    // A call of a loop whose head is not decided is a path of the head,
    // and waits for it (`heads.rs`).
    if let Some(head) = check.elaboration.context.get::<InWork>(jump.of).head
        && crate::heads::waits(check, head)
        && let Some(on) = crate::heads::waited_on(check, head)
    {
        let path = crate::heads::path(check, head)?;
        let step = crate::walk::Step::Turn {
            node,
            head,
            path,
            entries: jump.entries,
            expected,
        };
        let placeholder = crate::walk::postpone(check, step, Some(expected), on, at_node(node))?;
        let value = check.value(&placeholder)?;
        if let Some(at) = check.waits_on(value)? {
            crate::heads::stands(check, head, path, at);
        }
        return Ok(placeholder);
    }
    let typed = call_loop(check, node, jump.of, Some(jump.entries))?;
    crate::expression::checked(check, node, typed, expected)
}

/// A call of a loop: its written variables and what it carries at their
/// current values, and its invariants as `entries` writes them, by name,
/// and found where they are left out.
fn call_loop<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    of: usize,
    entries: Option<Children<'s>>,
) -> Elab<Typed> {
    let (join, written, carried) = {
        let in_work = &check.elaboration.context.get::<InWork>(of);
        (
            in_work.join,
            in_work.written.clone(),
            in_work.carried.clone(),
        )
    };
    let Value::Local(join) = join else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    call_join(
        check,
        node,
        (join, &written, &carried),
        (None, Vec::new()),
        entries,
    )
}

/// A call of a loop's join point: its written variables and what it
/// carries at their current values, the opened parts where it has them,
/// and its invariants as `entries` writes them, by name, and found where
/// they are left out.
fn call_join<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    (join, written, carried): (luminus_kernel::Local, &[&'s str], &[Handed<'s>]),
    (opened, answered): (Option<Operand>, Vec<(usize, crate::tokens::Held)>),
    entries: Option<Children<'s>>,
) -> Elab<Typed> {
    let statement = check.elaboration.statement;
    let mut operands = handed_operands(check, node, written, carried, &answered)?;
    if let Some(opened) = opened {
        operands.insert(written.len(), opened);
    }
    for entry in entries.into_iter().flatten() {
        let entry = statement.entry(entry);
        if entry.name.is_none() {
            return Err(check.elaboration.error(
                Code::WrongNumberOfArguments,
                at_node(entry.value),
                Message::new(
                    "a call of a loop gives an invariant by its name: the written variables go by themselves",
                ),
            ));
        }
    }
    let subject = check.subject();
    let function = check.variable(Fresh::NEW, join)?;
    let written = entries.map(|entries| (entries, crate::call::Callee::Counted));
    call_with(check, node, function, subject, operands, written)
}

/// The operand of the opened parts of a loop's head on a path: the tuple
/// of their values there, at the entry where `path` is none; left out
/// where a value is missing, so that the call says what is wrong.
fn opened_operand(check: &Elaborator<'_>, node: Node, head: usize, path: Option<usize>) -> Operand {
    let values: Option<Vec<Value>> = crate::heads::opened_values(check, head, path)
        .into_iter()
        .collect();
    match values {
        Some(values) => Operand::Values { node, values },
        None => Operand::LeftOut(node),
    }
}

/// A call of a loop taken up once its head is decided (`walk.rs`,
/// `Step::Turn`): the call of its join point with the opened parts of
/// its path.
pub(crate) fn turned<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    (head, path, entries): (usize, usize, Children<'s>),
    expected: Expected,
) -> Elab<Typed> {
    let (join, written, carried) = {
        let at = &check.elaboration.heads[head];
        (at.join, at.written.clone(), at.carried.clone())
    };
    let opened = opened_operand(check, node, head, Some(path));
    let answered = crate::heads::answers(check, head, path);
    let given = (Some(opened), answered);
    let typed = call_join(
        check,
        node,
        (join, &written, &carried),
        given,
        Some(entries),
    )?;
    crate::expression::checked(check, node, typed, expected)
}

/// A `loop` (`language/values.md`, `loop`): its join point bound in front
/// of the statement, and its call. `expected` is the type of its value.
pub(crate) fn loop_<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    (name, invariants, unbounded, body): (Token, Option<Children<'s>>, bool, Node),
    expected: Option<Expected>,
) -> Elab<Typed> {
    let subject = check.subject();
    let statement = check.elaboration.statement;
    let text = statement.token_text(name);
    // The written variables are the locals around it the body writes.
    let written = written_locals(check, node)?;
    // The entry is a path of the loop's head: its invariants are found
    // before the body, and a token one takes is spent there, so the loop
    // does not carry it.
    let invariants: Vec<Item> = invariants.into_iter().flatten().map(Item::Binder).collect();
    let entry = entry_invariants(check, node, &written, &invariants)?;
    // An invariant's name hides the local of that name around the loop.
    let mut bound = written.clone();
    let statement = check.elaboration.statement;
    for item in &invariants {
        if let luminus_syntax::BinderForm::Binder { name, .. } = statement.binder(item.node()) {
            bound.push(statement.token_text(name));
        }
    }
    let mut carried = carried(check, body, &bound)?;
    if let Some(entry) = &entry {
        carried
            .retain(|handed| handed.origin != entry.whole && !entry.found.contains(&handed.origin));
    }
    let carried = with_cells(check, node, carried)?;
    // What the loop hands out is what is read after it. Where nothing
    // runs a call of it may come back, after which every written
    // variable is read (`comes_back`).
    let handed_written = match check.standing() {
        Standing::Erased => written.clone(),
        _ => read_after(check, node, &written),
    };
    let handed = (handed_written, handed_out(check, node, &carried)?);
    // At an end of another part a loop that jumps to a loop around it
    // gives that part's result, as its jumps do; any other is a value
    // there, with a result of its own (`paths.rs`, `hands_on`).
    let inherited = ends_at(check, node).filter(|_| calls_a_loop(check, body));
    // Anywhere else, one that jumps to a loop around it is the entry of a
    // label (`label`).
    if inherited.is_none() && calls_a_loop(check, body) {
        return label(check, node, expected);
    }
    // Its exits meet as the ends of a `match` do (`meetings.rs`): what
    // comes back of the tokens it carries, and of those its body makes, is
    // decided once its body is walked. A value used once read after it by
    // a name, no token, comes back by that name.
    let named: Vec<Handed<'s>> = handed
        .1
        .iter()
        .copied()
        .filter(|handed| !handed.token && !handed.cell)
        .collect();
    let (ends, own) = match inherited {
        Some(ends) => (ends, None),
        None => {
            let value = match expected {
                Some(expected) => expected,
                None => {
                    let typed = unknown_type(check, at_node(node))?;
                    check.as_expected(&typed)?
                }
            };
            let (meeting, result) =
                crate::meetings::begin(check, node, (handed.0.clone(), named.clone()), value)?;
            let depth = check.elaboration.scope.len();
            let ends = check.elaboration.context.push(Ends {
                result,
                written: handed.0.clone(),
                carried: named.clone(),
                value: value.type_(),
                label: None,
                depth,
                meeting: Some(meeting),
                tails: Vec::new(),
            });
            (ends, Some((value, meeting)))
        }
    };
    let walked = join_point(
        check,
        node,
        (text, ends),
        (&written, &carried),
        (&invariants, entry.as_ref()),
        unbounded,
        body,
    );
    let walked = walked.and_then(|join| {
        // What its exits give is decided before the entry calls it.
        let tuple = match own {
            Some((_, meeting)) => crate::meetings::decide(check, node, meeting)?,
            None => false,
        };
        let found = entry.as_ref().map_or(&[][..], |entry| &entry.found[..]);
        let call = call_loop_at_entry(check, node, join, (&written, &carried), found)?;
        Ok((call, tuple))
    });
    if own.is_some() {
        end_ends(check);
    }
    let (call, tuple) = walked?;
    let Some((value, meeting)) = own else {
        // The call is the end itself.
        return match expected {
            Some(expected) => crate::expression::checked(check, node, call, expected),
            None => Ok(call),
        };
    };
    if !tuple {
        return crate::expression::checked(check, node, call, value);
    }
    let after = crate::meetings::opened_fields(check, meeting);
    let opened = opened(check, node, &subject, call, &handed.0, &after)?;
    // The value comes out at the type its field states, which fits the
    // one expected, waiting where an unknown does.
    crate::expression::checked(check, node, opened, value)
}

/// The join point of a loop, bound in front of the statement in work.
/// The answer is the loop in work, popped, with its join point.
fn join_point<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    (name, ends): (&'s str, usize),
    (written, carried): (&[&'s str], &[Handed<'s>]),
    invariants: (&[Item], Option<&Entry>),
    unbounded: bool,
    body: Node,
) -> Elab<InWork<'s>> {
    let Some(mut writing) = front::take(check) else {
        return Err(check.elaboration.error_found_by(
            Code::CallIsNoTerm,
            "theory.md#rules",
            at_node(node),
            Message::new("a loop runs, and nothing runs here"),
        ));
    };
    let statement = writing.statement;
    let outcome = crate::front::write_in_front(check, statement, (), |check, ()| {
        join_in(
            check,
            &mut writing,
            node,
            (name, ends),
            (written, carried),
            invariants,
            unbounded,
            body,
        )
    });
    front::put(check, writing);
    outcome
}

#[expect(clippy::too_many_arguments, reason = "the parts of a loop")]
fn join_in<'s>(
    check: &mut Elaborator<'s>,
    writing: &mut crate::statements::Writing<'s>,
    node: Node,
    (name, ends): (&'s str, usize),
    (written, carried): (&[&'s str], &[Handed<'s>]),
    (invariants, entry): (&[Item], Option<&Entry>),
    unbounded: bool,
    body: Node,
) -> Elab<InWork<'s>> {
    // A loop that may end has a fuel, last, whose measure is found once
    // its body is walked (`measure.rs`).
    let fueled = !unbounded && crate::measure::available(check);
    let result = check.elaboration.context.get::<Ends>(ends).result;
    // Where its exits meet and what crosses is not decided yet, its result
    // is decided with the meeting, and read under its binders.
    let meeting = check
        .elaboration
        .context
        .get::<Ends>(ends)
        .meeting
        .filter(|&meeting| !crate::meetings::is_decided(check, meeting));
    writing.reserve(check, 1);
    let interned = check.writer_mut().name(name);
    // A join point is code of the function around it, and of its kind
    // where it stands.
    let kind = match check.standing() {
        Standing::Erased => luminus_terms::Kind::Erased,
        _ => luminus_terms::Kind::Runs,
    };
    let mut made = None;
    let fuel = fueled.then_some(&mut made);
    let declaring = check.join_begins(Fresh::NEW, Some(interned));
    let parts = (kind, node);
    let (signature, opened, head_parts) = signature(
        check,
        parts,
        (written, carried),
        (invariants, entry),
        (result.type_(), meeting),
        fuel,
    )?;
    let layout = Layout {
        written: written.len(),
        opened: opened.is_some(),
        carried: carried.len(),
        invariants: invariants.len(),
        fueled,
    };
    let (binding, awaited) = declaring.answer(check, &mut writing.sequence, signature)?;
    // A loop none of whose binders takes a value used once carries no
    // token: nothing crosses its exits.
    if let Some(meeting) = check.elaboration.context.get::<Ends>(ends).meeting {
        let join = binding.expected().type_();
        crate::meetings::decided_unless_carried(check, node, meeting, join)?;
    }
    // Where what it carries has parts, its head decides them once the
    // body is walked (`heads.rs`).
    let head = match (opened, binding.name()) {
        (Some(opened), Value::Local(join)) => {
            let made = (join, written.to_vec(), carried.to_vec());
            let head = crate::heads::Head::new(node, made, Some(opened), head_parts);
            check.elaboration.heads.push(head);
            Some(check.elaboration.heads.len() - 1)
        }
        _ => None,
    };
    // The join point is a name of the sequence with no name of the
    // source: the loop's name is in scope in its body alone.
    check.elaboration.enter(None, binding.name());
    let in_work = InWork {
        name,
        node,
        join: binding.name(),
        depth: check.elaboration.scope.len(),
        ends,
        written: written.to_vec(),
        carried: carried.to_vec(),
        head,
    };
    // The fuel outlives the frame: `measure::ends` reads it after the
    // body.
    if let (Some(made), Value::Local(join)) = (made, binding.name()) {
        crate::measure::begins(check, join, layout.fuel_at(), made);
    }
    check.elaboration.context.push(in_work);
    let inside = check.elaboration.scope.len();
    let level = WriterLevel::now(check);
    let source = SourceBinders::new(check, invariants);
    let expected = binding.expected();
    let rebinding = Rebinding::of(check, written, layout.opened, carried)?;
    let function = crate::functions::function_driven(
        check,
        (expected, Some(awaited)),
        Some(kind),
        layout.count(),
        |check, position| match layout.place(position) {
            Place::Written(at) => Some(check.writer_mut().name(written[at])),
            Place::Carried(at) => carried[at].name.map(|name| check.writer_mut().name(name)),
            Place::Opened | Place::Fuel => None,
            Place::Invariant(at) => source.name(check, at),
        },
        |check, position, local, mark| match layout.place(position) {
            Place::Written(at) => check
                .elaboration
                .enter_marked(Some(written[at]), local, mark),
            Place::Carried(at) if !carried[at].cell => {
                let origin = carried[at].origin;
                check
                    .elaboration
                    .enter_standing_for(carried[at].name, local, mark, origin);
            }
            Place::Carried(at) => check
                .elaboration
                .enter_marked(carried[at].name, local, mark),
            Place::Opened => check.elaboration.enter_marked(None, local, mark),
            Place::Fuel => {
                crate::measure::binder_entered(check, local);
                check.elaboration.enter_marked(None, local, mark);
            }
            // An invariant stands for what the entry found, which the
            // search inside does not offer.
            Place::Invariant(at) => {
                let origin = entry.and_then(|entry| entry.found.get(at).copied());
                source.bound_for(check, at, local, origin);
            }
        },
        // The body ends the part whose result the loop gives, and reads
        // the binders in place of the locals they stand for. Once it is
        // walked, its head is decided and the calls that wait on it go on.
        |check, _, asked| {
            hand_on(check, body, ends);
            if let Some(head) = head {
                let binders: Vec<Value> = check.elaboration.scope[inside..=inside + layout.written]
                    .iter()
                    .map(|entry| entry.local)
                    .collect();
                let reads = (rebinding.clone(), level, layout.given());
                crate::heads::enters(check, head, reads, &binders);
            }
            under_binders(check, (&rebinding, level), |check| {
                front::body(check, (asked, Some(ends)), |check| {
                    let walked = self::body(check, body, asked)?;
                    if let Some(head) = head {
                        crate::heads::decide(check, head)?;
                    }
                    Ok(walked)
                })
            })
        },
    );
    check.elaboration.leave(inside);
    let in_work = check.elaboration.context.pop::<InWork>();
    let function = match function {
        Ok(function) => function,
        Err(stop) => {
            if fueled {
                check.elaboration.context.pop::<crate::measure::Fuel>();
            }
            return Err(stop);
        }
    };
    let calls = check.join_calls()?;
    let place = check.elaboration.place(at_node(node));
    let order = match (unbounded, fueled) {
        (true, _) => Ok(None),
        (false, true) => crate::measure::ends(check, &calls, place, crate::measure::Recursion::Loop).map(Some),
        (false, false) => match crate::termination::join_order(&calls, place) {
            Some(order) => Ok(Some(order)),
            None => Err(check.elaboration.error_found_by(
                Code::CannotProveItEnds,
                "values.md#loop",
                at_node(node),
                Message::new(
                    "cannot prove that this loop ends: no written variable is a piece of what it held at the head of the turn at every call; write a `fuel`, or `unbounded`",
                ),
            )),
        },
    };
    let order = match order {
        Ok(order) => order,
        Err(stop) => {
            // The statement is written as one that may not end, so the
            // sequence stays whole; the error refuses it.
            join_ended(check, &mut writing.sequence, binding, function, None)?;
            return Err(stop);
        }
    };
    // What the statement says of how the loop ends stands at the loop.
    stand_at(check, at_node(node));
    join_ended(
        check,
        &mut writing.sequence,
        binding,
        function,
        order.as_deref(),
    )?;
    Ok(in_work)
}

/// The end of the rule of a statement that binds a join point, driven:
/// its function compared with its type, then the statement ended
/// (`luminus_kernel`, `join.rs`). The answer is the name.
pub(crate) fn join_ended(
    check: &mut Elaborator<'_>,
    sequence: &mut luminus_kernel::Sequence,
    binding: luminus_kernel::JoinBinding,
    function: Typed,
    order: Option<&[u32]>,
) -> Elab<Value> {
    let walked = binding.function(check, function)?;
    let walked = crate::unify::next(check, walked)?;
    Ok(walked.ends(check, sequence, order)?)
}

/// The rule of a statement that binds a label, from its type to its name
/// bound, driven: `written` walks the type in the position the rule
/// entered (`luminus_kernel`, `join.rs`).
pub(crate) fn label_bound<'s>(
    check: &mut Elaborator<'s>,
    sequence: &mut luminus_kernel::Sequence,
    written: impl FnOnce(&mut Elaborator<'s>) -> Elab<Typed>,
) -> Elab<luminus_kernel::LabelBinding> {
    let declaring = check.label_begins(Fresh::NEW, sequence, None)?;
    let written = written(check)?;
    let typed = declaring.answer(check, written)?;
    let typed = crate::unify::next(check, typed)?;
    Ok(typed.bound(check, sequence)?)
}

/// The end of the rule of a statement that binds a label, driven: its
/// entry compared with the type of the sequence, then its parameters
/// bound, each named as `names` says, and the rest of the sequence
/// opened as its body. The answer is the parameters.
pub(crate) fn label_ended(
    check: &mut Elaborator<'_>,
    sequence: &mut luminus_kernel::Sequence,
    binding: luminus_kernel::LabelBinding,
    entry: Typed,
    names: &[Option<&str>],
) -> Elab<Vec<Value>> {
    let entry = binding.entry(check, entry)?;
    let entry = crate::unify::next(check, entry)?;
    let interned: Vec<Option<luminus_terms::Name>> = names
        .iter()
        .map(|name| name.map(|name| check.writer_mut().name(name)))
        .collect();
    Ok(entry.ends(check, sequence, &interned)?)
}

/// The places of a loop's binders (`language/values.md`, `loop`, The
/// translation): its written variables, the binder of its opened parts
/// where something it carries has parts (`heads.rs`), what it carries, its
/// invariants and its fuel.
#[derive(Clone, Copy)]
struct Layout {
    written: usize,
    opened: bool,
    carried: usize,
    invariants: usize,
    fueled: bool,
}

/// What a binder of a loop's join point is.
#[derive(Clone, Copy)]
enum Place {
    Written(usize),
    Opened,
    Carried(usize),
    Invariant(usize),
    Fuel,
}

impl Layout {
    /// The binders a call gives before its invariants.
    fn given(self) -> usize {
        self.written + usize::from(self.opened) + self.carried
    }

    fn fuel_at(self) -> usize {
        self.given() + self.invariants
    }

    fn count(self) -> usize {
        self.fuel_at() + usize::from(self.fueled)
    }

    fn place(self, position: usize) -> Place {
        let opened = usize::from(self.opened);
        if position < self.written {
            Place::Written(position)
        } else if self.opened && position == self.written {
            Place::Opened
        } else if position < self.given() {
            Place::Carried(position - self.written - opened)
        } else if position < self.fuel_at() {
            Place::Invariant(position - self.given())
        } else {
            Place::Fuel
        }
    }
}

/// A value a loop carries whose type has parts the head decides
/// (`heads.rs`): its place among what is carried, the arguments of its
/// type at the entry, their types, the written variables whose value at
/// the entry each is, and which are parts. An argument by which the
/// search chooses a token, its address and its part, and one that is a
/// type, says which token it is, as its former does: it is no part, and
/// stays as the entry wrote it, over the binders, so one the entry wrote
/// over written variables follows them.
struct Parted<'s> {
    index: usize,
    arguments: Vec<Value>,
    types: Vec<Value>,
    follows: Vec<crate::heads::Follows<'s>>,
    parts: Vec<bool>,
}

/// The values a loop carries whose types have parts (`Parted`): each token
/// in a loop that runs whose type at the entry is a former, a constructor
/// or a declared member called on arguments. The value of a
/// cell, and the access that holds it, have none: the value is a written
/// variable of its own (`with_cells`).
fn parted<'s>(
    check: &mut Elaborator<'s>,
    kind: luminus_terms::Kind,
    written: &[&'s str],
    carried: &[Handed<'s>],
) -> Elab<Vec<Parted<'s>>> {
    if kind == luminus_terms::Kind::Erased {
        return Ok(Vec::new());
    }
    let mut parted = Vec::new();
    for (index, &handed) in carried.iter().enumerate() {
        if handed.cell
            || index
                .checked_sub(1)
                .is_some_and(|before| carried[before].cell)
        {
            continue;
        }
        // A value used once that is no token is the binder itself at every
        // call, since the body takes it only on a path that leaves: its
        // type never differs there.
        if !handed.token {
            continue;
        }
        let local = standing(check, handed)?;
        let type_ = check.local_type(local);
        let Some(arguments) = crate::meetings::arguments(check, type_)? else {
            continue;
        };
        let types = crate::meetings::argument_types(check, type_, &arguments)?;
        let choosing = crate::tokens::choosing(check, type_)?;
        let mut follows = Vec::with_capacity(arguments.len());
        let mut parts = Vec::with_capacity(arguments.len());
        for (position, (&argument, &of)) in arguments.iter().zip(&types).enumerate() {
            follows.push(followed(check, written, argument, of)?);
            let sort = matches!(check.weak_head(of)?, Value::Sort(..));
            parts.push(!sort && !choosing.contains(&position));
        }
        if parts.iter().any(|&part| part) {
            parted.push(Parted {
                index,
                arguments,
                types,
                follows,
                parts,
            });
        }
    }
    Ok(parted)
}

/// The written variables whose value where the walk stands is `value`,
/// of the type `of`, in the order of their bindings: one of that type, or
/// one whose number through the view of its type it is.
fn followed<'s>(
    check: &mut Elaborator<'s>,
    written: &[&'s str],
    value: Value,
    of: Value,
) -> Elab<crate::heads::Follows<'s>> {
    let mut follows = Vec::new();
    for &name in written {
        let Some((local, _)) = local_of(check, name) else {
            continue;
        };
        let type_ = type_of(check, name)?;
        if check.converts_with_parts_open(type_, of)? {
            if check.converts_with_parts_open(local, value)? {
                follows.push((name, local, None));
            }
            continue;
        }
        let Some(view) = crate::views::view_of(check, type_)? else {
            continue;
        };
        if !check.converts_with_parts_open(view.system, of)? {
            continue;
        }
        let callee = luminus_kernel::Callee::Field(view.view, 0);
        let number = crate::unify::applied(check, callee, &[local])?.0;
        if check.converts_with_parts_open(number, value)? {
            follows.push((name, local, Some(view)));
        }
    }
    Ok(follows)
}

/// The tuple type of the parts of what a loop carries, each erased, at
/// its type at the entry: the type of its opened binder (`heads.rs`).
fn opened_tuple(check: &mut Elaborator<'_>, types: &[Value]) -> Elab<Value> {
    let depth = check.elaboration.scope.len();
    let typed = crate::signatures::tuple_type_driven(
        check,
        types.len(),
        |check, position, _| {
            Ok(BinderPart {
                name: None,
                mark: Some(luminus_terms::Class::Ghost),
                constant: false,
                type_: check.written_typed(types[position])?,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, local| check.elaboration.enter(None, local),
    );
    check.elaboration.leave(depth);
    Ok(check.value(&typed?)?)
}

/// The unknowns of the parts of a value a loop carries (`heads.rs`), made
/// in the scope around the loop, before its binders: each a function of
/// the written variables and the opened binder, of the type of its place
/// in the former, so the signature reads it applied to its binders and
/// the body to its own, a Miller pattern either way. A join point's
/// function is typed under its own name, a level past its type: an
/// unknown made among the binders of the type would be read in the body
/// at shifted levels, which nothing can solve another unknown to. The
/// answer is, for each argument, the unknown and its value.
fn part_unknowns(
    check: &mut Elaborator<'_>,
    node: Node,
    written: &[&str],
    (type_, opened): (Value, Value),
    parted: &Parted<'_>,
) -> Elab<Vec<Option<(luminus_terms::Unknown, Value)>>> {
    let forced = check.force(type_)?;
    let Some(declared) = check.head_type(forced)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let rebinding = Rebinding::of(check, written, false, &[])?;
    let mut made: Vec<Option<(luminus_terms::Unknown, Value)>> =
        Vec::with_capacity(parted.parts.len());
    for &part in &parted.parts {
        if !part {
            made.push(None);
            continue;
        }
        let depth = check.elaboration.scope.len();
        let level = WriterLevel::now(check);
        let typed = crate::signatures::function_type_driven(
            check,
            written.len() + 1,
            Some(luminus_terms::Kind::Erased),
            (None, None),
            |check, position, _| {
                let type_ = match written.get(position) {
                    Some(name) => {
                        let type_ = type_of(check, name)?;
                        rebinding.written(check, type_, level, position)?
                    }
                    None => check.written_typed(opened)?,
                };
                Ok::<_, Stop>(BinderPart {
                    name: None,
                    mark: Some(luminus_terms::Class::Ghost),
                    constant: false,
                    type_,
                })
            },
            |_, _, _, _| Ok(DefaultPart::Written),
            |check, _, local| check.elaboration.enter(None, local),
            // The type of its place, given the arguments before it as they
            // read over these binders: a part applied to them, any other
            // as the entry wrote it.
            |check, _| {
                let binders: Vec<Value> = check.elaboration.scope[depth..]
                    .iter()
                    .map(|entry| entry.local)
                    .collect();
                let mut telescope = check.telescope(declared)?;
                for (at, before) in made.iter().enumerate() {
                    let argument = match before {
                        Some((_, part)) => {
                            let callee = luminus_kernel::Callee::Value(*part);
                            crate::unify::applied(check, callee, &binders)?.0
                        }
                        None => {
                            let entry = parted.arguments[at];
                            let typed = rebinding.written(check, entry, level, written.len())?;
                            check.value(&typed)?
                        }
                    };
                    crate::unify::give_fitted(check, &mut telescope, argument)?;
                }
                let type_ = check.parameter(&telescope)?;
                Ok(check.written_typed(type_)?)
            },
        );
        check.elaboration.leave(depth);
        let expected = check.as_expected(&typed?.0)?;
        let (unknown, hole) = crate::expression::unknown_at(
            check,
            expected,
            at_node(node),
            crate::unknowns::Purpose::Made,
        )?;
        let hole = check.value(&hole)?;
        made.push(Some((unknown, hole)));
    }
    Ok(made)
}

/// The function type of a loop's join point (`Layout`): its written
/// variables at their types, the binder of its opened parts, whose type is
/// an unknown, what it carries, each value with parts at its former on
/// an unknown for each, its invariants as the entry read them, to its
/// result. The answer is the type, and the parts with the opened binder
/// where it has them.
#[allow(clippy::type_complexity)]
fn signature<'s>(
    check: &mut Elaborator<'s>,
    (kind, node): (luminus_terms::Kind, Node),
    (written, carried): (&[&'s str], &[Handed<'s>]),
    (invariants, entry): (&[Item], Option<&Entry>),
    (result, meeting): (Value, Option<usize>),
    mut fuel: Option<&mut Option<crate::measure::Made>>,
) -> Elab<(
    Typed,
    Option<(luminus_kernel::Local, luminus_terms::Unknown)>,
    Vec<crate::heads::Part<'s>>,
)> {
    let parted = parted(check, kind, written, carried)?;
    let layout = Layout {
        written: written.len(),
        opened: !parted.is_empty(),
        carried: carried.len(),
        invariants: invariants.len(),
        fueled: fuel.is_some(),
    };
    let mut types: Vec<(Value, Option<luminus_terms::Class>)> = Vec::with_capacity(written.len());
    for name in written {
        types.push((type_of(check, name)?, mark_of(check, name)));
    }
    let rebinding = Rebinding::of(check, written, layout.opened, carried)?;
    let depth = check.elaboration.scope.len();
    let level = WriterLevel::now(check);
    let mut marks = Vec::with_capacity(carried.len());
    for index in 0..carried.len() {
        marks.push(handed_type(check, carried, index, (depth, layout.given()))?.1);
    }
    let source = SourceBinders::new(check, invariants);
    let opened = std::cell::Cell::new(None);
    // The opened binder holds a field for every part, at its type at the
    // entry; the parts of each value carried are made in the scope around
    // the loop, and so is what its calls wait on.
    let opened_type = match layout.opened {
        true => {
            let types: Vec<Value> = parted
                .iter()
                .flat_map(|one| {
                    let parts = one.parts.iter();
                    one.types
                        .iter()
                        .zip(parts)
                        .filter(|(_, part)| **part)
                        .map(|(type_, _)| *type_)
                })
                .collect();
            Some(opened_tuple(check, &types)?)
        }
        false => None,
    };
    let gate = match layout.opened {
        true => {
            let typed = unknown_type(check, at_node(node))?;
            let value = check.value(&typed)?;
            check.waits_on(value)?
        }
        false => None,
    };
    let mut parts: Vec<crate::heads::Part<'s>> = Vec::new();
    let mut made: Vec<Vec<Option<Value>>> = Vec::with_capacity(parted.len());
    for one in &parted {
        let Some(opened_type) = opened_type else {
            break;
        };
        let local = standing(check, carried[one.index])?;
        let type_ = check.local_type(local);
        let unknowns = part_unknowns(check, node, written, (type_, opened_type), one)?;
        let mut values = Vec::with_capacity(unknowns.len());
        for (argument, made) in unknowns.into_iter().enumerate() {
            let Some((unknown, value)) = made else {
                values.push(None);
                continue;
            };
            parts.push(crate::heads::Part {
                carried: one.index,
                argument: argument as u32,
                unknown,
                type_: one.types[argument],
                entry: one.arguments[argument],
                follows: one.follows[argument].clone(),
            });
            values.push(Some(value));
        }
        made.push(values);
    }
    let typed = crate::signatures::function_type_driven(
        check,
        layout.count(),
        Some(kind),
        (None, None),
        |check, position, _| match layout.place(position) {
            Place::Written(at) => {
                let (type_, mark) = types[at];
                let type_ = rebinding.written(check, type_, level, position)?;
                // A constant the loop writes is a binder of its join
                // point, which the kernel refuses as written on a path it
                // does not decide (LUS2034).
                let name = written[at];
                let constant = matches!(local_of(check, name),
                    Some((Value::Local(local), _)) if check.is_constant(local));
                Ok::<_, Stop>(BinderPart {
                    name: Some(check.writer_mut().name(name)),
                    mark,
                    constant,
                    type_,
                })
            }
            // Erased, of a type the head solves once the body is walked.
            Place::Opened => Ok(BinderPart {
                name: None,
                mark: Some(luminus_terms::Class::Ghost),
                constant: false,
                type_: check.written_typed(opened_type.ok_or(luminus_kernel::Wrong::Malformed)?)?,
            }),
            // What is carried is typed over the binders before it.
            Place::Carried(index) => {
                let (type_, mark) = handed_type(check, carried, index, (depth, position))?;
                let mut type_ = rebinding.written(check, type_, level, position)?;
                // A value with parts is its former on each part applied to
                // the written variables and the opened binder.
                if let Some(at) = parted.iter().position(|one| one.index == index) {
                    let binders: Vec<Value> = check.elaboration.scope
                        [depth..=depth + written.len()]
                        .iter()
                        .map(|entry| entry.local)
                        .collect();
                    let value = check.value(&type_)?;
                    let mut arguments = crate::meetings::arguments(check, value)?
                        .ok_or(luminus_kernel::Wrong::Malformed)?;
                    for (argument, part) in arguments.iter_mut().zip(&made[at]) {
                        if let Some(part) = part {
                            let callee = luminus_kernel::Callee::Value(*part);
                            *argument = crate::unify::applied(check, callee, &binders)?.0;
                        }
                    }
                    let with = check
                        .with_arguments(value, &arguments)?
                        .ok_or(luminus_kernel::Wrong::Malformed)?;
                    type_ = check.written_typed(with)?;
                }
                let name = carried[index]
                    .name
                    .map(|name| check.writer_mut().name(name));
                Ok(BinderPart {
                    name,
                    mark,
                    constant: false,
                    type_,
                })
            }
            // An invariant is of the type the entry read, given the
            // binders.
            Place::Invariant(at) => {
                let Some(entry) = entry else {
                    return Err(luminus_kernel::Wrong::Malformed.into());
                };
                let read = (written.len(), depth);
                let type_ = invariant_type(check, entry.shape, read, (depth + layout.given(), at))?;
                Ok(BinderPart {
                    name: source.name(check, at),
                    mark: source.mark(check, at),
                    constant: false,
                    type_: rebinding.written(check, type_, level, position)?,
                })
            }
            Place::Fuel => {
                let binders: Vec<(Option<&str>, Value)> = check.elaboration.scope[depth..]
                    .iter()
                    .map(|entry| (entry.name, entry.local))
                    .collect();
                let (type_, made) = crate::measure::binder(check, node, &binders, written.len())?;
                if let Some(slot) = fuel.as_deref_mut() {
                    *slot = Some(made);
                }
                Ok(BinderPart {
                    name: None,
                    mark: None,
                    constant: false,
                    type_,
                })
            }
        },
        |check, position, _, asked| match layout.place(position) {
            // The value of a cell is found where the access to it is.
            Place::Carried(index) if carried[index].cell => Ok(DefaultPart::Found),
            Place::Written(_) | Place::Opened | Place::Carried(_) => Ok(DefaultPart::Written),
            // The fuel is found, as `= _` is: a call leaves it out
            // (`measure.rs`, `at_call`).
            Place::Fuel => Ok(DefaultPart::Found),
            // An invariant left out is found, as a binder with `= _` is.
            Place::Invariant(at) => Ok(match source.default(check, at, asked)? {
                DefaultPart::Written => DefaultPart::Found,
                other => other,
            }),
        },
        |check, position, local| match layout.place(position) {
            Place::Written(at) => {
                let mark = types[at].1;
                check
                    .elaboration
                    .enter_marked(Some(written[at]), local, mark);
            }
            Place::Opened => {
                if let Value::Local(local) = local {
                    opened.set(Some(local));
                }
                check
                    .elaboration
                    .enter_marked(None, local, Some(luminus_terms::Class::Ghost));
            }
            Place::Carried(index) => {
                check
                    .elaboration
                    .enter_marked(carried[index].name, local, marks[index]);
            }
            Place::Fuel => check.elaboration.enter_marked(None, local, None),
            Place::Invariant(at) => source.bound(check, at, local),
        },
        |check, _| match meeting {
            // The result is an unknown under the binders, which the
            // meeting solves to what it decides, read over them.
            Some(meeting) => {
                let typed = crate::expression::unknown_type(check, at_node(node))?;
                let value = check.value(&typed)?;
                let inner = check
                    .waits_on(value)?
                    .ok_or(luminus_kernel::Wrong::Malformed)?;
                crate::meetings::read_under(
                    check,
                    meeting,
                    (inner, rebinding.clone()),
                    (level, layout.given()),
                );
                Ok(typed)
            }
            None => rebinding.written(check, result, level, layout.given()),
        },
    );
    check.elaboration.leave(depth);
    let typed = typed?.0;
    let opened = match (opened.get(), gate) {
        (Some(binder), Some(gate)) => Some((binder, gate)),
        _ => None,
    };
    Ok((typed, opened, parts))
}

/// The invariants of a loop at its entry (`language/values.md`, `loop`,
/// Invariants), found before the body is walked, so that a token the
/// entry gives one is spent there and the loop does not carry it.
///
/// Their telescope is walked once, as the tuple type of the written
/// variables, erased, then the invariants: each invariant's type is read
/// over the written variables as fields, so what it proves of them, as a
/// hole in it, holds for any values (`Entry`). At the entry the tuple is
/// given the current values and each invariant left out is found there as
/// a binder with `= _` is; it is bound in front of the statement and
/// opened into locals with no name. The join point's invariants are the
/// same types given its binders (`signature`). Time: the telescope once,
/// and the call of a tuple.
fn entry_invariants<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    written: &[&'s str],
    invariants: &[Item],
) -> Elab<Option<Entry>> {
    if invariants.is_empty() {
        return Ok(None);
    }
    let source = SourceBinders::new(check, invariants);
    let rebinding = Rebinding::of(check, written, false, &[])?;
    let depth = check.elaboration.scope.len();
    let level = WriterLevel::now(check);
    let count = written.len() + invariants.len();
    // The tuple's type, and the tuple, are settled before the body: what
    // waits in them is taken up here.
    let since = crate::unify::Since::begin(check);
    let typed = crate::signatures::tuple_type_driven(
        check,
        count,
        |check, position, _| match written.get(position) {
            Some(name) => {
                let type_ = type_of(check, name)?;
                let type_ = rebinding.written(check, type_, level, position)?;
                let name = Some(check.writer_mut().name(name));
                Ok(BinderPart {
                    name,
                    mark: Some(luminus_terms::Class::Ghost),
                    constant: false,
                    type_,
                })
            }
            None => {
                let at = position - written.len();
                let part = source.binder(check, at)?;
                invariant_erased(check, &part, invariants[at])?;
                Ok(part)
            }
        },
        |check, position, _, asked| match position.checked_sub(written.len()) {
            None => Ok(DefaultPart::Written),
            Some(at) => Ok(match source.default(check, at, asked)? {
                DefaultPart::Written => DefaultPart::Found,
                other => other,
            }),
        },
        |check, position, local| match written.get(position) {
            Some(name) => {
                let mark = Some(luminus_terms::Class::Ghost);
                check.elaboration.enter_marked(Some(*name), local, mark);
            }
            None => source.bound(check, position - written.len(), local),
        },
    );
    check.elaboration.leave(depth);
    let typed = typed?;
    let shape = check.value(&typed)?;
    let expected = check.as_expected(&typed)?;
    let whole = crate::statements::bind_walked_value(check, node, &mut |check| {
        let weak = check.weak_head(expected.type_())?;
        let telescope = check.open(weak)?;
        let signs = check.signature(&telescope)?;
        let left_out: Vec<bool> = (0..count)
            .map(|position| position >= written.len())
            .collect();
        let last = crate::tokens::given_last(check, &telescope, &left_out)?;
        let step = check.tuple(Fresh::NEW, expected, count)?;
        crate::call::driven(check, last, step, |check, parameter| {
            let position = parameter.position;
            if let Some(name) = written.get(position) {
                let part = current(check, name)?;
                return crate::expression::checked(check, node, part, parameter.expected)
                    .map(crate::call::Answer::from);
            }
            crate::call::argument(check, node, None, parameter, &signs[position])
        })
    })?;
    crate::unify::settle_statement(check, since)?;
    let Value::Local(whole) = whole else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let opened = crate::statements::opened_statement(check, whole, &vec![None; count])?;
    Ok(Some(Entry {
        shape,
        whole,
        found: opened[written.len()..].to_vec(),
    }))
}

/// What the entry of a loop found of its invariants (`entry_invariants`):
/// the tuple type of the written variables and the invariants, the local
/// of the tuple, and a local for each invariant.
struct Entry {
    shape: Value,
    whole: luminus_kernel::Local,
    found: Vec<luminus_kernel::Local>,
}

/// The type of the invariant at `at` of a loop, read over the binders
/// before it (`Entry`): the entry's telescope given the written variables
/// at the binders that hold them, from `depth` of the scope, and the
/// invariants before it at theirs, from `invariants`.
fn invariant_type(
    check: &mut Elaborator<'_>,
    shape: Value,
    (written, depth): (usize, usize),
    (invariants, at): (usize, usize),
) -> Elab<Value> {
    let weak = check.weak_head(shape)?;
    let mut telescope = check.open(weak)?;
    let given = (0..written).map(|position| depth + position);
    let before = (0..at).map(|position| invariants + position);
    for place in given.chain(before) {
        let local = check.elaboration.scope[place].local;
        crate::unify::give_fitted(check, &mut telescope, local)?;
    }
    Ok(check.parameter(&telescope)?)
}

/// An invariant runs nothing: a value that runs is a written variable
/// (LUS2022).
fn invariant_erased(check: &mut Elaborator<'_>, part: &BinderPart, item: Item) -> Elab<()> {
    let type_ = check.value(&part.type_)?;
    match check.held(part.mark, type_, Held::Linear) {
        Ok(Held::Ghost | Held::Tracked) => Ok(()),
        Ok(Held::Free | Held::Linear) => Err(check.elaboration.error_found_by(
            Code::DefaultDoesNotFit,
            "values.md#loop",
            at_node(item.node()),
            Message::new(
                "an invariant does not run: a value that runs is a local bound before the loop and written in its body",
            ),
        )),
        Err(luminus_kernel::Refusal::Stuck(_)) => Ok(()),
        Err(luminus_kernel::Refusal::Wrong(wrong) | luminus_kernel::Refusal::Differs(wrong, _)) => Err(wrong.into()),
    }
}

/// The current values of the written variables and of what is carried,
/// the first binders of a loop's join point, by their places: a value
/// carried with parts is the token its path recorded where `answered`
/// has one (`heads.rs`).
fn handed_operands<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    written: &[&'s str],
    carried: &[Handed<'s>],
    answered: &[(usize, crate::tokens::Held)],
) -> Elab<Vec<Operand>> {
    let mut operands: Vec<Operand> = Vec::new();
    for name in written {
        let part = current(check, name)?;
        operands.push(Operand::Walked { node, part });
    }
    for (index, &handed) in carried.iter().enumerate() {
        let operand = match answered.iter().find(|(at, _)| *at == index) {
            Some((_, held)) => {
                let part = check.walked_apart(|check| crate::tokens::written(check, held))?;
                Operand::Walked { node, part }
            }
            None => carried_operand(check, node, handed)?,
        };
        operands.push(operand);
    }
    Ok(operands)
}

/// The call of a loop where it is written: its written variables and what
/// it carries as they are before it, and its invariants as the entry found
/// them (`entry_invariants`).
fn call_loop_at_entry<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    join: InWork<'s>,
    (written, carried): (&[&'s str], &[Handed<'s>]),
    entry: &[luminus_kernel::Local],
) -> Elab<Typed> {
    let Value::Local(local) = join.join else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let mut operands = handed_operands(check, node, written, carried, &[])?;
    if let Some(head) = join.head {
        operands.insert(written.len(), opened_operand(check, node, head, None));
    }
    for &invariant in entry {
        let part = check.walked_apart(|check| check.variable(Fresh::NEW, invariant))?;
        operands.push(Operand::Walked { node, part });
    }
    let subject = check.subject();
    let function = check.variable(Fresh::NEW, local)?;
    call_with(check, node, function, subject, operands, None)
}

/// What a loop carries, with the value of each cell it writes before the
/// access to the cell (`language/values.md`, `loop`, Locals of the
/// body): a write to a local with an address writes its access, whose
/// content then differs at each call, so the content is
/// `.Initialized(v)` over an erased binder `v` the loop writes, as a
/// written variable. O(the cells written times what is carried).
fn with_cells<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    mut carried: Vec<Handed<'s>>,
) -> Elab<Vec<Handed<'s>>> {
    for written in written_by(check, node) {
        let name = written.name;
        let Some((Value::Local(at), _)) = local_of(check, name) else {
            continue;
        };
        if crate::cells::cell_of(check, at).is_none() {
            continue;
        }
        let mut found = None;
        for (index, &handed) in carried.iter().enumerate() {
            if !handed.token {
                continue;
            }
            let local = standing(check, handed)?;
            let type_ = check.local_type(local);
            if let Some(address) = crate::tokens::access_address(check, type_)?
                && check.converts_as_it_stands(address, Value::Local(at))?
            {
                found = Some(index);
                break;
            }
        }
        if let Some(index) = found {
            let cell = Handed {
                origin: at,
                name: None,
                token: false,
                cell: true,
            };
            carried.insert(index, cell);
        }
    }
    Ok(carried)
}

/// The type and the mark of what a part hands on, its binder or field
/// at `position` of a telescope begun at `depth` of the scope: the
/// value of a cell is of the type the cell holds, erased, and the access
/// after it holds that value.
fn handed_type<'s>(
    check: &mut Elaborator<'s>,
    carried: &[Handed<'s>],
    index: usize,
    (depth, position): (usize, usize),
) -> Elab<(Value, Option<luminus_terms::Class>)> {
    let handed = carried[index];
    if handed.cell {
        let held = crate::cells::cell_of(check, handed.origin)
            .ok_or(luminus_kernel::Wrong::Malformed)?
            .held;
        return Ok((held, Some(luminus_terms::Class::Ghost)));
    }
    let local = standing(check, handed)?;
    let mark = check.elaboration.mark_of_local(local);
    let type_ = check.local_type(local);
    let before = index.checked_sub(1).map(|before| carried[before]);
    if let Some(cell) = before.filter(|before| before.cell)
        && let Some(cell_of) = crate::cells::cell_of(check, cell.origin)
        && let Some(entry) = position
            .checked_sub(1)
            .and_then(|at| check.elaboration.scope.get(depth + at))
        && let Some(holding) =
            crate::tokens::access_holding(check, type_, cell_of.held, entry.local)?
    {
        return Ok((holding, mark));
    }
    Ok((type_, mark))
}

/// What a loop or a join point carries of the locals around it that its
/// body names and does not write (`handed_locals`): each as a binder and in its
/// result.
pub(crate) fn carried<'s>(
    check: &mut Elaborator<'s>,
    body: Node,
    written: &[&'s str],
) -> Elab<Vec<Handed<'s>>> {
    let statement = check.elaboration.statement;
    let mut named = Vec::new();
    crate::blocks::walk_from(
        statement,
        body,
        &|name| local_of(check, name).is_some() && !written.contains(&name),
        &mut |name, _| {
            let text = statement.token_text(name);
            if !named.contains(&text) {
                named.push(text);
            }
            false
        },
    );
    handed_locals(check, named, &[], written, true)
}

/// A local a part in work hands on, as a binder of its join point or
/// its label and as a field of its result: the local it stands for,
/// which finds what stands for it where the walk is
/// (`Elaboration::standing_for`), and the name the source reads it by, where one
/// does. A local with no name, or whose name a later binder hides, is
/// handed as any other.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Handed<'s> {
    pub(crate) origin: luminus_kernel::Local,
    pub(crate) name: Option<&'s str>,
    /// A token the search may take inside, read by a name or not, which
    /// a call and an end ask of the search.
    pub(crate) token: bool,
    /// The value of the cell at the address `origin`, which a loop
    /// writes: an erased binder with no name, which the access to the
    /// cell, handed on after it, holds (`with_cells`).
    pub(crate) cell: bool,
}

/// What a join point, a label or a loop is handed of the locals around
/// it, given the names its body reads but those `bound`, and `also`:
/// each value used once it reads, since its body reads no value used
/// once from before it (`luminus_kernel`, `join.rs`), and each local of
/// the scope whose type names one handed, read or not, with a name or
/// with none, but a value used once it does not read, which handing
/// would use. Its types are written over the
/// binders before it (`Rebinding`), so a local left outside would keep
/// a type over the local outside, which no longer converts with the
/// binder's: a fact of the scope would not be found for the binder. In
/// the order of the scope, so that a type names only binders before it.
/// O(the names read and the dependents of those handed, by
/// `Dependents`).
fn handed_locals<'s>(
    check: &mut Elaborator<'s>,
    read: Vec<&'s str>,
    also: &[Handed<'s>],
    bound: &[&'s str],
    tokens: bool,
) -> Elab<Vec<Handed<'s>>> {
    let mut read_locals = Vec::new();
    let mut handed: Vec<(usize, Handed<'s>, luminus_kernel::Local)> = Vec::new();
    for &also in also {
        if let Some((position, local)) = check.elaboration.standing_for(also.origin) {
            read_locals.push(local);
            handed.push((position, also, local));
        }
    }
    // Each token of the scope, where asked: the search may take it
    // inside, where no name reads it.
    let live = if tokens {
        crate::unify::live_tokens(check)?
    } else {
        Vec::new()
    };
    for (position, local) in live {
        if handed.iter().any(|&(_, _, at)| at == local) {
            continue;
        }
        let run = &check.elaboration;
        let name = run.scope[position]
            .name
            .filter(|name| run.find_depth(name) == Some(position) && !bound.contains(name));
        let origin = run.origin_of(local);
        read_locals.push(local);
        let (token, cell) = (true, false);
        handed.push((
            position,
            Handed {
                origin,
                name,
                token,
                cell,
            },
            local,
        ));
    }
    for name in read {
        if bound.contains(&name) {
            continue;
        }
        let Some((Value::Local(local), position)) = local_of(check, name) else {
            continue;
        };
        read_locals.push(local);
        if used_once(check, local) && !handed.iter().any(|&(_, _, at)| at == local) {
            let origin = check.elaboration.origin_of(local);
            let (name, token, cell) = (Some(name), false, false);
            handed.push((
                position,
                Handed {
                    origin,
                    name,
                    token,
                    cell,
                },
                local,
            ));
        }
    }
    // The dependents of each handed, and theirs.
    let mut next = 0;
    while let Some(&(_, _, of)) = handed.get(next) {
        next += 1;
        for (position, dependent) in dependents_of(check, of)? {
            if handed.iter().any(|&(_, _, local)| local == dependent)
                || (!read_locals.contains(&dependent) && used_once(check, dependent))
            {
                continue;
            }
            let run = &check.elaboration;
            let name = run.scope[position]
                .name
                .filter(|name| run.find_depth(name) == Some(position));
            if name.is_some_and(|name| bound.contains(&name)) {
                continue;
            }
            let (origin, token, cell) = (run.origin_of(dependent), false, false);
            handed.push((
                position,
                Handed {
                    origin,
                    name,
                    token,
                    cell,
                },
                dependent,
            ));
        }
    }
    handed.sort_by_key(|&(position, _, _)| position);
    Ok(handed.into_iter().map(|(_, handed, _)| handed).collect())
}

/// The locals of the scope by the locals their types name, so that what
/// a part in work is handed costs the dependents of what it hands and not
/// the scope (`handed_locals`). Entered when first asked for, each binder
/// of the scope once, as `Hypotheses` is (`unify.rs`): `indexed` is the
/// binders entered, a prefix of the scope as long as each stands where it
/// stood, and a dependent whose binder left the scope is dropped where
/// it is met.
///
/// Time: O(the types of the binders that entered the scope since the
/// last question) to enter, then O(the dependents of one local) for a
/// question. Space: one entry for each local a type of the scope names.
#[derive(Default)]
pub(crate) struct Dependents {
    indexed: Vec<u32>,
    of: Map<luminus_kernel::Local, Vec<Dependent>>,
}

/// A local whose type names another: its binder and its place in the
/// scope.
#[derive(Clone, Copy)]
struct Dependent {
    position: u32,
    binder: u32,
    local: luminus_kernel::Local,
}

/// The locals in scope whose types name `local`, each with its place in
/// the scope (`Dependents`).
fn dependents_of(
    check: &mut Elaborator<'_>,
    local: luminus_kernel::Local,
) -> Elab<Vec<(usize, luminus_kernel::Local)>> {
    let run = &mut check.elaboration;
    let kept = run.indexed_standing(&run.dependents.indexed, |&binder| binder);
    run.dependents.indexed.truncate(kept);
    for position in kept..check.elaboration.scope.len() {
        let entry = &check.elaboration.scope[position];
        let (value, binder) = (entry.local, entry.binder);
        check.elaboration.dependents.indexed.push(binder);
        let Value::Local(dependent) = value else {
            continue;
        };
        let type_ = check.local_type(dependent);
        for named in check.locals_named(type_)? {
            let found = Dependent {
                position: position as u32,
                binder,
                local: dependent,
            };
            check
                .elaboration
                .dependents
                .of
                .entry(named)
                .or_default()
                .push(found);
        }
    }
    let run = &mut check.elaboration;
    let indexed = &run.dependents.indexed;
    let Some(found) = run.dependents.of.get_mut(&local) else {
        return Ok(Vec::new());
    };
    found.retain(|found| indexed.get(found.position as usize) == Some(&found.binder));
    Ok(found
        .iter()
        .map(|found| (found.position as usize, found.local))
        .collect())
}

/// What a label whose body is the rest of the block of a statement is
/// given of the locals that rest reads, but the names `bound` the
/// statement binds (`handed_locals`). O(the places of the names of the
/// statement), beside the places read once.
pub(crate) fn used_once_in_rest<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    bound: &[&'s str],
) -> Elab<Vec<Handed<'s>>> {
    let run = &mut check.elaboration;
    let statement = run.statement;
    let (places, parents) = run
        .of_statement
        .name_places
        .get_or_insert_with(|| places_of(statement));
    let mut at = node;
    let block = loop {
        match parents[at.index()] {
            Some(parent) if statement.kind(parent) == NodeKind::Block => break Some(parent),
            Some(parent) => at = parent,
            None => break None,
        }
    };
    let Some(block) = block else {
        return Ok(Vec::new());
    };
    let end =
        |node: Node| (statement.first_token(node).index() + statement.token_count(node)) as u32;
    let (from, to) = (end(node), end(block));
    let mut read: Vec<&'s str> = places
        .iter()
        .filter(|(_, places)| {
            let first = places.partition_point(|&place| place < from);
            places.get(first).is_some_and(|&place| place < to)
        })
        .map(|(name, _)| *name)
        .collect();
    read.sort_unstable();
    handed_locals(check, read, &[], bound, false)
}

/// The result of a part opened in front of the statement in work: each
/// name written and carried bound again, and the value. The answer is
/// the value.
fn opened<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    subject: &Subject,
    result: Typed,
    written: &[&'s str],
    carried: &[Option<Handed<'s>>],
) -> Elab<Typed> {
    let began = subject.began();
    // The tuple is a name in front, and the statement opens the name:
    // its fields are those of the name's slot, held as the tuple is.
    let Some(local) = front::bound_local(check, node, &began, result)? else {
        return Err(check.elaboration.error_found_by(
            Code::CallIsNoTerm,
            "theory.md#rules",
            at_node(node),
            Message::new("this writes a local, and nothing runs here"),
        ));
    };
    let Some(mut writing) = front::take(check) else {
        return Err(check.elaboration.error_found_by(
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
    let interned: Vec<Option<luminus_terms::Name>> = names
        .iter()
        .map(|name| name.map(|name| check.writer_mut().name(name)))
        .collect();
    let mut bindings = Vec::with_capacity(names.len());
    // The name is opened where the statement in front stands, its use
    // and all.
    let statement = writing.statement;
    let outcome = crate::front::write_in_front(check, statement, (), |check, ()| {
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
    front::put(check, writing);
    outcome?;
    check.bound_since(began.raised());
    stand_at(check, at_node(node));
    let Some(Value::Local(value)) = value else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    Ok(check.variable(Fresh::NEW, value)?)
}

/// Whether a part is a block, a `match` or a `loop` whose syntax calls a
/// loop in work around it: a jump out of the part. O(the nodes of the
/// part).
pub(crate) fn jumps_out(check: &Elaborator<'_>, node: Node) -> bool {
    let statement = check.elaboration.statement;
    matches!(
        statement.expression(node),
        Expression::Block { .. } | Expression::Match { .. } | Expression::Loop { .. }
    ) && calls_a_loop(check, node)
}

/// Whether the syntax of a part calls a loop in work around it.
pub(crate) fn calls_a_loop(check: &Elaborator<'_>, node: Node) -> bool {
    let statement = check.elaboration.statement;
    crate::blocks::walk_from(
        statement,
        node,
        &|name| loop_named(check, name).is_some(),
        &mut |_, _| true,
    )
}

/// The locals of the scope a part writes that are read after it, and
/// those used once that are named after it in the body of the innermost
/// loop in work or that the loop hands on: what a label after the part
/// takes, since its body reads nothing used once from before it
/// (`luminus_kernel`, `join.rs`). Such a name is the loop's, so every
/// end of the loop hands it on. O(the forms around the part, and the log
/// of the places of each name).
fn handed_to_label<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
) -> Elab<(Vec<&'s str>, Vec<Handed<'s>>)> {
    let written = written_locals(check, node)?;
    let written = read_after(check, node, &written);
    let run = &mut check.elaboration;
    let statement = run.statement;
    // A call of the loop in work after the part passes all it writes
    // and carries.
    let Some((until, handed, also)) = run.context.last::<InWork>().map(|in_work| {
        (
            in_work.node,
            in_work.written.clone(),
            in_work
                .carried
                .iter()
                .copied()
                .filter(|handed| !handed.cell)
                .collect::<Vec<_>>(),
        )
    }) else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let (places, _) = run
        .of_statement
        .name_places
        .get_or_insert_with(|| places_of(statement));
    let end =
        |node: Node| (statement.first_token(node).index() + statement.token_count(node)) as u32;
    let (from, to) = (end(node), end(until));
    let mut after: Vec<&'s str> = places
        .iter()
        .filter(|(_, places)| {
            let first = places.partition_point(|&place| place < from);
            places.get(first).is_some_and(|&place| place < to)
        })
        .map(|(name, _)| *name)
        .chain(handed)
        .collect();
    after.sort_unstable();
    after.dedup();
    let carried = handed_locals(check, after, &also, &written, false)?;
    Ok((written, carried))
}

/// A part that jumps out of itself, the whole value of its statement,
/// with code after it (`language/values.md`, `loop`, The translation):
/// the code after it, to the end of its sequence, is a label bound in
/// front of the statement, whose entry is the part. An end of the part
/// that does not jump calls the label with what the part writes, its
/// value and what is used once after it; the label's parameters are
/// those names from then on, and the part is its value. So the code
/// after the part is the rest of the same sequence, and nothing nests
/// for the number of such parts. `declared` is the type of the value,
/// where the statement writes one.
pub(crate) fn label<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    declared: Option<Expected>,
) -> Elab<Typed> {
    let (written, carried) = handed_to_label(check, node)?;
    let value = match declared {
        Some(declared) => declared,
        None => {
            let typed = unknown_type(check, at_node(node))?;
            check.as_expected(&typed)?
        }
    };
    let declared_value = value;
    let Some(mut writing) = front::take(check) else {
        return Err(not_a_jump(check, node));
    };
    // The sequence stands at an end of a part in work, whose jumps stand
    // at the ends of the part.
    let at = writing.ends.zip(writing.sequence.expected());
    let Some((outer, result)) = at else {
        front::put(check, writing);
        return Err(not_a_jump(check, node));
    };
    // The entry is checked against a type of its own, which the type of
    // the sequence solves, so that its ends are told from any other.
    let own = unknown_type(check, at_node(node))?;
    let own = check.as_expected(&own)?;
    let statement = writing.statement;
    let kind = match check.standing() {
        Standing::Erased => luminus_terms::Kind::Erased,
        _ => luminus_terms::Kind::Runs,
    };
    let names: Vec<Option<&'s str>> = written
        .iter()
        .map(|name| Some(*name))
        .chain([None])
        .chain(carried.iter().map(|handed| handed.name))
        .collect();
    let mut bound = Vec::with_capacity(names.len());
    let mark = check.began().raised();
    let outcome = crate::front::write_in_front(check, statement, (), |check, ()| {
        let binding = label_bound(check, &mut writing.sequence, |check| {
            label_signature(
                check,
                kind,
                (&written, &carried),
                value.type_(),
                result.type_(),
            )
        })?;
        // The label is a name of the sequence with no name of the source.
        check.elaboration.enter(None, binding.name());
        crate::unify::fits(check, own.type_(), result.type_(), at_node(node))?;
        let depth = check.elaboration.scope.len();
        let ends = begin_ends(
            check,
            node,
            Ends {
                result: own,
                written: written.clone(),
                carried: carried.clone(),
                value: value.type_(),
                label: match binding.name() {
                    Value::Local(local) => Some((local, outer)),
                    _ => None,
                },
                depth,
                meeting: None,
                tails: Vec::new(),
            },
        );
        // The entry is a body of its own, where what it binds in front
        // stands.
        let entry = front::body(check, (own, Some(ends)), |check| {
            check_against(check, node, own)
        });
        end_ends(check);
        let entry = entry?;
        let parameters = label_ended(check, &mut writing.sequence, binding, entry, &names)?;
        bound.extend(names.iter().copied().zip(parameters));
        Ok::<_, Stop>(())
    });
    for (field, (name, local)) in bound.iter().enumerate() {
        match field.checked_sub(written.len() + 1) {
            Some(at) => writing.entered_standing_for(check, *name, *local, carried[at].origin),
            None => {
                writing.entered(check, *name, *local);
            }
        }
    }
    // The entry gives the value of the sequence: what its calls give
    // that is a new value, the sequence gives, and not the statement in
    // work, which takes the label's parameter.
    let verdict = check.verdict_since(mark);
    let members = check.undecided_since(mark).to_vec();
    writing.holds.join(verdict, &members);
    check.bound_since(mark);
    front::put(check, writing);
    outcome?;
    stand_at(check, at_node(node));
    let Some(&(_, Value::Local(value))) = bound.get(written.len()) else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let parameter = check.variable(Fresh::NEW, value)?;
    crate::expression::checked(check, node, parameter, declared_value)
}

/// The function type of a label: what its part writes and is used once
/// after it at their types, and its value, to the type of its sequence.
fn label_signature<'s>(
    check: &mut Elaborator<'s>,
    kind: luminus_terms::Kind,
    (written, carried): (&[&'s str], &[Handed<'s>]),
    value: Value,
    result: Value,
) -> Elab<Typed> {
    let mut given: Vec<(Option<&'s str>, Value)> = Vec::new();
    for name in written {
        given.push((Some(*name), type_of(check, name)?));
    }
    given.push((None, value));
    for &handed in carried {
        let local = standing(check, handed)?;
        given.push((handed.name, check.local_type(local)));
    }
    let rebinding = Rebinding::of(check, written, true, carried)?;
    let depth = check.elaboration.scope.len();
    let level = WriterLevel::now(check);
    let typed = crate::signatures::function_type_driven(
        check,
        given.len(),
        Some(kind),
        (None, None),
        |check, position, _| {
            let (name, type_) = given[position];
            let type_ = rebinding.written(check, type_, level, position)?;
            let name = name.map(|name| check.writer_mut().name(name));
            Ok::<_, Stop>(BinderPart {
                name,
                mark: None,
                constant: false,
                type_,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, position, local| check.elaboration.enter(given[position].0, local),
        |check, _| Ok(check.written_typed(result)?),
    );
    check.elaboration.leave(depth);
    Ok(typed?.0)
}

/// The body of a function or a lambda written in a body, in work: a call
/// of a loop around it would be a jump out of the function, so it is
/// none, and the name of the loop there is LUS5002 where code runs
/// (`misplaced_name`).
pub(crate) struct FunctionBody;

/// Walks the body of a function or a lambda written in a body, which no
/// jump crosses.
pub(crate) fn function_body<'s, T>(
    check: &mut Elaborator<'s>,
    walk: impl FnOnce(&mut Elaborator<'s>) -> T,
) -> T {
    check.elaboration.context.push(FunctionBody);
    let walked = walk(check);
    check.elaboration.context.pop::<FunctionBody>();
    walked
}

/// The body of a function against its result: nothing of the function
/// follows it, so it gives no names it writes, which are the function's
/// binders or its own.
pub(crate) fn body<'s>(check: &mut Elaborator<'s>, body: Node, result: Expected) -> Elab<Typed> {
    let outer = check.elaboration.of_statement.body.replace(body);
    let walked = check_against(check, body, result);
    check.elaboration.of_statement.body = outer;
    walked
}

/// A block or a `match` that writes locals bound outside it, or whose
/// ends meet where code runs, where its value is no end of a part in
/// work: it gives its writes and the tokens that leave it beside its
/// value, opened in front of the statement in work.
pub(crate) fn writing_part<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    (expected, meets): (Option<Expected>, bool),
    walk: impl FnOnce(&mut Elaborator<'s>, Expected) -> Elab<Typed>,
) -> Elab<Option<Typed>> {
    if ends_at(check, node).is_some() || check.elaboration.of_statement.body == Some(node) {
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
    // walked, and its result waits until then (`meetings.rs`).
    let (asked, meeting) = match meets {
        true => {
            let (meeting, result) =
                crate::meetings::begin(check, node, (written.clone(), Vec::new()), value)?;
            (result, Some(meeting))
        }
        false => {
            let result = result_type(check, &written, &[], value.type_())?;
            (check.as_expected(&result)?, None)
        }
    };
    let depth = check.elaboration.scope.len();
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
    let walked = check.walked_apart(|check| {
        check
            .given_to_name(asked.type_(), |check| walk(check, asked))
            .map_err(Stop::from)
            .and_then(|walked| walked)
    });
    end_ends(check);
    let walked = walked?;
    let after = match meeting {
        Some(meeting) => {
            if !crate::meetings::decide(check, node, meeting)? {
                return crate::expression::checked(check, node, walked, value).map(Some);
            }
            crate::meetings::opened_fields(check, meeting)
        }
        None => Vec::new(),
    };
    let opened = opened(check, node, &subject, walked, &written, &after)?;
    for name in constants {
        let Some((Value::Local(local), _)) = local_of(check, name) else {
            return Err(luminus_kernel::Wrong::Malformed.into());
        };
        let began = check.began();
        let part = check.computed(|check| check.variable(Fresh::NEW, local))?;
        front::bound_constant(check, (node, name), &began, part)?;
    }
    crate::expression::checked(check, node, opened, value).map(Some)
}

/// `mutable name = value;` (`language/syntax.md`, Blocks): a new local
/// of the name, of the type of the local it hides, read over the current
/// values of the names written around it (`telescoped`).
pub(crate) fn write<'s>(
    check: &mut Elaborator<'s>,
    item: Node,
    name: Token,
    steps: Children<'s>,
    value: Node,
) -> Elab<()> {
    let statement = check.elaboration.statement;
    let text = statement.token_text(name);
    let steps: Vec<Postfix<'s>> = steps.map(|step| statement.postfix(step)).collect();
    // A write through a path writes the place it names (`places.rs`).
    if !steps.is_empty() {
        let Some((Value::Local(local), _)) = local_of(check, text) else {
            return Err(no_local(check, name));
        };
        let mut place = crate::places::Place {
            root: crate::places::Root::Local(local),
            steps: Vec::with_capacity(steps.len()),
        };
        for step in steps {
            let step = crate::places::Step::of(step).ok_or(luminus_kernel::Wrong::Malformed)?;
            place.steps.push((step, check.subject()));
        }
        return crate::places::write(check, item, place, value);
    }
    let Some((Value::Local(local), _)) = local_of(check, text) else {
        return Err(no_local(check, name));
    };
    // A local with an address is written through its cell.
    if crate::cells::cell_of(check, local).is_some() {
        return crate::cells::written(check, item, local, value);
    }
    if matches!(check.standing(), Standing::Erased) && check.bound_where_counted(local) {
        return Err(check.elaboration.error(
            Code::ErasedWriteToOuterLocal,
            at_token(name),
            Message::new(
                "nothing runs here, so a write changes nothing after it: `{name}` is bound outside",
            )
            .with("name", crate::expression::text(text)),
        ));
    }
    // A write to a constant is a constant (`language/values.md`,
    // Constants that change).
    let type_ = check.local_type(local);
    let type_ = telescoped(check, type_)?;
    let constant = check.is_constant(local);
    let origin = check.elaboration.origin_of(local);
    let written = crate::statements::bind_written(check, name, (type_, constant), value)?;
    // The new local stands for what the local it writes stood for, so a
    // binding that hides the name after it hides no write (`current`).
    if let Value::Local(written) = written {
        check.elaboration.stands_for(written, origin);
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
pub(crate) fn telescoped(check: &mut Elaborator<'_>, type_: Value) -> Elab<Value> {
    let mut naming = Vec::new();
    for local in check.locals_named(type_)? {
        let run = &check.elaboration;
        let Some((name, level)) = run.bound_as(local) else {
            continue;
        };
        let written = run
            .context
            .iter::<InWork>()
            .any(|(_, in_work)| in_work.written.contains(&name))
            || run
                .context
                .iter::<Ends>()
                .any(|(_, ends)| ends.written.contains(&name));
        if !written {
            continue;
        }
        if let Some((Value::Local(now), depth)) = local_of(check, name)
            && now != local
            && depth > level
        {
            naming.push((local, depth as u32));
        }
    }
    if naming.is_empty() {
        return Ok(type_);
    }
    let typed = check.written_typed_naming(type_, &naming)?;
    Ok(check.value(&typed)?)
}

/// A function written in a body that calls itself, in work: the join
/// point its body is, which `self` and its label name.
pub(crate) struct Recursive<'s> {
    label: Option<&'s str>,
    join: luminus_kernel::Local,
    /// The scope where it came in: a local bound since hides its label.
    depth: usize,
}

/// Whether the body of a function written in a body mentions `self` or
/// its label: the function calls itself. O(the nodes of the body).
pub(crate) fn calls_itself(
    check: &Elaborator<'_>,
    label: Option<Token>,
    body: Option<Node>,
) -> bool {
    let Some(body) = body else {
        return false;
    };
    let statement = check.elaboration.statement;
    let label = label.map(|label| statement.token_text(label));
    crate::blocks::walk_from(
        statement,
        body,
        &|name| name == "self" || Some(name) == label,
        &mut |_, _| true,
    )
}

/// The join point `self` names, where it names one.
pub(crate) fn self_join(check: &Elaborator<'_>) -> Option<luminus_kernel::Local> {
    check
        .elaboration
        .context
        .last::<Recursive>()
        .map(|recursive| recursive.join)
}

/// The join point a label names, where no local bound since hides it.
pub(crate) fn label_join(check: &Elaborator<'_>, name: &str) -> Option<luminus_kernel::Local> {
    let run = &check.elaboration;
    let (_, recursive) = run
        .context
        .iter::<Recursive>()
        .find(|(_, recursive)| recursive.label == Some(name))?;
    match run.find_depth(name) {
        Some(depth) if depth >= recursive.depth => None,
        _ => Some(recursive.join),
    }
}

/// The body of a function written in a body that calls itself
/// (`language/values.md`, `loop`, The translation): a join point of the
/// function's type, whose function is the body under the binders, then
/// its call with the function's binders. A call of itself is a call of
/// the join point, which goes down by a list of its binders (LUS5001).
pub(crate) fn local_recursion<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    label: Option<&'s str>,
    (type_, names, parameters): (Value, &[Option<&'s str>], &[Value]),
    body: Node,
    result: Expected,
) -> Elab<Typed> {
    let Some(mut writing) = front::take(check) else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let statement = writing.statement;
    let joined = crate::front::write_in_front(check, statement, (), |check, ()| {
        recursive_join(check, &mut writing, node, label, (type_, names), body)
    });
    front::put(check, writing);
    let join = joined?;
    let subject = check.subject();
    let function = check.variable(Fresh::NEW, join)?;
    let mut operands = Vec::with_capacity(parameters.len());
    for parameter in parameters {
        let Value::Local(local) = *parameter else {
            return Err(luminus_kernel::Wrong::Malformed.into());
        };
        let part = check.walked_apart(|check| check.variable(Fresh::NEW, local))?;
        operands.push(Operand::Walked { node, part });
    }
    let called = call_with(check, node, function, subject, operands, None)?;
    crate::expression::checked(check, node, called, result)
}

fn recursive_join<'s>(
    check: &mut Elaborator<'s>,
    writing: &mut crate::statements::Writing<'s>,
    node: Node,
    label: Option<&'s str>,
    (type_, names): (Value, &[Option<&'s str>]),
    body: Node,
) -> Elab<luminus_kernel::Local> {
    writing.reserve(check, 1);
    let interned = label.map(|label| check.writer_mut().name(label));
    // The join point has a fuel after the function's binders, whose
    // measure is found once its body is walked (`measure.rs`).
    let fueled = crate::measure::available(check);
    let mut made = None;
    let declaring = check.join_begins(Fresh::NEW, interned);
    let written = match fueled {
        false => check.written_typed(type_)?,
        true => {
            let (typed, fuel, _) = crate::measure::fueled_type(check, node, type_, names)?;
            made = Some(fuel);
            typed
        }
    };
    let (binding, awaited) = declaring.answer(check, &mut writing.sequence, written)?;
    let Value::Local(join) = binding.name() else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    check.elaboration.enter(None, binding.name());
    let depth = check.elaboration.scope.len();
    // The fuel outlives the frame: `measure::ends` reads it after the
    // body.
    let fuel_at = names.len();
    if let Some(made) = made {
        crate::measure::begins(check, join, fuel_at, made);
    }
    check
        .elaboration
        .context
        .push(Recursive { label, join, depth });
    let expected = binding.expected();
    let function = crate::functions::function_driven(
        check,
        (expected, Some(awaited)),
        None,
        fuel_at + usize::from(fueled),
        |check, position| {
            names
                .get(position)
                .copied()
                .flatten()
                .map(|name| check.writer_mut().name(name))
        },
        |check, position, local, mark| match names.get(position) {
            Some(name) => check.elaboration.enter(*name, local),
            None => {
                crate::measure::binder_entered(check, local);
                check.elaboration.enter_marked(None, local, mark);
            }
        },
        |check, _, asked| front::body(check, (asked, None), |check| self::body(check, body, asked)),
    );
    check.elaboration.context.pop::<Recursive>();
    check.elaboration.leave(depth);
    let function = match function {
        Ok(function) => function,
        Err(stop) => {
            if fueled {
                check.elaboration.context.pop::<crate::measure::Fuel>();
            }
            return Err(stop);
        }
    };
    let calls = check.join_calls()?;
    let place = check.elaboration.place(at_node(node));
    let order = match fueled {
        true => crate::measure::ends(check, &calls, place, crate::measure::Recursion::Function),
        false => crate::termination::join_order(&calls, place).ok_or_else(|| {
            check.elaboration.error(
                Code::RecursionNotStructural,
                at_node(node),
                Message::new(
                    "this function calls itself, and no list of its binders goes down at every call: write a `fuel`, or a `loop`",
                ),
            )
        }),
    };
    let ends = join_ended(
        check,
        &mut writing.sequence,
        binding,
        function,
        Some(order.as_deref().map_or(&[][..], |order| order)),
    );
    let _ = order?;
    ends?;
    Ok(join)
}

/// A write to a name that is no local: LUS2040 where it names a
/// definition, which is never written, and LUS1004 where nothing binds
/// it.
fn no_local(check: &mut Elaborator<'_>, name: Token) -> Stop {
    let run = &mut check.elaboration;
    let text = run.statement.token_text(name);
    let named = match crate::resolve::resolve(run, text, false) {
        crate::resolve::Resolved::Outside | crate::resolve::Resolved::Root => {
            crate::resolve::bare(run, text).is_some()
        }
        _ => true,
    };
    if !named && crate::local::find(check, text).is_none() {
        return crate::expression::unknown_name(&mut check.elaboration, name);
    }
    check.elaboration.error(
        Code::WriteToTopLevelDefinition,
        at_token(name),
        Message::new("`{name}` is no local: a top-level definition is never written")
            .with("name", crate::expression::text(text)),
    )
}

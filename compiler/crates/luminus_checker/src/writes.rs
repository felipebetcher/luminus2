//! A write to a local, a part that writes, and the ends of a part
//! (`language/syntax.md`, Blocks; `language/values.md`, `loop`).
//!
//! **A write** `mutable x = e;` binds a new local of the name `x`, of the
//! type of the local it hides read over the current values of the names
//! the loops and parts in work write (`telescoped`), for the rest of its
//! block. Where nothing is counted, a write to a local bound where it is
//! counted is LUS4030, by the count's verdict (`Counting::may_write`),
//! asked of the local a write starts from whatever the write reaches of
//! it: the local whole, a field, a cell. A write that is not asked is
//! still no write after its position: the part that holds it is bound in
//! front of the statement in work, and the rules refuse such a statement
//! written from where nothing is counted (`Counting::front_begins`). A part of a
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
//! names (`place.rs`): the cell and not the local `p`
//! (`written_locals`), its access left out for the search.
//!
//! The types of a loop, and the value of each part in work while its
//! body is walked (`under_binders`), are written over its binders in
//! place of the locals they stand for, as its body reads them
//! (`luminus_checker_asking`, `heads.rs`, `Rebinding`).
//!
//! **The type of a part's value** reads what the part writes in one of
//! three ways (`Reading`; `language/syntax.md`, Blocks). With none, the
//! first end makes it, and it may name them as each end leaves them. The
//! type of the name the part is bound to, written for it or that of the
//! local a write rebinds, is read where the name comes into scope: each
//! end asks its value at it over what the written locals hold there
//! (`asked_at_end`), and the name is bound at it as the part left them
//! (`expected_after`). An end whose value is itself a block, a `match` or
//! a loop gives it so at each end of that part, at any depth. Whoever
//! hands a part that type says so for the extent of its walk, beside the
//! type (`typed_after`): the binding, the write, and an end of a part so
//! read, at its value or at the value of a `break` (`at_an_end`). A type
//! expected by anything else names them as they were before the part
//! ran, and no end reads it again: not the binders of a loop, nor the
//! fields of the part's result, nor a part anywhere else in the value.
//!
//! The reading is made once, where the part begins (`reading`), and held
//! twice. The part's `Ends` hold the one its ends read, read again under
//! a loop's binders with its value (`under_binders`). A `Meeting` keeps it
//! as the part began, beside the type of its value as it was asked, for
//! the result its ends meet at (`decision.rs`, `result_type`): that
//! result is decided outside the binders, after a block's or a `match`'s
//! `Ends` are gone, and the `Ends` of a label or of a part whose ends do
//! not meet have no meeting, so neither reaches the other.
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
//!
//! tidy(reads_origin): which names a part's way out reads is told by the names written after it in
//! the order of the source (`places_of`, `end`): the walk does not yet read it from the forms

use crate::calls::written::call_with;
use crate::front::bound_in_front;
use crate::loops::handed::{current_standing, handed_type, of_a_cell, used_once};
use crate::loops::in_work::InWork;
use crate::paths::labels::{jumps_out, label};
use crate::walk::root::Walking;
use crate::walk::root::lend;
use luminus_abstract_syntax::{Children, Name, Node, NodeKind, Postfix};
use luminus_checker_asking::heads::{Handed, Rebinding, WriterLevel, local_of, standing};
use luminus_checker_asking::operands::Operand;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::{
    Reading as _, Stop, Stopping, name as at_name, node as at_node,
};
use luminus_checker_state::context::PushedFrame;
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_tokens::call::checked::{stand_at, unknown_type};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_diagnostics::{Code, Message};
use luminus_rules::CountReads;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::ReadsCountKept;
use luminus_rules::TypingReads;
use luminus_rules::{BinderPart, DefaultPart, Expected, Fresh, Subject, Typed, Value};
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
    /// How that type reads what the part writes.
    pub(crate) reading: Reading,
    /// Where it is a label's entry: the label, which each end that
    /// does not jump calls, and the part in work at whose end the
    /// label's sequence stands, so that a jump of that part's stands at
    /// an end of this one too.
    pub(crate) label: Option<(luminus_rules::Local, usize)>,
    /// How deep the scope was where it began: a cell bound deeper ends
    /// at each of its ends.
    pub(crate) depth: usize,
    /// Where its ends meet as those of a `match`, its place among
    /// `Walking::meetings` (`meetings.rs`).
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

/// How the type of a part's value reads the locals the part writes
/// (`language/syntax.md`, Blocks; `language/values.md`, `loop`, After
/// the loop).
#[derive(Clone, Copy)]
pub(crate) enum Reading {
    /// No type: the first end that names nothing bound inside makes it,
    /// and it names them as each end leaves them.
    Made,
    /// A type expected of the part by anything else: it names them as
    /// they were bound before the part ran, and no end reads it again.
    Before,
    /// The type of the name the part's value is bound to, written for it
    /// or that of the local a write rebinds, which is read where the name
    /// comes into scope (`typed_by_its_name`): each end asks its value
    /// at it over what they hold there. The tuple type of the names the
    /// ends give and of that value, read over them (`asked_at_end`).
    Bound(Value),
}

impl Reading {
    /// Whether the value's field of the part's result names the fields
    /// of what it writes, before it. O(1).
    pub(crate) fn names_the_written(self) -> bool {
        !matches!(self, Self::Before)
    }

    /// Whether the type is one a statement or a caller declared, read
    /// under a join point's binders only where they stand for what the
    /// part carries (`under_binders`). O(1).
    fn declared(self) -> bool {
        !matches!(self, Self::Made)
    }
}

/// How the type of the value of the part at `node` reads the names it
/// writes, `written`, those its ends give: `expected` is the type asked
/// of it, none where it has none. A type that is an unknown is none
/// yet. O(the names written), beside the places and the parents of the
/// statement, read once.
pub(crate) fn reading<'s>(
    check: &mut Walking<'s>,
    node: Node,
    written: &[&'s str],
    expected: Option<Expected>,
) -> Stopping<Reading> {
    let Some(expected) = expected else {
        return Ok(Reading::Made);
    };
    if check
        .checker
        .rules
        .converting()
        .waits_on(expected.type_())?
        .is_some()
    {
        return Ok(Reading::Made);
    }
    if !typed_by_its_name(check, node) || written.is_empty() {
        return Ok(Reading::Before);
    }
    let tuple = result_type(check, written, &[], expected.type_(), Reading::Made)?;
    Ok(Reading::Bound(check.typing().value(&tuple)?))
}

/// Whether the part at `node` is the value of a name whose type is read
/// where the name comes into scope, after the part (`language/syntax.md`,
/// Blocks): told by whoever hands the part that type, for the extent of
/// its walk (`typed_after`). O(1).
fn typed_by_its_name(check: &Walking<'_>, node: Node) -> bool {
    check.statement_walk.typed_after() == Some(node)
}

/// Walks the value at `value`, of a name whose type is read where the
/// name comes into scope, after the value (`language/syntax.md`, Blocks):
/// `name: T = value;`, or `mutable name = value;` where the write rebinds
/// the local, at the type of the local it hides (Writes), or an end of a
/// part so bound, whose value is given at that type at each of its own
/// ends (`at_an_end`). The part at `value` reads its type so
/// (`Reading::Bound`); a part anywhere else in it reads it as any type
/// expected of it. O(1).
pub(crate) fn typed_after<'s, T>(
    check: &mut Walking<'s>,
    value: Option<Node>,
    walk: impl FnOnce(&mut Walking<'s>) -> T,
) -> T {
    let typed = crate::walk::statement::TypedAfter(value);
    luminus_structures::setting::with(check, typed, walk)
}

/// The value of an end of the part in work `ends`, where it is bound at
/// a type read after it: where the part's own value is (`typed_after`).
/// O(1).
pub(crate) fn at_an_end(check: &Walking<'_>, ends: usize, value: Option<Node>) -> Option<Node> {
    let reading = check.frames.get::<Ends>(ends).reading;
    value.filter(|_| matches!(reading, Reading::Bound(_)))
}

/// The type the value of an end of the part in work `ends` is asked at:
/// the type of the part's value, read over what the names it writes hold
/// where the walk stands where it is the type written for the name the
/// part is bound to (`Reading`). O(the names written).
pub(crate) fn asked_at_end(check: &mut Walking<'_>, ends: usize) -> Stopping<Expected> {
    let (value, reading, written) = {
        let ends = check.frames.get::<Ends>(ends);
        (ends.value, ends.reading, ends.written.clone())
    };
    let Reading::Bound(tuple) = reading else {
        let typed = check.checker.rules.writing().written_typed(value)?;
        return Ok(check.typing().as_expected(&typed)?);
    };
    let weak = check.checker.rules.converting().weak_head(tuple)?;
    let mut telescope = check.typing().open(weak)?;
    for name in written {
        let local = current_local(check, name)?;
        luminus_checker_asking::unify::give_fitted(
            &mut check.asking(),
            &mut telescope,
            Value::local(local),
        )?;
    }
    Ok(check.typing().parameter_expected(&telescope)?)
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
/// not, since where the paths meet the checker computes it. Where the
/// part is the value of a name whose type is read after it, `expected`,
/// the names that type reads are read after: it is the name's type where
/// the name comes into scope. O(the forms around the part, and the log
/// of the places of each name), beside the places and the parents of
/// the statement, read once.
// tidy(ends): each name once, by `read`
pub(crate) fn read_after<'s>(
    check: &mut Walking<'s>,
    node: Node,
    names: &[&'s str],
    expected: Option<Expected>,
) -> Stopping<Vec<&'s str>> {
    // The type of the name the part is bound to is read where the name
    // comes into scope, after the part (`language/syntax.md`, Blocks).
    let bound = expected.filter(|_| typed_by_its_name(check, node));
    let statement = check.checker.here.statement();
    let body = check
        .statement_walk
        .body()
        .unwrap_or_else(|| statement.root());
    let (places, parents) = check.statement_walk.name_places(|| places_of(statement));
    let end = |node: Node| end(statement, node);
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
            NodeKind::Error
            | NodeKind::Definition
            | NodeKind::Declaration
            | NodeKind::External
            | NodeKind::Binding
            | NodeKind::Write
            | NodeKind::Path
            | NodeKind::Attributes
            | NodeKind::Attribute
            | NodeKind::Name
            | NodeKind::Literal
            | NodeKind::Hole
            | NodeKind::Sort
            | NodeKind::SelfValue
            | NodeKind::SelfType
            | NodeKind::Constructor
            | NodeKind::Marked
            | NodeKind::Operand
            | NodeKind::Call
            | NodeKind::Field
            | NodeKind::Dereference
            | NodeKind::Pointer
            | NodeKind::Break
            | NodeKind::Index
            | NodeKind::ConstructorStep
            | NodeKind::Entry
            | NodeKind::Binders
            | NodeKind::Binder
            | NodeKind::Given
            | NodeKind::Variadic
            | NodeKind::Tuple
            | NodeKind::List
            | NodeKind::Array
            | NodeKind::Block
            | NodeKind::Type
            | NodeKind::ConstructorDeclaration
            | NodeKind::Function
            | NodeKind::FunctionType
            | NodeKind::Lambda
            | NodeKind::Match
            | NodeKind::Branch
            | NodeKind::Loop
            | NodeKind::Product
            | NodeKind::Sum
            | NodeKind::Comparison
            | NodeKind::Alternatives
            | NodeKind::As => after.push((end(at), end(parent))),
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
        check
            .frames
            .iter::<Ends>()
            .any(|(_, ends)| ends.written.contains(&name) || carries(&ends.carried, name))
            || check.frames.iter::<InWork>().any(|(_, in_work)| {
                (in_work.written.contains(&name) || carries(&in_work.carried, name))
                    && follows(in_work.name)
            })
    };
    // A constant written is handed out whether read or not: where the
    // paths meet the checker computes it, which a branch it cannot decide
    // stops (`language/values.md`, Constants that change).
    let constant = |check: &Walking<'s>, name: &str| matches!(local_of(&check.checker.scope, name), Some((local, _)) if check.checker.rules.is_constant(local));
    let read: Vec<bool> = names
        .iter()
        .map(|name| follows(name) || handed_on(name))
        .collect();
    let mut read: Vec<bool> = names
        .iter()
        .zip(read)
        .map(|(name, read)| read || constant(check, name))
        .collect();
    if let Some(bound) = bound
        && let Some(named) = check
            .checker
            .rules
            .counting()
            .locals_named(bound.type_())
            .refused_as_none()?
    {
        for (at, name) in names.iter().enumerate() {
            if matches!(local_of(&check.checker.scope, name), Some((local, _)) if named.contains(&local))
            {
                read[at] = true;
            }
        }
    }
    // A name read after whose type names another of them hands that one
    // out too: after the part its type reads the value the other had at
    // the same end (`language/values.md`, `loop`, After the loop).
    let mut work: Vec<usize> = (0..names.len()).filter(|&at| read[at]).collect();
    while let Some(at) = work.pop() {
        let Some(type_) = type_of(check, names[at]).refused_as_none()? else {
            continue;
        };
        let Some(named) = check
            .checker
            .rules
            .counting()
            .locals_named(type_)
            .refused_as_none()?
        else {
            continue;
        };
        for (other, name) in names.iter().enumerate() {
            if !read[other]
                && matches!(local_of(&check.checker.scope, name), Some((local, _)) if named.contains(&local))
            {
                read[other] = true;
                work.push(other);
            }
        }
    }
    Ok(names
        .iter()
        .zip(read)
        .filter_map(|(name, read)| read.then_some(*name))
        .collect())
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
    let read = read_after(check, node, &named, None)?;
    let mut out = Vec::new();
    let mut locals = Vec::new();
    for &handed in carried {
        if handed.cell {
            out.push(handed);
            continue;
        }
        let local = standing(&check.checker, handed)?;
        let taken = match handed.name {
            _ if handed.token && of_a_cell(check, local)? => true,
            Some(name) if read.contains(&name) => true,
            _ => {
                !used_once(&mut check.tokens(), local)? && {
                    let type_ = check.checker.rules.local_type(local);
                    check.checker.rules.converting().names_any(type_, &locals)?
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

/// Where each name is written in a statement, by its position in the
/// order of the source, and the parent of each node. O(the tokens and
/// the nodes).
///
/// Which names a part's way out reads is told by the names written after
/// it in the source, so this reads the origin of the statement
/// (`luminus_abstract_syntax`, `origin.rs`), as `end` does.
// tidy(ends): the syntax of the statement, a tree
pub(crate) fn places_of<'s>(statement: luminus_abstract_syntax::Statement<'s>) -> NamePlaces<'s> {
    let mut places: Map<&'s str, Vec<u32>> = Map::default();
    for (name, position) in statement.origin().written_names() {
        places.entry(name).or_default().push(position);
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

/// Where a node ends in the order of the source: the position after its
/// last token, which `places_of` counts the places of names in. O(1).
pub(crate) fn end(statement: luminus_abstract_syntax::Statement<'_>, node: Node) -> u32 {
    statement.origin().end(node)
}

/// Where each name is written in a statement, and the parent of each
/// node (`places_of`).
pub(crate) type NamePlaces<'s> = (Map<&'s str, Vec<u32>>, Vec<Option<Node>>);

/// The names a part of the statement in work writes and does not bind,
/// each with whether some write is of the name whole.
pub(crate) fn written_by<'s>(
    here: &mut luminus_checker_state::here::StatementInWork<'s>,
    statement_walk: &mut crate::walk::statement::StatementWalk<'s>,
    node: Node,
) -> Vec<luminus_names::blocks::Written<'s>> {
    let statement = here.statement();
    statement_walk
        .uses(|| luminus_names::blocks::uses(statement))
        .written
        .get(&node)
        .cloned()
        .unwrap_or_default()
}

/// The locals around a part that it writes: the names it writes, bound
/// where the walk stands, but a local with an address, whose write is
/// one to its access, a token handed on as any other, and an address
/// written only by a path, which writes the cell it points to and not
/// the local. They are in the order of their bindings, the order of the
/// telescope they form (`language/values.md`, `loop`, Written variables),
/// whatever order the part writes them in, so a type of one reads the
/// current value of each bound before it. O(the names, and their sort).
pub(crate) fn written_locals<'s>(check: &mut Walking<'s>, node: Node) -> Stopping<Vec<&'s str>> {
    let mut locals = Vec::new();
    for written in written_by(&mut check.checker.here, &mut check.statement_walk, node) {
        let Some((local, depth)) = local_of(&check.checker.scope, written.name) else {
            continue;
        };
        let kept = crate::places::cells::cell_of(&check.cells, local).is_none()
            && (written.whole || {
                let type_ = check.checker.rules.local_type(local);
                !luminus_checker_asking::addresses::is_address_type(&mut check.asking(), type_)?
            });
        if kept {
            locals.push((depth, written.name));
        }
    }
    locals.sort_by_key(|&(depth, _)| depth);
    Ok(locals.into_iter().map(|(_, name)| name).collect())
}

/// The value a name has where the walk stands, typed apart, for a rule
/// that places it.
pub(crate) fn current<'s>(check: &mut Walking<'s>, name: &'s str) -> Stopping<Typed> {
    let local = current_local(check, name)?;
    Ok(luminus_rules::Typing::part_apart(check, |check| {
        check.typing().variable(Fresh::NEW, local)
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
    let Some(local) = check
        .checker
        .scope
        .innermost_named_unless(name, |scope, local| scope.hides(scope.origin_of(local)))
    else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    // A record whose fields were written is the record of them now.
    let node = check.checker.here.statement().root();
    Ok(crate::places::records::whole(check, node, name, local)?.unwrap_or(local))
}

/// A binding of the source of `name` to `binding`: where a loop in work
/// writes a variable of the name and the binding stands in its body, it
/// hides the variable and writes nothing of it, so the variable's current
/// value passes over it, and over what writes it (`current_local`). A
/// write stands for what it writes (`write`), so a write of the binding
/// is passed over with it.
pub(crate) fn hiding(check: &mut Walking<'_>, name: &str, local: luminus_rules::Local) {
    let hides = check.frames.iter::<InWork>().any(|(_, in_work)| {
        in_work.written.contains(&name) && in_work.depth < check.checker.scope.entries().len()
    });
    if hides {
        check.checker.scope.mark_hiding(local);
    }
}

/// The mark of the binder a name is bound to where the walk stands: a
/// binder or a field that holds the local takes it, so that it holds the
/// value as the local does.
pub(crate) fn mark_of(
    scope: &luminus_checker_state::scope::Scope<'_>,
    name: &str,
) -> Option<luminus_rules::terms::Class> {
    scope
        .find(name)
        .and_then(|entry| scope.binders()[entry.binder as usize].mark)
}

/// The type of a local a name is bound to where the walk stands.
pub(crate) fn type_of(check: &Walking<'_>, name: &str) -> Stopping<Value> {
    let Some((local, _)) = local_of(&check.checker.scope, name) else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    Ok(check.checker.rules.local_type(local))
}

/// The tuple type of a part's result: its written names at their types,
/// its value, read over them as `reading` says, then what it carries.
fn result_type<'s>(
    check: &mut Walking<'s>,
    written: &[&'s str],
    carried: &[Handed<'s>],
    value: Value,
    reading: Reading,
) -> Stopping<Typed> {
    let mut fields = Vec::with_capacity(written.len() + carried.len() + 1);
    for name in written {
        fields.push((
            Some(*name),
            type_of(check, name)?,
            mark_of(&check.checker.scope, name),
        ));
    }
    fields.push((Some("value"), value, None));
    let rebinding = Rebinding::of(check.asking().checker, written, true, carried)?;
    let depth = check.checker.scope.entries().len();
    let level = WriterLevel::now(&check.asking());
    let first = fields.len();
    let count = first + carried.len();
    luminus_checker_asking::function_drivers::tuple_type_driven(
        check,
        count,
        |check, position, _| {
            let (name, type_, mark) = match position.checked_sub(first) {
                Some(index) => {
                    let (type_, mark) = handed_type(
                        &mut lend!(check, Tokens),
                        &mut check.cells,
                        carried,
                        index,
                        (depth, position),
                    )?;
                    (carried[index].name, type_, mark)
                }
                None => fields[position],
            };
            let open = value_open(reading, written.len(), position);
            let type_ = rebinding.written(&mut check.checker, type_, level, open)?;
            let name = name.map(|name| check.checker.rules.name(name));
            Ok::<_, Stop>(BinderPart {
                name,
                mark,
                constant: false,
                type_,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, local| check.checker.scope.enter(None, local),
    )
}

/// How many fields before it the field at `position` of a part's result
/// names, of a part that writes `written` names: the value's names none
/// where its type names what was bound before the part (`Reading`).
/// O(1).
pub(crate) fn value_open(reading: Reading, written: usize, position: usize) -> usize {
    match position == written && !reading.names_the_written() {
        true => 0,
        false => position,
    }
}

/// The part in work whose end the block, `match` or loop at `node` is.
/// O(1).
pub(crate) fn ends_at(check: &Walking<'_>, node: Node) -> Option<usize> {
    check.statement_walk.ends_at(node)
}

/// The part at `node` ends the part in work `ends`: a block there is an
/// end of it, a `match` there hands it on to each branch, and a block
/// to a value that is a block, a `match` or a loop that jumps. So which
/// part a path ends is read from the walk, and never from the type it
/// is checked against. O(1).
pub(crate) fn hand_on(check: &mut Walking<'_>, node: Node, ends: usize) {
    let before = check.statement_walk.hand_ends(node, Some(ends));
    check.frames.change::<Ends, ()>(ends, |frame| {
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
pub(crate) fn begin_ends<'s>(
    check: &mut Walking<'s>,
    node: Node,
    ends: Ends<'s>,
) -> PushedFrame<Ends<'s>> {
    let kept = ends_begun(&mut check.frames, ends);
    hand_on(check, node, kept.place());
    kept
}

/// A part in work begins: its frame, which outlives the function that
/// pushes it and is popped where its part ends, by `end_ends`, which
/// alone takes what this gives (`luminus_checker_state`, `context.rs`,
/// `PushedFrame`).
pub(crate) fn ends_begun<'s>(
    frames: &mut luminus_checker_state::context::Context<'s, crate::walk::root::WalkFrame<'s>>,
    ends: Ends<'s>,
) -> PushedFrame<Ends<'s>> {
    frames.push_kept(ends)
}

/// Walks a body that reads the binders of a join point in place of the
/// locals they stand for: the value of each part in work is read under
/// them while it is walked, as an end there gives it. Of a type
/// declared, a statement's or a caller's, the first `written` binders,
/// which stand for what the join point writes, are not read: it names
/// those locals as they were before the part ran, and an end that reads
/// them again reads them where it stands (`Reading`).
pub(crate) fn under_binders<'s, T>(
    check: &mut Walking<'s>,
    (rebinding, inside, written): (&Rebinding, WriterLevel, usize),
    walk: impl FnOnce(&mut Walking<'s>) -> Stopping<T>,
) -> Stopping<T> {
    let ends: Vec<(usize, Value, Reading)> = check
        .frames
        .iter::<Ends>()
        .map(|(at, end)| (at, end.value, end.reading))
        .collect();
    let carried = rebinding.leaving_the_first(written);
    let mut seen = Vec::with_capacity(ends.len());
    for (at, value, reading) in ends {
        let under = match reading.declared() {
            true => &carried,
            false => rebinding,
        };
        let reading = match reading {
            Reading::Bound(tuple) => {
                Reading::Bound(carried.read(&mut check.asking(), tuple, inside)?)
            }
            Reading::Made | Reading::Before => reading,
        };
        seen.push((at, under.read(&mut check.asking(), value, inside)?, reading));
    }
    luminus_structures::setting::with(check, ValuesOfEnds(seen), walk)
}

/// The value each part in work gives where it ends, and how it reads
/// what the part writes, by the place of its frame, for the extent of a
/// walk (`luminus_structures`, `setting.rs`): what each gave before is
/// put back after. Each change is on the trail of the frames, so an
/// attempt given up inside the walk takes it back too. O(the parts
/// given).
struct ValuesOfEnds(Vec<(usize, Value, Reading)>);

impl<'s> luminus_structures::setting::Setting<Walking<'s>> for ValuesOfEnds {
    /// What each part gave before, by the place of its frame.
    type Before = Vec<(usize, Value, Reading)>;

    fn put(self, check: &mut Walking<'s>, _: luminus_structures::setting::Bracket) -> Self::Before {
        give_ends(check, self.0)
    }

    fn put_back(
        before: Self::Before,
        check: &mut Walking<'s>,
        _: luminus_structures::setting::Bracket,
    ) {
        give_ends(check, before);
    }
}

/// Gives each part in work the value at the place of its frame, and
/// what each gave before.
fn give_ends(
    check: &mut Walking<'_>,
    values: Vec<(usize, Value, Reading)>,
) -> Vec<(usize, Value, Reading)> {
    let mut before = Vec::with_capacity(values.len());
    for (at, value, reading) in values {
        let (gave, read) = check.frames.change::<Ends, (Value, Reading)>(at, |frame| {
            let gave = std::mem::replace(&mut frame.value, value);
            let read = std::mem::replace(&mut frame.reading, reading);
            (
                (gave, read),
                Box::new(move |frame| {
                    frame.value = gave;
                    frame.reading = read;
                }),
            )
        });
        before.push((at, gave, read));
    }
    before
}

/// The part in work `kept` stands for ends, the innermost: the nodes it
/// was handed on to end what they ended before.
pub(crate) fn end_ends<'s>(check: &mut Walking<'s>, kept: PushedFrame<Ends<'s>>) -> Stopping<()> {
    let ends = check.frames.pop_kept(kept)?;
    for (node, before) in ends.tails.into_iter().rev() {
        check.statement_walk.hand_ends(node, before);
    }
    Ok(())
}

/// An exit of a loop whose value's type no exit has made yet: where
/// nothing makes it, it is said at the first exit that tried
/// (`language/syntax.md`, A loop's type). O(1).
pub(crate) fn exit_tried(check: &mut Walking<'_>, node: Node, ends: usize) -> Stopping<()> {
    let value = check.frames.get::<Ends>(ends).value;
    let Some(unknown) = check.checker.rules.converting().waits_on(value)? else {
        return Ok(());
    };
    let place = check.checker.here.place(at_node(node));
    let entry = luminus_checker_state::checker::unknowns(&mut check.checker).entry_mut(unknown);
    if matches!(
        entry.role,
        luminus_checker_state::unknowns::Purpose::LoopValue { at_exit: false }
    ) {
        entry.role = luminus_checker_state::unknowns::Purpose::LoopValue { at_exit: true };
        entry.place = place;
    }
    Ok(())
}

/// The tuple a part's end gives: the current value of each name written,
/// the value, named where the path closed (`path_end.rs`), or written where
/// the rule asks it as a block ends with none, then each name carried.
pub(crate) fn exit<'s>(
    check: &mut Walking<'s>,
    node: Node,
    ends: usize,
    closed: crate::paths::path_end::Closed,
    expected: Expected,
) -> Stopping<Typed> {
    exit_tried(check, node, ends)?;
    let value = match closed.given() {
        crate::paths::path_end::Given::Named(local) => Some(local),
        crate::paths::path_end::Given::Nothing => None,
        crate::paths::path_end::Given::Part(_) => {
            return Err(luminus_rules::Wrong::malformed().into());
        }
    };
    let (written, carried) = {
        let ends = &check.frames.get::<Ends>(ends);
        (ends.written.clone(), ends.carried.clone())
    };
    // The value ran as a statement of the block, whatever its type
    // (`path_end.rs`), and the tuple holds its name.
    stand_at(check.tokens().checker, at_node(node));
    // A meeting decided to give the value alone gives it so.
    if let Some(meeting) = check.frames.get::<Ends>(ends).meeting
        && !crate::meetings::decision::gives_tuple(check, meeting)
    {
        return match value {
            Some(local) => {
                let typed = check.typing().variable(Fresh::NEW, local)?;
                luminus_checker_tokens::call::checked::checked(
                    &mut check.tokens(),
                    node,
                    typed,
                    expected,
                )
            }
            None => crate::blocks::block::block_value(check, node, None, Some(expected)),
        };
    }
    if let Some((label, _)) = check.frames.get::<Ends>(ends).label {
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
            Some(local) => luminus_rules::Typing::part_apart(check, |check| {
                check.typing().variable(Fresh::NEW, local)
            })?,
            None => {
                let asked = asked_at_end(check, ends)?;
                luminus_rules::Typing::part_apart(check, |check| {
                    crate::blocks::block::block_value(check, node, None, Some(asked))
                })?
            }
        };
        operands.push(Operand::Walked { node, part });
        for handed in &carried {
            operands.push(carried_operand(check.checker(), node, *handed)?);
        }
        let subject = check.checker.rules.counting().subject();
        let function = check.typing().variable(Fresh::NEW, label)?;
        let called = call_with(check, node, function, subject, operands, None)?;
        return luminus_checker_tokens::call::checked::checked(
            &mut check.tokens(),
            node,
            called,
            expected,
        );
    }
    // A token handed on is asked of the search, as a call asks one it
    // leaves out.
    let weak = check
        .checker
        .rules
        .converting()
        .weak_head(expected.type_())?;
    let telescope = check.typing().open(weak)?;
    let signs = check.checker.rules.converting().signature(&telescope)?;
    let mut left_out = vec![false; signs.len()];
    for (at, &handed) in carried.iter().enumerate() {
        left_out[written.len() + 1 + at] = searched(&mut check.checker, handed)?;
    }
    let last =
        luminus_checker_tokens::call::given_last(&mut check.asking(), &telescope, &left_out, &[])?;
    let count = written.len() + 1 + carried.len();
    let step = check.typing().tuple(Fresh::NEW, expected, count)?;
    luminus_checker_tokens::call::checked::driven(check, last, step, |check, parameter| {
        let position = parameter.position;
        if left_out[position] {
            return crate::calls::entries::argument(check, node, None, parameter, &signs[position]);
        }
        let part = if position < written.len() {
            current(check, written[position])?
        } else if position == written.len() {
            let Some(local) = value else {
                let asked = parameter.expected;
                return crate::blocks::block::block_value(check, node, None, Some(asked))
                    .map(luminus_checker_tokens::call::checked::Answer::from);
            };
            check.typing().variable(Fresh::NEW, local)?
        } else {
            current_standing(
                check.checker(),
                carried[position - written.len() - 1].origin,
            )?
        };
        luminus_checker_tokens::call::checked::checked(
            &mut check.tokens(),
            node,
            part,
            parameter.expected,
        )
        .map(luminus_checker_tokens::call::checked::Answer::from)
    })
}

/// What a part hands on of a local it carries, at a call or an end: the
/// local that stands for it, but a token that a use on the path spent,
/// which a call gave back as another, is left out for the search to find
/// as it stands there, and so is the value of a cell, which the token
/// found holds.
pub(crate) fn carried_operand<'s>(
    check: &mut luminus_checker_state::checker::Checker<'s>,
    node: Node,
    handed: Handed<'s>,
) -> Stopping<Operand> {
    if searched(check, handed)? {
        return Ok(Operand::LeftOut(node));
    }
    let part = current_standing(check.checker(), handed.origin)?;
    Ok(Operand::Walked { node, part })
}

/// Whether what a part hands on is left out for the search where it is
/// handed (`carried_operand`).
pub(crate) fn searched(check: &mut Checker<'_>, handed: Handed<'_>) -> Stopping<bool> {
    if handed.cell || !handed.token {
        return Ok(handed.cell);
    }
    let local = standing(&*check, handed)?;
    Ok(luminus_checker_state::path_index::spent(check, local, &[])?.is_some())
}

/// The result of a part opened in front of the statement in work: each
/// name written and carried bound again, and the value. The answer is
/// the value.
// tidy(decides write_in_front): the statement that opens a part's tuple, which hands in no part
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
    let Some(local) =
        luminus_checker_tokens::in_front::bound_local(&mut check.tokens(), node, began, result)?
    else {
        return Err(crate::front::bound_in_front::no_statement_takes(
            check.checker(),
            node,
            "a part that writes a local where no statement stands in front",
            "syntax.md#blocks",
        ));
    };
    let in_front =
        luminus_checker_tokens::in_front::with_sequence(check, (), |check, writing, ()| {
            writing.reserve(&mut check.tokens(), written.len() + 1 + carried.len());
            let mut names: Vec<Option<&'s str>> = written.iter().map(|name| Some(*name)).collect();
            names.push(None);
            names.extend(
                carried
                    .iter()
                    .map(|handed| handed.and_then(|handed| handed.name)),
            );
            let interned: Vec<Option<luminus_rules::terms::Name>> = names
                .iter()
                .map(|name| name.map(|name| check.checker.rules.name(name)))
                .collect();
            let mut bindings = Vec::with_capacity(names.len());
            // The name is opened where the statement in front stands, its use
            // and all.
            let statement = writing.statement.clone();
            let outcome = luminus_checker_tokens::in_front::write_in_front(
                check,
                statement,
                (),
                |check, ()| {
                    let subject = check.checker.rules.counting().subject();
                    let result = check.typing().variable(Fresh::NEW, local)?;
                    let result = luminus_checker_tokens::call::checked::inferred_here(
                        &mut check.tokens().checker.rules,
                        result,
                    )?;
                    bindings = check.typing().open_statement(
                        &mut writing.sequence,
                        result,
                        &subject,
                        &interned,
                    )?;
                    Ok::<_, Stop>(())
                },
            );
            let value = bindings.get(written.len()).copied();
            for (field, (binding, name)) in bindings.iter().zip(&names).enumerate() {
                match field
                    .checked_sub(written.len() + 1)
                    .and_then(|at| carried[at])
                {
                    Some(handed) if !handed.cell => writing.entered_standing_for(
                        &mut check.tokens(),
                        *name,
                        *binding,
                        handed.origin,
                    ),
                    _ => {
                        writing.entered(&mut check.tokens(), *name, *binding);
                    }
                }
            }
            outcome.map(|()| value)
        });
    let luminus_checker_tokens::in_front::InFront::Written(value) = in_front else {
        return Err(crate::front::bound_in_front::no_statement_takes(
            check.checker(),
            node,
            "a part that writes a local where no statement stands in front",
            "syntax.md#blocks",
        ));
    };
    let value = value?;
    stand_at(check.tokens().checker, at_node(node));
    let Some(value) = value else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    Ok(check.typing().variable(Fresh::NEW, value)?)
}

/// A block or a `match` that writes locals bound outside it, or whose
/// ends meet where code runs, where its value is no end of a part in
/// work: it gives its writes and the tokens that leave it beside its
/// value, opened in front of the statement in work. What stands before
/// its paths, the scrutinee of a `match`, is walked first (`before`), so
/// its paths begin after it: what it binds in front is no path's
/// (`language/syntax.md`, `match`, The scrutinee), as Lean's compiler
/// binds a discriminant before the alternatives it joins (`ToLCNF.lean`,
/// `visitCases`). Where its ends meet, they begin as `meets` says, none
/// where they do not meet (`meeting.rs`, `Begins`).
// tidy(decides typing_met): a constant a part writes, bound in front of its statement where its
// paths meet
pub(crate) fn writing_part<'s, B>(
    check: &mut Walking<'s>,
    node: Node,
    (expected, meets): (Option<Expected>, Option<crate::meetings::meeting::Begins>),
    before: impl FnOnce(&mut Walking<'s>) -> Stopping<B>,
    walk: impl FnOnce(&mut Walking<'s>, B, Expected) -> Stopping<Typed>,
) -> Stopping<Option<Typed>> {
    if ends_at(check, node).is_some() || check.statement_walk.body() == Some(node) {
        return Ok(None);
    }
    // A part that jumps out of itself is the entry of a label, whose body
    // is the rest of the statement and of its sequence.
    if jumps_out(check, node) {
        return label(check, node, expected).map(Some);
    }
    let written = written_locals(check, node)?;
    let written = read_after(check, node, &written, expected)?;
    // Where nothing runs nothing is counted, and no token is spent on a
    // path: the ends meet only where code runs or is tracked.
    let meets = meets.filter(|_| !check.checker.rules.count_kept().position_here().erased());
    if written.is_empty() && meets.is_none() {
        return Ok(None);
    }
    let subject = check.checker.rules.counting().subject();
    let reading = reading(check, node, &written, expected)?;
    let value = match expected {
        Some(expected) => expected,
        None => {
            let typed = unknown_type(check.checker(), at_node(node))?;
            check.typing().as_expected(&typed)?
        }
    };
    let before = before(check)?;
    // The ends of a `match` meet: what crosses is decided once each is
    // walked, and its result waits until then (`meetings.rs`).
    let (asked, meeting) = match meets {
        Some(begins) => {
            let (meeting, result) = crate::meetings::meeting::begin(
                check,
                node,
                (written.clone(), Vec::new()),
                (value, reading, begins),
            )?;
            (result, Some(meeting))
        }
        None => {
            let result = result_type(check, &written, &[], value.type_(), reading)?;
            (check.typing().as_expected(&result)?, None)
        }
    };
    let depth = check.checker.scope.entries().len();
    let ends = begin_ends(
        check,
        node,
        Ends {
            result: asked,
            written: written.clone(),
            carried: Vec::new(),
            value: value.type_(),
            reading,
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
        .filter(
            |name| matches!(local_of(&check.checker.scope, name), Some((local, _)) if check.checker.rules.is_constant(local)),
        )
        .collect();
    // The part is bound in front of the statement, as the value of a
    // name of its tuple: it is walked apart, as that value, and stands
    // where the statement in front takes it.
    let walked = luminus_rules::Typing::part_apart(check, |check| {
        luminus_rules::Typing::given_to_name(check, asked.type_(), |check| {
            walk(check, before, asked)
        })
        .map_err(Stop::from)
        .and_then(|walked| walked)
    });
    end_ends(check, ends)?;
    let walked = walked?;
    let after = match meeting {
        Some(meeting) => {
            let every = crate::meetings::decision::EndsWalked::Every;
            if !crate::meetings::decision::decide(check, node, meeting, every)? {
                return luminus_checker_tokens::call::checked::checked(
                    &mut check.tokens(),
                    node,
                    walked,
                    value,
                )
                .map(Some);
            }
            crate::meetings::decision::opened_fields(check, meeting)
        }
        None => Vec::new(),
    };
    let opened = opened(check, node, &subject, walked, &written, &after)?;
    let value = expected_after(check, node, &opened, reading, value)?;
    for name in constants {
        let Some((local, _)) = local_of(&check.checker.scope, name) else {
            return Err(luminus_rules::Wrong::malformed().into());
        };
        let began = check.checker.rules.counting().began();
        let part =
            luminus_rules::Typing::met(check, |check| check.typing().variable(Fresh::NEW, local))?;
        bound_in_front::bound_constant(&mut check.tokens(), (node, name), began, part)?;
    }
    luminus_checker_tokens::call::checked::checked(&mut check.tokens(), node, opened, value)
        .map(Some)
}

/// The type the value of a part that writes locals bound outside it is
/// checked against, once its tuple is opened: where it is the type
/// written for the name the part is bound to, which names those locals
/// as the part leaves them (`language/syntax.md`, Blocks), the type the
/// tuple gives its value, `opened`, or, where the part jumps out of
/// itself, the type of the label's parameter for it (`labels.rs`,
/// `label`), and the binding binds its name at it (`binding.rs`,
/// `bind_with`). Elsewhere `value`, the type asked. O(1).
pub(crate) fn expected_after(
    check: &mut Walking<'_>,
    node: Node,
    opened: &Typed,
    reading: Reading,
    value: Expected,
) -> Stopping<Expected> {
    let Reading::Bound(_) = reading else {
        return Ok(value);
    };
    let read = check.typing().as_type(opened.type_())?;
    check.statement_walk.read_after(node, read);
    Ok(read)
}

/// `mutable name = value;` (`language/syntax.md`, Blocks): a new local
/// of the name, of the type of the local it hides, read over the current
/// values of the names written around it (`telescoped`).
pub(crate) fn write<'s>(
    check: &mut Walking<'s>,
    item: Node,
    name: Name,
    steps: Children<'s>,
    value: Node,
) -> Stopping<()> {
    let statement = check.checker.here.statement();
    let text = statement.text(name);
    let steps: Vec<Postfix<'s>> = steps.map(|step| statement.postfix(step)).collect();
    // Where nothing runs, a write to a local bound where something is
    // counted changes nothing after it, whatever it writes of the local:
    // the local whole, a field, or a cell through it.
    if let Some((local, _)) = local_of(&check.checker.scope, text)
        && let Err(luminus_rules::Wrong::ErasedWriteToOuter) =
            check.checker.rules.counting().may_write(local)
    {
        return Err(check.checker.error(
            Code::ErasedWriteToOuterLocal,
            at_name(name),
            Message::new(
                "nothing runs here, so a write changes nothing after it: `{name}` is bound outside",
            )
            .with("name", luminus_checker_report::blame::text(text)),
        ));
    }
    // A write through a path writes the place it names (`place.rs`).
    // A top-level name that is an address, as a cell of static memory, is
    // the root of a path that writes the cell there; the name itself is
    // never written.
    if !steps.is_empty() {
        let (root, taken) = match local_of(&check.checker.scope, text) {
            Some((local, _)) => (crate::places::place::Root::Local(local), 0),
            _ => match address_named(check.checker(), name, &steps)? {
                Some((address, taken)) => (crate::places::place::Root::Value(address), taken),
                None => return Err(no_local(check, name)),
            },
        };
        let mut place = crate::places::place::Place {
            root,
            steps: Vec::with_capacity(steps.len()),
        };
        // What stands before each step is the subject of its rule: the
        // outermost is asked first, so that each holds those inside it,
        // and the first step, the innermost, takes the last asked.
        let steps: Vec<Postfix<'s>> = steps.into_iter().skip(taken).collect();
        let mut subjects: Vec<Subject> = steps
            .iter()
            .map(|_| check.checker.rules.counting().subject())
            .collect();
        for step in steps {
            let step = step.step().ok_or(luminus_rules::Wrong::malformed())?;
            let subject = subjects.pop().ok_or(luminus_rules::Wrong::malformed())?;
            place.steps.push((step, subject));
        }
        return crate::places::place::write(check, item, place, value);
    }
    let Some((local, _)) = local_of(&check.checker.scope, text) else {
        return Err(no_local(check, name));
    };
    // A local with an address is written through its cell.
    if crate::places::cells::cell_of(&check.cells, local).is_some() {
        return crate::places::cells::written(check, item, local, value);
    }
    // A write to a constant is a constant (`language/values.md`,
    // Constants that change).
    let type_ = check.checker.rules.local_type(local);
    let type_ = telescoped(check, type_)?;
    let constant = check.checker.rules.is_constant(local);
    let origin = check.checker.scope.origin_of(local);
    // The type of the local it hides is read where the new local comes
    // into scope, after the value (`language/syntax.md`, Blocks).
    let written = typed_after(check, Some(value), |check| {
        crate::blocks::binding::bind_written(check, name, (type_, constant), value)
    })?;
    // The new local stands for what the local it writes stood for, so a
    // binding that hides the name after it hides no write (`current`).
    check.checker.scope.stands_for(written, origin);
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
    for local in check.checker.rules.counting().locals_named(type_)? {
        let Some((name, level)) = check.checker.scope.bound_as(local) else {
            continue;
        };
        let written = check
            .frames
            .iter::<InWork>()
            .any(|(_, in_work)| in_work.written.contains(&name))
            || check
                .frames
                .iter::<Ends>()
                .any(|(_, ends)| ends.written.contains(&name));
        if !written {
            continue;
        }
        if let Some((now, depth)) = local_of(&check.checker.scope, name)
            && now != local
            && depth > level
        {
            naming.push((local, luminus_checker_state::checker::level_at(depth)));
        }
    }
    if naming.is_empty() {
        return Ok(type_);
    }
    let typed = check
        .checker
        .rules
        .writing()
        .written_typed_naming(type_, &naming)?;
    Ok(check.typing().value(&typed)?)
}

/// The member a name of the top level, or a path through modules, stands
/// for, where its type is an address: a cell of static memory, or a
/// declared address. With it, how many of the steps the path took.
fn address_named<'s>(
    check: &mut luminus_checker_state::checker::Checker<'s>,
    name: Name,
    steps: &[Postfix<'s>],
) -> Stopping<Option<(luminus_rules::Typed, usize)>> {
    let fields: Vec<Name> = steps.iter().map_while(|step| step.field()).collect();
    let reached = match luminus_checker_state::resolve::path(check, name, &fields)? {
        Some((luminus_names::names::Stands::Member(block, member), taken)) => {
            Some((block, *member, taken))
        }
        Some(_) => None,
        None => {
            let text = check.here.statement().text(name);
            luminus_checker_state::resolve::member_named(check, text)
                .map(|(block, member)| (block, member, 0))
        }
    };
    let Some((block, member, taken)) = reached else {
        return Ok(None);
    };
    if taken == steps.len() {
        return Ok(None);
    }
    let mention = luminus_checker_state::resolve::member(check, block, member)?;
    if check.typing().pointed(mention.type_())?.is_none() {
        check.typing().given_up(mention);
        return Ok(None);
    }
    Ok(Some((mention, taken)))
}

/// A write to a name that is no local: LUS2040 where it names a
/// definition, which is never written, and LUS1004 where nothing binds
/// it.
fn no_local(check: &mut Walking<'_>, name: Name) -> Stop {
    let text = check.checker.here.statement().text(name);
    let named = match luminus_checker_state::resolve::resolve(&check.checker, text, false) {
        luminus_checker_state::resolve::Resolved::Outside
        | luminus_checker_state::resolve::Resolved::Root => {
            luminus_checker_state::resolve::bare(&check.checker.members, text).is_some()
        }
        luminus_checker_state::resolve::Resolved::Local(_)
        | luminus_checker_state::resolve::Resolved::Own(_)
        | luminus_checker_state::resolve::Resolved::Stands(_) => true,
    };
    if !named && crate::definitions::local::find(check, text).is_none() {
        return crate::names::unknown_name(&mut check.checker, name);
    }
    check.checker.error(
        Code::WriteToTopLevelDefinition,
        at_name(name),
        Message::new("`{name}` is no local: a top-level definition is never written")
            .with("name", luminus_checker_report::blame::text(text)),
    )
}

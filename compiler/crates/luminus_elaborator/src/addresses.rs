//! An address as a root and its steps (`language/tokens.md`, Cutting and
//! mending): the one place where the search tells two addresses apart.
//!
//! **The root.** An address is read through what it is bound to, then its
//! steps are taken off one at a time; what is left is its root. A root
//! that is a local may be defined by an equation of the scope: an
//! equation of addresses one side of which is a local defines that local
//! by the other side (`index` gives `cell` with `Equal(cell, at_cell(at,
//! i))`), and of two locals the one bound later is defined. The links are
//! read where a request stands, from the equations in scope then, so an
//! equation that came after a token is read as one that came before, and
//! nothing is kept that a later equation could leave stale.
//!
//! **The class.** A request reads the tokens of its root, of the root
//! its links lead up to, and of every local the links define under that
//! one (`unify.rs`, `Hypotheses`, which keeps the tokens by the root of
//! their address as written). Two addresses equal by an equation neither
//! side of which is a local are not linked; a request reads them only
//! where none of its class answers, by decided equality (`tokens.rs`).
//!
//! Time: reading an address is O(its steps and the bindings on the way);
//! a class is O(the links of its locals), each a lookup.

use luminus_kernel::{Local, Shape, Value};
use luminus_structures::WordBuildHasher;
use luminus_terms::Unknown;

use crate::elaboration::{Ck, Elab};

/// The key the tokens of the scope are kept under: the local an address
/// starts from, or, for a token whose address starts from no local or
/// that has none, its former.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Root {
    Local(Local<Unknown>),
    Former((usize, u32)),
}

/// A step below an address: the cell of a field of the record there.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Step {
    Field(u32),
}

/// An address read as the value it starts from and its steps, outermost
/// first.
#[derive(Clone)]
pub(crate) struct Address {
    pub(crate) root: Value<Unknown>,
    pub(crate) steps: Vec<Step>,
}

/// Reads an address: through what it is bound to, then each step taken
/// off, until what is left is no step. O(the steps).
pub(crate) fn read(check: &mut Ck<'_>, address: Value<Unknown>) -> Elab<Address> {
    let mut steps = Vec::new();
    let mut at = check.read_through(address)?;
    while let Some((of, field)) = check.address_of_field(at)? {
        steps.push(Step::Field(field));
        at = check.read_through(of)?;
    }
    steps.reverse();
    Ok(Address { root: at, steps })
}

/// How the address of a token stands to the address a request asks.
pub(crate) enum Relation {
    /// The same address.
    Same,
    /// The token covers the request: it is cut down by these steps.
    Below(Vec<Step>),
    /// The token is a piece of what the request asks.
    Above,
    /// Two fields of one record, or of records one inside another.
    Apart,
    /// The roots do not convert: decided equality says.
    Other,
}

/// How the address `held` of a token stands to the address `asked`:
/// by the roots, by conversion, then step by step from the root.
/// O(the steps).
pub(crate) fn relation(check: &mut Ck<'_>, asked: &Address, held: &Address) -> Elab<Relation> {
    if !check.converts_as_it_stands(asked.root, held.root)? {
        return Ok(Relation::Other);
    }
    let common = asked.steps.len().min(held.steps.len());
    if asked.steps[..common] != held.steps[..common] {
        return Ok(Relation::Apart);
    }
    Ok(if asked.steps.len() == held.steps.len() {
        Relation::Same
    } else if held.steps.len() < asked.steps.len() {
        Relation::Below(asked.steps[common..].to_vec())
    } else {
        Relation::Above
    })
}

/// Whether an address is the one `target` reads as.
pub(crate) fn is_at(check: &mut Ck<'_>, address: Value<Unknown>, target: &Address) -> Elab<bool> {
    let read = read(check, address)?;
    Ok(matches!(relation(check, target, &read)?, Relation::Same))
}

/// The root of an address: the value it starts from once read through
/// what it is bound to and its steps taken off.
pub(crate) fn root(check: &mut Ck<'_>, address: Value<Unknown>) -> Elab<Value<Unknown>> {
    Ok(read(check, address)?.root)
}

/// The key of a token of the former `head` whose address is `address`, or
/// that has none.
pub(crate) fn key(
    check: &mut Ck<'_>,
    head: (usize, u32),
    address: Option<Value<Unknown>>,
) -> Elab<Root> {
    let Some(address) = address else {
        return Ok(Root::Former(head));
    };
    Ok(match root(check, address)? {
        Value::Local(local) => Root::Local(local),
        _ => Root::Former(head),
    })
}

/// A link an equation of the scope makes: `defined` is an address whose
/// root is the local `root`.
#[derive(Clone, Copy)]
pub(crate) struct Link {
    pub(crate) defined: Local<Unknown>,
    pub(crate) root: Local<Unknown>,
}

/// The link an equation of two addresses makes, where one side is a
/// local and the other starts from a local; none otherwise.
pub(crate) fn link(
    check: &mut Ck<'_>,
    left: Value<Unknown>,
    right: Value<Unknown>,
) -> Elab<Option<Link>> {
    let (left, right) = (root(check, left)?, root(check, right)?);
    let order = |check: &Ck<'_>, local: Local<Unknown>| check.run().locals.get(&local).copied();
    Ok(match (left, right) {
        (Value::Local(one), Value::Local(other)) if one != other => {
            // Of two locals, the one bound later is defined.
            let (defined, root) = if order(check, one) > order(check, other) {
                (one, other)
            } else {
                (other, one)
            };
            Some(Link { defined, root })
        }
        _ => None,
    })
}

/// The roots whose tokens a request at an address starting from `root`
/// reads: the root its links lead up to, then every local the links
/// define under that one, each once.
pub(crate) fn class(check: &mut Ck<'_>, root: Local<Unknown>) -> Elab<Vec<Local<Unknown>>> {
    let mut seen: std::collections::HashSet<Local<Unknown>, WordBuildHasher> =
        std::collections::HashSet::default();
    seen.insert(root);
    let mut top = root;
    while let Some(up) = crate::unify::defined_by(check, top)?
        .into_iter()
        .find(|link| !seen.contains(&link.root))
    {
        top = up.root;
        seen.insert(top);
    }
    let mut class = vec![top];
    let mut reached: std::collections::HashSet<Local<Unknown>, WordBuildHasher> =
        std::collections::HashSet::default();
    reached.insert(top);
    let mut at = 0;
    while at < class.len() {
        let under = class[at];
        at += 1;
        for link in crate::unify::defined_under(check, under)? {
            if reached.insert(link.defined) {
                class.push(link.defined);
            }
        }
    }
    Ok(class)
}

/// Whether a type is `Pointer(T)` of the module of memory.
pub(crate) fn is_address_type(check: &mut Ck<'_>, type_: Value<Unknown>) -> Elab<bool> {
    let weak = check.weak_head(type_)?;
    let (Shape::Rigid(of, _), _) = check.shape(weak)? else {
        return Ok(false);
    };
    let now = check.run().statement_index;
    let Some((block, member)) = check.run_mut().library_member_of(
        crate::names::LibraryModule::Memory,
        crate::library::Name::Pointer,
        Some(now),
    ) else {
        return Ok(false);
    };
    Ok(of.member == member && of.block.is_some_and(|of| std::sync::Arc::ptr_eq(of, block)))
}

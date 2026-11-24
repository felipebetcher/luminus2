//! An operand and its postfixes, and a constructor (`language/syntax.md`,
//! Application; `language/memory.md`, Paths and Records).
//!
//! - **An operand** is its primary, then each postfix in the order
//!   written, each taking what stands before it: one loop over the
//!   postfixes, as rustc's MIR place is a local and a list of projections.
//!   What stands before a postfix is a term at the operand's scope, its
//!   primary read with no type expected; a step that needs its type asks
//!   the checker's `Infer` of it where nothing runs and reads the head
//!   with `Final`.
//! - **A call** `f(a, b)` is what stands before it, or the former a called
//!   `Self` names, applied over the binders of its type, which the
//!   entries fill (`entries.rs`). So a call on a call and a call through a
//!   field are calls of what stands before them.
//! - **A field** `.name` of a value is its projection: the field of that
//!   name among those the checker reads the value's fields from
//!   (`luminus_checker::fielded`), of a tuple, of the constructor a branch
//!   knows the value is, or of a record. A some-type's parameter left out
//!   is a field of its own; any other name goes through it to its value,
//!   its last field `self`.
//! - **A field of what stands for a type** names a constructor of it,
//!   applied over the call written after it, `Natural.Successor(n)`;
//!   `Point.(x = a, y = b)` is its constructor with no name. A former not
//!   applied stands for its type at every parameter left out,
//!   `Option.Some(value = x)`. The constructor's type is required to be
//!   the type written, which decides the parameters left out.
//! - **`.Name(a, b)`**, **`.Name`** and **`.(a, b)`** are read against the
//!   type expected: its head, read with `Final`, is a `type`, and the
//!   constructor of that name, or with none, is applied over its binders.
//! - **A constructor** is applied over its binders: the parameters of its
//!   `type` left out, which unification decides, then its fields, which
//!   the entries fill.
//! - **What reads memory**, a field through an address, an index,
//!   `.dereference`, and `.pointer`, which needs a place, waits on the
//!   accesses the search for tokens finds and the cells of locals, and is
//!   counted apart by its name.
//!
//! Time: O(the postfixes, the entries and the binders), a hole for each
//! binder; a field found by a scan of the fields, once for each some-type
//! it goes through; a constructor by a lookup among those of its `type`.

use luminus_checker::{
    Comparison, EntriesWrong, Fielded, Global, Played, Value, Wrong, callee_type, fielded,
    played_at, type_former, value_at,
};
use luminus_rules::{Acting, Array, Feature, Refusal, Rules, Within, ask, require, waits};
use luminus_syntax::{Children, Expression, Node, NodeKind, Postfix, Token};
use luminus_terms::{Declaration, Member, Read as _, Target, Term};

use crate::forms::entries::{
    Called, Callee, Leaving, One, applied, built, called, callee_of_kind, leaving,
};
use crate::forms::mentions::Named;
use crate::forms::{At, at, expected, node_kinds, part, written};
use crate::holes::{Elaborate, Reading, TypeOfHole};
use crate::paths::OfFile;
use crate::{Elaborating, Laying, Syntax};
use luminus_elaborator::Stands;

pub struct Calls;
impl Feature for Calls {}

node_kinds!(Calls: OperandForm, ConstructorForm, UnnamedConstructorForm);

pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Calls, R>,
) -> Within<'w, Elaborating<'b>, Calls, impl Rules<'w, Elaborating<'b>>> {
    feature
        .perform_for::<OperandForm, _, _, _>(operand)
        .perform_for::<ConstructorForm, _, _, _>(constructor)
        .perform_for::<UnnamedConstructorForm, _, _, _>(unnamed_constructor)
}

#[waits]
pub(crate) fn operand<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let term = operand_written(at, acting, world).await?;
    written(at, term, acting, world).await
}

/// The term an operand writes: its primary, then each postfix applied to
/// what stands before it.
#[waits]
fn operand_written<'w, 'b>(
    at: At<'b>,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let Expression::Operand { primary, postfixes } = at.statement.expression(at.node) else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let postfixes = Array::of(postfixes, world);
    let (mut term, mut next) = primary_written((at, acting), (primary, postfixes), world).await?;
    while next < postfixes.len() {
        let postfix = postfixes.read(world)[next];
        next += 1;
        // The call after a field that names a constructor is its entries.
        let call =
            postfixes
                .read(world)
                .get(next)
                .and_then(|&after| match at.statement.postfix(after) {
                    Postfix::Call(entries) => Some(entries),
                    _ => None,
                });
        term = match at.statement.postfix(postfix) {
            Postfix::Call(entries) => {
                let entries = entries_of(at, entries, world)?;
                call_written((at, acting), (term, entries), world).await?
            }
            Postfix::Field(name) => match before_step((at, acting), term, world).await? {
                (type_, Before::Type(value)) => {
                    let entries = match call {
                        Some(entries) => {
                            next += 1;
                            entries_of(at, entries, world)?
                        }
                        None => Array::new(),
                    };
                    let name = Some(name);
                    with_type((at, acting), (name, entries), (type_, value), world).await?
                }
                (whole, Before::Value) => projected(at, (whole, name), world).await?,
            },
            Postfix::UnnamedConstructor(entries) => {
                match before_step((at, acting), term, world).await? {
                    (type_, Before::Type(value)) => {
                        let entries = entries_of(at, entries, world)?;
                        with_type((at, acting), (None, entries), (type_, value), world).await?
                    }
                    (_, Before::Value) => {
                        let wrong = Wrong::Unwritten("a constructor after what is no type");
                        return Err(at.fault_at(world, postfix, wrong));
                    }
                }
            }
            Postfix::Index(_) => return Err(at.fault(world, Wrong::Unwritten("an index"))),
            Postfix::Dereference => {
                return Err(at.fault(world, Wrong::Unwritten("a dereference")));
            }
            Postfix::Pointer => {
                return Err(at.fault(world, Wrong::Unwritten("the address of a place")));
            }
            Postfix::Break => return Err(at.fault(world, Wrong::Unwritten("a jump of a loop"))),
            Postfix::Error => return Err(at.fault(world, Wrong::Malformed)),
        };
    }
    Ok(term)
}

/// What the primary of an operand writes, and the first postfix it leaves
/// to the loop: a constructor `.Name` takes the call after it as its
/// entries, as a called `Self` is its former; any other primary is a hole
/// of its own.
#[waits]
fn primary_written<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (primary, postfixes): (Node, Array<Node>),
    world: &'w Elaborating<'b>,
) -> Result<(Term, usize), Refusal> {
    if let Some(reached) = path_written(at, (primary, postfixes), world)? {
        return Ok(reached);
    }
    let first = postfixes.read(world).first().copied();
    let call = first.and_then(|first| match at.statement.postfix(first) {
        Postfix::Call(entries) => Some(entries),
        _ => None,
    });
    if call.is_some() && decides(at, primary, world) {
        return Err(at.fault(world, Wrong::Unwritten("`decide(P)`")));
    }
    match (at.statement.kind(primary), call) {
        (NodeKind::Constructor, _) => {
            let Expression::Constructor { name } = at.statement.expression(primary) else {
                return Err(at.fault(world, Wrong::Malformed));
            };
            let (entries, next) = match call {
                Some(entries) => (entries_of(at, entries, world)?, 1),
                None => (Array::new(), 0),
            };
            let term = constructed((at, acting), (Some(name), entries), world).await?;
            Ok((term, next))
        }
        // A `Self` that is called is its former.
        (NodeKind::SelfType, Some(_)) => {
            let former = world
                .syntax
                .frame
                .named(at.index)
                .ok_or_else(|| at.fault(world, Wrong::Malformed))?;
            let written = world.world.growing();
            Ok((written.mention_at(Target::Own(former), None), 0))
        }
        // A join point's name stands only as the callee of a call, which
        // the checker reads where it stands: it is written as the callee,
        // and no hole stands for it.
        (NodeKind::Name | NodeKind::SelfValue, Some(_))
            if joined_name(at, primary, world).is_some() =>
        {
            let term = joined_name(at, primary, world)
                .ok_or_else(|| at.fault(world, Wrong::Malformed))??;
            if crate::forms::entries::of_a_loop(at, term, world) {
                let wrong = Wrong::Unwritten("a call of a loop that is no end of its body");
                return Err(at.fault(world, wrong));
            }
            Ok((term, 0))
        }
        (_, call) => {
            if call.is_some_and(|entries| two_entries(entries))
                && of_an_operation(at, primary, world)
            {
                let wrong = Wrong::Unwritten("a function of an operation");
                return Err(at.fault(world, wrong));
            }
            // What stands before a postfix is read with no type expected:
            // the postfix reads its type.
            let reading = match first {
                Some(_) => Reading::Subject,
                None => Reading::Value,
            };
            let (_, term) = part(
                (at, acting),
                (primary, reading),
                (at.scope, at.locals, TypeOfHole::Made),
                world,
            )
            .await?;
            Ok((term, 0))
        }
    }
}

/// Whether `primary`, called, is the form `decide(P)`: the name `decide`
/// where no scope binds it (`language/values.md`, Deciding a
/// proposition).
fn decides<'b>(at: At<'b>, primary: Node, world: &Elaborating<'b>) -> bool {
    let Expression::Name(name) = at.statement.expression(primary) else {
        return false;
    };
    let text = at.statement.token_text(name);
    text == "decide"
        && world.named_here(at, text).is_none()
        && world.scope_of(at).of_file(text).is_none()
}

/// Where `primary` is the name of a root or of a module, that the scope
/// and the block do not bind, and fields follow it: the member the path
/// ends in, its fields its steps (`paths.rs`), and the first postfix it
/// leaves. A path that ends in a module stands where no value is asked
/// (LUS1010). None for any other primary.
fn path_written<'b>(
    at: At<'b>,
    (primary, postfixes): (Node, Array<Node>),
    world: &Elaborating<'b>,
) -> Result<Option<(Term, usize)>, Refusal> {
    let Expression::Name(head) = at.statement.expression(primary) else {
        return Ok(None);
    };
    let steps: Vec<Token> = postfixes
        .read(world)
        .iter()
        .map_while(|&postfix| match at.statement.postfix(postfix) {
            Postfix::Field(step) => Some(step),
            _ => None,
        })
        .collect();
    let text = at.statement.token_text(head);
    if steps.is_empty() || world.named_here(at, text).is_some() {
        return Ok(None);
    }
    let scope = world.scope_of(at);
    let start = match scope.of_file(text) {
        Some(start @ (OfFile::Root | OfFile::Stands(Stands::Module(_)))) => start,
        _ => return Ok(None),
    };
    let (stands, taken) = scope
        .through(at.statement, (head, start), &steps)
        .map_err(|misnamed| at.misnamed(world, misnamed))?;
    let Named::Imported(block, member) = world.stands_written(at, stands)? else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let written = world.world.growing();
    let term = written.mention(
        Target::Imported(written.import(block, member)),
        crate::forms::mentions::written_at(at),
    );
    Ok(Some((term, taken)))
}

/// The term of the join point the name or `self` `primary` names in the
/// scope of `at`; none where it names no join point.
fn joined_name(
    at: At<'_>,
    primary: Node,
    world: &Elaborating<'_>,
) -> Option<Result<Term, luminus_rules::Refusal>> {
    let term = match at.statement.kind(primary) {
        NodeKind::SelfValue => world.self_written(At {
            node: primary,
            ..at
        }),
        _ => world.name_written(
            At {
                node: primary,
                ..at
            },
            at.statement.node_text(primary),
        ),
    };
    let term = match term {
        Ok(term) => term,
        Err(refused) => return Some(Err(refused)),
    };
    let luminus_terms::Form::Variable(index) = world.world.growing().form(term) else {
        return None;
    };
    let locals = world.locals(at.locals);
    let level = locals.len().checked_sub(index as usize + 1)?;
    matches!(locals[level], crate::holes::Local::Join { .. }).then_some(Ok(term))
}

/// The entries a call or a constructor of the node of `at` writes.
fn entries_of(
    at: At<'_>,
    entries: Children<'_>,
    world: &Elaborating<'_>,
) -> Result<Array<Node>, Refusal> {
    let entries = Array::of(entries, world);
    if entries
        .read(world)
        .iter()
        .any(|&entry| at.statement.entry(entry).public)
    {
        return Err(at.fault(world, Wrong::Unwritten("a public entry")));
    }
    Ok(entries)
}

/// Whether a call writes two entries.
fn two_entries(entries: Children<'_>) -> bool {
    entries.count() == 2
}

/// `callee`, written at the scope of `at`, applied over the binders of its
/// type, which the `entries` fill.
#[waits]
fn call_written<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (callee, entries): (Term, Array<Node>),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let called = called(at, callee, world).await?;
    let Some(type_) = called.type_ else {
        return Err(at.fault(world, Wrong::Entries(EntriesWrong::NotAFunction)));
    };
    let checker = &world.world;
    let asked = checker.asked_at(at.scope, checker.growing().sort_at(None, None));
    let kind = luminus_checker::kind_of(asked, type_.kind, checker).await?;
    let leaving = leaving(at, called, world).await?;
    applied(
        (at, acting),
        (called, entries, 0),
        (callee_of_kind(kind), One::ByPlace, leaving),
        world,
    )
    .await
}

/// What stands before a step that a field or a constructor is written
/// after.
#[derive(Clone, Copy)]
enum Before {
    /// A type, by its value.
    Type(Value),
    /// A value.
    Value,
}

/// What `term`, written at the scope of `at`, is to a step after it: a
/// type, where its type is a sort; a former not applied, written as its
/// type at every parameter left out; else a value. The term the step
/// takes, and what it is.
#[waits]
fn before_step<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    term: Term,
    world: &'w Elaborating<'b>,
) -> Result<(Term, Before), Refusal> {
    let checker = &world.world;
    let asked = checker.asked_at(at.scope, term);
    let typed = ask(checker.infer(asked)).await?;
    let type_ = checker.type_found(typed);
    if played_at(asked, type_, checker).await? == Played::Sort {
        let value = value_at(asked, term, checker).await?;
        return Ok((term, Before::Type(value)));
    }
    // Nothing is packed before a dot (`language/syntax.md`, A constructor
    // with its type).
    let found = Leaving::Found;
    let Some(type_term) = former_applied((at, acting), (term, found), world).await? else {
        return Ok((term, Before::Value));
    };
    let asked = checker.asked_at(at.scope, type_term);
    let value = value_at(asked, type_term, checker).await?;
    Ok((type_term, Before::Type(value)))
}

/// `term`, written at the scope of `at`, where it is the former of a
/// `type` not applied: its type at every parameter left out, the call of
/// it with no entry, which leaves them as `leaving` says
/// (`language/syntax.md`, Some value of a type). None for any other term.
#[waits]
pub(crate) fn former_applied<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (term, leaving): (Term, Leaving),
    world: &'w Elaborating<'b>,
) -> Result<Option<Term>, Refusal> {
    let checker = &world.world;
    let asked = checker.asked_at(at.scope, term);
    let value = value_at(asked, term, checker).await?;
    let former = type_former(asked, value, checker).await?;
    if !former.is_some_and(|former| is_former(former, world)) {
        return Ok(None);
    }
    let typed = ask(checker.infer(asked)).await?;
    let Some(callee) = callee_type(asked, checker.type_found(typed), checker).await? else {
        return Ok(None);
    };
    let called = Called {
        term,
        type_: Some(callee),
    };
    let entries = Array::new();
    let applied = applied(
        (at, acting),
        (called, entries, 0),
        (Callee::Erased, One::ByPlace, leaving),
        world,
    )
    .await?;
    Ok(Some(applied))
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

/// The field `name` of `whole`, a value written at the scope of `at`: its
/// projection, through each some-type that does not leave it out.
#[waits]
fn projected<'w, 'b>(
    at: At<'b>,
    (whole, name): (Term, Token),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let checker = &world.world;
    let written = checker.growing();
    let text = at.statement.token_text(name);
    let mut whole = whole;
    loop {
        let asked = checker.asked_at(at.scope, whole);
        let typed = ask(checker.infer(asked)).await?;
        let value = value_at(asked, whole, checker).await?;
        let fields = match fielded(asked, (value, checker.type_found(typed)), checker).await? {
            Fielded::Fields(fields) => fields,
            Fielded::Address => {
                let wrong = Wrong::Unwritten("a field through an address");
                return Err(at.fault(world, wrong));
            }
            Fielded::Neither => return Err(at.fault_at_token(world, name, Wrong::NoSuchField)),
        };
        let (found, count, some) = {
            let names: Vec<Option<&str>> = fields.names(checker).collect();
            let found = names.iter().position(|&field| field == Some(text));
            (found, names.len(), names.last() == Some(&Some("self")))
        };
        match (found, some) {
            (Some(field), _) => return Ok(written.projection(whole, field as u32)),
            (None, true) => whole = written.projection(whole, count as u32 - 1),
            (None, false) => return Err(at.fault_at_token(world, name, Wrong::NoSuchField)),
        }
    }
}

/// Whether `primary`, the callee of a call of the node of `at`, names the
/// function of an operation, which a call of it whose entries are its two
/// operands is read as (`luminus_elaborator`, `operators.rs`): a form
/// chosen by the type of its operands, the next mechanism's.
fn of_an_operation<'b>(at: At<'b>, primary: Node, world: &Elaborating<'b>) -> bool {
    let Expression::Name(name) = at.statement.expression(primary) else {
        return false;
    };
    match world.named(at, at.statement.token_text(name)) {
        Ok(Named::Imported(block, member)) => {
            let Syntax { names, program, .. } = world.syntax;
            names
                .played(program, block, member)
                .is_some_and(luminus_elaborator::of_an_operation)
        }
        _ => false,
    }
}

/// The constructor named `name`, or with no name, of the type expected of
/// the node of `at`, applied over its binders.
#[waits]
fn constructed<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (name, entries): (Option<Token>, Array<Node>),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let Some(expected) = expected(at, world).await? else {
        return Err(at.fault(
            world,
            Wrong::Unwritten("a constructor with no type expected"),
        ));
    };
    let text = name.map(|name| at.statement.token_text(name));
    constructor_applied((at, acting), (text, entries), expected, world).await
}

/// The constructor named `name`, or with no name, of the type `type_`
/// written before it as the term `written`, applied over its binders: its
/// type is required to be the type written, which decides the parameters
/// it leaves out.
#[waits]
fn with_type<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (name, entries): (Option<Token>, Array<Node>),
    (written, type_): (Term, Value),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let text = name.map(|name| at.statement.token_text(name));
    let term = constructor_applied((at, acting), (text, entries), type_, world).await?;
    let checker = &world.world;
    let asked = checker.asked_at(at.scope, term);
    let typed = ask(checker.infer(asked)).await?;
    let stated = value_at(checker.asked_at(at.scope, written), written, checker).await?;
    let fits = (
        asked.context(),
        checker.type_found(typed),
        stated,
        Comparison::Fits,
    );
    require(checker.converts(asked, fits), &[], ()).await;
    Ok(term)
}

/// The constructor named `name`, or with no name, of the `type` at the
/// head of `type_`, applied over its binders: its `type`'s parameters left
/// out, then its fields, which `entries` fill.
#[waits]
pub(crate) fn constructor_applied<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (name, entries): (Option<&'b str>, Array<Node>),
    type_: Value,
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let (callee, parameters) = constructor_of(at, (name, type_), world).await?;
    let called = called(at, callee, world).await?;
    let callee = built(at, (called, entries), world).await?;
    applied(
        (at, acting),
        (called, entries, parameters),
        (callee, One::Field, Leaving::Found),
        world,
    )
    .await
}

#[waits]
pub(crate) fn constructor<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let Expression::Constructor { name } = at.statement.expression(at.node) else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let term = constructed((at, acting), (Some(name), Array::new()), world).await?;
    written(at, term, acting, world).await
}

#[waits]
pub(crate) fn unnamed_constructor<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let Expression::UnnamedConstructor { entries } = at.statement.expression(at.node) else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let entries = entries_of(at, entries, world)?;
    let term = constructed((at, acting), (None, entries), world).await?;
    written(at, term, acting, world).await
}

/// The constructor named `name`, or with no name, of the `type` at the
/// head of `type_`, read with `Final`: its mention, and how many
/// parameters its `type` has.
#[waits]
fn constructor_of<'w, 'b>(
    at: At<'b>,
    (name, type_): (Option<&'b str>, Value),
    world: &'w Elaborating<'b>,
) -> Result<(Term, u32), Refusal> {
    let checker = &world.world;
    let written = checker.growing();
    let asked = checker.asked_at(at.scope, written.sort_at(None, None));
    let Some(former) = type_former(asked, type_, checker).await? else {
        return Err(at.fault(world, Wrong::Unwritten("a constructor of what is no type")));
    };
    let (mention, parameters, _) = constructor_named(at, (former, name), world)?;
    Ok((mention, parameters))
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
fn constructor_named<'b>(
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
                written.mention(target, crate::forms::mentions::written_at(at)),
                parameters,
                constructor.member,
            ))
        }
    }
}

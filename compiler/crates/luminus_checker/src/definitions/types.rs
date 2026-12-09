//! A `type`: its former, then each constructor, of the type its fields
//! give.
//!
//! The shape of a `type` and of its constructors is not judged here: the
//! rules of a declaration answer as each is declared
//! (`Check::declare_former`, `Forming`). A `type` with a declared type,
//! written on its definition or on its forward declaration, is proposed
//! with the class the sort of that type writes where `type` writes none
//! (`Check::class_declared`), and the rule of its former says whether it
//! stands at that type.
//!
//! The kinds of the function types that read a `type` while it lacks
//! constructors are found when it has its last one, in place, and what
//! branched on one waited for it (`Forming::ends`).
//!
//! Time: the walk of the former and of each constructor, once.

use crate::definitions::definition::declared_driven;
use crate::definitions::statement::reserve;
use crate::functions::signatures::{as_written, binders_to};
use crate::statement_end::ends::finish;
use crate::walk::entries::{infer, not_built};
use crate::walk::root::Walking;
use luminus_abstract_syntax::{InductiveType, Name, Naming, Node, Statement};
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_report::blame::blame;
use luminus_checker_state::checker::{Checker, Stop, Stopping, name as at_name, node as at_node};
use luminus_checker_state::context::PushedFrame;
use luminus_checker_state::roles::own;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_names::marks::{Marking, marking};
use luminus_names::names::{At, Constructor, Place};
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::ReadsCountKept;
use luminus_rules::terms::{Kind, Member, TagWidth};
use luminus_rules::{Fresh, Typed, Value, Wrong};
use luminus_structures::TrailedMap;

/// A `type`: its former, of the type its parameters give, then each
/// constructor, of the type its fields give under the parameters. The
/// former is `Self` from its parameters on, and stays where a constructor
/// fails, with the constructors before that one. `ahead` is the member
/// declared ahead, by a forward declaration or at the type the
/// definition writes, and `declared` that type, with where it is
/// written: the class of its sort is the class of a `type` that writes
/// none, and the former stands at it, which the rule reads of the
/// member (`Check::declare_former`). The answer says its constructors are
/// given.
pub(super) fn type_definition(
    check: &mut Walking<'_>,
    (name, class, node, tag): (
        Name,
        Option<luminus_rules::terms::Class>,
        Node,
        Option<(TagWidth, Node)>,
    ),
    first: usize,
    constructors: &mut Vec<Constructor>,
    (ahead, declared): (Option<Member>, Option<(Value, At)>),
) -> Stopping<crate::definitions::roles::Given> {
    let class = match (class, declared) {
        (None, Some((type_, at))) => check
            .typing()
            .class_declared(type_)
            .map_err(|refusal| blame(&mut check.checker, refusal.into(), at))?,
        (class, _) => class,
    };
    type_over(
        check,
        (at_name(name), class, node),
        first,
        constructors,
        (ahead, declared),
        (&[], false),
        tag.map(|(width, _)| width),
    )?;
    // `tag(W)` stands before a `type` that needs a tag, not `ghost` or
    // `tracked`, whose last constructor `W` holds.
    if let Some((width, at)) = tag {
        let bytes = width.bytes();
        let Some(former) = check.checker.scope.self_type() else {
            return Ok(crate::definitions::roles::Given::body_walked());
        };
        let last = constructors.len().saturating_sub(1) as u64;
        let held = u32::from(bytes) * 8 >= 64 || last >> (u32::from(bytes) * 8) == 0;
        let erased = matches!(
            class,
            Some(luminus_rules::terms::Class::Ghost | luminus_rules::terms::Class::Tracked)
        );
        let needs = check.typing().own_needs_tag(former)?;
        if !held || erased || !needs {
            return Err(luminus_checker_state::attributes::does_not_fit(
                &mut check.checker,
                at,
            ));
        }
    }
    Ok(crate::definitions::roles::Given::body_walked())
}

/// A `type` whose first parameters stand for the locals of a body it
/// mentions (`local.rs`), before those it writes. The answer is the
/// former.
pub(super) fn type_in_block(
    check: &mut Walking<'_>,
    (name, class, node): (At, Option<luminus_rules::terms::Class>, Node),
    closed: (&[luminus_checker_asking::function_drivers::Item], bool),
) -> Stopping<Member> {
    let first = luminus_checker_state::checker::unknowns(&mut check.checker).made();
    let mut constructors = Vec::new();
    type_over(
        check,
        (name, class, node),
        first,
        &mut constructors,
        (None, None),
        closed,
        None,
    )?;
    check
        .checker
        .scope
        .self_type()
        .ok_or(Wrong::malformed().into())
}

/// A `type`, whose label names it in its body from its former on.
/// `closed` holds the locals it closes over, and whether nothing binds
/// it: such a `type` belongs to no module, so every module may write its
/// constructors and none is `public` (LUS0005).
fn type_over<'s>(
    check: &mut Walking<'s>,
    written: (At, Option<luminus_rules::terms::Class>, Node),
    first: usize,
    constructors: &mut Vec<Constructor>,
    declaration: (Option<Member>, Option<(Value, At)>),
    closed: (&[luminus_checker_asking::function_drivers::Item], bool),
    tag: Option<TagWidth>,
) -> Stopping<()> {
    let mut label = None;
    let outcome = type_labelled(
        check,
        written,
        (first, &mut label),
        constructors,
        declaration,
        closed,
        tag,
    );
    if let Some(label) = label {
        crate::definitions::local::label_left(&mut check.frames, label)?;
    }
    outcome
}

/// A `type`, whose label, once its former is declared, is held in
/// `label_kept` for `type_over` to pop, whatever it answers after.
fn type_labelled<'s>(
    check: &mut Walking<'s>,
    (name, class, node): (At, Option<luminus_rules::terms::Class>, Node),
    (first, label_kept): (
        usize,
        &mut Option<PushedFrame<crate::definitions::local::TypeLabel<'s>>>,
    ),
    constructors: &mut Vec<Constructor>,
    (ahead, declared_at): (Option<Member>, Option<(Value, At)>),
    (closed, unbound): (&[luminus_checker_asking::function_drivers::Item], bool),
    tag: Option<TagWidth>,
) -> Stopping<()> {
    let statement = check.checker.here.statement();
    let InductiveType {
        label,
        parameters,
        constructors: declared,
    } = statement
        .expression(node)
        .inductive_type()
        .ok_or(Wrong::malformed())?;
    // The class of the type is known with its last constructor.
    check.typing().declares_types();
    // The unknowns its own type makes, after those of a type declared for
    // it.
    let own = luminus_checker_state::checker::unknowns(&mut check.checker).made();
    let all: Vec<Node> = parameters.into_iter().flatten().collect();
    let declared: Vec<Node> = declared.collect();
    let sort = |check: &mut Walking<'_>| Ok(check.typing().sort(Fresh::NEW, class, false)?);
    let mut binders_of = closed.to_vec();
    binders_of.extend(as_written(&all));
    let former_type = if binders_of.is_empty() {
        sort(check)?
    } else {
        binders_to(check, None, (None, None), &binders_of, sort)?.0
    };
    // The type of the former is whole before the former is declared at
    // it; what its declared type leaves open is filled where the former
    // stands at that type, below.
    finish(check, own)?;
    let written_stated = stated_parameters(check, label, &all, &declared);
    let parameters = &all[..written_stated];
    // The locals it closes over are parameters before those it writes.
    let stated = closed.len() + written_stated;
    let former = match ahead {
        Some(member) => member,
        None => reserve(&mut check.checker, name),
    };
    // What its declared type owes of its class is asked where it is
    // written, and the walk stands where it stood after.
    let standing = check.checker.rules.count_kept().standing_spot();
    let at = declared_at.map_or(name, |(_, at)| at);
    if declared_at.is_some() {
        luminus_checker_tokens::call::checked::stand_at(check.tokens().checker, at);
    }
    // The former stands at its declared type: what one of the two leaves
    // to find, the other fills, as a body fills the type of a definition.
    let forming = match check
        .typing()
        .declare_former(former, &former_type, stated as u32, tag)
    {
        Ok(fitted) => luminus_checker_asking::unify::fitted_at(&mut check.asking(), fitted, at),
        Err(refusal) => Err(refusal.into()),
    };
    if declared_at.is_some() {
        check.checker.rules.counting().at(standing);
    }
    let forming = forming.map_err(|stop| blame(&mut check.checker, stop, at))?;
    finish(check, first)?;
    check.checker.scope.name_self_type(Some(former));
    if let Some(label) = label {
        let label = crate::definitions::local::TypeLabel {
            name: statement.text(label),
            former,
            closed: (!closed.is_empty()).then(|| closed.to_vec()),
        };
        *label_kept = Some(crate::definitions::local::label_kept(
            &mut check.frames,
            label,
        ));
    }
    check.checker.members.declare_former(former);

    // The value parameters and the indices, which a some-type leaves out
    // and reaches by name as it reaches a field.
    let left_out: Vec<&str> = all
        .iter()
        .filter_map(|&binder| statement.binder(binder).bound())
        .filter(|&(_, declared_type)| !writes_a_sort(statement, declared_type))
        .map(|(name, _)| statement.text(name))
        .collect();
    for constructor in declared {
        let form = statement.constructor(constructor);
        let fields: Vec<Node> = form.fields.into_iter().flatten().collect();
        for &field in &fields {
            if let Some((name, _)) = statement.binder(field).bound()
                && left_out.contains(&statement.text(name))
            {
                return Err(check.checker.error(
                    Code::ParameterAndFieldShareName,
                    at_name(name),
                    Message::new(
                        "`{name}` is a value parameter or an index of the type, which is reached by this name where it is left out: name the field otherwise",
                    )
                    .with("name", Named::Text(statement.text(name).to_owned())),
                ));
            }
        }
        for &field in &fields {
            if statement.binder(field).bound().is_none() {
                return Err(not_built(
                    &mut check.checker,
                    field,
                    "this field",
                    "syntax.md#inductive-types",
                )
                .into());
            }
        }
        let binders: Vec<Node> = parameters.iter().chain(&fields).copied().collect();
        let mut items = closed.to_vec();
        items.extend(as_written(&binders));
        let depth = check.checker.scope.entries().len();
        let result = |check: &mut Walking<'_>| match form.result {
            Some(result) => Ok(infer(check, result)?),
            None if written_stated == all.len() => {
                at_parameters(&mut check.tokens(), former, depth, stated)
            }
            // The type at the parameters alone is no type: an index is
            // what the constructor says it is.
            None => Err(check.checker.error(
                Code::WrongNumberOfArguments,
                at_node(constructor),
                Message::new("the type has an index, so each constructor writes its result type"),
            )),
        };
        let type_ = if items.is_empty() {
            // The rule of a declared type, as the rules read a
            // constructor's type that is no function type.
            declared_driven(check, result)
                .map_err(|stop| blame(&mut check.checker, stop, at_node(constructor)))?
        } else {
            // Building a value is no call: the kind of the type of a
            // constructor says nothing, and is not found.
            binders_to(
                check,
                Some(luminus_rules::KindStated::Given(Kind::Runs)),
                (Some(items.len() - fields.len()), None),
                &items,
                result,
            )?
            .0
        };
        if !items.is_empty() {
            let value = check.typing().value(&type_)?;
            crate::functions::function::warn_defaults(check, &items, value)?;
        }
        finish(check, first)?;
        let at = form.name.map_or(at_node(constructor), at_name);
        if unbound && form.public {
            return Err(check.checker.error_found_by(
                Code::StatementNotAllowedHere,
                "syntax.md#inductive-types",
                at_node(constructor),
                Message::new(
                    "a `type` that nothing binds belongs to no module: every module may build its values, so `public` says nothing here; a named `type` holds an invariant",
                ),
            ));
        }
        let member = reserve(&mut check.checker, at);
        let name = form.name.map(|name| statement.text(name));
        forming.declare_constructor(&mut check.typing(), member, &type_, name)?;
        let written = Constructor {
            name: name.map(str::to_owned),
            member,
            public: form.public || unbound,
        };
        check
            .checker
            .members
            .declare_constructor(former, written.clone());
        check.constructors_written.written.insert(
            member,
            Written {
                statement: check.checker.here.statement_index(),
                parameters: stated as u32,
                fields,
                result: form.result,
            },
        );
        constructors.push(written);
    }
    // The type has its last constructor: the kinds that read it while it
    // lacked some are found, which wakes what waited on them.
    let formed = forming
        .ends(&mut check.checker.rules.typing())
        .map_err(|refusal| blame(&mut check.checker, refusal.into(), name))?;
    crate::walk::steps::drain(check)?;
    // Where what its class reads is not final, the rules ask it again
    // where the block ends, and the refusal is said at its name.
    let statement = check.checker.here.statement_index();
    check.block_owed.former(former, statement, name);
    formed
        .judged(&mut check.checker.rules.typing())
        .map_err(|refusal| blame(&mut check.checker, refusal.into(), name))
}

/// Whether the type a binder writes is a sort, marked or not: the
/// binder is then a type, which no some-type leaves out.
fn writes_a_sort(statement: Statement<'_>, declared_type: Node) -> bool {
    statement.expression(declared_type).is_sort()
        || matches!(marking(statement, declared_type), Marking::Sort(..))
}

/// How many of the parameters of a `type` are parameters, and not
/// indices: the longest run of them, from the first, that the result
/// every constructor writes repeats as written, each by its name in its
/// place (`language/syntax.md`, Parameters and indices). A parameter with
/// a default that a result leaves out is read as repeated, and the rule of
/// a constructor refuses the result that finds another value for it. A
/// constructor that writes no result repeats them all. The result names
/// the type by `Self`, or by its label where no binder hides it, as the
/// walk of the result reads them (`local.rs`, `label`). O(the constructors
/// times the parameters and the fields).
fn stated_parameters(
    check: &Walking<'_>,
    label: Option<Name>,
    parameters: &[Node],
    constructors: &[Node],
) -> usize {
    let statement = check.checker.here.statement();
    let name = |binder: Node| {
        statement
            .binder(binder)
            .name()
            .map(|name| statement.text(name))
    };
    let label = label.map(|label| statement.text(label));
    // Whether the head of a result names the type: `Self`, or its label
    // where no binder in scope at the result, around the `type`, among
    // its parameters or among the fields of the constructor, has its name.
    let names_the_type = |head: Node, fields: &[Node]| match statement.expression(head).named() {
        Some(Naming::SelfType) => true,
        Some(Naming::Name(written)) => {
            let written = statement.text(written);
            label == Some(written)
                && check.checker.scope.find(written).is_none()
                && !parameters
                    .iter()
                    .chain(fields)
                    .any(|binder| name(*binder) == Some(written))
        }
        Some(Naming::SelfValue) | None => false,
    };
    let has_default = |binder: Node| statement.binder(binder).default().is_some();
    let mut stated = parameters.len();
    for &constructor in constructors {
        let form = statement.constructor(constructor);
        let Some(result) = form.result else {
            continue;
        };
        let fields: Vec<Node> = form.fields.into_iter().flatten().collect();
        let entries: Vec<Node> = match statement.called_once(result) {
            Some((primary, entries)) if names_the_type(primary, &fields) => entries.collect(),
            Some(_) | None => Vec::new(),
        };
        // A positional entry goes to the next parameter that writes no
        // default, and a named one to the parameter of its name; a
        // parameter with a default that the result leaves out is found
        // there, and counts as repeated.
        let is_name = |entry: Node, parameter: Node| {
            statement
                .expression(statement.entry(entry).value)
                .name()
                .is_some_and(|written| name(parameter) == Some(statement.text(written)))
        };
        let mut positional = entries
            .iter()
            .filter(|entry| statement.entry(**entry).name.is_none());
        let repeated = parameters
            .iter()
            .take_while(|parameter| {
                let named = entries.iter().find(|entry| {
                    statement
                        .entry(**entry)
                        .name
                        .map(|written| statement.text(written))
                        == name(**parameter)
                        && name(**parameter).is_some()
                });
                match (named, has_default(**parameter)) {
                    (Some(entry), _) => is_name(*entry, **parameter),
                    (None, true) => true,
                    (None, false) => positional
                        .next()
                        .is_some_and(|entry| is_name(*entry, **parameter)),
                }
            })
            .count();
        stated = stated.min(repeated);
    }
    stated
}

/// Where each constructor of the block was written, a part of the walk's
/// root, which the end of the block reads to place what it says of a
/// field (`field_place`). Marked by its trail.
#[derive(Default)]
pub(crate) struct ConstructorsWritten {
    // tidy(table): no answer: where each constructor of the block was written
    written: TrailedMap<Member, Written>,
}

/// Where a constructor of the block was written.
struct Written {
    statement: u32,
    /// How many of its binders are the parameters of its type.
    parameters: u32,
    fields: Vec<Node>,
    result: Option<Node>,
}

impl luminus_structures::Part for ConstructorsWritten {
    type Mark = luminus_structures::TrailMark;

    fn mark(&mut self) -> Self::Mark {
        self.written.mark()
    }

    fn keep(&mut self, mark: Self::Mark) {
        self.written.keep(mark);
    }

    fn back(&mut self, mark: Self::Mark) {
        self.written.back(mark);
    }
}

/// Where a field of a constructor is written, or its result where no
/// field is named.
pub(super) fn field_place<C>(
    check: &mut Checker<'_, C>,
    fields: &ConstructorsWritten,
    constructor: Member,
    field: Option<u32>,
) -> Place {
    let reserved = check.members.places()[constructor.index()];
    let Some(written) = fields.written.get(&constructor) else {
        return reserved;
    };
    let node = match field {
        Some(field) => written
            .fields
            .get((field - written.parameters) as usize)
            .copied(),
        None => written.result,
    };
    node.map_or(reserved, |node| {
        Place::new(written.statement, at_node(node))
    })
}

/// The former at the parameters in scope from `depth`: what a constructor
/// gives where it writes no result.
fn at_parameters(
    check: &mut luminus_checker_tokens::view::Tokens<'_, '_>,
    former: Member,
    depth: usize,
    count: usize,
) -> Stopping<Typed> {
    let head = own(check.checker, former)?;
    if count == 0 {
        return Ok(head);
    }
    let subject = check.checker.rules.counting().subject();
    let applied = luminus_checker_tokens::call::checked::called(
        check,
        head,
        &subject,
        count,
        |check, parameter| {
            let local = check.checker.scope.entries()[depth + parameter.position].local;
            Ok::<_, Stop>(check.typing().variable(Fresh::NEW, local)?)
        },
    )?;
    Ok(applied)
}

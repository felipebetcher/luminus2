//! A declaration that plays a role checked against the role's expected
//! type (`luminus_checker_state`, `roles.rs`, where the account is): the text read where the
//! attribute stands, compared with the declared type, binder by binder
//! for a constructor (`fits_expected`, `part_fits`, `compared`).
//!
//! Time: the walk of the text and one conversion for each part.
//!
//! tidy(mentions_role): a role read where another's expected type is read, a part the rule of the
//! type takes

use crate::walk::root::Walking;
use luminus_abstract_syntax::Node;
use luminus_checker_state::checker::{Stop, Stopping};
use luminus_checker_state::roles::{differs, names_fit, not_played, signatures_agree, text};
use luminus_checker_unification::view::HoldsAsking;
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_names::names::Place;
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::terms::{Member, Read, Term};
use luminus_rules::{Conversion, Environment, Typed, Value, Wrong};

/// Checks a member that plays a role against the role's expected type
/// (Agda's `BUILTIN`, `Agda.TypeChecking.Rules.Builtin`, checked against
/// the type its table writes): the walk reads the text by role, the
/// rules convert it with the declared type, which fills its holes,
/// and the binders of both agree in mark and in whether a call writes
/// them, which is how a call places its entries. Their names are not
/// compared: a call the checker writes names the binders of the text,
/// read at the place they have in it (`binder_names`, `written.rs`,
/// `call_written`), so a declaration names its binders as it likes. A
/// `type` is checked so at its former and at each
/// constructor the text lists, a constructor binder by binder. What does not fit is LUS1015 at the
/// attribute, and a role the text reads that the run does not play is
/// LUS1004 there. A text that is not checked otherwise, as one whose
/// holes leave the kind of its function open, is a fault of this table,
/// LUS9003, so it fails every program that loads the library, never
/// passing for a declaration that does not fit. The constructors of a
/// type the rules read by their place are its names in its order
/// (`names_fit`). Nothing the walk did stays.
///
/// Time: the walk of the text and one conversion, O(the nodes of the two
/// types), for each part.
pub(super) fn fits_expected(
    check: &mut Walking<'_>,
    role: Role,
    member: Member,
    attribute: Place,
) -> Stopping<()> {
    names_fit(&mut check.checker, role, member, attribute)?;
    type_fits(check, role, member, attribute)?;
    constructors_fit(check, role, member, attribute)
}

/// What a role reads of the type of the declaration that plays it, which
/// a forward declaration has: its type against the role's expected type.
pub(super) fn type_fits(
    check: &mut Walking<'_>,
    role: Role,
    member: Member,
    attribute: Place,
) -> Stopping<()> {
    let Some(expected) = role.expected() else {
        return Ok(());
    };
    part_checked(
        check,
        (role, member, attribute),
        None,
        (expected.type_, member),
    )
}

/// What a role reads of the constructors of the `type` that plays it,
/// which only its definition gives: their names in their order, and the
/// type of each the role's expected type lists.
pub(super) fn constructors_fit(
    check: &mut Walking<'_>,
    role: Role,
    member: Member,
    attribute: Place,
) -> Stopping<()> {
    let Some(expected) = role.expected() else {
        return Ok(());
    };
    for &(number, text) in expected.constructors {
        let constructor = check
            .checker
            .members
            .constructors(None, member)
            .and_then(|constructors| number.item(constructors))
            .map(|constructor| constructor.member);
        let Some(constructor) = constructor else {
            return Err(differs(&mut check.checker, role, attribute, text));
        };
        part_checked(
            check,
            (role, member, attribute),
            Some(number),
            (text, constructor),
        )?;
    }
    Ok(())
}

/// One part of the expected type of a role against the member `of`.
fn part_checked(
    check: &mut Walking<'_>,
    (role, member, attribute): (Role, Member, Place),
    part: Option<luminus_rules::terms::ConstructorNumber>,
    (written, of): (&str, Member),
) -> Stopping<()> {
    let (fits, missing) = part_fits(check, (role, member, attribute), part, of)?;
    if let Some(missing) = missing {
        return Err(not_played(&mut check.checker, role, missing, attribute));
    }
    if !fits {
        return Err(differs(&mut check.checker, role, attribute, written));
    }
    Ok(())
}

/// Whether the member `of` has the type of a part of the expected type
/// of a role, and a role the text reads that the run does not play.
// tidy(decides stop_refusal): the probe of a role's expected type: the bound is handed on first,
// and any other refusal is no fit
// tidy(waits stop_waits): the probe of a role's expected type answers whether the two fit: a wait
// passes up once the statement it set aside is back
fn part_fits(
    check: &mut Walking<'_>,
    (role, member, attribute): (Role, Member, Place),
    part: Option<luminus_rules::terms::ConstructorNumber>,
    of: Member,
) -> Stopping<(bool, Option<Role>)> {
    let declared = check
        .checker
        .rules
        .writer()
        .declaration(of)
        .ok_or(Wrong::malformed())?
        .type_();
    let (statement, node) = text(role, part);
    // What the comparison does is never kept: it only reads whether the
    // two fit.
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        let apart = crate::walk::statement::statement_apart(statement);
        let (fits, missing) = luminus_structures::setting::with(check, apart, |check| {
            check.role_read.reading = Some(Reading {
                role,
                member,
                missing: None,
            });
            let first = luminus_checker_state::checker::unknowns(&mut check.checker).made();
            let fits = compared(check, node, declared, first, part.is_some());
            let missing = check
                .role_read
                .reading
                .take()
                .and_then(|reading| reading.missing);
            (fits, missing)
        });
        // A text that is not checked, but for a role it reads that
        // the run does not play, is a fault of the table, whatever the
        // declaration is: none.
        // A wait passes up once the statement set aside is back; a text
        // that does not check, or reports, is no fit.
        let fits = match fits {
            Ok(Fit::TextUnread) if missing.is_none() => Ok(None),
            Ok(fit) => Ok(Some(matches!(fit, Fit::Fits))),
            Err(Stop::Waits(on)) => Err(Stop::Waits(on)),
            Err(Stop::Refusal(refused)) if refused.is_bound() => Err(refused.into()),
            Err(Stop::Reported | Stop::Refusal(_)) => Ok(Some(false)),
        };
        Ok(luminus_checker_state::checker::Tried::<(), _>::GivenUp((
            fits?, missing,
        )))
    })?;
    let (fits, missing) = match tried {
        luminus_checker_state::checker::Tried::GivenUp(left) => left,
        luminus_checker_state::checker::Tried::Kept(()) => (Some(false), None),
    };
    let Some(fits) = fits else {
        let text = role.expected().map_or("", |expected| expected.type_);
        return Err(check.checker.error(
            Code::CompilerFault,
            attribute,
            Message::new("the expected type of the role `{role}` is not checked: `{text}`")
                .with("role", Named::Text(role.name().to_owned()))
                .with("text", Named::Text(text.to_owned())),
        ));
    };
    Ok((fits, missing))
}

/// How the type a text writes compares with a declared type.
enum Fit {
    Fits,
    Differs,
    /// The text itself is not checked.
    TextUnread,
}

/// Whether the type a text writes at `node` is the declared type, holes
/// filled, with binders that a call reads alike, or whether the text
/// is not checked at all. A constructor is compared binder by binder
/// and by its result (`by_binders`).
// tidy(waits stop_waits): a text of a role's expected type that does not check is not read
// (`Fit::TextUnread`), and one that waits waits
// tidy(decides stop_refusal): a text of a role's expected type: the bound is handed on first, and
// any other refusal leaves it unread
fn compared(
    check: &mut Walking<'_>,
    node: Node,
    declared: Term,
    first: usize,
    constructor: bool,
) -> Stopping<Fit> {
    // A text that does not check is not read; a wait passes up.
    let typed = match crate::definitions::definition::declared_driven(check, |check| {
        crate::walk::entries::type_form(check, node)
    }) {
        Ok(typed) => typed,
        Err(Stop::Waits(on)) => return Err(Stop::Waits(on)),
        Err(Stop::Refusal(refused)) if refused.is_bound() => return Err(refused.into()),
        Err(Stop::Reported | Stop::Refusal(_)) => return Ok(Fit::TextUnread),
    };
    let expected = check.typing().value(&typed)?;
    let declared = check.checker.rules.evaluate(declared, Environment::EMPTY)?;
    let compare = |check: &mut Walking<'_>| -> Stopping<Conversion> {
        if constructor {
            by_binders(&mut check.asking(), expected, declared)
        } else {
            Ok(luminus_checker_unification::unify::converted_at_last(
                &mut check.asking(),
                expected,
                declared,
            )?)
        }
    };
    let answer = compare(check)?;
    if answer.differs() {
        return Ok(Fit::Differs);
    }
    // What waited on a hole the comparison filled is taken up, and the
    // two are compared again where the answer waited.
    crate::statement_end::ends::finish(check, first)?;
    if !matches!(answer, Conversion::Equal) && !matches!(compare(check)?, Conversion::Equal) {
        return Ok(Fit::Differs);
    }
    Ok(
        match signatures_agree(&mut check.checker.rules, expected, declared)? {
            true => Fit::Fits,
            false => Fit::Differs,
        },
    )
}

/// Two function types compared binder by binder, under one variable for
/// each, and then by their results, their kinds aside: the type of a
/// constructor has the kind its rule gives, which no `type` writes.
fn by_binders(
    check: &mut luminus_checker_unification::view::Asking<'_, '_>,
    expected: Value,
    declared: Value,
) -> Stopping<Conversion> {
    let (Some(_), Some(_)) = (
        check
            .checker
            .rules
            .converting()
            .settled_head(expected)?
            .function_type(),
        check
            .checker
            .rules
            .converting()
            .settled_head(declared)?
            .function_type(),
    ) else {
        return Ok(luminus_checker_unification::unify::converted_at_last(
            &mut check.asking(),
            expected,
            declared,
        )?);
    };
    let start = check.checker.rules.converting().reading_starts();
    let (expected_type, declared_type) = (expected, declared);
    let mut expected = check.checker.rules.converting().telescope(expected)?;
    let mut declared = check.checker.rules.converting().telescope(declared)?;
    if expected.count() != declared.count() {
        return Ok(check.checker.rules.converting().different_since(
            start,
            expected_type,
            declared_type,
        ));
    }
    let mut answer = Conversion::Equal;
    for _ in 0..expected.count() {
        let (one, other) = (
            check.checker.rules.converting().parameter(&expected)?,
            check.checker.rules.converting().parameter(&declared)?,
        );
        match luminus_checker_unification::unify::converted_at_last(
            &mut check.asking(),
            one,
            other,
        )? {
            different @ Conversion::Apart(_) => return Ok(different),
            Conversion::Equal => {}
            waits @ Conversion::Blocked(_) => {
                answer = check.checker.rules.converting().and(answer, waits)
            }
        }
        let variable = check.checker.rules.converting().bind(&mut declared)?;
        luminus_checker_unification::unify::give_fitted(
            &mut check.asking(),
            &mut expected,
            variable.into(),
        )?;
    }
    let (one, other) = (
        check.checker.rules.converting().result(&expected)?,
        check.checker.rules.converting().result(&declared)?,
    );
    let next =
        luminus_checker_unification::unify::converted_at_last(&mut check.asking(), one, other)?;
    Ok(check.checker.rules.converting().and(answer, next))
}

/// The role whose expected type the walk reads, where it reads one
/// (`fits_expected`), a part of the walk's root: its names are roles
/// (`mention_in_text`). Marked by what it was.
#[derive(Default)]
pub(crate) struct RoleRead {
    reading: Option<Reading>,
}

impl RoleRead {
    /// Whether the walk reads the expected type of a role.
    pub(crate) fn is_read(&self) -> bool {
        self.reading.is_some()
    }
}

impl luminus_structures::Part for RoleRead {
    type Mark = Option<Reading>;

    fn mark(&mut self) -> Option<Reading> {
        self.reading
    }

    fn keep(&mut self, _: Option<Reading>) {}

    fn back(&mut self, mark: Option<Reading>) {
        self.reading = mark;
    }
}

/// The role whose expected type the walk reads, and the member that
/// plays it, which its own name in the text stands for.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Reading {
    role: Role,
    member: Member,
    /// A role the text reads that the run does not play.
    missing: Option<Role>,
}

/// A name of the expected type of a role where no binder of the text
/// binds it: the member that plays the role it names, which is the member
/// checked for the role read.
pub(crate) fn mention_in_text(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    role_read: &mut crate::definitions::expected_types::RoleRead,
    written: &str,
) -> Stopping<Typed> {
    let reading = role_read.reading.expect("a text of a role is read");
    // Every name of a text no binder binds is a role (`luminus_names`,
    // `role_table.rs`, `every_name_of_a_text_is_a_role`).
    let role = Role::of_name(written).ok_or(Wrong::malformed())?;
    if role == reading.role {
        return luminus_checker_state::roles::own(check, reading.member);
    }
    match check.members.offered(role) {
        Some(played) => luminus_checker_state::roles::role_mention(check, played),
        None => {
            if let Some(reading) = &mut role_read.reading {
                reading.missing.get_or_insert(role);
            }
            Err(Wrong::malformed().into())
        }
    }
}

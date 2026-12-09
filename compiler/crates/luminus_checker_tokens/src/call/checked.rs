//! The drivers of a part found where a type is asked: the one driver of
//! the rule `checked` (`checked`, `by_rule`), the one place where a part
//! meets its type (`met`): by the rule, a list of cells as the array
//! expected (`cells_where_array`), an address of a cell of a some-type
//! where one of its value is (`viewed`), or a cast; where a part stands
//! (`stand_at`), an unknown made to stand for a part (`placeholder_at`,
//! `unknown_type`), a field written (`field_written`), and the one
//! driver of the rule of a call and of a tuple (`driven`, `called`,
//! `tupled`), which answers each step, and where the place of a call
//! meets its result before its entries (`meeting`). The walk of the
//! forms is `luminus_checker`, `forms.rs`, and the entries of a call are
//! `luminus_checker`, `entries.rs`.
//!
//! **Equal types where unknowns stand** (`language/proofs.md`, Equal
//! types). A cast is planned once both types are known, and the
//! unknowns its two types fix beside where they differ are solved first
//! (`proof_casts.rs`, `solved_beside`). Two places see to it that a cast
//! is reached before a comparison that waits is owed and then refused
//! with no cast: the type expected of a call fixes the binders left out
//! that its result names before an entry is checked against them or
//! the search reads them (`meeting`), and a part whose comparison waits, where the two differ
//! beside what it waits on, has those unknowns solved first, so the rule
//! gives it back for the cast (`by_rule`).
//!
//! Time: O(1) beside the rule and the walk of the part; a call costs its
//! steps, each answered once, and the comparison of its result once.

use crate::call::proof_casts::cast_where_equal;
use crate::moves::mend::pieces::fields;
use crate::view::Tokens;
use luminus_abstract_syntax::Node;
use luminus_checker_asking::library::ArrayType;
use luminus_checker_asking::library::array_type;
use luminus_checker_asking::unify::unknown_at;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_asking::woken::fits;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::Stop;
use luminus_checker_state::checker::Stopping;
use luminus_checker_state::checker::node as at_node;
use luminus_checker_state::checker::{Answered as _, Reading as _};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::unknowns::Purpose;
use luminus_checker_state::waited::{AnswerOrWait, Waited as _};
use luminus_diagnostics::Code;
use luminus_diagnostics::Message;
use luminus_names::names::At;
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::ReadsCountKept;
use luminus_rules::SizedPart;
use luminus_rules::terms::Known;
use luminus_rules::terms::{Class, Inferable, Unknown};
use luminus_rules::{CallStep, Expected, Fresh, Parameter, Typed, Value};

/// The unknown that stands for a part whose walk waits, at a node: it
/// holds what the part will hold (`Check::walk_waits`).
pub(crate) fn placeholder_at(
    check: &mut Checker<'_>,
    expected: Expected,
    at: At,
) -> Stopping<(Unknown, Typed)> {
    let (unknown, typed) = check.rules.writing().walk_waits(expected)?;
    let computed = check.rules.count_kept().position_here().computed();
    let place = check.here.place(at);
    let entry = luminus_checker_state::checker::unknowns(check).entry_mut(unknown);
    (entry.role, entry.place, entry.computed) = (Purpose::Part, place, computed);
    Ok((unknown, typed))
}

/// A type left to be found, at a node: an unknown that is some type.
pub fn unknown_type(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    at: At,
) -> Stopping<Typed> {
    let (unknown, typed) = check.typing().type_hole()?;
    let place = check.here.place(at);
    luminus_checker_state::checker::unknowns(check)
        .entry_mut(unknown)
        .place = place;
    Ok(typed)
}

/// Says where what is walked next stands, for the count of uses.
pub fn stand_at(check: &mut Checker<'_>, at: luminus_names::names::At) {
    let place = check.here.place(at);
    check.rules.counting().at(place.spot());
}

/// A part against the type expected, where the two meet (`met`).
///
/// What the meeting solved wakes the comparisons and the stages that
/// waited on it, and they are taken up here, before the part is given
/// back (`stages.rs`, `part_ends`), so whoever reads its value next
/// reads what they solved. A walk it woke waits for the walk, which takes
/// it up where the part it walks ends (`luminus_checker`, `steps.rs`, `part_ends`). Only
/// what this meeting woke: what was woken before it is being taken up
/// further out. O(1) where nothing woke.
pub fn checked(
    check: &mut Tokens<'_, '_>,
    node: Node,
    typed: Typed,
    expected: Expected,
) -> Stopping<Typed> {
    let woken = luminus_checker_state::unknowns::woken_so_far(check.checker);
    let met = met(check, node, typed, expected)?;
    crate::waits::stages::part_ends(check, woken)?;
    Ok(met)
}

/// The rule of a part found where a type is asked (`Check::checked`),
/// driven: the part at the type, or given back where the two differ.
/// Where its comparison waits and the two differ beside what it waits
/// on, the unknowns the pairs beside fix are solved first, as the cast
/// solves them (`proof_casts.rs`, `solved_beside`; `language/proofs.md`,
/// Equal types): the rules then find the two apart, and give the part
/// back for the cast (`met`), where the comparison would be owed and
/// refused once solved. O(the comparison again) where it waits.
// tidy(decides checked): the one driver of the rule, which the meeting under `checked` reaches, and
// its steps: a list of cells seen as the array expected, the family of a cast
pub(crate) fn by_rule(
    check: &mut Tokens<'_, '_>,
    typed: Typed,
    expected: Expected,
) -> Stopping<luminus_rules::Checked> {
    let (found, wanted) = (typed.type_(), expected.type_());
    let next = check.typing().checked(typed, expected)?;
    if let luminus_rules::Next::Waits(_) = &next {
        // All or none, and neither is an answer here.
        crate::call::proof_casts::solved_beside(check, found, wanted)?;
    }
    luminus_checker_asking::unify::next(&mut check.asking(), next)
}

/// A sort written at a new site, with its type: the sort one level up,
/// so that a type written back from it stands at the level it has. A
/// sort written `lowest` is at the lowest level, and has no site.
pub fn sort(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    class: Option<Class>,
    lowest: bool,
) -> Stopping<Typed> {
    Ok(check.typing().sort(Fresh::NEW, class, lowest)?)
}

/// A part where the rules infer, as the value a field is read of, a
/// pattern opens, a `match` looks at or a call calls, by the rule that
/// gives it there (`Check::with_its_type`): as it is where its term
/// infers, and bound with its type otherwise. `began` is where its walk
/// began.
pub fn with_its_type(
    check: &mut luminus_rules::Check<'_>,
    typed: Typed,
    began: luminus_rules::Began,
) -> Stopping<Typed<Inferable>> {
    Ok(check.writing().with_its_type(typed, began)?)
}

/// A part the checker made where the rules infer, as `with_its_type`
/// gives it, its walk taken to begin here: a token or a field of one.
pub fn inferred_here(
    check: &mut luminus_rules::Check<'_>,
    typed: Typed,
) -> Stopping<Typed<Inferable>> {
    let began = check.counting().began();
    with_its_type(&mut *check, typed, began)
}

/// A path of a local mentioned where the walk stands, as the source
/// writes it: a subject for each field announced before the local is
/// walked, the outermost first, and the fields read in order, each of
/// the value before it (`luminus_checker`, `operand.rs`, `operand`).
/// So its uses are of that path alone. O(the fields).
pub fn path_mentioned(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    local: luminus_rules::Local,
    fields: &[u32],
) -> Stopping<Typed<Inferable>> {
    let mut subjects: Vec<luminus_rules::Subject> = fields
        .iter()
        .map(|_| check.rules.counting().subject())
        .collect();
    let mut value = check.typing().variable(Fresh::NEW, local)?;
    for &field in fields {
        let subject = subjects.pop().ok_or(luminus_rules::Wrong::malformed())?;
        let whole = with_its_type(&mut check.rules, value, subject.began())?;
        value = check
            .typing()
            .projection(Fresh::NEW, whole, &subject, field)?;
    }
    inferred_here(&mut check.rules, value)
}

/// The field of that number of the value `record` writes, with its
/// type. The subject is announced before the value is written, as the
/// walk announces it before it walks the value: a use of a local in it
/// is read through the field, and not as a value.
pub fn field_written<'s, L: crate::view::HoldsTokens<'s>>(
    check: &mut L,
    record: impl FnOnce(&mut L) -> Stopping<Typed>,
    field: u32,
) -> Stopping<Typed> {
    match field_found_written(check, record, |_, _| Ok(Some(field)))? {
        FieldFound::Read(read) => Ok(read),
        FieldFound::NoField(_) => Err(luminus_rules::Wrong::malformed().into()),
    }
}

/// What `field_found_written` wrote: the field read, or the value
/// whole where its type has no such field.
pub enum FieldFound {
    Read(Typed),
    NoField(Typed),
}

/// `field_written`, of the field `field` finds in the type of the value
/// written; where it finds none, the value, whose subject is then
/// nothing.
pub fn field_found_written<'s, L: crate::view::HoldsTokens<'s>>(
    check: &mut L,
    record: impl FnOnce(&mut L) -> Stopping<Typed>,
    field: impl FnOnce(&mut L, &Typed) -> Stopping<Option<u32>>,
) -> Stopping<FieldFound> {
    let subject = check.checker().rules.counting().subject();
    let typed = record(check)?;
    let Some(field) = field(check, &typed)? else {
        return Ok(FieldFound::NoField(typed));
    };
    let rules = &mut check.checker().rules;
    let typed = inferred_here(rules, typed)?;
    Ok(FieldFound::Read(rules.typing().projection(
        Fresh::NEW,
        typed,
        &subject,
        field,
    )?))
}

/// The checker's driver of the rule of a call or of a tuple
/// (`luminus_rules`, `call.rs`), from its first step: `argument`
/// answers each binder the rule asks, which `last` says whether it gives
/// last. Where the other arguments are walked, the search for what is
/// given last runs, before any of them is asked again; a comparison the
/// rule finds blocked is solved from its pairs where one value fits, and
/// what still waits is kept to be asked again once its unknown is solved
/// (`luminus_checker_asking`, `unify.rs`, `undecided`), and the rule goes on. The call is the call
/// in work while its arguments are walked (`luminus_checker_tokens`, `CallInWork`).
/// O(the binders) beside what each argument and each step costs.
pub fn driven<'s, L: crate::view::HoldsTokens<'s>, A: Into<Answer>>(
    check: &mut L,
    last: Vec<bool>,
    step: CallStep,
    argument: impl FnMut(&mut L, Parameter) -> Stopping<A>,
) -> Stopping<Typed> {
    meeting(check, last, step, None, argument)
}

/// `driven`, where the place of the call meets its result before its
/// entries are checked (`language/proofs.md`, Equal types): `meets`
/// names the call, says which binders have an entry written and gives
/// the type expected of the call. Where the binder of the first such
/// entry, or the first binder given last, is asked and the result
/// reaches no binder with an entry written from it on, the two are
/// compared, and the unknowns the pairs blocked beside where they differ
/// fix are solved (`proof_casts.rs`, `solved_beside`), once, all or
/// none. The result reaches the binders it names and
/// those their types read in turn: each left out after the entry is an
/// unknown made then, which its turn gives (`result_met`). So a binder
/// left out that the result names is fixed by the type expected, before
/// or after the entry, and before the search for the tokens the call
/// gives last, and an entry whose type then differs from its binder's is
/// cast as a part is where its type is asked. Where the
/// result reaches a binder that has an entry, it is met once the call is
/// typed, where its caller compares the two. Lean's elaborator
/// propagates the type expected only to a result that reads no argument
/// left (`Elab/App.lean`, `propagateExpectedType`); the text meets it
/// through the binders left out too. A pair apart solves nothing and
/// refuses nothing here: the call's type is compared with the type
/// expected once it is typed, and cast there. O(the binders squared)
/// beside `driven`, from reading which binders the types read.
pub fn meeting<'s, L: crate::view::HoldsTokens<'s>, A: Into<Answer>>(
    check: &mut L,
    last: Vec<bool>,
    step: CallStep,
    meets: Option<(Node, Vec<bool>, Value)>,
    mut argument: impl FnMut(&mut L, Parameter) -> Stopping<A>,
) -> Stopping<Typed> {
    let (_, typed) = crate::view::framed(check, crate::call::CallInWork::new(last), |check| {
        luminus_checker_asking::view::call_in_work(check, |check| {
            steps(check, step, meets, &mut argument)
        })
    })?;
    typed?
}

/// The rule of a call of `function`, which the walk asked `subject` of,
/// driven over `count` arguments of which it gives none last.
pub fn called<'s, L: crate::view::HoldsTokens<'s>, A: Into<Answer>>(
    check: &mut L,
    function: Typed,
    subject: &luminus_rules::Subject,
    count: usize,
    argument: impl FnMut(&mut L, Parameter) -> Stopping<A>,
) -> Stopping<Typed> {
    let function = inferred_here(&mut check.tokens().checker.rules, function)?;
    let step =
        check
            .checker()
            .typing()
            .call(luminus_rules::Fresh::NEW, function, subject, count)?;
    driven(check, Vec::new(), step, argument)
}

/// The rule of a tuple of `count` fields at the type expected, driven,
/// giving none last.
pub fn tupled<'s, L: crate::view::HoldsTokens<'s>, A: Into<Answer>>(
    check: &mut L,
    expected: Expected,
    count: usize,
    field: impl FnMut(&mut L, Parameter) -> Stopping<A>,
) -> Stopping<Typed> {
    let step = check
        .checker()
        .typing()
        .tuple(luminus_rules::Fresh::NEW, expected, count)?;
    driven(check, Vec::new(), step, field)
}

/// The steps of `driven`, each answered until the call is typed.
fn steps<'s, L: crate::view::HoldsTokens<'s>, A: Into<Answer>>(
    check: &mut L,
    mut step: CallStep,
    mut meets: Option<(Node, Vec<bool>, Value)>,
    argument: &mut impl FnMut(&mut L, Parameter) -> Stopping<A>,
) -> Stopping<Typed> {
    // Where the search for what is given last is blamed: at the first
    // binder given last.
    let mut searched_at = None;
    loop {
        step = match step {
            CallStep::Asks(asking) => {
                result_met(&mut check.tokens(), &asking, &mut meets)?;
                let position = asking.parameter().position;
                match argument(check, asking.parameter())?.into() {
                    Answer::Given(part) => {
                        given_beside(&mut check.tokens(), position, &part)?;
                        asking.answer(&mut check.tokens().typing(), part)?
                    }
                    Answer::Last(node) => {
                        searched_at.get_or_insert(node);
                        let (next, variable) = asking.answer_last(&mut check.tokens().typing())?;
                        crate::call::stands_for(check.tokens().asking, position, variable);
                        next
                    }
                }
            }
            CallStep::OthersWalked(walked) => {
                if let Some(node) = searched_at {
                    let search_call = check.tokens().tokens.search_above().call;
                    search_call(&mut check.tokens(), node)?;
                }
                walked.go_on(&mut check.tokens().typing())?
            }
            CallStep::AsksAgain(asking) => match argument(check, asking.parameter())?.into() {
                Answer::Given(part) => {
                    given_beside(&mut check.tokens(), asking.parameter().position, &part)?;
                    asking.answer(&mut check.tokens().typing(), part)?
                }
                Answer::Last(_) => return Err(luminus_rules::Wrong::malformed().into()),
            },
            CallStep::Waits(waiting) => {
                luminus_checker_asking::unify::went_on(&mut check.asking(), *waiting)?
            }
            CallStep::Typed(typed) => return Ok(typed),
        }
    }
}

/// Where the binder asked has an entry written or is given last, the
/// result met with the type expected (`meeting`): where it reaches no
/// binder with an entry written, with an unknown made for each binder
/// left out that it reaches, which the call in work keeps for the
/// binder's turn (`called.rs`, `left_out`); where it reaches one, only
/// once the call is typed. The meeting is all or none: where the two do
/// not fit as they stand, nothing of it stays, and the call meets the
/// type expected once it is typed. Where they fit, a binder given last
/// that the result reaches is given in its turn, the unknown the meeting
/// fixed, so the search for the tokens the call gives last reads it
/// (`language/syntax.md`, Application, What is left out: a binder is
/// found by unification with the arguments, the found tokens and the
/// type expected). None is left to meet once it is.
fn result_met(
    check: &mut Tokens<'_, '_>,
    asking: &luminus_rules::InAttempt<luminus_rules::Asking>,
    meets: &mut Option<(Node, Vec<bool>, Value)>,
) -> Stopping<()> {
    let position = asking.parameter().position;
    let Some((call, written, expected)) = meets else {
        return Ok(());
    };
    if !written.get(position).copied().unwrap_or(false) && !crate::call::goes_last(check, position)
    {
        return Ok(());
    }
    let (call, expected) = (*call, *expected);
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        let ahead = asking.result_before(&mut check.typing(), written)?;
        let Some(luminus_rules::Ahead::Result { result, made }) = ahead else {
            return Ok(luminus_checker_state::checker::Tried::GivenUp(false));
        };
        Ok(
            match crate::call::proof_casts::solved_beside(check, result, expected)? {
                true => luminus_checker_state::checker::Tried::Kept(made),
                false => luminus_checker_state::checker::Tried::GivenUp(true),
            },
        )
    })?;
    *meets = None;
    // The result was met where it reaches no binder with an entry
    // written, whether what the meeting fixed stays or not.
    let met = match &tried {
        luminus_checker_state::checker::Tried::Kept(_) => true,
        luminus_checker_state::checker::Tried::GivenUp(met) => *met,
    };
    if met {
        let met = luminus_checker_state::events::Event::ResultMet;
        luminus_checker_state::checker::happened(check.checker, call, met);
    }
    if let luminus_checker_state::checker::Tried::Kept(made) = tried {
        let last: Vec<usize> = made
            .iter()
            .map(|&(at, _)| at)
            .filter(|&at| crate::call::goes_last(check, at))
            .collect();
        crate::call::made_ahead(check.tokens, made);
        crate::call::given_in_turn(check.tokens, last);
    }
    Ok(())
}

/// A binder whose unknown was made ahead of its turn, given another part
/// in its turn (a `_` written, the type its entries meet in, a fuel): the
/// unknown is that part, solved where the two convert. Where they do not,
/// the call's type differs from the type it met, which its caller says
/// once it is typed. O(1) where the part is the unknown.
fn given_beside(check: &mut Tokens<'_, '_>, position: usize, part: &Typed) -> Stopping<()> {
    let Some(made) = crate::call::ahead_of(check.tokens, position) else {
        return Ok(());
    };
    let part = check.typing().value(part)?;
    if part != made.value() {
        luminus_checker_asking::unify::converted(&mut check.asking(), made.value(), part)?;
    }
    Ok(())
}

/// The part as the rule, the array or the cast gives it at the type
/// expected (`checked`).
fn met(
    check: &mut Tokens<'_, '_>,
    node: Node,
    typed: Typed,
    expected: Expected,
) -> Stopping<Typed> {
    let found = typed.type_();
    let wanted = expected.type_();
    let typed = match by_rule(check, typed, expected)? {
        Ok(checked) => return Ok(checked),
        Err(luminus_rules::Mismatched(typed, _)) => typed,
    };
    let typed = match cells_where_array(check, node, typed, expected)? {
        Ok(sized) => return Ok(sized),
        Err(typed) => typed,
    };
    // An address of a cell of a some-type where one of its value is.
    let typed = match crate::call::checked::viewed(check, node, typed, expected)? {
        Ok(viewed) => return Ok(viewed),
        Err(typed) => typed,
    };
    // Two types that differ: one function at arguments proved equal is
    // a cast, and any other pair the mismatch.
    let sorts = (
        check.checker.rules.converting().settled_head(found)?,
        check.checker.rules.converting().settled_head(wanted)?,
    );
    if !(sorts.0.sort_parts().is_some() && sorts.1.sort_parts().is_some())
        && let Some(cast) = cast_where_equal(check, node, typed, wanted)?.answer()
    {
        return Ok(cast);
    }
    if let Some(message) = conversion_named(&mut check.checker.rules, found, wanted) {
        return Err(check.checker.error_found_by(
            Code::TypeMismatch,
            "values.md#literals",
            at_node(node),
            Message::new(message),
        ));
    }
    // The comparison says where the two differ.
    fits(&mut check.asking(), found, wanted, at_node(node))?;
    Err(luminus_checker_report::blame::mismatch(
        check.checker,
        found,
        wanted,
        at_node(node),
    ))
}

/// What is said where a number of the integers stands where a part or a
/// rational is expected: no number becomes one but by its conversion
/// (`language/values.md`, Literals, Parts).
fn conversion_named(
    check: &mut luminus_rules::Check<'_>,
    found: Value,
    expected: Value,
) -> Option<&'static str> {
    let (Ok(found), Ok(expected)) = (
        check.converting().numeric(found),
        check.converting().numeric(expected),
    ) else {
        return None;
    };
    match (found, expected) {
        (luminus_rules::Numeric::Natural, luminus_rules::Numeric::Part) => Some(
            "a `Natural` is no part: the part of `n` above zero is `part(n)`, as in `part(n) / part(m)`",
        ),
        (
            luminus_rules::Numeric::Natural | luminus_rules::Numeric::Integer,
            luminus_rules::Numeric::Rational,
        ) => Some(
            "a number of the integers is no rational: the rational of `a` is `rational(a)`, as in `rational(a) / rational(b)`",
        ),
        _ => None,
    }
}

/// The element of a list type, as a list of cells reads it: a `Content`,
/// or another type.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Element {
    Cell,
    Value,
}

/// The element of `list` where it is a `List`, or none; the unknown its
/// reading waits on where the head of the list or of the element is not
/// known yet. The one reader of an element here, so no reading of one
/// lets a wait out of the meeting. O(the weak heads).
fn element(check: &mut Tokens<'_, '_>, list: Value) -> Stopping<AnswerOrWait<Option<Element>>> {
    let applied = match check
        .checker
        .rules
        .converting()
        .known_applied(list)
        .keeping()?
    {
        AnswerOrWait::Answer(applied) => applied,
        AnswerOrWait::Waits(on) => return Ok(AnswerOrWait::Waits(on)),
    };
    let Some((Known::List, arguments)) = applied else {
        return Ok(AnswerOrWait::Answer(None));
    };
    let Some(&element) = arguments.last() else {
        return Ok(AnswerOrWait::Answer(None));
    };
    Ok(
        match check
            .checker
            .rules
            .converting()
            .known_applied(element)
            .keeping()?
        {
            AnswerOrWait::Answer(Some((Known::Content, _))) => {
                AnswerOrWait::Answer(Some(Element::Cell))
            }
            AnswerOrWait::Answer(_) => AnswerOrWait::Answer(Some(Element::Value)),
            AnswerOrWait::Waits(on) => AnswerOrWait::Waits(on),
        },
    )
}

/// A list of cells where an array is expected: the list seen as the
/// array, its length owed. The part back where the type expected is no
/// array, or the part no list of its cells.
///
/// A `List(T)` of values where cells are expected, a `List(Content(T))`
/// or an array, is `contents(items)`, the list of its full cells
/// (`language/memory.md`, Arrays), which decided equality and
/// unification invert. Which of the two a list is reads its element:
/// where that is not known yet, the meeting waits on it, kept with the
/// part until it is known (`waiting.rs`, `TokensStep::Cells`;
/// `language/syntax.md`, Unification).
fn cells_where_array(
    check: &mut Tokens<'_, '_>,
    node: Node,
    typed: Typed,
    asked: Expected,
) -> Stopping<Result<Typed, Typed>> {
    let expected = asked.type_();
    let found = match element(check, typed.type_())? {
        AnswerOrWait::Answer(None) => return Ok(Err(typed)),
        AnswerOrWait::Answer(Some(element)) => AnswerOrWait::Answer(element),
        AnswerOrWait::Waits(on) => AnswerOrWait::Waits(on),
    };
    let array = array_type(&mut check.asking().checker.rules, expected)?;
    let cells_expected = array.is_some()
        || match element(check, expected)? {
            AnswerOrWait::Answer(element) => element == Some(Element::Cell),
            AnswerOrWait::Waits(on) => return cells_wait(check, node, typed, asked, on),
        };
    let typed = match found {
        AnswerOrWait::Waits(on) if cells_expected => {
            return cells_wait(check, node, typed, asked, on);
        }
        AnswerOrWait::Answer(Element::Value) if cells_expected => contents_of(check, node, typed)?,
        AnswerOrWait::Answer(_) | AnswerOrWait::Waits(_) => typed,
    };
    let Some(array) = array else {
        return Ok(match crate::call::checked::by_rule(check, typed, asked)? {
            Ok(checked) => Ok(checked),
            Err(luminus_rules::Mismatched(typed, _)) => Err(typed),
        });
    };
    // The rule of `Sized` asks that the array fit the list's type.
    sized(check, node, typed, array).map(Ok)
}

/// The meeting of a list with cells kept until `on` is known, with the
/// part: it is met with its type again then (`waiting.rs`,
/// `TokensStep::Cells`).
fn cells_wait(
    check: &mut Tokens<'_, '_>,
    node: Node,
    value: Typed,
    expected: Expected,
    on: Unknown,
) -> Stopping<Result<Typed, Typed>> {
    let step = crate::waits::waiting::TokensStep::Cells {
        node,
        value,
        expected,
    };
    crate::waits::waiting::postpone(check, step, Some(expected), on, at_node(node)).map(Ok)
}

/// `contents(items)`: a list of values as the list of their full cells.
fn contents_of(check: &mut Tokens<'_, '_>, node: Node, items: Typed) -> Stopping<Typed> {
    let contents = check.checker.needed(
        Role::Contents,
        at_node(node),
        "a list of values where a list of cells is expected",
    )?;
    let head = luminus_checker_asking::library::mentioned(check.asking().checker, contents)?;
    let subject = check.checker.rules.counting().subject();
    let at = at_node(node);
    let mut items = Some(items);
    crate::call::checked::called(check, head, &subject, 2, |check, parameter| {
        match (parameter.position, items.take()) {
            (1, Some(items)) => Ok::<_, Stop>(items),
            (_, kept) => {
                items = kept;
                let asked = parameter.expected;
                Ok(unknown_at(check.checker(), asked, at, Purpose::Hole)?.1)
            }
        }
    })
}

/// A list of cells, walked, seen as the array `array`: the rules'
/// `Sized`, its length a hole decided at the end of the statement.
pub fn sized(
    check: &mut Tokens<'_, '_>,
    node: Node,
    cells: Typed,
    array: ArrayType,
) -> Stopping<Typed> {
    let array_length = check.checker.needed(
        Role::ArrayLength,
        at_node(node),
        "a list of cells where an array is expected",
    )?;
    let at = at_node(node);
    let mut cells = Some(cells);
    let step = check.typing().sized(Fresh::NEW);
    luminus_checker_asking::parts::driven(check, step, |check, part, expected| match part {
        SizedPart::Type => Ok(check.checker.rules.writing().written_typed(array.type_)?),
        SizedPart::Statement => {
            luminus_checker_asking::library::mentioned(check.asking().checker, array_length)
        }
        SizedPart::Cells => Ok(cells.take().ok_or(luminus_rules::Wrong::malformed())?),
        SizedPart::Length => {
            let asked = luminus_checker_asking::parts::asked(expected)?;
            Ok(unknown_at(check.checker(), asked, at, Purpose::Hole)?.1)
        }
    })
}

/// An address of a cell of a some-type `S` found where an address of
/// another type is expected: the address viewed at values of the
/// binders `S` leaves out (`language/memory.md`, Views), each an unknown
/// the type expected fixes, or else the content of the access at the
/// address, where it is full. Where one is not fixed yet, the view waits on
/// it (`waiting.rs`, `TokensStep::View`). An address grants nothing: a request at
/// the view takes the access to the cell there (`viewed.rs`). The part given back where the address is
/// of no some-type, or the type expected is no address, or one of a
/// some-type, or one of another former than the value's, or where the
/// two do not unify. O(the binders of `S`).
// tidy(decides unify_fit): the values of a view found from the type asked before the rule states
// it, a fit whose refusal gives the part back to the mismatch it was; then from the values a full
// content of the access at the address packs, a fit whose refusal leaves the view at the values the
// type fixed
fn viewed(
    check: &mut Tokens<'_, '_>,
    node: Node,
    walked: Typed,
    expected: Expected,
) -> Stopping<Result<Typed, Typed>> {
    let (Some(some), Some(wanted)) = (
        check.typing().pointed(walked.type_())?,
        check.typing().pointed(expected.type_())?,
    ) else {
        return Ok(Err(walked));
    };
    let Some(count) = fields(check.checker(), some)? else {
        return Ok(Err(walked));
    };
    // Viewed only where the value's former is the one asked.
    let Some(value) = check.typing().some_value(some)? else {
        return Ok(Err(walked));
    };
    if fields(check.checker(), wanted)?.is_some()
        || !same_former(&mut check.asking(), value, wanted)?
    {
        return Ok(Err(walked));
    }
    // The values, each an unknown of its binder's type, which the type
    // asked fixes.
    let mut values: Vec<Value> = Vec::with_capacity(count - 1);
    for _ in 1..count {
        let binder = check.typing().view_binder(some, &values)?;
        let asked = check.typing().as_type(binder)?;
        let value = luminus_rules::Typing::aside(check, |check| {
            let (_, typed) = unknown_at(check.checker(), asked, at_node(node), Purpose::Made)?;
            let value = check.typing().value(&typed)?;
            check.typing().given_up(typed);
            Ok::<_, Stop>(value)
        })?;
        values.push(value);
    }
    let value_type = check.typing().view_binder(some, &values)?;
    if luminus_checker_asking::unify::fit(&mut check.asking(), value_type, wanted)
        .refused_as_none()?
        .is_none()
    {
        return Ok(Err(walked));
    }
    // Where the access in scope at the address states `.Initialized(v)`,
    // the address is also a `Pointer` of the full type at the values `v`
    // packs (`language/syntax.md`, Some value of a type): each value is
    // fitted to the one `v` packs at its place, which the move of a full
    // cell to its view asks (`luminus_rules_typing`, `views.rs`). A value
    // the type asked left open is solved so; one it fixed otherwise is
    // refused, and the view stands at it, where no access is.
    let address = check.typing().value(&walked)?;
    if let Some(content) = crate::search::address::held_at(check, node, address)?
        && let Some(Some(packed)) = luminus_checker_asking::heads::content_value(
            &mut check.asking(),
            luminus_checker_asking::shapes::Stands::WhereTheStepStands,
            content,
        )?
    {
        for (position, &value) in values.iter().enumerate() {
            let given = check.typing().field_of(packed, position as u32)?;
            luminus_checker_asking::unify::fit(&mut check.asking(), given, value)
                .refused_as_none()?;
        }
    }
    view_at(check, node, walked, expected, values).map(Ok)
}

/// The view of the address `walked` at `values`, once each is known:
/// where one is still an unknown, the view waits on it.
// tidy(decides shape): waits on an unknown value a view is asked at
pub(crate) fn view_at(
    check: &mut Tokens<'_, '_>,
    node: Node,
    walked: Typed,
    expected: Expected,
    values: Vec<Value>,
) -> Stopping<Typed> {
    for &value in &values {
        let value = check.checker.rules.converting().read_through(value)?;
        if let Some((unknown, _)) = check.typing().shape(value)?.0.unknown() {
            let step = crate::waits::waiting::TokensStep::View {
                node,
                value: walked,
                expected,
                values,
            };
            return crate::waits::waiting::postpone(
                check,
                step,
                Some(expected),
                unknown,
                at_node(node),
            );
        }
    }
    let Some(some) = check.typing().pointed(walked.type_())? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let value_type = check.typing().view_binder(some, &values)?;
    // `check.pointed` read the walked type as a `Pointer`.
    let pointer = check.checker.members.proved(
        luminus_names::role_table::Role::Pointer,
        luminus_names::role_table::Role::Pointer,
    )?;
    let pointer =
        luminus_checker_asking::library::applied(&mut check.asking(), pointer, &[value_type])?;
    let step = check.typing().view(Fresh::NEW, walked, values.len())?;
    let typed = luminus_checker_asking::parts::driven(check, step, |check, part, _| match part {
        luminus_rules::ViewPart::Value(position) => {
            let value = *values
                .get(position)
                .ok_or(luminus_rules::Wrong::malformed())?;
            Ok(check.checker.rules.writing().written_typed(value)?)
        }
        luminus_rules::ViewPart::Type => {
            Ok(check.checker.rules.writing().written_typed(pointer)?)
        }
    })?;
    checked(check, node, typed, expected)
}

/// Whether two types are of one former at their weak heads.
fn same_former(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    one: Value,
    other: Value,
) -> Stopping<bool> {
    Ok(
        match (
            luminus_checker_asking::shapes::called(
                check,
                luminus_checker_asking::shapes::Stands::WhereTheStepStands,
                one,
            )?,
            luminus_checker_asking::shapes::called(
                check,
                luminus_checker_asking::shapes::Stands::WhereTheStepStands,
                other,
            )?,
        ) {
            (Some((one, _)), Some((other, _))) => {
                luminus_checker_asking::shapes::same_member(&one, &other)
            }
            _ => false,
        },
    )
}

/// What the checker answers for a binder the rule of a call asks:
/// its part, or that it gives it last, with the node the search for it
/// is blamed at.
pub enum Answer {
    Given(Typed),
    Last(Node),
}

impl From<Typed> for Answer {
    fn from(typed: Typed) -> Self {
        Self::Given(typed)
    }
}

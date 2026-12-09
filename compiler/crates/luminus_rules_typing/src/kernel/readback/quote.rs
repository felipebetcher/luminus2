//! Quote: a value written back as a term.
//!
//! A value is read one level at a time (`luminus_rules::Shape`) and each
//! level written with the builder. A function and a function type are
//! read under new variables for their binders. A definition is left as
//! written, a mention and its arguments, and opened only where a variable
//! out of scope stands under it, which opening may compute away
//! (smalltt, `README.md`: a solution is quoted with no definition
//! unfolded; Lean's `checkAssignment` opens a call the same way where a
//! variable out of scope stands under it). A neutral found not written,
//! opened as far as it opens, escapes at once where the quote meets it
//! again, so each is opened once; and the definitions opened one inside
//! another are bounded (`Limits::unfoldings`), since one that recurses
//! on what stays in the scope keeps the variable at every opening, and
//! past the bound the quote is refused (`Wrong::Bound`, `Budget::Unfoldings`). A mention keeps the site its value stands at: the site as
//! written for a mention of the block in work, and for a mention read
//! inside another block the path of that reading and the site; none
//! where the reading stands under a mention with no site, which is of a
//! block with no level. A sort keeps its level the same way, and a sort
//! at a `max` is written at a site at least as high as each of its
//! levels (`Converting::sort_written`), so a term written back asks of
//! its levels what was asked of the value and is not typed again for
//! them.
//!
//! A binding in scope is written as its name, and one out of scope as its
//! value. A term closed over its locals (`quote_closed`, the goal of a
//! decided term) writes a call judged where its locals stand, of `held`
//! or a look, as a binder of its own, which the term is applied to at its
//! site: a call is found again by the number of its shape
//! (`LiftedProofs`). The body of a function, a motive and a branch that are a
//! sequence are read statement by statement and written as a sequence, in
//! a loop, so that a name bound there is written once and mentioned, never
//! replaced by its value at each mention: the quote of a sequence costs
//! its statements.
//!
//! A value is written as the term that was checked. A case was typed with
//! its scrutinee where the term has it, and where that is a variable the
//! rule refined it in each arm, which an arm may lean on by conversion.
//! Where a computation has since given that variable a value that waits,
//! the case is written over a variable again: its sequence from the case
//! on, a `match` alone or the rest of a block, as the function of the
//! variable at the motive called on the value (`case_over_variable`); its
//! environment is copied down to that variable, which costs the values of
//! the frames copied.
//!
//! A variable is written by the level of its binder, which the scope
//! keeps. Where the term is for the solution of an unknown, the builder
//! stands at the depth of the unknown's scope and each variable is checked
//! against that scope in O(1) (`luminus_checker_state`, `checker.rs`).
//!
//! A cast of a field of the row of an `Equal` says where its proof comes
//! from, and is written with the proof: `ap` of a family the quote writes,
//! the field's type as a function of the tuple of the fields before it,
//! along the tuple of their equalities (`cast_of_row`). No rule made that
//! term, so the quote asks of the family it wrote the premises of `ap`
//! and of `cast`.
//!
//! A value written where the rules infer, as what an elimination takes
//! apart, is of the class of a term that infers (`luminus_terms`,
//! `inferable.rs`): a local written as its value that only checks, and the
//! family of an `ap` that is a function, are bound with their types, and
//! anything else that only checks there is refused (`of_class`).
//!
//! Time: O(the size of the value as a tree), and for each variable and
//! each unknown O(1); for each call of a term closed over its locals,
//! whether it is judged at its site, O(1) beside the declared type of its
//! callee, and for each such call what it names and its shape; the class of a term written where the rules infer,
//! O(the statements down the results of its sequences); a case written
//! over its variable again adds the values of the frames copied, and a
//! neutral opened to leave a scope what it opens to, once; the cast of a
//! field of a row, the fields before it.
//! Space: the term, and the neutrals that escaped.

use crate::kernel::entries::OpenEntriesForRules;
use crate::kernel::readback::shape::ShapeForRules;
use crate::kernel::readback::shape::ShapeReads;
use crate::kernel::reads::TypingReads;
use crate::kernel::types::TypesForRules;
use luminus_rules_block_in_work::layer::HoldsWork;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::EqualityForRules;
use luminus_rules_conversion::rules_only::KnownForRules;
use luminus_rules_conversion::rules_only::LevelForRules;
use luminus_rules_conversion::rules_only::NumberLayersForRules;
use luminus_rules_conversion::rules_only::QuestionsForRules;
use luminus_rules_conversion::rules_only::SitesForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_conversion::rules_only::TypeOfWaitingForRules;
use luminus_rules_use_count::layer::HoldsCounting;
use luminus_rules_use_count::rules_only::LogForRules;
use luminus_terms::{
    ArmsBound, Binder, BinderLevel, Bound, Branch, CaseBound, ConstructorNumber, Default,
    Inferable, JoinEnds, Kind, Primitive, Read as _, RestBound, Site, TakeBound, Target as Mention,
    Term, TermBuilder, Unknown, WrittenPrimitive,
};
use luminus_values::value::ValueForm;
use std::collections::BTreeMap;

use crate::kernel::layer::Typing;
use crate::kernel::readback::shape::{
    Arms, ArmsShape, Body, BodyShape, DefaultShape, EliminationShape, HeadShape, JoinShape,
    ListShape, LiteralShape, Mentioned, SequenceReader, Shape, StatementShape,
};
use crate::value::{Arguments, Environment, Instance, Local, Neutral, Seen, Value};
use luminus_rules_block_in_work::layer::Nesting;
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_structures::{Map, Set};

/// Where the term of a quote stands.
#[derive(Clone, Copy)]
pub enum Target {
    /// In the scope as it is now.
    Here,
    /// In the scope of an unknown, as its solution.
    ScopeOf(Unknown),
}

/// What a solution does with an unknown of a deeper scope than the one
/// it solves.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Restricts {
    /// It is solved to a new unknown of the scope solved, which the
    /// solution holds (`Quote::restrict`).
    Deeper,
    /// It escapes: the unknown solved is one whose solution may hold no
    /// unknown made after it, as a part of a loop's head
    /// (`luminus_checker_asking`, `heads.rs`).
    Nothing,
}

/// Why a value is not written in a scope.
#[derive(Clone, Copy, Debug)]
pub enum Escape {
    /// It mentions a variable that is not in the scope.
    OutOfScope,
    /// It mentions the unknown it would solve.
    Occurs,
    /// It holds an unknown that is not read in its own scope, or whose
    /// scope is another: it is written once that unknown is solved.
    Waits(Unknown),
    /// It is written, and is of another type than the unknown's: the
    /// pair that offered it met the unknown where a value of its type
    /// stands at another, as an array at the list of its cells
    /// (`luminus_rules_conversion`, `array_as_cells`), so the two sides of the
    /// pair are of two types and it solves nothing. Only the gift of a
    /// solution says it (`luminus_rules_writer`, `writes.rs`, `give_written`).
    OtherType,
    Wrong(Wrong),
}

impl From<Wrong> for Escape {
    fn from(wrong: Wrong) -> Self {
        Self::Wrong(wrong)
    }
}

impl From<luminus_values::limits::Wrong> for Escape {
    fn from(wrong: luminus_values::limits::Wrong) -> Self {
        Self::Wrong(wrong.into())
    }
}

/// A writing that escaped, as a rule answers it: the unknown it waits
/// on, or why it is refused. The one meaning of an escape: the rule of a
/// solution (`luminus_rules_writer`, `writes.rs`) and the checker (`Stop`) both
/// read it here.
impl From<Escape> for Refusal {
    fn from(escape: Escape) -> Self {
        match escape {
            Escape::Waits(on) => Self::Stuck(on),
            Escape::Wrong(wrong) => wrong.into(),
            // A value a proposer gives at another type than the unknown's.
            Escape::OtherType => Wrong::Given(luminus_rules_block_in_work::run::Given::Type).into(),
            Escape::OutOfScope | Escape::Occurs => Wrong::malformed().into(),
        }
    }
}

impl From<Refusal> for Escape {
    fn from(refusal: Refusal) -> Self {
        match refusal {
            Refusal::Stuck(unknown) => Self::Waits(unknown),
            Refusal::Wrong(wrong) | Refusal::Differs(wrong, _) => Self::Wrong(wrong),
        }
    }
}

/// What the binders written are those of.
#[derive(Clone, Copy)]
enum Binders {
    FunctionType,
    Function,
    TupleType,
}

/// How the solution of an unknown is read where its unknown stood in
/// another environment than that of its scope: the inverse of the values
/// that differ, each a variable met once (`unify.rs`).
#[derive(Clone, Default)]
pub struct Renaming {
    /// Each variable of the environment read, with the level of the
    /// binder it stands for.
    pub naming: Vec<(Local, BinderLevel)>,
    /// The variables of the scope that those binders hold at home: the
    /// solution does not mention them, since it would read them as the
    /// others.
    pub hidden: Vec<Local>,
    /// The environment read; none for that of the scope.
    pub read: Option<Environment>,
}

struct Quote {
    target: Target,
    hidden: Vec<Local>,
    read: Option<Environment>,
    /// The locals the quote was given names for, then the variables of the
    /// binders the quote opened, with their levels.
    bound: Vec<(Local, BinderLevel)>,
    /// How many of `bound` the quote was given.
    naming: usize,
    /// Those of them the term mentions.
    named: Vec<Local>,
    /// A value that waits, and the level of the binder each value that
    /// converts with it is written as: the scrutinee of a `match`, in
    /// its motive.
    abstracted: Option<(Value, BinderLevel)>,
    /// Whether a value was written as that binder.
    occurred: bool,
    /// Values written as a weak head of theirs: those a proof by cases
    /// read so on its way to the scrutinee abstracted, each with the weak
    /// head it read, so that the scrutinee is written where it was found
    /// (`quote_abstracting`).
    // tidy(table): no answer: the values one quote wrote as a weak head of theirs, with that head
    through: Map<Value, Value>,
    /// Whether a local with a value that is not bound is written as its
    /// value where it is mentioned: a term closed over its locals
    /// (`quote_closed`).
    defines: bool,
    /// Whether the builder already stands in the scope of the unknown the
    /// target names, under binders of `naming`: the term is written
    /// there, with no detaching (`quote_within`).
    in_place: bool,
    /// The neutrals found not to be written in the scope, opened as far
    /// as they open: what the quote meets again of them escapes at once.
    // tidy(table): an answer read again: the neutrals one quote found not written in its scope,
    // opened as far as they open, read in the one scope the quote writes in
    escaped: Set<Value>,
    /// How many definitions stand opened one inside another.
    unfolding: u32,
    /// Whether an unknown of a deeper scope than the one solved is
    /// written as a new unknown of that scope (`restrict`), or escapes.
    restricts: Restricts,
    /// Whether the term is for a message, where every neutral that
    /// computes to a value form is written as that form
    /// (`quote_settled`).
    settled: bool,
    /// The calls judged where their locals stand that a term closed over
    /// its locals writes as binders of its own (`quote_closed`).
    lifted: Option<LiftedProofs>,
    /// How many bodies of functions that run stand around what is being
    /// written: a call there is code of that function, which runs where
    /// it is called, and no look.
    running: u32,
    /// Whether each mention and each sort is written with no site: the
    /// key of a copy, whose code does not read universe levels
    /// (`quote_over_variables`).
    unsited: bool,
}

/// The calls a decided goal writes as binders of its own, each judged
/// where its locals stand (`Typing::judged_at_its_site`): a goal is
/// closed, and it reads each local as at its site (`language/memory.md`,
/// Arrays: "a local of a hole, as it was at the site"), so a call that
/// asks how its site holds a local is judged there, where the goal is
/// applied to it. Each is kept by the number of its shape, so a call made
/// again is the one call (`luminus_values`, `shape.rs`): those given a
/// binder, at its level, and those met with none yet, which the writer
/// gives one before it writes again what met them.
#[derive(Default)]
pub struct LiftedProofs {
    // tidy(table): no answer: the number of the shape of each call a term lifts to a binder
    shapes: luminus_values::shape::Shapes,
    bound: Vec<(u32, BinderLevel)>,
    met: Vec<(u32, Value)>,
}

impl LiftedProofs {
    /// The calls met with no binder since this was last asked, each once,
    /// the first met first.
    pub fn take_met(&mut self) -> Vec<(u32, Value)> {
        std::mem::take(&mut self.met)
    }

    /// A call met is written from now on as the binder at `level`.
    pub fn bind(&mut self, number: u32, level: BinderLevel) {
        self.bound.push((number, level));
    }

    /// Whether a call met has its binder already.
    #[must_use]
    pub fn is_bound(&self, number: u32) -> bool {
        self.bound.iter().any(|&(bound, _)| bound == number)
    }
}

/// Writes a value as a term of a scope.
pub fn quote<'s>(check: &mut Typing<'_, 's>, value: Value, target: Target) -> Result<Term, Escape> {
    quote_naming(check, value, target, &[], &mut Vec::new())
}

/// Writes a value as a term of a scope for a message: as `quote`, and
/// every neutral that computes to a value form written as that form, so
/// that what a message names of a value is the same whatever an earlier
/// step opened. A message is no answer: it is written within steps of its
/// own, which the check gets back, and a function the rules compute in
/// binary is computed so whatever the tuning (`Shortcuts::computing`), so
/// that it says the same wherever it is made and in every tuning, and
/// spends nothing an answer reads. O(the value as a term, and a weak head
/// of each neutral).
///
/// # Errors
///
/// What writing the value refuses.
pub fn quote_settled<'s>(
    check: &mut Typing<'_, 's>,
    value: Value,
    target: Target,
) -> Result<Term, Escape> {
    let mut state = Quote {
        target,
        hidden: Vec::new(),
        read: None,
        bound: Vec::new(),
        naming: 0,
        named: Vec::new(),
        abstracted: None,
        occurred: false,
        defines: false,
        in_place: false,
        escaped: Set::default(),
        through: Map::default(),
        unfolding: 0,
        restricts: Restricts::Deeper,
        settled: true,
        lifted: None,
        running: 0,
        unsited: false,
    };
    let computing = check
        .machine
        .take(luminus_values::limits::Shortcut::Computing, true);
    let written = check.steps_aside(|check| state.write(check, value));
    check
        .machine
        .take(luminus_values::limits::Shortcut::Computing, computing);
    written
}

/// Writes a value as a term of a scope, where each of the locals of
/// `naming` is written as the binder at the level beside it: a local that
/// a field of a tuple type being written stands for. `named` is told each
/// such local the term mentions.
pub fn quote_naming<'s>(
    check: &mut Typing<'_, 's>,
    value: Value,
    target: Target,
    naming: &[(Local, BinderLevel)],
    named: &mut Vec<Local>,
) -> Result<Term, Escape> {
    let mut state = Quote {
        target,
        hidden: Vec::new(),
        read: None,
        bound: naming.to_vec(),
        naming: naming.len(),
        named: Vec::new(),
        abstracted: None,
        occurred: false,
        defines: false,
        in_place: false,
        escaped: Set::default(),
        through: Map::default(),
        unfolding: 0,
        restricts: Restricts::Deeper,
        settled: false,
        lifted: None,
        running: 0,
        unsited: false,
    };
    let term = state.write(check, value);
    named.append(&mut state.named);
    term
}

/// Writes a value as a term of the scope of an unknown, where the builder
/// already stands in that scope under the binders of `naming`, each local
/// of which is written as the binder at the level beside it: a proof
/// written as the solution of the unknown (`proof.rs`). Every other local
/// is checked against the unknown's scope.
pub fn quote_within<'s>(
    check: &mut Typing<'_, 's>,
    value: Value,
    unknown: Unknown,
    naming: &[(Local, BinderLevel)],
) -> Result<Term, Escape> {
    Quote {
        target: Target::ScopeOf(unknown),
        hidden: Vec::new(),
        read: None,
        bound: naming.to_vec(),
        naming: naming.len(),
        named: Vec::new(),
        abstracted: None,
        occurred: false,
        defines: false,
        in_place: true,
        escaped: Set::default(),
        through: Map::default(),
        unfolding: 0,
        restricts: Restricts::Deeper,
        settled: false,
        lifted: None,
        running: 0,
        unsited: false,
    }
    .write(check, value)
}

/// Writes a value as a term closed over the locals of `naming`, each
/// written as the binder at the level beside it: every other local it
/// mentions has a value, and is written where it is mentioned as that
/// value, so that whoever reads the term reads the local as at its site
/// (`language/proofs.md`, The `decided` term). A call judged where its
/// locals stand is written as the binder `lifted` gives it, or, where it has none yet, as it is and met
/// there, and the writer gives it one before it writes the value again.
/// O(the value, and the values of the locals with a value at each
/// mention).
pub fn quote_closed<'s>(
    check: &mut Typing<'_, 's>,
    value: Value,
    naming: &[(Local, BinderLevel)],
    lifted: &mut LiftedProofs,
) -> Result<Term, Escape> {
    let mut quote = Quote {
        target: Target::Here,
        hidden: Vec::new(),
        read: None,
        bound: naming.to_vec(),
        naming: naming.len(),
        named: Vec::new(),
        abstracted: None,
        occurred: false,
        defines: true,
        in_place: false,
        escaped: Set::default(),
        through: Map::default(),
        unfolding: 0,
        restricts: Restricts::Deeper,
        settled: false,
        lifted: Some(std::mem::take(lifted)),
        running: 0,
        unsited: false,
    };
    let written = quote.write(check, value);
    if let Some(back) = quote.lifted {
        *lifted = back;
    }
    written
}

/// Writes a value as the solution of an unknown that stood in another
/// environment than that of its scope, by the renaming that inverts it.
pub fn quote_renamed<'s>(
    check: &mut Typing<'_, 's>,
    value: Value,
    unknown: Unknown,
    renaming: Renaming,
) -> Result<Term, Escape> {
    let naming = renaming.naming.len();
    Quote {
        target: Target::ScopeOf(unknown),
        hidden: renaming.hidden,
        read: renaming.read,
        bound: renaming.naming,
        naming,
        named: Vec::new(),
        abstracted: None,
        occurred: false,
        defines: false,
        in_place: false,
        escaped: Set::default(),
        through: Map::default(),
        unfolding: 0,
        restricts: Restricts::Deeper,
        settled: false,
        lifted: None,
        running: 0,
        unsited: false,
    }
    .write(check, value)
}

/// Writes a value as a function of the variables of `spine`, in the scope
/// of `unknown`, whose type is the function type `type_` of as many
/// binders: each variable is written as the binder at its place, so the
/// unknown applied to the variables is the value (Miller's pattern rule:
/// an unknown applied to distinct variables out of its scope). A variable
/// of the scope, or the unknown itself, escapes as it does in any
/// solution. O(the binders and the value as a term).
///
/// # Errors
///
/// What writing the value refuses, and `OutOfScope` where the function
/// type has another number of binders.
pub fn quote_over_spine<'s>(
    check: &mut Typing<'_, 's>,
    value: Value,
    unknown: Unknown,
    type_: Value,
    spine: &[Local],
    restricts: Restricts,
) -> Result<Term, Escape> {
    let mut state = Quote {
        target: Target::ScopeOf(unknown),
        hidden: Vec::new(),
        read: None,
        bound: Vec::new(),
        naming: 0,
        named: Vec::new(),
        abstracted: None,
        occurred: false,
        defines: false,
        in_place: false,
        escaped: Set::default(),
        through: Map::default(),
        unfolding: 0,
        restricts,
        settled: false,
        lifted: None,
        running: 0,
        unsited: false,
    };
    let builder = Quote::builder(check);
    let depth = builder.unknown_depth(unknown);
    let detached = builder.detach(depth);
    let term = state.over_spine(check, value, type_, spine);
    let builder = Quote::builder(check);
    if term.is_err() {
        builder.abandon(depth);
    }
    builder.attach(detached);
    term
}

/// A local a function type is written over (`quote_over_locals`): the
/// binder that stands for it has no name, the mark and whether it is a
/// key.
#[derive(Clone, Copy)]
pub struct ClosedBinder {
    pub local: Local,
    pub mark: Option<luminus_terms::Class>,
    pub constant: bool,
}

/// Writes a function type in the scope as it is now, with a binder
/// before its own for each local of `closed`, in order, and each of those
/// locals written as its binder: in the type of each binder after it,
/// and in the binders and the result of the function type. It is lambda
/// lifting for a signature: the type of a function read where it is
/// written, as the type of a member of its own over the locals it closes
/// over. O(the locals, their types and the function type as terms).
///
/// # Errors
///
/// What writing the type refuses: a local out of the scope that is not
/// among `closed`, and an unknown not solved.
pub fn quote_over_locals<'s>(
    check: &mut Typing<'_, 's>,
    type_: Value,
    closed: &[ClosedBinder],
) -> Result<Term, Escape> {
    let mut state = Quote {
        target: Target::Here,
        hidden: Vec::new(),
        read: None,
        bound: Vec::new(),
        naming: 0,
        named: Vec::new(),
        abstracted: None,
        occurred: false,
        defines: false,
        in_place: false,
        escaped: Set::default(),
        through: Map::default(),
        unfolding: 0,
        restricts: Restricts::Deeper,
        settled: false,
        lifted: None,
        running: 0,
        unsited: false,
    };
    let depth = Quote::builder(check).depth();
    let term = state.binders_after(check, type_, Binders::FunctionType, closed, &[]);
    if term.is_err() {
        Quote::builder(check).abandon(depth);
    }
    term
}

/// Writes a function type in the scope as it is now, with a binder of
/// no name after its first for each of `entered`, in order, a type of
/// the scope: the type of `main` with the binders its body is entered
/// under (`main_type.rs`), where the type is a value and not a function
/// type written in place. O(the types and the function type as terms).
///
/// # Errors
///
/// What writing the type refuses: an unknown not solved.
pub fn quote_entered<'s>(
    check: &mut Typing<'_, 's>,
    type_: Value,
    entered: &[Value],
) -> Result<Term, Escape> {
    let mut state = Quote {
        target: Target::Here,
        hidden: Vec::new(),
        read: None,
        bound: Vec::new(),
        naming: 0,
        named: Vec::new(),
        abstracted: None,
        occurred: false,
        defines: false,
        in_place: false,
        escaped: Set::default(),
        through: Map::default(),
        unfolding: 0,
        restricts: Restricts::Deeper,
        settled: false,
        lifted: None,
        running: 0,
        unsited: false,
    };
    // A type given by a name is read at the function type it is.
    let type_ = check.converting().settled_head(type_)?.value();
    let depth = Quote::builder(check).depth();
    let term = state.binders_after(check, type_, Binders::FunctionType, &[], entered);
    if term.is_err() {
        Quote::builder(check).abandon(depth);
    }
    term
}

/// Writes values as one term over the variables they mention: a function
/// of a binder for each of `variables`, in order, whose body is the tuple
/// of the values, each variable written as its binder. Terms intern, so
/// two lists of values that differ only in those variables, met in the
/// same order, are one term: the key of a copy whose values are known up
/// to the variables of the program they mention (`luminus_rules`,
/// `copies/demand.rs`). Each mention and each sort is written with no
/// site, since the code of a copy reads no universe level. O(the
/// variables' types and the values as terms).
///
/// # Errors
///
/// What writing a value refuses: a local out of the scope that is not
/// among `variables`, and an unknown not solved.
pub fn quote_over_variables<'s>(
    check: &mut Typing<'_, 's>,
    values: &[Value],
    variables: &[Local],
) -> Result<Term, Escape> {
    let mut state = Quote {
        target: Target::Here,
        hidden: Vec::new(),
        read: None,
        bound: Vec::new(),
        naming: 0,
        named: Vec::new(),
        abstracted: None,
        occurred: false,
        defines: false,
        in_place: false,
        escaped: Set::default(),
        through: Map::default(),
        unfolding: 0,
        restricts: Restricts::Deeper,
        settled: false,
        lifted: None,
        running: 0,
        unsited: true,
    };
    let depth = Quote::builder(check).depth();
    let term = state.over_variables(check, values, variables);
    if term.is_err() {
        Quote::builder(check).abandon(depth);
    }
    term
}

/// A type written over the scrutinee of a `match`, and whether the
/// scrutinee occurs in it: where it does not, the term is the type as
/// `quote` writes it.
#[derive(Clone, Copy, Debug)]
pub struct Abstracted {
    pub family: Term,
    pub occurs: bool,
}

/// Writes a type as the motive of a `match`, in the scope as it is now:
/// each value in it that converts with the scrutinee, as `occurs_as`
/// reads an occurrence, is written as the binder of the motive, at
/// `level` (`language/syntax.md`, Refinement). Each value of `through` is
/// written as the weak head it is given with: where a proof by cases
/// found the scrutinee inside a call by unfolding it
/// (`luminus_checker_search`, `cases.rs`, `waited`), the call is written
/// as what it unfolded to there, which reads the scrutinee. The weak
/// head is the one the walk read, not one asked again, so the values
/// inside it are those the walk met. A `match` in the type on
/// the scrutinee, or on a local whose value it is, is so a `match` on the
/// variable, and its branches state no equation of the scrutinee
/// (`case_written`). One comparison for each value of the type that
/// waits. The comparison is untyped, so the caller gives a scrutinee whose
/// type has more than one value: one that is a proof would convert with
/// whatever it met. Each local of `naming` is written as the binder at
/// the level beside it, as `quote_naming` writes it.
pub fn quote_abstracting<'s>(
    check: &mut Typing<'_, 's>,
    type_: Value,
    scrutinee: Value,
    level: BinderLevel,
    through: &[(Value, Value)],
    naming: &[(Local, BinderLevel)],
) -> Result<Abstracted, Escape> {
    let mut state = Quote {
        target: Target::Here,
        hidden: Vec::new(),
        read: None,
        bound: naming.to_vec(),
        naming: naming.len(),
        named: Vec::new(),
        abstracted: Some((scrutinee, level)),
        occurred: false,
        defines: false,
        in_place: false,
        escaped: Set::default(),
        through: Map::default(),
        unfolding: 0,
        restricts: Restricts::Deeper,
        settled: false,
        lifted: None,
        running: 0,
        unsited: false,
    };
    state.through = through.iter().copied().collect();
    let family = state.write(check, type_)?;
    Ok(Abstracted {
        family,
        occurs: state.occurred,
    })
}

impl Quote {
    fn builder<'a, 's>(check: &'a mut Typing<'_, 's>) -> &'a mut TermBuilder<'s> {
        &mut check.writer.builder
    }

    /// Writes a value in the scope of the quote, and leaves the builder
    /// at the depth it stood at.
    fn write<'s>(&mut self, check: &mut Typing<'_, 's>, value: Value) -> Result<Term, Escape> {
        match self.target {
            Target::Here => {
                let depth = Self::builder(check).depth();
                let term = self.value(check, value);
                if term.is_err() {
                    Self::builder(check).abandon(depth);
                }
                term
            }
            Target::ScopeOf(_) if self.in_place => {
                let depth = Self::builder(check).depth();
                let term = self.value(check, value);
                if term.is_err() {
                    Self::builder(check).abandon(depth);
                }
                term
            }
            Target::ScopeOf(unknown) => {
                let builder = Self::builder(check);
                let depth = builder.unknown_depth(unknown);
                let detached = builder.detach(depth);
                let term = self.value(check, value);
                Self::builder(check).attach(detached);
                term
            }
        }
    }

    fn value<'s>(&mut self, check: &mut Typing<'_, 's>, value: Value) -> Result<Term, Escape> {
        if let Some((scrutinee, level)) = self.abstracted
            && check.converting().occurs_as(value, scrutinee)?
        {
            self.occurred = true;
            return Ok(Self::builder(check).at(level).term());
        }
        if let Some(&weak) = self.through.get(&value) {
            return check.nested(|check| self.of_shape(check, weak));
        }
        check.nested(|check| self.of_shape(check, value))
    }

    /// A value written by its shape, one level deep.
    fn of_shape<'s>(&mut self, check: &mut Typing<'_, 's>, value: Value) -> Result<Term, Escape> {
        let (shape, value) = check.shape(value)?;
        if let Some(level) = self.lifted_call(check, value)? {
            return Ok(Self::builder(check).at(level).term());
        }
        match shape.member_applied() {
            Some((mentioned, arguments)) => {
                let head = self.mention(check, mentioned);
                match arguments {
                    None => Ok(head.term()),
                    Some(arguments) => Ok(self.application(check, head, arguments)?.term()),
                }
            }
            None => match shape {
                Shape::Sort(class, level) => {
                    // A sort at one level is written at that level: the site
                    // of the sort where it is of the block in work, its path
                    // where it is read under a mention. A sort at a `max`, or
                    // steps above a level, gets a new site at least as high
                    // as each of its levels (`Converting::sort_written`). A
                    // sort at the lowest level has no site.
                    if self.unsited || level == luminus_rules_conversion::level::Found::LOWEST {
                        return Ok(Self::builder(check).sort(class, None).term());
                    }
                    let written = check
                        .converting()
                        .one_level(level)
                        .and_then(|level| check.converting().level_sites(level));
                    let site = match written.as_deref() {
                        Some([first, rest @ ..]) => {
                            let builder = Self::builder(check);
                            rest.iter()
                                .fold(*first, |parent, inner| builder.path(parent, *inner))
                        }
                        _ => {
                            let site = check.converting().new_site()?;
                            check.converting().sort_written(site, level)?;
                            site
                        }
                    };
                    Ok(Self::builder(check).sort(class, Some(site)).term())
                }
                Shape::FunctionType => self.binders(check, value, Binders::FunctionType),
                Shape::Function => self.binders(check, value, Binders::Function),
                Shape::TupleType => self.binders(check, value, Binders::TupleType),
                Shape::Tuple(fields) => {
                    let terms = self.arguments(check, fields)?;
                    Ok(Self::builder(check).tuple(&terms))
                }
                // A number is one node whatever its size, and a list is
                // written in a loop over its values.
                Shape::Literal(literal) => match check.literal(literal) {
                    LiteralShape::Natural { of, words } => {
                        let type_ = self.value(check, of)?;
                        Ok(Self::builder(check).number(type_, false, &words).term())
                    }
                    LiteralShape::Offset { of, by, rest } => {
                        let type_ = self.value(check, of)?;
                        let rest = self.value(check, rest)?;
                        Ok(Self::builder(check).offset(type_, &by, rest).term())
                    }
                    LiteralShape::Word {
                        of,
                        negative,
                        words,
                    } => {
                        let type_ = self.value(check, of)?;
                        Ok(Self::builder(check).number(type_, negative, &words).term())
                    }
                    LiteralShape::List { of, items } => {
                        let type_ = self.value(check, of)?;
                        let terms = match items {
                            ListShape::Each(items) => self.arguments(check, items)?,
                            // A list repeated is written as its copies: one
                            // node of that many words, each the one term of
                            // the item. A copy past the bytes a check may
                            // hold is refused.
                            ListShape::Repeated { item, count } => {
                                let count = luminus_structures::natural::to_word(&count)
                                    .and_then(|count| usize::try_from(count).ok())
                                    .filter(|count| {
                                        count.saturating_mul(4) <= check.work.limits().space
                                    })
                                    .ok_or(Escape::Wrong(Wrong::Bound(
                                        luminus_rules_block_in_work::run::Budget::Space,
                                    )))?;
                                vec![self.value(check, item)?; count]
                            }
                        };
                        Ok(Self::builder(check).list(type_, &terms).term())
                    }
                },
                Shape::Local(local) => match self.local(check, local) {
                    Err(Escape::OutOfScope) => match check.converting().local_value(local) {
                        Some(bound_to) => Ok(self.by_value(check, local, bound_to)?.term()),
                        None => Err(Escape::OutOfScope),
                    },
                    term => Ok(term?.term()),
                },
                Shape::Unknown {
                    unknown,
                    environment,
                } => Ok(self.unknown(check, unknown, environment)?.term()),
                Shape::Neutral(neutral) => {
                    if self.escaped.contains(&Value::neutral(neutral)) {
                        return Err(Escape::OutOfScope);
                    }
                    let (depth, bound) = (Self::builder(check).depth(), self.bound.len());
                    match self.of_neutral(check, neutral) {
                        // A list of cells seen as an array opens to the list,
                        // a value of another type than the array: written so,
                        // it would stand where the array does and be refused.
                        // Where its proof of length cannot be written, it
                        // escapes.
                        Err(Escape::OutOfScope)
                            if check.machine.sized_cells(Value::neutral(neutral)).is_some() =>
                        {
                            Self::builder(check).abandon(depth);
                            self.bound.truncate(bound);
                            self.escaped.insert(Value::neutral(neutral));
                            Err(Escape::OutOfScope)
                        }
                        Err(Escape::OutOfScope) => {
                            Self::builder(check).abandon(depth);
                            self.bound.truncate(bound);
                            let opened = match check.unfold(neutral)? {
                                Some(opened) => {
                                    if self.unfolding >= check.work.limits().unfoldings {
                                        return Err(Wrong::Bound(
                                            luminus_rules_block_in_work::run::Budget::Unfoldings,
                                        )
                                        .into());
                                    }
                                    self.unfolding += 1;
                                    let opened = self.value(check, opened);
                                    self.unfolding -= 1;
                                    opened
                                }
                                None => Err(Escape::OutOfScope),
                            };
                            if let Err(Escape::OutOfScope) = opened {
                                self.escaped.insert(Value::neutral(neutral));
                            }
                            opened
                        }
                        term => term,
                    }
                }
                // A member applied is written above.
                Shape::Rigid(..) | Shape::Constructed(..) => Err(Wrong::malformed().into()),
            },
        }
    }

    /// The binder a call judged where its locals stand is written as in
    /// a term closed over its locals (`LiftedProofs`): none where the term
    /// lifts nothing or where the value is no such call. A call met with
    /// no binder yet is noted, once by its shape, and written as it is.
    /// None names a binder the term opens: a goal the checker decides is
    /// a proposition, so each binder it opens is held `ghost`, and a look
    /// over a binder held `ghost` is refused (`language/tokens.md`, A
    /// look: LUS4021).
    fn lifted_call<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        value: Value,
    ) -> Result<Option<BinderLevel>, Escape> {
        let Some(mut lifted) = self.lifted.take() else {
            return Ok(None);
        };
        let level = self.lifted_in(check, value, &mut lifted);
        self.lifted = Some(lifted);
        level
    }

    fn lifted_in<'s>(
        &self,
        check: &mut Typing<'_, 's>,
        value: Value,
        lifted: &mut LiftedProofs,
    ) -> Result<Option<BinderLevel>, Escape> {
        match check.judged_at_its_site(value)? {
            None => return Ok(None),
            // A look is a term only where nothing runs: in the body of a
            // function that runs, the call is code of that function.
            Some(SiteJudgment::Look) if self.running > 0 => return Ok(None),
            Some(SiteJudgment::InHand | SiteJudgment::Look) => {}
        }
        // Numbered by what it computes to, as a goal is
        // (`goal_shape_number`): a suspension left as it stands is a shape
        // of its own, and the call met again, read anew, would be another.
        check.machine.forced_to_shape(check.writer, value)?;
        let number = check
            .machine
            .shape_number(check.writer, &mut lifted.shapes, value)?;
        if let Some(&(_, level)) = lifted.bound.iter().find(|&&(bound, _)| bound == number) {
            return Ok(Some(level));
        }
        if lifted.met.iter().all(|&(met, _)| met != number) {
            lifted.met.push((number, value));
        }
        Ok(None)
    }

    fn binders<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        value: Value,
        of: Binders,
    ) -> Result<Term, Escape> {
        self.binders_after(check, value, of, &[], &[])
    }

    /// The binders of a value, after a binder for each local of `closed`,
    /// whose type is the local's written over the binders before it:
    /// the value written over those locals (`quote_over_locals`); and
    /// after its first, a binder of no name of each type of `entered`
    /// (`quote_entered`).
    fn binders_after<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        value: Value,
        of: Binders,
        closed: &[ClosedBinder],
        entered: &[Value],
    ) -> Result<Term, Escape> {
        let mut telescope = check.open(value)?;
        // What the telescope gives before its binders (the parameters of
        // a `type` whose fields a row type is over) is no binder.
        let first = telescope.given();
        let bound = self.bound.len();
        let mut binders =
            Vec::with_capacity(closed.len() + entered.len() + telescope.count() as usize);
        for closed in closed {
            let type_ = check.local_type(closed.local);
            let type_ = self.value(check, type_)?;
            let builder = Self::builder(check);
            let variable = builder.bind();
            self.bound.push((closed.local, variable.level()));
            binders.push((
                variable,
                Binder {
                    type_,
                    name: None,
                    mark: closed.mark,
                    constant: closed.constant,
                    default: Default::Written,
                },
            ));
        }
        for position in first..telescope.count() {
            if position == first + 1 {
                self.entered(check, entered, &mut binders)?;
            }
            let shape = check.binder_shape(&telescope)?;
            let type_ = check.converting().parameter(&telescope)?;
            let type_ = self.value(check, type_)?;
            let default = match shape.default {
                DefaultShape::Written => Default::Written,
                DefaultShape::Found => Default::Found,
                DefaultShape::Given(default) => Default::Given(self.value(check, default)?),
            };
            let local = check.converting().bind(&mut telescope)?;
            let builder = Self::builder(check);
            let variable = builder.bind();
            self.bound.push((local, variable.level()));
            let name = shape.name.map(|name| builder.name(&name));
            binders.push((
                variable,
                Binder {
                    type_,
                    name,
                    mark: shape.mark,
                    constant: shape.constant,
                    default,
                },
            ));
        }
        if telescope.count() - first < 2 {
            self.entered(check, entered, &mut binders)?;
        }
        let inside = match of {
            Binders::FunctionType => {
                let result = check.converting().result(&telescope)?;
                Some(self.value(check, result)?)
            }
            Binders::Function => {
                let body = check.body(&telescope)?;
                // A body that runs is code where the function is called; a
                // kind not found yet is read as one that runs.
                let runs = telescope.kind() != Some(Kind::Erased);
                self.running += u32::from(runs);
                let body = self.body(check, body);
                self.running -= u32::from(runs);
                Some(body?)
            }
            Binders::TupleType => None,
        };
        self.bound.truncate(bound);
        // A kind that waits is written back as the unknown it waits as.
        let kind = check.counting().kind_written(&telescope)?;
        let builder = Self::builder(check);
        Ok(match (of, inside) {
            (Binders::FunctionType, Some(result)) => {
                builder.function_type(kind, &binders, result).term()
            }
            (Binders::Function, Some(body)) => builder.function(kind, &binders, body),
            _ => builder.tuple_type(&binders).term(),
        })
    }

    /// A binder of no name of each type of `entered`, after those of
    /// `binders`: nothing names them (`quote_entered`).
    fn entered<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        entered: &[Value],
        binders: &mut Vec<(luminus_terms::Variable, Binder)>,
    ) -> Result<(), Escape> {
        for &type_ in entered {
            let type_ = self.value(check, type_)?;
            let variable = Self::builder(check).bind();
            binders.push((
                variable,
                Binder {
                    type_,
                    name: None,
                    mark: None,
                    constant: false,
                    default: Default::Written,
                },
            ));
        }
        Ok(())
    }

    /// The function of a binder for each of `variables` whose body is the
    /// tuple of `values` (`quote_over_variables`).
    fn over_variables<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        values: &[Value],
        variables: &[Local],
    ) -> Result<Term, Escape> {
        let mut binders = Vec::with_capacity(variables.len());
        for &local in variables {
            let type_ = check.local_type(local);
            let type_ = self.value(check, type_)?;
            let variable = Self::builder(check).bind();
            self.bound.push((local, variable.level()));
            binders.push((
                variable,
                Binder {
                    type_,
                    name: None,
                    mark: None,
                    constant: false,
                    default: Default::Written,
                },
            ));
        }
        let mut fields = Vec::with_capacity(values.len());
        for &value in values {
            fields.push(self.value(check, value)?);
        }
        self.bound.clear();
        let builder = Self::builder(check);
        let body = builder.tuple(&fields);
        Ok(builder.function(luminus_terms::Kinded::Is(Kind::Erased), &binders, body))
    }

    /// The function of the variables of `spine` whose body is `value`, its
    /// binders those of the function type `type_` (`quote_over_spine`).
    fn over_spine<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        value: Value,
        type_: Value,
        spine: &[Local],
    ) -> Result<Term, Escape> {
        let mut telescope = check.converting().telescope(type_)?;
        if telescope.count() as usize != spine.len() {
            return Err(Escape::OutOfScope);
        }
        let mut binders = Vec::with_capacity(spine.len());
        for &local in spine {
            let shape = check.binder_shape(&telescope)?;
            let binder_type = check.converting().parameter(&telescope)?;
            let binder_type = self.value(check, binder_type)?;
            let default = match shape.default {
                DefaultShape::Written => Default::Written,
                DefaultShape::Found => Default::Found,
                DefaultShape::Given(default) => Default::Given(self.value(check, default)?),
            };
            check
                .converting()
                .give(&mut telescope, Value::local(local))?;
            let builder = Self::builder(check);
            let variable = builder.bind();
            self.bound.push((local, variable.level()));
            let name = shape.name.map(|name| builder.name(&name));
            binders.push((
                variable,
                Binder {
                    type_: binder_type,
                    name,
                    mark: shape.mark,
                    constant: shape.constant,
                    default,
                },
            ));
        }
        let body = self.value(check, value)?;
        self.bound.clear();
        let kind = check.counting().kind_written(&telescope)?;
        Ok(Self::builder(check).function(kind, &binders, body))
    }

    /// A neutral of a message as what it computes to where that is a
    /// variable or a number of the `Natural` (`Check::natural_as_met`):
    /// its closed part a literal, more than what it was met as, so `0 + x`
    /// is `x`, `b + 1` is `b` and one, and a sum of closed numbers its
    /// literal, as the machine computing in binary gives them. None where
    /// it computes to nothing of that, or at the bound: it is written as
    /// it stands. O(its layers).
    // tidy(as_it_stands): the words of a message: a neutral that computes to a variable is written
    // as that variable, and any other value, an unknown among them, as it stands
    fn settled_number<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        neutral: Neutral,
    ) -> Result<Option<Term>, Escape> {
        let value = Value::neutral(neutral);
        // Within steps of its own, so that a neutral that computes past
        // the bound is written as it stands and the rest of the term is
        // written after it.
        let Ok(form) = check.steps_aside(|check| check.converting().natural_as_met(value)) else {
            return Ok(None);
        };
        let Some(of) = form.of() else {
            // No number: a variable it computes to is that variable.
            return Ok(
                match check.converting().weak_head(value).map(Value::as_it_stands) {
                    Ok(now @ ValueForm::Local(_)) => Some(self.value(check, Value::from(now))?),
                    _ => None,
                },
            );
        };
        let zero = form.closed().iter().all(|&word| word == 0);
        let type_ = self.value(check, Value::rigid(of))?;
        Ok(match form.rest() {
            None => Some(
                Self::builder(check)
                    .number(type_, false, form.closed())
                    .term(),
            ),
            Some(rest) if zero && rest != value => Some(self.value(check, rest)?),
            Some(_) if zero => None,
            Some(rest) => {
                let rest = self.value(check, rest)?;
                Some(
                    Self::builder(check)
                        .offset(type_, form.closed(), rest)
                        .term(),
                )
            }
        })
    }

    /// A body: its value, or where it is a sequence its statements in a
    /// loop, each name a binder of the sequence written, then its result.
    fn body<'s>(&mut self, check: &mut Typing<'_, 's>, body: Body) -> Result<Term, Escape> {
        match check.read_body(body)? {
            BodyShape::Value(value) => self.value(check, value),
            BodyShape::Sequence(reader) => self.sequence(check, reader),
        }
    }

    /// A new variable for a name of a branch, bound in the builder. The
    /// variables of a branch are read by no rule here, so their type is
    /// not asked: a sort stands for it.
    fn variable<'s>(&mut self, check: &mut Typing<'_, 's>) -> (Value, luminus_terms::Variable) {
        let local = check.new_variable(Value::sort(None));
        let builder = Self::builder(check);
        let variable = builder.bind();
        self.bound.push((local, variable.level()));
        (local.into(), variable)
    }

    /// The hypotheses of a branch, bound in the builder after its
    /// fields: the type of each, written under the names before it.
    fn hypotheses<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        hypotheses: &[Local],
        names: &mut Vec<(luminus_terms::Variable, Option<luminus_terms::Name>)>,
    ) -> Result<Vec<Term>, Escape> {
        let mut types = Vec::with_capacity(hypotheses.len());
        for &local in hypotheses {
            let type_ = check.local_type(local);
            types.push(self.value(check, type_)?);
            let builder = Self::builder(check);
            names.push((builder.bind(), None));
            self.bound.push((
                local,
                builder.depth().innermost().expect("a binder is open"),
            ));
        }
        Ok(types)
    }

    /// The statements of a sequence from where its reader stands, in a
    /// loop, then its result.
    fn sequence<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        reader: SequenceReader,
    ) -> Result<Term, Escape> {
        self.sequence_from(check, reader, None)
    }

    /// The statements of a sequence from where its reader stands, in a
    /// loop, then its result, or a `match` where it is one. `first` is
    /// the value the case the reader stands at takes apart, written
    /// already, with that value where it is the scrutinee of the motive
    /// abstracted: a case that waits, written from its neutral
    /// (`of_neutral`), which looked whether it is over a variable.
    fn sequence_from<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        mut reader: SequenceReader,
        mut first: Option<(Inferable, Option<Value>)>,
    ) -> Result<Term, Escape> {
        let bound = self.bound.len();
        let mut statements = Vec::new();
        let mut other = None;
        let mut rest = None;
        let mut alone = None;
        loop {
            // A case that takes apart a variable that now stands for a
            // value: the rule refined the variable where it typed the
            // case, and the rest may lean on that. Written over the
            // value, the case would owe hypotheses it does not state, so
            // the sequence from there is written as the function of the
            // variable, at the motive, called on the value.
            if first.is_none()
                && let Some(index) = check.taken_variable_at(&reader)?
            {
                rest = Some(check.nested(|check| self.case_over_variable(check, &reader, index))?);
                break;
            }
            let Some(statement) = check.next_statement(&mut reader)? else {
                break;
            };
            match statement {
                StatementShape::Bind {
                    name,
                    mark,
                    constant,
                    type_,
                    value,
                    binding,
                } => {
                    let type_ = self.value(check, type_)?;
                    let value = self.value(check, value)?;
                    let name = self.named(check, name.as_deref(), binding);
                    statements.push(Bound::Bind {
                        name,
                        type_,
                        mark,
                        constant,
                        value,
                    });
                }
                StatementShape::Open {
                    value,
                    names,
                    bindings,
                } => {
                    let value = self.inferring(check, value)?;
                    let names = names
                        .iter()
                        .zip(bindings)
                        .map(|(name, binding)| self.named(check, name.as_deref(), binding))
                        .collect();
                    statements.push(Bound::Open { value, names });
                }
                StatementShape::Match {
                    value,
                    arms: shape,
                    case,
                } => {
                    let (scrutinee, over) = match first.take() {
                        Some(first) => first,
                        None => (self.inferring(check, value)?, None),
                    };
                    let motive = self.motive_written(check, &case)?;
                    let arms = match shape {
                        ArmsShape::Constructors { branches, default } => ArmsBound::Constructors {
                            branches: self.branches_written(check, &case, over, &branches)?,
                            default: self.default_written(check, &case, default)?,
                        },
                        ArmsShape::Quotient {
                            class: (class, fields),
                            respects,
                        } => {
                            let own = [(ConstructorNumber::ONLY, class, fields)];
                            let branches = self.branches_written(check, &case, over, &own)?;
                            ArmsBound::Quotient {
                                class: branches[&ConstructorNumber::ONLY],
                                respects: self.respects_written(check, &case, respects)?,
                            }
                        }
                    };
                    alone = Some(CaseBound {
                        scrutinee,
                        motive,
                        arms,
                    });
                    break;
                }
                StatementShape::Case {
                    value,
                    rest: taken,
                    branches,
                    default,
                    case,
                } => {
                    let (scrutinee, over) = match first.take() {
                        Some(first) => first,
                        None => (self.inferring(check, value)?, None),
                    };
                    let motive = self.motive_written(check, &case)?;
                    let branches = self.branches_written(check, &case, over, &branches)?;
                    let default = self.default_written(check, &case, default)?;
                    // The type of a hypothesis stands under the fields:
                    // the names of the rest are bound here.
                    let fields = taken.bindings.len() - taken.hypotheses;
                    let named = taken
                        .names
                        .iter()
                        .zip(&taken.bindings)
                        .take(fields)
                        .map(|(name, binding)| self.named(check, name.as_deref(), *binding))
                        .collect();
                    let mut hypotheses = Vec::new();
                    let types =
                        self.hypotheses(check, &taken.bindings[fields..], &mut hypotheses)?;
                    let rest = RestBound {
                        constructor: taken.constructor,
                        fields: named,
                        hypotheses: hypotheses.into_iter().zip(types).collect(),
                    };
                    // The branches are those the case read holds, none of
                    // its rest's constructor.
                    let take = TakeBound::new(scrutinee, motive, branches, default, rest)
                        .map_err(|_| Wrong::BranchCount)?;
                    statements.push(Bound::Case(take));
                    continue;
                }
                StatementShape::Join {
                    name,
                    type_,
                    value,
                    ends,
                    binding,
                    parameters,
                } => {
                    let joined = (name.as_deref(), type_, value, binding);
                    let (written, _) = self.join(check, joined, ends, &parameters)?;
                    statements.push(written);
                }
                StatementShape::Fields => {}
                StatementShape::Other(body) => {
                    other = Some(body);
                    break;
                }
            }
        }
        // A case with no rest is a `match`, a term of its own: a sequence
        // read before it has the `match` for its result.
        if let Some(case) = alone {
            self.bound.truncate(bound);
            let case = Self::builder(check).case(case).term();
            if statements.is_empty() {
                return Ok(case);
            }
            return Ok(check.writer.builder.sequence(&statements, case));
        }
        let result = match (rest, other) {
            (Some(rest), _) => rest,
            (None, Some(other)) => check.nested(|check| self.body(check, other))?,
            (None, None) => {
                let result = check.sequence_result(&reader)?;
                check.nested(|check| self.body(check, result))?
            }
        };
        self.bound.truncate(bound);
        if statements.is_empty() {
            return Ok(result);
        }
        Ok(check.writer.builder.sequence(&statements, result))
    }

    /// A statement that binds a join point: its type, then its name,
    /// then its function under that name. The name stays bound.
    /// A label's parameters are names of the sequence after its own.
    fn join<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        (name, type_, value, binding): (Option<&str>, Value, Value, Local),
        ends: JoinShape,
        parameters: &[(Option<String>, Local)],
    ) -> Result<(Bound, luminus_terms::Variable), Escape> {
        let type_ = self.value(check, type_)?;
        let name = self.named(check, name, binding);
        let value = check.nested(|check| self.value(check, value))?;
        let ends = match ends {
            JoinShape::Order(order) => JoinEnds::Order(order),
            JoinShape::Unbounded => JoinEnds::Unbounded,
            JoinShape::Label => JoinEnds::Rest(
                parameters
                    .iter()
                    .map(|(name, parameter)| self.named(check, name.as_deref(), *parameter))
                    .collect(),
            ),
        };
        let written = Bound::Join {
            name,
            type_,
            value,
            ends,
        };
        Ok((written, name.0))
    }

    /// The binder of a name a statement written back binds, whose
    /// value is `binding`, and the name.
    fn named(
        &mut self,
        check: &mut Typing<'_, '_>,
        name: Option<&str>,
        binding: Local,
    ) -> (luminus_terms::Variable, Option<luminus_terms::Name>) {
        let builder = Self::builder(check);
        let variable = builder.bind();
        self.bound.push((binding, variable.level()));
        (variable, name.map(|name| builder.name(name)))
    }

    fn arguments<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        arguments: Arguments,
    ) -> Result<Vec<Term>, Escape> {
        let mut terms = Vec::with_capacity(arguments.count() as usize);
        for position in 0..arguments.count() {
            let argument = check.converting().argument_at(arguments, position)?;
            terms.push(self.value(check, argument)?);
        }
        Ok(terms)
    }

    /// The values of an array where code runs, written back as the array
    /// they were (`Primitive::Array`): its type, the type of its cells, and the
    /// value each cell `.Initialized` holds, the one item where it is
    /// repeated.
    fn array<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        type_: Value,
        list: Value,
    ) -> Result<Term, Escape> {
        let Some(literal) = check.shape(list)?.0.literal() else {
            return Err(Wrong::malformed().into());
        };
        let Some((of, items)) = check.literal(literal).list() else {
            return Err(Wrong::malformed().into());
        };
        // The value of a cell, `.Initialized` of it.
        let held = |quote: &mut Self, check: &mut Typing<'_, 's>, cell: Value| {
            let Some((_, Some(fields))) = check.shape(cell)?.0.member_applied() else {
                return Err(Escape::from(Wrong::malformed()));
            };
            let item = check.converting().argument_at(fields, 1)?;
            check.nested(|check| quote.value(check, item))
        };
        let written = match items {
            ListShape::Each(items) => {
                let mut terms = Vec::with_capacity(items.count() as usize);
                for position in 0..items.count() {
                    let cell = check.converting().argument_at(items, position)?;
                    terms.push(held(self, check, cell)?);
                }
                Ok(terms)
            }
            ListShape::Repeated { item, .. } => Err(held(self, check, item)?),
        };
        let type_ = check.nested(|check| self.value(check, type_))?;
        let cells_type = check.nested(|check| self.value(check, of))?;
        let primitive = match &written {
            Ok(items) => WrittenPrimitive::Array { cells_type, items },
            Err(item) => WrittenPrimitive::RepeatedArray {
                cells_type,
                item: *item,
            },
        };
        Ok(Self::builder(check).primitive(type_, primitive).term())
    }

    fn application<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        head: Inferable,
        arguments: Arguments,
    ) -> Result<Inferable, Escape> {
        let terms = self.arguments(check, arguments)?;
        Ok(Self::builder(check).application(head, &terms))
    }

    /// A value written where the rules infer: its term, of that class
    /// (`luminus_terms`, `inferable.rs`).
    fn inferring<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        value: Value,
    ) -> Result<Inferable, Escape> {
        let term = self.value(check, value)?;
        Self::of_class(check, term)
    }

    /// A term quote wrote where the rules infer, of that class. One that
    /// only checks is refused there as the rules refuse it: no type is at
    /// hand to bind it with, as there is for a local written as its value
    /// (`by_value`) or the family of an `ap` (`family`). O(the
    /// statements of the sequences down its results).
    fn of_class(check: &Typing<'_, '_>, term: Term) -> Result<Inferable, Escape> {
        Ok(check.inferring_term(term)?)
    }

    /// The site a mention is written at, from the reading of its block
    /// alone: none for the block in work; the site of the mention the
    /// reading stands under where that mention is written in the block in
    /// work; the written site of the reading above it and that site
    /// otherwise, one level for each mention on the way. None where a
    /// mention on the way has no site: a reading under it is of a block
    /// with no level, which mentions nothing at a site, and the path of
    /// another mention would name another block. O(the depth of the
    /// reading).
    fn written_site<'s>(check: &mut Typing<'_, 's>, reading: Instance) -> Option<Site> {
        let (parent, Some(site)) = check.under_mention(reading)? else {
            return None;
        };
        if check.is_root(parent) {
            return Some(site);
        }
        let path = check
            .nested(|check| Ok::<_, Wrong>(Self::written_site(check, parent)))
            .ok()??;
        Some(Self::builder(check).path(path, site))
    }

    fn mention<'s>(&mut self, check: &mut Typing<'_, 's>, mentioned: Mentioned<'s>) -> Inferable {
        let site = match self.unsited {
            true => None,
            false => Self::written_site(check, mentioned.reading),
        };
        let target = match mentioned.block {
            None => {
                check.kept.wrote_own();
                Mention::Own(mentioned.member)
            }
            Some(block) => check.writer.import(block, mentioned.member),
        };
        Self::builder(check).mention(target, site)
    }

    fn local<'s>(&mut self, check: &mut Typing<'_, 's>, local: Local) -> Result<Inferable, Escape> {
        let level = match self.bound.iter().rposition(|(bound, _)| *bound == local) {
            Some(position) => {
                if position < self.naming {
                    self.named.push(local);
                }
                self.bound[position].1
            }
            None => {
                if self.hidden.contains(&local) {
                    return Err(Escape::OutOfScope);
                }
                if self.defines {
                    return self.defined(check, local);
                }
                let seen_from = match self.target {
                    Target::Here => None,
                    Target::ScopeOf(unknown) => Some(unknown),
                };
                let level = check
                    .local_level(local, seen_from)
                    .ok_or(Escape::OutOfScope)?;
                // Written in place in the scope of an unknown, a local of a
                // deeper scope is out of it.
                if let (true, Target::ScopeOf(unknown)) = (self.in_place, self.target)
                    && !Self::builder(check).unknown_depth(unknown).sees(level)
                {
                    return Err(Escape::OutOfScope);
                }
                level
            }
        };
        Ok(Self::builder(check).at(level))
    }

    /// A local with a value, written as that value where it is
    /// mentioned. A local with none escapes.
    fn defined<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        local: Local,
    ) -> Result<Inferable, Escape> {
        let Some(value) = check.converting().local_value(local) else {
            return Err(Escape::OutOfScope);
        };
        let depth = Self::builder(check).depth();
        let term = self.by_value(check, local, value);
        if term.is_err() {
            Self::builder(check).abandon(depth);
        }
        term
    }

    /// A local written as its value where it is mentioned, which stands
    /// where the local did, where the rules may infer: a value whose term
    /// only checks, a tuple or a function, is bound with the type of the
    /// local (`TermBuilder::bound_with_type`).
    // tidy(decides bound_with_type): a local written as its value that only checks, at the type of
    // the local
    // tidy(decides inferable): a local written as its value, bound with the type of the local where
    // the value only checks
    fn by_value<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        local: Local,
        value: Value,
    ) -> Result<Inferable, Escape> {
        let term = self.value(check, value)?;
        match check.writer.inferable(term) {
            Ok(term) => Ok(term),
            Err(term) => {
                let type_ = check.local_type(local);
                let type_term = self.value(check, type_)?;
                Ok(Self::builder(check).bound_with_type(term, type_term))
            }
        }
    }

    /// The family of an `ap`, which its rule infers. A family is a
    /// function of one binder to a type, and a function only checks:
    /// where the family is written as one, it is bound with the function
    /// type of its binder to the sort of the family at `left`
    /// (`TermBuilder::bound_with_type`), as the checker writes the family
    /// of a cast it makes (`casts.rs`, `family_of`). O(the family as a
    /// term).
    // tidy(decides inferable): the family of an `ap`, bound with its function type where it is a
    // function
    // tidy(decides bound_with_type): the family of an `ap` that is a function, at its function type
    fn family<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        family: Value,
        left: Value,
    ) -> Result<Inferable, Escape> {
        let term = check.nested(|check| self.value(check, family))?;
        let term = match check.writer.inferable(term) {
            Ok(term) => return Ok(term),
            Err(term) => term,
        };
        let Some((kind, binders, _)) = luminus_terms::Read::form(check.writer, term).function()
        else {
            return Err(Wrong::malformed().into());
        };
        if binders.len() != 1 {
            return Err(Wrong::malformed().into());
        }
        let binder = binders.get(0);
        let at_left = check.converting().applied_to(family, &[left])?;
        let Some(sort) = check.type_of_value(at_left)? else {
            return Err(Wrong::malformed().into());
        };
        let sort = check.nested(|check| self.value(check, sort))?;
        let builder = Self::builder(check);
        let variable = builder.bind();
        let type_term = builder.function_type(kind, &[(variable, binder)], sort);
        Ok(builder.bound_with_type(term, type_term))
    }

    /// The cast of a field of a row of two sides (`CastProof::OfRow`),
    /// written with its proof (`language/theory.md`, Equality): `ap` of
    /// the family, a function of the tuple of the fields before the field
    /// to the field's type there, at the tuples of the two sides' fields
    /// before it, along the tuple of the equalities given for them. No
    /// rule made the term, so the quote asks the premises of `ap` and of
    /// `cast` of the family it wrote, evaluated: the equalities prove the
    /// two tuples equal, and the family at each is the type cast from and
    /// the type cast to. It is written in the scope now: in the scope of
    /// an unknown it escapes, as a cast with no proof does. O(the fields
    /// before the field, each written, and two comparisons).
    // tidy(decides bound_with_type): the family of the `ap` of a cast of a row, at its function type,
    // and the tuple of the equalities before the field, at their `Equal`
    fn cast_of_row<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        (from, to, value): (Value, Value, Value),
        (row, fields, given): (crate::value::Over, crate::value::Closure, Arguments),
    ) -> Result<Term, Escape> {
        if !matches!(self.target, Target::Here) || self.defines || self.read.is_some() {
            return Err(Escape::OutOfScope);
        }
        let Some((former, sides, parameters)) = check.machine.region()[row].sides() else {
            return Err(Wrong::malformed().into());
        };
        let field = given
            .count()
            .checked_sub(parameters)
            .ok_or(Wrong::malformed())?;
        let held = |check: &mut Typing<'_, 's>, run, position| {
            check
                .machine
                .region()
                .argument(run, position)
                .ok_or(Wrong::malformed())
        };
        let opened = |check: &mut Typing<'_, 's>| -> Result<luminus_rules_conversion::telescope::Telescope, Escape> {
            let mut telescope = check.converting().telescope_of(fields)?;
            for position in 0..parameters {
                let parameter = held(check, given, position)?;
                check.converting().give(&mut telescope, parameter)?;
            }
            Ok(telescope)
        };
        // The tuple type of the fields before the field.
        let mut telescope = opened(check)?;
        let bound = self.bound.len();
        let mut binders = Vec::with_capacity(field as usize);
        for _ in 0..field {
            let shape = check.binder_shape(&telescope)?;
            let type_ = check.converting().parameter(&telescope)?;
            let type_ = check.nested(|check| self.value(check, type_));
            let local = check.converting().bind(&mut telescope)?;
            let builder = Self::builder(check);
            let variable = builder.bind();
            self.bound.push((local, variable.level()));
            let name = shape.name.map(|name| builder.name(&name));
            binders.push((
                variable,
                Binder {
                    type_: type_?,
                    name,
                    mark: shape.mark,
                    constant: shape.constant,
                    default: Default::Written,
                },
            ));
        }
        self.bound.truncate(bound);
        let before = Self::builder(check).tuple_type(&binders).term();
        let environment = check.environment_naming(&self.bound)?;
        let before_type = check.working().evaluate(before, environment)?;
        // The family, over a variable of that type: the field's type with
        // the fields before read from the variable.
        let tuple = check.machine.values().local(before_type);
        let mut inside = opened(check)?;
        for position in 0..field {
            let projected = check
                .machine
                .project(check.writer, Value::local(tuple), position)?;
            check.converting().give(&mut inside, projected)?;
        }
        let field_type = check.converting().parameter(&inside)?;
        let Some(sort) = check.type_of_value(field_type)? else {
            return Err(Wrong::malformed().into());
        };
        let binder = |type_| Binder {
            type_,
            name: None,
            mark: Some(luminus_terms::Class::Ghost),
            constant: false,
            default: Default::Written,
        };
        let erased = luminus_terms::Kinded::Is(Kind::Erased);
        let mut over_tuple = |check: &mut Typing<'_, 's>, value| {
            let variable = Self::builder(check).bind();
            self.bound.push((tuple, variable.level()));
            let written = check.nested(|check| self.value(check, value));
            self.bound.truncate(bound);
            Ok::<_, Escape>((variable, written?))
        };
        let (variable, body) = over_tuple(check, field_type)?;
        let family = Self::builder(check).function(erased, &[(variable, binder(before))], body);
        let family_value = check.working().evaluate(family, environment)?;
        let sort_value = sort;
        let (variable, sort) = over_tuple(check, sort)?;
        let builder = Self::builder(check);
        let family_type = builder.function_type(erased, &[(variable, binder(before))], sort);
        let family = builder.bound_with_type(family, family_type.term());
        // The two sides' fields before the field, and their equalities.
        let tuple_of = |check: &mut Typing<'_, 's>, run, start, step| {
            let mut values = Vec::with_capacity(field as usize);
            for position in 0..field {
                values.push(held(check, run, start + step * position)?);
            }
            let values = check.converting().values(&values);
            Ok::<_, Wrong>(check.machine.values().tuple(values))
        };
        let left = tuple_of(check, sides, 2, 4)?;
        let right = tuple_of(check, sides, 3, 4)?;
        let equalities = tuple_of(check, given, parameters, 1)?;
        let proved = check
            .converting()
            .equal_at(former, before_type, left, right)?;
        // The premises of `ap` and of `cast` (`forms/equality.rs`), asked
        // of the family written: the tuple of the equalities proves the
        // two tuples equal, and the family at each is the type cast from
        // and the type cast to.
        check.converting().proves_equal(proved, left, right)?;
        let at = |check: &mut Typing<'_, 's>, side| {
            let given = check.converting().values(&[side]);
            check.machine.applied(check.writer, family_value, given)
        };
        let (at_left, at_right) = (at(check, left)?, at(check, right)?);
        let along = check
            .converting()
            .equal_at(former, sort_value, at_left, at_right)?;
        check.converting().proves_equal(along, from, to)?;
        let mut part =
            |check: &mut Typing<'_, 's>, value| check.nested(|check| self.value(check, value));
        let (left, right) = (part(check, left)?, part(check, right)?);
        let (equalities, proved) = (part(check, equalities)?, part(check, proved)?);
        let (from, to_written) = (part(check, from)?, part(check, to)?);
        let value = part(check, value)?;
        let builder = Self::builder(check);
        let proof = builder.bound_with_type(equalities, proved);
        let proof = builder.ap(family, left, right, proof);
        Ok(builder.cast(from, to_written, proof, value).term())
    }

    fn unknown<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        unknown: Unknown,
        environment: Environment,
    ) -> Result<Inferable, Escape> {
        // A term closed over the locals of its scope writes them as its
        // own binders, and an unknown of that scope is solved over the
        // locals themselves: its type and its solution would read the
        // locals where the term reads the binders. The term is written
        // once the unknown is solved.
        if self.defines {
            return Err(Escape::Waits(unknown));
        }
        let home = check.entry_environment(unknown).ok_or(Wrong::malformed())?;
        if environment != home {
            // Read where the solution is read, an unknown of the scope
            // the solution is written in is itself there.
            return match self.target {
                Target::ScopeOf(solved)
                    if self.read == Some(environment)
                        && solved != unknown
                        && check.scope_within(unknown, solved)
                        && check.scope_within(solved, unknown) =>
                {
                    Ok(Self::builder(check).unknown_mention(unknown))
                }
                Target::Here | Target::ScopeOf(_) => Err(Escape::Waits(unknown)),
            };
        }
        if self.read.is_some() {
            return Err(Escape::Waits(unknown));
        }
        match self.target {
            Target::Here if check.scope_open(unknown) => {
                Ok(Self::builder(check).unknown_mention(unknown))
            }
            Target::Here => Err(Escape::Waits(unknown)),
            Target::ScopeOf(solved) if solved == unknown => Err(Escape::Occurs),
            Target::ScopeOf(solved) if check.scope_within(unknown, solved) => {
                Ok(Self::builder(check).unknown_mention(unknown))
            }
            Target::ScopeOf(solved)
                if self.restricts == Restricts::Deeper && check.scope_within(solved, unknown) =>
            {
                self.restrict(check, unknown, solved)
            }
            Target::ScopeOf(_) => Err(Escape::OutOfScope),
        }
    }

    /// Solves an unknown of a deeper scope to a new one of the scope the
    /// quote writes in, where its type stands there.
    fn restrict<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        unknown: Unknown,
        solved: Unknown,
    ) -> Result<Inferable, Escape> {
        let type_ = check.entries.type_of(unknown).ok_or(Wrong::malformed())?;
        quote(check, type_, Target::ScopeOf(solved))?;
        let restricted = check.unknown_beside(solved, unknown, type_)?;
        let builder = Self::builder(check);
        let depth = builder.unknown_depth(unknown);
        let detached = builder.detach(depth);
        let solution = builder.unknown_mention(restricted);
        builder.attach(detached);
        // An entry made at the unknown's own type, read in a scope inside
        // its own, shows the solution's type.
        check.working().fill_entry(
            unknown,
            solution,
            crate::kernel::entries::Showing::of_type(type_),
        )?;
        Ok(Self::builder(check).unknown_mention(restricted))
    }

    /// A neutral written as its head and what eliminates it.
    // tidy(decides builder_decided): a decided value written back, read again by `decided_reads`
    fn of_neutral<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        neutral: Neutral,
    ) -> Result<Term, Escape> {
        let shape = check.neutral(neutral);
        // A case that waited where it was made may compute where it is
        // written, under the refinements in force: what it takes apart
        // reads a variable an arm has since learned the constructor of.
        // It is written as the arm it takes, since the rule of a case would
        // read its scrutinee as that constructor and ask of each branch
        // hypotheses other than those it was typed with. Only what it
        // takes apart is opened, to its weak head, and the case then takes
        // its arm one step, as evaluation gives it: what the arm gives is
        // written as any value, a call left as written. Its weak head
        // would go on into the definition the arm calls, and one that
        // calls itself on a variable would be opened again in each branch
        // written, without end. Where what it takes apart has no
        // constructor yet, the case takes no arm and is written as it
        // stands. In a message, a number is written by its layers
        // (`settled_number`); a call still stuck is written as the call.
        let node = check.machine.region()[neutral];
        if let Some(elimination) = node.elimination().filter(|it| it.case().is_some())
            && let Some(taken) = node.eliminated()
        {
            let opened = check.converting().weak_head(taken)?;
            if check.machine.taken(check.writer, opened)?.is_some() {
                let arm = check
                    .machine
                    .eliminate_value(check.writer, opened, elimination)?;
                return self.value(check, arm);
            }
        }
        if self.settled
            && let Some(term) = self.settled_number(check, neutral)?
        {
            return Ok(term);
        }
        // In a message, a field of a value written with a constructor at
        // its weak head is the value of that field, as written there and
        // opened no further: the field of an instance read by its name is
        // what the instance holds, whoever spelled it.
        if self.settled
            && let Some(field) = shape.elimination.and_then(EliminationShape::projection)
            && let Some(of) = check.machine.region()[neutral].eliminated()
        {
            let opened = check.converting().weak_head(of)?;
            let written = check.shape(opened)?.0.tuple().is_some()
                || check
                    .machine
                    .constructor_of(check.writer, opened)?
                    .is_some();
            if written {
                return self.settled_field(check, (of, opened), field);
            }
        }
        // A case is written from where its sequence stopped; one on a
        // variable that now stands for a value is written over the
        // variable, before anything of the value is written, but where
        // what it takes apart is the scrutinee abstracted: the case is on
        // the binder of the motive then, below, however its sequence names
        // what it takes apart.
        let stopped = match shape.elimination {
            Some(EliminationShape::Case(closure, cursor)) => {
                let waits = check.machine.region()[neutral].eliminated();
                let reader = check.stopped_sequence(closure, cursor, waits)?;
                let on_scrutinee = match (self.abstracted, waits) {
                    (Some((scrutinee, _)), Some(taken)) => {
                        check.converting().occurs_as(taken, scrutinee)?
                    }
                    _ => false,
                };
                if !on_scrutinee && let Some(index) = check.taken_variable_at(&reader)? {
                    return self.case_over_variable(check, &reader, index);
                }
                Some(reader)
            }
            _ => None,
        };
        // What the neutral eliminates is abstracted as any value is, so
        // that a `match` on the scrutinee of a motive is a `match` on its
        // variable (`quote_abstracting`).
        let abstracted = match (shape.of, self.abstracted) {
            (Some(of), Some((scrutinee, level))) => check
                .converting()
                .occurs_as(Value::neutral(of), scrutinee)?
                .then_some(level),
            _ => None,
        };
        let inner = match shape.of {
            Some(_) if let Some(level) = abstracted => {
                self.occurred = true;
                Self::builder(check).at(level).term()
            }
            Some(of) => check.nested(|check| self.of_neutral(check, of))?,
            // The scrutinee at the head of a call is its binder, as it is
            // anywhere: `x(n)` over `x`.
            None if let (Some(local), Some((scrutinee, level))) =
                (shape.head.local(), self.abstracted)
                && Value::local(local) == scrutinee =>
            {
                self.occurred = true;
                Self::builder(check).at(level).term()
            }
            None => match shape.head {
                HeadShape::Local(local) => self.local(check, local)?.term(),
                HeadShape::Unknown {
                    unknown,
                    environment,
                } => self.unknown(check, unknown, environment)?.term(),
                HeadShape::Definition(mentioned) => self.mention(check, mentioned).term(),
                HeadShape::Member(member) => self.value(check, member)?,
                HeadShape::Join { sequence, cursor } => {
                    let mut reader = check.stopped_sequence(sequence, cursor, None)?;
                    // A label is never a value: it stands only as what a
                    // call of it opens.
                    let Some(StatementShape::Join {
                        name,
                        type_,
                        value,
                        ends: ends @ (JoinShape::Order(_) | JoinShape::Unbounded),
                        binding,
                        ..
                    }) = check.next_statement(&mut reader)?
                    else {
                        return Err(Wrong::malformed().into());
                    };
                    let bound = self.bound.len();
                    let joined = (name.as_deref(), type_, value, binding);
                    let (written, variable) = self.join(check, joined, ends, &[])?;
                    let result = Self::builder(check).variable(variable);
                    self.bound.truncate(bound);
                    Self::builder(check).sequence(&[written], result)
                }
                HeadShape::Cast {
                    from,
                    to,
                    value,
                    proof,
                    seen,
                } => {
                    if let Some(Seen::Array) = seen {
                        return self.array(check, to, value);
                    }
                    let proof = match proof {
                        Some(crate::value::CastProof::Given(proof)) => proof,
                        Some(crate::value::CastProof::OfRow { row, fields, given }) => {
                            return self.cast_of_row(
                                check,
                                (from, to, value),
                                (row, fields, given),
                            );
                        }
                        // A cast a rule made on the way holds no proof: no
                        // term says it.
                        None => return Err(Escape::OutOfScope),
                    };
                    let mut part = |check: &mut Typing<'_, 's>, value| {
                        check.nested(|check| self.value(check, value))
                    };
                    let (from, to) = (part(check, from)?, part(check, to)?);
                    let (proof, value) = (part(check, proof)?, part(check, value)?);
                    match seen {
                        Some(Seen::Sized(statement)) => {
                            let statement = part(check, statement)?;
                            let primitive = WrittenPrimitive::Sized {
                                cells: Self::of_class(check, value)?,
                                proof,
                                statement: Self::of_class(check, statement)?,
                            };
                            Self::builder(check).primitive(to, primitive)
                        }
                        _ => {
                            let proof = Self::of_class(check, proof)?;
                            Self::builder(check).cast(from, to, proof, value)
                        }
                    }
                    .term()
                }
                HeadShape::Ap {
                    family,
                    left,
                    right,
                    proof,
                } => {
                    let family = self.family(check, family, left)?;
                    let mut part = |check: &mut Typing<'_, 's>, value| {
                        check.nested(|check| self.value(check, value))
                    };
                    let left = part(check, left)?;
                    let (right, proof) = (part(check, right)?, part(check, proof)?);
                    let proof = Self::of_class(check, proof)?;
                    Self::builder(check).ap(family, left, right, proof).term()
                }
                // A cut or a mend: its parts, evaluated where it stood,
                // written back.
                HeadShape::Unopened(closure) => {
                    let node = check.machine.region()[closure];
                    let (type_, primitive) =
                        match check
                            .machine
                            .form(check.writer, node.instance(), node.term())
                        {
                            luminus_terms::Form::Primitive {
                                type_,
                                primitive:
                                    primitive @ (Primitive::Cut { .. }
                                    | Primitive::CutThrough { .. }
                                    | Primitive::Mend { .. }
                                    | Primitive::MendThrough { .. }),
                            } => (type_, primitive.owned()),
                            luminus_terms::Form::Variable(_)
                            | luminus_terms::Form::Mention(..)
                            | luminus_terms::Form::Sort(..)
                            | luminus_terms::Form::FunctionType { .. }
                            | luminus_terms::Form::Function { .. }
                            | luminus_terms::Form::Application { .. }
                            | luminus_terms::Form::Sequence { .. }
                            | luminus_terms::Form::Match(..)
                            | luminus_terms::Form::TupleType { .. }
                            | luminus_terms::Form::Tuple { .. }
                            | luminus_terms::Form::Projection { .. }
                            | luminus_terms::Form::Primitive { .. }
                            | luminus_terms::Form::Cast { .. }
                            | luminus_terms::Form::Decided { .. }
                            | luminus_terms::Form::Ap { .. }
                            | luminus_terms::Form::Number { .. }
                            | luminus_terms::Form::Offset { .. }
                            | luminus_terms::Form::List { .. }
                            | luminus_terms::Form::Unknown { .. } => {
                                return Err(Wrong::malformed().into());
                            }
                        };
                    let mut written = |check: &mut Typing<'_, 's>, part: Term| {
                        let value = check.machine.argument(
                            check.writer,
                            node.instance(),
                            part,
                            node.environment(),
                        )?;
                        check.nested(|check| self.value(check, value))
                    };
                    let type_ = written(check, type_)?;
                    let mut inferred = |check: &mut Typing<'_, 's>, part: Inferable| {
                        let term = written(check, part.term())?;
                        Self::of_class(check, term)
                    };
                    let mut pieces = Vec::new();
                    let primitive = match primitive {
                        Primitive::Cut { access } => WrittenPrimitive::Cut {
                            access: inferred(check, access)?,
                        },
                        Primitive::CutThrough { instance, token } => WrittenPrimitive::CutThrough {
                            instance: inferred(check, instance)?,
                            token: inferred(check, token)?,
                        },
                        Primitive::Mend {
                            shell,
                            pieces: given,
                        } => {
                            let shell = inferred(check, shell)?;
                            for piece in given {
                                pieces.push(inferred(check, piece)?);
                            }
                            WrittenPrimitive::Mend {
                                shell,
                                pieces: &pieces,
                            }
                        }
                        Primitive::MendThrough {
                            instance,
                            pieces: given,
                        } => {
                            let instance = inferred(check, instance)?;
                            for piece in given {
                                pieces.push(inferred(check, piece)?);
                            }
                            WrittenPrimitive::MendThrough {
                                instance,
                                pieces: &pieces,
                            }
                        }
                        Primitive::FieldAddress { .. }
                        | Primitive::Array { .. }
                        | Primitive::RepeatedArray { .. }
                        | Primitive::Sized { .. }
                        | Primitive::View { .. }
                        | Primitive::Viewed { .. }
                        | Primitive::Tag { .. } => return Err(Wrong::malformed().into()),
                    };
                    Self::builder(check).primitive(type_, primitive).term()
                }
                // Its goal, closed, written back as the type it is, with
                // its certificate as it is, and read again in the block it
                // is written into: what it was applied to is the
                // elimination around it.
                HeadShape::Decided(closure) => {
                    let node = check.machine.region()[closure];
                    let Some((goal, locals, certificate)) = check
                        .machine
                        .form(check.writer, node.instance(), node.term())
                        .decided()
                    else {
                        return Err(Wrong::malformed().into());
                    };
                    let certificate = certificate.to_vec();
                    let value = check.machine.argument(
                        check.writer,
                        node.instance(),
                        goal,
                        node.environment(),
                    )?;
                    // Read where it is written: the block states what its
                    // reading reads. A decided term of the block in work
                    // was read in it by its rule, which made the term,
                    // and the goal is closed: written back into the same
                    // block, it reads nothing the block does not state.
                    if node.instance() != check.machine.root() {
                        check.decided_reads(value, locals, &certificate)?;
                    }
                    let goal = check.nested(|check| self.value(check, value))?;
                    let builder = Self::builder(check);
                    builder.decided(goal, locals, &certificate).term()
                }
            },
        };
        // What an elimination takes apart, the rules infer.
        match shape.elimination {
            None => Ok(inner),
            Some(EliminationShape::Apply(arguments)) => {
                let inner = Self::of_class(check, inner)?;
                Ok(self.application(check, inner, arguments)?.term())
            }
            Some(EliminationShape::Project(field)) => {
                let inner = Self::of_class(check, inner)?;
                Ok(Self::builder(check).projection(inner, field).term())
            }
            Some(EliminationShape::Case(..)) => {
                // Where the value the case takes apart is the scrutinee of
                // the motive abstracted, whatever its head and however it
                // is written, a name bound to it too, the case is on that
                // variable now.
                let over = match (
                    self.abstracted,
                    check.machine.region()[neutral].eliminated(),
                ) {
                    (Some((scrutinee, _)), Some(taken))
                        if check.converting().occurs_as(taken, scrutinee)? =>
                    {
                        Some(taken)
                    }
                    _ => None,
                };
                let inner = Self::of_class(check, inner)?;
                let reader = stopped.ok_or(Wrong::malformed())?;
                self.sequence_from(check, reader, Some((inner, over)))
            }
            // The primitive the address is, at its type written back: the
            // address of a field, or the view of the address at values.
            Some(EliminationShape::Address(type_, addressed)) => {
                let node = check.machine.region()[type_];
                let type_ = check.machine.argument(
                    check.writer,
                    node.instance(),
                    node.term(),
                    node.environment(),
                )?;
                let type_ = check.nested(|check| self.value(check, type_))?;
                let address = Self::of_class(check, inner)?;
                let mut values = Vec::new();
                let primitive = match addressed {
                    crate::value::Addressed::Field(field) => WrittenPrimitive::FieldAddress {
                        constructor: field.constructor(),
                        field: field.field(),
                        address,
                    },
                    crate::value::Addressed::View(given) => {
                        for value in self.arguments(check, given)? {
                            values.push(Self::of_class(check, value)?);
                        }
                        WrittenPrimitive::View {
                            address,
                            values: &values,
                        }
                    }
                };
                Ok(Self::builder(check).primitive(type_, primitive).term())
            }
        }
    }

    /// A field of a value written with a constructor at its weak head, in
    /// a message: the value of the field, which stands where its neutral
    /// did, where the rules may infer, as the function of a call: a value
    /// that only checks, a function, is bound with the type of the field
    /// (`TermBuilder::bound_with_type`), which a message writes as the
    /// value (`luminus_checker_report`, `printer.rs`). Where that type is
    /// not on the head of the value, it is written as it is, and refused
    /// where the rules infer it (`of_class`). O(the value as a term).
    // tidy(decides inferable): a field of a message, bound with the type of the field where it only
    // checks
    // tidy(decides bound_with_type): a field of a message that only checks, at the type of the
    // field
    fn settled_field<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        (of, opened): (Value, Value),
        field: u32,
    ) -> Result<Term, Escape> {
        let value = check.field_of(opened, field)?;
        let term = self.value(check, value)?;
        if check.writer.inferable(term).is_ok() {
            return Ok(term);
        }
        let Some(record) = check.type_of_value(of)? else {
            return Ok(term);
        };
        let (_, type_) = check.counting().field_type(record, opened, field)?;
        let type_term = self.value(check, type_)?;
        Ok(Self::builder(check).bound_with_type(term, type_term).term())
    }

    /// The motive of a case written back, read where the case stands
    /// (`Check::case_branch`), under one name.
    fn motive_written<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        arms: &Arms,
    ) -> Result<Branch, Escape> {
        let bound = self.bound.len();
        let (local, variable) = self.variable(check);
        let (motive, _) = check.case_branch(arms, arms.motive(), &[local])?;
        let motive = check.nested(|check| self.body(check, motive))?;
        self.bound.truncate(bound);
        Ok(Self::builder(check).branch(&[(variable, None)], motive))
    }

    /// The branches of a case written back on a scrutinee written
    /// already, read where the case stands (`Check::case_branch`), each
    /// with the number of its constructor. Where the scrutinee, the value
    /// `over`, is the variable of a motive, each branch states what the
    /// rule binds on a variable of its type (`probe`): the equations of
    /// the indices it stated, and not the equation of the scrutinee
    /// against its constructor, which a branch stated last and
    /// unification solves there. A branch that reads that equation is not
    /// written (`Escape`).
    // tidy(decides branch_with): a branch of a case written back, what it states, as many as the
    // probe of a variable gives where its scrutinee is the variable of a motive
    fn branches_written<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        arms: &Arms,
        over: Option<Value>,
        branches: &[(ConstructorNumber, Branch, usize)],
    ) -> Result<BTreeMap<ConstructorNumber, Branch>, Escape> {
        let bound = self.bound.len();
        let mut written = BTreeMap::new();
        for &(number, branch, fields) in branches {
            let source_names = check.case_branch_names(arms, branch);
            let (locals, variables): (Vec<_>, Vec<_>) =
                (0..fields).map(|_| self.variable(check)).unzip();
            let (body, mut stated) = check.case_branch(arms, branch, &locals)?;
            if let Some(over) = over {
                self.occurred = true;
                let bound = check.bound_on_a_variable(over, number, arms.inside())?;
                stated.truncate(bound.unwrap_or(stated.len()));
            }
            // A field keeps the name the source gave it, as the rest of a
            // statement does.
            let builder = Self::builder(check);
            let mut names: Vec<_> = variables
                .into_iter()
                .zip(&source_names)
                .map(|(bound, name)| (bound, name.as_deref().map(|name| builder.name(name))))
                .collect();
            let types = self.hypotheses(check, &stated, &mut names)?;
            let body = check.nested(|check| self.body(check, body))?;
            self.bound.truncate(bound);
            let branch = Self::builder(check).branch_with(&names, &types, body);
            written.insert(number, branch);
        }
        Ok(written)
    }

    /// The default branch of a case written back, where it has one.
    // tidy(decides branch_with): the default branch of a case written back, what it states
    fn default_written<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        arms: &Arms,
        default: Option<Branch>,
    ) -> Result<Option<Branch>, Escape> {
        let Some(default) = default else {
            return Ok(None);
        };
        let bound = self.bound.len();
        let (body, stated) = check.case_branch(arms, default, &[])?;
        let mut names = Vec::new();
        let types = self.hypotheses(check, &stated, &mut names)?;
        let body = check.nested(|check| self.body(check, body))?;
        self.bound.truncate(bound);
        Ok(Some(Self::builder(check).branch_with(&names, &types, body)))
    }

    /// The proof a case on a class of a quotient holds, written back
    /// under its three names.
    fn respects_written<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        arms: &Arms,
        respects: Branch,
    ) -> Result<Branch, Escape> {
        let bound = self.bound.len();
        let (locals, variables): (Vec<_>, Vec<_>) = (0..3).map(|_| self.variable(check)).unzip();
        let (proof, _) = check.case_branch(arms, respects, &locals)?;
        let proof = check.nested(|check| self.body(check, proof))?;
        self.bound.truncate(bound);
        let names: Vec<_> = variables.into_iter().map(|bound| (bound, None)).collect();
        Ok(Self::builder(check).branch(&names, proof))
    }

    /// A case that takes apart a variable that now stands for a value that
    /// is no variable, written as the function of that variable the case
    /// was typed in, called on the value: its sequence from the case on,
    /// `{ f: function (x: T) -> motive(x) = function (x: T) { match x {
    /// .. } }; f(value) }` for a `match`. The rule refined the variable to
    /// each constructor where it typed the case, and an arm may lean on
    /// that by conversion, so the case is never written over the value
    /// itself, whose equations the rule would ask as hypotheses no branch
    /// states. This is how a pattern lambda that waits is kept in Agda, as
    /// a call of the function it is lifted to. The statement states the
    /// function's type, since a function is checked and never has its
    /// type found.
    fn case_over_variable<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        reader: &SequenceReader,
        index: luminus_terms::Index,
    ) -> Result<Term, Escape> {
        // The slot may hold the value suspended: its type is that of the
        // value it computes to.
        let taken = check.read_variable(reader, index)?;
        let taken = check.converting().force(taken)?;
        let of = check
            .converting()
            .matched_type(taken)?
            .ok_or(Escape::OutOfScope)?;
        let type_ = self.value(check, of)?;
        let local = check.new_variable(of);
        let replaced = check.reader_replacing(reader, index, local.into())?;
        let arms = check.arms_at(&replaced)?;
        let binder = Binder {
            type_,
            name: None,
            mark: None,
            constant: false,
            default: Default::Written,
        };
        // The type: the motive at the variable.
        let bound = self.bound.len();
        let variable = self.bind_local(check, local);
        let (motive, _) = check.case_branch(&arms, arms.motive(), &[local.into()])?;
        let kind = match check.read_body(motive)? {
            BodyShape::Value(motive) => Self::kind_giving(check, motive)?,
            BodyShape::Sequence(_) => Kind::Runs,
        };
        let result = check.nested(|check| self.body(check, motive))?;
        self.bound.truncate(bound);
        let function_type = Self::builder(check).function_type(kind, &[(variable, binder)], result);
        // The function: the sequence from the case on, read with the
        // variable, which the case takes apart.
        let variable = self.bind_local(check, local);
        let scrutinee = Self::builder(check).variable(variable);
        let body =
            check.nested(|check| self.sequence_from(check, replaced, Some((scrutinee, None))))?;
        self.bound.truncate(bound);
        let function = Self::builder(check).function(kind, &[(variable, binder)], body);
        // The value is written under the name of the function, where the
        // call stands.
        let name = Self::builder(check).bind();
        let argument = check.nested(|check| self.value(check, taken))?;
        let builder = Self::builder(check);
        let call = builder.variable(name);
        let call = builder.application(call, &[argument]);
        let statement = Bound::Bind {
            name: (name, None),
            type_: function_type.term(),
            mark: None,
            constant: false,
            value: function,
        };
        Ok(builder.sequence(&[statement], call))
    }

    /// The kind of a function the writer makes of a case it writes over a
    /// variable: erased where it gives a
    /// proof, which nothing runs, so it captures as an erased lambda does
    /// (`language/syntax.md`, Capture by the result); one that runs
    /// otherwise.
    fn kind_giving(check: &mut Typing<'_, '_>, result: Value) -> Result<Kind, Escape> {
        Ok(match check.converting().is_proposition(result)? {
            true => Kind::Erased,
            false => Kind::Runs,
        })
    }

    /// Binds a variable of the builder that stands for a local.
    fn bind_local<'s>(
        &mut self,
        check: &mut Typing<'_, 's>,
        local: Local,
    ) -> luminus_terms::Variable {
        let builder = Self::builder(check);
        let variable = builder.bind();
        self.bound.push((local, variable.level()));
        variable
    }
}

/// What a call asks of how its site holds a local
/// (`Typing::judged_at_its_site`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum SiteJudgment {
    /// A call of a member stated `Held`, which stands on a value in hand
    /// alone (`language/memory.md`, Arrays), wherever it stands.
    InHand,
    /// A call of a tracked function, which where nothing runs is a look at
    /// tokens its site holds (`language/tokens.md`, A look).
    Look,
}

impl Typing<'_, '_> {
    /// What a value asks of how its site holds a local, where it is a call
    /// whose judgment reads it: of `held`, or of a tracked function. Such
    /// a call is judged where its locals stand, the same wherever it
    /// stands after them: a local is in hand by how it was bound, and a
    /// look by the uses of its tokens before the last came in. None for any
    /// other value. O(1) beside reading the declared type of the callee.
    ///
    /// # Errors
    ///
    /// What reading the declared type refuses.
    // tidy(as_it_stands): a value quote has forced, read by its form: one that is no call of a
    // member at its arguments is no call judged at its site, and an unknown there is none
    fn judged_at_its_site(&mut self, value: Value) -> Result<Option<SiteJudgment>, Refusal> {
        let region = self.machine.region();
        let callee = match value.as_it_stands().member_applied(region) {
            Some(node) => node.arguments().map(|_| node.mention()),
            None => value.as_it_stands().neutral().and_then(|neutral| {
                let node = region[neutral];
                let called = node
                    .elimination()
                    .and_then(crate::value::Elimination::arguments)
                    .is_some();
                match (called, node.of()) {
                    (true, None) => node.head().definition().or_else(|| {
                        node.head()
                            .member()
                            .map(|rigid| self.machine.region()[rigid].mention())
                    }),
                    (true | false, _) => None,
                }
            }),
        };
        let Some(callee) = callee else {
            return Ok(None);
        };
        if self.converting().known_name(callee.global()) == Some(luminus_terms::Known::Held) {
            return Ok(Some(SiteJudgment::InHand));
        }
        let declared = self.machine.declared_type(self.writer, callee)?;
        let Some(closure) = self.converting().settled_head(declared)?.function_type() else {
            return Ok(None);
        };
        let telescope = self.converting().telescope_of(closure)?;
        Ok(
            (self.converting().telescope_kind(&telescope)? == Kind::Tracked)
                .then_some(SiteJudgment::Look),
        )
    }
}
